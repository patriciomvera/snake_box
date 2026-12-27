import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057873101) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 3359031) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 102266795671606) (lf 106115557138605) (lf 106115557138605)) (lf 14564384919)) (node (node (lf 1433759) (lf 132506789224625) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3457387) (lf 1400875) (lf 1400875)) (node (lf 141300197744829) (lf 128657222615126) (lf 141300197744829) (lf 141300197744829)) (lf 122060489179290)) (node (node (lf 31338296188951) (lf 1153060608667254972) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 16643981317) (lf 1450033) (lf 1450033)) (lf 8486466154191170060422) (lf 9371954918371161194702)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 15033171985) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 1908841))) (node (node (node (lf 303109) (lf 8855504637150434525356) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 3506497) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244511) (lf 116560715481146) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769429)) (node (node (lf 1812127763) (lf 827445) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3375485) (lf 129205167022243) (lf 129205167022243)) (node (lf 9445602263833815416992) (lf 16107962464) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 121510733455565)) (node (node (lf 101715631349897) (lf 17114587327) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855234388183685070992) (lf 12214919222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 141302345490653)) (node (node (lf 12819095703) (lf 3260687) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 92369177608216) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 132506789404873))) (node (node (node (lf 40134926082057) (lf 132507192090831) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 3178833) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117051) (lf 125357211287616) (lf 140200686117051) (lf 140200686117051)) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 8658034745) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 1089553) (lf 11879686315) (lf 11879686315)) (node (lf 125907840311491) (lf 136355146301546) (lf 125907840311491) (lf 125907840311491)) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 141304359002337) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 15435874311) (lf 31339772698647) (lf 31339772698647)) (lf 58829979607107) (lf 9445746397715736690848)) (node (node (lf 106113677910169) (lf 3522841) (lf 106113677910169) (lf 106113677910169)) (node (lf 1414164371881811994) (lf 139648178307096) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 123709085573321) (lf 9150666052579048063144))) (node (node (node (lf 1679505) (lf 9372022478413690945710) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 3342687) (lf 101716705222823) (lf 101716705222823)) (node (lf 9371810785588751483038) (lf 138551887888456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909840411)) (node (node (lf 47832447049751) (lf 2072701) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 14227767301) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 6241361947) (lf 141303956119745) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813353) (lf 12080021521) (lf 31339772813353) (lf 31339772813353)) (lf 1053962173263995074) (lf 61029942616135)) (node (node (lf 11208532131) (lf 3309863) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026781) (lf 139649252048936) (lf 35738222026781) (lf 35738222026781)) (lf 121510330671253) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 3506487) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 117659958689846) (lf 139101174472861) (lf 139101174472861)) (lf 1777753)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 3309935) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691323553) (lf 139652339056726) (lf 106115691323553) (lf 106115691323553)) (lf 68725987057755)) (node (node (lf 84628054252200188107210772) (lf 1720445434923434078) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11215908654132681342992) (lf 17046683653) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974313) (lf 15435874321) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 66527500755017))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 3195205) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956087) (lf 125356808634426) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769417)) (node (node (lf 10403111059) (lf 2040023) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 3359103) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1450199766641705027) (lf 126459138850916) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 139103053766813)) (node (node (lf 7969822186296669536392) (lf 70927023841401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 13422362631) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 1318945) (lf 3178773) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 105563317338136) (lf 136902151184537) (lf 136902151184537)) (lf 16040714443) (lf 128108608430249))) (node (node (node (lf 7379382255801213173892) (lf 132507192058031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 3408215) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117039) (lf 136352327729216) (lf 140200686117039) (lf 140200686117039)) (lf 119311307448473)) (node (node (lf 6641530511650192507012) (lf 13872528070709319761976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 11274616837) (lf 11879686309) (lf 11879686309)) (node (lf 125908377215173) (lf 16913399932) (lf 125908377215173) (lf 125908377215173)) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 141304358969537) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674501730326) (lf 1966087) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120410416455883) (lf 6778560549)) (node (node (lf 123705863938201) (lf 3277083) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 105564391079976) (lf 105016045559979) (lf 105016045559979)) (lf 132505178579145) (lf 9150666052578913616040))) (node (node (node (lf 1679533) (lf 132507192107185) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 3490145) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356228129) (lf 123159530176596) (lf 35738356228129) (lf 35738356228129)) (lf 12765570287955624935450)) (node (node (lf 100615582834835) (lf 8389500989) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 14630469637) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 85837127663781805736280084) (lf 9482770506747171569856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 12482723857) (lf 35737953558553) (lf 35737953558553)) (lf 7315497035) (lf 1612349146718330918)) (node (node (lf 1351717) (lf 3457321) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 109963242962996) (lf 35738221977629) (lf 35738221977629)) (lf 118761551593620) (lf 1071986469458493610)))) (node (node (node (node (lf 1597575) (lf 132507057823949) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 3391803) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401697964) (lf 126456051843126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603545)) (node (node (lf 663569) (lf 1024121) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3408249) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197728433) (lf 128657491050586) (lf 141300197728433) (lf 141300197728433)) (lf 68725987057749)) (node (node (lf 88520954929301) (lf 1720444884026638398) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 1187975) (lf 106114751783081) (lf 106114751783081)) (lf 99135164195684672269221896) (lf 53332689952801)) (node (node (lf 86441664369572614550798358) (lf 3195149) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719513) (lf 1966097) (lf 106115288719513) (lf 106115288719513)) (lf 7449747535) (lf 66527500738601))) (node (node (node (lf 188423) (lf 69826438324303) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 3408201) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148511) (lf 136351925076026) (lf 34638576148511) (lf 34638576148511)) (lf 123709622509781)) (node (node (lf 29139004497941) (lf 2089143) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 3473791) (lf 7315234859) (lf 7315234859)) (node (lf 111063963566275) (lf 138553766936676) (lf 111063963566275) (lf 111063963566275)) (lf 139103322218701)) (node (node (lf 50029859676187) (lf 70927023808577) (lf 50029859676187) (lf 50029859676187)) (node (lf 101716973625493) (lf 14362001415) (lf 101716973625493) (lf 101716973625493)) (lf 8560226109437932765320) (lf 141302345474265)) (node (node (lf 35736342732825) (lf 3211543) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150418326558640242840) (lf 119856968712216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8781650092566125297862) (lf 136904835899593))) (node (node (node (lf 630801) (lf 131407411994799) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 3539287) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866551) (lf 117661166649416) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930329)) (node (node (lf 1237015) (lf 16712016089) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 12214255621) (lf 15906218149) (lf 15906218149)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 141304224751857) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 16912449543) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 8264866511433774596240) (lf 3211553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637226) (lf 119858042454056) (lf 104466222637226) (lf 104466222637226)) (lf 8855378520966094717072) (lf 59930564976683))) (node (node (node (lf 647185) (lf 132507191877809) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 3359079) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228421268288241712) (lf 16107864148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122610379350171)) (node (node (lf 118209782161559) (lf 141304224653501) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 15301640197) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 14832345243) (lf 3162371) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 13422362641) (lf 66524279136281) (lf 66524279136281)) (lf 7315628109) (lf 16040927463)) (node (node (lf 95119098552483) (lf 3457325) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 123157382692916) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755513507910) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 139104127590605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3350935) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808193998979228) (lf 138550679928886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426882121)) (node (node (lf 1712273) (lf 1024101) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3506553) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602264933595545776) (lf 139652607492186) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123709890978005)) (node (node (lf 119307817394325) (lf 141304358887615) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 11275395112) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 106390194929471084095471648)) (node (node (lf 14966595743) (lf 3326221) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703145) (lf 16912449553) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 136904835916005))) (node (node (node (lf 1237127) (lf 13503516619794991923246) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 3162443) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672799) (lf 116561118134336) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509769)) (node (node (lf 117108257235091) (lf 1144050660230742198) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 1105925) (lf 4094009381) (lf 4094009381)) (node (lf 112713432342723) (lf 136354877866086) (lf 112713432342723) (lf 112713432342723)) (lf 9298167940976811344076)) (node (node (lf 10404224882845128286226) (lf 70926889394241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167217803412) (lf 15033171975) (lf 101167217803412) (lf 101167217803412)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 87045020344130017658339344) (lf 3408153) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399003) (lf 128653061865496) (lf 34638710399003) (lf 34638710399003)) (lf 12396576851988690042896) (lf 136905372803241))) (node (node (node (lf 630813) (lf 9372026984762366017710) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3490139) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551833759) (lf 126457259802696) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784)) (node (node (lf 47830836387863) (lf 141303956185273) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 12885426181) (lf 3288719403) (lf 3288719403)) (lf 43435608825923) (lf 69825364451415)) (node (node (lf 1286173) (lf 141304224686273) (lf 1286173) (lf 1286173)) (node (lf 12819292311) (lf 10200743953) (lf 12819292311) (lf 12819292311)) (lf 129207314768067) (lf 127558718357668)) (node (node (lf 1335331) (lf 3195173) (lf 1335331) (lf 1335331)) (node (lf 104466155389082) (lf 128654135607336) (lf 104466155389082) (lf 104466155389082)) (lf 1744981) (lf 13355938164705535279146))) (node (node (node (lf 1695889) (lf 141303419347121) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 3506535) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228420168508112928) (lf 119861129461846) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 999920078253801626)) (node (node (lf 7896026205551489900678) (lf 140754468831420) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 15704342533) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 12684861589) (lf 3227907) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 14362001425) (lf 66524279119913) (lf 66524279119913)) (lf 15906480331) (lf 16040911047)) (node (node (lf 125905692565667) (lf 3309873) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 16107601972) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734) (lf 68726792478765))))) (node (node (node (node (node (lf 286725) (lf 132507057873069) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 3408183) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 105565330604086) (lf 106115557138589) (lf 106115557138589)) (lf 14967038151)) (node (node (lf 1695903) (lf 141303419117745) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 3178861) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115691389105) (lf 16107880534) (lf 106115691389105) (lf 106115691389105)) (lf 1810525)) (node (node (lf 48930482233367) (lf 2089087) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 16644087928) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489772093574) (lf 8265145767599913156766)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 15033573472) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 66527500755045))) (node (node (node (lf 565253) (lf 9298240007368015970476) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 3522881) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 117660227125306) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332377)) (node (node (lf 1234000593027235859) (lf 696373) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 3391869) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (lf 139103053766869)) (node (node (lf 6789122479188201341064) (lf 140203773386943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 12483354682) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 123710025212065)) (node (node (lf 14966579351) (lf 3293455) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 98966247473176) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831) (lf 132506789404841))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 3211601) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372719) (lf 126456722931776) (lf 106115691372719) (lf 106115691372719)) (lf 136904298930389)) (node (node (lf 117108525703317) (lf 8121032793) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 1187973) (lf 11611234469) (lf 11611234469)) (node (lf 125908377182403) (lf 138554169589866) (lf 125908377182403) (lf 125908377182403)) (lf 9298167940976408625308)) (node (node (lf 102814874558611) (lf 141304359002305) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 15436144742) (lf 34638307581975) (lf 34638307581975)) (lf 12175256455500821782594) (lf 9445746396616225063072)) (node (node (lf 123705863954585) (lf 3162395) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455803985946) (lf 98967321215016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595529) (lf 8855486620552901755048))) (node (node (node (lf 1286277) (lf 132507192107241) (lf 1286277) (lf 1286277)) (node (lf 97318121824393) (lf 3375457) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588483047582) (lf 139651399532616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1558297154291458122)) (node (node (lf 84022336846697872777953286) (lf 8658067565) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 14228168788) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 105784551419033653416149022)) (node (node (lf 4093911069) (lf 141303419248833) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 12080783412) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398212802) (lf 61029942616103)) (node (node (lf 11476967587) (lf 3375401) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311931) (lf 100067638165556) (lf 68723839311931) (lf 68723839311931)) (lf 120960776315076) (lf 131407411765419)))) (node (node (node (node (lf 1597573) (lf 139104127639757) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3522871) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 119858981978166) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348821)) (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 3482023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197744817) (lf 123159932829786) (lf 141300197744817) (lf 141300197744817)) (lf 53332555816989)) (node (node (lf 84628054252196339615170568) (lf 1720445434923434046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 17046741118) (lf 97318524526761) (lf 97318524526761)) (lf 48933703852103) (lf 9371950412022486253726)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974297) (lf 15436226662) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 66527500754985))) (node (node (node (lf 1613957) (lf 69826438324327) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 3227975) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956079) (lf 126456320278586) (lf 69823350956079) (lf 69823350956079)) (lf 53332287234073)) (node (node (lf 84672462880915) (lf 2039991) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 3383707) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13356277955) (lf 128658162139236) (lf 13356277955) (lf 13356277955)) (lf 123709890928845)) (node (node (lf 7969822190145161576584) (lf 70927023841377) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 13422878792) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107668971721) (lf 141302345490641)) (node (node (lf 35736342749209) (lf 3195157) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614182553) (lf 109961363914776) (lf 136901614182553) (lf 136901614182553)) (lf 14966972615) (lf 136905372803301))) (node (node (node (lf 7379454313395251101828) (lf 140203907735759) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 3424599) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 138551351017536) (lf 140200686117023) (lf 140200686117023)) (lf 136903762026649)) (node (node (lf 7822122132367603810436) (lf 17249018089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 11275378728) (lf 12685025453) (lf 12685025453)) (node (lf 125908377247941) (lf 17047617662) (lf 125908377247941) (lf 125908377247941)) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 141304358904033) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835849238) (lf 1966215) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 123708011454621) (lf 3522845) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 109962437656616) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353741) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 141303419363561) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 3514795) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356162593) (lf 125358553464916) (lf 35738356162593) (lf 35738356162593)) (lf 1558296054712582170)) (node (node (lf 118207768879251) (lf 8389369917) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 14630821978) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 123710025195679)) (node (node (lf 10805813403) (lf 9482770506746634698944) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 12483436602) (lf 66524816023607) (lf 66524816023607)) (lf 5436448837) (lf 1612345848116068390)) (node (node (lf 55528357437477) (lf 3522857) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 116560312827956) (lf 68723839311925) (lf 68723839311925)) (lf 120960574849172) (lf 129758144315562)))) (node (node (node (node (lf 1335443) (lf 132507057823917) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3440955) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697948) (lf 128655075131446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287348809)) (node (node (lf 1187977) (lf 991333) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3424633) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197728417) (lf 16107913306) (lf 141300197728417) (lf 141300197728417)) (lf 53332555767837)) (node (node (lf 119307280507029) (lf 17249067247) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 10200743943) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527523827993837576) (lf 106390194929471084095537232)) (node (node (lf 10805829787) (lf 3244301) (lf 10805829787) (lf 10805829787)) (node (lf 101717107875993) (lf 1966225) (lf 101717107875993) (lf 101717107875993)) (lf 5302214727) (lf 57731139051561))) (node (node (node (lf 319495) (lf 69826438324271) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 3457353) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 138550948364346) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764553)) (node (node (lf 83418980840616371454885892) (lf 1892567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 3506559) (lf 3288703013) (lf 3288703013)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (lf 139103322218653)) (node (node (lf 50031738724379) (lf 70927023611969) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 14362402902) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 123709890896033)) (node (node (lf 53328528777241) (lf 3227927) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150449853405433495704) (lf 123155503644696) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209) (lf 136904835899561))) (node (node (node (lf 237573) (lf 140203773485263) (lf 237573) (lf 237573)) (node (lf 89464347826474012186542088) (lf 3359067) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866543) (lf 119860189937736) (lf 140200551866543) (lf 140200551866543)) (lf 136903761928345)) (node (node (lf 30238247673875) (lf 16712016057) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 141304224751841) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639127) (lf 16912539772) (lf 12416639127) (lf 12416639127)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 8265006124671624773776) (lf 3277089) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637210) (lf 123156577386536) (lf 104466222637210) (lf 104466222637210)) (lf 8855446076609906966672) (lf 61030076604459))) (node (node (node (lf 9961593105864873607174) (lf 141303419347177) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 3408231) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241696) (lf 136353669906516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 121510733373595)) (node (node (lf 6715326495144419672198) (lf 141304224522429) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 15301910628) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 13422960712) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 15638257863)) (node (node (lf 99517145063587) (lf 3522863) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 125356405981236) (lf 106115557187741) (lf 106115557187741)) (lf 1540282755513507862) (lf 59930565189709)))) (node (node (node (node (lf 1089541) (lf 139104127590573) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 3375425) (lf 30239724199971) (lf 30239724199971)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (lf 48934106505241)) (node (node (lf 1204243) (lf 1024085) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3539321) (lf 102816082649251) (lf 102816082649251)) (node (lf 9445602264933595545760) (lf 125359358771296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123709890977997)) (node (node (lf 101715094446217) (lf 141304358756543) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 12080021511) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 106390194929471083827036192)) (node (node (lf 10671579287) (lf 3162383) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 16912621692) (lf 106115288703129) (lf 106115288703129)) (lf 100949364644900102929465414) (lf 128108608659657))) (node (node (node (lf 1368199) (lf 13503584176538449985582) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 3195211) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 117660629778496) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930391)) (node (node (lf 99516339626131) (lf 2039929) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 1089543) (lf 7315234853) (lf 7315234853)) (node (lf 117111478853827) (lf 138553901154406) (lf 117111478853827) (lf 117111478853827)) (lf 8265136760400524181660)) (node (node (lf 10404368998033204142098) (lf 70926620958785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241058964) (lf 15033491552) (lf 103366241058964) (lf 103366241058964)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 87046200935750735069642768) (lf 3424537) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064422427) (lf 16107372568) (lf 33539064422427) (lf 33539064422427)) (lf 12396644407632502292496) (lf 132506789159081))) (node (node (node (lf 9887797121271134814212) (lf 8855513644349823500462) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 3539291) (lf 101716168335525) (lf 101716168335525)) (node (lf 7084410014100092207262) (lf 128656283091016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9150593986187708924056)) (node (node (lf 47832447000599) (lf 141303956054201) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 12885991488) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 2214830107) (lf 141304224555201) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 10201735192) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3162407) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 16107503656) (lf 1548349) (lf 1548349)) (lf 121510599237829) (lf 1630362445917274154))) (node (node (node (lf 1302663) (lf 132507057660081) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3539303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 123159664394326) (lf 106115691421881) (lf 106115691421881)) (lf 122060556427418)) (node (node (lf 7896026205551422750854) (lf 140754468700348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 15704563818) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 14362484822) (lf 66524279119897) (lf 66524279119897)) (lf 14027432133) (lf 16040911015)) (node (node (lf 125906229436579) (lf 3375413) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 136351522422836) (lf 139100906021045) (lf 139100906021045)) (lf 122610110881991) (lf 13429788191944442740780))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127639781) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 3424567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 109963377180726) (lf 139101174472885) (lf 139101174472885)) (lf 14967038103)) (node (node (lf 1695919) (lf 9445818464107210014928) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 3342701) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691389089) (lf 136353804124246) (lf 106115691389089) (lf 106115691389089)) (lf 53332555817045)) (node (node (lf 48932092846103) (lf 70927023595583) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416605737) (lf 16912449541) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 9371954918371161194654)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (node (lf 94300641405253634983526424) (lf 15301640209) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 15906611405) (lf 57731273498697))) (node (node (node (lf 1122437) (lf 9298226494919463764140) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 3547567) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 119859250413626) (lf 35738356211759) (lf 35738356211759)) (lf 66526426865737)) (node (node (lf 10134659219) (lf 2089209) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3416479) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5033730115) (lf 138553498501216) (lf 5033730115) (lf 5033730115)) (lf 121510733455517)) (node (node (lf 7969714099905612644488) (lf 1153061708313116862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 12885426183) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3326223) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 100065759117336) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023) (lf 136904835915977))) (node (node (node (lf 110512261243017) (lf 140203907735783) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 3342673) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 128655746220096) (lf 106115691372703) (lf 106115691372703)) (lf 123709622493337)) (node (node (lf 117110136316053) (lf 8121032761) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 10200743941) (lf 12684992683) (lf 12684992683)) (node (lf 117111747322053) (lf 139653681234026) (lf 117111747322053) (lf 117111747322053)) (lf 1826911)) (node (node (lf 120407060603027) (lf 141304358969585) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103861798) (lf 15704342535) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 123708011454623) (lf 3195163) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414163272302936090) (lf 100066832859176) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353743) (lf 9150634525732254580904))) (node (node (node (lf 1417373) (lf 141303419363565) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3408225) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371806279240076607646) (lf 117661971955796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 12765570287955624935450)) (node (node (lf 84023517546408279781031942) (lf 8658067517) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 14362001413) (lf 7449468967) (lf 7449468967)) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 4093878293) (lf 9482770506747171700960) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 12214255633) (lf 66524279136309) (lf 66524279136309)) (lf 1679437) (lf 61029808136231)) (node (node (lf 11476983971) (lf 3408169) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 102266661453876) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740) (lf 130857723322570)))) (node (node (node (node (lf 1204359) (lf 139104127639725) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3178809) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 123157516910646) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603593)) (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 141300197728441) (lf 125358956118106) (lf 141300197728441) (lf 141300197728441)) (lf 68725718605909)) (node (node (lf 84628054252200188107210760) (lf 1720445434923302974) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 1187847) (lf 106114751783085) (lf 106114751783085)) (lf 57729796874311) (lf 1843297)) (node (node (lf 4228112407) (lf 3178761) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 15704342545) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 57731273269289))) (node (node (node (lf 1105927) (lf 61030076833871) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 3342663) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956063) (lf 128655343566906) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769369)) (node (node (lf 1220629) (lf 2089191) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (node (lf 13624713411) (lf 16107995236) (lf 13624713411) (lf 13624713411)) (lf 139103322218709)) (node (node (lf 7969822190145161560200) (lf 70927023841345) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447589) (lf 14227767303) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3227925) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084382990303170461848) (lf 116558433779736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714439) (lf 132506789388489))) (node (node (node (lf 237585) (lf 140203907735727) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 3473751) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309487) (lf 139650862661696) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930377)) (node (node (lf 7822230218758660702340) (lf 17249018073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 12080021509) (lf 15906250925) (lf 15906250925)) (node (lf 7822338331541218279556) (lf 138555109113976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 141304358904001) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973036613654) (lf 16643981319) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 123708011454617) (lf 3408159) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 116559507521576) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353737) (lf 61030211084363))) (node (node (node (lf 253969) (lf 132507192074449) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 3391845) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738221944865) (lf 126458065109076) (lf 35738221944865) (lf 35738221944865)) (lf 1558297154224209946)) (node (node (lf 100615985504407) (lf 14020102025498287898684) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 15033171973) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 123710025162959)) (node (node (lf 10537361557) (lf 9482770504547611443392) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 12885426193) (lf 31339772715033) (lf 31339772715033)) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 55528894308389) (lf 3195179) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714816837451367415836) (lf 117659824472116) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990910679573102740) (lf 130857655943338)))) (node (node (node (node (lf 1597587) (lf 139104396091597) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3522875) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401632412) (lf 16107618358) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769431)) (node (node (lf 1319057) (lf 991317) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3449251) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197630113) (lf 136354072559706) (lf 141300197630113) (lf 141300197630113)) (lf 68725987057741)) (node (node (lf 119309428007063) (lf 17249067231) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607919) (lf 10201653272) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877768) (lf 106389051217826615441096736)) (node (node (lf 10805829783) (lf 3260685) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 16643981329) (lf 136901614297257) (lf 136901614297257)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 581639) (lf 69826438291535) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 3490121) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 139650460008506) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043093)) (node (node (lf 86321931657363) (lf 1892535) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 3539327) (lf 4094042157) (lf 4094042157)) (node (lf 55530236715075) (lf 128658296356966) (lf 55530236715075) (lf 55530236715075)) (lf 139103053717709)) (node (node (lf 50031738740763) (lf 70926889590881) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524836) (lf 14630469639) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769480) (lf 141302345441489)) (node (node (lf 53330676293661) (lf 3277079) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405299277976) (lf 125354526933016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53331750412361) (lf 128108474212521))) (node (node (node (lf 368645) (lf 140203773485231) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582280) (lf 3391835) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (lf 9150593986187843240136)) (node (node (lf 47830433718291) (lf 16711884985) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 12482723845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 69825498701855)) (node (node (lf 981886983952629915) (lf 141304224751809) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 17046683655) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 129757943210180)) (node (node (lf 8265006124671624741008) (lf 3359011) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 125355600674856) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906933904) (lf 1630363545496281162))) (node (node (node (lf 1302673) (lf 132507057856721) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288176160) (lf 138552693194836) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 122610245001371)) (node (node (lf 7895918115861830975622) (lf 139104127525053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 15435874309) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 12684894365) (lf 3195139) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 14227767313) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 15638257831)) (node (node (lf 125905424130211) (lf 3178801) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 126455917625396) (lf 139101174472891) (lf 139101174472891)) (lf 1540279456911376406) (lf 59930565189677)))) (node (node (node (node (lf 73733) (lf 9298240007368016167116) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 3408193) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738356244535) (lf 105565599039546) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882073)) (node (node (lf 1543675923) (lf 1024053) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3187075) (lf 129204361715875) (lf 129204361715875)) (node (lf 9445602264933595480224) (lf 126458870415456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139103322218715)) (node (node (lf 119307280490633) (lf 17114718431) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 12080701492) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 106390194929469984315408416)) (node (node (lf 12819095707) (lf 3211535) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 17046683665) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 128108608659625))) (node (node (node (lf 1630343) (lf 132507192090855) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 3342667) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405487) (lf 119859653066816) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509721)) (node (node (lf 117108525670547) (lf 8658034793) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 139269) (lf 7315365933) (lf 7315365933)) (node (lf 125907571876035) (lf 139653412798566) (lf 125907571876035) (lf 125907571876035)) (lf 9298167940976811344028)) (node (node (lf 87421711769747) (lf 141304359002361) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 15301640199) (lf 846777897163456660) (lf 846777897163456660)) (lf 50033081278531) (lf 9445746397716005191840)) (node (node (lf 87046201075363972919820304) (lf 3473689) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576050203) (lf 136349643374616) (lf 34638576050203) (lf 34638576050203)) (lf 114912858317001) (lf 136904835670185))) (node (node (node (lf 1286289) (lf 9372026984762365821102) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 3178845) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588751548590) (lf 16107765832) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1794139)) (node (node (lf 47830836371475) (lf 136904835801273) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228259887) (lf 13422362629) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 1946378261) (lf 141303956250849) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 11274616849) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 2886000675) (lf 3211559) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 136350717116456) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237781) (lf 1630363545428901930))) (node (node (node (lf 1433735) (lf 141303419314385) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3391851) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691421873) (lf 125358687682646) (lf 106115691421873) (lf 106115691421873)) (lf 999920078253801626)) (node (node (lf 1253401) (lf 1153060608667254972) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 1966085) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 140202699612367)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 14630469649) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 15503777959)) (node (node (lf 99517413531813) (lf 3391797) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 138550545711156) (lf 139100906021037) (lf 139100906021037)) (lf 14967054551) (lf 132507057873125))))) (node (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 3473719) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 116560447045686) (lf 139101174472877) (lf 139101174472877)) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 9445818464107210014896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 3285391) (lf 58827831894059) (lf 58827831894059)) (node (lf 141300197744825) (lf 138552827412566) (lf 141300197744825) (lf 141300197744825)) (lf 53332555817037)) (node (node (lf 84628054144109948558278664) (lf 69826438225983) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11215841098488869093392) (lf 16912523388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 15302008932) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 57731273498665))) (node (node (node (lf 1220741) (lf 9298240007367613317292) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 3424579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 123157785346106) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865689)) (node (node (lf 10403094675) (lf 2040039) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3441021) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5033746499) (lf 139653010145376) (lf 5033746499) (lf 5033746499)) (lf 139103053766861)) (node (node (lf 7969822190145161576596) (lf 2105473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 12886007872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906181) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3391763) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184553) (lf 102264782405656) (lf 136902151184553) (lf 136902151184553)) (lf 14966972619) (lf 136904835915945))) (node (node (node (lf 6198790635083801870468) (lf 132507192058063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 3359063) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 16107700288) (lf 140200686117047) (lf 140200686117047)) (lf 136903762026697)) (node (node (lf 117110136348821) (lf 8120901689) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 10201636888) (lf 15906218155) (lf 15906218155)) (node (lf 125907840344261) (lf 16644964472) (lf 125907840344261) (lf 125907840344261)) (lf 53332690034775)) (node (node (lf 120409073885339) (lf 141304358969569) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103861782) (lf 15704580202) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 113813212455107) (lf 7315726437)) (node (node (lf 106113677893785) (lf 3244315) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414164371814563866) (lf 102265856147496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085556937) (lf 9150666052579047833768))) (node (node (node (lf 1679517) (lf 132507192107217) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 3440993) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (lf 1558297154291458074)) (node (node (lf 87421443301523) (lf 8389501021) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 14362386518) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 6241624093) (lf 9482770506747171700928) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 12215001142) (lf 35737953558569) (lf 35737953558569)) (lf 5436448843) (lf 1612349146718330950)) (node (node (lf 93469629776035) (lf 3424553) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977645) (lf 105565196386356) (lf 35738221977645) (lf 35738221977645)) (lf 120960776315028) (lf 130857723322538)))) (node (node (node (node (lf 1335431) (lf 139104396091621) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3359035) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 125356540198966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882133)) (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3375481) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115557105825) (lf 126458467762266) (lf 106115557105825) (lf 106115557105825)) (lf 53332555767885)) (node (node (lf 84628054252200188107194376) (lf 14093889002892771967038) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849709) (lf 1105937) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877828) (lf 53332690051105)) (node (node (lf 6375596055) (lf 3178765) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 15704662122) (lf 106115288719529) (lf 106115288719529)) (lf 6376005711) (lf 66527500738633))) (node (node (node (lf 73735) (lf 61030076833839) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 3375433) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 16107651130) (lf 34638576148527) (lf 34638576148527)) (lf 66526426767385)) (node (node (lf 29138736029715) (lf 2089175) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3441023) (lf 3288703019) (lf 3288703019)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (lf 123709890928797)) (node (node (lf 1269787) (lf 70927023808609) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 14228185172) (lf 103916265447573) (lf 103916265447573)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 53330676293663) (lf 3162391) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594024) (lf 117657945423896) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040845519) (lf 132506789388457))) (node (node (node (lf 368657) (lf 131407411994831) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 3490135) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 105015911309471) (lf 116561655005256) (lf 105015911309471) (lf 105015911309471)) (lf 123709622395033)) (node (node (lf 7822230220957683957892) (lf 17249018041) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 12080685108) (lf 12684992677) (lf 12684992677)) (node (lf 8412634141899923931268) (lf 139654620758136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 141304358772929) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308727) (lf 16644104312) (lf 12819308727) (lf 12819308727)) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 7084274890716363292816) (lf 3178785) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 117659019165736) (lf 105015911211163) (lf 105015911211163)) (lf 8265082710607389065360) (lf 61030211084331))) (node (node (node (lf 385041) (lf 132507192074417) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 3424613) (lf 101716168319113) (lf 101716168319113)) (node (lf 70922862469153) (lf 128657088397396) (lf 70922862469153) (lf 70922862469153)) (lf 122610379350219)) (node (node (lf 118208171548823) (lf 141304224653533) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 15033475168) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 12684861595) (lf 9482761497348356702400) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 12886089792) (lf 66524279136297) (lf 66524279136297)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 88255274414894044026257412) (lf 3260715) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187765) (lf 119858847760436) (lf 106115557187765) (lf 106115557187765)) (lf 1761367) (lf 1941613)))) (node (node (node (node (lf 1597603) (lf 139104396091565) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3277117) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298010295745849426076) (lf 136351656640566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348761)) (node (node (lf 1450129) (lf 991285) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3473785) (lf 129204227498147) (lf 129204227498147)) (node (lf 7121298999747529801888) (lf 138553095848026) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 105181121517887267174711324)) (node (node (lf 101715631349909) (lf 17249067199) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 11274616839) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527527676485861384) (lf 106390194929471084095537184)) (node (node (lf 12819112095) (lf 3293453) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 16644186232) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 132506789404901))) (node (node (node (lf 1122439) (lf 69826438291503) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 3539273) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705567) (lf 109964048269376) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764505)) (node (node (lf 99516071190675) (lf 1761463) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 57349) (lf 7315267629) (lf 7315267629)) (node (lf 97926681115943859833552900) (lf 16108011622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139103053717661)) (node (node (lf 50031738707987) (lf 70926889590849) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442524820) (lf 14630838362) (lf 103366442524820) (lf 103366442524820)) (lf 8560262142083443753096) (lf 123709622460577)) (node (node (lf 53330676293657) (lf 3375385) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 126454038577176) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 136905372803273))) (node (node (node (lf 368669) (lf 9372026984762366017742) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3440987) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551833775) (lf 125357748158536) (lf 140200551833775) (lf 140200551833775)) (lf 8265118743802991411352)) (node (node (lf 30238650343447) (lf 141303956185305) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 52232909938767)) (node (node (lf 981886983818403986) (lf 141304224686305) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292327) (lf 17046757502) (lf 12819292327) (lf 12819292327)) (lf 129207314800843) (lf 129757943210148)) (node (node (lf 8265006124671490523280) (lf 3391779) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103366643761306) (lf 126455112319016) (lf 103366643761306) (lf 103366643761306)) (lf 8855446076609772716176) (lf 1630363545496281130))) (node (node (node (lf 1433745) (lf 141303419347153) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268019740704) (lf 139652204838996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 122060556427466)) (node (node (lf 7896026202252887867526) (lf 140754468831452) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 15436128358) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023605) (lf 14228267092) (lf 66524816023605) (lf 66524816023605)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 99517413499043) (lf 3211569) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 128654940913716) (lf 103916399665325) (lf 103916399665325)) (lf 12617996333166656798742) (lf 68726792478797)))) (node (node (node (node (lf 172037) (lf 9298240007368016167084) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 3440961) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244527) (lf 109963645616186) (lf 35738356244527) (lf 35738356244527)) (lf 53332287332425)) (node (node (lf 1812111379) (lf 827477) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 3219847) (lf 129205167055019) (lf 129205167055019)) (node (lf 9445602264933327044768) (lf 128657893703776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709890977949)) (node (node (lf 119309428007061) (lf 17114718399) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 12214255623) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035271) (lf 123710025212113)) (node (node (lf 14966579355) (lf 3244303) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 17046839422) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 136905372803303))) (node (node (node (lf 1122313) (lf 140203907735787) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 3490127) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405471) (lf 123158187999296) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043081)) (node (node (lf 117110136283283) (lf 8658034777) (lf 117110136283283) (lf 117110136283283)) (node (lf 90673421238059478307651620) (lf 1187845) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289283) (lf 16108044394) (lf 117111747289283) (lf 117111747289283)) (lf 9298167940976811278492)) (node (node (lf 102815008792731) (lf 141304359002353) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 15301927012) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 9445746397716005126304)) (node (node (lf 123705863954589) (lf 3490073) (lf 123705863954589) (lf 123705863954589)) (node (lf 1414164371881812010) (lf 138548666662936) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178595533) (lf 9150666052579048063176))) (node (node (node (lf 1417361) (lf 9372026984762097385646) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 3318163) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751548574) (lf 136352864600136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 51133398212635)) (node (node (lf 47832446984211) (lf 1153058409375531192) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 13422862408) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 4093878299) (lf 141303956250817) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 11275477032) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 1306066984232058915) (lf 3227943) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026797) (lf 138549740404776) (lf 35738222026797) (lf 35738222026797)) (lf 119311307415701) (lf 131407546245291))) (node (node (node (lf 1695879) (lf 141303419314353) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3441003) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691421857) (lf 126458199326806) (lf 106115691421857) (lf 106115691421857)) (lf 120960977551514)) (node (node (lf 18143619768329) (lf 139104060407996) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 1966213) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 14630920282) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 125905692598437) (lf 3424565) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 139650057355316) (lf 139100906021021) (lf 139100906021021)) (lf 122610110881943) (lf 139104396091627))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a41a28a01140a262c4c18a8f155e35fc3c087830f122bf45788add1b0e2b6418e8d8b15da24bc486889511221b143648ae1160a2ba4351867a9b3724c45844d99863a12826bfc89711922b34449889511222bc45708b05040235fc56c84051ad30e6419a4d5b903201aa02ac0551ab6036c5688d691af5365e1fd8b049ad32b446b48ac89b2b06dc4988aed121a1b1436c8ae91b271a6433d4d69957e006c44b8893159a2bc41c4820106720cd40bc8afd0f5e35226adcd5b15ca01546b4846e9b230e9c18e827c9ad32b244598d6915e9363e407888e9ad31e0410780fd0f061e245788add1b0e35a456c4d8d880e01aa6c5cabf1572006c31c85cd12c622343a08743111e1bb437888111026021c03582fd02fa12726adcae51ace2b9402a810302020d0c2378ae501fa008c00e8d5b036e2bb445988af15ea2c24449893115e223245478a97131626145548a3312161d942898d8515b9362626185e29b0f06dc5768d858c7222544488ae1160a360626486ad0bc535be5478d6b95562aa26adcad91592083c6ad8d69957e2ae400d8893112a225c6af8af115c22b3467880489abf224c44b8af1159a08041cc827a9ab72b244498af10f5e2bf26abc4c90eb1277e54b88c8939f13843b3497b91262bc202ac05512f6036c5688d7b15a21e2c6b44003957a000c55b8073044e267c54689de92f7015457282e108df22a458042e18f16356202acd5b01b62b446bd8d5b01b62b441228103020206a455f8021003a015412b89e9130a2a5c44b88c9159a249c449889511222bc45708b051afe2b641c3840509360cd42508443040623e4407832080ab356c06d8ad1020604040d48189025e034455f8ab900a62af40018001156e0b6c1708ad50272270c4e2897312ee357c4ce89b113ba23240398227151e16244c58a4714e201546b78d57036e2ba457c8aed08de0f6414f80870dd6069a237cabf1572113c226808685c30b6c6ad80db15a20b8408181010312014c55e800300022adc2378073133626744cf897312ee25ec4e78d5f138a277c464813b044e2a3c4c58a0f148e2aa46c08053157a06f436385f10eca24246b0c8b1161123f644b8acc88df2b446b5846f15b201544c588b1151e2c2444b88c9125224bc56689271126225457e8b0515da2bc45708405101e1ab447e446f88d611b423788c9151e262c50783be80ab0b6c0c4805500a62af40008a471ade04ec6b089c29b07250c47b4d5b95ca356c6b34d8188d611b41df4d79899214da6b6c95f15f935562898a2b930e28d21dec80511f10b8610782e1077a28ac10c8ad11aaa1e2c6bd4d5595a206246aa83bb020604040688053157a008400f801d156e095c4f189e513d2262c4c08985148e29c44fe8a9706562b344558b011192224c44a889115e22b845828d6d1af201cc4cd8973139e35fc56c81bd070e24bc1ad8447161135fe49381b715da2bf43568d7d901e23da6bcc4e90be216643b34d6d95a222dc5724a2b95ea28ac45a8ad09abb292c54a8aae94572bd406d88b315c925f65468a2a877b06241708d5507760ef4081810100aa014c55e800300022adc123897d027635745688d6715ca35ac6b6898b148e35bc039899d12ee27b46bc828c9af722ac5804d79957a2adc039899b12e635b44c58aa91abe22c45848d779056242a6bac6ad1ae7203c6b8c95711ed35be36b84e90be135b618081a90042007c4fd8a8f06562b344558b011192249c237889115b22c141c389ee9ad72b446b4c8b515e9359e45b8ad09acb1a0c3314d63908a22326b0c97313ea0c224f7c405094125f612382e10206040402a8abd00062adc4e189c5139225cc4bb897d133a26c44ee89ef00e60a346ae8ad11aae29c44c58a8f11562c044648d5f93ea015455e846f0611357606d8d5b84322b946acc8b315e9355e0018001156e039411384e9105a1d9a6aac05500a6000c00081390516354e4e48a8713dd35465558a709a9f16040354d4d8996177c19d84031a9710040354d3f8aee34fa6a4c7590eae160c409806a9a8f0a843f64d45907a1fb26a1c929121535062bc82c700d534fe2bc88f69a7b0a441ea4d3b88aa114c0434d3981c2037c6984d37868a1da469aca071a672a2c53b4d31843e0884680cd01000934be0be83d29a5b0f4c695c1a50cf534a60a7867a9a4f135c2d84d2581b60d1a691c219068934863ad87550f66081268fc6a700d534761ff8d0e9a371f9c3f682d30af201aa68cc99d1323016c4bb899092e325c40024d178ab21faa68ac00500b625c454e898e9a272a3c688caab1401343e406880b00d534362ab8d0b8dfa19da684c3ef07a5341e219890a9a0b13bc681c553096134060398975153e267267fc99d00e533f65558a8e99f712b43f24cf9817e17a267bc1f3067133d606285e899b3311c60a8cb706d623243c08cd90f1222543aa8c5d099231c2679c7810f121e2c62e8bdb19e31324677c2010eb1339e6738cde99db0ddc6014ce799c2339c1008ceb980633a61bf8bc499cf33841b7836b04022f22672c60919aa178c2648ce399c631ec3148c5099c7185430c8c5499c30d7419a8cdf99ba300c1bb8be299bb0d941b58be699b7331c66cccad0f0632da66bcc7d0c2a326a66accd519ae319430a8c6899af18843078c7a99ab31cc642860b1945334e449889518d5) (ReplayFast.packedGroup 6 0x2c04000834106f70e0c1bd838115922b3456c835d19e10d0620d801f003a043c4de898513d20d0456c8dbd159223f4010801d070e0d6c45a820f15ea1e2c1294341803a007c08789bf130e2a641a08acd12922b2445a88b115ea2c243c5893111912b76010801d04a61e043ca879115ba2bf45788891112a2c14570880f12f713243aa4949871222c4584842312f62b544488d968003000456c8d611291372e408888e9293000456c8949003e007408789bf130e2a646de8ac911fa22d44588af516121e2c464889312522bf45788b05080a203c47c4dbd91fa0e3c6784da7902a37724a4c9491ac30d741c1837b15922b34678c97b080a36f255ec78919e22b724bdc335040225ea4a4c927003e007408789b713162aa44a4889116122c14486895b1579000600f801d0702043c4db89bb137e262c4c189871552287c54c80011b4e35826d5cdab1191000649388910002040c5824dc385c2370606d88ab15a10d0620d812f06ea0d041ed83b91b9935566aa8a789b73138c3b54abd8d9e2bb255bc4e30be10006000847680a71b3c486400180a62af40008ab7121a242c36f86d905be372a6bdc0db15a218746bd42e195ca22dc1704da79b8636f26d0c9091abf35ac53143418042007c00e810f06560d044dc4ab985f2021a4fec98314cd25de1a08a1c85c32b940978ad112ee2b6417088a9160227f44a48b0893fb106c2198ad5112e3424566494991222ae22c8c92f0da61c6c237c59112110d0655289fc85c301540c480fd003e00744a4846f0682373c08789b7137e262c4c38aa915320b846d04ab9960a224c44a889715e22b8456684051b4d0b864548b011bce2bb41078abf1572006c6dc804905c224a46e08b0485c323243c082e11abe2b226f3c92f1bcd36e66f4892f1b7137a66f38db995da36164498d8515e111be02a8db91b0e0dc42374db99292034408288a91602189c316862f15c22bb456e8da10c1222a458088bf1b71377640b806a9b732afc55c801b11662bd46ed890d12161b14414882b0c0e2bf457c84f509e2173439c87410d561abc34c81c50ab601ac04382930fd935b668889e2929301540c4801f003a249c6b683411bba043c4db898b155236e457689491bcf014c55e8001156e243448586d30d920b946e54d6d80aa37746b649499612250c4a48b051bcb22445804de3821e378654c8ddf94d626fa6b6cd8706e235b45804d87803e00740878d87136d37764548b010c5a36e457649c5938a2b92678c7810f061e2c5788cf11591376e5578983140a0d126ecc82b0edd375e26285e29a7728045558a1a92ef2b946e78976938b271469d4dd193062a4a4e2c9c515c9270e54e89c29b9f271469dcd3b160a22442374db595262a5450f4d3b88de182455f801b0c4e18b43178ae115da2b7435685e30bce131447d88f702f20b4c03549c5938a11ba4c0caad130229f43ee49c58c5a2bb42238dbc92ef2b441b48055003e007408789b7131628046e7841b12ee0d124cec1a508c525de20d89bb1306287c4db898b155206246da8b051ba2106c55f8ab900a62af40008ab708e611dc1f182db15aa04e44e28977133a01cc2c48d3b161237564868599121536ae49d8dab15d9373e4db898b1402373c4578b091ba710a41a24dcf83120d0c6da8b051b9e374649b846e9b9f26ec4c18a1f025e11cc1ed83e31b9b0f4c56a4db5937e261c54c89bb1306287c4db898b155236d44578b091b8611ba6e5c073027626746e4ca9f1389370e49884771216232418088290f02224c57e8af1101e221a6dac92708ee0b6c6da810382062c226dac92700a62af40008ab7121a242c2cc8073133a25dc4e2813b0d9235ce576844792ae2bf2081c93f15f90156068810300aa036c6b98ad915a206a455f8ab91b862bb46da841b088e110c2228b09010e35ec3678abf1572006c497890d155e260c5258893112a225c44885f115e22b845668b0509ae10141c38337066a02fc063820303f6006403584c30a8e12c26dacad11af62b645688dbd157e225c5668405070e36d424b833506b6256417682c904b20c826e3c95915f9370e56c8ad11af6370c6de4dc59ade24326e1c95b1b83225444b8ae1159a1ab46dfc40511f536f64488b049b7717c42cb89089b73258c57e4db793162aa44864db5880a0e1c24d4d73836e2bb402a80db15a204bc6b98d7b0836225c4488dab159a2c14584842315aa36ce1fd83d29b630ccc3ad4d958b8a222a6b9c05501b62b440818101025e35ec0db8aed11622c244498895112e22444988af115c22b3458286ad116a365457a8aa913162a3c4648d7319e536be265806a9b5b26144f44dab957e006c4498895112e22445788ae1159a2c1435689411ab723ec47b840b081a356a6d4c6f70aae1a0202acae500aa11ba4d8c4bf0bc5015602a841b15ca04bc4498895112e22445788ae1159a2c144d88ad9080a369c5848d0915aa10cc6b34da7957e006c4a18da591f623e435a86b71b47206c03549b195ca26c46d0c8af161126c60c4805300022adc2118429027203944e28a9f1361367e35a88f695472a94551405595ca015423749fb9ad627ea6bfc4411a1101565728055020604046bf8d669b3b24bc6c5c6c9121935fe010801d1afe2b244598af50f16094c4f18d87931628041a24d7f825e22cc4578af51612)) (q (ReplayFast.packedGroup 6 0x11445b78b670c022dec07c86c70c9617cc5cb8a4f06d629ac50483469d17225c5b14e8994d629a2710c015029e3882743c09501260e8c3258e7c9d0b06dc71c8e4d9cea1c5a71fc36b070239345b38b5b01d2031471f4e758036298a71ace35173639ec4528e849c6b39d471a807900ea1a8c35687029d0b39d471a807900ea1c2434c870a9ceb39d4741c8a9172d3a0642f87e49ceb22bc73a8e7f91222e6a73ec0c5025939ee4488b969cf31eac73bc899170d39d671a807900ea1a8c35687069ce702fc19d40f1812a024c1ae836b07022d9c5ad80f10c6e04aa738c3af018a0eca4c2ca77130a281c1a24e6f91262e1a736ce371ccf1eac4508b869c6b38d45bb8e67172539ae04c8097111a23bc4444e698132025c4a8879f1119399e04c8097112a2e5c4a8889f170e1eac6c74e658f32217a731c1b70e2d398610c87689cbf2abc502ca95140939765578e5b952a29d272cc89516ed395e3cb8b929cab10cc4884e498ffe218271ace3500c2017436186e50d8138d65bb807900ea39245bb88a51c69394e5278e5194d62822727c21916bd393604a809306ba0e040958b5a9c9723d424e49fd93fa2a4a724c7090e161a74723c89b173539160f6832a9c871eac5c94e41913e2e1a71fc095012601d458880f501f60e2c0964e3d80362a3a71dc80f172538e606d85f29c6f225c5cb4e35912a2e5a719c099012e20fc3ff888a8ec324cc3b04e318d4619da717c3db11fd38b65728b8a9c571e043cf8e1917153896030805d1c4938a634e88fa9c4f255c5c94e258bba1aea711c9511c1138862ae86809b17108c6c54e1f927e23e270ec93f11ed288e55a8473131326245114e1b91562d9a70cc4e31c2f20ac3b34e1592a22e4a709c6cf1211384644c8b9a9c1f257c5c94e0d90561da2705c8290ed11d263a48e0991262e5a703c0db1bf710741a349bd84321daa4c5cd13068d1d266fd8b5f03da2d8c0f48749131626f45bd86351467227c5bb49bd8c12227c5bb86470c86192c5b98b8316b61e4c020889917360ce40568335080a2dbc1be81b7021e26f44c28a330a26138c702c8a7171537fe0868a0194022aac4db498b913e262c5bb863516f5262e1d18b5b073a2dbc1c68b6711ba0d743a2860901b6227c5bb86470c862dcc5c18041036e04344db898b148e17cc2fa86cf09c62e7c5c58dff1725380e0d880b1021125d654f89749c0306d468ccd1900e537fe04c809700c2017c4228d63104a22226fec0db069137ee5c981e91bf526fe41589be9bf7025c049889311422e5c5b187b91bf30e8413f4df787ba11ca6b1c099012e24fc6b1498f931e016a6fac6c5122137ce4b984a09be312744b9c959172525c64b989709bdf12845b7483980e620e44d18a5f151137b614282890cce198c09981370a8214ec68a4a39953a28e2209c4ad0aea134a208c41300ca10426cfc9591bd6363440a8d9e9bd723ec47c86b71b4d372e2e58dca9b1b10246c64de98afe15ec3aa4de59bca379e358881911ed37966d188f711f21acc6c64ddd9a7e156a6e7c581099937362c084d28c77025404c8b7b170618ec3a04dab9b5632b26e1c4071032206c6e14dc7880e205c40a8dc39a3e01ac6e0c40911f5101e47b88f9080e347a6decc890c6a31da6d5cc5d0f262f6a6cdcd9b18b21e4c5eb4d9b8f0a1e1c5e54d1f8d52347a6ccc5a90b3a22326cbc3a5039a04aa6c3c64f0e81361620283369ab71bb439c4127818a19140934d5582ee16146ee4aed85f609f256ec88f15ab0bc44424ad185a201aa564c22904f52af65458a32941f13242f649e98866014a4e2c2cf00d526fe214890a930f35543b349839316291c2f848fd9ad62a823b0c6cf0b1f10a4486437b8d9e014c170cd5d0be1040e54a8a4a80372aac5234003859e0ce2000c2e116020dec1708b0111fa00044e282e10206036c06c800315b22b445808abf00360e1c449889511222bc45708b05080a0cdc19a80c7040601ac40c86b511fd000e58088fd15a222d457a88b116122c04449889511222bc45708b05157a000c2c78ac9151e0e24100898b066a283c1ed83fb15aa108c1e045918b661cfa223c2010f5e1d5a001cabf0036000c57686ad088e356a001c931003e00740db86cf021e26dc4dd89bd137e262c4c18985130e291c5548a6713d22a642f8805312121644464842b15ba1d840014d67902e102c47c4d61881a102c6b04ae589c61d9a081c2e11602225c57281031acd356610087af0ffa1d5a2c7c8c91b56366a237c58f08dd040e56682e11602271455f801b0206356456c8893112a22445788ae1160a10146d24d7b873236626b0c81500d535665728abf115e2c24449889511222bc45708b051ab206a40db8aed1b0a18c4356873d0e86178c47b86ed0996203c2e84d5992620dc400f801d021e35644e088c913122a6a081c10315b235846e38b049ae70fbc19a4d6185c23792081c2e115ca37945828d61124e0b845808371138a007c00e810f137e261c54c88c90206356600e801f021e26dc4c58aa90852361c48587631ab135860db8d7294c329844bfc07312fe2692170cdc105c133c61f283c094e329c45558a2e95fb20d448449eb8d8a24324e2cd7b1389279e408806a92932a6c1298341931227aa170c8a915c9015654a89e6800301540c480d105c2036c5688d7b1b86) (ReplayFast.packedGroup 6 0x26ea728ce93156128d67288a349d072dec7488e829d1f3a3c0304a0b944a282a749cd330ecd3a460308e7f1d1f1a8c72c4e6b84021d6a234c20104e902261d2849680c338d404c809500ba018423480890d761b0471387408c771784092408981122e1c31d8e089cd317c43b38e679a662932724c09901262c4403c85350a6e12ec2824e159ade24226bcc099012e20a4415888b0ffe2e3a31dce251af21ab45c18b7f0d92240c70a8b931cd2229c5c58e6716de24cc4848aaf152a29d4724863b1c35392604c809700ee01e47358e49111d18ee3c087b90c75399e5c988a7120638546bc89ef16c6026404b8e8f1cce223a747c097012a01dc03c88f50ffe128443088d31cd539a604c80971052222c73487ff171620ac5c74e159c2a35e2727ce5d121137be0928b5a9af32e6c0448e76948f18bc464408980ba018404486bf1c6a026423480950e82291c5cd4cfd8f6235e2549c7ad1725291e4488b97136b25745c9408988d22dfc71a8099012a02245868b9719fa249c5c98e6b136a1e5c3d687af127e25643c08b8317162dcc5af8b9f16de18a4364837f11922a4c5478a9515562abc523890d1bde2adc5bd4e4b9c7a23226f7c4291b1f22dc5b34cfd811233f45c94d798132024c6bc4cfd8132025c6f74b0d934a2e4a31dce4f0ed102265c9882908d22dfc71a8099012a01740308683101e18ec3e5883f107a2e7c5c589a5172e26d45c186bb011218a45b98a778f5a25ea4dac9570e8126964078099012e2544398c7ab111d02263648b0d012e024c044892f12122abc5568aa9152a2a945558a751526295453187130e2e1cc4464835d0ed21d9c3318667041e163425385670306151451e8a19134a01cc10b8b5f0f5e09f2398c7810f121d542648b728c77203c414846916fe026404b80950126017403086830c761e5c4228755111e2e7c493895112b2255c5cb8b6f17061aec36484c90bc224245b98aaf155218a454a8aab1526298c38b81b716b604b41ae88c90f2a225c5af839f16c518ee40784691c6a026404b809500ee01e4430893f0e82223c5c187ab172e3a2c4078099012e24fc44787ab172e1eb45b986290f5e2d7c3c08e1f080a2dbc49d837f11922a5c5458a77136a363a234ce3508d21c343988cfd0c7614245cb4e2d84021e743ac4e2b8846242a6f8ce69172533f667e8b9700c2017423486430d8219445ad8b770e6218245bf88a316c627bc5b78df11c4b22945cf4df18db2386c6b1c0db06d238e42148d399ca60d1a4f7c097012a0e744f74cfd8a1211a2536c3471a720d124cfc99f00e526d641488451c59237627185f48e931e5c3aa460181a2048a284c891112a2e6c3568b7688d318245bf8095012601740308b830d761afc712860111ba048c31b86490c960d745bd8b73172e1b1c2348b9f1ac61424464889712762d8c1cd8b6e8a132a3c5558a470be2138c4568b8a88d3192c5cb863716f619245b980fd08d22e4c49786830c121b1c3a48053031a24241738829161a0224735878111922a445478aa51556295452386630cce17c42c980a109c601cc5c589a10a122a1c4ac89b516de163c0714749955e2aa454a8aab14962a4c53185f11192143628687128a1324bc3048099012e33f43c0879711922e1c5488a93151e2a9454a8aab14da299c5578a470e2624242f885091052222c3f787ff0e921d2a67ec099012e223c446880f10522e1c484878f157f2aa467e88c891bb2e0c55f8b970c8e18d45b98b7b0d8e22945c988a712a22e7c3048099012e2e2c27185f1149a293c5458a6b14ee2acc46e8e6b11161ffc7158b8e91bb25445cf8099012e025403b80791052218448489110ffe24cc20d888f16de237424f4d7b901e387a55fcb93157e35ec5cf4d8f915e2dea6bdc93f0132025c6bd8893170e1eb46c74d7b917622bc32c4abf96b6176c5c186090d061b244978abf0c662dcc6f88a951526225c5b18d7b14d229ac5598e4a9af7025c04a8717172606dc5b78959080a12846bd835d16be3a363ca88c89c9724bc3648df1152a2a4c4848829172639ac3c088c911260e0c5c387af16bd37c64978099012e02543418a67155e1c5c484890d172606dc414841b16de25647254abf970624bc36488bb16b618245bd86591be22a545338aaf157d37c604c809314962a4c2f884d70a621e04464889307062e1c3da8b5e957f1b244978717036e2dbc029841b012e025444b8b63080a37c2300c60900ea2c4434180d1157e2e7c364846916b618045bd80f9115617cc5cb8a47149e2aac5358a6315663a32234c6c90c122c34044868301fa18dc3258b7b172e24bc2f98a49148e293c5528aab14d629545318a8f1566199c38b871300a624245c9815b030611bc41482e71cd601cc3c089a111922a1c23489d303713a3604b8095125e014c38b8897083606dc5b18b6f080a0e1c24b4e4b9c96222a719cd5f0e2d37be407888a957f1a0c7468b6b0c022afa4fec1b712761c5c4fe88c89ac71e043c48b8b1ac62e4a55fc8b116f61b1c0688609161a025c04a808900ea2c4455f8b6701f2192c08a85f3172e29245278aa514d6284452a8a09172624fc7198b8f1bda3a3c1df834707b60dac6f74e8f812e025420d841d093e2dba746c07516223a3445288b1115e2e5c07d80a91b663a2a746c0d10c1201d4588841b0882))) (q (q (ReplayFast.packedGroup 6 0x62529cb470031293e5958018947f2c7400c4a3b962a0062513cb430031289659f801894332c6400c4a1596460062508cb37003127ce588801893e32c3c00c407d80fa006203dc07b003100f601e8018807700ec00c4037806e0062016c02d003101fe03f8018807300e400c405b9432016a039ca5f00e52656543899492f32a1c4bc4005951a00124d9ca8d136526b654689ac93db2a7c51d49db953e27b24ecca9f13b126ae54f89aa93af2a744ed49af953a26ba254ca950951077e55281de81472a9405149d5954a29524e6caa514212666555899893972aac52942e9944a0ba20b4ca2502d127065128a14934f28944e0459b94d6166a4d1ca6b14b126865358a4e857f2a2c15f459b947e166a254ca2709510ba64f982e8857f27c415f41df93ae077a4ccc9d503bd06464e6819082d3272c0b440a3934e028a039c9a300e526564d0807280b7266402d49939326016a4bcc99500b500164bc80049a9b00ac6a64d31806634c26aac0951aa938fe01e8ebc9b8f25646e34ce591763392078c0f11c7d2e3e4078b8e9c93191c7244e0386ea380a775c931137d13b61d58ef686130eac7754307811e0c220f7c08f060d06e604681b8837b02340de41bb811a06ea059c01f0165008601081ee81cb00c407240e38062038a112c0330449088e0198222844f00cc11344eb806a13b225bc03509d5008e01184b68b7702442dd45b9812216e2021c01d00853be64aa8ef89e730e746b94f35812e3cd2768c3991da13aae04c8eaa9b9f00ac6e74dcd805637322eac0990ba9141601e850489fb00f427e4501807a1402281c03d0a0513fe01e84fe89a300ac268404b806e012a2ebc0990bad173e04c85ce8ba702642e945d181321742064c0270191033601380cc8197009c06540cf804e033a190c09706410c7e04b831e864b025c1924327812e0c9a0e7c095039d075604a81d4808f00dc02341d7812a075a024c0370091074604a81d081e700e407940f5807203d207cc03901f103de01c80f6848300ec120423b807608ea07dc03901f5133601584cc8647025c191420d805208320e9c09503a508fe01d823e848700ec121423d807608f2269c02b09a5133e01584ce89ab00ac26a420b8052082a103c029040d08260148208840b00a41024edd812a3b72778c0271de137be2ba8dee882700ac2094f378c3a38e279ac2c106453cce3298bac9e6306dc1ba84729e5f01140954f2d8aae19da795c3f51c513b6e635889318e53b4e0e687429d9b3b6c638831d1d9a2ddc5718ed318ea0fd46aa84a09e5316bc2d0888c9e4f221c2d1888e9db3155c42787e49d9b3b642438ecc95032a2c5404f259ad62422791c04502593c863f0867e93ff2a544ff4a7d954a29f278fc16b09353c763678efe9e370a4417f4f19900e1f942ba87549e2f067c1e94f158b961cfa6aac8f91aaa23ea789c801100601aa788c29907a1266e4cd80729e1f152c3f24f0d858e0a92785c89118e93c2617382e506893c1e36a890c9e0b078c1e8499780b6297c4cb4f038db217c2780c68918cd3b4e44c889d1da53bfe06d83630692394c2fb4ed99db23b6e1d383991db631ca77ec1cb093925d64ba80049df70b7416d83449de70a7c1e84ed99db23bcc7688beb1d9a12641fa889d18e928a654f8a289df30fd447c4ef78f7a3bd632988de9de73b64766849907de3a545f54ef1814e05b40674eef808a048a776c1e507a13bae022865302553ba606d8bac9dcf357471c4ed585860f42766cecd1da93b9641589089dc70a841e84ee1897a1d5276fc3ef09353b760c9816b03a13b6e44b8bea9dab3b546394ed9863a31c276bc9630b9a223276ac893112e3b4e6358beb1da308046b94ecf898e1d524f3c3d907a205bc68d481f9026279a40ec81d00d2207a766c95f18e13b2e21983c09d93341c4858ec78846300a762c06700ca2082761c6a311f634e633d867705a605bc69f806a88bf036c69c8ebe88bb117c040845c9d831b844864ebf81b6186c2fa4a7594ea2a54557890a9d7b13f42cf85ad11113aee17b82a49d731adc35a806a9d6f1ac4359806a9d6b1b3438d858d0be13ace0338069081d3ac60d284609d5f0ce419a817901953ab601587589d5715fc2e74ea986ce3a9e20e83449d4b07d43ab4ea3843234da750c78d1d3f08644c28766957300ec55c4e9d804e00ac2f44e9b8f561d7274bc2cb081d3a564518e79914231aa73bc6350bcd39065a780869c4b22944578c849c3705bc33f499b953a266a6f7c4ad0ab9358601381791b4d2e3e5798d6117e52aa6013802b0bd529a65f988a318d5292e5258b9293df25544f78b629497018452586a31c822dda525c06117363a5c34c8b83149624ac7124a4b9726018474b869917062e6c74188a717161a0c52586090c96191c5ad8b731cf2138c5cd88a5173e1b3c554895f16de06dc38b8a6914d62acc2c78e1a9553026404b888f171e39da525ce2517261a0c0308e83114e3a5c34c8b831d2a1eac5c585ef1c922dcc27186130132025c04a80930d9e2e3c447888912be20a45b78e13155e2aa43aa8a95155617845258a630bee1c5c06881b71bdd2e3e36787fd171e20ac1708e129c931edc7244e99841e1daa74bce93173533f63238cfc9d2b38445c34a6f952a29ba749c89b16ed3a465bb8b931c83269472049bb952a) (ReplayFast.packedGroup 6 0x26540dd50578aea19fa82ac7570eb61ec42664e51906a13847288afca0a713242f45051803628ba827c8a711563042826c9cb14c5412e211890ca093167c2e950478c8e3ffa822c95512a2311a4e9c9d30ced410e3fe8754a0831d6c81fcabb0fd540f63cb880f0ead40de3459036a077108c81cc3dd1e6140de0998666a06b010428949d3833e19fa0dcc1b9132b26544e9456d8e3615b438b50338ffe32b2818c16d014e0322817c9cd143940b640288fea05710dc21a8cfea0530664384502788464082812c7810f221e545f9897b17d1408e2b985cea0430f8c80fc1b708e540765b1800d0022003c51f4f018d223c0280dc177025940660c681850219405e0078a18a02b003c52c5009a012305a7d9c9cd07811a5634a8fb2a0271edc63850118636127a807c31b111d40364158cb8a01716d438d50098d9e401e45b8c84803f18d43258bae803b007c00e8001021540162a885cea00713243ae500196e23ffe26485e29ffb02842f94dbb8dbe36ea7fdc6df05c22bf27fcc78d0ed93b0e35188f711f63b0c69c4ff791f623e440d8d1e9feb32747f9c82b193d3fc63d688869fdf07941514fe59fca343c2034fed989a107460d4fc5972e2c0c7e24feb8116023c12b4fe98ffe331a6a9cdd114250a3609d8d5305193f9e62087ab188d3f963548dc09fc7203c5a44fe195e6203c57f4fdf852e1f9a7eec3dd035e11ca7edc19909393f66008800d00753f5e3fe87c69fab1f5c2b487dc9fa71ff47e54fd18ffa33227e7c8090eb53f3602085169f971e5c3ab4fc59b8e331a761c4091b1a34fc2c1867f1f8a17aa69cc8fb1a7223da70dcd0f11f12aa635188fb11ee0b4c5548ec31c36201440c806b02de05e433f85eb1f93169c6f74fc79f7e0f0270dc6a311f623dc1698aa91d86386c0bc806b1a7e19fc7e2c0a71e79386e16986a31552179c2f586470b06133c03584ad1c353f0e4078bf89f8329042dc4fbf93822ad27dec7ff18e11a3e3478fb297132e245a08d189f771e5462b4fb9842e084c6804fb78c6e178a7dac6871f6716dc3894fb18eb21d5416882049f5f37a42e7422784ae09540ed82269f5b1b246504ddd900a377475c88f69f5708647064ddd903623e416782c50eb61f9c3f584c30b5237727d4c983151d3e9e74487129f4b284c52b8fa39bda0efa7d0cfa118d2183462a4fa18c16184c6274f9f9aba24227cec4e318b93e6e3cc87ab196d3e660298f311f2f262455a4f9589c639a27c9c7ab0ead2b463ac8755166e20645684f918752237a7c7c433068d3e3655689089f1738e460a4f89898612c27c3c797198d0afe21b84351a3107ae0f583df060a0a1415f4d15826e34527c2c091011a1c6a7c0cf810d6e1ad46878d8d11f13e0e64d8c7d0d8e32325bfcb7f002200340078a109b93372409c42bf8fea0afa7c0c8f711f610246874f7f97de1b1c5f64dc99b9233fa7becf7d06fe0ddc5e14f7d97920de45f3436586ca0dbc1bc8be286cb2f0c1b28bc49ef73dec7be8c8b0db231ea7bec6c90d9e31e27bdcca719121b1c64c4f7985261fa27bbcca30d1232527bac5a10b5614d27b9c41d07c611c27b8c2a113cd3dbe20e83c09edb148c29388889ed7224452c4f69818e100c19b4f6781b617da7b2cf65178a0e0c5d24f6586e20dbc5d04f638bc212b433f4f6198261fc46074f5f8706010412b4f5d99661e445f04f5b833207427acc81f00d63d5e265875a9eab0bdc17d81e69ea70a8478987e69ea33c4c3f24f4f810a169c3f68ac105453d363c889fc9e9716ac2d384b09e93068c07c4f478b4217527a2c1b70e313d0e2d585049e773b1c79d4f41884610cc6014ec7921a3bdc7634cc5998a1fc46594f3f9dee305279ec19f02a13cee60e858f18013cd665f87f119593ab60148eac9def10cc4864ebd8b5e217c6f2c0810e111c16014802706711c0638280830e012d5e03f807b0e112d4e43588730fc92d3e729834896572cac5a5cb4b0c5218bc5d94b4b98aa18b45d54b2b99462ef43158c5e96432cac5904b47834603ea025c09300952d0e5a18bc506d22e825a1c37d06ce2e9259fcc9b0c5a2ed2595cb2b18f618745d94b3b966e1afc2f14b378bd205ec2f14b0f9c6a1a845874b3386420b34597c2c10fcd2cae30a862d175d2c9e52f861515292c8e25684bf16292c1e0098b069643328c642861717792c765f88bed0c2a2fea58cc06702a12c563f28ac1104d2c463ad8abb83c62aea1cbcba3072e2f8a587c66f0d4a2b040354b07817e2bee19c8337059e081a57bc5590aa219bc26785e295d710741b3847095bf15642584ac18fca0b1c3f64abb85860812555c41d06ce08641a28d3b08e12a9667d84cb0ab61f9254fc95b1bc92a764958e1280332bfc00c4a9595ce2a52546cae315192a2e56d8a8a950f2b4c5434a6b960e29aa52fcaef14bd29665818a5894ab2c2c52a4a5395f6294a527cadf149d28fe5678a3e94772b1c51d4a2795ee289a512caf3144928665658a18942b2b5c50a4a1195d628424f9cac313e527c656089f0806f009401b402d957600b2043c2eb1e69012e012804a808f00940234049804a0122021c08b005e010a008c011010d003e0078086801b003404340199696006254acb3300312a36597801895172c9c00c4a8796420062535cb530031297e59d801894b32d3c00c4a5596ae)) (q (ReplayFast.packedGroup 6 0x3a7454640258a862b6c5698fe115de4424585893308522b1c0318ae7156a26240124ae795a644dc573854315b644245858fe10ec22bba031d13715ce3f8457791091616150c56d806315a52b1e0058009000e441c88190df158d018e5028aaf0ec100965698fe122062b1c2a18adb06be018c0138025068e03446fb8124a10b0344842513d88a60f42899c2b308e137de0d481d3032e064c2a18adb15a60d7c0058009000e11cc6fb83db226544ee31b85e8a26f440c563800b0012001c4519137151944e614f83d8a26f18dc74e513585e61f9a899c3d3142944c617e8462a25f0a7c22983d8884f0d7c21380e1068d36d66da8472a1db1b7c26f85f09fc33f848765085835204926fbc35f083a37da7f0d103158e002c00480070bb242147f05125825204b488ec19501f5440e0058009000e440c8835119927e0062881c0070012002c7f080070016002488e854315b6440c5778ad300160024003861711462a3488c8a110d8e358c4528b0aa21f20fc00c5103800e002400591031fc3227453545438016002400380290a8644945818f39147e44bc53591030a86001c004800b225e29ac8928b0300523ce451f910f16162b4c01580271fc217a48764fe195de0024003800b00523ce451f8fe1152a18d48764fe18c120fd44aa88fb0d060024003800b00523ce451f9131158e192c7f08ae2a2631b3c0058009000e0d8c06d88a3151a446450885f314922944505834713aa2b5a897c009000e002c0148543224a2c0c79c90eaa25b042c5008348a2570864894c4e31dfd449e4af87b711bd44962a180270052225c56783ef0675448e418899aa24300ac01487810eb1447e21c80d7068d446e01580290f5e1d7288cc02b004e445635185eaa20b1b244868ad78cce106c09783d2942f25e450b454380160024003854314d62b5c88a5085800e002c0048a8d0c8a421256bc0070012002c2a18a6b221e2c2c5699105147e4464577911b06c62b5c88eca9511462a3431a8e9ca237001c004800b0a8629ac8828a3f158e446c86fc64b21d93f8647c889f1fc12b5e56b84330d9e437a88dc027004a001c1d488a9025a04a40e080faa2330024003800b220a28fc881c8a3001600240038a8d0c8642122a1c00b0012001c875800b0012001c8818f6a88f70ce423d833a894b12942a1511794160d2288ad11514b1437e30b90dea22b0024003800b220a444e44b8a3ea22303842f9510fa2122b3c0058009000e229452c800b0012001c882910d912229aa885c6ff0ced44260058009000e2294883c89714b1440e0138029220544160138029080a0cea881c39d067144061f783d09fbb10847ee50ff886e3c1a87ec22f08860d6a87dc29f0fcd43e60d2819f07a9423e847810aa1ef1ffc00c50f58c22358a879c12d025206540e950f18ffe1f92877c8a1147d412629990490a6d43b64518ae2a1d7227451f50e98f560062873c89b14d543960d48716a1c7169c33f50e1914628fa86fc0db068e28244d08e38a1bb06640e950db92661b3c79d50d98c62179a86bc809100e01aa86ac3a321a7031419b50d180ce019441245f58bea433e733876aa19b138c3c680410ed6432e538851488d7086406d84e30f1a010475f8a4d14a236b44d38a0b04aa0434235834aa1931edc29b50c389c6186c0208ebf20a214526d2c4e709d234026a7c40b081a01aa568c8f911ee102c2068d4e946b229c45588a91912233c1ae8ad1217228d45e083ab075231346d288a318ed271647c88f70eae05f44e24da5997a306c5f08219173e2c2c45090c31966318c271878d0ed629ec5058da5068928d685c8ad1114e32f44558c1b11523224467835d173e2c2c51a8c4d1142228c8618cb318ee318c271845f1b4b107461a8da5218f0ff41ff8eb900d6160c47b50c595521a8c47d88f707fa0ffc2c1806a946b2b4451a8c63218722844518cb3099231da860c1470cfd28d64548c89114e32f42718ad1096622ac60d835d07520e9c5e08be101b6186c10c878d00820d2451a8512a17f173429a50bd8956141285dc5cd0e852b4685c88d311aa2e7c58588a1114632cc5688c76a173227466850b787a60f641628418a16b0f4c16283d8a167064c39d4f0d87a60f5c17a8f0ca16308043ab4af794c21a64818867b15ee19fa857c199039d42b65c1800f001a297a855c39b1ae503ce0cd80f2a1530d1c1718348a14f136c2fa4daf8bce17a40be8dae9a973da46a550a58e9e1d442c350a3898a4172850c00f002200e26adc5c51ab5427e317861b190942762658748a1371b6463e50998b961d0a84bc31b111542564078c8ca127255c47d5091821a423e4d38a50a11b073439e508b85a6103a530c6990bcd1b8e53086e2a1131acc47d50879cb62b92756c9610c9a38d43d88ead153e1acc6e04da39032368a840c1730e8538d671a9080a10b009c0158ae30d5a17b271ac095013238d43a150838d5a179a840c09501321d0283fc5b30e8541f61ed849aa0f70de41b98c48a0f3190483bc6991ffd409e1be9026a0eb0b7c1728254a0e7095412982b3060d38be3418e2ea0e30df40db8476a0df084c3b4506d895a41ae2ba84cea0d326ac0595067a06217aa80fc423203d41964ac8bf8a0c71e6c4bd506189b617c282fc4c920bb18cc2f1505b8c6e179a82cc2dd04a9265635185e68377) (ReplayFast.packedGroup 6 0x34947298f6680c326d45cb80611cfd26d64da8e34a3971b6455b4b2389862c8a8e4c85f0fcd391e00981509c6b391c5bb8061173638d43218e7aa38f0dac1a551c59156118a8e1c0d90dc217ca6ddc01b1ad636ea8e0c1fb0675391e0308e469c4f07a412940619c4e0182748c4291a4938ee2ac867680c301847488e3b170d3a467048e350c863a42030c8f70d3a01828dfc897203946f615b8470a377250447d51b98d4601828dbc14f07ad46d652185b8a36718647ca51b19a662ac454e51af87b60caa8d6c9511c2146ae0db8e32961b2c345cd51a9829e19fa8cfc8a1203941de776823a8a13227480e4095812a2e2c2848891112a224c44b8b9b16ee2e1c5b190770eaa1d5c26181fb13e602fc2f3899500c141de4498b87112238ec5cd4e6f825a04ac05280fa8a13395c73740f18836243204ac099012614240788a8f003602547378df316e617c426b8a930a6937ce00d8ab6812b240c2f78099012a01d403c8df281e3240c2f78099012a01d403c80f11be7183c30a861916ee2e0c5b98893170e41dc38580610e7503c62f791a9233e025c04a88c9112a224444b835d16ee2e6c5b180f116de10146f951a98ebe026404980790f021e248d18b728a131b3c5c180950d8a0264284873aa34f16e438d51a5818a179a8d1c535217a14da8d0c07313c2088a8cfc927125e38d45c1519d900e13043f285ad0961466e21d919902da34228ccc387066d465e18e8886a32b0fec1e8506b99f641aa8c9cc01186a3eac616519182f6373c00a80ca95d71074575918fa05e0efa8c6c2a10fd5461619c833502f246128c5c33523130fdc1fc806aa30f0ce419a87570eb205e42c1918585a601aa8c1c3d307b205f4162806aa30335443b3517f87420e8c02349a393462aca8bec2fd08ca020c42e517b8b0a05f403546b3a2ee1acc75b8da722f30ff447c4dc98cda198c0c581611b9145de47d88f707fe369a8bacd0f081a23ea8b9c5eb0ea60cea8b8c2870fb945be2e686410e7145b65b3800f001a0044543515982fa45641628d1aa2d71a6486c51699216375401582df19fd459e8b28c4b126233428b2c929126e31328b1cc4b18663a9c60c51618b9a258c3a1515f817e031c0a950e3a1c619ea51dcb5b001e00440068a3aa2bb0d7c1a24693836a1a4c38b515b82f203228acca4b1d71455e6918c7e95a3149c6e74007800e2b42862c0072189431e00390c69a97001c6a54d4f800e353a850c0072141368e0038da2a1af001c86b4e1b800e386a7c0c0071f01271600389c49b5f001c6d74d39800e34e27fbc0071fed3f960038fe4880f001c2034fd9800e3f62761c0071d853d660038f589bbb001c6ee4f53800e3d4a7b8c0071ee101f6003807c96af001c5ab4f51800e3d42587c007161d01ee003807a8073001c01c407f800e01fa01dc007007500f6003803c9d73001c75c481f800e207a75bc0071d6d279e00389e69e27001c7894eaf800e3aba6f5c0071bd5369e0038da69b3f001c6cf4dc3800e370a54fc007153d36360038d8c9b8f001c6e34d1f800e347a6a0c0071a8135260038d489a43001c690406b800e01aa68dc0071a35343e0038d0e9a3b001c68e515582fa05c41ea5153912628928a8c583099d453e36c8908a29b1924064514b8c9204928a4c5750ab50c8e1658322a28f0c0413c514582de05427d1c9cd13aa3e8a8a1c2ab05a945063568d709aab355400c513f85860a8a6aac40512b2355440b88f8a26f227c5124d5592b210146aa88faa23705cc24e4d55800e35541ce8a5913e6446a89ac17703a144860b88152a2373ae48864d5592b210146aa831d063623e44078207066935560038959080a35542504469873211a2886c8951519442619b833b0742081a883c389040d440e3678712a1df250447b4fe1839e1cfa74dc83d0efd37de44a8a5895e71eb400c4851871e0d6a382c0db0211009e3dc88de804b214487d400b833603d2004c6c70be1001e003800b0012009c57990ef000e002c0048705004e2bcc012838d1d392bf68898a588dbf1b7c57e4ae795ce08f2581c7bb00312bfe15187e695cf0bec89a4adb8936125c43f896495a71b642f94acf8b8a2212237c46f0b752b2e0d78d188e0b009c5798009000e002c38290ee958f1b644864ac38d8e17ca2c8c67705c716bc3f2402b830a061c4864029821e14540d48590804f00ac01482e31606009c57f880f1d35009e0038009001629ac1718b0321d6009401380290a870e3419c42e380160024003801900160024003802b00521d6c407910c80c70b8c16d8470804b2b0c013800b0012001c0148025159e37dc52c8aff1fc22bcc19d80631596446c5c7910c80c7002c003800915b6289c7f08af315ce2b4c6fb8a5900c6182456391210a8623245478d111a452b6e7f08af315fe00ac01487970eb1150e0058009000e37dc52c8fe115e62bfc2a18adb005600a449b8a6b21bf203c3ad4fe1801600240038df71d3b224c52c458d8b1a16ea573c00b0012001c6fb8a590a862b6c5698025159e107450a8ae7221937de0318027005200945678b0b91aa0ce2577caaf01b628141a54ae7804e00a4571c3fb06752b1e0128acf06ba1c12031c02500c62c0c57f800b000e0024567802700520cec561802b1d3a2b8c44d889f14d62bcc5c78e9a80c7002c0048007112a)))) (q (q (q (ReplayFast.packedGroup 6 0xa928f5c05d0aa201ac34f81410cf547a600a80f49d27066c74951e78e7a21dc39d51e582e6073a8f1c1a523c3067433d51b9828e0f5a8d9c2990fcd46764158bf6a27f1eec70750fd9abe014a86dc93f17f143363dd888ea1430c3c445509d834a1cfa81dc1a10155402e805902780ba09c4023502387563c8a810c59d2045407e219834c9fdf039c03d4fd989ae39a27dcc5670b713d7e116827a939720ac6f848399ad6272c48689090cc60b9c2ca88389e9f01743db85cd0c9a449c39c83a9074e011c8648535095637327a6c5770ab93c060d0845a9d5f1a0433b817102a13a4e05481509d1f0da420e8b829d17017400690a08d1b3c04634868d19153a1e14d83d09d0716742b985d29cdb104c340867702e216043614e5982f2106272bc05d001e00440068a6a8a0b1414721c5330a6a15ec2694e37808a09fa707c04504f9380617d809580ba0252235c61b08d537ce23390da973f0dfc5cf4da586d23a424fec62d13f921661b18d2490af01740b6806a8d7b215c04288588d731ae403386bc88d70d9c2354d8f806a36925cfc62d1e992e6e0198fb8972f1e248d94b938a8e46725c5c61b21992e264999026970f24cc80f4b83927240820dcc08d03712bd657a8b8893fb0e044fe4b73902242725b7c93320751a3e30f868e96d716bc7a74b638f2a3d7a5afc38f21f92c363189082946b229451a4ab985e63fba27fc5a509fd2a4e0f1913e81e702a407949ef80ba003c0068011144d269602e800f001a0044545400b8152002a1bcc93f198d025e02e8ab8812b003c7ec4093802e081203cc2050eb501de1fa88fa80eb13242f5405f88660d1202ec07500be2e1c02e8b73099227bc02f8b8700ba2dcc549875480eb01d472c8b9680eb017c5c380931619018600981fb1d5d01767438b931d26017c5c389a5172e01745cf8e8f1c3901760308b83012e2dbc02f8b87172626945cb893b1d260de4283807700ea01e45af8b63151e35ac5c5809511fe0fec5b5904b1c561b14364882916fe19dc33d8def095a01743f34095972e018474191b90bde02525c5c05f170e2e4c4d28e8b172d2d7e02f8b87172626945cb8e9300ee01d403c87810f2a2d7c85891be96c701845c1809716de24ec3148b931d26017c5c388c9112e0dfc5b1844716bd025632a809496ef06bc70049738f56257c447473192aa23da04ccd5f2205025e4f789731c1e25cc02f8b870132025c3988b9292e727bc5cb8e3716c6224444a8b9b16ee10148dc897296f71b24344871296cf2aec1e8437986f2017c5c3875513df3a4c5c9437980be2e1c1bc8e43172d0de602f8b871cae2e4c6c78b7b1716138c0308b830c261e0402f8b870f5e3a4c5af837916ce0dbc4f78b9f1d1637cc464893512762e6c5b784051c3d37ce10c8a971a661daa1bcc7811b1e2dec5c5850700be2e1c3d7837913de22c45cf4b5b8c262ada4f7c0611706184c49786cf119237cc547437996be22ec5bd806106ba0de41bf838316c62dbc5ad88b1173e025432a90d3112227ba705c6cf0bee35740294d8f80be2e1c5c987ab0f5e2e5c5af8e0b06de363a705cb9300be2e1c3d58b970f2e2e2c3d78b5f0f0239b45b18e0b0bde3a0c8f085eb1cb147860628e589c17017c5c38e930eb607a40308b83172e18a45ad80411c1608646c74e0b9d26026404b825313c636b46a88a971192249c705888a9cdb39b45c951df80260322749c05f170e203c743c093173537e600a81508127024c7494a4b898617aa049c891172e292c03c807700ea142402f8b870f66025c0498df89cf70314702c39f067137e61008df899fb10a48ae4a4b9cf6292c7028b930ebe33f273bd11714f533f602f8b870f56026404b807700f222944668e76949701845c1805f170e33f45b98e8716b618ac52588a717162e4c3d588a51152237c5cf8b7b124e257c45586cf09c62dbc5b3858f1aba3d9a525c05f170e390c7438b9300be2e1c04c809700ee01e44528a4b16de257c4538e77911e22343fe886094972e7c0308b8306ba2d7c02f8b8719fa2dcc5ad8041036e22745b1838d16ce292c4db8d6b0ec222a45bd4a4b80c22e0c02f8b8719fa2dcc3158a4b021e043405680db1cee2dea743c07700ea01e47438508a3bb257c7c851db8c2a2b0a8ecc1e3040d285e1fd88fe87db285c1f651d78c92179a8eac0c50bd5474e15087e6a3a3031419d51cf873e19240628f229c130dfc46442dd88e611e416e81ee80bf017c5cf88a51c1147364ea866293df10145cd405f80be38224b9c9731201017e02f8b6f113222844f78b9a9adb0d246b682529d33396c74c51ad802a0322805d0c9217a14d215bc2b7057a11e2711c5710ade1c72708c6d32015017e02f889311562e5a519c1e1040d017e5b3805f16be28cc6f88b8b114e38226f8c3670f0e08643b48d7994f6282c6e94a3394662e2c70888291be23822519ce111726388c6bc49f391a2178a02fc099012e2e4c519882911262e5c3dc91ad1119017603a805d00be004c150815080bf01dc02f89f3029e0a8a73fc9330d92163a27fc4af09fd28ce7048b67085201845c189331466242a724c7ff11ed28ce5c98aaf0f7222a44538b8b1cfe1e145b98e49146539fe4538b8b11522dec72d8099012e024c57287670ed22dcc26b820f0a6a235413e4e3594c61c6a4dac6cf0c2e) (ReplayFast.packedGroup 6 0x5c26685750af619f42d883cf0a021ddc0f3496f92de0f2c871496f8dfa25bc45687c10f7e149498e85270e7239b298ed0e3098a0f3c0a3806b03e20b5413281e6a41f483c664531b9d2a2fe24b7c6fd0cee11044b786fd0106005c2a4859d0826133c3208a610e7647940629319998e4c5e44b8bf8a62b0ffc0355313828e05e41eb530f828e22a433d86fb0bfa003480a930f11fe4c464488e56a61f00348c48179203a179c986c8a315194c2e03585511ea14c263f388011e2646e68c491b8a60f0be42315305833602a407d530380ce01a420b5301913a2ffa97fc42f086233fa844c20107320cf254fc95b21122a7a97ec217105e1da2182c00f060942664b19098a5f7438c6f7867ea5f31a8c7fb88f7100a368c0b7817925ef438c33f8def0bd54bd6445888505d60b043d7831ea5e73d44789906aa2cb4594624892d199d4bc625c85310ae612c2977c06b25124a3a7afc1f31ebd361e2e68d86a5db1ebc91152eb8d8e18542f852e98c824b6a973c63723494b9631b92e1018a179c2c08eb91a9e4b8e0fe833ca5c3031489d4d158266345296fc2f904754b7649f927ca5b71e6c8f952d9833e0f6478b82c505494b5e4508a24a5ab003400c52d391f610246d152d1809209d2967c5e9166e0322966c5eb0226178a965c7270e42178a964c31104e94b1e2ac87e489f713ec01e52c580220062961c3eb08e54b060db8ca6a5770ae495d52bf85de222a95ec89f18ed424e47b926d21254aee0d285af05fa0c16006801114a90ae62d781a505fa003a12bc2b9060a095a95cc88d110a0b3418f4845908a253449252b78ab2480295ac175039d4ace008800d001e2a52958c93b13494abe00692ad801e0062955cc3b127631ea072c09d01c94aa62c2806a8b1b144c2c68516a54f01ac26585e2a54b0e0c02088c91bc2042a4a4c3830082252446452a3a2a217aa950c2c906414a7e2cf84fca53b191490485e6a53707ec19c5299840646143ad529789ea181a8f5c6eb23d54a564218313111136866d08718a5270bb41905291858e0f42891c83322454a364158b9691eb23d4946528f81820cda946c3370182369a945c87f10e60b52944c403080201aa943c58300d54a1633d8677028e154403552838d92185c6b14f1187fa3c428ddc6ad23754a061c49184a4ff49fc5d4836b174949fe1c08371180542be3a190af0e7149f66f5926d24f723e447b86b51a9d49e616282a69b7f101419a88f91b7e0b442c28820a4ef07d43ac5207a40e2422727c82b1c9e383293ac9551f0149ce1df82810fcd49c60f98334a4df23ec47b926d902a353a935c8a118f90a7614e800ea4d31ab48775267847208ac3e3526590fa1cf2931c3d7033a054a930c6892209497e0e7873aa4bb0fcc1f8806aa4b723fc92cc3ff24af0ff4035525591f623dc1ff8da2a4a71ed46ab52518a7634627abcda31ead493e49f924da49237ac925c3fd1d71492649f9176a37b0cd4738833a8d67255c3595133857a46f215cc2b92265491e1b382111ba528fe32485e3098a179c42b91d7097628fc7ff8bf30186055c0a88f3d1a72020c04086771bde343c14b87e711262fec4a8893d248b229c42f5243955a2734765524182a601ac0ce83fd247f0a541e8523d913222745f9523b86ba0ce41b252399082210c00651d78172475a91bd23717aa1e2c65452378f061e445eb515999461a1464a405d80ba45628bdc05d22f545fe02e917ea30701748c1518580ba46128c5c05d23151ace02e86b2a2ef01748bb518780ba461a003c05d000d431602e90c4a18f01748634d4b80ba352a6a7c05d1a9d368e02e8da2a1af017486b4e1b80ba386a7c0c05d1f01271602e89c49b5f01746d74d3980ba34e27fbc05d1fed2aa602e8aa89fcb01747f2440780ba101a761c05d1d853d6602e8f589bbb01746ee4f5380ba3d4a7b8c05d1ee13d4602e8f50801f0174007400d80ba0032008c05d00213ae602e8eb8903f017440f4eb780ba3ada4f3c05d13cd3c4e02e8f12971f01745c74d6180ba35826f5c05d1bd5369e02e8da69b3f01746cf4dc380ba370a54fc05d153d363602e8d8c9b8f01746e34d1f80ba347a6a6c05d1a99350602e8d409a9301746a4404780ba011a024c05d009101ae02e806a9a37017468d4d0f80ba343a68ec05d1a3944861eb83d1033a448291ac7ff0fd148ce02e86a50d4201aa918c6c7156d48be0ba90d2a45b0e0430e88c891bb186446e522b80ba353c47c922985a20cea80ac05d00224052720c05d0dfa1bfc72052278d8e3892912c05d1d72208a911c05d040242c43ac8583230948866658429188d487e6068219193948762148346a4371cf43a0857d0ba1462602e9188a43305f420a521785a60b4419e521580ba343c3f3521380ba01ac68f854d0ced405e02e8011202d484602e8d4f101e3b3a907ccc7126a3282906c937188d3c5e0d28f16a41713842da8514a413017435586af00d5481e72e8768a40b1a8433f52038852243a900c7eb0fca0bdc15151ff80ba003c0068011142947f648f87e4a3f70bd415151f980ba1a9c3548d4f1c3545d602e917511ed459e8b38ccca3ef01744aa8fe4a3eb01744078ecf138947ce02e84c91ffe1d543ac8b370b0a0b4403551f184321e343b54027874e257c0134e679cce17da8f7c5a5095e156a8f6c0170aaa)) (q (ReplayFast.packedGroup 6 0x133a132c239002e09944b7875127aa4f6c007814d034a19e46f78551054213343f3879b0f5a217a9edc2f927b30a6c0f353d588a61154007496f84ca08e400b84d30826134403493d512dd499e9338cc8a7af3cd466453d5834a003c14d809718d6285c0f3820d0f764c6a4b7c96f18d54cfe99f8cc8a78b2f546548cab181e35dc72e8faa84cb08e49e2875104ca37bc9e3800f034a4f1c8f0800ea7a70d9446453d1955e37444648cc6a79f4d2c48653cd97f2225c9e4c8a318e54f1e17e82f50fcd099613293c9034a4f1a9e5d33919914f2633c8141278f003c04b82f503cd4f1600b84d30826019c13253c392a631aa9ddc963111531ae6358cb1113e31d2132c265275706940ce867884cb004c0a8867e8473099411c93ab0a4e020c00990e30bce4ed60b68150a757020c1328085275611942308239276a1d44265938d27364eea9e0c7ab26414eee9dd9320a77f22745fc53bd99c6317c642861319454eee3d59371a6e24ee644e889117f53fd69b18ccf1fea33429dbcd6b1aed4ed60418265002e004c267806702a2438a9d9cbf112562ffa9d8ccd11986393c65d53ab84720994042808300261bf4686867721c615240a8806502da05bc15388ff27564ebe29385e6a75b228465653ab802e133c3a893ab114a4e729d5c7af0f2e0d5e0f388b1048108e600b83570ea208e42a49055099a4ea63d6933aa74f224466453a59a9e4e8e9cf8c70a743228c5fd539f91462fe29ceccc926bf2244663521fa43e2f4a11cc3570ea209940428083002e004c685846508c208e49af905500ce01a40a8867d0d8a1b9c2d787e5054e079c10787310f561e04664933f26894d7e9af933aa737363447f538da5124db61c3833484731d4404280171db21e6c11c84cd03ce01a4153535f810609940428d0b08c20d5c3a880170026106c3c087ad0f2e371c266806700d2054433e86c50dee1b9c2d78cd526164c8c1539363121a079c557820f02064d7c7278c5b156e32027fac935194d1db644a8c6e86af09940428083002e004c269841300ce05443b68465115609941ab933a9c3323fc24088f68edb1bf433e4357882602140418d0b08c2371c9b64265810a099487183cf0eda1d443d7879706ad1db63b690e3079623fc132801708361e049c687b70f721e7c26780690aea15ec8c68d0b0cee1b1437b86e71c32083486a88ab272a3fd46308c8717be30645df8cbb09c60db422f4ff59fea4e6672d939791324e429caccd1272722646594e198cee1bdc2d786c5231a438c1e588ff1c324e3e79c937a9feb2abc486891112563fd270cc79f0f721edc042841b0f020c7c445892711b20cd49c7890d155e396c91e8c61190e330c70c8cbaa72332ac63e8ca91c32315a9c7d23d19a14e36871938b879623fc9c4d37f26d722449b55387890e120c4455363a70a4d8c6665385925224bc65253838736434a9c0cdc51191459e8b29166a6ff32bc44c8ccca6f748f49a9500da01a33029bbccab105632a29b2c94b0e711db613280170eda1edc3d584d08edb099400b841b0f024d943d687510f5e1e5c2668575231a4ddc3b686c50dee1b9c66a937b142e371c47f88f70792249c0f3820f264637149af937d1c9e33029becf7d11914dee991935f267233349b7cc61190e4a3466153399122226c6395323999e1dde44a8c768edb09949b29377002e1eb42668575231a019c3cb87af0ea20214009841b0f024c8c99c867d0eee0f3c1e5882903ce42ac120843b041e4de49b78d330eda4d7a9bccccf112233429bbc7ad0dfa212c99c8776a6cb099400b84d308261344034857b0f421eec9b253759982393c65c536d98d64db29b9c76926bd4dbe558936f26e3333444b8bfca6df459448553658cfe19dc1e586f70dce1bf42d79364a6db33349b5c89319614da66679367912632ca9b2c08511fe4d8421d88b8a6c724ac6515361863e25a4445535f99722254636535b912e2ffa855c08501060cd419d80cb21560e2c2314265810a099487183cf114e4d6c9aec75126831ecc9a0535ba1c60f2c47f9359a6aa3322938c3a124e14d5e1d08334a6ab2264656535399624d464508bfca69f334464386cf19494cbe9978c7ca69b32743678c7ea697332c64186cf19411db6706876d18b6138c64053499906332c65b8cbf1f3a4d1e4158e68a68b332c65b8e4f197d4d0e99f93270836320c665890d155e040c2f88f9d9f3a32da9a0c8ab0482079a99fcccb125632821abc1e706ae0902933cccb125a311a132c26501064cac3a8933b21c6132426583cf0796051c0f3806b0eea499c98382d5062e1f1a99ec89d114631d299dcc71112a331a99cc751010a005c45b86770cf622cc2a483cf099a079c3da8240a66f32143678ca2a66b335c65753338eea079a998c8ff11ee0fd44b6532f8d9e326a996c33506760e7c065532b995a4ca64498cc684cb1bf499188a504c931ae44c889b18d54c9e9939329175a185c63453298c1618445d9532798f631943118baea64b32b444f8c70a64725bc2a4925a92df19f41e588fe84cb25bc3a8932321c6132426583cf0796051c45687c703ce01ac13282d4a64725bc3a886fd08a2021445693230f6a09040f383cf0cf54c8e3a88017099a1f1c2ba867d079e0f2c0f38269066a4c865fc931f913a332298ecccd1cdb225463a47778ea2) (ReplayFast.packedGroup 6 0x44a24867f0dce1b1437b8b471de2332446988d102524d0a855ce5d1aed37168d48d0b25892a5611c896f0ea23864a30942f08361e04a048a950876518ca2486c527da516ca0d8df70022130433f86e7079e0f2c0a38cd5215601ac16a831b062e331c6658dc527a5518ea2486f7002200346fb4a95a81250bc54a8462a8c3021417a82ef1bde46a433f807d0796051c2609444952b2a549b8545b801a169c8d44a958ea25024a2486c528be2a54263945a952b22dca2591a914b222d454a545f8982516e1a7918a952b295454a8a53149e4a3451354499a525106a0d8676a81350bc22994090dfa3904008800d22195026229942f1a52506c685941e9c33502470c9409285e25bc3a882392892510426184cb28b6517c232807d28ba4f02a2fcd4b2781516e4b794410996130ca249409285e1d4411c945b08ca01f49b8945da51239caa2dc96f2882132ca04875128a74dc46a5c3871a960cd24c3ccc118be32e45ee8c85177a20ac2718041130d50ee62d8bd9196a3204a1d8bb88f9f1f3c1df5441a8925024a17896f0ea2106c3c0944108ca02146f794530f561e643d987b1115219fc9da847b28ad51666618c1919763eac5ef5457999632fc6418c15196e2f6c5fc8f9d10560d8474f5429a852227444d8beaa8a75124a17944108ca02146f7940912de1d44a29867ea8ab24a46618c8719764a346305453a76a514623d9370a32730ac8c98bc6a8835024a17896f0ea222ac1a79441098e513e9c69370a883512ca2053ed9fea1b9c1828011001a4fb472b50e1a1c22a32a26c6190c1e313aa1ed43d18ed512e2ba84ad09995126a04896f0472512426592fb123e229449089170cee37bc2ce941b028a01ac84b939ca893229449086770aea12b426687ad2739455e6049157179d510e944833aa81f226c5465409a85e106ca04845d08c202146f7940f0d8a510c47b88ff0cfe249c1ed812f276a22dc46587090e4e2654991890d155a2734a23889507823082a23c3c11861511616a806aa88750bca048461010a37bc22e896f0ea222ac1a794418cfe4ed419c9370a87b318c3068c889e1722547854e6d958a50f4736543f817602aaa1ec891158950ee2719034a8731b94a00896911164e72a07d42f2812503c2304ac5999e330462f8c85197235dc2718e5d1c2d007600e8ac4a86f1eaca1accc92867226c6385431983a308c6008c1f18562f1c2358ba6a8132484a044df79bee2a32a17c0831bde4eaaa15c3dd078150a663a88a317f9509e44d8c76a84731146bb8c42a81322c433d8677033a37bc042845a971704941da496f847211f48f1896f25f6053c1e5814711fe506c33b8b8b087a1104a0493892846505e3848b570b5e168425f806b1196425c9ac54098dee50225c5c47d12de08e497d814f283619dc36283cb11fe051c1e791e308365064a13846322620214177807d097612fc03582d528524e2445388cb17161f0c9ccc1fd26f52e2e3c087b9111608242d990d5272a50ac9cc8c871832318465d8bdf177e08645c55399a73224b45579416a85b20ac488542b921a2abc50293991896321c60c8da5177d50a637288b3280222a44b4888b0f7d509e2298d0b2811508e373940980225022a0ed36b2029506e6f784ad00fd25be23e91e312de23fc97d88f7276a12044ca852720da19dc48d872708c2507422e502f878240bc5c3496f92de4d627b1c33526f525bea0d896f08fa478ca1189632832119417e82ef281e222ca0985250af6133c2f393b51ec546768ce8bf4a84b330c60c8bfd190e32ec5df882b10b2397c4885423a83625bc8f1941908ca021417e82ef2802222c4af9388a10f421c5575421801a507e72b88912029507604293f0a83725bc22e941991564e22a0bc911282b31144158c42a8271c94393888aa82322646148c4119662f5464d8bb517132e24825540f810a37bc33b540d895613f2a02ccc3105632ea4b7c23925f606744b786fd1246246c3749401280a502e008800d2813395ca03c89914495016177888b26b1500e1cf8336a80314942bd85ce92df11f497d819d276a19dc2ba84ad12dd4fee4158f94a7e7187c63d53ed9252296223ec47d082619fc1e58ced91fe31aa66eccdd182e0d7c6244cdd99ba33b2398cc3906d6301a23ec41327564f749f98c6b27da11849fd8b190cee16bc23e873126754ffe6658cc727fb24bc650447d92b24fe423e8900a7db104c9d58d0b16324fb433c53fb882619fa58cc011001a2c6426953f398d64fcc203848111fd4fe64ac888aa7e7104c33b8c6b27da117445593f2a7ef451447f53f38102104c635867727da117417782fd010a4f749f9933aa7eb227c44a8caea7e7222c4ab93f1916e1c229f6c91b11ed4ed605393b4a7bb14942bd84d484cb019c0348414847308e48f1800f27ba4e2c9e38264a7171d449ed4265a7ba08e413291e3001e4bec1e588ff028e0bbc17a82fd27164fb49bd53ef996622845ff53ed914e005c46593e924e21f0c262806b27d707dc16a53e98f6e222c2bd84cea7174f749c592faa7bb08e48f1800f05ea025c9ee875103cd44ae65b8bdb18ba30545dd912b19054f9e6638cc91252332a9f2c89d17f517ee2fd84fca7c722646644b899f2e2e229f0c89919a14f7e449889717e54f769e3808104ca005c00992fb02a24ed4033896fa75e))) (q (q (ReplayFast.packedGroup 6 0x1e04a2993e71cd9514e20d878128a651ec9b847218dce1c8438f92bf0021514e0d2845d27da119438482fd05de1c7c9dd54398902150c2618d4b034a08e43a885810dee1b94008940105ea0bbca1c8d1f05aa23cc6a792bf27992bce5798ccaa8734dc411c84810a86130c2c08d4b0dca1b0c0be817b034a1bdc00882ef05fa5004a28948d097a1d4419e943907324e1c3e35451a91a12042a184c30472352c3a88581116651e40d288b508ba4fb423292890e120bd417782d523f71a7c03545439a96069411c84810ea247ec34c85e10d465234a2888a90e124f042a193eca8a3523411c91fb0d46120434c8d4b034a1d442c094510e1202149f6945308c15146a46948f047247ec34c86a30bc212042648d4b0ea2160437b940129160694a289464a91f523411c91fb0d32352c0d288b30e1222d49f6548d9242352a8fdcd4b034a08e424087510b02373c82a87ad23f64c7468f869d28f2353c003896d271a122c23282f505a947ee48d93cb000e4f326a5c23923f6352aa43c89b1991518e637946318ed520e19d83350716032aa3dd38d22ce39b2a31cd7718d941ae0bd817d0675352e240875104721604a3d85e10d4641aca4194871a96117423d93c09a971d449908d4b28c5521e35185e109921d442c0948729171f1ca45947f08b94fb604193eca9174dc4a44c3890671521e35185e10ea222d4a42d45108b9520e835823928f61a8c2f084810ea21eac9b8948308f61172a41c6a30bc252069b89081869e0ce2835d47b116241ac45788a5115a08e491986a30bc2120426486990ea216043e3908128ff4dc4a3ed289211142069de920f1a86106c22d808505ea0bbc6f782d50d020f6c0978cc719b22a4444889cd078230ca835c239090251ec4588d430d46178434c87510f5641aca00808528a2116a835d23328fa1124840906aa8fb350c22d82fd05de245c445547b89021d4411c85811b9e41549d45479a8ee4e869d08c72a8ef225c44a8beaa8eb12142438740a3cb259c3a0819723ca118417c82f505de0b5420880b728e7079c03e54718c4e183c5d7546f8a12395aa36c9431b854c7699c931ca8d722546385469998e48369068cc8a85f0e2c19c540b8b5e00428f0c1a1033a47821f2c3e507c62f9a780cfdf23fa4f1c339845b1e024786055807a890308e424086990d4648cc8f0940b034a50bca348709010a16842d7846128124d62a34c8a9285d519e9448336a8cb11844b492bf85fa4afaa05d1e10472120491986a30bc21604a17940b09761edc3de937b28c60e749448b07067a07dc00c546391561172a05c2390b0241b4a0584cea8c35184652893318955186496892b187d50be11c8481283b1a8c9c4540b802a11f2a04c95f212d4fe644993c4a7db021423253af8c0e3a4c34051fb802a12b423e51e1890208e4351910f914a4e22874cca50c2a321a840c94d1096425a835cd431bde003423ec47d0d01350e041819d1bde1a02240c23908264f746e6801508fa31ac34e8681034a248424088a916331c2404288ab08c9120649081a51a3e120400884610b5e4cec18d93f88903069434e808505fa0bbc384848112dd2bce6238931198d25be9fa8c7089034fe445b845c88fb05c40ce8150847308e44b7848108fa1d449e38b1915e6130c8f184c9099633c46a1945b00fe3cb43d587990ba2217c3f3829900d6232c98788d10e12399684085e69a8733c49e38d29250a19ec03f829907961f9c16a886f0ee2217a678c921250a0a6448f87e6963340b41fe83ff079201ac2ba87ea95e725bc23e93c7090208e458c81a528b62bcc3d884bd1bed2bce58c81a512de11f49e38af30472512c3f285af002239947964b1992de11f424082391c7634a458c867695e72484240896f047238ec69490e715192a568c4833a88fb120454a847d23c6120457990e928b625bc11c8cf10976289444c8a6a99e341b433f83cf0fd52bce8f1848112de08e471d8d290cf601f4512807f079623fc44c8e56890325bc11c84810ea24f1c57984c323c6132c67891e109022bcc261823923c625bc9e38751099633c45b5800d14d6350c23084651a961422796c00d168d350e57991e312de12049e382390ea2130c2658cf116d6003448d89230dd21f9ca0082a30582222c00c4cf1a78e106c33d86771e5a04bc0a88557142a01940b791fb11fe1f9c535882920d611842328a551a96407467889cd155a350c52c8e658f563992835cf2d221d2bce4b78481278e08e483581a516d600440068af31c31478647b939b275d41ae4b78481278e08e471d8e190f5a478400c8f2d9e5a003270cd44b1c32133258ccaf3289512064b782391632478c874906b11fe23dc9a18481275f246c230506ba1d208e44b78b1923c64d0c9f6800d21c616bc9da93af20d54fb6874823912de2c648f193ed08ca502425d807f11565072a04d06d0cfe05440329200a7db43a411c896f23c63434a05506ba0d61f929a1c6770cf641b49da93aea1d34f1c4b75057a7be3dae6578dc591422fea58cc4132756371458c8b6b0ced2c662098b190cfd386603492009b8b0bf43f2496f9c3225bc54ac8ff07960ff41ff905700d525be11c896f1c322a5426192fb029e43a45a3cf6b14d52a5611c896f0ea23864a30942f152a1eac3cc87b30f62012ca2591a91b8a22ac2318f390032) (ReplayFast.packedGroup 6 0x30c46518c49177a412ca57cf97170d52b697d89952957067c9da4b07a712430ca4c86c5273208243c0906d099e134433f806711fe367c0978f3d1d2623dc1ed8eb3014e249c4ca860904be2c1c3d185fd11712c1e583835d26d23cec5578aad1ba227344648c3129533b2c60b425f916a1f141c4948904be0d6aa53cbaf0c322eaaa52cca3177a188c63954a38866305aa50cc330866306288ec12d160e4474094549f9866318465d8ccd1832321c5df843315ca0dc469a8d24a93b149c2928738a93730cc65d8cc3183220ac68354998cee11ec20954919852108c620548fa0da133c2c08676a8bf30cc2118c4aa82f20ac71553f9985a108c6225399a7123874861c6a31b992c6618a888a8e4300340a846058d32373223dc6772686020c6f743cf90fe0bfa1accc31112630a211cc41d188108263c082390b0211ec1ac8605095a12aca058d4304121d4425e84c30f561e643d988ab114a1af4025872100ca2c6400884631df20fc436186e70d0216c41e785b30e5e1ccc16a8483115239bc65b8c5d17b6320c60a90c317753e6e65b882b197d2c66a4e918907fa50a2390cd1f293601aa104c47b0c0a0d6411c85810e42178435192330976082445387c327322a549bd420988f60d6430282390e4222ac91985e10d32502c6a180170f72229458c846307e23e6c10493cb873a0cda7cdc2390e4248cc23d83590c0a22aca058d43095a12ac45286991632118c45486a30d4a005c00a941729312c66465948e8e4311ec1ac82390e4231ac48cc3fd119623e2390cd1f18d518161ac847b047216042a186050e421d443cc9055246622948944605847216041ac854308f6106c39087510f66415434c85e10d4648cc6a18a95114a4cfc455860508c60fc448c88a90ce62fe41eb8ccb052a4f3c00c8aaf015628140688c15068e0d845ed491988361e643d986a3115648cc23183f10d324cfc3d885d7123222a458c867107ae0a5400c80ab01a2332c9e78aaf140a30541a68f9b04322f6a58cc6bd0b623884956460588f60d6411c85810e421d4482a88a50bc21a643029490923322a42804721847216041ac847b09a61784351937b2312234c19b45438f561edc267435988f608e42c08543095a12aca058d4306b21d4425e84c30e42347c34e83fd1fee527400893cb0bae2c649fc89190b614f2e2a1847b2816350c1ac875104721c8468f83fd293a00447fb8927098612f425584ad08361e043cb8dc71c3e526423186f728be51dc56247218a860d6426187212795527617a82ef05a91c861ac875108f6150ca058d43095612b411c8581293a1a7c035872129331a041e783cb05aa2204a4c549d86b208e42c0847b0a86130c3a886c3293705ec54a942886b30d64995540b895a1fac9e38cfb079e1a040d2940aa7f3114c37e801086b308e4a0e8543095a11ec11c93891a3e0d649c5c2990fd50d669c4847b0472347c354869d0b0213543dd87a10a52149c9ee8543095612b46a18dc707fa4e2c3c093f908c6005422781d3069e0d6409580cb066e4e8666993a0a7f3106c22692bf124e4fe46578ccf19822f7465c8c17139631229fcd3f926cd526694582d5257e21bca4bc5b100214e2e229845500221bf442585b08c0b11ec11c8581010a4e2c03e814f0156181471054958f5e1eec267549388c6350e0d28d42a9230214040938b0e12388403e548f810a500495f53f181e6181a74ece9d1449150e11c85430d46178423d858127e21d4454a9370a9174ea46528ccd1276312aa40cc8717fa306442c8bbea7e308e4a0e8542a7534ea4624893919454ea649a8937187d479614a8018a2534f1c14c87e70fd6155c42f4b1996324f326a5d31114b12c662c0906b23161b0c003848712d92b4668f83fd1fed150e11c8dcd09034ea46e7447b8472160424087510a864f1c6a58b1915a21eac82a85e10d4622ac22e847b264142066138c01178e30d45f28c1f1856308c5d382190d9e184c8944b19802e11f45b581a500212b4611c8d4b0a864f1c56886992902069458784650b5e4fc2568c23915a2352c2a18481278e1d442c08dcf0a3614943cd87ad290a2c6434f869d00d6522ca14938d23ca4202a42c66f0fca16bc42f4ad18bb62b42a40cd4b0a8612049e3875104722c642f086a329025212a46ca9d18452c663a885811b9e2b4428d879b0f5a2c64a45c4650342181c45c4b19963251e2780c9271fea370ca324b19a71a41ac4b68b189a97150c11c8f01114a352a780c66f12461f926a5c54309021d4411c858108fa352c34c869d1b9e2b4429293c7285222c4780845b251251d419a4f01832e245c3a04d4b8472150c23e8d4b0d464dc411c854308fa352c91985e1090213242c088b1115a522c3e3947d123e3c02a45c4810a861d4441f87e728af0b1419d4d4b8a8612043a882390b02373c3d68d4b274539b6007910d2029352e48b906b163347e4361447d802a156423e454389021d4411c858108361e046a581a50a8612f4a468e6d0f561e643d988a916321b9c34f869d002201ac17a82ef05aa522c208844328ad522e455928908b92c660d28b18a8f725546e1546599963284a29c933188d514663b943991462ffa736d48d0902150c26184bd002e352c0d282390ea21604a2894391cda347c34e8709010a11841558dc31b1a122c16a4e6d8836)) (q (ReplayFast.packedGroup 6 0x31c0b783390cf60d743628cc711922a3c6b58f3b19954b463b887e7058a01ac063833924874a741d94cd984ca0e3c21880a90ea253d43e384cd25a2104413283db27ce22e48e49499017e38142f38b2b0bfa19ec097816f082a0b143f3882919b230c46678c1724863b2266cccd9151e35ac44894d4a93345148719498a5a3104413294dd29f24b42a79c07d25594b46a4c88b9017e45aa8e4c08329a61bec33d438f916a472421880a90ea20824a7d94f30f8e0e3ca7b930329fa22dc96885570fca53fe75e8676a9fb020c04094d310be19ec3f381a3058a2ae41ad54fba39210c4054875129ea1f1ca7b930329ba53e4968d499071e00341178b5f062203a496854f9a9ba1baca69867aa9ef4a24a448575296d53d6a7980a8a9bb155c3738676a93351cc14e82c5293151ce3f38e0128e6217a8e4c8b50822099421880a90ea253cc26687c7291252dc0bc80bf0aae105416294dd239153ce264931c886310c447b88ff1c3a245433b857529d7353c98c54df8cf619fc37e8deea9b731fc71c8bb6a8e351c46428c730c222ef2a38d47118ca18745d6510b828201aa218c431273a339e37f8083221619ec2ba8def107e52ca218c0a90ea2082498e84cb099210c4374867b0cee4ed4530916b0c8a46046738d0d29b6533e0068145299e01aa673c6e90cee46049da8a3f115a22c44a794eb082233246638ce729bd0fae1f58c1ca9d70ce41ae8cc929bf22446188c5f197232146248c17177a138c20e845ea3031ba44a58a3f1edf20fc492443188624e7279fc4e323022a3a218d31d08623434a0080a90ea220fca5e87e71e7e19ec48a888b25ea0c6c18a82a29e7f20fc3f394bd2992537c7ac443181524c74264875125f64ed42f38431115a22bc3e386591c0a4dc278fc16f1e3d10c61048431124e522c51f86770dfa500448e888b062a53ac720443181524c7426487af00964bec9da85e70ea2082421886f90dfa1964a0088b1122a2474982888b1ede05bc79f938326e153c62718a9729df34cc8f84f6f9eb20c3c3904f3f82de05ac19d8ad9875e048a218c4c90f5e012c3cb92fb276a179c304812f0ea21e0433b8def147e22c44578085129a4c1412086591e7e3d640a881d30026048c155835d25160f6c21888c911222a446198c4b183227347b744319862317c5ee8cb9190a312460b84e3083a47c41e089c114f510be1e083c5083a10bc218828915b22c9468051579846302461d841d22ad53b66028ab7182153ae85694e9926a395aa73cc6d18ca31a45ad8c4ea23705e488d54dfa99e1c82a64c065028a526603e82a29f0b3e145c050b3a8963864a72800e9e7f37bc0428065028a0a9c0f3941a947f37bc12f86fd12492146a4c8c0681534e2486180a910a2020c4e98def0aa241b447f8d8d0a4e149447b8a3f12da1bac859867a947f4e24861885113a6104c8368527132a020c6f7855111fe353c37f867b206228fc44b88a1195d3cf611080df1b1d21469c490c310a23cf479f88ff11ee4d0c3938a61296e1544a644f3f90a24e2486184d30826019c034867f29be054279ec8512712430c0548f3f0f7e3cf447f84c52993353c82b40a5814a00e279ed0c308263cf433b5499883a30e279fc8512712430c76c94c9268625be45988ad0e1121469c490c3015252644288f3f12dd4dce60a8433185d3cfea56872711ed2bee1d98afa90a34e2486194990d8a02a410487811e7e1efc3e08527295a134c209806700d219fc0a88e9300260aa4a7394e911ee249c4b688b9199621447cd8909041e2abc72d9372a9d31af409786c50dee22dc39088f711fe249c4b683db09220bfc665820f1f3630544848aaf155a396c4e687691d9630aaa73c91511ed3cfe9c490c329321b1405488ad11fe4bec47b83db025e249c45a8ccb182a30bc9218f3e8cfb054414e85af0cf952e6a728551297a1f9c14994b8a9cb1f9417b87eaa9c7412c61754e1982a3bdc61754dd8526537403e4f3d9b9a134c209806700d219fc79e94df80264802a6ec22903cd536e956885529b352f403e54d783e2079aa6acc331d923342a69c08110be52caa68c08110bd533e42a82930fcd533639094cb829601eaa64ced91b9a134c20980690fd6274c14e9200a98719f439d819302a152d60fe8334a92b259c39f8193039d11ee44e8bf0879f083c9a2435988f64beca5585e684bf16a46f740a984120f3c9c490c31c3a52d4a4a87bb00ce15d4268948f0cfe52dc4e988ff1b3e1b140978f3d015239241ed8eb32472097c49387e905024da41ac8f411d8e3efc1e154b5879e52d42939389218639246e388ff10d6530c26289951a9e05e4a63c40f058a4852a62cc1d08523002a61c4130fc953060e29160a97f3efc1df54bd853a1f9aa5dc2970fd552ce0a0814b296601aa709cc4d1876384c61f54b980d60a8c05e807ca96f19dca55867ea96b41b43e2883d0fc952ce7ef807aa9634ed419d5399990e32ec55b8c60a1bb107460c4b079902327c9fc8052879f4e248618d71079d14a62198c06879f4e248619499160e149ca5684d300d2104c33f80671e7a004c15487a127321eec294820921ba08fc45c819f0dee1c8447b886b079d437686194ad082619fc26980671e7a029c009819f1d261b149b488b70e12021411e835b06ba23dc6e388ff124e43741ed8cd3024a) (ReplayFast.packedGroup 6 0x30cc65d8bdf194a3184625945f067618a41bf82c511922a3c6b58e2b1aee20a43f38cc28cfb225461c43eb84e616040548751041219f498e85e1246641fc907948b0f5e1cc466c83eaa0ff082413980a90cfa4c7426488af246617842c0875120fe30c462f8ccd197232142718cc70f5e2f744588c172166312439883eb25124f92859cea929de281a754c2191d5141fe054867d263a132445793bd0f024e9c3d7838e87d70c6c4a6849d09320b54a2188b107d607041d84731929a425c49285a128010fae426883f1096003c155438f912222c465d8c8717be306463094f1071d0f961f283eb17c919f6139869926390c2e44a8bcc84e702a4185879704e623fc21884cb29d510c63cb933a861710c433e80a904e623dc47f830b124e1cc46678cc1197220ac6188781198e1ebc6e38bdd189251147158aaf1cb63eac70cc8b7182d1cc6218867d015209cc47b88ff07b6249c3988e1909964bec6a78d8d025e4d6c44b8be517ce46742118fc71c55386618589270f0238643d78dc70eee22546108c4f179a31a461c842306fe18a455f94629e5b30ec621907f186d38664b6840528ed1cc6054827311ee23fc4ab8e1928d519f6054867d0f2e1cc46634aeb85022baa398c67d01521e5c218827311ee23fc18587810e6225b49cd8405099651da398c8ff11ee249c4ad87311c33132ca4f47319db2512c2668e19116a42cc3f280670af6004c3758829298618243bb8f2d112a1cc4464467d815210c413988ff061647243d7867d0996331c47f949f9a9e4c5a946d04b188d472647b88ff06160f6c49387510f021f1c6e3886b16a61f9c2ba944b05020b146a78f5902de05e433d89950d8a47246188ccf1892108ca5f904aa3931824362937d151e35ac44b916b97fe3cfe5f2904b17cd0c2e26484c71a9e51e2139c431015212cc3c0827323924e743d687970f5e3cfc98e830b22d63fd49bc94fd09660c2c8b58ff526f22244287d4591cba526a185d3790a1e4d8c946830a8a1f4de4a4f8c311982317c5ee8cb9182e321418584e3105610cc49391671d3e143c1b0836d0c122fec8d28bbca93f4de49b8889129f232ec661882b293d53f66188cc117ba32e460b882b289f3eac72e8d069e7f22dc79f5417993a309ca0b8c3e9e7f10c4054939d0f2e1eb413987510f024c742658f3f289e3fd4a7e9501a88a333aa7ed379251b22446528cbb190e3184661907f8d9e4a32287ccc11972321462f84e31c2e29e451589870a1e19140e6907e9e7f1e043a887ad0f2e132c79f9370a9f7220424f4f3fa71a459c9bc944529f222446258cbb190e31846618bbf245a20ac79f54a7a94e427c30e8c50a9f319148d25239921a48e49fc54f5812a3a2c1ad5239905648e29b9d373121545ae8b593b525f553ce973927f16562322796ca8f1ad63b244858f2d182935a69448d68a9470d7419e53d1a7a224227f6cfed186951166188ac50846312291ccc2b0846310a8e4c273010637bc4e94f2d885230726a5d337199d0e3e44888c917be0dbc60c430b9862528c562427381521d44139931d09961644185838f288a210c91c800f1a950e3e18580a9263a164421882730ea23cb4a0094f286174724054931d0b22132c21882730f2e1d44104838f280253d418594b329f10c2e4e9886f10d60c2c33d819919b21272185ccd9061553d63d78797010209041c789d312d252643f194f529f319ec37d88b8a9eb052c0f3807aa39302a498e8591099610c41398751239253d4a00944f29e753cc4b49498a9eb513c79654b98e5a1272796c59129e61f9ca5e94f50cf653e42f394b91e5953e63938725293153d6a648f5905261c82a79c8432472507a8e4c0a9263a1644265843104e61d4445b838f2802513c1c787970f5a1e044b491c929334bd43f351c9a2ce4ef44e988290fc6472433d86c526f2259c55781031cb64e644488c5f197252365728c84a393459c0a5807b03ce083c9bc8967155e396c3b48cb91c27224465d49679c2638ac619948d184d0e3e375867b2966064c435886d0e7d09ce0548751071e5264139879d263a132c8e48ed912ce1dc4a22d4bd288a4dc2a3fc17f00d55116a2e8b46a39302a43a88431071e5264139879d04124c742658967239225943b8808129662ccc7ed867aa3931bac33d87712965259e8de9370861752cc0a087e3288909ce2189499071e02a43a8820929ea1f1c33e84cb0b220c2c8e4896712ca09cc45c947f0cf617f42f3817300d63d6c18b83a5093151fe9da905b1db909ce56d82730939259e2c8830b2392259ca7c867a92cf4ed4a3f430ba392259c185870929e617f400685e729ca02f4a5c806b0fc60bc416a430ba39219eca79800d028a0c2aa79d47329e5259ea6e85d112ce53e637288b8a92b030c94e496792ce52543228738a393472445c45918aae1642186c30d05a951ce14e9472a93322d4a4c42e38aae0b8aa7bc423184e1b3c61154d5884630baa69d4d327695266a7a838f01521d443e392d126e10c2e035829306160b528ffc9a523fe412c182549592ce19ec39f816b29294b461c48334871f02a41c792d12639105e1658416a5a3132c66cd28926e119f6a2584cd1c321f943f594e500ce004c33e808310bd0e3e218838f27ce02a43a8878104ca104466c879b0f3a133496888b30ee24ef43f382c500d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a4875531ba7d208240548ee3263608329f4c8ff26eb00943d593e8a3434f9c374920e804b4dd40548025168e4682a97d18d0cea37329bacb4711fe4dc257ecce70cea37341ec8299053e01ac0bc801915fa516a999d51d263719d41e951a199ce15d492c937099cf19fc1e687ea95fb068c0554ac58dfe053c897945a804b009449388f72a5d009698d802526662bf40ec8ce701522d1c104878126ea1b147e4867f13a654bcaa182450f76134447f8d9f218e0f34435887f2a8a003c2c486f726d24f7c5a68b951982312465c8ac5085610b421491a11c9d551611482feaa8754bc05493751f9219fc0a3802519ce2d1c3e288ff07fa01ac26293a0aa5f339c9f4537581522bf46738b4704124dd298dcce7168e4dec47f80a904122d1c0128ce715fa4dd47e4867f028e4c6c3df552d9f36242258cc84d129a2c6298dd37b07fa01ac262931aa6eb550414a83d107fa4dea673c02501522d1c3c0875115fa54b43d787ad19ce3b7c47b88ff124e0ff41ff8f592a82512c33f83cd03ce083c362945128ee4dd2673c0a919ce550c37e86e9122a5004a9755438cee55046f78295010a0d5aa96c0a915fa1d440128b4726664dc499888ff07fa550437386e50dd654b445c55418cee19ec2ba814700d554f6609842918894cce0548afd168e08249998677122a23dc9b85333a9be051c2ba806b052a0f441fe937095fb02a45a394491f9246a457e530d9f9208368d48018804b08340548209004a1dc447f8f110fca0ffc2ba806a9db30ff447f4025a7d208340548209004a1dc47b84025841a02a401288ad0f2e3b645a38edf205a4cc41fe83ff250a01ac37584cb28b64c3480e50e1913a395a106c0a9168e4384a9e87a10f4641b426792fb235201a41068afd2a8223fc1e69332aa8343849c4553f927e4e22a9ecb47263154e69ec8237001d438605487510f2e438497d84cb029a053c0a3806b0eea54e4a9dc29503cd54e603f9538a1c31e6c0548751168e512c8d4867f0eea4dc447f83cd03ce4382a9cc77527b20062a9bccbd17c2318c6448c1b189a11ac5e053e9968e4dea8f2cc43085230427adc1b7176d3b7e5a393709b9b0a841ec4b47815208246e68b470b0217849198ed5a3123b5454a4b47968e23445a388a9168e02a46e68a172a6e54e48d282090bce4794a47906d114a4d640638f5b099e01a44e98709010a16bc76f53c5981e310421493c49dbf1ee446588d327d23b7c18f51e5817e031c8f255399b9a2d1c3218a61017e031c10494f9015254dc8f2906d099e523c4e980690af61b9ca9c80190f7225741038f39215d54e650b800f05360f441f790af12ba4d628f2c4c50f6e4792a9bc7510996234c8c5553587de4e0aa88cc410fe231125a3cdcd01522d1c2ef9511142e4e22a88c75109962a52a1bd23f00d52d1e10480a91b9a285c2f38b47271147968c4806b23ca0f425a3c0bf018e132c8c4806b07a20a545a34dcd81520824a1b85811b9a373c8c487ad07a6053ca8855338bfa19daa98c33b023e0cd2a1bc0a9142e50dc635552f801e4f647aa82ed111554b6007823527b14d864309360aa5731fc5e78c3b1902272c604552998da2f3461c8c6f1396301a910d221182954960a686eb0cf150de0548a17286e5492a93cc0711363062a13d42719a154960548a1726394f669ec800eaa47305c624842915894d963749364aa4320fc985551fa31a01fca8ec7e529ca217aa88c751098e462454a83d107a6479442b50c3914230a2054d5110902430ca8680a8aa3352449e255178f3e4d62a88c0a92a221204a8c9516aa372abc72d91929bcb02146f255198f6e41b42a1858111a25452a87c89919352c1ea30950f12ce2c1c79d882b2699545e2409358aa2b52dc2f3550991a654241678336aa27190ca5b8a60aa1f2abc2878e5b23262264a875511890231aaa87cc0f08664f12240c0a90902543c46592f8aa1f120405487b11b9e543646588f6aa172abca4fccb71cb632fc70b8f9d190512060548751293e12042f093c12a13234c19c55078d8a44aaa82d30119a144ae62e8c8317f22eec30d912aaa07186c89654f1a96e4bec6f794eb81064ed2240c0a909024f02a69cea917c543ae8758a6a8903527c26580a90ea212041ce92890669530e21989b586da26d2240d49f01521e643d5848129863a044e994d29d0353942c88e80a98702a424087510f561e643d8949f0996530c6f7808329a74bec9da88d10bcd530e2ab85d111a222a446588d30bce469419a80c729a61054857867b058a3af43f3549f81521d44a4f9054a97f10cc60a549f8f62512c6e78751293e50a43d8944b0ea20e74a5b8338a93f0994a1494b706754fce4508bf8a39332a4881c8a117e943f624c849d075207427d0cc29113e3082240c8a501510fae7d08c5127e63192139c33b066a0e8c06540a9815209cc1f586a309010c2e704830a8e632f347548c0687d702a41f587970e62331a83fcca3277a321487e91028e6302a41f58797274d0fae13980a907d61cc47fa93e70d321eb46e7473187d609cc2c080a90ea21e049ce87ad0f5e373c2f092330d321cc46188cb9199e2f749b894431892108c66c833b058a22dc60b82191d52281c699876910521f9c7068cc099b3328c62f8ccf277a32146a580531aba2ada398c69924664dc49bc88912886) (ReplayFast.packedGroup 6 0x321c66886cf0d1d437686e8c32aaaf20fc67d55558452535aaa9d38b2aa319cc85a554f98b618a464f554b8fe23102a4bc291292d543601e80390c0d540601286a32712009476fc6a309863b7aa4fc6a326e150f618d925d05a91e963cc87a509a94f464518bf0a74b4cfc2039464a1431eac3db84d4a0530b143f5496785ae22a44b34f5b97b632dc60a82192689259e16b88a512cd3c0644f8cac9a7b1ec41f587811a7a320a733cae509c6399a69eccb71f3a39a24b3c2d7004a34f435189671d2a232c0034e959d2a2fac44f8bf2880f25542034967804a34f434e8d1f1e02005c6f286a312ce0b5c2c087510f321ecca428f5b055651ec19293a505a93d6e0128d3d1a3e19c410490b49e37127446c84969a7b34f44b393589e03009433882091e0134f64b382d7004a19bc36285810f321ec469e8ebd0fca3c6ca4f84cc9e3700943388209098648cc780d0b5015134f64b380250d3250d24b3c02505ae1eac2c087b709aa1a8c91985e12a124dea347c967155e2acc5028e5b1d12455c349868f1597543c6524693983e2f2c62c8c051d5230da347c61315ca1c5c7ad8c428cfb370c185ccc7194224ec62342d7aa1a4cec01293d10d3a19f416b8dc72a150b5ea868edb1e0219f410480250ce24f4468f8f1b0616552c69e82d7055a1a74a8686c50d061e0425e87971b8e40a45808b4d172a328c6398ccf1972317c62492390c3e39445598e890d1e1a4c5658716a0531e5c9e88dc70f5e3c6c25e8f01041200943388d1f0616552c69e869d2a1a1b143c0902924722abc44a8dd1179a313c6348c390c523822814c67d2a1a1dda69ec3fd1a790c2e33e802527a21a7468f950d1e023c6c338858104120c2c493950b1b1a0c6c24e8e87205119f601293d10d3a347c78d86fd0dfe24fca008011109a4282185cedb19aa1b143c084bd0f5e1e5c6e390b5287a2a3ca80830b0cf94f46a86931ca64704941d94f019e36005c012866f0d8a16041048cfb1a2e0b8ca7288292a92552c00886ff03325434aa7920100ca0b1416086c32aa23c0476dd3f51db53c0666a8781077a3c044b6849706ba4f44991555196a623e2aa7c2991a3e4c72a86cf1b004a130ca0e4f1b804a19c42c08209230602a21e7c29507b1009601284ad079e543478d8676aa9b192c8d255458c86495a78dcf1b004a5514a1a554b8dee1bec008549fa67e527aaa4c6e70dd60042aa3c7b326b1527e4538ccb2a5a2abc6358781097a527aaa2c4c326b1550e1f7839d29630f441758498861b4974186806a9e370f3ca588f1aaa270c5424e4f1b879e1eac63583cf11a20f3c01284ad041a3c6c3d583589e370f3c78d94b192a223da78dc3cf0f563c6c63553dda8c23344653893918993c6e01284ad0cfe051c25f806b079e274c4528f1b0f560824454870926f6462446583d105823a1a78dc3cf12ba23dc01283cf1e364f729fbc89918814f7625687ab2a2631aa932c60d0c222eaa78dc0250dd61b9c00883cf095a19fc0a382090f563c6c63584bf00d60a4493281cf29f24dea932d25d07a13c6e256867f028e1bac373801112ba1eac78d93dd11a21d0a673c9091056339a78dc95d0f3e1ee400b8643097e22ac3a1806b047e22044368f1aa28b4514a585257a4ca1cea1e7c025095a005492b83cf0cfe274c9fb5455a8aa330465c8c5f18e632144159374aa5f313c3148c68a87b35ac00d923918c6322465e943d156d37f66038dfd175908e611c8c28a47348e4484550ba8e6333c6248933194551cea398931125e30faa39cca7127631329d0cc73190a4dd6271860d1cd1495e01284ad0cfe051c1e79375142e495c25f93a0a7d3227c6395257804a12b433f814724ae0f3a9bac4c124af495c47f535da4422432186c29106194d0660b842918914c6e620858f181d4c363128c54a47f07b45ee43cf804a0f3c9c44ceb99d643ae1b5836f17913a1e2d085af1115339e622858f18250f3e261931c841b274c2c894e5002100960548025079e249c47b820d1a5219dcaa085750a86229499f8ce7293a51246f7906d114e0a54042935c99cf02a42ba85430412499c67383f11dc5083601288a504192d1e4518c70841b02a401283cf124e23dc1068fc90cfe051c4e991a90d8a2d1c10490eb114e3a1c933933f0dce1b94007829b07a249749bd87b30f62132c455804b11a2234c0679305025244aa743c025168e0f3c49388f7263513464958c9f243e383464e43cf804a02a45a384d11d0e0f3c33b867b289255046f783cd114e0ff4167808526824dea1e7c0252a1a009445280a9004a3a1c2688fc90cfe2d1c91f83cd26ea4dec36287810ea21e641e781e6a47f3f248d490ea9d0f134401280a9168e082447f8e87289248fcaa04e879f9246a44e9930d0dfa43ac743800ea61b3f244e986c526364c341e8829b001e1bdc453937b0f021ec46658f9b2a16242298dc7ab26f5134601280a92636134469486770cf64a140a682cf114a15d42a185570152339ca9c947299cf15d42a1801889a30094a86820d89a24c6c10480a92a5e0834673820901522d1c2ba8675082641b492e85270bce05e485b4ce7841202a40128b470f62339ca2585750cea0f6492e829911a242dc0bc8dae89a34c6c01280a90f561edc83684d10cfe0f343f4886b218a4dd298dc0a9168e082477188ff2636)) (q (ReplayFast.packedGroup 6 0x48cc2f5905d018a33942694481a6e200943ad8029198e08043e381fb04063e6c9f38781274a106c4858aaf1ba212049b784d31e1603149d7d2330bd512060a784811a514dbe304936f0cf619dc0a3806b0a9a15cc01e80370a5d4dbe30484810ce648cc709936ea74b07ec10193451e16224491985eb14d619ec33b854d10ad4dbe66a950d09e212c29b0c67b0cee051c2a6806aa68b053c69490b507a61a049198e1302fa15dc361514d8bd645342f14d059a0a01fa986c3f11dda54ea295c73f0a561cf2014c02921f62e2c3d78025261a4d1480a814d034a068c37d8dcd047a4dc41e993610eb5033e55d80cf04094d16986802921f61ebc01293710eb607ec11e9345034a068c37d8f1726c30cb41ad88b8a5df0e6c97751fb834247ea80ac00d20294c36014802526e21d6c101930ca68b43ec5c59310a61b4a1490dd233263947ee0bd80aaa287003c008800d2566186452750fb908643ea779d3c71de5384e34d91fa9717155c42087e480534de401486c50f5a00943c08b8b26e2384c65c8c5f198232144158ae51a662ac44848911124e3fd48b3945508361a6437386eb07de34242f1814f0e52544c80a50a1887a544a709c6c51c263c6e448936e9dbf1a642f14b8b80521b143d687af004a1e043728ff526e24c749708b2b171632e45ee8cc11c9e086470c4b8ba5c21b142698a8f1ad624245c5882b1c252e2e4488cc289a723244488bdf07062efa014d37900524c743d6802509a64dc45c58d3d8bc617ac062865889a74c7401293711cda2e2c69e867b0cee17ac26989669cdb004c0a78d29017e12043508e0d84062a5269ecb8b0cf619dc2f5875b040607ec42b854d144d2e2e9198adb84061d6a269c0291fea1eb498e802526e24b845958781116e1ebc7b288c909a6316c5ec8c13177208644a481e90eb5134e5478d6b26e200a47fa8d770836134c009814f1a5242d424044d3a63a009497080290f5e1d6c10192330cf619dc2f581471dba134c198833315b511be85a9232860f266c4fa830681eb0b3c9194029a63a009434c8d931a5219dc2f185eb029a14e430486450c6203d4818896726f202b43d687af0f0211bc49389291976330c5ef8c61190e2efc41584e3070601045728a791bbe28ac01449678eb6080c0fd88570a9a2962237c70d0f5a1ebc3c088b9112232ec5ef8c61177e11bc1c18a4688df2a646ef8a8f1ad62a5c6998abd015a259c5c68b4518b632045ec943b17721b7c2718041130614542b5846f14820e0c085818f133620dc3b34967951e35ac54b8d33152229f44158e0d1aee1f74107841b05020d6c19783d09233154c03f47a58aa6004232dd52f0c424c32280cbd3193e3eac60644d59d764bd2269c20303f601ac2a4854d0ae601f49b044818d0215dc8c4843187a60f5c17a82a4882724a4a2c4407859e1062067c2cf07a9009601285810152033c3cc87a50d46545a186c011029a1a02067c025019e1a8c0548581061a009406786a3086202a2186c4d50f424cea067d389004a3b7c98e40a9890222941868481080e259c05480250b02033c26a84d30f7a428420986810d3a1aa400a8781274a14040a880832a3a22ac32d889f2a5231da32dd519196514060128481061a246468f44818152033c76d430d8152033c63542ab909a2492067c0cf114a0094280869d01520c342408967019e1aa425686811152160485084070f6600540a88081064a005c0418d1f0ea2547415582d51a9e2fe4a288f9b1a7a228c63486cf18c9140601285810152033c850943484132344465921a819f02a428080cf267624fc0039478819f02a499d80a9004a140434e830d090212f432d86550b021d4400b84ad1a3e005435489670d02054404180811e36064c74982090f5e012c11e88b906b639b40678b8a9cdb353ca41465b804a16043a8830d0902005c25684bd0a02347c00a86a912ce1a040a8808301023c6c0c98e930d3a12ac05493af116e196c2eb80cf1cd93c6e6e38d8d0f8e547418b91429cdb1a3c3d793cc960f3d047f64ad9985a30d46158c1d1dd63002347c04b15b1175e6a795308a872f3c63f8e6118110c3618688a50a8602a499d430d8ea202a44b380250b020c343d8905528960054340817100d60f3ca1483fd11963fda1e7d18904e50c362a187510152259c01285810412140468f86a90d3a0ff47fb896d061a175c28d85252aa61af434784bd1c420f3a2ebd44b099a175c9c584ab0d7a1a042d8814d00211a3eaa885b0879f39b40a683cf00f5150e3d587510152259c01285810f5a512c26684ab0d0205c40a6806b0a020ff47fb887d10d6525c945450181524c7219ecbcd0432301a054d501114a0094054833d0d464d62054d501004a1a6419e93a52466259c2c082090f021d443d884c30bae02a4aa986bd216a053c339814d115214042a185b100fa4f64107934b2689150e35e85010b624ab219ed50112ce00942c087ab1152150c00a87b70f7241b434c86a32466178435282090f021a0419e868f02a2020c040940110c250249ca88ab160d1a3e76a937a867b54043d587b720da259c34080250b0222a43dc804b0a861a6435192330bc21a942ed868304121e0467d8d1729ca4e2c414884110de0b1416180111d26064c78d812527ba4dec455833d06ba1a3ca088899265e54da347d3dd194a) (ReplayFast.packedGroup 6 0x520e91c8e2b282e1b3c61d545b978e3074a2d8e088a87150c8b8545598da1a8c47f8d139b6217aa2a1c54310562f646098c452a9e43ac7548d131191150e7648aaf140a396c6e8869315ca1da42a1833d0d4653ca9d7c023101e00a46e387ad0f5e1e0465c8c3117ba31246609445084635dc5578a051d5238629b7c8b72779464e5478d6b1c5648e461f86cf116e30ea8b8d1931cba2b628aac02320fa203c0148dc70f5a1ebc054878122aa45c465c8c3118922fec6608ca3288a108c451882b121631cc55a86a30bc618dc4c48b6f177945c67be9477112e1a8c2f18be517ce46743048abf1c554556407875b22aa23dc7fb82cf1a3d41f6407869d1ae141662ac93a51c761a040b890d6804741640118cc6a0b322440118cc89e37192467a4a39977e18b426940e981d200e2514c60919aa33d459049878e9e201c8c2456b82e21a02287cb572466419a011c0a926e2008c3fe875b04064dbc0fd92010aa201ac98e84a5818e4eba093c97f148a049a0c3c18f030d104e10b905880474dbc9b8850f1fea459c0119378830f061c08641278a2614542b585ba8047249c3d687af01521e040118cbb199a30cc6618c611056049c1c388b7190e18645728a7314f227344d08f0b27321a6436289050cf617ac09793b5078206740c9907c824f2f7c65d84131832528453d836f0432282c1a240238e1a1eb43d780a90e8a1e0432e89291972330462f8c311056049c45b8c8515ca34cc55889871452008c488931d0dc251e42524a2998be261c65c8cc1105632145728a79134243b24c3cc85213e18345de947918e5129662f8cb9198220ac6428ae514f228ac5398a7d09c62f745ca8b4d177a261c02085150ad616ec5208a39133612948b840239252317c65c8cc1105632145728a79134229cc53e8c31172a2d34482902b28aa28a42ec86990bd653e42f194b70c1214e44c390610faa1fdc011412798622f746608cb9182e3eac10c843314f6282c1a2834d06ba0db40688bbd039a049c98e450f8a1e4de24b3c61901b24a920d8c1b11a31143e9b8936f0f5a1ebc3c08967197633346618c610a1e20ac45b8c8715ca18646998f1b152e3c2c9a784d328f31a64a7c54519ade291a4b3d37126de1eb43d780a90f0251444488cb91982317c41588b7288a32141c38ae51a662ac448486c5266e4c7434c8f691b2617ac33b881f017e259aa2dca971a66307c6158c2d10562b9445b8c22a8a32244a7e40a98e9a02a29b7d36f273950ee338941f8bfa178aa08c8c9151e35aca04cccb28033e6c48553d987e24a429e6c539274329f43ea536f80521d3c408881f26e22a54063931ca6834d046674b57a46619ea48cc219069513565ab8029004a1d6c9b881fb09aa114c22a891928b634a248cc919283d1356012875b26e207ec1018b570f5a00a49b7918907de135443e85872742245433d53a1a31215240fd814f029a0f349d044d580524f341ec84d50ae619fa9e6c14f029a0f3448c93a191621ebc11f941f109a01f417f854d110242929b7c43107a2053c0a382a5123201ac03e854d096222bc2814d0b909a0c5417f49199232342a999cc6109c6321a90dc84b11152d5e012875b26e2080c90d4029804a00a45ab875b15ce2b448aa93a52666347c81683ff00d615448d4951ea6670b3c8949553205945563d7886b22272aec3f34ad195a223da6fbc3fd1a3d2d5e6fb8b57199537de5ab8f9b005200943c0875b222632e46fb87b503ea07fc62f8d1f11ee4cc447f83ff00d64ccc52c8d2925961b1437293a09bef444c6608cb9005200943ad8ae716ae1af43c087c7157637dc9988d1f059e07e47fb91b712da455452c4df797ba2b9c55d8bfb0d3a23dc47f895b07fe0ff41938c4920f601ac1028d790b8e078460b85870a9237dc987c44f089a003a889c029004a1d6c5738b57261e07d40ff8d1f11ee4cc447f83ff00d64ccc8898d29259651da999d3610a9a1cac852530f805200943ad8ae716ae1f1c98781f91a3e4cc483c9476a61f1d6c5738abb040a0b3c47f8ff7236e1a744b6801922ab2aec10282cf236e3414240843f087a00425abcb570052333c012875b15ce4d6a5abc029004a1d6c57386b31b8e542c3d687af0f022d5c65c8cc117ba317c6248bfb105641ec6bc8c17116e4cdc6429087a10e24226bcc2191af23eaa5abc7af004a00a43ad8ae715761acc5ab81f903c2347c47b88ff10fa21ac43f83ff00d6161c2a48df7079619ec0d287090bfa178ca3b4df787b20bfc0a6800e96af1ebc01480250eb62b9c10282cf11fe2bf6351947695cf285c1018d1e890308141678b668053009401484811bee2b9c5ab82e322aa2bf28fdd18907a545569e381a5202937de8c682a126de15442ab87e703f201ac42f8147278e37325abd3a523f62962573c481005200949b8875b0402080c0fd87c715ce4e948aa82e32a3a1544337918900d63bcc78b930f28b62d5c83c8df6a2ab22448aa4afd85c654742ac866f0aa22bf49995155a74a47eca8f8a6b0aa2155c15081e703f21f9c942806b10be4f1c8aa51fb829e4d14694868122524f1c2a8855700d647ec00653a58ab212c43f285ad2a394dbe8c682a103ce155c3f382fb10bd12062408029199512069b8802927ce1204362952d155e37446638029004a1d6c10087c704064f9c3c08f0b20f2))) (q (q (ReplayFast.packedGroup 6 0x19248d253e9900255729c8c8fb10e623fa945c29503ee4a2a7edc1a51fb54dbe17a83d2a5ef21bc18a831b202a01ac2a485b0a59b282c1a54e6b85220f420f6c1ed124e544c73590ad8d4637ac72488f71b4e35840b792f69b8b14e4669c2810fb90f2e00890ac83db1e040f687bb1cd637146698cb918be330441595130d460f2c3628ee5155e396c5728c85259a507c2fe94aca59b1a8c8bb8873004a507a1e5ce6b2a26367c3518dc519a6330465c81ed0f76008c3c0867b0cee34e4097906d10e623fc1ed83cb186251149b78aad139a22dca5443cb8d4619ec2f580a711fe178c33b8a17029a0ff492c83cb20624d842a48637259a047c52c90152a4608a41ad536f986220ac715956e99a7008c6e28e6b03da1eec3c0936f0d8a224c6548c5719563b945578e5b1ba24e4466986e50d46367c64d8c410c5223249ef838125ce2ed29b7cdc51cd6008cab6889326ee4dbc6148cd31b3e19ec62094911a7204bc7158873155a23fc4e683db07814dbe8bb8873142e4f7a6e2ce6b0046553c65793e91b8a1ffc01294f322ea21f49b753e98d464fa2ab7cdc71891553e73587ff004a008cab688f710fa4dbcaa7556d8d463b6aab5d1a915194b1e7b892c714b2200c789855924664302ab4c09101162de42718514aacf4974a2a5565873e2ef28c9c8032325558e2c18824aac30fdca5a52b7802e4adaaafc3a5039a1282aaec551231954060bd806aa0774d1481d800ca66f46e42a887eaa53315645c590fb061946e68dc806aa3270fdc18c829903fa0b520f6c023253232bc0f688731cd6205c40a8d1f11422fec4fdcd4f11f507b694c8bdd1972008c3e280251cd65404660882b03da30c44fd8909156a262476d86a31b3e23fc2f18c491dbe0f6c3248ca3177a0df45c349fb9db61a8c76f905d1a9507b694c8cb92a0233044158e6b004a2f740118caf0f8a544c3518d9f142e3b7c82e8bfb266e07b483d890913f6464aa8cca432a31540673580252532008c65787c52a02544c35194f31b89556e80a9559829a42d45ab52c79ee24b1c52c5553889e113480a551999fe16e40d78718a533008c94c95192aa31ffc9c4551980461f1494c95132a3239ac351954fa9e64f7aa97d23325094fae14b93eaaa534624a2a5519900215442e484c50d42161aa8bc08d011e11daa89c0231db5405e0069016aa031ffc2a885c90d4e161aa7ec5c90b0d4c56a2a8f11262953ce6a788fea8ab0f4c1e8814728a9525e78893aea907085c41b8768a8b74a2421d919b07a2515614c806aa79b00d4019876aa75f347c942536f8aa2161a76fc6411dbd476616191d8a5334a6401187c526d63b6c4498dc721261a8c93e937717aa310464d887306fe009447f8a171e360f6c6148bb5295e38aa849c69d12ae424a94cc02327bd46be1fa8900a3271a8c2f588ff015a46ba8b8c957120145560c990eb82d6073a7a0c5eb0c9240c2735c0232711370e34c916e95b313c401e4a8380d24a62132d28104ca4b423ecc37f07022e823b6c82b188900a6615882b1859008e01480231995088e05f85ea804700a466782230045150e3b68e6a84474d6c40780a9044623fc3ad83330bd61dda111c80f01522a0a014c0230052249c6e1950b20fa2bca014c223198e02a40118543100a1d6c01487d9040207d40ff92011a3e1544816806b02f217aca3b47d98152008c2a188050eb6088c01487c70fb22b642028e6b8406347c8164ad9900a2aec3f5855115b24e6a3ecc8050fb20b3c68f88f712da41e49d1876d859e20140fd8d4f0aa248022a1c223198e150c01180a90eda3d04735820125a210346d1875a9e830e1c20283350e9e3cb61018d1f11fd39ae2a1876d004602a43c08e6b155e37447968da310321d3c40d88b7094a46141ae838b28e22322796c2230f8e008c3ec8d4f0d4e23dc4b6907928d539ae2a1876d04463e6c014802301521e0491c94010d8a4fe473587ef1b4620643a7881b116e1aa420684a5230a0cec1ae838b02da51c433c88c90a724e845484e6b8052088c3e3876d1f36008c3ec8d4f0d4e23dc4b69079112a30847158c3895b31a8c9d145438446331c111802301521db42a18e6b1b46206c252946a8fb323fc7fb869d12d9150e3b682231f3600a401180a90f021f1c2a18da31036129444a8c07179a31b43ec8e5d1cc1150e7cd8a8311ee23fc202896d22e2150c83c8f41155e281460a90eb068a225419e945495072b6c68f47d99f364dca3b6c223262d150e7648ad88053088c01180a900521fbc4028da310321d3c40d8f9b028e1aa41ff8ff70eda12948c58db31e1a0f5c20d848727b60a044b68a81001e1b9c33c85390a8632e46608d7713ae1f62540c6eb0cf51db601180291b461aa40a38223100a1fbc54045439f36150c5568a7d0fb21db2540ccc71f36225c2a18bf7155a4f3433f45438a8654b24ebca811561150e362867a8447008c054880f00524554111875b040607ec68f9201205a15446a74223a2aa008c83e880f0052371c3d687af01521e049d7889528aa150c9b78223105631bc35188b71a79088e3c087af0f5a371ca2d833f20fa203c47080a90e8a464c46488b70eb6080c68f88f711fe21f46a78565214a14e41118bd906fe3112111d483155e2ab472d8a7d0ed21f543ee82b1050e0a243fd8a8313ae088c1bf8f2d187d) (ReplayFast.packedGroup 6 0x1efc05495d72bb2576c49255c78d3219daa69cbbd299f036c1b68348a99b38eca65867a85530aa41c78cc6a8db11242259014a7a7206c0fc875a9227347c4778ada8553533c01182a927a6244a909d3b50d012bf64518be69227244c69c498b8b521572154d4cf00460e3c57e9343131651b405493d31a7219ec33b95c70f8e578caf3891729a623c40b7840b1a9e1d6c19392130a9207ec11f82a905fe5332a69c8ff1b461d3ca6955ef8bd612946d195ed9b6223faaf5cc2f196e57a66238c151d522f6aaf3c67b01520b64a3b55e59b4623fc3ad82cf081d578e4588022ab8f008c9e994cf0cf60e3c9a1898b1a7202a498b82010eb6368c47894d382da0ceaa44c20129114f4ea6780232686262c0548d1f10362b6c011838f299e4d0c4c595c72bc622c43518cd528da1e049e98c2f29a6311aaf1cd1f103602a40ff875a93170e3c3df87c115fa533c01187811db6224c9ef86a3283e30a45da95e3115e22c459f927f188231f460788c901b610744c55593984e30746008c232b262e9aaf1c943073236fa7a0c083002a154c0a8868095fb533c1c78f410f822014054875b0a862aec3f5855115fa5786816867b059e57360b7806aa9a72a3c688889729a62fd27a0d4cf1e8202a440295cd0eb60804a3b4f41a99e3d0401153438d3a250469c4f419db64f7c9a1891323f10b667a085e2851b11c423982d903060a32aefc8a317c53f964a18fe4abbb07f496853438d4619ec9a18e3b0cee05042a88d0f2965576e041808110b5576634c9520abaf1a64ad755d59c2619eaae9ce1323d619daae8c0a920f257343e355cf8586345aae6d5cd24662d5c2f586770aa2215aae6c1ff1f9d533e1c793a6a93b52f4a67807c8a571a9491990d71f9e0b0c3f344d58d32364ca4e852b03261352ae0c5571629346e68d82c5082956fe0cb81a10255519e1cc9466aa7f11242258e5695a30c5c24b49858892112c2f2c011255d135634c8d930c824ed42f2438f804654fc1c78ad109aa54fc011838f15a226121c7d53f0f5a0e3c62f8cb9004656fc37c8c8509c61ba49de86c50f5e2f744588c172b8247c2ae2c76b2b8329e44d08ab6ab7f0e3c618953f0f5a317c3d78bdd1972008cae0946d2b7d5706ae0931cab4b569465c55c180465704ae1c93f215957061c78cb9004654fc0548c310f5a317c3d78bdd199a57144588c172b8222bc64284e321663124ae5901503da218c43695b92b85572e42684491249572627190b2ab8f22bc01155c5871e3334011953f01521eb404188af2a421a64352881f2b871d6cad893e4ab83008c1c78cb92a7e30c43d68c5f0f5e2f744a695bf989222bc64284e3116242cc60b438faa7e008c1c78ad12b82135698e80230dd21be456887ad0f5e02a4adf84d51026207c9198b370bd6030c32c4ad1901e2b42ae0d53f071e26164c2931ca93311549a2807a930b008c8fe898515a324fc5684985804647f44c284d4a3fb204c40f814716ad261641f87fd0fce0a64a97438faa7e008c1c7880f127e42b470e8e1f1a3e102ca3b438f80462614a9f87ad0f5e1e041c75005907e1ff48fe90050fce52f4a4c909716320a8a1c7c6e90df2338c1c749df9a66277aadfc6e90df220fc3fe87e7161e34f45884985aa7e02a40118985101e387470f95bd9a3e56d6167875a930b54fc3d680a90046261445795b5124a218c43695b3263956ee33d873f0e43064c0b58720ab671d6cad995b98d32364c2f5873f2b6f064c9da55b5a63a54fc054802310e61d6c4a588af0f5a56ce9b895b1840648cc69e54d3a9a62f0aad6c83f0ffa56b24c2c023115e106ca9f87ad0f5e224465d8bdf18c2321c27188b1183208641b7898523e156be33d85eb033a4ed2ad6d3c72b571f9cad4ca930eb5562649f92491a3e205c8bc52c78232047c24f4ac59c82213422992c708de2b122b5c5572b4e15ac686555d8aae5572945c3f725154bde3ff95888b6340543e285c300462534ad3884b1c8216c497b87a50a92222c4128d4105a20d5ca2e807eab4f3c4c5c555a59d52305aad1c1ed2a4156860078011144911be338846eab3f310464d8c7d181e564c5da559d9896329460c8c872b262efaa9fd53f271242b476d559b9162116aacccca9156e31f222dc083010a212c22d8924ab2f1e942ae553faa7e008aacacbd518823aa46075593836e1c12ac8c04103dd563e0e5873e8a4f008c457911b0bd6179c29386590f8a071c1d2849eab171a94ac5558d88a63dc403e558b8cf605049a1d3432a4319ec9da85eaa00b401437e85cea3fb019c0349520a00b20fc49291fd17164012ac4d5891a3e3872106c55904195626032883f242a0b1470f44a580ca1292685c4491a154ca6060940283db112c37f892481d703ac01c4023804607b465681ed2651561e35188fb11ee0fec6a785830af25616a5b85eaab07288c6bb55819a1e1aa468ecd1d11f555fe2f385e32afb40c497d46278c4e22545d646278c5a189c634557b97e218b45d15579853246daabbc2f303ca090aabac6490bc555ce16782cb04e955c60618a6086ef310c1bb8bf49e43051c79091b8aadf174c29751f9a3f245d2ab6c1fd00d55576560952ea59332943168bbe845308a4964554faa924abaa91c2a103cd544e0b98175066d52a634d85c70e7107b601181ed26d151166b088f6a83f)) (q (ReplayFast.packedGroup 6 0x3ba67748c6489cf22a4273561d98d224ac63b561b98ba1e345ed55d5a30e080413f827b0622090aa8dcc191d522f7a616cc0d1d522f4a361cc2d186a30acb0b8c01178e10a43c6951b1aed139e63582a909ce50a41ce86c312c2361c46f864d2baa4a2434d8677289615e43aa55d5866a0cdc10195f32ba94b366368c6518ee2eb46038529189e2f3419e84e325991b0e3618cc90d8650caafac20125a1461e0fd91868d870aa463584e728520e7445295f529a2207c36194318b021d52811c6532045139e63582a909ce50c4a1488a51992312c6438cbb12ba29b4455961518c230645df961708d62f7ab0cc6512c2550c663584e7285250cc45282a912ba29b445596152c2e50c422dc8ab2c2e226c636845b18c9585e10083a1230d585632883a311bd43ae39f90eb0cf140fe3fe87550eae512c81f56138756237ab08c67b0d02384ca2588130ea9583eafd8369174529b64ae864d0b9a237c3a087392016072470987319a92207c164888e89cf31ac1548731186632ec63a8ca5190e312c3059429114a4f74668934f28be412c1bd8aaf18c2281408185f109ce13a44558c1921ea3aa45368bbf17be25ac2764a6d97322d4458290f51d5229b45df8bdf06ba0804276804504fe21e422347318e62583644d8c6cac174f741f58c6918ca30e463b8c4f08460deab04c7fd0eaa1d5ca25820303f64802b03d44b2c0b5394adeca930fd51cc61548c6b114a50a444d93dd184231a46328c3918ee108c0298aaf140a56f41d188ab24461cc2aded3dd18d230845c195bd2c070e349114f919f2e014a5c1c851180e30e45d6836918d2319461c8c07175a2e0c703cd3b0c0912ae4ae864d11be12ac8054d8792c219447c8460586d2381a255c95d0b9a361c39c8121219214d42558604a01725742e687410e7205dc70981cf010602048059601911e22344018860abff08642fa55fd863a09f413f81e104860bec17c888d0e6e127aafdc35f06c62ea2afcc89d17e957de167806aabeb257c154839d1152237c33d86772bee57c494485510af215ccafa55f78cae57cc19b92890aa215e42e495f58a92221444782f110c157ce053816d019557c619b8119276a067424d49cb9936329c5e98c3f193e272c60655bd98ea31dc5e68c65175a56f461c55e3913e303aa68c40302f60cda26ac78d17a90aa615484d529a22aa435188d70bce19ec2f1816d004a343ca7854d189aa0aa4aec94d0abb7575c9d155d98f564e8c46595d79fee218c6a755d19f2e2dbaa68d4d11d2956e663b8c69126630e2ad5d26d12aa36fe1ce8dbea9a30aa426a932524db25446b38d1f24dd416693688fa89ab0aa4ad584d52781261e04194d089ab0aa445284d52b56416405482a91152261c3c095b90f66568499f95d0a42f080c90b875aaadf00f403f956eaba34d2c7ad55b991560aa2ad5c4d526b1568634c953f8c86178aa89d2892a26126a865d0cb0ecd416626a8cc909aa50ca4c3c2a911561ecc3d8804b0152234c46890591506261c3ad81fb2402155c2a8953f00d6020403e95130176051473780f9015554fe42f95aaa9870b24165833aa22f154434d86768b630034ad044d585521eac26a85b0936b29ec1b680db222d135615487ab114a4e5415487b90f561edca618c6109aa54fc4548ca5190e138c9bd8bdf115656e460c94a1136a2efaadec6cf1711447606283a30c964472a61c2a90f6e1354454953f0f721eac44c8c5718522f5464d8c7d09c64dec45595b9181e530c5da55b9818a192c8d2950924654b3675f80db06da4b3452854fb92ba1edc3dc804b07520734328812b0e8239bc0d094faab6f183430d8bacab670734328812b1cde068424d403b83c200ea1bdc4e306f556be27195a38d9e3d9aaa2c899190d54fe34c8d930c865514adb85e68a5314a46105213a33a2ffa7f2cc5b1056318a49ad377196519f6637882b18ed16c665488991975146e6198c6117be312cae48c1889ab0aa43d58c6a88b730e46278c072b922f32154c0230552146c22d934325ee331c97b92131fca311a22dc51b0552249c22d920f263a574426a87be88b7146c1548927004620fc49288b10ad607b498e84d508b602a4aeb41ed924e2494a4595cb03da54fc007800d0022297c49a90148a370aa449380230a3634e42d895a3268619f43e055a38552249c28d8d392b461eb476d55a380460aa4493851b1a7216c43e280a91fee203cade8e1c9a731a8c69c45b18b62562e3da8edaa42724ec65045b18a360aa449380230b624d0c33e87be90c7206435388f68b631ebc76d451b8a3616c443187ad26d5218e98e8023055216c44318927115e1f14054921326e234f42529233103e2b6a909d4d310da56e222dc6990cee41b4909845b29a6213443695baa9a7575c49252138d32572cad1886d109656ea431c51b0b621ebc9b545b18552483caec931c8b4b576c0f6451b80461e0465c8cc7115e3214af18bdd263a56bc3e28caf1162305c10c88a117f6146c41488631cc2009453d8f1b1416534a28dc0230552249c3e284d52916572cac581ed202a16c428d85210b4a484c2f455af97ba008c1548927115e321465c80a90f5a317c27195af10da218cad955af9162249460b841b2b5e08648f8923314f6204c505875b068a080caf3c36117f5578e3d79388abb30aa4493802309aa) (ReplayFast.packedGroup 6 0x1ec477a46918d223322aebc3a31de934ae40391b895cf575c1fd96572cc622ac69588ef0d4e1aa468f8ae704e6462c0a791b711b236cc14894930eb934ae1fd8a171b46206440d8147237236cc786829b1a56118ab31c80515ce59863ad80250ead597e4518becacbb42d41525621a7ba5884a3252038d9e480ab2cc7ab2085591eb238e952cb22fe4b10889b17f959664519647ac8e3a521b9cbcd06e6301c19e8dd2acaf24f47fbcff710c7218c92c564798e25884a14560d83661c5a6fbc8f71bee23e2b04ce572b1b1154a4c512fab1a053c8975499829a373404086ff29320c362ac830cab1b215414f958d0ab21fb279ec35f140a040c213915d068e3cf42f855e9921a242420d88291ee1576672b800d0022003ca0355138ab20a8403d54338c9a1ec446f53c989ce1bac37388ab073a258437487ab08b6237cb0487290e4a4f2418a849f05fa22329e4c86108ca544a5c1cb8318d54ce63288e6e9f433a5419186c3a8f650a2191c32317ca30743618c2e9e030d9c6e946c389ce1ba461a8fa1242230cc49686e70f56116c4558c1f2c121b0a22dc7b71f890c8e1918f012422116cb068cbaa423254caeb445b88b650d2802c7b32161116e27386e70f5622ac7e2845b2c2e56e27e2c95d0c9a173446f917f23453c061918fc518d649b47804fc5a00a31aa191ce95285241f45fc430986120c8c7e2931c86470c249e48c3106462fec6248ccf004632e4639950b0846336444d8ccd1db6575c4b68f2d901e1d5c9088f2ca0b308048c382ec8a8720142a1962701521d6a191c30927922fec1918ccd1ace331a176c27f04f60bb41214ec7836e0da43028a010e09359e49f8d671a3e416470e4323a6720c269e4830906462e0c7638cc928663b1e4558ec6ab57226c6434ec79706139c4528ec70e1216842d78de508ca31aca89c7ab12be0e7444288112a26207a763c95f17060e7427381a50332126c201928918d61eac40f8755098e512c2c089d2970751ec8fb95aa8647591c5fc4309a7920c2465b8bf518da49b444d8cba86134f241848be5185e3084936889b18650c2645583232792139c5c183091d8e51943628ccb2bd2397c9ae4323a7922e0c1848ec717f2595c78083a109ce3794aec8201230e090c13b83230669595e1848ec709ce1b144b594292cae59641d1865311be1ec46354ec786123b1c49e8bf92bae3c02b2dcbb5181e582e71c8e530c093b1ea43830989ce2294b0588ab27ba1b14b2b96590612226c6688c4b18322f7c7638e5f1d51596658393dd1136321c6528cd106f63182b2bd3271136321c6688c4b1832358c5df560ba4da588474a55b98a36321a5c1d3c917d6229480284e7115631d461c8c770d8a56e48258aaf140a2e0c6038ea9179a0c24b055005a4da31c27f8c855129a0c543fe8ff120094f2673c93c8acab0e9c3de88deaca705140bf4add8c9a25743db88df0b9a2b744478757001e0b241358204ac271ee4b0943ad91be22ac1d650bb8c9a42eab28c60d18b9593e32685cd004e593602391a2ac9728d446f4add92ba1edc2e68adcabdf0c4caf756499ca62162755c88d1d56221ab23cdc7285159161d48653224d590600680112c8139e673c8b468613194c02287bd1eea1c240d181990611590e0068011001e293ab20c00f151939e64518e78ac4b5894644533d8ffa4f1a73cd33d18ea39e4b10c9510f565882b1fc57f0ba54cf6470933cabdf1ee444353cf92064f3a7fdc0131ff5244e48995eea95b1a8ca5652a58c5e4a924a4c79512914b660d292d8a3eb1eb48fa52118f5a4842af8c78515c94b961cf92e4a3370fe48cd4ddda5f237726f3c9571ace3adc9374a9f92b62a7c6f38d8c86b30d642f15005ac0e4012790cf2100d5566e481935ca077053c81d5169811e45a2ab7c39b2be10dee309837aa48300dcab74b8992562e227fdd24102ad13a62748ffa85b31a8c16c54fba9f6361a183c08f060d35e61b98d7892cf1e544b354b1887a52c2a56d4ad2c754a963ca92a4929318bc4a452d981024b627a7c95f1e9d48ae034922a8ad71bf42b549139226575a906c93f2b3526164c2920caa8710f4aa154838f0e520aa1ec06928793b560348ed4a9e31784a784b7b92562dea6f9c3b71be555c63229570ac7b183455b558d90aa5632a64c147299111f623e8e3aa44b161491252318c2648c2583c3b7160d583e233960eab972534ae553438dd24d0ab1dc6a30bc533761948cdca94f0e1c6c252bb9176529a2fdc5ab0bf547b604291eca32317848c8492392464aea8a4c4ad229145ee169917a9c6f0e9471b4479811a023c23c5639900a1d5ab1bc6d12c6b06bc38b421d843a1da2b19c82f2c5f08843b4562d8d9e3b92b03c7fd17154dce40287552c0e1d5a273c2a909ce4dccb16962f2c4f20142a18756a6e722ac9b955db884638ac7df942aa6e7589c65b96270552139c45295db124e2554b19962d19963e6c1d18c2f18e24dcc5578f01140a488caf45633915222acb138c2f114a139caed895312aa249cb138b0719964f3c55781031f174c9c6418bbb26963e2aa6dd4db182158c61018756abb7589c27395db2c5f589c992562dac4e4e8ab15c2cb2c53223c79385ceac4f139c4a882a92c4249b474a5625987624cc63d50f58d9e43d2b11d0391a762162b10c863101e2712b0fc9c30275)))) (q (q (q (ReplayFast.packedGroup 6 0x388418f4ad59af2294a52fc89d190d1cbe8c1867a88d728d45ff44078792139c4ae87ab11561cbc37386eb1666297c235840715aa44c417782f51b96221c40991b895ab37dc0a395f3103e3b5403585cb15aa372a6fbc3d307b246241758dca880f1bac3d5895d075a1c9420391311a430bbc4464a5f96660f2439786eb0dce1b1445584e70f562574b0a903f14be101c89882ef111a372c443871f103e051c33f944b0aba005c7d844078d6634840a38d49080e2d9a690d0b707b21a7c14d867f28963ec252fd2b32c8659043068a5e9667139c1e486b3115625743d596192ccd1cbe45584e70f560f244ae8b330e5e02142e284631bee3804690869f1c26207c7938e2185820b2c1e84df78b8a1eac4ae96191a421a7c709881f06323c9a690c73f22aa19ea397c3c909ce2ccc69088ab0d6637dc700872f08d63bc434d869f1c263884b424ef192ba34a4778967903f6080c7f050eb9a520a6c1488fe1a6c201f2778d18907f2172c7f0446b934a4accb2189ef22da28ec23590168e5f38043d586b312ba548c1d69611028e207c6a48755080e2aeca2583d10cee1cbc95f4e0180961eac359895d0ca25854b088147260a3bc440f8d49024a1d542038abb28960f4433b913108c60bbc399888c9bef0f243d5895d2c320124a9183131b9637dc34f81470cf537de18987ab103e01acaf781ff1c0209e2690c95d2cb21ff4a2592991b9e13342e587390ca243aa599c7ab07920534b084a5f860a0044006800f2566590c4f7901714be294a273c3c91a4239e41918fa111562e0c1e48e7906463e841ce896109ce1bac37386c52b66012403096472ad64b345998c8324ca4d22599cdf716664e8c17793c70942072c86b53a3893612640e582f105d6435c3f34b3388ca217c59984989bef4a242008551100e4802690c3c91a4225846fb954f2a864e8aaa7c6eb0dce553aad9cd87075207343288e6f0f66012a99cc3a9039a4ce27adc961075256ca690c3c91a421a7463583c91a421a746fb869b0ce21bac37394292d0e46249b7800c9a4334849924ddb92a6521a690cdf70d8a0f24431926711563484a1496651eb5348645583c910c637dc37594851bb6512c33a8d2108c64dbc8c4942890c7254c43188faad175a0c3aa96898af201aab43c3c90d361a7c70993212d0b080c1e74d219b9a54a485a83d90fc23482b41c75905a21d52a1acc87197631845df8bdf08d630629a2c30d029a4d146e6807a861b0204041830c9bef0f246fb94349c53080c19d4df792a61a747148df700ee0ffc92c857f1a7e1cfc39c95250ca2073ab40cbf5113a32eab33c0492ccd346665d8bdf183208649d84af995f22d145c68d18acff2bc459e8b851a3159f6121827ca9eb1184a7a567b845e09f2616cc27185a30faa8dcc332a36312ab3cc273028e4dbe9b783d6acef15f4b3ac88f110a0bc418f4501993a2f4c3c685008417082c176567399ce47944865671841e1a42b37c81f0ea959b644e8be2acd714d4299857b0ba559a65c38ba2accf50a4b23c7b3074241621e4c8a907913d6eab58f5a9e9b1a047a6867aa15732a47278caa9c2f42ac70b4df1988e32b47cd8c15196e37c45ed562186be0d9c5e155ab91fe161c92c558186be0d1a6afc71b1abe3b929f4d3e923ca4fa4772953caad7586c65b550183fe1d5a20cc2d30831521eac08df69bb73a04a80867e898313043aa46c391363192348cddb12150f261e4869117061b0aa05c8a32c811b0e74a83c98d2222ec184947b0d863ce41f7839d03f6080ca4387ab1156257c4529543079210c4577814f102237a43aa8885098201fc43043c9840607ecb0396590ffa502cab5889b151a0f24b20556b94d60f2472b548798e21a44a3d9486aa47395c44d9640aa3f155c33f46c38d861a42a80c14721ad1a463488c652a0256aa9abc20126ad5406348964724da320aa05c4c1281654a2348c6912c8e54049368c6aaa27227c64d55018d224c929f4cf9b121d4c26150950126122104007814d07ae4fa48c443c9829e020ca89951f066646dc78b83c8aa3f053c0558f492075544e05b80e701555406421829f2611526662681b717814eae897800f27aa52628e2c3fb275655e4788807d00f647129d5cd1f142e202c79043c9829e4a149a2868107921544a8083368d2322943484ae790223b3a52ac06700ca208a513c1fb2a451a4645d83092c8e2b9c3488a270f5622ac8738a55002e07ec6a4806720d60fe40a391b907a60a6c23180830aba4eaa52ad0e714aa2bba873c06504063522577d18900d6051c2184a5590221d54577881114a92bbe2ba84c10b0255aa545c4e323e1297e415878d1f2929563aa8575098216048d490e6949f17242984a2791760c24b238ae728691a46b1088bb0612591c57388ab0d221eacb0396590ffa43ec3ab81fb0406289ca94918900d6502c2318f1700f602ec81d4a27898e1544260858123522a2c52f8a8714aa293c513842906f51a46b2388bb0612599457388ab2c423054a42952908365474a89835d15de1a446384aef994e487c5d98aef279d1a463488c471996182c3678e851775544e8c4952923160cdc10195f3237201ac14f817b0176118ca89867eaa3b0e8cb2b5485900e1544a72951d1d0252145c98681029e547ab32c7b32c2d595e8c4918b066e080c060806a9deb) (ReplayFast.packedGroup 6 0x19641d2849f0932046416992870bd524764128ec32b861ba437f86fd0df222b4452838f123a40549bf966f29e24bec26585cf2d1e207c3a9816f06764dc2a51cf4f2621247676188ad114a0e3c41295c30df21ba49de86ff0dfa1b1448e95fd29e24bec26585cf26e222449cc8cbb18c2395c4d087892d1e2a6440f8753119205bca51568f909a245444255fd8bd6178ca5b865901865a2a48ed5fd1d85209676195c30dd21bfc37e88a5123a2094963d4e91c81209676195c30dd2229448e948b0882249c37e86f9115a3d3c963802527b2160c0548824a9d353a41e552c78882229418a85eb0bc64b1c32c491d9d86570c4529389114a3b0c456838f123959be2f585e30cb2030cb374f4f909a253418a8eaa923b247448a8ec30dd21bf47d788851022207c0a38f4f0dfa051c0bc867f26de4f0c2ae53d5801e0a6c9ea83d0aadf4a24ab7568d873e488a761c8a51d864e7220bc49b082e127ab42c5eb01865792a0ecd3d262d3b0e761891525f13b0e452941d2d0a22949c48ec3122a23dc47d95872d0f3b148454ec392863b0ab42c8a5283a229437c86e9122a4c649c49679a18e23eab33d2f7221d59760a58f4cac9f1d34012564d8cee02140408def2a415906ae19388ac474e24b08c9411a7157f6ae1910eabdf30347538c3ea63334f498c55b9817e548aad9c5b12af3224c80a555da7be331a044c1c10111553e2e78888aa97330465787f11999550e3c78791179539e691986a10ce20a4418785cf1cf20f52a9ec8a5263154960da8472aa472a541fb82c307ad537e0db8bb4a95322745f354859cc62eeaa3ad3c300314f269a28e6ea5ab4f0c96a53c7a17a59aa9e1c6fd0dfe00429d1c6fd10a655729a2c1d302e605dc2f352c3817217a295fccc9188e2eec60a8ca1190630bc703ce071d1d4a666198c4b194a30645df8bfd2c46321a948c4a526f5480e1d095609a770d1c69d92c2a36f26d480b50d191422fc281fcc9b176a303c6148ec718f9402e755888b004a173c2f58573296d3f966218ba9187630dc5e489b518053f86adc8cba9f434314b1d4f5b8d46561c47d90c522b617aa7a7d4df0bd53d06056810a8193446c0644f2b894a01aa4dac4e323e208644da4ef18d0219dc0b88f409cf345ec4444e21940a5602707cd3f235137f60408dda9be3312c2148c189bb759741ec4d21914e139a5c1cc7d181e21645da4b6799122ffc60d885917812bbe6fe8c6495bb0a6440187e68d7b310435e8c9a94db0a541eb485d85fa21724ebc7d513ae242a431cc6518d230e43b08c068edf021404187a50ced1af663e8cb3181e1b3c170920289cf229419344ab8f7a0eac70744079fca31621e7c95d0f725862193c8a906470f2420383271cf20c8c7d08961073a50cc5c143278792101c32683270956449cb2287b70b9a0e74b2786e71e9e51d41e744ab87920c9c4b084070c9a59542558f3907de0e74aa192a12866128419b91d9039a57cc1eb44ab87920c9c4b08f2b285110664b0864d2caa361cb2643cf8c9a25843d896552952497439784e707a2051c25e8abb00d64f6482a43278792101c326832712ba1edc2e688df115610641e78fc52c2a1b9c805441990c61bac0cb8740879f0f3c1e484070c9a0c9c3db895d11be1acc2e686bd09561b9c37591a30ede1edc1389523111a223c17b90d108320f4235ec7b712ba29b437386eb15ba204c40f8e13028e42ec0ba83d2879f0f2420383270f6e257445585cd0d7a0f3c25586eb10c744c46908462879f1edc53686eb079d1af61e484070c9a0c9c3db895d11be1acc2e68b67079e12ac37391a30d7a1dbe1d6812121761a6c33891828d7b1edc1389523108622321e7d6070ffa2b72193cef11eb622ac19383cf0d7a37c466546bd9de222ac19383cf080e0f24431876f14aa1af48c488232d0a0b1c8db46bd8792101c7788f5b11560c9c1e788631996332493387b1083619342e384c70a5a135c35e476f8f622bba35ecf9b28022abc72d889b18da0cf43b743cf8792376c35e8fe11c42462441380652af20f3a710c69b0aa25494898846305ea1fb235ed4851fc2202470991b9053e1f84a928462864f3d6c77883271c420fec635432791563d6c77883c9080e19343d8886324ce40fc35e8aef2252171c2638537008e0c9c6655129a3124a444114aef8eae1d540fd8203098e2bba193cf9b0f620f24326951d0746019c034869b0b8e131c8c383272d161d54296823f0cee1fbc7a186c52a92242417f8aad050229f43eb8cbea07f5214a944fe1a78e44a42318e130dd64a127adcef10792101c32696650f7a0e849e188de9de33a541e4886328512d9e375934490c71a7443144e796ce1d62203c3c909ce101c73c83231f424f245c144078792139c4ae84071fc23ce41f7839d066e40fc21d92991eb60124af983d723b21ee47784f5b9b0e3d6c3dc804aa53325741ce903f087610fc1f78f392b6607ec10195f31c2610c433f944b2cb140fe1f78d0909360734af94fe189ce0f2435994289b371714373888d06361224709873e89ab366c26a8c56951731f462b8ca9181e2a2c5ea4ef192ba0e9cafe8026880f139c1e486b3080e31aa710c3d307a2051c0a791d904e5135626a8ca8879f0b441e74e01988224b49e24df79ec254f4214954a95ab407480b89a5002227bc56a916c9667)) (q (ReplayFast.packedGroup 6 0x105e06488a50dfa1bfc3748485147e105c96380c9082e22942428a3f234220fc49386e90dfe1bf4456912f08923fc47a78315161e402c2938f12882f121437486fd115a229420b8e41198e0e3c7a744178192121451f88a50dd222b437f86fd082e0e3ca514a3f92863e02242c6e901922294242892729161a8c724830a890b229437c86e9277a1b1406488ad090a570c1c78a3f18be2b1465c8c85189230c49b89389156e1ff48588a5111622f7450595a4947f032424288ad114a0e3cae186f9147e36649b588910ffa42c428dccbb190e22c428d4d998dfe1bf48979310947f1214509c8a5283912164528cc7082f105c9d34451a25e4eac96a441781921a8c48a92f911ee23ec687816f02f219fc836911486b3224c65642ab82f2446a064c8af06b2114449388ad090a0aac06486990cee364cae58a130552105a509d5cb0d32216c33b8d930882053449291810f4a212c4c5800f0bd601a41529101206103261ac84850d32114449380c905570d6424286990cee11444938d39115a2294a349319055617141548def29a6219c3aa93888b4b07f413c4485914a22b41ac8451124e34e4907948b090a44a42d2448586b211444938d39114a522c90788ad090a169615485a50d4a48cc350831b1cf258a22d2c8ad06b20aa422889271a722294a4588b1241e572c33b8d990cf512164938d39114a522c90795cb08822494425955929d1114645784511426253c1ac86990cee58446c988ad114a12141c795cb0b4a105e51f884b04be1c84add95210b9621c40a0844b00d612742008416947f253c34c867729a624946cd8dee90b7191484645a5ab96253c220814d028e4604761448588a20d64509894f0d32032633b96111b2622b445285a501924ed49b895210aea28fc6f792890b3a0cdc242873e8193253c34c86771b2611040a78925147e16a442d85e30bd643ac178864507a20fbc0644a1386b2114434c86771b2604bcb0888a523fa33346428c49198e252c98c82ab116217146188c171bde0f8c20e94d3078221345098721140a1cf43028645177947f61ac84510d3219dcb0888ad114a4d9415491fd274e4c642e585c51bde12949bf806aa7c71e24572536586b21144b0893a70557364c0a686990cee252c98c85cb0b8a15743d2845305554c664a58d930d324d9439f864522a947f6452835908a21f16b08937088a322bc4528451115a32e462f8359190a331c1c787c5129a22c460b912923fa4c6491986a106361004b14938305a22ef46b489b517b94c6633b867b1a7a53c42ba85e72ade1962894c8a5129a572c22089251096556a3e2c8ad114a11443e28cc7071e44a48fe931924664dfe8739388a647305cad286052aca2f7298cc359114a19dc33d8d3d2c9a53c42ba906d1bde097c2f380830b3a576432c51fd914a1f149b8512988a2229445687c5198e0e3c666912924664dc444c90e7195d44a622888a5115a1f14663838f199a0d6433b867b028e4c6469e93e48f8b11441ac88a506f234e2228c8af08a1175e18c81fd04fd114645685d724661a8c2288359055247f49d390e726d5114645293bd0bae1a8c350923306b222b4228844107e21f148fe91292a6a3b541e885e1058622c46b487c72ad6134c3ae8a971a664f8c54547c588820e3c4a6831b124a212c2e793d9111d11462eb86a124661a9445287c50bb617848fe91891daa548c54a833708aa114498281fd03a6012c99151fd8bae246e452949e8f8b22942eb86a306b222b43e2838f12364e248fe95b10eb9246e45293708f8b175c35193a68baf22bc45688a50bae0e3c3e283590cf619dc9bf891b129a22c46ccd3052a9e53c46f78a3f1b32179c241831d091219640258122aa9f0d6433d88a51a7a105c0ce9520882f2534ae1867b124a212c39095210bd6178c0a09031023e105a48dd37f115a22942eb838f0f8a0d6433d8677123653c4836825f1bde15d4041859d0bce1964aa795d9a1ce5a34035831f028a22243a99144aa9f22942eb941dab864dc29bfc8ad114a175c1c783590cf619dc0a3931912353b0e492968b1d854c6683694492a82207c956c1f90ead246e45285d72b86246a943c7830f12315a761c84b2bb1175e45785d69d334a249c145d7a74e22941ac867b0cee22b474c82a91d8657f4a7889950cb215d488d814528364c5c0fd85d6a237368c03588ff059e1d5a761d06d26313a661ac8d390f8a19ec33b8d29028e053468589170f4a0f4492c85492559342e1e68d4111fd24764a18d388f8b22bc3e288a52b860d6433b80851bde246e69e9370904b0c3caa747c5915e22941ac8677010a37bca0e4359915a229437e86ff0dd23b0cae183590d4a48cc35085cf104a249ca4592c706363d3c2248b1922f6207c16384990f8a09a468548258dd21bf41ac86a10b9e48cc35286831d86570c45288ad0df21bfc1c7891d202a317c6428ccd197221347a7830f104a138c6248eab111230c41f1891b0fde207c16388ed195e0bfc55387851d31247676188ad114a0e3c37486fd06b21a842e792330d4a570c48e884d061e222473cc81f2711247637f86fd2621209637486fd109a114c73c43599d86570c37486ff0dfa229448e92c71d86570c37488a5123a522c49388250dfa1be4456884d1e9e0c54224900b06b2593c40f911b0bd50d663e2852706b2) (ReplayFast.packedGroup 6 0x2d5a11cc23917e50546035848502a10b6637f86fd19ca003a154c8a5019207b4264955c83db052c45281ed05b248cc35188ad095e15ac05f85d305511ba68bd92288ba744bc9d1903a8ad707b416c88ad0d4648cc452856b05530aa4b4193888ad71a8c0a5912f27464eacac692c4895f246c16c44518106155c75742d983da052c06488a51a1a38ec33b867b0aa20b64a0f84a50446178c82e85eb00d618240568451095e548403d88ad03ee0a5c4588fcf06ae35a45c188930dd112be0a588a5029a1214a104451810244bc0a842d983da0b6406441ed8296032437e86ff08a212bc91986a10cde174c67081ed1e3633c49e1800f001a00f4456856a99e3052c672c855161d338691986a50a56435c7e788552b792c5666e8cdf17f512be22886f90296032445681ed283e129411185eb296e15642a88e83095e01ac6cd856b8dfe1bf40a580c9114a15ac9578a2980fa0a4caaa498580ce019458a88270ab253623f4c7b524ed07b645281ed26e111460f686ff0dfa11440a541ed8df2052c06488a50d4658ec88a86090c9207b4a5b85510fd2129468794f28fd328fc3f495e502f240b23f4c0ad147e22c49ef86e9994630c46248c17190a3b1c5de41ed922a521a0a5c0c9114a07b4493814b2342483c34c86410cee1ce42e08def1dbd052e97c814a83db07b420bc6e9114a032483c962283db229466388a50192105c26481ed2a7a13149c494f10d46261220bd53d03da105c3f484a5115a0aa4b459683246619da3f4c8a527120324a9e8f1b03da105c45286a3123a417488a8a29015a22b4458891324fe336c3f44b83a07e3102412c79b2d050c961d28f2e85b355d456241ed882e33940f68e6d115a0b6406484c924661a8410183f7170636646788a9527aa00442ee924085b3105c0f68ce5019213244568e6d0cee19ec2f5814d05b201a41fb8d9919e2565a16cc8570af23414130c1fb0eb507b64528cc719ca105c06482d9097613140f6881d04c248cc2f09523152a053c0fb915284c3032426291892892550469c829503ee0f4416a918b0882098419241ed99ca032416c84c52312105c45286a3123a285ca0f954105a222c44128ce1115e22b40568b2119b607b216cc8a505b24e226ccc4531cd5098613094d69a7343ac89e4d05a6c2006216cc8a5082e33944568cdb01923c6c351891d20ba4454458927f14520b62678c08501921324682968303f20a543da835699cb032420b8cf10992246c6724cf1914a5572672c67b1a52051c8a64b8388aa053485a4417914a105c6634705836e0da438244178192105c26486f90d8a22945c192330d4633945148f1b116234e4b414ce592362e0a290c5211f112e0e064841709921be43628fff0bd633943249317094a2e0c67894b711625a2c69cc7810f6a134c547801b19e722446438bbf1e6e3062678c417262e1bfc0648fff0c92132425281d104461bf4678844107de4f541e8947505d6245424e4cf1882e4c5c45686f919ca2e0c0648fff0c9213242f580ad1162224493f8c8719762efc625959d19e637849164b83819213244894417914a105c6634985a9e62094410414b8d46561c47b88fb02960b4c4104825a9e6353c9144417a21e105c9ef47e991922a646ef95930fd2320a257c4af1e851fa660a8ca117763b1c62347c589e612c211ccc0f04722e0a2b5c7c1008e14c223ec48d092639ba20bc9152b0d0b6605681ed91922a646ef88932b3d052e262857905b219fa064c56b019211f441f81ed0296105c45286991b26445c4a58d0d1c763fc4a699015291e1ff4a4e456b819211f441f88ad082e07b4154856b0ffa581c7d787e70e431d5c44482eb152515ae452814b0192105c23e92f7199a20fc0f688ad055215ac77893e48ad722940a580c9082e11f497b8ccd107e07b445682a90ad61a9491986a11e261c843f493e48e43209480a456b8192105c0f68f4e88fb052c4528cc683db052c20b80c9114a54bc89793a3090a563480a414b882e032445688a50296249c69c8721107e24942b58e4103da0aa488b94d308fa1a646c9948f23c61f12390c4170296249c69c80c9114a483ca3486991b26343433b89850aa224942e888550e7e559c390414b882e032445688a51b321a646c98d0d1c7619dc2a8814b107e0e3c7f88e411e9e1f163fe949d1d85052e06484171b321a6471d8d93115a39e43e28cf10552052c34c8cf10192105c33b85511c7634346c995211fbe215476c4fdf81921a6468684171c764aba76cd49d21ae1d4c0a2914499e3032420b86770aa254bca94880919e1052eae9814b10124ab403d47c59b32105c45287c49cf3366420b9611221d36e66308db9190d366620b80c9115a22946cc883f071e39e476c8ef120161ff4b03904321ce3c643ab87e72aae2d5ca4e8a929de3020c7f886a524661a847898fdf0b9e222416082cb0592345c739807a8fd33f7c04285571de201fc3f480bf1526515a805cd992cce03227f8ce3b0cee19ec2a881411e2652ca7a7ce3b291e548276cc8a50192366497b93709d871d5c54987e69cf3032420b883f1c832b74a974d99915e36626cdc2031f9d366698b88ad082e22446cd82a9019222946cc4d9b882e0324a97912f27461214b044d9999921a8cb138e3b291e34f2562d0670cf5149e63d95f119351216351880d1db1))) (q (q (ReplayFast.packedGroup 6 0x194c01d831700d6022405b80e71aaa12e46778eda81130e946c2403b82260e946c280391c6e07f403581f3074a011413e8113080a029405b811900763bc404480ee845310142be857f11fd044e05286530c924c72077c4b9002213bc7a1408984b20224121403980720e9406081c71ddd02262228088814b00e41d280450252365c0898325018a02dc0e080a501de0bb4114846908fa124c23e82ed00720c940e08045074a04a406287a91a7208c40088e428927124c8d185332cd615ec2eb806a88fb00e402283a502520294062847d09271ef498e447d80720c9402283a5025202dc06280a505da0704114803d09e600445af95d518d511a630384f12a190bb60778039252e0bb408980450f5213dc29a85bd00d60c460fe83171c6d0bb60428039064a07041d2804505da1ef445584ed08fa1254938967c85db029401c8045074a04a4062931c81df00e402283a50252031417680ef1ee90bb601c8325038201141d28129016e365c08b822915b201141d28039064a07041148d97022e044c1768310845307cc114800e862301141d28039025202dc06288b3116e2c0caea8e4285db045c00b801116be22cc45788a90e0e008c17692f12ad9045e38180c90e1102962498039008a0e9409480b7018a044c0738d55064a070427780110622029404b846909563b6a052c039064a01141d28129016e031408980e71aaa070427780110622101408b89551e6e01141d28039025202dc06281130149124e02283a5007204a405b80c50226039c6aa84051b2e124c03581fd062e38dc3dd8e370f7a4cea249c4b90a6614bc3dd85bd2c7e15f447f4113874a03040e38f228073044c01c80c50bd2507c2c0946686ab03240114039807203be3de958a81cf07cc052c405265900e60738113074a011401c808301de03b40e095d5239e029400b8504814b044c1d2803903823c8c06091cf01de039c07680452baa020c8d182ed03fa0ccc035857d0afe33b201cc49301ce044c1d28045018a02dc0608111007202941aa853309de13c474580fb062259ea01cc01703e6461c564800f007213d47214355814a12e4944806b062e0d52073c113074a01143d4823101ce3a2c27b8ed9016e22d445980fa81cf1ea41d280451ebe044c07381a1038201ec79184f3018214d4299857b25122b44035423184620c4413e4f438b7a14c279bc2011db5044e329864926760c743dd8e370c92044c1d282011b0a31aa797c2fb04850d56778827d092e0d541214ef1810a0204188827d012e125a76cc3a5008a3c8c29a8533038e15ec94492e300d500e601c80fb04f707cc115827a89270e949118ed9074a0cdc2498d85244613b49c44ed9a046473c76d4ec78606107c8384ec38b4616bc3a04eaf873a3da2741c7b11cf3191c8f94e6f818e0e8c325922f0259148e45388a92a6d0bc67368755010a0bc429188849cdb1d54793888f0a47148c7d74e6b92a2001a71dc40512aa23e26f0c95311f223dc358c6b11a9d277619b918b018e0b4403546cd8e1a17bc64c8f7b0d123a12272cdeb10ca23fa112c22513ba27844ba80730d9a13942f84b6797fe2d9c5e08a05143e3cc26ccc89d17dd35a686b875b040607ec900857700d5359e0bc8da29a1b573c95b4913998e51ac686932b19924c5c3518405122623fc2658fc925f61d4c6d1945d13a6051c8a24d0d998e4cac66488951a1a31c269cc79d2d19343606492f90d4625b439392cb295a132c97d964f028e446a064c8a501912cbe1b48bbc8377200c597888683071e74858415b8306056c0dd4d0583fe3522678c7f70ff2264a529c011001a003c5294ce997920e0c5d44417988e0dac60a40c981924c749a1841699cb1eb42e74451a02a4ac41e54273a0d609ca20bc0c908a2105a670c9cd285530b60a68f4c947f204c4444a29841e451c23b4a13836e0c0423b4985985a327220bc8af082d24764a68f6e9237078412144178192105c98e491585860a9220bc8ad0192105c1849589198d105e44a80c9082e31c22b5ccc70ad632b237fccc7195a1e3c62e46fd9a9207fc03546d18da2444237cc36b19d1174e1ef899088a322b427344179ace51da1c7d28718b21e3c65443579742582c5e242d9abde309a154c8fb2d0e23da0eacc9d18d23154b1e8c7a822f127408b849883a330c49918c4882971e841c740c98192052c26481d482970744252814b019207540f6c81f14ed0756452964102950746509814b882e052c06488a503da132426282a903a20b649c480130d4653340ea42d9819207b40e888ad0552131425d814b08a20b642e986f92b1a01ec25788b1052e07dc45783571ad239ec95f46f983da0aa40e885d3029611442f245d38296032425d84c505b211442648081225e215403e94bd104e0b4c16891450676178433d42d981922294351891d29e6353ca0f8d0f21ee031c458833b066e07cc1d941d1855203240f684c502961be437e86ff03a202fc006885511620b648eb8f49015619d40a2806b1ef20b4c1688e7285b348cc33786e91ef1075605f80c90d4628fca798d4f23ae0754b298d0e83a31bfc37e85e5029603240f684bb098a0aa42e986ff0dfa1324452885500fa52f445882d9104e0b3416982d1130a24544909185283e28a419d81d1093a39c22e9c91523f115ae3c88bda88a34e8c22844afa216) (ReplayFast.packedGroup 6 0x3c0068723203a355472b83270f56501a193c9bd064e590a4dec011001e0034391901d073a257c46f8d551cae191ca074327812a0044007800d006e2b54391901d11524acc1ce895f11be229c4f78305202e22ac8b6860b0f1a138c4de8a791342472c50883270c96190c51d95a307952b563dc8d908e47502c6cf90e08c771934593460b8c7622ac31d87230c16296645283048e47390c51d85e5001a003c008863b11524acc01b96452672590c30983ca8c17003400780110c1218ec30588a92566390c51d85e5007a00dc39183a3203a29641e586132c861edc29984c925ad296631d87231c8628ec1d1901d0756003400780110c16179452c895d114e2b5444e8a6b22871ab472447239c8628ec2f2863b0c1629643048011001e003401b8e8b114e04ac09480c50e4605cc53581d312ae1ab41e78e4915a9390e2f2800d001e0044304863b11524acc01e80370c36185cb218b2707951c8e30586090022003c00680371d1604a406285088c1718ec304800f0022003401e8037151a1c8c959860b0c1a0f2cb218019164f1edc85f4723915218ee008800f001a18ec00c41c981860724092471fa3761ab416990ee8c7740540078011001a443480a86090c7622cc8d8463b8c7640543048011001e00341aa871f164e543445787068e3f003c008800d0e3e28ec3178e432c851c7e391871e9c871eb48a947238d5a4c4238fc6090e4518ee80a8609001e004400680371d16390cb2191430c4a18a4317950d11662a341e58a3b0dde22dc38f863b0e4746948df463b8e4618ea38fc5e30bd24b2c39192090e3e04acb008319063639c2721d0150c12003c008800d007a00dc29985350b9a0f2c3108a8d099256ca52cc609001e0044006803d006e1e0452c89ef1c8646cc80a4e43801e004400680191152473cb218609001e0044006803d006e1e048eb8e4314b227bc5128787143222ac01385350b9a0f2c95991310c2e28ea8ebd1cf2c8618240078011001a00f43c080370a6a17341e5853314b23a2c26488a509ce2a34383860b0c0e4aca8e7ca5913de0044007800d0f1a286445492b30c26186c1e583cf147529660078011001a473c4538a58a39f003400780110c1222cc8d88018a3671e0c3c485e50b62590c2998535099217345468621079546c60078011001a00f401b9143164e17343d08534a347361c4b09031073a237a8d0c07b00fe01f44988937060a29ac8c0c80f1c39456623e80189b0319046c05147802200340078a8716fe3a2c04a8ac71212106c414835b228e17943fe87e52292156c821875b00ce1ebc0a98205065a0f4a8a6c065053248528a3c809236545163598a14a27f224480a513d80a622dc9594e33a02a26941b580c9060a10a41e5893325f21a8c4b6880f11fe0f6c23981b714764b9c8df466f8bc619bc2584317a7ba329418b8e32a263192c02284ed07564f2404180812346220c89f891b923609fa79bcc8727ba3cda897c17d0d8144a62bd85810e7d445e6d380c71619444650d8d6b121a4da2887d2a1092d442e44d8c96a1ef0e64911508d818e45ca838c405101e256447c50678b020cec83585e10d75082645488ab1b0e0734a7d933901060822828c6112c153dd68d180831eea1ce43a08177039d3f1645488a70c9a1ec42e6895d1f8a50cc042839d22fe4ae42d68534a05345ec0be875b0b0212b4814806aa07f2df40648b9ca0771b3c3638c1b0192302a81cc6f9204718a44644fa79f4e2aca805c5831b193fc6b2795a09fdb068c0954fe78f5647727efd1b115c93f3e2c086be94c3190c5304f97998a03247104f79850e0efa2e9c3e10ba53dbe66886c9192d3cde79b8bbe9ec322642f98bb501b6303a7afcc3f181a2ecc3028c269e6f312c79b8c1898f331ec643868918f13cde668934f1e6d3c7678e87609e9f551463e4f4d8ec2397c3024f43976a22645df4f379e3a163a791cbbf17be32946258c19192e318464381b709ba010406d90909e3b2abc5028da49c672efc6258c1918ea334464b81b70c461b247198e7e9de331f444f8c649ddf1a147424ed9a0a2144a767c3d707a206748984ec988360f44583cfed160e531272cc899186538de7b08c18998b33146684e21991a325c3f88c909b2f2ebc63d8e6318753616643892d187534e6583834499db021418f4b5f87c623b2581c13d287d2b6685a8e5907a52b4637385c10e712b263569678954f05d40c981d28f532a9c52b8be7067e3cec3448667025e224444d8899189230e46208fe70f520f6c8c488ed09961fbc3aa47a9867e3cec486870988360f4a381c58f0852388455744ef985e2fe45dd94e1156a26242778c468a0b1414606468d9d925314485450597c62e946018b6f180113d6a5a806a89df2dbc4508c9a89c33e5c81c44dd81b6185c56144b98c964b0a24ac20300d5124eb058c1a88fb203c53b446989ba138468043a58d165832192d15918e50c5e3468c97194a1a1463a43118dda4a5a176d0d3234a08a68bd927a8363435406288f31a9e044e26285ec81df30d46118c01184e2f9478e8ba681cf11c42398303036102960d18116811313cc25e8530807701ac6d18ece807302943248653263a00e4073806b00760e9402287a91ebe08a404480b71aaa13cc25c853081cf00ec3d483108077029432486532b16044c01c80a50c92)) (q (ReplayFast.packedGroup 6 0x5d408b87e128260492011c011001a003c52c8a87013240541c99017099a26941bf878b0c161144182893111922a3c6b5875f007a00dc89e85e507962dfc9598ac71422008c01684e302a100b63af8451013200340078011202a0e4c80b84cd134a0dfc3c5860b060a24c44648a8f1ad62964543913d16fe4acc5638a1100460f2c2f2803d006e00b40a8d64314324432016c451060a026480a8393202e13344d2837f0f16182c49888c9151e35ac48588371baa0044007800d005a27c44868a59150e44f45bf92b30dc235dc5298ac714220f2c3628a97157a00dc7458b27147622545468d930d3251e43228677203a07242a8889d02a229aa5bfc011001a003c52c88b7150d2c9e020812694b3026480a8393202e13344d2837f0f16182c2288305126223245478d110432374a512c36f0432017a50cc641217d114604c90150022003c006845122a51ac64a090ef0d6223e249bc8052081114604c9015001e0044006910d0132405498884510726405c04c90150f16182c008800f001a24dc4d2837f11922a3c6888a191d522854512924d0bc92896008800d001e446250cc011001e00345bf4937802200340078d9f0031114622888dd899a2692228c099202a0044007800d08ce24dc2288a6b0bca468451286ad28ed0e4e50c8ce1001e00440068a59151a2c9c2d88393060a026480a860b203a080467a916d1aaa22b44578e7b13de4acc51d80db11ba494cb2148dd8f12392c46e4d55899a289267ac39311620c12670c393060a13344d28099202a0044007800d06d62dfe4588a86964f0264abc4a598132225480a4a25934a026480a8011001e003449b845114d6379c2f24a198132225c80a4a138db237242f884a70a890e4e1c98a12937b108c8a2439387260f2c04c90150bca379c8df43938132405426689a51262182c0078011001a00f404a89bd10520e4c4488a6b14320dac44a88c911262a343c085b10efe45644f787892c850e4e5478d6b0132405448184cd134a24c451291ff14262a64744801b0e1a182c008800f001a27c40168e8b012a163c4868a87083610b4215835b116e22d41c992b3022e27bc51d962d0dbe06dc529899b0ada1c6c7888a410b724ebc9188b7e944b13344de8a13151e35ac4148099202a269449889030022003c0068037012a1b3c36489072566284489e88b3004645b423189ef1dd6294c2f287ff0fca1f9c2a8931505462a4c160827894271c8c72b49bd8132405498884cd1106026480a89a51262182c008800f001a00dc04a89bd155e2ad46e8898914320dac21488951192224c44b8a8d0f0216c480e82011cf609e45098a3a9433026480a84cd12060044007800d150e2864a7a88930b62225c80e83fb2be9286604c9015071246fa4dec099202a269449889089107026480a89a51262240c008800f001a1b1436786c92566284445b88b322da118c4f7872314d6220c7158eeb142a525c5294883813240543868011001e003455a8989112a224c5468e330b611c8e04c913e8e0f343c47f44cd81324054008800f001a224444b8a6b1aaa4072255c7a31d3506ae4d085f2832304d40d584210db603646708190864f2b4c36c8f9e8133003c0068011003222a40078011001a00f401b84cd2c8618ec1e587b7064e2694455916d2566045c04c8647114a14cc1828463098a12ac50893450e461c1ca2047238022003c00680371d1617848a58f1d14751c1e006867b0bce05b49da81512a5251ba255c011001e003404c84cd2c861edc01b803d0c8e14cc2648a250c760f2c19389a5114a0c1495984ab115645b473f8aaf020613743918a3a813322ac8b692b3001e0044006803d006e1334b21863b064e26941e58a8d0132194c50c8a3a8133003c008800d151a00f401b84cd2c8618ec1e587b7064e2694455916d0c1614d445385b309ce22945bf83050d0a24cc04c8e7e89571334b2187b7001e0044006803d006e02544de87072566296451d865309da12ac44185348e0f1334b21800f0022003401e80370c763a2c459863f09ce181c452870694b3003c008800d137a2a3401e8037099a590c31d83cb064e2694455916d143343d452c49bd801e0044006803d006e1334b21863b07961edc19389a5115645b43058647114a22a429a8305256616cc21489330d9e142451d81b71b6e38d2284c7b7114e44c2266c32711560044007800d006e133445485091476192c4de8a19079e36424dec4cd0a1228ec325800d001e004445492b3137a16c445389ef09c622ac8b68327134a22941828429043242cc8f88a1514f6282c8ae901d19ea132ca8e4509914e27bc45492b3115645b428491b6937b22a495988ab22da26f451d8509202e26d445389ee8a13229418284cd064e2694455916d0c160044007800d01b614245358951215a2dfc36c8ad32c16040c50a8aaf0d6639fc1e545098f72229418284cd064e2694455916d1e3a0f2c4ae864311be0e8428449bd8e8a133419388ab0022003c00680370c9622a44de895112ba395c5938d9187564f22593c00d001e004426688a9115600dc88e8508937b00340078011099a192c4548745115600dcb098723a23a467a266c011001e00345469137001e00440068a8d0a0e0c9ca05901d0f56585c266889b1cad13363d58951101e1d54266857b00d259d2193c8a50022) (ReplayFast.packedGroup 6 0x1ee03d807c89eb229c03f85831c5a4e2203fc3991ed24a2427a407d80fe01f40064777999e2ef464a8c171862321436c8ee71ded09ae608826b26f112ae2b987e484d720f43d1826b110e0c644429197095622d448d8ccf0fca15cc03588b30eed09ae9bc87ff107a1f9425587a3199e2d9c810888919ea4d6c0338d4f29e641ac0bd826b066d33d69bc87ff107a1e8c25587e516ce4084444831900d63c649b44b67895622cc45a8ccf26f225643ff883d0fce1e8c48d877716ce0b0c7e5936896cf00ec9b44777994e019467a8b6711fe3ae43bb4b6780ce31341ed840d24b22c1c5b34cf5a6b633860338d4f265112ae255895726f12a360a0867e89571e8c41e8ce1062612ac00685c518222212255cce1063220f43d18d2919ea12ac5468c110fc934a640085cb110933d667083190f4620f49bc87ff1d6e1f9c3f2888512022ae42b9925899c31e8c41e888718231ff4aa84b7f818e17aa599c08115c60a8a48dc91b26f12b8e92e843f09392a368f591ee9237249c6678ccb107a1e8c3ff81bb232e51cc75b8e4890931ee432588ab0092246c13e48479092211c0064a87807a2ed43088c7c94d730ac6218c110c0a2eda190c2c10641296672f8ac694a719047ff46ef92961bbc4924a3b9ade3a3250cc0db1a4a394c5694a15901e111a11dc1e1047528460628645210527c65638d5d15a527be919941e937b3eac69a8a24934b224c62049478712558475c8a16920f31340648c3c91bb1ed4b4642e18db20b8246dd2332b09236635688fa85cf2424173890c91af185438b48838f6a25ea397c6d9268d1c8e1ce896111bd1c76b0a94f9018a5424904460b9206251cb2545b1900a116647b8755072716044e2409588b20032043c8a119190186061908a807b31f4620965b185100de1fd803d12a6255449e895100c2004c00a80870ebe02542d88037017e22a419b9109071a45fc46c88db00d217a4adc84cf02924f1c065c08508c500de04a803d208a17944a8893d12a6249c01b88ab07250256043875f0bca018400a8013007a254449e895512a600dc1fd9357012a011c45480cb26de0f4c1e5902d100a22ac46588cd08c61d5404193c71b9d032e01e83fb00c2029c06543cb87f60f5c21880650795021e4548086879701a416386bb142d021e01e8951190600f44aa83cb012a021c4538c42812b018401e83fb017e39cc19b820311b63ae42f3408787f600dc01e8953127a17947bd860b12a2249c04a83372be60f4c20d80868c17229c65e43cb807a254c49e85e51ef601844a8803707f641142d8841b0796329c5e08cb3257a185c49380bf066e0e3446d8c1b0bce1a0c74245e580c20054009803d127a255469080991a5246a411191c51f9116c6030801307f636cc0538ed522110f2e7bd89270796021e4559327010e322c5d98c0d1dce2b1a043c0871762319c87a8c0a8797249c05f8337071a236c2f3868319422eec60a86171d09021e5638ab31d1231c4342948480c300f44a8893d12a600dc0438061208a22ac6908927072722a46418f7b264e32841c98c1b18ee32647778bc0872731c4af190f517750256467803c80c30e4c04a8a17103620141fd8087007a00dcaf98431119e01821c9c3fb019600f20a8d56b2691021e04a8a17007a0fec0438da31032031c4ee8ae311b61d4c2f6408782a2025450b8393010e00f450b895107962084228c5830bc50f2e68783b5818e179a179c0c71a1d021e01e895112aa021c01b83fb11b6235c323833513ba01240f191d910160a94179827c872700f404a8a1707f646541eb819d119e0cdc4ee915f0b060c16466963a84e7178c2f3858310ad054604a8a17007a0fec03488cf13b9025601e803707f623bc04c9121012a3ae416188cf0669025613981e3058602540bd80cb919e0cda04ac0cb00d60cdc884858111b21d5201ec3fb11f6025401e80998d46348204ac3fb11f223ec2c280230026025470d806b1e1a029c915409580ca05ec884403d87f623e447d8585004644841638eb900d609cc0bd81e3221100de1fd83a321a60cd419b8d21018202dc01682c300d600dc47c858511f500de1fd83a3066e03048698d21016e00b419a81e30586255449e88ab007a02041528d0f006e01ac04189510a9e49143f2403d82a64dbc23183d2806f01fc03e807b013100b61fd92632329008e1fd88f911f60ef46d1881b02e241ac0fd84308033227c5d64011983e31445d58c4f20a23012007c1b70c561c72006c00d060a006445689ee801b026480a800d12622372006c099202a4c4446e800d012a003c008801913de026480a8393202e0dfc0168a8f1ad600f401188290efe17943cb8e9c805b0e4c80b8099202a182c008800f001a224c74685b12c8622548ac8a8c8047242c21488b5150d0066008800f001a114418284cd134a008c016803711060f2c3918a6b137a006201bc02d013240541c99017099a26941bf878b0c16114418289311c2a2322016c011001a003c52c8a87004613344d28451060a108c50a88b72566026480a8393202e0dfc3c5860b126223245478d6b1056241c529802d228e454a016c095002200340078a59150e008c20d8e8b099a26942288305084628544158a531052179456e89e707262ccc45b835b013200dc9858067299254a498a945515b2460c397867f076a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe346378271124e25144af895d18ee30e463486c91dca2abc50288ab06c72f34603833d1e0109c60218c6d071a09c44558c07067a0d8ca148c7518d61eac46f88a506ba0e7463b867d187210a4496869086c709c4455804306e60d8c1ce912720390d8e13888ab06e6010c636833d180e22a46328bcd09ce319c1c68e9517d61eac40783612c9622948ee8ef915de14a41b14373987222a463282710086139c6338c6d071a301c2768e9517d61eacb2588a506e610a41b1ce5f06c513b661c8043179a301c1b38c6d067a22a463284e718ce0e3401b8c2110a23a9c5028aaf114a0d8e63b867d0db22442138c8a9071a31bc2738c670c1231940218bcd18da09c4627878d09c61cbc4528c7684e3010c2738c6718da1934329863f18d222ac5d690bf1799010e2738c6718da0e340218c6b1d2a0e8401b88ab180e31c43dc8951114a237c63b867d115214a46f38c651ef631a44888aaf0206539c26e8f32808722ac3d9966528520d8c638880f12a2010c18e83a7224e3ab4736404386c65994a148c7112a213b4454880f180e1ecc2738c671872010c32685cd2866223c1388f7480872eb4632895118d24c9c36392832c1631dc61080431c390d8eb328c4f0d7250a46038beb175a0d8c5d68c4f180e139c6338c6d114a22a463b8c650db2138cadb8c7108be358c40785291df230e235cd66528521ecc1d5909d0f6622a463284e718ce31b4b32942909c6229463b86d90c12233432885f102062abc6388863101e0c74736438d8d7250a47a6838d251230e48c48c2118d631d4b328bcd114a22a445388ab18ee2c1c63284e718da301c4968c6714b23aa21c6c6b918d650a49ab838c9f7b080419a438d871a1ae46358fbd28523f146385045892a0cd27decc710d7231aca1487fd088e41121c6c6b918d650a47de8201114e407435c94291e9a31ac7de820300d607ec63896592052229c2738c6718da080463484bd00f602ec19b835d071a0cf44549054a17f0cf4603836d20ab301c5d68c6515de394c26e502987464a3a7dec6b918d631c47c9c7fd1f251ae635c8f4d20523a546a78fbd11f14146363960aa05320141de88f702fa01ac167902920a9404e92c902c9e9b414435c9013114a31dc45384e718ce22a463286d911563d34828880b00d223dc69f88f91d6e16c43f583db29ce30842948281149227341df50139e9a4144453901d0d723a5440588f71a7e160449b4f4da0a2202c034806721163a5401b8e3b1bc2308461c8c692026229445488ab18ee3bc46038f4d175a194c1d1909d8d72237a845c7b100754146635880720a2131c3d88754a0a331aca148807200a4116453901ca0831bd4006501d8096313c5e684e718ce31b445288a9115631dc6328c07067a138c36c89b523e22eb453c8a7b0746268450591cb0bf2539c30480d1025607347808c38a02b48c46344ee795ca39748a742ab9dce40541948755099622746688ee90d462654155902ca02b3b9c3aa87570996130c0ff81f500d601ec05e85e70d6e42e2774c7550eae581455d91490b521f9a773c7fd19951b3649c86170d990276086810f013a02ca766c8411086003274ecbbb182a320c06d861113e1032e04180ca9a6b34d47304e8b8fce16a43f54e038fce1fb42bc855a99cf113489c4b47818605f42f349c3a4b2254435a9176931b192c1d180c502511186041808508c11c567408575223641b2382c6d919251ae64a88c708b63348435c804312a200dc2d88bf88ccb0f5c1e8819d08c516c669086b9008625445a340439a421ae401b804327a2010c69086b9006e3a7445488ab0b62577c69086b9006e2bf4b2f8d210d7200dc4518ba321ea22945ff45b18086348435c80371d3a3b9c80a88a90f7222ac27688a707d6229457e8665209e306caf18c0929da24cc2d88103155e339a332d4391d9a109e73f8aaf0206228c7458bf48087348434186b9006e3a74773901511521ee44558245076e2fac61c8c6918ce301c02184ed114e2294a738c77020604e65578e7e808731941af8c6916ea2cb49938bad1dd238e40db8d6314922944081964b13aa269c5058a670cae1c140868e03084e42a438a8507015e010c4c689c3133604e42c58664a02f3b1447c50159a421ae46388037273d114e22a845300193b9e6908ee718d2319c3638eef91523192773c8a51a421ae401b94391a421ae401b8ecd0d924f42766c8a317dd3a767668d210d7200dc4aa8ef90b0a0fd41d386bb02ee128418e939e9d37244465683bd1f353a2e5f4963d17d93a1635284e69ce70f4c9ec8e5782e201aa725c64319ea179c6c48e43817a01ea71accbd189a306c5f08ea9186938ce15083d69c2b303477b8c269b6f258cac744cd889611242664d9188fe4ad23f4c4c90fd13556279852d897614b2694cbbb0c3a320a67cc4cf19f201ea608d2bb190a2ef430d8c5e8f4f30445de87a70c124b6c62f88b3213d33d690492a698231e9c30492db11664aea5b3c7570eaa080c265806a9237031c35785e68f4f22cca3846278c4e529227dccb319361b2464644f9887e0f4227ac43f001908c66678c85064e3252111cc1506e22eea03ec39900fe160c2bc857f0b0a38b411184f5102a101419a90d303e601ec3e284b1009213e427d807d046200343d388a71a791e9e4ad81c5213a126a03ec7a72655) (ReplayFast.packedGroup 6 0x30a493688ab114e303c65488a5115232cc27d8ef1086656641bd8a4d126634cc620802715150c266358de71d29001e19e889b112a001c6669429114e1eac184831712ba22a4a1985cd0c9a58541ce917f1ee90c5e184833d113650a444a8ccd114e139c64b8cbb194a0c94a93831711525914b328c87177e2f7c1e5c0db09ba0db410c8b4e862f0cf444d8895199a229418b438d81b62d3c26e4317867a226c62583252a4e32941849429112a333445384e7192e32ec3d59427062e39fc5579665140a2b9ca8e951a864b0cf444d889511563332184c33d1136225466688a719763184184892712ba257c4a28ca51156509c19e889b189622546669527085222a41bd8c8686130cf444d8c612852225466688a71976139c3d588ab2a4e0c245df80492c8e2f7c4da88a9190d0c264549615190e2294b328f7b2c7a138c5ef94ef1499001e003833d114622545fd87ab12a2203c47b88f9061250c46c64309901e254447c88f70f560c2435983fd24b216c4b3b4309901e25443d58eb313890ba617882c9063d008e10b830305d1001e40780070f5639ac3aa4007901e0cf444a800700461d2465c40238ebe0cf444a838d03f608045ee8007061233048388c491bce328c5a68b01172a07a440787550f020d543d68c95064a317c1e5893f1c3e008c1ed8c311162569460b8a03083a0d8c4e6813707810f2e19e88951892333ca8583ca861341c419e88951bce328c1de9043124e24fc3cb83550f5a2d4c6678cb9192a0c9462f85390a861b2430f866314ae040c8e59006800f0e341018201067a22543a8800719720c2441e867c86130cf444a880f20e2080c3a88c73199e08045ee8c491bce330443188b5182e4d041848d1f29e615ec45989d30cee211c6f2865a86130d9c19e889519462d345808b95192a0c943648e7f155e2ab450289d5248e374c1a386630cce08540c480a10a8214fc6804007867a22544079071071a080c3a88c73199e001c493820117ba31246f38ca303f607a43af85430d720f2c68f88b7142e0c221e5c33d112a33044158ca3169a2c045ca889f1136325419286c91dca2ab44e689d50cc6199c29d85410a7e04bc1e58c31084637b409b8135077e2e6c1ef81df14b1218e2ba944b095a3cb42b046b98ea2080c100880f0cfa210435c96272292581235cc3fb142e554c1e985811cad19f6838880f1e3233ec3f294f31b9e347c8a480850b86196e18f88888a871d7c6678c49182e4d0410c83671ba61a44502882b155e330473f8c952cc6150a1c6c38d101e1eb43ab438d901e437ca258757067a225440790df1cd6001c49f8ccf124e3f2c65c90711892379c6518b4d16022e541aa8b53192a0c945708cc10d920f6c1fd8ee518622ab42118fa286c7107475490b31406281c50289cd1a663e941df96330d960a24234433d871a010c45d8edb1e1651dc1b1878106aa319c33e8c69067a31dc364892f0d720fec2028c211872412c5578dd118e21ebc3d68bcd0cb6382235cc6b918e11bce34186668d73010c33e836311763b6c3d6865b189e1ebc5e68c69067a31dc497838d06aa319c785947720e24e4461c868306fe3a345488a8f13aa35ac6c5910518410cf61b1804311763b6c7859477067a1ae449f8c708d7323e447d8da30e9e41aa19ec0431e1619f46348363071a31b445d8edb28ee0f6c1fd8405081a353c6108c391b4624ec19e882918e230e43d78e1d127e2f342be888b06022aac4588c06867b010c33e8c691e1651dc2028c3912760d8c3c0838d18da22ec76d86b9189e196c63887af179a0dfc7468a971a661da4458833c8d73010c45d8edb0d720d8a263c4c7081610346d18c6e8d731eb4638467d808651dc3798f0a86c7010c45d8edb1e1619f41b144c7928218fa25ec0c115dd0d8e35c8c39071a31b402188bb1db63c2ca3b852921621d545e6878b18e231cc63b8d6918d212f461083fb142e1a0c68f858118ce01ac364817b02e227f419b8db3175a106c1c58d9d1cbe0d8a25ec0431e160e346368c3928ee22ec76d90b1179a14a46398d6918ee0dfc3c5875703f61d541db8423098e589c9b9960515ce12f42ad85a9010a2bfa263cc39008631dc498838d11763b6c785947710c6518ca798aaf098e374432d88c89ad3255c75b96751202172c6a74c739c3e387449f8d4f0b0215f43ae82012ce931be75b90ee95df0e2c19b4ae1a0ce23fa52cc1331a2a016c2a08a850ff6275a431cc69071a31b4637882b1872010c4988f0b28ee22444498ae116ea2cb43418d1f18ce1b244848aad139a275453e86630cce14ec09783cb1842108c81b8ded077e1f5c1ef805b10a32a143fd46f39bce31c235cc04311763b6c785947720e231c233ec80f18e10e361c68c70877b008c4029175077a001c0be8d688c7f23e447d881b1d6d02ee05d807a8a53206cb18438d808622ec76d8f0b28ee1e5c4078a1521ce0e344ab8eb7120210146a784ed9bd259d21c6c04311763b6ca3b87971e16203c3ab81fb142a2f343aa90e718d20e3461c837f115a22cc45a8c7718ca33544318c070d9e2abc50281031ba248746e985f109da034410784d7189e1dfc25e803b108e2c0c03d44ed92761e5481c438d808622ec76d947720e23c2a021cc73114e010a1b9c6f32081010e639804318e109c62d781168087010c2738c6718da)) (q (ReplayFast.packedGroup 6 0x31de63b8c9c98df301c3dc80070c86257446f800707560e846374c779fe6329a637ca612b421a64abe4c698f720e9c013895f063a191c42480851d55313e0da871a988b03244538305187103d61d0864b018a4694a0180f5067130e6a028899126930866658f9b18ba3f7c65b4c07a6aa2f361828cc8975b211c3bf4ba5860a4dea0e4c1c9174a2f8c1ba8c0297372f9c2148bfe95fb303481d8c0895df2bbc340941b259d2bbe00a80832cb92a1e2508499032e44d24d1c011199521560338ec529e517961d08cf6860b001c2f28aa910aa0c124a8c179059e0ccc20748558bca2aa4a7888cd1329179600885e517f24eb435188550c96178c4ca80c312a121562f28855119a1a8cabf49518996368c92d4855813234847d088fb0c9649647078f5a90a71c6c73a8e3889c3495475c881b22f10be617c82408417214c42a800c8393583cafd8be6810f1b24772405d8a7e4942008c8ab0021006627195c48023270c270820b0f72268c3db804b00ba22a488e8011003225440e488a527de1b6404344e1938613841ab801904161edc3dc8c4f18ce2f346038c391dde138c8f890b314f230844d086b32029270e6cf800689c30d5c105879f18da1edc4d18ca900ba1ee402588a9223a440a02ec05d12a2109e93e800680bb1384105879f2206138463b820b09c21ee4213820b0f6e138402e88a913862e8c534c9b517d9270e45084e184161edc3cf87b913462f5462b8ca9181e2ed445489b518f90d5e2ec8006839331f4450927d17d90046454820b0f6e268c1ab80071386082c3cf87b9134600445ea8c2918fa303c62095c9195100465cd820b0f3e268c8e48c7712a2268c10587b90f3e1edc02580190022001c32589c30392138c8f8842791422f0a043c08717dd07266998ab114f6282c53c89a109c62d6c2fc898501a21ab40e48e491b4e387458393ef11424674488435798ae01764508be88033082c3cf8951215a139a008c20b0f721e7c3db89a312a2006445285230022270c583803d09c20d5c02e8aaf140a3d7c309869280bb25446f58911150e20a402e8e4886af31a4639403d9bd61ab4a229082802331bc57780110d6629a463b803d189e2eb45e689b518d900f657e842727a10046577801124ca4b3200cc20b0f6e1e7c3dc89a30c12311432b86b3002300640088c36803300f463b8aef003247244da8fe506ae2f1a622c6091346190c4e1803d18ee00f462288a117b1270e4a889c31bd531de4508be289c32c1c6118c7b175e58945f68c3b181213842c74493986a2f042498c4c98e72f0c5f68be317ca150c5d14c6f97de228c6334aefa4d62fb24e4c4331a491416041808110c108e65f88be52cd22f9a105c20b0a0a369c4a88aef11f63584204926f22ee1ffc4d188a5114e22ac4548b07000e42b42f386470c86192c2919081150e2abc50282391391082e282895115de23ec6b0926f102e268c4558007114e179c32385eb11aa192c0249151002e082a055c0ab00f531ae323800698d3228401e4c45a1862f925eccbed17e23dfc5f3960b174508e611c88a117da2f9c3028ba2973722845f64aff88961272577c505102e2b9e75c8006950f22944548f7b1156229c4888a871056310c8278c9d1cfe323a543cc13188a327c73f8c9094b310cca16450592a223dc28286b5000d14164a888f711f205f40358d4f1b1a49641658505138f1ab400346bba1363232282c951110e20a445588a5160e22a445389a32c52271c35d8f7b0c8e237c1ae846b12222abc55a8a051312296428482390a0a22845d18be71b4a2fb252cd1c91392348c5e188a117a927265f188a1181d271e4538951215a0f224d1c80f0f56254422c4393872623da4bcc643000d0ba673682e90ead23d63d68ae6913f2f643f88bd490c716148bd8e728d731b64825467d8d5a45c232dc0b71c09188e4ad89008507103480b413b87820efc7fe813b138e2724002828312f1187e7d3904a8b632fb47bf86cf01922ffa2a1c0db06da38e47298f8e8a53254cb0c43bd8182406a19ec9a30ccd0c5e3d88529211610348144151834a045a003c33d113e226c44a88a3000e331c5fc8cad199200dc6178151194248444a984c719260ef466588a919061b6418b961511562eec60a86112c162a7c623431799061e043cc87b12ca24d220a8c33d000e225466381511a420c5a192c8a919050c5e64986c9061322946654151867a001c44a8cc7114e001c19e8895198e228c5fc889b199205445dd8623114a332c01b8c2f113e139c6498685062e0c24081840512aa2abc45594bf1d350c5e38688a911563e2a184d453188e46ac8254151800e0cf444d8cc911462fe444a8cc7006e30bc44f8cad02a2249c4aa893d188e332c8258aaf140a22ac45396652bd5054619e88a3000e2fe444a8cc707461c3444d8cc9113e32b41de88a91dea0fac45288a72cca0542003c33d113e22540038caf18d63a5493689510612326c18b87b711523bc47c183252bae2ed2192c89f112a32bc4558c0f006e30a49368c8d01fa13745438103114a0c944538aaf196624d472a43258ffe38ea18bc317067a227c62b8309193631ac74a8895195e00dc6148951114a22a445388ab11aa49bc6598ef10cae32a460788f508660dec71d893318810c5e19e889f0612326c62b861f18d63a5444a8caf006e) (ReplayFast.packedGroup 6 0x5e46874e959bce30ba2ccc59905be266a740c89717c91b562168ec080571b5401587169cfb00446174e7997f6305c3818c489ceb435c5b34e738c6647ca737c07d216125d60028975133e4bfc7bc4e6ba1061ab40618d891b4633d495680b89caf19142f38d8901710d8e3c6836281cf0df407347a98d9e1ea272ac7151e45394eb2291308fc317bc3f048538c2e214a30fc9330c3d14261e785089c2703249d24df181923a02366cf1d0d9936a649d90389a730cfc69c49bd8f1626f26c5c9331b1534ae0a48dfc88b7229c22d43238dd6574a0abc0c9064502fe8fb830480f702fc03d4143828601ea09ec13d00f505260a4807a816b02d403d40b9817201ea05bc0b700f5053e0a7807a814f029c03d409b813601ea00ac01502ad054e00a815281ef005407b40138026054a07dc01301f525265ef894918c134860fa827504ee1ed402446858d0a58d267cc8b127cd283e06186af141d32fe64b8ca50d8e321a638c89d17d12d0e0308bba83571b640d54b0b9be23342581cb9b17c514a66528c4b036e2efa1e4c3c90a512636a1a8c4a9013030c32581248fc3536ca7685f3156e036c5d547df8d5e392a38acb4317522f241b68c02879322941e4465b83f6079a1e4c8ab100e0f248c490d70cb61f7c1e9465b8792196c40391890e2a22a486b80cb10120a7c3f0846303422c0c03d898d152a031c003498d8ea61d3c25885031cf2001a404c8070792462486b83d70fbf05c484680068e2b0a840fd8ee327b6199232dd0d70c173abc00343c9900a0aac86b87fd11560f248bd817b20d60cdc3a9839d11aa499c5838ccb166e182a1e4d0d7100e0f248c2875316fe001a329ccd1186630646438bdf0a862efa305c8ab1152018430543c9915622a440282ab21ae1ff41d1839d11aa499c5838ccb0792246c305cc711d3a324a1e4c8050ffa4afa155d0d7055614a4305865307923a1425280c70ea62c2c2f34653914e182e31c87fd26bd14a640287fd26410b8ea509480855720143fe80cd273905160a2807a8177461c05d8336819b202470980cd0026392c69040cda1ae0aac06688a709ce031c53042ab9012201c42b8a611a4103364048e1321ae19ec36286e51156229c273957114c2435c0b988091c26537405e80c9100e20143fe80cd208e190c7f885d10e86249c4b082ab17f253845838aaf113a2814a4042ab85562ffa05ec80921ae051c171860b1a4248cc294957114c2392c05e915b1c65182e171880526e114a629490d7028e20243054639900a3f42305d2330cfe438c3f083d907ae4c4c0d28daf0bfa045a294d0d7028e20245ab800685c7435c0a388090a521f8434088090a521f7c86b8147100e46249b780c91e2e00346d482e32a3e16ac768945b29a241ac11d839d0e9e17963bf88b88a5334ac99b42e381920b8c40390d7231254a4790817b066e0d3c06544b98bc238a4919436181924dbc719949286bf19248f943118c720c42016c17b1d721a8c05f82c3005906c62f7870d0d8e196c9a540a98ada469a030c007114e17945fc836100c2324c0d880a9275906c62f28bf9263e192c0308c93127a03241b081b1114e0c143518d0f0e2901862f28bf91156305425c8c4706be0d84453864b131a32fc650860b199622a464186d900c2194c5ed8529263d0186325892724ce1ab456485e711b2018447b4cbf931a17945fc88ab182a12e4623864b036231744538cb7197e48c41924cbf82062abc73f8ccb1ca6592a51ac6c70031263618484b9188e0d842f28bf91156305432581b1114e240c4c6892728ca499c3568ac9146a1ecc84180c311ee343c1544a358f0232dc5ed87c31af2377465f498d988e30544818bf906be22a464186d90ca62f6c3d993ac897317945fc84b9263d24f606186a50bcd082645483a9041112e64528ccb07520d842f28bf90c9606c462e88a7196e25544548f81218a237c6418cbf19261e04271872f0c2622846508a9f19590d8632581b118ba229c65b898d2c3633e4664963b19260d84452895511523e046658c83197e178c271872f0d5a184c65043618c9633e4664963b192617945fc88ab182a26345ed83610362012c25c88a7146a3954061893d11be1f0c6d184e10eb6254447c493d924e254c49e8ca119961b243294a35931a2f6c2f28bf9115630540d88c5d114e32dc51a8a071a6647c47ce8324946b311c60a8bdb06c232dc10c8dd3146908260e693391fda082272ad13b224933e62f293be931b17945fc864b0bc62cdc9d687b32d064aa43aa465b8192324a2f2c64b018a17a40d888ab032a196c06283a30c9639ec86985e503fa01ec25f8b4700d5196e3258013002a12e432d91a50402160467c4195818a0e8c0258e6f032a22a488e84cb21a657dc19c4195931a0e8c3258e7d032a12e497080fa9ca724f498f4e3b818a50ba591d06d164645443f241b18362386e741800683634d540d84e0f955a2432329cccb196e3054910935d062f397c69141b1999206c47078bf88363194c18b8e1b03624c9270dc3170746194c17693249c1f001c74193ac9c1323ec35b8e1a9bd3192c18286a3132a030c3834d698c96001a68fc3052641324691985e30bce4bec26288568a4703242738c910096148c737864b28f233de06290f299230c140648cd12cca4e4a622c75f019224d41828c4527c1))) (q (q (ReplayFast.packedGroup 6 0x192c3238c3f175256bc61b4361867e0324626876d231224640a3836107a51db62c185751f4e46343b64919867e462403590d524e20a545d48bc90e2a3b2406d89189f4f13142658c372be231027d1c4e3186d3e2ea9493091f153e5eb398f3b121a57a420d95291f17154440086a10cfe08340a74f7986ba0e8c4e48ba89e473c8c5f9ceb908162fca791cf231eb7368c79ac0c7081a45ca791cf231db657b2791c5eb1db7132ca794bf39d72080c5f9833a9c6f130c3ad4bf39d72080c35b8da30bc21d6a570c4e117e63ae435188ef04062b843ad4bf3942e42346d1407980d2206403c4bd99e6a3c8c7778bfb17c6001c9ef8bf317fe2ff45fd8bf9127e203c270926917ca55ec4578bd897e7001c79a8bef1e462ff476d8eef17f62e8c5f18be72c422f0c71b8bf317f246746158bf09e6b3c8c5fe8edb1dde2fec5f18be72c422f0c064835517fe38dc5fc919d10521ffc9ef91132c713c8e77793b89db73b6c7778bfb17462f9c5f188b317da187406d88ad17fe2c0c49889f097e72f9c4988bc30c5a225473f8beb155e37449be889317e63c1e7e190249db73bbc5fd8ba317c62f9cb108bc317de03245ff89311db6187478e8bf11e0e282c54d8893112a3a345f98beb20f22fa2783cbe3174603245ff8da517cd3bbe00388a717ea2fe4008937b1d0622a45344e379746240c5818be717c624c471b8bf512162abc5028d251db722cc5f64e3784321a42710c06b24121ce42bd85e2998b1ab41544a6997c62fa45d18a69178532060e2800c98b7226449acca9126a315c6598edb193530e64ae864311bd238e44c8c0e8a132384448954b18722384448954b11522384448954b1e6a2294284895d1dde238ca888cc51c6e3202284c8e11122552c79a850918b6229466280fd11c6544479187ef115238846408eef1c6f22ac78e8e369c431edc2e6864d111e237c8138f749bef1b6c06c85f299ef0e7c67b4bb9885a3c1a296c4f10a591426470850927110b963b582e50ecd24e61c590d28a1314247bc489f80ce172c2c090ae8fe30094ad045098a0e238ca8887f111c2138c4558e37127238840648cc51bee3d6c5578e5b23e2227c6378eef1e3a31145dc95f10a113d6e471951111c20324662892d1e46139c3b0890d1dde1b14ad0869920da19da49cc8e1115638dc3f88939113e26d461ccbb91132142249cc9391dde23844558e370fe2138c79a83cf17723afc0818aaf1eb6238ca888df7125a2b1a49cc8e1115638dc3f884e311c654443098939187200240818aaf0b1e3d6e4528cc498731b3c3638f9691c748f400388e11122552c79a839d11c6316c545c647224d238e79a88e11122552c00388a91902141c7bf8bb90c362384448954b1516238c7918f5b02062abc4528cc5187224227bfc8ab128a1ee40ca4f5b91c22244aa588a919022a2c55b87f095172384448954b1eb62a2c7774f5b91c22244aa58f5b198a1b3c7bcc8a919013d6e4708891114a552a545c89915153d364b1831d0b9a43323f8cf230fe13c862e28f20908b1bd44224f33829a3422376c6ed0de20032796c847012e1dfa791c8e11122229caa54f21929a486a785c00718de31a2780c6fb0dee003265ac8871e4e21823f8cca90fe232d277cc01126f53bc64e48ec59cbe27a2700cd5d15392a2e453800711c2142479a8643004e011c44f88ab1c6e2ee4654895f0fde22a464089b518b61edc2e6863b083216b4442450991762384aa58509074648f2284c8e12a96001c79a88e10c96229c45588a5198a14244ae83cf1d56237c3c08e008a1322a46408f35114e229449a88e1198a22ac654864b1dde24ac54e8aaf140a396c54580270a1237dc1bd8c5a9517238471b8ca91e6a3b1444f8a8b0432449c6e98c40959f258c4238acf1de1211622588449deb258c37686f11de3211c0068315110d3bbe7778c9a9d8b3b149c44eef8fe2327a771c64f22c1320664087f118f93b167788ee31d8a4f5cb2288ab1ddd3bc691e8ef098b7316c3f88c569de34dec5ef8ee31d8a4f5ca0c8e3706de552cb228eef832a001a222c443088a0032771ceef17be3b8c6254eef913e22646208ee386fe0d9caa588ab1c6d3b6e7ef8c7c9d8b3b1471b8ee317723b6c44f4ee39d8a38dc5ef8bbf1db70e0c455954a9d8b3b145ef836d177d3b1644f836d17732ee43f88bb49d83258c944849b0932072c18d806a9d6f0dcc4924aff838a2bfa72cc1f706752dde38987170ade2dda615c9572285307e3ce83548dbb1b74216890c98031d5c5b3820303f61f7a077c8a701dd2f1e0f0820481df03bc00347b18f6225ea077c8ab185e3adc5f28e59185603bc5e38c0111523a0c6118c1f032a26d45d349458c964772077c0ef07422f9475b8c2e81df22ac72c8c2b1d06307c07789271152308c617894512be257461a8b0706f6309a077ce591d06307c4558c010f6630ac46f88a9114a599430486430c96308c61a8c27174e01242718f1d01de30741078ad5185d3ade008889d18653ab63448e4d8d8e393491842299c1208a48ba4eab8c86009cb22804b041139666148c2f0022396274ec9530d5a190c2f188fb201623da74ad6052cc137a6325893d07560c146f486a32c762654a8a8d0f12a2103c01282cb2c7209fc022906c9d0303d4273449f839a0e4424f4e7d9cfa30c474a8e809d37) (ReplayFast.packedGroup 6 0xfc98080f58756031486991a501ea07c62f48b471f9d00fe01f857d0bae009c626801119a2329c5e0901d114e0e8445488ab03e2322460d85231c0e3244ab08c34807f00fc249803f124600442be85d719a20eac2f385e90b021afc5a3889d066e2ffa491c01119a2124c062930089270044668930103e315f42eb8027115222ac249403f8afa175c0f885e7124654542a8901b17fe031c03588a7074222ac01f8a2c924707c42eb85e70afa0044668889d17fe031c9018f8b2a5e248c985463581ce2aa22ebc8a7000e191c32580490afa175c1d38ccb063a2b5463482fb1091175e7ba89a3199633442be87b90bae580c9c945d78afa1ee400386470c9601241d085d7194e18242ec8dbd18c640ec5e08c4d036e32f47568c9903e218d460d85231c0e30d49428f8b1bca2672704c81f102652523d9c78d0f6537fe3fe96609a771fbc3ab476590461d9491f8cae893f258c24f484b909a0dcc425800d0eae34ec3ad4d01969a2c0468044cd929624942668f210b8a0c6c24492090e7d21164228ace9b6320fc3f34d3b9296071489480c910de21b457f873f0e82176c8974d1d8f5e465a682c5a722921d6a546c8a517391ece271882b21951b060648b3484ff01a403286c083e3032466580c90f66409a01fc0c9002215f4323802727ba3134653831919a21ee460d88a91912394c5e0861701b60da470381b7186a480c5ff8d3b083642dc81885e90976053c0f8953b04fe083c01f8dff069128b63dc80f50092175a235c57d074211aa4ecc14f07ad1ece0648a2d0f662a344ec8cd08f6703241aa87b30af92a360648ccb11c203245169379019215f427392330d4a3412516c9d9114e03249bc47b38f660d524f0c5e10bb6370a4ecc6a3000d208e3cb83548ecb1e8c1aa46cb8ab21f14709452f8c664b8482e85e9166e011c03d806b09e214ba342d0712cc116364e981170ced13ae3aa96831045089e3cd835483b72fcc8ea418789922fcc0b2c5eb018e368c6d8890082c71b2c34240e781ce492c70440e79a3a23da02cc17d02f22a342ac80aa80af1a640a68a8080431e544648a9b13122a3c6b58a971b5a01046ef81631456016402b8165121624340c380e720ea2a3c6888a971b5a01043ca805900ae0c1c67f899b12fe01cc0938b6304aa27645208a2d13c2076c3b2858d0042089c25a89c909d505963ca88c9152e36b40208437084610d4815830713b22d8c12a81db112600820b1c16302ca043a82acbed116e2f8a823c0171ea9347e35188fe92d7411c4b58d1ea08f51ec9904d0d859e05e4035496bacc222ac0648d0d208e25ac351899512a223fa823d6612c0a22ac68688a90aa22aa482a92330bce411c42b8b56a0ab080c9904d0d8c6a233455496612c0a3434325855101923cdc8239071113a2f6410181fb20a941c60fa81ff20ab01ac0a28b56a08f5984b0285570192379454992450fcd40a642187e705264c2a7d0c429158d29d6a418837085629d2326c64d0e45386e5dd8c47182a181464149ef952602148a4451d8a3a04922becfa11c3640a2299c4d70a65000e1d184e713de031400190d289272f046448c1b189a329c7bd86cd092600dc668452f8afa14ba7d0d0471782318c4548be1114e32f43c688ab1f41411e0038ccb1156065480e503ba0764f72820c0c51b8540ee0089464a07306dc1be810ca053332c813c011272940760089504a037004485c50178172179a7d0cc890c36322460d80db09c657fa571c1c515c53dd65ff89a321713d563f387eb0b52156a030c061075937867aa885e90d33e8427345ad87a2113c226800c824301a42c296748237001c6f0864d0f6e257446f85cd024217a408d90c8824325743db88a9114e378432688df0b9a229425d84c50b5a18ec08d812114c24a743a08869010a02043854869a5723b0c2ad960110c221a416087ea8b5b42f404285ad257137862e6895d0f6e193402388a711523dd218bc903067e2f9c5fa8bed17de2c0c5e1892d062e2b1a154c6ad12a63a74a9f96790551236635689532a7e23646f090158b06353a805c0d901aa34027fec0852819124e5e0861709253fce2d5877e9fdb034409780aa9fcb57446c546d58daa35748e143098612229c7cd4fd1a1222b4a7e2cb43192632846418bf9182a592426e4fa78c964d1405c81249f2f036c7aec61b13e109ae3a288bb1eba1e0c1358cbc9a5b34b49b7867b0cfe169c0064d2d829a34b23b6c76d28d136ae30d91ca984336ac6104f79a0622b626e1c339040636bc19b4c039122224c44b8c4b18823c8c5f349078d8e1b3c483476d91c22294933445b8dae1b6c4cf436186c222ac6014361867e116c5578361115230ea22dc4e70c8e0324626845b1f42004401b892729c1116e0648c4d09ce311c7cb892728c222a46e186e708b50d860648c4d09ce040c1b095a1187e1b3c3b68f1b1752185c71c43618206032462684e706c21a643518c3f18961b3c3b684c927ed1db619f84e7188630dc48c8ba91d0206521b0c1031886032462684e72a9a2ea41b086c50d9e30fc3b68c3709c63afa3b6cc4712ba370a1b0c1030eda396c502833f019231345d480db123230dc2628647097601ac2f3807b06c207dc60e8f791392407c19a91850e2a083c165802504ed2466271861b1ecd1db60648c4d018e1a942f38a610c12)) (q (ReplayFast.packedGroup 6 0x29346998b4900222d440198dd9168a04fc3af8b3d0792001c44e87b116362ca4802878d162d04fe1ca8b35006600c401a813f169a151486785f88a8b1b64452803e827f225459686250c322ca41718609027e47ca1cac395169a151459c86150c4a0e545a68545167218540648b55006a00c436785f711262cf40198a4d1a6637645a28789165215f40034545872a2d342a285b10c1f22445a845458a8a18243124545872a2d342a28b510b62183c59486190c4b00cc01880350be9183e5a48395169a15145a885b10d3a00cc01a89570b9a42b439c876b165a1b1453c860f0c2326842f845b18f062d2483e8b3c8a8b0e54288c89116990e5609f875f072a14445a444e789ce190c4a988688a23139c34c801116a21444a7c889d1635144627388ab163e30e41ae8a61015a17bc019802f00622c4c20c9503165110664ae84e70d32298432185cd21762b440b98419215d0e563af84e701922d5409f8033006a2ce43678395149a29440818d3314162abc6ec8b45169200445a8851112562c4c0298617083615144558b1e8a8b03245aa8033006200d477f901f16363e2c07745118c9622ac58f91dd0ec22c921cac0c916aa2ce43678031006a17e209fc13f169a0e5459e8b49002222645a84395827e2d343d58b48827f1e040198031006a17d409f82e391262cf209fc61916521eb45a44107828a02aa07ad44d18a21894632409188aa0f4414c83d315ce04fc383408f8b622fc2046c2a10532052409f854f00d5022e04080830b5a1992038c9591f02001a037cde7198d01b6077806d155e281444e82e280db341c57e890880a328f42a2404f8d8e185c77f404d811e2d7450a8b9515020e545be84e70c9a01345b887bd0c2101361ca8b7d142a2e5454084e70c9a56842598a61015a03d47258b7900da01bc0278071009a014457a808b011a0244271861b0a2228dc4d3810701b640aa326ca15172a2a041ca8b7d09ce2e345cc903f01ea392c5bc8a8d011e2d745c0864d0c2e3e145318d6b153a20a45c88c6916da3c74815439581ea392c5bc8a8d142a2e540468091072a2e04326885320550e5650a8b9512f20e52308cb91142a2e540478b5916b90e5650a8b950c22023c5ae839516ea2e445accc390742372a308ca15172a023c6f18b5c872b28545ca808f16ba18445b283951c26237a308c0f51c962de43088a15172a22945ce8a8d01b6228c4f88b6108521c8c5b640f596b203d45ba8b8d11362e6207aca15172a192c0478b5d171a394c5c8895d01ea372a729ca15172a192c0478b5d2c262e42725ca1511522e52709c95d1721378e3dc8b90951b28545ca901b142a2e546f18b8112562a326f1ca15172a023c5ae902716da2e443dc83a71872001a6e5cb611c962e3650a901c970b203c6c6867c96d31aac84c4af98c8a39aa554cbf30bd6132c6a7833a942b023c5ae8b91112e2d844488893173228545c249bf87ea01dc43188f89347050c035499d8c8a4a740618cf48c9b1b1c367903e88f30e243da922284a31ebc6e5424d818a39ec0fe929c811f09345ca808f06fe2db444a8b7511222e446cf8b98811f09345ca8b911eea19345b0808f1bce2e02047c64d16c20944036806f009e01c4026805115022bd41268b950f1624bc0478dad152e224c4648007170a18243148bf32001023e128824d172a24bc3268b6100da01bc0278071009a01445408af50f16023c04582551fd608640f48b65133a2db44d1847907f6286c5b48d6b0846224c6c58d77170a2df46ff8b8c934701b4037804f00e201340288a8115ea023c045824d172a1e2c12a821916ca3fac0f48251125e023419a833b071602b45ac862d1bc623224cec40526d919361268e5284a309345ca8aa9173a2e441288b99084f24fc21342519d5a093680d8b911c2609345b6824511562d943268b7100960944304899d115208245bc861b16b10946036806f009e01c4026805115022bd41268b6d11562d943268b710432268c036806f009e01c4026805115022bd43c6808f0116024445288a9173a2de4ab487b3146e2e341a08f9303d20942326c08d01221edc3269645115222945c08b5916f22e74367892b10a50936126836720550936813824d2a2e22ac5b2842915190936813806d00de013c038804d00a22a0457a808f0116287c50d80551ad641c43c38b85114a2e744df88ab03d22d9410c824c937f01b4037804f00e201340288a8115ea3e4c57c88ab137e2d92838c05500da01bc0278071009a01445408af5011e022c12a8219205722ac5b24fcf8976178a540c04f00a201b40378071009a3f3cb3f8a81009e0144036806f00e201347e7967f1132406a7e7cfcf1722001c448889716e62e645b0880f17e653ca80dd01b1731268e027805100da01bc038804d1345409e4968a8ca03b2e5480dc01117213f3e4538b9488f30f6c202847916d93dd64488b989d5b22445ca4e53912e2e52725c89d1731384e44e8b609c0f1ff46dec83d0fcd2aa644b8b609503224c5ca49a3913259fa4cecb810c2622a45bc4923a9962a02135c26b19951f7e14c83d68baf0e646b9457d8556089c4bd452380d648246eb4493828e34b201fc007007e332a235c7550eae132c0fa81ff0fbe01aa01fc03f0c8615f44ae87b908d6237a1d5c1f503fe392a01fcccb000e15f42eb801119a2) (ReplayFast.packedGroup 6 0x144c45488a702ae124c452803f115648cc4e9855120da1f8c434806b095e129406193130d8a03bc0368ef717da2fa45fa8a81155d219e50a88531152229c0ab8a37119648cc51e858d0cee1f9446d886716d528f650a885311964c2c45488a702ae144c83692909197200c56087e720420b0444588cb111128de45488a702ae390456e8b0f2616051c33f8d2d02f221a250ac513146e28545654a379152144c7a74a158a26124c452803f1152229c3678a15197632c4630940519864ccc30987851cce393c1a18e16942b229401f86cf114e214c28988a902ae124c4558a1509aa2124b398aaf020628dc740937a946f2a343098a3714792a3661b8f1d17552a0672d8103123257c45da4a3d976e1e145da4a378d9e3c747b38fa31885285645288a71152316a424c7b9004e3c2c1d3831d128a21240248aec90a7214c60348e398423322429c513114e229465088a9190600fc62e861302ae124c47188530c962eec78e80db188e256c61784331f3a382a4adc8a9114e055c452895b00d2154490292851be2163475e85ab0b06351c2f58d03014d256e45288a9114e559c21e843f001a57042ab94fe91c7229401f86cf1152229c0ab849311561a8447189e901de4d74078956691c72abc0818cb712322d0a429c5131152229c0ab88a50bc62c8c83694fe8a2722a4453815700220c143518635119a58ec8368df10cfe203413944939156214c289409987fe02642494485890a01aa429c8ab10a6238a491cc69004e0e9c18e88430c8e2122434c5eb0bce191c8364867802e4542429c8ab1152214c57e8c0d182a001c452803f1812413c4538e83180a184c4338c13079221a45c5884118161f948e586890a7247345244869914e22ac4338c1307923054b2c80071d0630143d58853181a22a4604904f114a00fc7d7892310d259943de9631018e1a947579675119a179a491c61318162a948e588291c0121a6455966c8d0b1a140ff81f5014a19d40358e430155219e4558853181a22a460480071d06301482788a5007e20ac7ef878d178a5994b3648539156214cb3643239152229c7aa87e712f23b3449192ad0645194645588a70ca23b32429c8ab182a001c321891b11c61ef63d58741903e2d9a399c07b29e21cc645288ab0cca4f6c1e84397879e591408d43178f1a2b92090c03f160e09fcb36812118e109fe44e8bc2824357e43c682191d3e1a442718d84812725743d583ad0ca222a445281211d861c2c04941218e6605dc090873100d5024e4ae87ab075a194446f80111d861d04006886705ee1d543ab831704fe024c6e74317914a00fc4ad80fd06ba22a44149209059e3b2418b8bdf183232ec9998ea0862f0d7444e8317072d1946328804b12ba22a400888a51052020c28281c310a61ef41ae88d310d21d0439e886712f23be47c98755157645243f549798d32055a4adcbe9113a3182434c8b90ca2012c10481c3007e1b1437581a50346067c0928ad9160e03bc4888aaf140a396c8ab869310d20f247744869a39257c4aca47bd83862574328812b0f7a237a429c1c312ba19441d1961502561ef643681a30e811ec61f784f88f07182466a91a516411d7eaa18fbb17a91b0610c8bde8c4b482486c460f8db2150a289cc1500223062288c3ef29610e5604293ed221d0c86175832085c7001c32480c527064a2426285e8830f10f41e882eb092d04fe4488c18827b073477140339fb61d02017c187169a00bc30740319c8604f40bf402f805e2c94003813f16820b8c018803320c62d244ac8b730f2e363401ad62912020c6c75c40339fc60b8a018c2e3005e2c94003895b0d5a00c47f1890080630b8c003813f168200bc5928d8d16e62d22017c187169a183c0038035030e2d341ca8b1f06d604fc5a08033005e00c44498b3d169240f423e81e916521e546b6416587f646ea01ac0070a222d4458b80351626061c5a68395163e0dac09f8b41006600bc018889711260d2458d8b3d14121e9c1008ddf021602b45544035830e2d34307816516aa032459a85131636061c5a68395163e0dac0038033006200d450892e516722cc45a792ea82cb001c2898b1b018a0e5458f8187169a00cc0188429238e282450289a1155e189459c8e7f166a14445a892e5132a2cc430481648a23061c2884625830e001c2898b1b018a0e7c3228a111b864e222fcc64512821c7c35691bb1422178c5a390c7081d17de1fd89388a27061c2fc4395827e22d45a042e3830e0b8c5a64165806200d42fb8ac30d9e05920c3c13f114e2d020b2c6c116a904fe1ca8625027e2cc40178035169a001c448889711262d4458d8b3d17e6061c9738b2916261e2431793cd14f228ac28984b302c918961ca8b4d0c4a2d244ac860e8d3b0e647de864d8f5e08042018d488c4b189458d8395169a19345a88893167a1a743c087890f162d245948b17101e080480180068d3b2c941ca8b4d0d3a2c7c1b58033006200d473b876a8d3b04fc45b8b308c9b0e542884625872a17e644b8b4c872b04fc4548b30827f04fc1ca88a516a904fe5a6860f027e1e0c59e878916522d241ca8b55127e47d22a2d00303fe3ae21cac13f072a2cd40198031006a1b642fc8a4d1a6637645a28545169a1e243c18b4916522cf42d8c7fd14ee001a2a2cb4900222d4444c8395166a00c401a86d90bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x343442b8173158a438c0a8849a817f0c1400188a5014a4cfc3d588a9114e055c81d8945124e178c2f388df25f60e7481840a5860a000c45488a702ae229453095a10c863fc497d91a3019a05b440f9266800722a44538157114a22ac001897914c2568432180a525f653c40a680bf04e60b4c16882c707a204a47f88d892346029c98381e682535684273803f18de0be4a9d814f289212ecaa486c509aa10f468c8899278902fe45488a702ae000cad08979014a4bec3218a6109ce229401f88ab0fe2468c0668c6f017e046c83684d50cee4f1436288991a3103360b68d8919ea4ab405340bf914e02fc00140a5814a000c04c88a7017f139c9ac40a58006026445388a902ae139c0668ff118024c8204cc8a9114e055c32195a112f202640668ff11b12132c7c9846b18022aec19140999152229c0ab864301320f3c3dc8c3908320e8457b40999152229c0ab86432b42026449e83970ca24bca04cc8a9114e055cad0897929ba42f432180470c762bdc836891b13a601b67668f508007229c454806d0132055c7418647014a07e40948f4f114e22a403680bf01320d8445281571d06000c32380a503f204a44558f3705e60bc21b0c23906c10bce24988a71152229401f815700da3a0c05f80990006191c05281f9025222ac79b8f1d2a1d0bc644c8bb482531a8ca7982f31329026605f88a9114e055c036864703f2029474188a5007e22ac09482f100221a8c4ca80991bd240c433d86c509dd0bc645388a902ae0ba40364129817e22a4453815700da191c0fc80a51d06229401f88ab02524c8404c8b07279e2fe407788ab114e2abc50291c91142565204cc8a9114e055c04c8484825322a4453815700da3a0c77c40bf9152229c0ab806d025202fc174ce8326f504a645488a702ae01b432381f900fe04a20fcc6a11bad04a605f88a71152055c0368e830c8e0e748938c831942000c5dd80a503f203bc6648493114a00fc0948aaf140a27241b68bda83f322a445381570c8e0e7489380bf1d060fbc79c895b2796476491985e107ae0b440fb86cb029d04a6452803f0d9e22a445593cf29c22a7420d8f39105247644f340a59152229c0ab806d0c8e0294174812900da229c17480031152055c74181f90a12191c64883050926229401f88ab05e21a0c1f283a1240652d41ed88ed154235acb39868d188a4d321f2c71507ca2abc50288991e9e31047488bb487cb59cc9a6932f0472272c3b0952a85e322a445381570c8e324403485e30bce4bec25d94f1014e462414a81f70e610ba645488a702ae01b47418ba4847330fc4838c3a83f301b405283051152229c0ab86471d06229445581c999624d440018f3702530e7489340a5979a229c454830502ae01b47418ca126f6229401f88a71152055c7418c830d9e54b455781031156000c5dd86171ec101b645488a702ae144c03683050392029440982d3058e0b4466493bf066a0cec469839d2d06130c39940a5839201b418285132cc2080c05293c10ea9029605281c90a2659840ff804b03f20b24101806900da0c1445488a702ae22acb2784c30bb6178409480ab264258a446782391e922bbc07c4239915222ac7f78945279104a605288a9114e055c2f085db0a26130cb2781c92cc207fc02581f90592080c034806d060a229445593052996053c11c8fa7075204a211cc96b2c52257c79b889d1ddd02960e485132cc207e4164820300da0c1445488a702ae0294b2792fb0986029c2f388cd1cda4c820e4c06d060a144c45488a702ae2294455923302420724b3080a52c9e4bec26584c300d6215c0a281470282179c0fa88cd11aa4c8417882e908ca3c7a0e4c51300da048445488a702ae48cc182823925f6132c261875304e601ac46688d50c9605140a381c91bde16320e4c493114a00fc0778433115622a4453808527da0a9c78f81e71e6e0724107889d24261a4211cc51300da048445488a702ae48cc18288a5007e22ac2f585e3119a234446a864b0eb22b1481886c51bca19fc871800d0af215740d281991a1a005c6ed849b160e4a6491c81c907ca2ad444e89890471048645488a702ae48cc09084af0cfe4bec2bc8f2a895f22a44538157246609cc46888d5230e09fc25285eb2d16029c2c68f4b0ced09fe26587532309048645488a702ae59840fd80a52c9e4bec261814516cd02964f9875480db144c45488a702ae0aacb308121246608342c8858d0aa201ac03680c703f6041c0a280a516ad01b645488a702ae144c1558121246616442c68551041a5984342806b114a22ac55d82050fce09fc03684af2bc23b34990406d807e20a40258ebd022e02940cc8011101201b45348bf484ff54bc0a381511b99048628988a9114e055c15596610926229445581ff04060b2416181f9059e1f9c3f58d171a3e20a481089d9024225cc99041219fc209fc44e812106ce2f9a289c8a9114e055c455851310a6285443388410a0621a403488030b9e210c2c6938b0fd652ecb029577058a0b04516804b26f6447419d919115be01ea516c7b9111e233c13b48db87ee4dea465ce5d2be1210e50a88670fc641b42ac8853108221a403485cf1006210c28988a9114e055c46585e926f622a44538157115601ec0fb81e704820e8451648cb919a234446a888f05920b2c7b1486990a628544338ecd1052) (ReplayFast.packedGroup 6 0x2f7c5e58ba1085224b47cb41c1809a046c4ae80cd0e3a124c45481c118fa2ed44da8c568383229c026811b11562574066871d002222a444c898c819b3be4026406183ee54ea026c04d00c24d62052d209013311440354061809a190c841895311b21ab447b88fb1d360aa2026c643009a420c4a986ad0c7e359c47b404d809a5994990404d9152320c0309321009a229493380031d06190c249803f1156246c0ca8dc319ea1c540348a830406130c13f918b066a01ec58382c50cb63d5410783090d21018674188a72ad6013445292670006190c249803f1152233c46980611236585473a8bdb0612033438280a480c3234c4678060809b229c02683a7013232dc4548e8317b6124c6418b43136a31720abcc8718c226d45df40cd98b231fc6478bb701b6186c193404d809a026674e9358809b0134122864311563a0c02582090006229401f88a901323a0c1228493115222ac4538c83168631748958f9d01b60db4020861b1306370c4db8f40814b0864903404d809a2f6a04cc7051905013632189611d3a551c46f4003914a22a445381570006249c0268635014a190c04c9267019a2f6cb2a83a711be000c49388a9114e055c0268635114a029404c926712f2537432195a11fe21fc44698b2320da160c413885f2a2a0b4ca5840cd809a029404c88a9114e055c12281c1019a3fc43e140cd809a029404c8003124e22a445381570c6a229412281c112f2499c066864314c222ac8d187232a0e364a0e0c8a71152055c0018927014a25e402680990c6a294c9ac40cd8c8656846c381cd1fe21f0c2928742814b000c49388a9114e055c0268635114a00fc99f903b124602fc052864b07522514b22893d0096569c7899029004a00342f181c12b7e404491940bf97be24ac5e940a5914e22a40ab8003124e013431a88a5267e40ec01f80a512562ecc05f8c551d06191c8938c9b073a434205fc493115231ec45389b5193902964528003124e22a44538157009a18d42498cbb190e4d3c5df8219014a31843c68919149a34cc6dc40a5914e000c49388a902ae013431a88a5267e22ac74186470391013600188a9114e055c24988a5007e22ac182804d12f24cfc81d80a5004e02fc6438ca5269e2f7c1f88bbf0c2e033474181c8819b32ec630878d01990fc601388ab128a59143d5819526a502fe1828003114a229c454804d12f24cfc81d80a5004e055c249803f115624ac63d8bd3243e02fc53d8a0b07e224141a58bb3128a59143c087ab126a3dfc868434b81b60db41a543f1817e34cc55888a7115201344bc8003114a00fc4958c9f18ee3274182933f02ae48cc81d831b0d423a1449384931222296420d80ef230605341f890fc817f000c452803f1256229c454804d12f20c1499f903b014a009c5e98c9d02ae22ac26885010f0e31547418c9a814b0c1400188a5114e22a40268979267e055c919903b06361a8449388d111aa192c323962922f62a1a026c3050006249c45488a702ae229401f88ab014a02fc9ee926714c256843218c6f29e24bec08d814d20da135433b86c50dce00349bd9479113e215c14891891d9201344888aaf1cb64e5ca2c404da80a24b4a0a402f809a3402010c02f009a008222dc02f009a116a371c02f009a402a367c02f009a2dda365c02f009a25d202ec04d005e01722ccc04d005e16622e9c04d0ba504ee017804d027511a6017804d08d10d8e017804d06c51a16026802f14250896017804d04491946017804d164d056e017804d02b518ee0268cf08b7f013479e4307805e0c1a2a4c02f009a5462289c04d005e1b8a093c04d005e049a217c04d085d13be017804d1a29139e017804d224512be017804d10710fb602683ec890b00bc0268dc888cb00bc8b44419809a363a15fc04d005e0afa0dcc02f03710f96026802f1f4900160178004872f00bc4b84361805e013467f4323805e01344cf42f3809a00bc4cd42ef805e01344bf4073805e013403941f9809a265a02dc04d00b506660268992830f01344c84151809a263a094c02f009a37b2090c04d1a6102fe00189271152229c0ab80bf0bc6179c97d8121004a237c1ce83a92061048645488a702ae02fc2f185e729e24bec052830504e60b449c740bf814a0c1400189271152229c0ab88a50c86234446a8647267e02fc2f5812121c619ec33f8de5022e06640d2902110c2126c442817905a65a22090c8a9114e055c0018927060a029432188d10c8e229499f80bf0bd6192c46a88ab1dba0484818812902a205341f78187001a128418d806b0a9216fc2c341519152229c0ab8003124e0c14052864311a2191c452933f017e17aca5b93b52042141444241299152229c0ab864b0006249c18280a50c86234432388a5267e02fc2f5903111aa04a403482d1230904a645488a702ae192c0018927060a02943218647114a4cfc45588d51dba048442484d50c12124c01f806b0af219dc3628c5b019b32ec6438c61280a2efc06d8e66817f41b42c689d30cee16841388f29110a0b34ab140a5860a000c49388a9114e055c45288ab1d06029499f903b0f56251405f88d5019a17ac97d84cb1dba048440f8d4900d60b24b14412182de051c0a08f1f09420bbc23240cd817e23541828003114a029499f87ab1152229c0ab903b128a249c2ef87552d061d64408881f0242)) (q (ReplayFast.packedGroup 6 0x55c05f847b0d9a52a20abc8ab009a229401388a9006e3cdc00f93dd092600fc4538ba9176e2ecc214837b151a3a0c17840bf8652007c02688a5006e009c9ee8003092600fc06d80bf02ae065436686171586040c55787a8832b036c61f8c5508523d720abc01f114a124c0268027007e3a0c44c811998823c7464d40bf99161b3461e401f809a229401b802727ba000c4548f7b092600fc63d8c791876163c5598e89003e2ebc6cb93270c5631447418f4e803f22a401b8c870006013444e8bed01fa001c00f804fa1aa03140f8954c804f013c07e8b43009e22a401b8027190e5914003889d1efe2fb2027c027064a22a40138037190e02fc02786470d85013e05f88a9004e013c5f68037009a195c75787bd1e9d02fe4af88a9004e013c5f6839d006e237c3d58f4e809f009c454803714bd009e01b88a9009a124c45380bf0232065465d8ca5004e35a45df81c1266601240ab804f041e2b546644027806e065405f88a90926229c0138c61038300dc19488a305d231d2013ccbb0a0e228465881c102ae009c66441c19fce33220cac89d017d046605f8003006e227464b40bf806e22944548003009a3dec249803f114e02fc64b8bef073a04640ca8eaf0f7a32345458c8f1916314c7bf861309c61e145d88f671fbe29344148d3318d247c45e84195800602fc6338037221504660018c92817f00dc0268493038202fc6648119194213745a14119809a00dc452933f000622a47bd803f1156292408189d5155e538465083ef24c1014602d8050817f0e7405f8c6b224d02fe4af839d114a000c01b88a9009a3dec01f88ab114e06540ea892b197631845ad8a4d020634cc55780bf2be22444658841b29421eac1f783d311be4f2c24d81191db902fe45288a9000601347bd88a7006e00fc0ea892b197631845ad8a4d1a66124ca02827f017e1e3410c8db884ff229c0268923000d075601b88a51152000c0268f7b092600fc4538ca5193a315427181d5149a34cc13f8c77060a248cb3295132c390c1664e84e323e202fa176c005064509fe02688a7193a00dc452803f115222ac2939665017e487c7fc41d598aa075464e4195914a000c454804d1ef6124c01f88a704fe327462a819512122abc08181d5923207547bf8bb2832b257c1ce88a5000622a40268f7b092600fc45588a7105231dc0ca8103155e385448683ef15ba57a420d93cb07a6126c0b98857014e153c7a8419598aa327448c81d51766248c0ca427f84fe229c01b8cbb1132226c6548c6d1d5e1ef213fc8a5000622a40268f7b092600fc13f8909155e040c5ad84dd17563dfc003427f92be0e744528003006e22a40268f7b092600fc453882904fe3184203868905da29245328aad09ba27a40298bab01de106ca9a83ef09360fac87242ed8d12229400188a9009a3dec4ea86630a72182c7a8427f92be0e744528003115201347bd8493007e2d6c1bd8a49083610cc4ea80ef1a1214446b983ef025e3c7c1e8866d03c60b0c15285391ea107064528003006e22a40268f7b092600fc4538bfd17e22fd49d9868917f207045f48b5b06f62924081843313aa2abc0778663010e2a74882853917ee20a41f98f5083831a2428396451746036c26e86171492040c19389f109d22754533883708720bbc3318b7b148a3ee201bc007115600440e088a51152000c0268f7b007e40ecacd803704fd0ace7af8c7a855329ac63f4037955e0044502803701de22ac4548e1b0c960e8caa690d511e60bb213fc8ab0022070445288a9000601347bd803f114e40ecacd8aaf0206124c159827f085247945cd8c3f16b60aa213fc8ab002209fa154c8a105510ace0088324855331047418c3684ff22a4001804d1f8908265ad8be883930fa4a9241c1838200444548003009a22ac0038fc512aa046c93a80111b7d07064aa8493114a00fc20d8433137e03ba08dc11b0d6a3ae46c6881b11f1046e96988f6809b013400340cd85660c1a052ccad002232c2049c2f302a1013600188ab114e190c026895d014a3a0c3d580cd0382046c1e78e09133a1d543ab92ad09860b2405c88870126179a08dc1c10236033402680a50f5630e41ae8e8312ba004432180030926229401f88a91156229c02483ad08d60f2440f86af0bce0eac0bc81730e86479c2e2887b0d8a1c2c13c8f17041e2c1c1a29425141222744d081c88383046c0528e83009a00443218493115222ac75580270382055e0ab8bde83932fb45f78ba31b562fa20e0c643009a009c4558eab023603340528e8311522274534411b819a013400888a72d010336052804d0c86246c3de40a5809a257400880030926229401f88a91156229c066871d0392070465d8c7f191e2edc06d80a50236310c8f28c59125a3d72052c8a7009a03340e481c117ae124c4ae871d176e0db44548c7f01b6000c6478643114a00fc39180a50f6e4f2c62c80ad0c3601048478ad28383013406681c90022190c0e087230f6e082462b889918c1082602680cd0392070410486430e461e044ae871d002222a413f8f4e814b190c48d804d12ba000c45288a9251210045b48e21014a07142478e870e1509fe2498f4309c6086406d861b0be9082602680cd039200445ea889917bd07263dc83a118710706026895d019a1c7400880030926229401f88a9023607045e48bcf17a2) (ReplayFast.packedGroup 6 0x89e003966116ce080cb278823044e01ac2f185870e4a3d1a05ec003017a11bca728591001907960038677029748cc1019660812f03244488893196222ec9b89379012e047e40f8cc8812f001c03380c7094a1d4c54a944328bd016664386311949015e1848cc6809b031c55440258f6a151403a400b90221d72001c06100064624265938880070164030811f25f6053c001833503c20792001c0c900b2018408f92fb029e01340a5800b004a025c0a38003071208d41e888b5052a0a6c1aa806b063e003426584c50b0615ec37385af00ad08d61a7802483cb032402c8061023e4bec0a7804d0296002c0128097066e0cd41ad88b50bbe07ec0fb81f3057211349878355063e09cc64886e70b42015e4448056812f10ec1c38eed06b5009602c8061023e4bec0a7804d029603240a386c50006025c0f28235004a54e419d8335010a1b9c2d785ab0bbe3fd411b877f041e41dc20d8483090e3ca46658913121a2abc5028891177a32145ee834b182d08de16b87752a7609ca012c1e103ee078c03583d10b060ae421e80251fe6003211ac1f30bad079602680c91171025e02c8061023e4bec0a7804d0192051c0f2829b07a23b3c04b41a3976a187463e4097810a000c04b80c911724f6c0fb806b098a160c27e81a283cb000c064800d08c619942d785ab1dda0a5403585831172068e012877e82970324a9a80c528f224e419d8de503c61992026cf0100b2018408f92fb029e0a6c1e886f7000601349c4411fa4661a8433883f703c9018602c8003023e068c37386f70b5e16842d3814b00c248cc350867103cb548c536807a80c3021402c80c921c617ac69e8305018a079411a83550f421dd440e82f100c2215a11ac531008e07cc19a92d104ce17920f2c1fb03c9052e06481a30dce3fd42d385a10dee000c02c811f07ee46241f79233240a161c4b485eb1a7a0c141e6833303ce052c40e81e5844e1d620a5c5a10b5e02140a58f290a62098c95c41a3800600340d1943b0bfa4dbc2f183f72465068e001800d00b203246f286990bd601ec14d81a30cb64e220d1c235046e22e208fc0c90b56180c00684fd1dbe379202cc0c9000601649c484c3094a3d2c00681e51bca047c83c83070962068c281806b16e6331a183c6750a9a08368c4936e83cb17f4301866e823f000c2618f4b03ca003408f84a50192379483c820d116a0d54281968b0961083626184a5019222e471683b3150601ac5b9889112250796a3c92e1022d06963c085a50ebd047e1f780c9087a4dbc23783d1028e0a44175806b097e50ec2f18de50e4e1ca424e40598006016408f81e5246619cc0d241e5a6c21dbc1fb800d21d616b208fc11f0cee48cc0d2d3890347130cb418f890ee60d5208fc059028e000c3d285530ce615346f790eb26c246242f583d1087a4e24541968b183e39c202cc00316ae1a041fb936f0f49000e040814d017a000c00b80591bb6069433d86a300ef007c9c4405980060c342ac89d324660a649c582d321f1015e65088e31905000e05e814d0192000c02b867b16ae1a8c85a8299087e236c0454057800606940d1846f00b2274a001c003010630b40d2846f13a61574033814d07b234ac0f2828125f63c5c0d186fb019217ac2f18057105201dc8ef811f0c920d6c27e88b9041a1dfa03bc0bd029a36cc9c440578192015c03b814d25f617ac37d89d30a72068c0d286c5060e0c947998db3018a0cbc1ad88911e6d0c96064805700ee274c29c86c5017a0c9203bc9272a1601dc7fa4325a7be0c1e6678cc113022422106c6c5041a1e8c9dc8912841b053497d83db017a015c3e4820d07ea4dc2106c04f0f02178c30480c92a1608345fd8b0327022ffa106c5e30c1217ac05680c9041a2abc183890d112e4d02183c897199d08363c089ff1ba20cac4648764817b05340418003060e02f485a83d924662d5c4e981a300b21574695857903c6598202cc14d07a642d42a88dcd00b201aa05ec325017a345c106829924650c9600b8003060e05346fe4307829a06945ab8325073a5a0c1aa81a5029a2d5c192839d2d06307c2f4844f087e19ec18381a1032e015c45988250d1e0d921cec14d034a2d5c0d0964f1a86130c05e92ad01550d962ed88250cb10c960a6844f087e069433d8b57060e17742f0968306aa1e6c1928c1f00960ebcadf4325829a2d5c33d85e12d06177435291df15de1dc429543078d42548c101918b1ce2178460f875885e319dc4e98587001a16f47a341f19fee0fec478800705e207c2182c14f0cfd0bc64118ff711e20ba692c84cb0ea909fe4078cc683e30324003937103aa1a8c7fb933107fe49641fe8cf509961c9c322850e83ab001c68f937083831fe43fb8150832b328c6428d4b0d8e032464a4157a06e017205fcc8516022ef459086e30461013e1b28bdd2bce305a026c00d012e0bd432d4037977a22cc64280db10b228244d084dd15a6328c9748c10804f06d40d7961f02a1007e0038037017e229c65d804d194a007c452803f004e4f744558b0b06f6318402782e8817f013405f8007009e11ea05fc007004e02fc02794a8817f007c4528037092600fc4538761155e040c003804f017e22745fa923105d22fa205fc04f00063662027c0bf0c9600dc0268003009d02fe00388ab009a229401388a9006e3cdc00f80030926))) (q (q (ReplayFast.packedGroup 6 0x40dc253805084cf224c00380970d5a326c1788c4112760b5c026865d1f064f7c35a8d4f0d06099c5328a6313aa35ac65692dd196644146c58c2885e3224c4e18cac85af224c6568893000e025c3568c9b27be1ad46a78eb90d06013432e853925ba32cc27d892f138631041318cab01e230a48258aaf156628147448267000e031461488b728060cecaca82c31a8a32a2133c267193503c64498c9b125e0b5c0788f1084c7224c6208c9b125e0ab49ef804d000e14fc29d826305ae4c6c17391050dba24e44ea967f176a2cfc53283a485af224c64d93df000e2ab455989d51d12199c0979523018a099e5da8b3f1cc5098e026853b1126310457888911852099c82583e1155a054402d89d514fa2a1433381290ff6037609a84e70fad025e00380971b3e0d6204bc893195a224c1788c0f05ae4f7c00380dd25ce2ed46208381012e2bc40268897112222ec6d387ff222e4b740ac8cab19362cfca858cb30a7606dc1318429076e4444239847705ff0ad41f642f1916e0372176c89325ba32b216bc09705ae4f7c026865d112623ec1ac893f1bce13ea16bc893112e2e3c65640dda7be013432e889301ba3e0c6f38cac81bb224c00380dd1b3e32b206ec0dd1126025c65693df07f623ec4498c7d000e20546d3893f1bce27740638cb3152a0b5c5da8119181e0e248ec834f23290b5e15f93de81bb224c9ef800701ba49f465640dd912622ec06e9369127e32b206ec893012e03748198caa843730a44868ef72922529c60740dd9206224c6148c7d012e2bc49ef804d112e22ec00385410a7e14ec1ac8b8f1b4e367c6f381592a163104a4882671936335c6c583df04c627c45578aad02a22ed450289cd097a0374607813509de0dac69c821b05e50afe00380c5283e17ac19d940322a20b4400b820681bb054415f83c7050e0a2417980dd072d099e4498c29188224c48258aad13aa2734a488af1009a099c14dc3bf0cbe04a2131c92f009a14ec29f889318522bc46209491070206dc6c58aaf155a2acc55a8dd1139a3a244c488c90e2e1c6c23984770cbe0f7c2e983c713ee290c14381ef0f2a16e204bd3df142e013432e88931176001c47b88ff29e6249c1ed840518820a6c33082d725ce428c5da8c570c5e0e0404b826309f5025e4498c2927be22ec00392691bce32cc37f9491012d0b5e00386bb1f0649a49b4429b91264f7c47f8405142e22ec14d949104c64da215cc6490bd90a6e026889327be23fc2028c4107b623dc4938a1718522bc429c829b1966412c1338aad0cbe27344ea83bf050204a43f58caa8537224c131ce1d195902f60db83811b6a291a04bc3c11aa62322026c897112614e40038097009a02f406486a31a3e19dc47b867f07b61b14493812f04c64f7c6598a17080a099e6148c4129220f047df904a84c7001c351867f025e19dc36289d311ee08d413184cb0b0e4454b1d92cb0b4240c431b811684c703245ff80070d4623dc4938d1f07b64e6c92c8be71e7e2f9411bc4231f8d08d600394f30996089a05ec04d012e225c449853917de323405e8227800e2fcc2f185eb018e2d9c3ad820303f60ccc035807b1202161c7c4887d0a3e1cd42cf85d4817b025c44b8bef009a001c4498c8d17e63b6a026c097112e224c00380bd009a2fbc64681e597e63d6a0a5c7530bd5013644b8539000e1a8c33f814b1b46203c0b685eb0ea601345fc414b800e14e4351867f025e19dc36289d30192224c9ef8af11966561c4788359102e20546e38da712ae1ffc272887904e6215c6208147193632ac3048c292922412c5578aad140a040c6e889cd078e0a043e982870512052c607845d06d6374c90e820f05fe3c040068c7d0d7a162436880df094e0bb20a5c609066e0d741c488c9116a48da05ec007124e02f497c958727bd02f60038893124e324c8569094812f224c44888bb0a72001c9b88cb1192e032405e81e5012e4f9c8b3881f094a246c3a98d4c812f224445d937103ca224c6588539012e02f40a582ab19861fbc0649379044e242c5578aad156a040c6e88a7d13121f5c66482811122001c45d937128f22efc4498cb10296294c630862f0e1a0aac66180c926f2207c4098811018e129448d91b90ea60164619833921da470c14382850676510c1ae82f307b6312c74689f503de11c2113c2ab198614e4113800683cb14e404b80bd029622444498cb10556330c45d80c926f24dc4003938503ca089e66487d3103e204406384a50ea62a5419d8c3307b605bc1df8679139a1b1470741e5917603249bc9385112232940a5889319620aac66187ef000e4dc44858aaf155a2ad46e88a7d13121f5c14093a7103e204c40880c7094a46e42f384c90ea630cc3048c6106720ceca21835d07b6312c7468b8717be38145df414b9122224c65880070d4a047a05ec0bd0cee025c4488893196222ec9b880070d8a02f40a5966104022f7c0f28235018e089a11ac8bb01924de40038891112632c49b885e70bd6182426484cb18c201ac7b49167189624341bf8a3a83cb07ec0038331065a179c2f584c90996130c0358145020e05fc2ff81150e5219620a5c0bd117622444498cb126e2019411340bd917622444498cb126e2052c0034097917603249bc8891112632c49b880070836025c0f280bd28be52841c38f69044e1a8491982032719) (ReplayFast.packedGroup 6 0x178406385df00f62efc269881f00d62d9c0fd804107062a5c5478a991f962af46b58ddf19763f3481a810f266616cc0d488af116e1d0c9bc8b532516526a010c09702b622ec02893711122224c6588007099612cc04f804b17be1c346308b05009a225c1818bbf09a601041c18a97151e2a6454d8dad157a006c4c48fcd206a159c2c585bb1482290c52289ab07522a54a218c3318960eac1568813030e3f2c0108cbb26f222bc99943ab960a001c312806b190e05646fb805b05e6107c12b43a99122224c65880070986132c5ef8c6111764dc444b85d903d2080c0fd894916c61894035809b05b6321c0ac80b312ce0bca181c891112632c445d9371000e1914181820325390c0e4488bdf11764dc40038e3b152a0ceca218c19247630cc1ed8c4b1d1a10745478a9b1a2226246fd908508e5056e45d805126e222444498cb1000e132c5ef870d013e318430488c70c5e2efc8d29041018a38241c5839b2412306462582031f962a5419d8cbb18660f6ca8d90b3083a2aac5018a050b260c0c4e68a1f0782056c23943a79122001c02c85e8873b04cc02e409f9122224c0288cb1000e027c320839c813f224444980511962027c1cec39d069747cc003409f80a222441a588931962001c26488bb26e2027c66485eb018e207a0c5c20117bd027e026865d00a222440038633197e321c3248609194a0e9c1a58893196222ec9b885390d0616142ee917b0d7e05640b8818b211246647b2809e831722446528893196222ec9b880070a52235c533810306764bac56181fb06c9027e4488051177e321c4498cb111764dc40268897000e17648448bdf2332306467980db1492294408189a113aa269c5058a671532199c1a390a906921c4c464818b0496162c0858361013e41a21d3c34b1122224c0288cb1000e132445d9371009a197446083a70bd617a4341858522f618cc3208649241e3fd4a458cbf0d7e1ff4844817119862f7c6bf85410a7e30cc8cc8891177e321c5828c1919e6036c5248a51139a27545058667068e0d2409a81370772084436543a7a6e2001c063811e8747031c56d806a8743001c26485e90c8229dc907439d8f5a33221b2c4d701a20d3e7c480aa869722440288007112632c453b8096865f08043da9002812f4e9c028c09700a208d600385390469025e44b80511f86225c003809717e245045fc409780a2225c45d8539000e1c3404b86150c520cbc9de8b4b17d22fcc973432f800e182444b84c91ffe17a475c8bf327a655ec5f6834b0171025e02888970a72001c04b826317da0cbc3198bf90f5a47ca1a5c4f11f110cbe19788970a720134028826306961b2486d8bfe8697225c29c8051012e098c5f4834b065e249c5f6834f17ee1f944148bf9127e25641b2883d17fe2fd44848789157d0d3e44b853900a2025c131832f17da0d3c832889717fe2fa44938365073a22cc5fa439d8f122afc7724365917622dc58a434f912e14e4028826321b60cba1a5c8970a7201441318fc2865f225c29c805104c63f0c47c8897012e14e4028826317da001c19784cb1b1a2f9c49d88f7112e001c8638be500a2132c6c683db1bba2fdc34189c50f0222dc44b8be7159a01345f18cdf083a23245488dd1139a0f94198c66107810cbe00388f72b6a3ae2186c9510eb50b5e003820997e60822131c235000d025e0288539000e025c11acbf3046a089e0f280068413098c4804097912e2fe40038d9f112e014402686c7012e040c6e882d7061a2ffc4978539000e17c426b8f89041223fc75c822717ea2d6c5f487ad0a8a2f0c783937c844f225c0038fcb044e07fc8128bc28413225c5ff892f009a1b1c0288539000e0cbc19884cb0b0e2dcc2e4820917e90cc61ed889717ce2ffc566804d0cba49645f2916b08462ab44e689d507820efc32f828102523d545fb432f87b62f9c5ff8acd000e1a0c35a88f324b237745f2916b17ee108c55689cd13aa0c9609483be861b225c0038bf91c3e387475c82cf1f962fd45ad8be906131eb48014307800e250c6c188f904cf1ad46c642279176232445a8b14812f014400380971806089c44b89c317f1089e0038bf3080a098c47f409780a214e40038267012e353c2658819044d025e133804d012e1a0c49d8467155e1b1c02888970a72001c16b93171c3a45ac5ff925912122dcc41487e524250c162648883126d0bc62ca85931cd10b5e44b8fc300a1099e04b868300a2225c47f880f17f2098e6d18f35000d025e49d8a6714ae01343638051112e14e400386670e2e1c4c09781a9036e16cc2b3858b012e2e8c5f980f11a9e23fc6d180c702fd03c626588190b0d025e49d8a670d8e1c4c2d98717036a06a452b8667025e58dc44b809701e2098c7e180071d72119c557826717fe3cfc92c84cb2b55099e0038eb91c3a2fe2131c3db159a0ab416983fd058a061c5f28361083e0f943f58bf681e3225c533893b0e2e06a404b8acd0e2616cc0da9637155e001c07882ad1036061c1b082e717fe387c5fc40f19d7203c46d1806b0437132c2c340f1818605fa04bc00717e6076c06284cb1552353c101947e80a3224c65693df000e099c0628893012e1ab464d82f1188224ec16b8cd7009a19747c18c7d1d720ab435a8d4f0d062bc496e8cb304c632ac0788c290436187c5578aad0ace162c08189d50be2)) (q (ReplayFast.packedGroup 6 0x27c6308005194a18a40ad81851832062c5df837111922a3c6888a97157a36b445d82450082086469183b3241625241a48255031a104c23380cc879f0144448804d000a32940c58bbf030a306404f8c610c52056c1b888c9151e006c26e8c870cba22bc7b743cd80a222440268005194a062c5df81851832027c630862902b60dc44648a8f003613746438893196222ec9b8833903d208044a48bdf043222cc65d4199935a06620c5c89100a2061460c8893196222ec9b88007018a0f341ae836f03160ce21e6c005009a19740288891013e0f3c65f8c8711764dc400380c502b631846528629112632c429c88c915222a3c4ea801b15864bac1e680d109ae300c7c4839b1ed24a6c13480ab0bd604bc37943cd80a2224404f8c61000a3294314815b11922a3c00d8d6b009a19741e78185183222ec73f9379079a22b49cc43cf91764dc400380c51122224c658913b0c6e4b9c26584c31b861afc1cf906b02ee012c0fd80eb02490f36448865d115e32fa0c2c051112233244588184879303141c586371b8506160288891013e31840028ca50c52056c02681851896001c45d9371112632c41e38bdf06fe232454c8e891bbe2a3c00d8d6b0cba225c2ec93791ede1b741738d8b121230cc2ca82f313520f241c58007116e595c5b99398879332945df852900820e9404e43c78f5e0ea61c49222830b22ec9b8889118c232943148893196219740038467070e3da41d584cb075246641f78c331b8617ac34193a716e622c49bc8f6f030a06e645b8658830b318465d8e51000e03f49708c8727323b9c726837b149220dc0c289d5206e06e21d5c49527190ea64488ca518c219749d3889111764dc400380c5112632c41c38f69103e2dcc2238cbb14722a3c45888b700363dbc5ad8c8682b7001402888bb1fea22c400288bb00a2224404f8c61194a18a44498cb1009a19740ad8c1929163fd49078c6126e2001c4578c87197e0ea413485eb0d7e2dcc65d869d0d820062134c269000d0ea66438c1929163fd4630937100ce0194a3e8bdf25de2efc45689b519750e9e0328067000e17a4977865884d3132c9448e2900d5056e44880511832001445d8ff5241e027c630889319624dc400380c5018e2efc40f8447115a2f7c65d89b5004322bc643400580a2224404f8c61112632c445d9371009a001c01088bf118209a45ef815b18320e9c26584c3075202b406280c700f62efc03581d90082001464388af22ce4a241d54005912201445df8c1901b6001408543ab91764dc44488893196207ec9bc93e70636207c9f582d51f96330c14a8cbb137a30ca1d4c3a926e2001c26184cb18322f7c63090d9190e0eaca219289040607ec9c1806b177e072c0bf89b5028632ec45693790db2194a1d5c3a9000e43649b8916729f222b44c643a9a6e2001c26585e124121ba41018a952886459ca348fcb115e3f821d3c269118222fc38688911126014465888bb26e214e41d483ab190e0e9c18188af27cd0eae028889111764dc40038c1917be027c63083c7015a03141d58bbe800b26e400289b6878f22ec9b88891112632c4003920904061aac2f492170c8a0ee6a2183b287532244028826917be230445f80510e1a0ea44488c19013e318445d9371000e53e42f58bbf015a0eae02080db021644b44dc89b704220016688801b0009056e0108051117633e445d805126e22244010826917be22fc04f8893196214e400383ab07720e1c7b4806b0996056a1dcc8bb00a200844589166875b001c18185ea87574dc44938c61000e01a40328203102638ec9c68fcb177e459c65d80410eb612cc1d583ad1116530c2f085df215d0eb663085b30b8a145c517801b012a1bbc49286c52731025622b809487572efc41488af18c2321c999831714e240d2134c8911126014465888bb26e209a41c492230f5e33e2134c8bb00a24dc444888931962080445f809f009a001c60c80a3241209345df93a7012e132c035807f018e312c19d90d9152a0f6c6438c33075a582c20e8a030cc23eca051c06500d24dc41008927000e01fc126946900921ebc40f83191f964ab413c8f2f110d008638680511122027c6308893196222ec9b8804d000e008410083ab0996130c03f8c4b049a2efc024862f070223245488a8f139a35ac688801b07720164643891b19ea028ca44833b152a530c60c83db1866458c20e820f078209e433088af0f5e53849bc40a3855a014444888bb26e2001c03f8c4b112632c41008b05009a01ec0ec80a318320f24134865b2a760a0414b8c33198610742a0853b09de0f1a134c26921ce33221e4d18b296a458c10795728773014444888bb26e2001c03f8c4b177e0e0404f8049112632c410083ad015a031c03d806b03b20014051d2d1071208acab940058bde0144448809f18c22efc3178b05009a306467980db0cc242a485380a3000a116a1d6c20129122a5460c860518650eae028889111764dc44498cb10042025c66443a99122001c02c85e2812f08043d78758804301444488893196222ec9b88539000e025c01083030752204c90485ea8753001c44888bb26e2224c65885eb15b648220adc8110d56056a181c007018e207c3ad8203241201ac0adc5cb0b0d008604b889100a22f7c04f8c61112632c445d93710a72001c25984cb0986056c01080ad018a) (ReplayFast.packedGroup 6 0x1d8c11082b507b607bc47f89f50d060bcc2c58da08343328c36286c91c6232520afc11f02be11ca08cc0070bce3ae447981fd0675014608c8c0e809b01dc0268781003e4ee402883a9003e01440028bdd0342317c3c688b519710686002801f009a4ee43c080070342031c4bd8211903e331a0d0c005003e001c02693b90f020d2c3248bbd0c8218cc0ca8c850c12132402885eb0342080c0fd923303661d520dfca6714ca040c4ea85f31fda199a0d9c683000a328c9dc8539000e45ec2c291990d7e31249d48171036e1c5c53381030be20d942f941a1800e13242f59003020f45ec19d4051809a007c9dc8781000e041c08a835f00a10456062839f04020ce2028c005003e317c02693b9000e041c062878117ba1e346638cb916e6439c94e805125de04344568968821b59d4b148ced0b9d014600381070f02001400f8c5f17ba331c02693b90f1a32e487380c5021a4a745b9806b0096305c3a987fd00a212949708cc10c12325464281950a8214fc08a8c312a6a595c45693a906ba4de49a0802f1cbe243208ac00727724b840ca8c85018a17ac0bb84a51eee32546518c5f182e045420e83a7189104569dc8007018a2c0408a8a09140a268474483e50be223942864115805e0d74124812301a20d32017c345068e084410a80df01c200ba086cc5f17ba1e3465c8007198e2dcc3c093b921ce01ac0ac80c5182e2c043ac8fcb152a0ce426187ef18620d741cd8c49237a41ac20e83e302de043465193a9234a182431b8115190a065405581a1068a083c1238aeb0cb506861f1841d1406282455189cd13423a245af86d120c21a54344813a821b4a740034107800a007c60b804d277222743c08007177a09545ee810d18be1e346638cb916e6439c03580c700620ee419c4031a772001c5b990e700d6031c3d380050a7207ec12584c30ea606842f381b30c6222b49bc810713a606fc0188403231245943bb4107982e2ef464280db159e03e49a09165020e27c464a41a1800e07ec12584c316e6439c03580c70f4e1abc9198171015622b47fa88b301f21ddc0d091fa8497001c5b990e700d6031c02885eb0d5e06ce4598658821b0db40028b010f0214e400385d909920d2c31986410c123214651819501b638e452889a7141634941a490a9043208441258cb92032043408588250eb21f140d980ad03f617ac04d9233016632544d482f30a7a0e5a12ac04d003e4ee43c080070402355c026801f277208040028bbd182e1e0429c80070092095471687a71cde132c62488b3190a0f3c0c290e71a922a5419d921902de30c41ed841d2c1618143628a030cf227341988c94879f007c1e6c005198d04263b68005190a305c5de8c4906d24ee43d38539000e22b49bc93411e3a358c0848ca30d8a571c3bb4255800a007c62f804d2772080460b8781000e32e482c835d0732331c624800b030a2a54618841d031a32140c593a9014618920c5c005182e317c65c93b920b20d741cc8c49000e0804663800b030a2a54618841d031a32140ad8ca303161a0c86c418d89c6117a0c5c005277241641cc8c49000e0804663800b030a2a546188c17083a0d740c68f73060209e410783450316280a0c6cc3127720e646248a1d15462d7c3f7844682b700146248007198e002c9dc8185152a30c460b870d036e056c7478a1d03172a8c69d8b5e830b001c0638d488017132c005415b98923ddc47580c91bfe4de49a095831981047e0db8f450e2e159c2c5862b030e1522084c007152a031c03d8e7500d6015cb38953a813f39fc72f8dd280a3001c59b8740809b0014010c01f1999001600388bb1122224c026805126e232c404f8c61000a1e0445e88c511861e543c48bdf199232ec10083c716e63f2c40987fd1c5a306440f807d1986130c0638c4b0a8214fc29d8e05152a0cec5df804918660f6c20e802108e211cc180852904f21894107822d190e458c04d960b140619844e6842e804330646258c33083a2c1450f8a1d140a27348b183bf07820a140ee84ee800b01444488893196222ec9b88007031a031c0108bdf000a047c0c14005912201440108bdf031a02b40028ca503162efc0c28c19013e3184314815b06e2232454c8ddf112632c445d93711976042406b825482132efc08485290d3a332212ac89100a2061460c818b177e0dc404f8c61000a3294314815b11922a5c6998a8f1a220d0c0c6889319622c1445d93710a72001c0698255019a16543b343439e1258ba12ac89100a2061460c818b177e034c0c6809f18c20014652862902b60dc44648a8f1ad62a5c699889319622c1445d9371009a14e40038073151203343b58767068604846ce85411075033626b80cc8043063405680511122027c6308005194a18a40ad81851832062c5df837111922a646ef8a97157a013402092a507da043c0db8020819b3e2423481d900f5008606b8891194a3184314837111922a3c00d84dd1ad622ec0668021068636749bc40cd9122318402082450c520dc44648a8f1a222a5c6d6894904aa3bec066418d809a01444488005194a062c5df81851832027c630862902b60dc44648a8f003613741e683cf07d62f7c0c68cbb1166321a1f6c5930b1614521f5c891112632c445d9371000e08041cc8c4b13fa1a0c2f584cb152a30cc19d841d07b602f20c6c0511122))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c7c4877f017202ac41485eb025e132caed911b028630c201bc005003e14e406e826317f622d460b88ad199e001c35186b71d721ab464a8da32d06418c3ab85db0bc207fc0258cc71b3e4d041d790f3006d0376002801f116a305c4598c85115a333c5808539000e3dac06e86830d6a1a8c75c86ad1a9e32541568ca3034204246248f1d1cfe2ef45578aad018a434c50289d52806091c19d835d1ba6199c5ee91d9243a085409781890fd6548c660815718610426124800681bb001400f8f6b116a305c4598c85115a333c0038109045a037214dc005182e333c29c8c49268236945028aaf15e608d62c78ac70d8a19dc64a422d800e031415f90150bd504260028f6b182e3214667800729e623fc50b83db080a30c40848bdd07720372084c0051ed6001ca798c85199e14e46638de7074e068414d404d800a007c45a8c17116632144568ccf000e01345ee8109045a3dac11a80dd000e49ec0028c85199e14e40628a1103420a9ca0f829b8f060a6c62f42a7800e3ae44798e588537001c93d8927182e333c47f8a17080a3cec6249341155e0d9c5028103049743b4017d061005d08d6002801f1ed6005c0038235018a091ca0f92a2848f001c3748eb8846b001400f8f6b182e3214667800701bb03745de422d8212001400f827f0a720424131804d003e00144598c85115a333c45a800720c61d54956804b09960e4c75c806b124e23fc92c8d8d02f205bc0ba8daf26820ebc33f8609192a1ddc30089f08213013400f8005116632144568ccf116a14e40038ccd26e24e240fd91870eb21d5c26484cb0fde317c08480c507360cec54a8c4922ca0b4c90c841502de30c494e867f19463ddc6f988fd16bd04261ae81fb003e2f7445a8c17116632140038bbd0f4e0ecc06d8041288602b4063912d00d6083c163865a809b005c45a88b3003e0014003822d009a33349b893891c5a060c87b81fb022a196c26484cb058e01240848279030a1ff41758a95054d013600f88b5116632144568007009a3dac0f98e7b177a007c0038ccf182e3dac06eccc71bce367c6518f1d1891013600f81f5207a331a008c005009a004400f827f01b9074e14484ee8277001c0b68a4b02850376026878100221164002801f03a630c4003804d046a1ab465186a3192a23cc06e8bfb00221e0429c87572c0a33046638d9f1c3e312466783dd0275074e00387810022013411a8eb9255a001400f86a3192a23cc35686b701ba2fec4bd87570eaa317c0ff82c30986176c2f08bdd00960f5c1e8878d0292106c48b8cb9198e333c45a8d9f182e0ebc0e9812d006d08d6008804d0f02001c11a82e911fd08d6008804d0f0214e411a96052c7108d6003804d000a007c66088ff07b600443c087550996446c6c6816f25f6325411a8ca312ae331a11ac005003e3124026813b06f2333a09dc005003e30c458084231b161b2455689cd13aa0a6ca2340dd802208d40264011809a238400280dd1ed6029400893f281bb01340028007003e037408fcccf25ba331a06ec04d003e00141238c85195e2c0429c80071206092c624813b17ba1e1c3c98cc71972317c1d383cf0d061a8c75c86ad192a0ab4651950b032a03741f28c3120962ab45598ab513aa3a244c49037023e3c6c5de411f9d8e047a1f2c005192a353c29c83e5025e199c4ea8aad0ec222d460b43e5800e29b4a91833d8f8a01ea06ec247000a013400f8007079e1ab40ca824b1206542c6518eb9055a04ec66386b71b4e1a8c64a86830a7232bc5ee879318be0e9c6a787871972312464287471602178483391d91b7a330429d80dd18624654a91841b025e0cf402940dda0962ab44ea8a7d206e199c09480dd02a10f3e02680070a72001400f813b198e32bc5ee879318be0e9c6a7878719721e041e788ff000e205c6d380c7067628cc27280070efe14642f343cf803e331c00388ff16fe369a1d3c6b5102a1314a7e413b800a013400f824b048e14e400383a707b60fec6a7840d1862159435a83b902760f3c37f84c50c82171c85788f10b0d0f3e6f3804c827700145de8c490846240c6428b011946542c0ca8b21036e014c36a8aaf155a2acc08189cd1d1217c41e08717094e197c0b0813a8773001c0628c4908461ad44818c8514221e0c2f58ca32a16065425f8053155e2ab473d8103139a07cc2f98fed07810e9e002801f049631241238caf000e0cc412a8005190a01345de839718be30443c28cb9116a305c78e8d6319461b648498c94872f001429c8007072e19046518f1d182e0e24a5a83371d72031c2ef8da729fa01aa1cbc007069a19f46518f1d182e0d961c494b51d7223fa1a6c007102e369c75c83b48663007c66342ff800e09560629402849701340028007003e09266cf8cc6848f0014026801f195e001c66392dd26d2091c62f87930f0a2f7465c927d009a001c9728005177a317c96e8b010652238429c892712ae256465181a1165631240db88b5182e4d041b4858f155e2acc55a8a051d12262488f83450e2e38442b6847708e60b6c0b383610ba60bfa123c04d003e001c0028cc725ba4da4657824717ba1e1c4598cb8848f001c319804d000a331c96e8539048a4b945de88b31972379c65181a1116e49f46cf8c172682249c08c8c4906d2163c06381b7155e2ad46d38a051312447c1a2847708e6) (ReplayFast.packedGroup 6 0x140c642872f17263302004c0070406001400480c700d623d46634009800e080c9048005040207ec030852f032a32142838ca317ba025c341853904c633340018c95005e32e400885e90c1219241788bbd008e06cc1d080090426085c06c8ac30206299c38987170ace06b41798fc081b300140178cb900220bc40018c95160214e406c80d50dc610642a08e69198220a43f24009800a001c2f48649177a18240f48003192a00bc65c80110a72041c06881d50012135c7c481bf01561c5c097810101fe199c129834114b5075600380110a72292452689d51a66199c3b5812f09ae0d3a083c005000632540178cb900222b0c2fa810309ae299c38985b3042a14c204bc061000a000c64a802f1972001c60b809718be07545ee8219020e080c0fd92090a5e328c642822d0bd219245de836d071908b60028c85002214e400380c500f62ef45908f8901b6135c2fa4107800a001c0838211818e08443ad4107820e1d6a10ac7ad198d07563da8cee812f001460b8061000632540178cb903aa08545ee8005012d08562718007136a47c45de8a79018a26849188ca30c8a17a20eac507000a305c0308539005e32e45808011000e32149708bbd03aa08b45ee836d0432010410a823503d235b412980d701a6278c6a88d1123e239841a1882908d21fb41408998846b1d6c7eb8758842b14e401780610a0e0854002800725c22ef45ee8263000632e45808cc103be07a4118d06b0d7e16143ad41df808208641b680111ada094c06b80d313ca278c6a88d1123e239841a187d303be11a210ac215000d08b610083990eb616148c241d5800a01840038c8525c207543558585194608b410081f10eb908b60028c17177a31241b4853904c6000c64a802f19722f7410c809f1c4a4de20eac00500c2025c0ea41f18f5e331a0eac061000a07546608d9b00d605f400380c725c20ecc19b41d5800a3124030800725c22ef42838c17005e14e40ea8bdd076607c410ac631241217a418187c72d0507c60208005005e32e410c87cb06d21a0c29c8263199a000c64a8b010022001c65186bf00ca031c0b8817d06724a6c21881e9186235b41f180d306c507560028061012f025c6634061800a001c26484cb098617844f08c5f06ba01848358a9528860cec0358c3107b645ec16282ad006314e41318005000632540178cb900223d5466085410a7600c460b88b1116e333c8b38c8510563b9a018cc491602107406e8e25199e459c6bb882b155a1a444e6821f006103762718007083a06348598bbd022a2f72030c00713c20d7426180050992317c2f084cb000632540178cb9002207a4101820103f648240358bdd194605c405580d106a6305c10c83491ada282402089a1177a48c40758c84800700bc003835500c24dc49c480030d4a48cc350820301ba075440f917b097213aa0eacb67000d03761559660800701849c49371000a0324667802f06aa001c65c80110a7219dc36280032a2a52dc30485eb0992317c06e8cc110563e54a998c8481bb0aac74a40038cee430473a800280c30014003853911c21a8c33b80611ed6037450b90c11a1e369c48940dd800e00140308f6b2b0e249c29c86a30cee1b1433f812f0192333c61880dd11fe0f6c2028c49046e412a06ec0051fd2001c00280611ed6561c47887ef0d4614e4a5b85eb096619dc4938caf0d8a0324667802f197200446608ee5155e29bc3a581e90675018629c80070d4619fc002802f06aa098c03085eb099609fc00386a303aa05bc88d40618d4619fca5b816d03e2368c68f402f800a018401780dd1f0e3daa030c02f0f321e7c06e80608363001c47c826711ed018691e80608333095c0cc809c82af0e7c97140dd82ae14e413180dc831301ec2f34157803e00bc0028f87271104ee47f82d51d7104267f780aa814b06c4641406197f22284052405784fe23fa026c249189100de1d38cc6806313bc1e0402f800a001c00f88ad116622d46678c85182e00dc6669371271200c401790f717ba01340ca805727060e6c8bd89e10ea9015e0038bbd0f4e0db42a18e39186229445058d2508363424431817116cd013600392090d5e5a0c2f08268805f001400f88b5182e22cc64288ad199e001c6249165268200bc5de87a701b63c744f88ca30d323252017c683003e0014003811506be2f7402693bd005d013600380c5253a1abc3748b66805f0d9c0028c5f190a328c0ca907f0ec2162c5578a05020600ba018c01f006e4e249b88005199a22d460b88b3190a22b46678539000e00c46249165268208d45578a05020636945de811506be53e45ee8c5f277a06541b3824a8063007c01b938926e20014666804d116a22cc456800702121e9c0ab805700c21324261807b0bce0cec13486590062072c9f3817f027605143bb4061800e1d54b41908d00d5015e00f80051166321445a8c17177a036c01b937127121e9c4568539000e019c2658b731cea17ac9f38057046252dc030867682af001c94484cb0eb20ccc2f54109800e03149c185eb09964a2201bc005003e001c124803701ba001400f88b5182e22cc64288ad199e001c6248109177a3c7414d8d7519450426002801f189200dc29c804d01ba098c5fd88b5182e22cc64288ad199e001c1af8af9277a328c0d0950b0ec239e455780d1140a040c67e85f1041e)) (q (ReplayFast.packedGroup 6 0x396c3b4820f000e00247b5937100c231246c6848d0922132c13e85e30bd604740244065905220ac3f28cc080c300140018c950d92317c0048bfb1ed64dc40178cb9002214e40038ee7121232145598e8900c2019426580f10bc616cc30486370e3606dc5de4065800e49640358c3102f23f946d786371779018603480652235015e35a8eb911e658aa018c00500123dac9b8800700621adc75c81ff079a1ebc6a44031800a00247b5805726e100260028003192a00bc65c8b010a72001c00493890062331c96e8de724fa367c6678ca3124e31243648061074e353c17f8bbd072e06dc6428633116e04641a68c172682031c47f8e7f06d201ac3418aad156a027c156807f13aa2624110815f0ccd01860028003192a001c0049389198e4b746678de719461b246cf8c4924fa249c018809707b60fec47988f118620184211904b25ca2ab45598bbd1656273474481b70782197c38b4097800e00c412a8011000a000c64a800700124e2466392dd199e379c65186c924fa249c0178cb918be39446cf8c4900622ef459580bf182e025c09c40bf800e0e24aee83371d72031c051cda711fd025e72d8a05000a31240db8ccf0d922c040088c17268239fc1b4834315662ad488f8e8913120d842b683a508e611dc15a818680df031475c88f302ad013610c809e806300145ee80092712000c64a8007006222c466788b7190a1b6402686830d6a1ab46a78ca312722ef4590806f1892542c0db871700ff299453189d51ad644148258c3080df001c0049389000a0922026c00500124e240038249000a331c0028c49199e000c64a8c850db200246579389005e32e400880071bce49f43c1950b05e229d4026821300c223c43ff82bf1982150441580be80c300249c48de7000a333c0178cb90a72001ca798a17074e30c42118cd8809b00140018c950db200249c4802f1972004429c80070032393c62f8cc1074e1ffca794031800a2f740049389000e0134002802f197200249c48c1700de328c10c8003192a001c1b3809f023d0026002802f1972004429c80070012018460b8097019a317ca7c8bbd00fe2f7410c89b506da321486c8631018e362467a807b040622bc6678031014629ec5058d2300be106c9868c30814739847d5882915823302018c097000e0024002802f1972018460b94f9177a033462f807f17ba26d464290d9018e18c467a8203055a178c2658d8906da0ecc8de918523160f6c1628031186101fe002802f0012018460b8097019a317c65c8007040201fc2f5833921b2132c1ae8399190a2a5462480dd186101fe0178009000a018404b80cd000e53e40248bbd0a72098c66680c700fe32143188cf50146331c3d7818a80ff001c0638201000a53e45de8c17019a317c65c801109c6036c30d8ebf0bea29441078a0b01ae132c03584c300f601fc32d8295058a074419a40d7800a14e408340cd800a03fc0034097800a018460b8009005e32e40038097040207ec5ee8219019a317c264905d045a17aa066c00500c2305c04b820117ba00bc65c8009000e086406c8bbd06da07a458080110a72077c0208cc11ada094c06b80d313c6354468891f11cc20d0c41480cd02961f9206cc011000a001ca0f91a518be182431b8c85032a006204bc00500c2305c004802f1972001c04b84c90996317c06c80c50672510c54a835d189230c406e905b190903660038097000a132462f84cb00c2305c29c8263005e32e45de80d9190a26d45ee8cc70f5e056a06cc007012e0014265853904c601840178cb901b2331c0adc005194633340c2833928860d74a45815a81b3001c04b84c3000a132c001853904c6328c0308c17192a00bc65c80110e9a22bc6678ff50d92331c3d78bdd04320db4727809f198231243f29443251221bc063807b27d601aa04bc005001206b2030c005005e000c29c82630012025c03080d9035b001c10885ea81b3001c71d8bbd199a3ddc6518c95197213242658c5f16564e34624948b036e39348034061812e00140018c95005e32e40088007040608040fd81ad0992132c261806101b2012c03580e9071624e40ba8122835b06b400381fb0406025c00485390bd6178c06c807b0a421d520d6c00703f6025c0048005005e32e400885390e9e1d4c2f585e3116e22c4063807b0c1232140ca8ccf1cea207c7c48f9b1fb1025e0048005000632540178cb9002214e400380970402294ca7c8061035a06ca030c20117ba2ef462f804100c106ce0038a53075a1f1c3aa41ad800a002404b85390ea6041e1d68cc6812f001400380ff012e0f1c1e64097800a317c004802f1972004429c800717ba025c11a875b0eb233043e38303103e21d443985ed067643640ba873f1162182464286c527f6333a04bc00518be001c71d8bbd0082000c64a802f19720044030c4b318be22c445b8ccf190a30448e584e31db1002629c8263000600bc0038061012e002483582310d56041c3ad8759103e4a043e34107800a002400380030a72098c030823101ff190410a834a8013025c030853904c600140018c95005e32e40088007040607ec9048ca30012317c06c85e90c1206e431b8939190a06548bd92311f2a040c4148aaf11621f946678ff51dca330206cc007000a000c64a802f1972004429c80c5018e01ec595806b11623e2445b8ccf09ae) (ReplayFast.packedGroup 6 0x1e446298c8f004a323211bc31d0732126211ac893191905de4d88188808b07343228b691d3100e601c8649008a507a07cc01f11223252066c89717dd022603a842717dd01d600f8897192900ee00380258f3625ec012803b100a1324716823723e500ee01287e9099238b43cd91f30c8e20944bd80f9244a01d401d81770f3647cc32484c9004a38b44bd882501f2489403a90310fd21f148d68089019a3aec2d483d5115a21720bbc177004a132471687e90f3625ec41280f9244a01d48f98647115a22d48be80890077390c01d4089804a1e6c264875909e6022412e877e82ef1e6c8f984c9004a38b44128647115a05dc01dc03b26e105de012879b12f6132441280f9244a01d43f491f30c8e4ba43ac8a55019a390c0b988fb011225b4137826d092d03e601284c91c5a1e6c11a40cd82f245ec03a40258f3647cc32384c90eb225ec012880f019a07ec9b840cd916a1e6c4bd80250ffa207c40791f30c92191c30492e91ce613247d880c7094a17ac8bd8171066e0d744568ff51e1a1ddc4488c19190e2efc06d8c19190e329466881851865009645688b50f3639cc8f9864712f603346d184c9104a3ae42f580c7100a2064324804701121824974875927fe00944b6925525f24c5c3bb4025818e0ec455d81731a1a40c475c83d7072a332c9ff855d0b1a009463988970eed03363cd91f30c92011c044864725d239cc26488250eb225ec06681fb047e22b473a880712ca031c2f5917b02ee05c419b80ab048208f445a832107662ccc07c424186a24b7c949849d0765022697484c90f3625ec04487c50b3a58fa11fc79b09921d640fd882512f6489452a85eb2d160cf2066c79b23e6192402384c9104a1d644bd8bc71f622aec00b823d244a2954066423d8f3647cc32392e9099225ec2be823d0efe13dc701423d909e58fc3bc8530846f191c9b8423592f6203c4539370827f305400f8c17027e007c60b92dd112e2f8a118c893181d08b64ea821d8006198a0edc4cb03b503fe493948b0616542c00380ff042e4604493927d20ad085e93e821718623acc0928eb905960b3c11088b104390886743920c843b312493e88ad20ae0c2465c8c172c52173c3c087af11162f744148d352b49085e9259248842b249c93e42138fb233a2108c221084a0d120f8c44b1239077e2db87110ba611ca0eac7ad099219042e681d10a6e07fc02341d18c8248247ff402b95323a245478d6b0055070e1c385cb0b8a111476041bf863a557a0dccf790bce17a42c086bf02e234ba0d9cac7190503b60e180ed025506b611f824105f20bec7b8410b868e2804085414982920f4a0c5c2ef148906167628f8e82bf078411e415b808240e20a5c4ad0ea9043e00189d680bb0104763810f00b904e64498c56825331542938c9c81331ab40bc82d30131049635b8da6823f1ad475c86a324b23fec536411d8d6a3ae43518297208d03fe4938deb291503c645d80ff11762c8466a80c50c1217a407886151176338c66a84c90233224c64d40f191762c8466a8ce30c12225c58e80c50bd213240784045808a0e7c1de8cf6821f26cc191410789ee170c29a40ff912e2c72078c89318f903969dd85c50b962b8c00640dd810a020408b40d997ba305c5de8e25136a317a06bc1c31fde049201ac47d006903368ef85ea817f275452440a59b1a188a04fd1170cf900d6407895916e61e5c6c68b850069025e271872e80ff101416b4061902e19f202ec1b706fa40e4072810e806f1eb41a54031814a3282017d1e900f5009636286791ef5001600287e10c262eaa004c97d0645000e00f8002800b185c3f04003800a00249b88f6b004a000c04f4011928601fa001c005198e00140018c95005e33040049371004a3dac00386b71b460c1c62486ad19463ae41568683002229cc4e68b01127e37ac27083db006230c2017c00500124dc40128f6b000e0de46ee4011804a00140048f6b26e2000c64a802f19722c040088539000e025c6188037017e1adc75c8da3055a017403040bf800a00940048f6b26e2027e8c08cc6812f009400280091ed64dc4003837909c100de012800500124dc41bc803680c3330418287e518be20a4457948c806f0014618802500122fec7b593710006325403f8c4900c200dc333868304fe23da03fc00700cb0c1c6d186b71b81018652d89c1000a50ac20e88b1182d00de003802500124dc401b9269000a328c00192271929017629d8541002204d4277813300ba20bc10e403180620efc1e28421083e0e72018c9d5244e04a2012c00500123dac9b88007004a249c0188da31032203c35b8af31b1a23ea018c927000e23dc0d886ad2a1500960028ccf00124dc40018c95005e32e40088539000e00940188c5f006e01947738c8500c234cc558890900fe0682030c00517ba00bc65c80111cc2386201bc00500123dac13f9370806300140048f6b26e2001c23e83cc804b00140048f6b26e214e4003803104fe01843da8025200600dc6864061800a00249b8800700c201fe8a08cc680c314e4002802f197200247b58ccf00ca00c41ed937100063254580800719461b244848aad139a275403086830d6a23cc6c692591bba31246188cc108460c92030c539000a00bc65c80091ed6333c0328ca300624dc447b81f1002200140178cb9000632543648909155e))) (q (q (ReplayFast.packedGroup 6 0xf7e00f933487ab007c66e43cf803e4f9a1e6c01f1fe90f1600f9446877b007c9b443b9803e4fd21d9c01f27710ec600f91bc875f007ca4543ad803e4d8a1d0c01f27790e7600f91668733007c83d4397803e40221cac01f16550e4e00f8b20871b007c1d94379803e2f721b4c01f19450d8e00f8b0086bf007c6244355803e25b21a9c01f19810d4600f83ae869f007c1d8434d803e305a1a4c01f12d10cb600f8c5e85eb007c32c42a9803e3212151c01f19a90a7e00f8bfa852f007c5de4269803e22e2129c01f1971092e00f87be83e3007c65741b9803e1f02095c01f19b503ee00f8b2100724ef2067c5e70bd618cc8a84071803e01c49c4883f127e1ffc70f80cf052e3632067c93f1c92033c129883f02fa531a067c7ff127e20fc47c82971a9d033629c8668811b007c93f8c17165e3122038c83f01921ff41a487e500e2252c0468d1d019a247475b85a70dea2c648a4823f1621033641f80711296023407d87fd0fca095cad68921099a512a046c071129620fc3fe87e50692032497a85c52292023499e800d08aa56b2046c071129620fc3fe834925ea17143f280c90b96156c4928eb70e4a0a4c134800680e301c407d8349053e20fc3fe87e5011a1154006859d122e4bd2046c01f00e203ec0668349107e1ff48e987e5011a22bc09590430eb61eb43d7804b019e0f4c196918907f20ccc2bb90f3013a1952095c01f00e2094c1a4883f0ffa474c3f2808d0aea47ec9b840fb869220fc3fe91d30fca02340648441129a34746bf891d019e3412066c007003e0d2441f87fd00e2474c3f2808d04a622bc0648a7700ea196448b824b07a606e42ba918880e3007c1a6883f0ffa1f941a480c902561eb481080cd15261d6c2ba944b00e224744a69097270e01940358f6926e101c641f87fd0fca03241a480cd15261d6c8a4812b0f5a40843d787970f0203ec1a68071115e03c400792f5241a249c2698a8f1a22006c458927f0d262614154923122ad033641f87fd0fca03241a4812b0f5a408407d88af0f5e01c407882f511620bac58c80cd11223952095c7fd025503ee41f87fd0fca0d2406480fb0f5a04ae3ab89ef208503ee41f87fd0fca0d248108721107e1ff43f29021069a22bc1a487af00960d3c48e894d11622c640f89097270e222c54982a309121d6c07d812b2896177c091434f8f5e20fc3fe87e5115e22b4810807106924bd449f88910a350d36457883f0ffa1f941a480c90b4e03748a495a880e316c441f87fd0fca408403888af003e317c6518539190a06544568cb916b602fc1a5407186921ff441f893f00e24bd21a5c01f0192003c0ca8ccd1eee198a1a4c7fd1b610d1e00f937086871f9c04687e4816b02d4055433d92961cfa054cca50a5202a2192c01f26e20f1c9b54323803e31246018006864307d40744307803e321484f8e38860b1e1400c4225820616fc112430388463e6217fc4ef0cd90be6064800e85e3537c62042ef89c609020e9c28503a50ba6020907285c320ac15a41e383c6245216fc247149248c216bc22d15590b1602590f2857f453c64142b58d92091c7c642ad848e2ab2155c5af0b461cea13ec58508a109a63f28cfb0a9e2cdc035424b8bc62cec2c285770fc9091e4ea86890439056e315815a84830b84563423d9e1e01aa11ac1af085a11ca077c0ef186100fe01f8cce844f3bcc3f587e70cca16a42d641df86320b5207cc5eb1552132c3a994f2813b3dc44f387fd04de1f9404683d280ff061c8da40758ffa1f9c53b87e520424bd2007c24b001e309400f8c9504d209041fd800715c208d2007c01f192a01fc61e807517de003c1bf838117a22ec404e8e7b000d027600f8c9500ea2fbc1008234801f03e464b801f192a09a4645807517de003c31086290c5a319c6298bb1283e2fcc11a400f801e001a044c42308ca11b40c382af077d00ae1c58d4f097a4112007c09d01f2325c03f8c3d003e32541348c8b127601d45f780890846240c5748893044e32344648bf3151e2a6454d802b1ad63a244c48e2b209637547bd905f25ce314c5d881b7001e11dc0ef82df06c1027607c8c9700fe30f400f8c9504d2322c49d807517de022421189030d06001c44a8893191a09f411388c9151e2a6454d8d6b1bbe26245dc8e2b20963dec38792e708e611dc5d883df07c20b7c2cc89a913ea091c04e4227803e32544498c8d044e001c3c0823d21622f42123d05f2b22314a044c01f192a022412342a78c66414a044c0891931009e20e8a91151e2a6c4e68d11131237ec1df83c108e611c415780a1004d0a6e47f83d105323ae214bcd3f0fc9094e41f893f0ffe387c92c83ff1a7e3d42066c83f127e24944458e8704a6173a03fc01f192a01fc06640659286019213fd021111109f61348c8b003e325431480f120be314a004c009096d01fe1208c9312b2007c64a889300fe323208fc6b7023d02260448c9284df46242658d1284db19141c5904084d3324c07c8c9700ea379c5f7426786760cdc100924283133f3c0c44263910e1cac444425192c63c540524121863a0942069cf8f223e034c09042578b9a1eb4442408d853e0a64046800d0a9647b44d142538afe12aa125c07517dd092621e84f4848f224464b424181f2325a11fc9630b8a172c00692892b96112418a94b8847b007c64a87950f16) (ReplayFast.packedGroup 6 0xc042d983790f7622221ccc0ef07b604bc1e0425f807e0d7c07784230a1a23fc1ed80ff0e8a0da40d082ff0732147c09788b30552097c02943998b4e25bc01f835f01de108c07f874506d213ec1548053156a26241cc80c508a10e661ed835f052e2e1c45a808c85ff1484a55800e85bb3f246f794eb0a3d068601f835f0a1a23fc1ed80ff0bd6179c0fc850d001e04bc0d080ef0846243412fcaad046b27341e241f99f9215d4836825f0a3e53cc7b6816f1d2d06be2868a1702bb228414f415186a6094c00f88cb2c5904d63248dd6826722dc1b48353055258b4098c8b504a5024e07f8745080e010c25383690fde04cc09a8093007e1b241af842b121e2ab44ea821d01de1d140a84093826a1d142038043026603bc1b484a7007e03fc3f78093026205463418a1708a104c61a986c912122ab44ea853f0cc5024e09a8043026603bc1b484a7007e1b2407f835f0e8a101c1a987f50fe60d8c3f7815104a63b945578aad15662ad472d89d51d1226240ae86cf012636840fc807f0b72290417981310ccd024e0da81af012507e63c2850b0ecd05761af83630d061a2c47f8a1703f2061c1ed829f13f20d8421681af046a11d41cc81ee82a31d14203813301de0da4253803f01fe0d4c3fa87f30fde05740a88369007e1b2407f82d7121d0576364835f06c61a0c34588ff142e061c1ed8361085a06bc48782ff144504d61b484a7007e1b241a9801f0f9a04d40a8866d06d21b2407f89d51c1d054645a83ec826b0d4c3e684a7007e20cc00f88310e8a101c021813301de0da436480ff06be1fd43f98363025e04d420d842d1b66139c14f82ff13ea054434581b507d205743318a5714b627fc4c48e4505b904d61b4803f0d9203fc3f7890d155a2ad44ea8989026a359450b413586be0d8c14f813505ff0a7c45a83d4826b1b240e4818706c208d4717866282670da4253803f06be12d400184a7007e0d7c21183690d9203fc1b183530fe61fd4099890f155e29f44ea89cd0e8a101c19887ef0fba198c14382890d061a2c17f866d11fe061c251813507760d8429884a90b12353c1968525074d04ce4ea86c9106220cc3e681330d16061c1b081350cd904ce41888330f9a19a409a8133012512d65568d8a89531fcc3fa8187077e0f043e88287051204d42778361096a136425445318e8a1142253c7450662101c3f7893f094e010c6cf8deb042e3872253c745077111b631985e681eb03c4217826d01e90a8e4a58eb683cf49e40f3422d894e2efa008c8ad0021015e1168a64802311445fa8bf908da015c0084221905a273a0eac1ff03bd05f60be82a303d905f60ea81d110260c2202bc007068e203c934401197ca01c45fb82f900222f9c14f8acd01922fc449d800700060d1c49f880f1af646041ef8eb30d0605f475c8e97059e08841848be900ae173c3c487af111623245e18829109a2a4454b800d13aa34cc0c0866b25fa1d9c837813708d111b65fc8347249e001a1efcbf1053e1884314846c80230d1c008845086cf1be41a6836706f100f6322803c86ef02341ef4099813249a21a1c39306ed0ad649582b4849b474c1a14039849a00e2297c65d0d7d005632e80148027197400941538cba054a296c65d0ac114ae32e855e8a4f19742ad45258cba158a0aac65d02a9148e32e8700801f19fc00745218cee003a28fc67b001d053e0a7800e828b0514007451b8aa6003a28bc6a1001d1456352800e8a231aa400741418282003a287c671001d051e0a3800e829b0534007450d8d46003a280c54d001d13f6353800e89f71bec00744f98dd6003a27bc6e7001d13d6372800e89e71a7c00744eb8d36003a26ec699001d13562ab800e89a71bdc00744d18ab2003a266c551001d0f7e1ef959e813302648dd44bd92663e6225cc359066112de54f884a86ef0ddc6cb44ad87be2e0a110c93f044101361b3804c817b24ec05e44ab94720082253c949004100f64ab803c894b190429144978f5e1bf211ac933046903e65f980f8811713e4045400180021b8a24ac9331771124e1fd8ae0892301a4a9141078f42041a247c94f15fd1236319852c84f70e2413d42a38c92283a07dc0fb0545121e96480208347068c0f84417882e0cc2241c6b5214509ae135803e88df43a40104377a5560aa2190cb3f03e1065e0cb8d908193225c06442338cf2003a064cbe707022e8c064846f17d103262418bed0466023c5f8800727be0d1c1908bff0192003c456837716b629244ea821d0d0646045fc432197ce0e045d1893b1efa115c1ae8487116a0ddc5fc919d06f61ebc20d90432c720d6c2618320890f2e5c45a8bf4890722dc22b42338bde023c0788f7d08ae083c119837709062fa43c4801889072f9c1c08ba308df11bc5fc447b8d02003a237c45108cb1194003446d97d611ae53b8be888cb29dc2648649166e207a231c12b112642aa22dc0c7019d02d607580b488b3227414f401f803e403207fc01f01fd085e00f821684cf007c1334457803e2c52027c01f009d114600f9056889b007c2b54195803e06520d0c01f0341112e00f8afa81b3007c06c4449803e2bca21cc01f0dfd10be00f8c10884f007c3d34425803e189a20cc01f22210c2e00f830a880f007caa543fd803e56921fac01f28d90fc600f868e87db007c9a043eb803e34f21f2c01f2a15)) (q (ReplayFast.packedGroup 6 0x7c43f780af1166046c7688458823700945b9879700f222d492e8fcb023610fc21e884704762eb494f8e3f0916221208dc7971f963c1403c848107a6050c5b340af806a008419883ad00c6024c0f8836906a61fbc129801f015e046c154962d155e28141d995351da2149414b8379026213ec1a641318432533a08dc25300421fbc09883790236058653b832c82631a741d9411b8f1a046c5398d3314fa2ac46bb841b00060d1c3ee82812201046e73080b1916e0d32057c253075a0084170836880f3130c3aa403580c6024c0f8803509a6138201ac063012607c40578353006a03bc4708063012607c41b483630fde01e408d80b100b5046e1b483bb124e23fc6c684cb026a3edc19680e18552065429d407986a600d407788e100c6024c0f8836906c61fbc058805b11fe10146c68409099617ac2f1903123be147c03c88830bfa0bd202dc05b155a021a058c92711ed016e36480031056275453e821d206e1f742b882b100b500d6031809303e20d4c01a82530162249c08d40b186d21434364868305ae3b92057c253006b00d419840a18f3a5402031c09306a604c4057806304a6007c1b4835f01fe0fa455a898915663a245568a7d13aa27345578103140a0a5c01081f112061fbc050833f072e02c407784e106aa29dc19680e111fe49642658fb70a760aa2070c32d0a1a48c429e40b1804202c4341821d0a1902c61af8423004203fc0f8890306d20d8c3f788ff11ee0f6c1aa83c1077e29dc14382b1065a02c445b83a0816302c42b785b500b6058436740b1989e187c2b8805a8143008407f835f03e2240c1b483630fde0d341f680b101de3aa41bc8115053e115caed915d2b0207241ee821122663f74050821f08e20efc3e880e111ee0d5453b805b03de0cb42b789f508d20bcc369859a81c31a0c28686c9043902c648183ed069a008407f835f03e20da41b187ef0926138414f845706aa07248998d2300b60de42b28fd524b20a0447f81d51d71018e05782970262008404981f112060d4c3f7802500c6138445a8355207a2dcc3cb92590eaa23fc2618eb911660b241618665094e0f4471f80851e59018e05880250fde018c35a86b706621e5c24b8755009617842ed90f3116a0d42031c35f01de02c414f83dd0846009407f890306d20d8c3f788f711fe0d54759903d0f2e343488d905b02ea0aa40ca83a1116a014c1a68457155e2ab455a870301c2037c50289cd131203448ae83bf07e2018c1448245044904ce196836906c60aa41d090611f6a13ba058c0c501f102be098802101fe024c0f8890306d20d4c3f780fd015e0a7c2498bf324f603bc21283550162094c5b994f2816307c42a1835f084606dcac18d7707c22acc15e8e891c4502be057835f06d206dc098802101fe0d4c481809306c60dd411a80ef02ce0adc15d8f3108360fb409988b5155a2ad400f8a7d0656016c0588169025e000c66983d8865715942988fd4857704c411a80ef06a6024c1af8369036e03fc1b1832b07cd059e1a9809303e204c41af8369036e03f407f8363143628846b58e89026635dc0b3825307ce00941ca8e22826703fc481813307d9059e1ba81b7097a059a11ac35306be0dd41b481b701fe108c1ee830302cf560c15488b304a502be198835f01260d4c0988167053e0dd42b88369036e008407f85d903e20d8c3f783e7046a016c15882b70576287450d80af13aa29f46b58003092a1f74419883109ce297434b86c91b161214486423586be0a7c1ba868306d206dc07e80ff06a6240c0ac81610d1623fc11a925909962dcc2f582532062477cac1851f001e0fb496c85a7116e045a11ac29f01de2dbc21182351439059e2b8802106be240c0f883690fde124c077842324f60d542a182bd02c2059c81742bd86c60f2415e805a87930d7c21181f106c6150c02d8b870562463a098c8e70662024c0f887ef02620a5c1e483b287d335dc7728429072d0f2653b832d120623841a4835f06d204541f4837904a6007c3c68fdf05520f241a683ed06ce3a8a098c3530662024c0f887ef0a6a0ecc2a188e90261150e07e835f011a0df41e383788263240c470834907d2094c1af8369036e03fc09895828a7b22dc15443e9804a060c1f4413186be0da40db890301fe0fb429e871714c635ac77281308a7b240c1f688b7032914d607e8a7707290fa67e58b730f2e14d21f3c3e707d2016a195c7ef0aca15bc2b885690fee008492c88ff0a1a1b2438c904d0cc50aee15d82bd056e25dc195402b83b600aa29dd62d1aba2d6a29ac203021914c6140925907a1016e02d88508a4b145c28a806b040650f414a8a950a1738dc03d44a98f021e5c25444fb870e3da41d584cb0bc629dc26cc8b705e9109630484251ffe0e52269c959066112d61eb936f03c512a67d58252894f02040f1808a877325648d740938e8a0ee404943d589f6134c00643bb91f223dc27e8d8c81271d1420383310086367c04941af833e0552049c745080e010c1a984a7007e0cc43f7835f01fe024c28688ff07b606bc077842304be094c6bb8aad139a0e642f585e703f2003c09783c4873300fc1af80ef084603fc1a982531aee2ab44e683db05fe0b742f183990a3e169c2fe86c50c1200fc211835304a635dc55a898906d20aa406e815110c20cb43248297036e2e1c23a8d5f06fa) (ReplayFast.packedGroup 6 0xd5c1548093006a258c0278353008622c401f80d7014a10140e180452512100420381d1085e1aac3268b7309960cb439f837904a607143c685eb012e4ed428f40a5808600d414f80a50d5a03b2052c29f0086035c3f78035024202940764121a2824c0a06bc03524ba1aac06b40ed913a0082049c03512c61fbc04981b1080d024e01a8a9f009e22c4027802102ba1e043d6879704a61ebc1bc804b01da22dc01f8093065a00d40278443062a127c14b804106a61b144b187ef055210bc3d98e670b660344090814106b503b61a9832d0d8a00d44b1804f0fde0dcc376803f0552024c9ba804301da00342e284f70b5e425c04b92090c123b4c21740ed89f2025c304842f072203b20aec03512c6013c1a987ef116a094c0b0844502ba20a44158263007e0c54151415d809e1fbc01a896302c222d40ae800d062a223c0e1834682c317142d7888482bb0d4c12986c512c6020437a84f90de2141465a803f0552347412b831b06f20cb43c6809726ea10bc4ce80428297258c480802102960574222414b92c62404010814b001a05762e28db7075611620a5c963038a126c0a0c38708b1035e3f783b9009e101c01a83b901ae0d1a090c31505f6222a085c797159d039618a82f71115036644d804281af10ec4b1838707de35cc24c820303f60c541529100817713dc39d40b385820c3c3324093866200d44b1850906a60d8c3f78829003e1e5c5678887110a060418d85cb09ce01ac0ac81c0809f013c003405f8d8a147a027c34d006a0d4c1b187ef0bb2024c196814b009e0d7c19891410042017c19480bb16e61e5c7e5818300f22d9c87381fb06f20d9c03d815901361894133929d0c760aa42179189052e26b406d80ef008202cc20e810a81770d4c02f87ef006a052c0278331228200841af8093065a02ec07783e3088e0d3420e825306f20d9c1fe878d0432280c69b89cd0f9d02ee129835f065a0d34223837906ce1e3410c80bb01b253e4062899d0d56383205dc253069a00fc1f6801f1a6d017e3f78035066245041a3404f8662052c01a805f009e019c0348cf4809f017c3f7814b009e00d45c285e907460d1a02fc7ef0296013c3a48093065a0d3401a86310c8a0aa414b805f0cfa094c4da83790d3a0d1a02fc645052e18c4154896303aa2dcc12989b502420de2027c14b012600d41a987ef09962e1401087f90fee013c0b085df09962e14196805f28860d1a02fc645052e18c415485db0bbe1824265834d06c61d4402f831d06360de4035836d008205640e5817f030e274405d803f02ba26d412940bb82b21d441a680db08ce1c3405d8acf030205040de8fd080bf036c30489631e4e221c4478def0e4a1cdc24e84a107ea092417e835d007e03bc00689c9033a28240d58232809f052c265803512c6024c3f781df009e00fc06b8f21091e017c0068751109a221a06bc96306360c54904806b06e6072c39e405f92c63c8424783f5001a12dc24e89250e5a2c62027c4cb01ae094c4b1832d069a0d4c481801f017606fc1bc878d04323eac53d8d3314162ac43ab81ef042e01ac16a805f0bc2510c0278d230836127424c81cd069d017e4b18211038a073414b836d00be03bc14880e5001a21b47438738842f072c3578211893a1cf420d8df483df258c18d888124123d640e58742837f258c0df87af063a34740248cb505f609e205dc9030996258c3a880bb063a347424b8cb505fa3bf205dc75103d2240c12984cb0986258c1a6835306f21e3410c8fab14f60d0405d8887196a0bf424e8499039607345b3834e81770c0418d824f00d60d7405d804e81af132c26189630f2e3f2c56781c503de1abc90485e1092e2d9c18d92ad0096128406b834e83df2b3c0e2808112c61cf43a18fdb1dea21c418e929f04761dfa0efc0350296132c0eacb8500424a2422c4161a5120d1a0aec7971089052e01a87ef080e45041984093806a1fbc3208093080e07c419886ad0cfa178c2628d4f02b9024e01a817d066100d601a833080cb25442f54035800e05840498035007e052c12981f10fde01940018a77065a22bc05fc2f906d20aa41a580bf246105860a58253006a00fc17c809303e20da43f7800702ce008434481d5055206541b4821d14ae040c918816083ab00d4457803e8393198c8268716816b4b84261863725c246942c0852f20d605c40fd80b482d30cdc19d82010719059e49f9181042e35ea0a5c035115a00fa01ac035000d02be48180af06aa1ebc752814b0d8a0f547728313155a29f40b381690a2213f4479806b03fe0a440ef416991fe003c92c85390ae61f74444828105fa0f620b3c50f029e23fc260925882971ebc7528167028e053c0a58755092e160429041678f5e147c23d851109fa052c2ae898b00d6167418c8a3e80c70de4481834d07da086403140afa4aa23e427e925880c70d341af80ff06ce1a4201ac09303e20da41a987ef00c600d401083ad066202bc077816704a6007c53b81c9065a1e043d7816906f20aa4a2780b08393094c0108a77065a07241bc83470f1a2d9c7b4835d03aa0e1c1a641d588663a8a0e4c69d08b105a61298fdf0f1a22741bc869d053d059e7e5816703f60d1a0b3c79700f22dcc07783ad06d222cc154834716ce439c03d92891ed24bbc8cc835d052e3bc41a640af806a008419880630126)))) (q (q (q (ReplayFast.packedGroup 6 0xdf41bc81cd0202353c03580c7066d04061ae803906be0a5c1be8379039a3ae40808337042a17ac2f383fb0b0603bc0d0926909b104060338101052e04146d38330820b00e41af837d06ca0de2080c039052e0fec07781050202131445881a0820b3584198410187f603bc4a883db00ce0d7401c835f052e0df41bc816d022622d40e68eb902020414458803f0342108c24182a9094a0da40ca805315662ad474489890e3611d42d983010b0e23dc1aa87bb029e2224117822b0b5201ec2a7886083430d7c01f84230342077c15441a1807e0cb401c835f02da044c45a8253020a0bbc07d416d80560a5c1be837929120804afa80c71eae353a089c35f007206840b6837906fa0a5c71d80c5127219241678d4f1d72044a0b6c1a103e20d7c01c835d039a3ae4a0f8211007e22d445b82150552031c252806b072605b410b8355102a0e9c47f8947099a0e6210bc8fb1a7e0fec17f4215866e17ac2628d4e83430684108d2dd0661068601c81a10a7907be280807a83bf22dc01c41d5894e054a0e6c40b2bb906fe00f810e834300fc1af803906ba17bc07d816d07422844217416d864e27c420d842301de0fec1e98337066a05b401688b50e0e007a07dc5ef06be0d7407d80c5052e0df41bc81a11bce0cc20d0c0c50a1a0bd41f5906d05fe003cab08273142d03ee28685ef06ba0cdc2f385eb07f6353c8368583001e148447b819f0e4e0d5413887e5034100e61ae808d1e4603140d892e5007228440e680fb02ae3ae42f5906d03ea06fc1af834d055203bc0f7841d03be00fc0ea89f1260a003a0dfcf23037d07d610a830a83df02340688a1101fe07540ef803e82af102c0ab41dfa5ba105a0dfc1bf064507561ae808d039a06c450892e5018a3c8c0de81bf069a06542c78aad139a03bc86981d187b6353c76586b5025e17ac25f833903e602aa0e6c3fb21a5070601c80c5107a08a4878806f030506fe1b58230837b26941af41b186ce33ac1af41ab8a1a2844a0f835507d649ec2c189fa833b179c2f587270aea14820cbc82102bd058644b801082bf01ac75c85e702f223fa018d3fd1b3a14340af81611b1a243448586c50a4213340188f9a830f12ec3e24161a7fa24346ce86c502c1060e83685ea82c3143447f851f0a424ff40b08707205a13440b680cf279d05869fe9401006322cc018415f8a1a4ff4481835513d623dc47d82d30a42147c69f95cc82bb1354290414f84ea09dc3dd8048828313343f54127849a342206cc14701ae3d4c0a740d789a21f92061c6c50a4102e62bf85d0814b135404ac4f70a41024e67a80c30c49013e0a3800e80872ab401ac0032741008e0118330805f01ec48d865b051e33d2011c04f116e1fbc01a804f005e024c052815d00460254021815f0552094c0be832d0d8a35c4010835306be007c4968ee5155e396c18b80d906f102563f780350126035a011c0a506a61fbc01a804f005e024c0ae8d7100421fe4129835f0046249c4a5803f003e049c1bc8141000e03bc154817d065a138c3c68e17012a060c20d8609085e178c2f38d890996030ca1b80b882830aa41298e2b155e396c18b8140824f0f1c1a340d98f5e2274858829e804702941a987ef006a013c017809302ba35c401087f900460364077812702bf22c401f41278552094c1af801f125a38ac5578e5b113a0a7cafa8379062e057c19640d980460aa46b8802106a6094c458803f073a007c085832d09c6036409386d9229e2abc0818e5b2c7a2b940b08042824f0d4c29081270c8a178c39c85c51bdd049e28f81470a420cb42718043289618340c187810f1a1d741bc81ff03ea01ac280812681b30aa419684e3085e060c0b080d883071d9c70b872f14e6106c53e83d11b8a1482011c2a91ae2094c01188b1007e0e7400f818309c60cb42e682570e7e1ce4282864f2569060e07782a900420d7c1a98095000e05863c082a902fa01e4196878d06f23a9409386d9229e2acc3088609202e10ba093c14f0a3d025607787671c2e29cc699842b085a29f455886df229e226c1b085210a3e010c4ed853902de1f7414581d9029e1404afb8e3680470aa46b8835304a60d7c38683b70822035c021817d078e53e41968379052e10bc271878d0a8601040b082f9012a249441483171cd229e453d86db0dae28ac1a08127050e104c0114095812a065c2e2833c82c30d7c01f839d0846385a06bcd7101ad057e22385cd0f5a439cb3a415d800e00d420387ef2281052e154914f1cba0c5a0a0c10b0659029645a804e812700d44e3804f116a024c0178407007e013c01a8253003e0292085c17d000d03b61c59656814b00841ce803f000e13740be88b7065a0aa48a786d9155e040c55b889d085e09b414f40939162013a017c357008600d401786ad080e013c35786ab07560d1a017c3570086024c01a804f0fde05040178443088a11fc24485c50cfa4eec20385a90436052a017c03506ae010c3f79141009e22dc0528035028207144b1804f005e003418a849901da0e1c14f402f814a1fbc01a84070282071408583570086024c4b1885b009e0214076829f070e4db411b919902be07ec017835a814b013c45b80a482830d5c0218093006a258c02787ef0e7a09443188407014a258c39f85c5088a172c24e83150295048627584f300d5035e44d8020814b) (ReplayFast.packedGroup 6 0xe449c842f11fe07946f3843911922a3c6b581b683a7320c36c94e2836f379c45a8f9b057d02560048039127210bc47f81e51bce10e44648a8f1ad62a4453e88550fde23ec04a81b722a217ac96582ff00f6147c2bc8e47010615720dbc1b70a42003c0cf8df8836f14e445a8f9b28021f549fc409591fe07946f3885511f602548a892cb0a4235048ca88b50836500204ac8ff03ca379c42a88fb002e3c3404a85ad1a160b1c290872704e5025628d8094834310e44648a8f1ad603a60d08c82805703a40158323001200e447f8de703ca28446658439085e23245478d11036d073e70d8c2e836f320c5dd8da51829068636c959a832f23240c2ca8f1ad605b69b381599b3a2b1c63d415191264f12074c02b00ae23fc47d83551b4e031c05c881702d902e617a85e6805700ac04f80b91995030e4648893176a18bc62b40b980124b9c06186310bc62c34063809f009223fc13e9151032e005c16882cd11660ec41258279041e090c231808501021b1405c925e81872c340638da311fd01be1ca8119160e36743648aaf155a2acc20c89bb140a2754744801d112608745da8c57181e0bc461486871c223a9c88f847308ee174c16d8360809f0e540338a8f1ad60ef45838d9d18ee1a32015c00925ce015c1ca803911f623fc1aa802b1b4e205440b906d099e005c459811926ce013c5838067151e35ac91c8d9d0185019e1c788c8809f10c4027812f0d9259cc55689d5000619b202bc20900ce0d52015c5eb0bc6031c31880e8801300e41af806f001200ac1fd80570422353c11488f3020a0a5c24182a907f603bc206840b07b600fc09a84a506d104d621194af00a50416062810480af084402b80ef007e108c1b488b705520cb445a837b04a500ae004802b00af30ac198402b842201bc49c829706be0da40db8009045200fc1aa87ff11fe1a0c28686c9116e0e4c02b4009866200ac356836906be01bc75c840b12720a5c0db83530a1a1a0c96e803f0d9204d4283815105520e4c36a87170392299c53185410a7e040c6b58f03010e0b9c0044151916e01ba09ac369072a015e02b8716805700ac19840df9a9e0fec40c84cb019f0c342f5407f83e64b42015cde700de01fc06289390056416c6a782a9020a0cb419881f106d201bc96e803f116a054203fc331052e0da41af803925ba00fc06f807f07b60fec6a780ef0906108c5c38f91055101fe06f806703e2141c96e803f06d20d7c14b81b706a601bc1b188ff102e369c40a8159018e0cec19b838906f2081c8ec8017019e0aa40ca839300fe03bc8bb84e510ee04d203fd04b155e2ac4559810303d63a242b6871b1d6a01fa09ac5ad07ae46540a3841b0a5a148c693824081bf0d4c96e803f06d20d7c14b81b70072037c1ed83fb1a9e03bc40a8423170e560c50d82531ad62dcc0f88d8b04bd037e06f82f511fe0ed46d340df80ce01bc47f88171b4e031c22d833b066e005c883406f80de0cc2066c4cd05fd026e31885e302ee41b43f288b31bc2261c0e782aa80df026c11487cb069a0d7c01c8c2b25ba1ffc1b4803f07da04d406280df0d06143475c86b711e601bc73f86c906f22abc5568a0513aa033407783fd107a485416183b0819b0a642488ecf025e033491a40df818a0da41a68a1729e623fc82d80ef020a0f6c15481951be606145578aad15662ad406f8a05020627347448989068a3b2c1df847308e207740da82af02660a3209ad2dd07da00fc04d8c2b06d21ffc1a6835f00720a5c09a81a0839b1ffc08e822911e63ae48c983b1005a112a0d0c34d142e53cc47f80ef07b62e1c50e8a1b139a35ac1e08e7f025e1334007414f86be10741b18297215e18c432082a9065a1814501800308be273453e87db09b6074c1e0409b8136084401f409b8662379c1a6835f06d2026c09ac6830a1a39fc36482d681370d7c1a68369026a0aa478e8297013649bc0a788171b4e23c4a0f816d818a46942f59151002e33841039530829f0d4c1af834d06d204d41548761155a27345578103140a3c7414b80c5032a10a4481809b03e20d8c01c8a1729e623fc0778565020a0f6c6e9832d07423b2c1df815120c2077414284ef04bd04d61af834d0852008c1a988b3037d044e5f984c701f2124c0638da329e623fc265830c81370cc4033c80f17e653cc07c88ff00ce01a41998f58807300e445b809a82033b3491a40fd91f603a66d3835481370d7401c809b01d2084c08080fd022611e409a8381064504d64498bb4822f108c4f841138d6a012417a83eb02ee09f4265822b03e609ec13a88b5049621fc93d40e981fa1ad4080806700720d7471d80c50bee24e4973811303e617ac2ba84bf01d202ac553812304ba0d6c45891e108c2055408b8520822703f404d81db06460dfc4498bd4820b131415c41019422379c04d81010702311a080cde7177503f604d803906ba353c49c8337066a031c03581fd042503ee0638da6813700e4458809b01fe038e6f38448813700e41af816d06ba044c06881011c76031449c82cf1a9e3ae482d82a9013628cc1ad88b51162106ca7c813504a600fc1b4837b0659026e08080c5007224e471d82cf1d72416c154840d1a9e17dc07e835f02da044c068833f06520914a0f81f3070a17ac50684bf135e026c05580e30302055417c80fa82030d7c01c835d052e)) (q (ReplayFast.packedGroup 6 0x1a0c0048355039a2c1c4498c9b1966034c6ce402d83be00560898014802f26dc0db4015800a002400a80c51272005c12a91d100ae476401686830a1a025404f88b3077a48dc0a8409fa6ce034c0ac409588364654583402d802a507c0024015800a005400b8057005a3ae404a88b7009d02560168eb90a1a1a0c0028015002e015c00480952bba03f41c980031126326c99782f1039102560288008805b0054002846d005900c68a789090d9231ea016c005002a005c016803100ae002401c84e52722025419b8389116a018408c936711262a3c10a93771e4902562f385eb0a320cec19b838d04b61dfc1344031802e00c2016c005002a005c02b8009007223ec47f80950bce17ac1aa887310ca12ec28c833b0056051c0a281f303c21dfc030936711262a3c6559491276e32a2015c00f1f92147a00bc6ad0c82179a00ac015116e001400b8057002a027c341850d0146002401683bd116600ac069caad13aa224c10e86c9193500b62f0850d0906047c01683b100f61eec278848d0b8614ac25840a380ae077204fc017018e0252030d2371192224c190402b81f6505c64f4017818e001400a848300d618cc3568189002e00ac45b809f001200146c086ad199622cc5838f9b0006224c65589d70fde23fa015c29514da022c00940178d5a4174241806b0c6613d405d802b14da148407983111bdd00560028009007200541c9801700ae028c341850d1d721ad42f085dd2bba011c06980fd00c203dc464878111260c8c29b8c9b265e30a42d9861e81ef0e4c5478a991ad6006c744807f01d21e842998f0280c3002400a800500ae028c341850d002e3ae4aee80fd07261ad42f085dd008e034c01c811f00f603dc464878100c248da07bca91151e2a644ea8d6b1d1203dc07440fd994e31346598bc117c208545cf40f782b21b6456b40e998f608541a140d3a09222d40dc40a3818e005404ac0a3006101fe91c815929ee08e2018c35511f5005e00a8393018e002401c801711921e040288da316cd005e00a839300122a3c54c8d6b1a223a2400b86830a1a00c41598b07042a05640694031802a005c5478d6b0a1a00c42ee86b5000a047c016807b07621eec0308268806303a46654017951e34446b580c70012005c1598b07014600c4665405191260ef45da805118f901866aa81870b8614aa00bc0fd142d0056002800900721ab43208189002a02ec6c0801700c2379c03f844d0171018600280c7094a018400286ad0c82005405d8ccb012a2abc50281ce81770bfc16e85e2802b001435686410312031c00a84a500570a54536808b0b5a455400985c10175005601c80090d5a285c0f286b3000a19040c480c7002a129200bc8930345005600b806903ee0a54536808b0cca004c042855d2a72148409586c51a52332c4648d6f27d100160158bf3000a4b7425c400580563ae4002880d04522fcc35a86b70a1a1ab4004803906aa0054062893902ae1d7c04180f725c241b4b0291d081ef2c1c1d0819681073c4414c84910116032c0a9852702010056002802b002a020c45b802b002a2fcc0278eb881073ae44068bf30d5a0bd42f4906d2716581419d4015800a00ac00a88b70056001400a8eb9101a047403d84a30d5a0e54114835517e614343418009007207344598b0700ce2a3c54c8d6b1a22377c744801d010608446ce80d3a9321c5a041cb07194e2ecc6068c2705b232746ea80d2802b3ae435b82290d5a0d54406811d00f604e40419191072a1f2c5f9850d0d06002401c8129042a005445a80670a062a4425889d50a72198a00ac6ad0a1a148c75c86b704520d5409c81d717e6073407b845d002a069a09ccecd1ea248542aa8293001904a61ca8ca718aa30fc63d8bb319361e3c91686d90daa2a3c00d91cb095d0016015800525ba2fcc0ee412588aa054a002c02b17e61ad435b8eb90a1a1ab4341800900720014062893902ae1d7c09292e1099e04a408c813b037a36a409c413b960e2a3c6b58d9d077904a654a81d5092104963af83a111922a4454789d51ad60494583816c824b124476a812f0836056465382150ccd02ce4868ca6800b00ac3568bf31d720014aee850d016622dc00240b380720e54004875f11922a3c00d8a971a6622d40f88128800b00ac5f98eb9000a1784027400580562fcc75c8005009f0cec0fb81a0800b00e4004802b0d5a14345f98005016622cc02740b3805600e400486ad0a1a2fcc1ca81fd024a012475c8683016600b4103813b00ce55dc54781a51ad604641089673189a27f45e042118d924d9a0fec439199623245478d6b1f5a566a002c02b17e61ad475c80050bc2133c00b81a1867607f422540058072002401586830d5a14345f98005072a068417a80490bd202b41038210800b0e540338a97151e2a64699801b1d1204a410a80050685085636386c9191104a663b81288423224c2564207824a3ae4356811f016600b403d83b10f4609e43be877b04fe12c20d0c1a1199507c644981eb98ae31f49188ca8805700ac0efd02d11fe1ffc0ee41db885e076a015c02b02274b7408981dd86b200220edc8c9151e074e68881ce836f224c1bb40fb8d9248e2061cc2f251a2abc6e880c2817323245478d6b199602560e98c46805700ac45b88ff11f600ac49c8095017203ec1aa40959bce332c01580950012) (ReplayFast.packedGroup 6 0x2ffc5f2842317ea2fc40648be90f12232405e8a8f174635ac8b586c5011e147c290863720b64ed40cd84ff0c0d01b600b8005002a000440783df17e2015c064806d08d62ffc5fa878911922a3c6b5801b1cfe48c482a406d802e001400a8001101e0f7c02b8bf50192013c909846b17fe1e244648a97151e34cc6b593e312162fb445b8b0280af225c02b4067800a1e5c4078079207a2dcc0128001116a496447f8eb9023e028416482c3116612040458e3f01963cb202bc005004a0054407874916e6000400b80c917fe2fa45f883df00ae2f9421180610d9236745578aad140a37444ea8e8d00062f0c336812f116a1e5c4078ea500f22dcc24b8e4300022f945ff8be31f1e034405540618f2e203c03c903d16e6009428688ff22360b3c004816f02be36f441e851f0bf62ae43bf4057800a009400b8001116a496447f8eb90d6e176c2f080a117b20d441624051921a106c14d404f8a1a039c1aa87ff11fe496401cc4cd001e00b606c814d1d9900a66ba8004803b255c35686410039009e1af91bb07b61ab400085f905f20d4c1548011065a0d8c4a0842f052e036c22892551cfa181420e960b0322280c50486d7139a26841e083bf214e04dc14486ca803b173473290ae802f1ab400b8957000235f42284017866200560009316801305e40b7802b0bd500162288001800222c40044001800a00040fa86ad124e08a401c800905f24b748dd816514221ac44fd828307b639f43f7857f0aca04fc1ac814f06a5002600080e303e9001600081f50d5a249c06f8208800300140048d4f0d6a037c1768323000a353c35a8001020a031406f83fb002e38ec00a880b0306581200ac039001200146a786b501be000408292e7002a0e8400b804f151e006c6b5838b07f600740c2841b004e08540148c892096308a014c215158603441ad88b5041e03ec0f58cbd060a318a013cca70846309a00ec001002e0e2c71d8015000a353c35a92e7020a031406f840d07f606ac00e85eb102a07e40158521154e3a4c06e8eb102460d6c12e804a802f00146a786b50002041400492e7002a0e8406f83fb00722c1c00b822906aa009c0c28067119207043af402790161ad42668521001e067c76687e4802f00141fd8b071a9e1ad4000810500124b9c00a83a1018a037c01c8017077a05645578aad020637444e688c90ebe224c1cf8c9b18fa303c6148ac301a2074200bc0051a9e1ad4000810500124b9c00a83a1018a037c2b283fb07b600e40d5801d0bd620540fc802b097e15ec290819f0d8a17ec138801700ce23243c0875f11122eb412c8e04802f2c1c5478d6b01663cec5848c1b004e30d200aca110003001400092dd1a9e1ad406f81dc8003005c0028d4f0002120c35a80df07f60f6c00480390646224c1de8bb5193631f409a8c288003005445b8017072a00540028d4f0d6a037c2b283fb07b6002401c82f502ee076400e804f151e35ac00d80570f9600a461b8c4d175230fc60e8c3b0472056421a91db1b7641840004029951e006c6b58a9113aa0e54014805100c200c4211802d0b2e3c0c6114057951e35ac0368057189901b6547801b1ad607641ca802900a2015c030cc3518c63224653841f0d8e4bac8ed906109be000202bc8b500fd013e45a806680532a3c54d8d6b131201440ac92c108e5007635a804f019a179a00bc005081a102c2528de7003a00a400b4051975e2e9c35c8bc0805b10b4215842306c2308c4f68ad301aa1a12014c00507f6311ca6a8cca803b22dc00a4017800a353c35a80df087200540048039085e23245478d6b002e06cc6654017802e22d4a044015800a353c35a80df00120bb40028d4f0d6a037c004801d005a005400e800507f62c1c6a786b501be0f6c004803900a200a46538c63189a32cc5e0826b0179014600e801504520d540028d4f0d6a10342668521001e067c036401d800a103420584a5000a00546158d4f10161ad406f840d07f6002401c843903b62c344a8809a802f353c35a83fb099a0bfc00b4015800a353c35a80df00120054016801c805301bc191401d8072002400283fb1a9e1ad406f801500a215941ed88b3071e0e540338a991bbe007454d8989151e35ac54889cd160e04640148c63189a02f45e040299216508c014847108e606d4044404f8176179a016c48300a10056002802d1bce0052016c40d0816129200ac00507f62c1c6a786b501be0f6c00480390872005401686310bc615ec66580c328021b1455a873b131206a42398c46805b10e42179410802b22cc0028d4f0d6a037c21c83fb160e002401c842f11922a3c6888015002e02ec17f821712a21c9c2808c150a3e01ec1a293b5041e02040f340178d6a17ac0ce858324f500562178439017100160048017018a03e41768017000a095400a80c501f20cec8ec8649127208a40048039012a00b4356850d1d721adc35a88ef06aa07dc2f48083097636f491b804f01d602ac0d781550c0e064c28e404f81e223245478d6b1a22056471a4017802e22c401c8009005a1ab45f98015002e22d475c95dd00c22a647448a8f1ad62a444ea82290a1a1a0c1aa88b701d203f436c80310cc620a429c90f0802f00b45f98eb9009e005401686ad17e63ae400480ad00ae4b7404888af03a6005a048c0910416453202bc015005a08a45f9850d0d5a))) (q (q (ReplayFast.packedGroup 6 0x17bc386868d1e763754414883701ae1f9c3f28513099a13540c0800d053a0a4c090801100d5039e44880e700c104d60448a47013104a604786c912122abc6e881371191039e00380b31122017c34e80790122039c017817d008a018c0418089013226d404f40e78166224402f869d00f204d404580770122033404786c901ce027c5128e5f1ded039e0598891011604d404786c9019a024402f869d00f21e2c45b80e70252232471e80ca826b224409a8060826f039c09180fc826b224403b805f000e02cc048869d00f21e2c045812b013e28944de8a0b01462a6c31c8a77011204bc0178268825f0334811808e825704bc095812c80c702cc4b1838703863da440f83ab09961aac13085eb0b0e01ec2a3875b088a0ccc24d8499038a018a094c0b3070e3da40f64043808604cc40f81350166132c2618751025104d605984dd0eb617ac1d1807b0b9614048524043816613740e58403018e05fc2f591c1008504ce3a080b2825f02cc0e183871ed2137440f83ab099609842c381ef0bd504b605983871ed2207c1d584cb0a2e29dc1f5402f816618c448d8cf500d20eac200820312c6207c18d8e3705aa55dca21802f07461bb46a485e11ab6320492b412b8166048c1c38f69103e0eac28b84fa825301eca21412381660e6c31b9040814b0ca40594017802e0294006411f8dc210dc486411d84563482080c7ad0c660a9c264905f02f614dc2e48100812b225404a406d925201b208cc0b9158e020a036c08b018624a404180991432027a013c0910112020c06893e2802b009c00a8268804f13740be88b70c62436427a80270232148408e809309fe4ab40368606804f137445b863109ea009a08ec81f02e6479a08cc4dd0c6213d472b8026822720f403741118a2a01aa083c0cd0122034c77280a2817f2b7411e401589ba005c01680a50029000600080be816b000405a4105800208b2080c0010a5d03fe00090dc81fb000424340a9800202a207dc00106490166000805881f3000425540f780024cca079c0010a5103ae0008f3681d3000458540e7800211ba071c001276103860008fe081bf0004a8d40d98002346a06ac00104c9034e000934e81a30004a0240cf80020f3a066c0010799032e000939881930004a2c40c38002528205ec00126d502ee00083ae81730004a2f40b380020d1a058c001075902be000839c815b00048b140ab80022c12051c001198502860008348813f000460c40218002008204dc001189502660008bbe812b000463a4091800232ea047c0011949022e0008cd08113000463040838002321a03fc001082901e60008bde80ef000461940398a2e200401c4067805a0f4c9b7824907aa135423d40658c62137427a885b22de22dc01340338c821e842e6806500ce482416982cd111a211c0e2803280df1f9c0dd888705d60c7a036c11124ad019e4b187a100ca1734807920880a3072c02840658f42190409e94c1008e211c0838ed700c70c54006406180023322016c1471e2600b202fc00100ed01461f9805080631e3404b4001800e00c46cf800080a3092424e403180620cc2027c39b038e030409640438986051201ec115000d00c600383591e464c5a014c3d502ba147c0a6800c804f148428f84ff27e100060008006803b0fb44854017829a13e428f401599ce0032008c1450a3d00161508148800300144938011000237742284011800a000400a80170022009c00a8017000a249c00086ad23761c7c32080990bda13245648cc5081e17340ba8742802f001422483e5007a007200ac005000200540088017004f225c07f40178002005400888af002e04fc44b8026802f22c400ac005089200a41f24005802a005c002803102ce0cc2018c005002e00c402188051bba29dc1aa4043802a00140188025007e0d7c0118353003e010c0778423021d010e0028031002e138423e83548063005401f801706d2000414f835f000a010c4028ddd06aa00c407783dd0846013c6c58aad139a0efc14087eb0fce3a2c43580790eaa132c293404f8002005414f835f006203bc1ee8017000a010c6ee8355100a00fc2868061205a094c75980cf0986013c02888b706f2094c1af842307fa018c029ca03105227349394051900a1ebc24b96391d4a0514b02851f20424a541ea404f807e03bc211832d06d20dec1544031802e00140218ddd06aa201400a803f06d20d7c0338253009e00c445b834d009a0de43d796390eaa07fc2658eb9202500c600b801506d200fc021804f0d9200146ee835500ce094c402832d00020aa41d084e324620904081841b155e00c402895e91e2220a492c83ff1eb208143d78f188087005401f835f00460d4c02180ef084606fc4598015007e0d7c02180ef0846000414f83dd06a6005c1b48005055206540298303155e2ab455982970206273474483c5077e04bc14282890266143401596848087005401f8017000a13841aa8067003e008c1a9825306d20cb4407805f0086021a02fc017000a0054129801f00be0d4c000829f06be02bc1bc878d1af202c202fc35301c20da200ac00102c20c8c44b801480af04bc02f4015800a005440780570002005c0648bff17e22fd41ef806d17ca01946c58aaf1ba223243c4846a80cb01b400b8005002a000440783df00ae143447f83db00de1324032830880df) (ReplayFast.packedGroup 6 0x20c07b8619000e090413680e880cb00cc006805f00fe001a022c033002e001a019c0b31122022c006805f006e00f40328079015e023c01986c9008a02443cb805b00ce02240558795025e204454780ed1ad603a4486406780be016600d8006808b02cc047878b000e006c05a8089010604bc71e92308067003402f8037007a00cc03380450f2e016c0554045801a017c01b803d1122019403c803301121e540978a8f1ad62a5c6998067008a016400340458142022c05780e90192242c4148044816f028401690fb008a089c1ea87e308f5024e05988b50f2e439c0628b732312099a03fc0b30c7a0314970809309963832033c0b30ffa207c1fc8147018247047864059816603b449c851704dd00de059839f006d003e090800e806702cc05088dd00ce1ff402c802d0066011405b81091d99019e05987ad11ea439c8c4806b028e03048e08430802f02cc26e94f8801f02cc016800f002e13341064059816600b41508e33231220040a04011802209a201ec0b3001a54d4003401181660fbc033400d816600341ae8011007a084c046805f04025224afa80d502f201fc165811d00da0164a35406d8a1602ca01ec00d002200f403640118172004400688911162030a05cc007016602e400680bd022a1a7411140b99162004203bc63119e9004602480b9002201dc0064011817200340088891018701e41b7809e8023004403e805e817322d4008406f80f20e0c04c4011801a004403780779122026c1b5809e80df004400680fb00db2244032c09b06fe01e2022c7e50fce01bc26684d519ca4bd2008c00d1122004404c838306e201e407d809e802302cc448800d0022027c1b7810100f1004605980451122004400380b30112023c31488b71272034c944805f0006032c09684cb14920fac4ea8d648077258c03240338f5a3b82006c0b9016600ec448800d019e02bc04580cd00ee020c01980890c32017c06b80df008a01b2019c03b019e02bc0668927001a00cc00340b9915a003201dc00d115a00ea03bc8b3001900ee44880611122022c006805f0076022407080d7013e030c05c80070166224404d8077001a22cc04181190c32045c06d8aaf0132374408a8e8d00f102e6044807d00f2012c3ca80950f2e016c5b980b900d62a3c02788c881c3017c01d80070166003402e879700b62dcc03580c70a2a17ac261802b0012470206fc043000d035e45a800c8077017c01d800c817335ac56388b3010502ae05084ed021900ae0a2802a815302cc1cd8645208102960598d9b074604442f5407d81661e5c87b404f816618240278426808702cc5b992890f2e016c03580c72382010c28a83370bce0e6c45982f480bb1e5c02d883d1c0e3f4c8218ab9152622cc7fe877e80b7439c0594033816600cc03e8f4c801b0034024c89100c1006e05980c50c92414a006c00d112202e400d804900be042c45888af01c1012600d88910172026c048800d007a026402f8059013e03fc0858089115e0634041401b814a224405c809b001a01c40518077012202ac17c80bb011e012403c878b00b6026407980fd01f22a5c5478a99153636b46998d110036377c744898925fa3aa402f80a901120104110923102b601740c7816308423ed41d28198815303f40798099011e02ec28387ad000e39cc04186c71bee3ad40c580a880b722440248079011e02e405d8091001a0be402d80890c523a345478d110036037c91880ad916e020a02dc46500bd01260598891011e02e405d809b0122003401e809901e603f402f82010f5e016c04480490f12291c5478a9b1a22262402c80ff145202b202dc7af0132026c03b82f900b6027c0038e7320a2020a01ec0b3007a017a05cc8910122003405c88b1013e035c04c811f00f2017c0858089136a001c09ac02f0105047e05981018d3a017a06bc0b3008b011400340b981662244048800d011e02e4044805f0d3a01e406b80991162027c4da80e7915e020a06bc0890c521e2417c88b1013e08640038123146a020a05cc0b3011e024417c80110132017c34e8079008e22c404f800702020f2c041405b875202ca02cc3c7016500de97680b280230b8c059400d9122018405988910116039c05c809b00ee0244057805f001a001c01b80890f12004404f805b00f2037c0708219137a013450585ef0d22028c0478059153620a448d8cf5148e080c04c80c501b20cea02dc0b300be039c4488091001a001c0578077011602e401b808900221e246ac811501a20264a28868c802302cc1e3801100f100de003809101561d143d6817d0992023c82180d10146016c087401181661e2c04580af0022291c097826d013100465478d6b116e0462006c0b311220244073805f000e004400687810f121e2c044807902fa39cc46e80ea801b02cc4488011013e001c04580e7017201dc04880af00be003406880a30d1a26f40878aaf00f21fbc6e88115065e04d2006c0b30022001c448808b01ce02e404880af00be18e46ac8a7701be02240708a0514162abc54d800d025d004605980071122022c07380b9013601dc04880af00be0f1c03c878b002203440518e2b1c2e2abc6e888c90c1200dc45b80f6802302cc04883c700f21e2c31c88b714ee020c04480f701ea0dec74684e9011e2a5c547826d157a34cc6b5809905ca047c328400d89ea)) (q (ReplayFast.packedGroup 6 0x641af80af0846007415484e3158e090455783a1085e281408f83fc803b003401f801f00320d7c02f812f06f220a40778011003a18c403480f900ce22dc06c80d6803b003c0068369016a1b245c482968033003402f87fd14ee004401f8253002a005e1548017001a1ff453b832d025e0de40548063052e26d41a64017801a003c15486d9065a0b7c1b44015801a03bc02f88b7005e048c1a68369019a006414b4011800e003400b80110552017c129800b06f2005400e8353004600cc1968317006a29ca019c7ad0992004c019401d80be005c008807f007209a200ac00d00be005c008807f007e20a400f80150041005e003800d007e03bc00e835f084602bc00882a900be094c00b8e2b155e396c013802986a6008c0874027801a1ff40978a7706f20c5c1964017801e003401f80ef003a0d7c21183e300220aa402f82531052007c3fe812f0fce1f9453b83790502133419680a50f1a138c2598021002e137414b842f206a28c451789cd1306015c1e14021814201d200ec00700be01fc008c007001a00fc02f8011004e00a400f8353015e094c0058379116e00741a68aaf1cb600847d54027801a0044057835f007e03bc211802706a6008c0df4027801e003401f801106be03bc21183e3015e017c12987fd025e22dc1bc834d03620ff410c80530d210046003800d00be04341bc803f04a604ac01d8123069a0da406682970432000c00c80ef00220d4c011801f0faa29fc72d8769004312a43c68e7306590066006805f021a0de41b682530432119c01f8433068a1a445038a05003e20d441b8dad155e1ff487f8a7700e60cb44fc878d05d1003e010800d9122018402f800711220064007800d004a002c044879500f1006602f800f001a2244048878b00c201e4005809480270304099400f801e22b4003889100c2224400780e700be003400980450016009c06584cb1122024400788b1013e01e410c8019008e026430e80db136a17d404484d70f5a293a022c891001e01c403040139122004c0304027801a017c00788b100320e3402282f9026e035c0608065004e12d409280a6804f0be41e883d3054a029c0408152802700340078441023a03fc049805f003201c4457894d002657cc08b80bd01d23aec0f18925010a0c5485080dd0e5a014440f8b188027003c4a68071001a110408e80ff05f2017c00c802702d6064c76e881f0026054c09080e5054a01ec074402781261274850831b03c602f40608f58801f001c448805f001e009c024807700c10126448805f001e018400680c30126009400c879716e6016c03588b30182046c05e87530bd217ac35782f4804f22d4007c89100c201bc057889101360244045805f00320034005800f013e0e340248091001a002c03c809f0432006431c81ad14ee03b408281e900da0422007c00f0032224404c806f01360e0405780910116017c01380a3010605f4044862f012e02b2041c8910116006407e808f119235bc0434027801e224402f806f015e026c048808b0032026431c88b714ee020c07b80f5245a1b647d4400f801a017c005889100de026c048808b004e027c00780498146032472e8eea801f00640068049001e03aa013c00d00be01bc05788910136022c00c8099007222dc041922d152e2a3c6998d6b004e05f4083406f9122024404580190132017c00680c300f201bc05880cf00c605f4017809f011226d4041406f91220184448801900be0034061806f00f2024404580b3016e027c10c80b901a2038c09486d9026902e6048800d018601e404f82190126006431c81ad14ee03b408281e900da02f205bc0b31122006402f800d018601bc045843b018e018c40f81291052049c06840b39122006402f800d018601bc045812b00fe012401780c901fa277a03bc019001a1e5c0058b7300b60e34065806b018202e2016c797025e1ff400780a1022500a63fe90fb025e00b400780b700520f5423d8577019501a631880f900ed0116034806701f5002e02287af0166002c40f80c101bd00e6016800f0072028403a80f3089e3b32078c63101f20404036806700ed01fe0958268806700cc2f5400f801e02ac01687df001d012601c802d01964dbc1eb802905320442002c093021610fc00240198032012201bc07f016900ce28b851501be019c0354019801a00cc00c803d000d00664488033003222b4048401980660be444881390106023c36380f100be00dc03c88b1013e1e2c10c801900b2022209cc8af006502ce22380b2824f049c059413782d202ca05ac0b5016503d607a80b2813b0274059412f9ab202ca096c2670165048611f80b2823f09b40594115822a02ca08ed101016504668cc80b2822f4704059410d8d3a02ca085c7b10165042619c80b28203370c05940ff9afe02ca03dc07b016503ee8c580b281f3246c05940f3a3f602ca076ca27016503a676a80b281c354d405940df952a02ca06bc3b10165035694480b281a74bbc05940cba31202ca063d19b016503167b480b281873b4405940c1818e02ca05ec33b016502e619b80b281570fdc059409387de02ca033c203016501960fd80b2808b0804059403d8166252c06294f9253a1ba476a94c308a6247c6ca4033807a003402f8891006601140498094808b02cc02280331122022c02f803d015e0244033808900ca) (q (ReplayFast.packedGroup 5 0xd7c012832d002600fc05786d9000a0d347d08aaf02060c1c94e82968013017c000879700b6003c904800316e601ac00982f9000a002c004812c801f0004456800d001e000c1b4835f007e00141a680111cfe1b2415640118002017c5b9879700b601ac00985150bd6130c005802b0012045a005c0030002017c012802d00b9001645a800080070034000805f16e61e5c02d806b0026009403e804301aa0de402581170232013c456834d007e000c05480692412072c14b82a90bd605fc30784c3028603ba001c00d0002017c012879700262dcc06a88ad007e04641a6805b00d601f4025804f06f2010c06680d3052e000c15482f501b6183c2f389f101de05c4384400391660006003800d00be0044154800300020d7c129817d065a00541a68005052e02344da818d06f210740054005801a00541a6825300220aa4001805f02fa0cb4271800106be001401e811501de42cc1bc400b801603ba00ac8b10009000e006800f00020d7c00282f904a60da405d868900be00441548195048e29245329231065a0164006819506d20a5c1c98e6280030034129805f021a0de4000800511620d3400182a9000e0034054817d052e26d419640038002017c01780068003001c00680050022017c086837904a622c41a6800f001a065415482f906d21a24001821d0002295c1968a05003604c414b4011915e0016003800f001a0054008805f007e094c0058379000a02bc00b801f056a0da40be832d0296003c006805f007e004400b801f056a0da40028015001601a40558067116e035a00bc00d000a02bc00a805f00160de4008803f04a61ff453b832d0f1a005c15486d909c6006400e8829210d007600682a90ffa29dc56e91d32412395c04e842f0836090200cc00d007e1b643fe8a77065a02bc1b48021246220a47cf4017801a094c00a805f00160de43fe800506be004401f8037116e0d340d6838d01da03c40268368800b003c006801500be002c1bc8011007e094c070800506a6007c15a836902fa00bc196802305510016006801100be00fc12987fd14ee005c006801500be002c1bc80e1052e1ff453b832d0082094c3c68011007e00bc45b8369019a0d34364821906da00644148ecd121200145578e3700aa389a00cc7e5024e40841249387018a02fa00ac007001a03bc02f803f04a6007400a835f015e38ac5578a051cb600a40138019055100a6006803f084600a200cc00d06be017c0978379116e0ff200ac00f001a0074008805f007e094c086801500320de41548353056a0da40be80a9065a008e2178030803b0034077801100be00fc129801f0ffa04bc53b8379065a) (ReplayFast.packedGroup 1 0x200341984001800e0004456800d00be00043cb805b001e01a415480090006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  intro h56 h58 h123
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z886,Z3572,Z886,Z886⟩,⟨Z1518,Z4063,Z1518,Z1518⟩,(R u123 Z2206 123)⟩,⟨⟨(R u71 Z311 71),Z2904,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3806,Z1004,Z1004⟩,⟨Z1617,Z4127,Z1617,Z1617⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z533,(R Z3210 u122 122),Z533,Z533⟩,⟨Z1163,Z3933,Z1163,Z1163⟩,Z1796,Z2429⟩,⟨⟨Z686,Z3331,Z686,Z686⟩,⟨Z1394,Z3999,Z1394,Z1394⟩,(R u70 Z1949 70),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2802,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z3618,Z916,Z916⟩,⟨Z1537,Z4079,Z1537,Z1537⟩,Z2235⟩,⟨⟨(R u1 Z379 1),(R u58 (R u57 Z2955 57) 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3873,Z1048,Z1048⟩,⟨Z1639,(R Z4143 u56 56),Z1639,Z1639⟩,Z2360⟩,⟨⟨Z570,(R u123 Z3256 123),Z570,Z570⟩,⟨Z1212,Z3950,Z1212,Z1212⟩,Z1833,Z2464⟩,⟨⟨(R u71 Z729 71),Z3386,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1416,Z4015,Z1416,Z1416⟩,(R u71 Z1993 71),Z2679⟩⟩,⟨⟨⟨Z161,Z2835,Z161,Z161⟩,⟨Z949,Z3689,Z949,Z949⟩,⟨Z1564,Z4095,Z1564,Z1564⟩,Z2260⟩,⟨⟨Z459,(R u58 Z3065 58),Z459,Z459⟩,⟨(R u70 Z1086 70),Z3901,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1725,Z4159,Z1725,Z1725⟩,Z2380⟩,⟨⟨Z610,Z3293,Z610,Z610⟩,⟨Z1330,Z3967,Z1330,Z1330⟩,Z1869,Z2486⟩,⟨⟨Z771,Z3439,Z771,Z771⟩,⟨(R (R Z1451 u25 25) u61 61),Z4031,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2042,Z2695⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3757,Z982,Z982⟩,⟨Z1584,Z4111,Z1584,Z1584⟩,Z2291⟩,⟨⟨Z493,Z3158,Z493,Z493⟩,⟨(R u7 Z1122 7),Z3917,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2401⟩,⟨⟨(R u6 Z642 6),Z3309,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1377,Z3983,Z1377,Z1377⟩,(R Z1903 u69 69),Z2600⟩,⟨⟨(R u65 Z821 65),Z3505,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1484,Z4047,Z1484,Z1484⟩,Z2161,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3578,Z895,Z895⟩,⟨Z1523,Z4067,Z1523,Z1523⟩,Z2223⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z1022,Z3824,Z1022,Z1022⟩,⟨Z1621,Z4131,Z1621,Z1621⟩,Z2332⟩,⟨⟨Z550,(R (R Z3232 u59 59) u61 61),Z550,Z550⟩,⟨(R Z1187 u56 56),Z3937,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1800,Z2433⟩,⟨⟨(R u7 Z697 7),Z3339,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1403,Z4003,Z1403,Z1403⟩,Z1958,Z2655⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3633,Z925,Z925⟩,⟨Z1541,Z4083,Z1541,Z1541⟩,Z2240⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3880,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R (R Z1661 u41 41) u49 49),Z4147,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2365⟩,⟨⟨Z577,Z3265,Z577,Z577⟩,⟨Z1269,Z3955,Z1269,Z1269⟩,Z1841,Z2468⟩,⟨⟨Z739,Z3412,Z739,Z739⟩,⟨Z1420,Z4019,Z1420,Z1420⟩,(R u71 Z2000 71),Z2683⟩⟩,⟨⟨⟨Z189,Z2839,Z189,Z189⟩,⟨Z960,Z3718,Z960,Z960⟩,⟨Z1569,Z4099,Z1569,Z1569⟩,Z2264⟩,⟨⟨Z468,(R Z3077 u59 59),Z468,Z468⟩,⟨(R u70 Z1095 70),Z3905,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1733,(R Z4163 u56 56),Z1733,Z1733⟩,Z2385⟩,⟨⟨Z618,Z3297,Z618,Z618⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z3971 u56 56),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1880,(R u58 Z2561 58)⟩,⟨⟨Z778,Z3446,Z778,Z778⟩,⟨Z1456,Z4035,Z1456,Z1456⟩,Z2049,Z2699⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2889,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3762,Z986,Z986⟩,⟨Z1593,Z4115,Z1593,Z1593⟩,(R Z2300 u61 61)⟩,⟨⟨Z503,(R u58 Z3176 58),Z503,Z503⟩,⟨Z1132,Z3921,Z1132,Z1132⟩,Z1763,Z2411⟩,⟨⟨Z656,Z3313,Z656,Z656⟩,⟨Z1381,Z3987,Z1381,Z1381⟩,(R u6 Z1915 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z845,Z3512,Z845,Z845⟩,⟨Z1493,Z4051,Z1493,Z1493⟩,(R (R Z2167 u105 105) u122 122),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3591,Z900,Z900⟩,⟨Z1529,Z4071,Z1529,Z1529⟩,Z2227⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3859,Z1032,Z1032⟩,⟨Z1628,Z4135,Z1628,Z1628⟩,Z2341⟩,⟨⟨Z554,(R (R Z3237 u59 59) u61 61),Z554,Z554⟩,⟨Z1194,Z3942,Z1194,Z1194⟩,Z1821,Z2444⟩,⟨⟨Z709,Z3373,Z709,Z709⟩,⟨Z1407,(R Z4007 u56 56),Z1407,Z1407⟩,(R u7 Z1968 7),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3653,Z931,Z931⟩,⟨Z1546,Z4087,Z1546,Z1546⟩,Z2250⟩,⟨⟨Z433,(R u123 (R u121 Z3038 121) 123),Z433,Z433⟩,⟨(R u6 Z1067 6),Z3884,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4151,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2369⟩,⟨⟨Z584,Z3271,Z584,Z584⟩,⟨Z1309,Z3959,Z1309,Z1309⟩,Z1848,Z2473⟩,⟨⟨Z751,Z3424,Z751,Z751⟩,⟨Z1425,Z4023,Z1425,Z1425⟩,Z2005,Z2687⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2845,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,Z3724,Z974,Z974⟩,⟨Z1573,Z4103,Z1573,Z1573⟩,Z2268⟩,⟨⟨Z474,(R u123 Z3086 123),Z474,Z474⟩,⟨(R u70 Z1102 70),Z3909,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1743,Z4167,Z1743,Z1743⟩,Z2389⟩,⟨⟨(R Z627 u69 69),Z3301,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,Z3975,Z1356,Z1356⟩,Z1886,Z2583⟩,⟨⟨Z787,Z3470,Z787,Z787⟩,⟨(R (R Z1476 u89 89) u125 125),Z4039,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2060,Z2710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2895,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z3784,Z994,Z994⟩,⟨Z1609,(R Z4119 u56 56),Z1609,Z1609⟩,Z2306⟩,⟨⟨Z510,Z3199,Z510,Z510⟩,⟨(R u71 Z1146 71),Z3925,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2415⟩,⟨⟨(R u70 Z668 70),Z3317,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,Z3991,Z1385,Z1385⟩,(R u6 Z1925 6),(R u123 Z2625 123)⟩,⟨⟨Z872,Z3531,Z872,Z872⟩,⟨Z1509,Z4055,Z1509,Z1509⟩,(R (R Z2191 u41 41) u59 59),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2796,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3613,Z907,Z907⟩,⟨Z1533,Z4075,Z1533,Z1533⟩,Z2231⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R u57 Z2951 57) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3863,Z1039,Z1039⟩,⟨Z1635,Z4139,Z1635,Z1635⟩,Z2356⟩,⟨⟨Z566,Z3246,Z566,Z566⟩,⟨Z1202,Z3946,Z1202,Z1202⟩,Z1827,Z2459⟩,⟨⟨(R u71 Z721 71),Z3380,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1412,Z4011,Z1412,Z1412⟩,(R u7 Z1978 7),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z3661,Z939,Z939⟩,⟨Z1553,Z4091,Z1553,Z1553⟩,Z2254⟩,⟨⟨Z451,(R u123 Z3050 123),Z451,Z451⟩,⟨(R u6 Z1074 6),Z3896,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1720,Z4155,Z1720,Z1720⟩,Z2376⟩,⟨⟨(R Z601 u5 5),Z3280,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3963,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1852,Z2482⟩,⟨⟨Z760,Z3433,Z760,Z760⟩,⟨Z1431,Z4027,Z1431,Z1431⟩,(R Z2034 u56 56),Z2691⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2854,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3739,Z978,Z978⟩,⟨Z1579,Z4107,Z1579,Z1579⟩,Z2274⟩,⟨⟨Z481,Z3096,Z481,Z481⟩,⟨(R u7 Z1113 7),Z3913,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1747,Z2394⟩,⟨⟨Z633,Z3305,Z633,Z633⟩,⟨(R u123 Z1367 123),Z3979,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1895,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z792,Z3489,Z792,Z792⟩,⟨(R (R Z1480 u89 89) u125 125),Z4043,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2117,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2900,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3791,Z1000,Z1000⟩,⟨Z1613,Z4123,Z1613,Z1613⟩,(R Z2324 u105 105)⟩,⟨⟨Z525,(R (R Z3206 u122 122) u125 125),Z525,Z525⟩,⟨(R u71 Z1153 71),Z3929,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2420⟩,⟨⟨(R u70 Z676 70),Z3321,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z3995,Z1390,Z1390⟩,(R u70 Z1941 70),(R u123 Z2637 123)⟩,⟨⟨Z878,Z3550,Z878,Z878⟩,⟨Z1513,(R Z4059 u56 56),Z1513,Z1513⟩,(R (R Z2196 u41 41) u59 59),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z3574,Z889,Z889⟩,⟨Z1519,Z4064,Z1519,Z1519⟩,(R u123 Z2213 123)⟩,⟨⟨(R u71 Z312 71),Z2905,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3810,Z1009,Z1009⟩,⟨Z1618,(R Z4128 u56 56),Z1618,Z1618⟩,Z2329⟩,⟨⟨Z534,Z3211,Z534,Z534⟩,⟨Z1168,Z3934,Z1168,Z1168⟩,Z1797,Z2430⟩,⟨⟨(R u7 Z688 7),Z3333,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4000,Z1395,Z1395⟩,(R u70 Z1950 70),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2803,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z3619,Z919,Z919⟩,⟨Z1538,Z4080,Z1538,Z1538⟩,Z2236⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 (R u57 Z2956 57) 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3874,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1640,Z4144,Z1640,Z1640⟩,Z2361⟩,⟨⟨Z574,Z3257,Z574,Z574⟩,⟨Z1213,Z3952,Z1213,Z1213⟩,Z1836,Z2465⟩,⟨⟨(R u71 Z730 71),Z3388,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1417,Z4016,Z1417,Z1417⟩,(R u71 Z1994 71),Z2680⟩⟩,⟨⟨⟨Z164,Z2836,Z164,Z164⟩,⟨Z950,Z3690,Z950,Z950⟩,⟨Z1565,Z4096,Z1565,Z1565⟩,Z2261⟩,⟨⟨Z460,(R u58 Z3066 58),Z460,Z460⟩,⟨(R u70 Z1089 70),Z3902,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1727,Z4160,Z1727,Z1727⟩,Z2381⟩,⟨⟨Z612,Z3294,Z612,Z612⟩,⟨Z1339,Z3968,Z1339,Z1339⟩,(R Z1874 u5 5),Z2487⟩,⟨⟨Z772,Z3441,Z772,Z772⟩,⟨(R Z1452 u61 61),Z4032,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2043,Z2696⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2886,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z983,Z3758,Z983,Z983⟩,⟨Z1585,Z4112,Z1585,Z1585⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z495,(R u58 Z3169 58),Z495,Z495⟩,⟨(R u7 Z1127 7),Z3918,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2404⟩,⟨⟨(R u6 Z647 6),Z3310,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z3984,Z1378,Z1378⟩,(R Z1904 u69 69),Z2601⟩,⟨⟨(R u65 Z824 65),Z3508,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1485,Z4048,Z1485,Z1485⟩,(R (R Z2164 u105 105) u122 122),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3579,Z896,Z896⟩,⟨Z1525,Z4068,Z1525,Z1525⟩,Z2224⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3830,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1622,Z4132,Z1622,Z1622⟩,Z2333⟩,⟨⟨Z551,(R (R Z3233 u59 59) u61 61),Z551,Z551⟩,⟨Z1190,Z3938,Z1190,Z1190⟩,Z1804,Z2434⟩,⟨⟨(R u7 Z700 7),Z3341,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1404,Z4004,Z1404,Z1404⟩,(R u7 Z1962 7),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z3645,Z926,Z926⟩,⟨Z1543,Z4084,Z1543,Z1543⟩,Z2241⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3029 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z3881,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u65 Z1670 65),Z4148,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2366⟩,⟨⟨Z578,Z3267,Z578,Z578⟩,⟨(R Z1290 u25 25),Z3956,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1842,Z2469⟩,⟨⟨Z745,Z3413,Z745,Z745⟩,⟨Z1421,Z4020,Z1421,Z1421⟩,(R u71 Z2002 71),Z2684⟩⟩,⟨⟨⟨Z190,Z2840,Z190,Z190⟩,⟨Z961,Z3719,Z961,Z961⟩,⟨Z1570,Z4100,Z1570,Z1570⟩,Z2265⟩,⟨⟨Z469,(R u123 Z3083 123),Z469,Z469⟩,⟨(R u70 Z1097 70),Z3906,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1736,(R Z4164 u56 56),Z1736,Z1736⟩,Z2386⟩,⟨⟨Z619,Z3298,Z619,Z619⟩,⟨(R Z1347 u59 59),(R Z3972 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1881,(R Z2564 u49 49)⟩,⟨⟨Z781,Z3458,Z781,Z781⟩,⟨Z1457,Z4036,Z1457,Z1457⟩,Z2051,Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2890,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3763,Z988,Z988⟩,⟨Z1595,Z4116,Z1595,Z1595⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z504,(R u58 Z3177 58),Z504,Z504⟩,⟨(R u71 Z1139 71),Z3922,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,Z2412⟩,⟨⟨(R u70 Z661 70),Z3314,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,Z3988,Z1382,Z1382⟩,(R u6 Z1918 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z858,Z3515,Z858,Z858⟩,⟨Z1494,Z4052,Z1494,Z1494⟩,(R (R Z2168 u105 105) u122 122),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3593,Z902,Z902⟩,⟨Z1530,Z4072,Z1530,Z1530⟩,Z2228⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2948 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3860,Z1034,Z1034⟩,⟨Z1629,(R Z4136 u56 56),Z1629,Z1629⟩,Z2342⟩,⟨⟨Z557,(R u123 Z3242 123),Z557,Z557⟩,⟨Z1196,Z3943,Z1196,Z1196⟩,Z1823,Z2456⟩,⟨⟨(R u71 Z714 71),Z3375,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1409,(R Z4008 u56 56),Z1409,Z1409⟩,(R u7 Z1971 7),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z3656,Z933,Z933⟩,⟨Z1547,Z4088,Z1547,Z1547⟩,Z2251⟩,⟨⟨Z446,(R u123 (R u121 Z3039 121) 123),Z446,Z446⟩,⟨(R u6 Z1069 6),Z3885,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1693,Z4152,Z1693,Z1693⟩,Z2371⟩,⟨⟨Z590,Z3274,Z590,Z590⟩,⟨Z1312,Z3960,Z1312,Z1312⟩,Z1849,Z2476⟩,⟨⟨Z752,Z3425,Z752,Z752⟩,⟨Z1426,Z4024,Z1426,Z1426⟩,Z2011,Z2688⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2846,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z975,Z3733,Z975,Z975⟩,⟨Z1575,Z4104,Z1575,Z1575⟩,Z2269⟩,⟨⟨Z477,(R u123 Z3087 123),Z477,Z477⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,Z2390⟩,⟨⟨(R Z628 u69 69),Z3302,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1358 123),Z3976,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z1889,Z2586⟩,⟨⟨Z789,Z3472,Z789,Z789⟩,⟨(R (R Z1477 u89 89) u125 125),Z4040,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2061,Z2716⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2896,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3786,Z995,Z995⟩,⟨Z1610,Z4120,Z1610,Z1610⟩,Z2311⟩,⟨⟨Z521,Z3200,Z521,Z521⟩,⟨(R u71 Z1148 71),Z3926,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2416⟩,⟨⟨(R u70 Z670 70),Z3318,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,Z3992,Z1386,Z1386⟩,(R u70 Z1935 70),(R u123 Z2628 123)⟩,⟨⟨Z873,Z3543,Z873,Z873⟩,⟨Z1510,Z4056,Z1510,Z1510⟩,(R (R Z2193 u41 41) u59 59),Z2759⟩⟩⟩,⟨⟨⟨⟨Z35,Z2797,Z35,Z35⟩,⟨Z909,Z3614,Z909,Z909⟩,⟨Z1534,Z4076,Z1534,Z1534⟩,Z2232⟩,⟨⟨Z368,(R u58 (R u57 Z2952 57) 58),Z368,Z368⟩,⟨Z1041,Z3864,Z1041,Z1041⟩,⟨Z1636,Z4140,Z1636,Z1636⟩,Z2357⟩,⟨⟨Z567,Z3247,Z567,Z567⟩,⟨Z1204,Z3947,Z1204,Z1204⟩,Z1828,Z2460⟩,⟨⟨(R u71 Z723 71),Z3382,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1413,Z4012,Z1413,Z1413⟩,Z1979,Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2830 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3663,Z945,Z945⟩,⟨Z1561,Z4092,Z1561,Z1561⟩,Z2255⟩,⟨⟨Z453,Z3052,Z453,Z453⟩,⟨(R u6 Z1076 6),Z3897,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1721,Z4156,Z1721,Z1721⟩,Z2377⟩,⟨⟨(R Z602 u5 5),Z3283,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3964,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1860,Z2483⟩,⟨⟨Z761,Z3434,Z761,Z761⟩,⟨Z1436,(R Z4028 u56 56),Z1436,Z1436⟩,(R Z2035 u56 56),Z2692⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2855,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3741,Z979,Z979⟩,⟨Z1581,Z4108,Z1581,Z1581⟩,Z2275⟩,⟨⟨Z484,Z3097,Z484,Z484⟩,⟨(R u7 Z1116 7),Z3914,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2395⟩,⟨⟨(R u6 Z635 6),Z3306,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1369 u89 89),Z3980,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z1900 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3498,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,(R Z4044 u56 56),Z1481,Z1481⟩,Z2154,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2901,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3792,Z1001,Z1001⟩,⟨Z1614,Z4124,Z1614,Z1614⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z526,(R (R Z3207 u122 122) u125 125),Z526,Z526⟩,⟨(R u71 Z1155 71),Z3930,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2421⟩,⟨⟨(R u70 Z677 70),Z3322,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z3996,Z1391,Z1391⟩,(R u70 Z1944 70),(R u123 Z2638 123)⟩,⟨⟨Z880,Z3563,Z880,Z880⟩,⟨Z1514,Z4060,Z1514,Z1514⟩,Z2201,(R Z2779 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3575,Z892,Z892⟩,⟨Z1520,Z4065,Z1520,Z1520⟩,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z313 71),Z2906,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3817,Z1013,Z1013⟩,⟨Z1619,Z4129,Z1619,Z1619⟩,Z2330⟩,⟨⟨Z537,Z3221,Z537,Z537⟩,⟨Z1174,Z3935,Z1174,Z1174⟩,Z1798,Z2431⟩,⟨⟨(R u7 Z694 7),Z3335,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1399,Z4001,Z1399,Z1399⟩,(R u70 Z1951 70),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2804,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z3620,Z921,Z921⟩,⟨Z1539,Z4081,Z1539,Z1539⟩,Z2237⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3875,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u1 Z1647 1),Z4145,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2362⟩,⟨⟨Z575,(R Z3261 u125 125),Z575,Z575⟩,⟨Z1214,Z3953,Z1214,Z1214⟩,Z1837,Z2466⟩,⟨⟨(R u71 Z732 71),Z3390,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,Z4017,Z1418,Z1418⟩,(R u71 Z1997 71),Z2681⟩⟩,⟨⟨⟨Z187,Z2837,Z187,Z187⟩,⟨Z951,Z3696,Z951,Z951⟩,⟨Z1566,Z4097,Z1566,Z1566⟩,Z2262⟩,⟨⟨Z463,(R u58 Z3067 58),Z463,Z463⟩,⟨(R u70 Z1091 70),Z3903,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1730,Z4161,Z1730,Z1730⟩,Z2382⟩,⟨⟨Z613,Z3295,Z613,Z613⟩,⟨(R (R Z1344 u25 25) u59 59),Z3969,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨Z775,Z3443,Z775,Z775⟩,⟨(R (R Z1453 u25 25) u61 61),Z4033,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2045,Z2697⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2887,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3759,Z984,Z984⟩,⟨Z1586,Z4113,Z1586,Z1586⟩,(R Z2298 u41 41)⟩,⟨⟨Z500,(R u58 Z3171 58),Z500,Z500⟩,⟨(R u7 Z1129 7),Z3919,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1757,Z2409⟩,⟨⟨(R u6 Z650 6),Z3311,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z3985,Z1379,Z1379⟩,Z1905,Z2613⟩,⟨⟨(R u65 Z830 65),Z3509,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4049,Z1488,Z1488⟩,(R Z2165 u105 105),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2788,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3581,Z897,Z897⟩,⟨Z1526,Z4069,Z1526,Z1526⟩,Z2225⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1626,Z4133,Z1626,Z1626⟩,Z2335⟩,⟨⟨Z552,(R (R Z3234 u59 59) u61 61),Z552,Z552⟩,⟨Z1191,Z3940,Z1191,Z1191⟩,Z1805,Z2435⟩,⟨⟨(R u7 Z703 7),Z3351,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,Z4005,Z1405,Z1405⟩,(R u7 Z1965 7),Z2657⟩⟩,⟨⟨⟨Z88,Z2818,Z88,Z88⟩,⟨Z928,Z3651,Z928,Z928⟩,⟨Z1544,Z4085,Z1544,Z1544⟩,Z2242⟩,⟨⟨Z421,(R u123 (R u121 Z3036 121) 123),Z421,Z421⟩,⟨Z1057,Z3882,Z1057,Z1057⟩,⟨(R u65 Z1673 65),(R Z4149 u56 56),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2367⟩,⟨⟨Z579,Z3268,Z579,Z579⟩,⟨Z1306,Z3957,Z1306,Z1306⟩,Z1846,Z2470⟩,⟨⟨Z746,Z3415,Z746,Z746⟩,⟨Z1422,Z4021,Z1422,Z1422⟩,(R u71 Z2003 71),Z2685⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2841,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3721,Z972,Z972⟩,⟨Z1571,Z4101,Z1571,Z1571⟩,Z2266⟩,⟨⟨Z471,(R u123 Z3084 123),Z471,Z471⟩,⟨(R u70 Z1099 70),Z3907,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1741,Z4165,Z1741,Z1741⟩,Z2387⟩,⟨⟨Z622,Z3299,Z622,Z622⟩,⟨(R (R Z1348 u25 25) u59 59),Z3973,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1883,Z2579⟩,⟨⟨Z784,Z3462,Z784,Z784⟩,⟨Z1462,Z4037,Z1462,Z1462⟩,Z2054,Z2703⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2891,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z3776,Z989,Z989⟩,⟨Z1601,Z4117,Z1601,Z1601⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z506,(R Z3182 u61 61),Z506,Z506⟩,⟨(R u71 Z1142 71),Z3923,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2413⟩,⟨⟨(R u70 Z664 70),Z3315,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,Z3989,Z1383,Z1383⟩,(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨Z860,Z3519,Z860,Z860⟩,⟨Z1506,Z4053,Z1506,Z1506⟩,(R Z2169 u122 122),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3596,Z903,Z903⟩,⟨Z1531,(R Z4073 u56 56),Z1531,Z1531⟩,Z2229⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2949 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3861,Z1035,Z1035⟩,⟨Z1633,Z4137,Z1633,Z1633⟩,Z2343⟩,⟨⟨Z563,(R u123 Z3243 123),Z563,Z563⟩,⟨Z1198,Z3944,Z1198,Z1198⟩,Z1824,Z2457⟩,⟨⟨(R u71 Z717 71),Z3376,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4009,Z1410,Z1410⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3658,Z935,Z935⟩,⟨Z1549,Z4089,Z1549,Z1549⟩,Z2252⟩,⟨⟨Z448,(R u123 (R u121 Z3040 121) 123),Z448,Z448⟩,⟨(R u6 Z1071 6),Z3886,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1696,Z4153,Z1696,Z1696⟩,Z2372⟩,⟨⟨Z596,Z3276,Z596,Z596⟩,⟨(R (R Z1317 u89 89) u122 122),Z3961,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1850,Z2478⟩,⟨⟨Z755,Z3427,Z755,Z755⟩,⟨Z1427,Z4025,Z1427,Z1427⟩,Z2016,Z2689⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2847,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z976,Z3735,Z976,Z976⟩,⟨Z1576,Z4105,Z1576,Z1576⟩,Z2270⟩,⟨⟨Z478,(R u123 Z3088 123),Z478,Z478⟩,⟨Z1105,Z3911,Z1105,Z1105⟩,Z1745,Z2392⟩,⟨⟨(R Z630 u69 69),Z3303,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z3977,Z1365,Z1365⟩,Z1890,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z790,Z3477,Z790,Z790⟩,⟨(R Z1478 u125 125),Z4041,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2062,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2897,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3787,Z998,Z998⟩,⟨Z1611,Z4121,Z1611,Z1611⟩,Z2317⟩,⟨⟨Z522,Z3204,Z522,Z522⟩,⟨(R u71 Z1150 71),Z3927,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2418⟩,⟨⟨(R u70 Z673 70),Z3319,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,Z3993,Z1387,Z1387⟩,(R u70 Z1938 70),(R u123 Z2629 123)⟩,⟨⟨Z875,Z3545,Z875,Z875⟩,⟨Z1511,Z4057,Z1511,Z1511⟩,(R (R Z2194 u41 41) u59 59),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2800,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,Z3615,Z911,Z911⟩,⟨Z1535,Z4077,Z1535,Z1535⟩,Z2233⟩,⟨⟨(R u1 Z370 1),(R u58 (R u57 Z2953 57) 58),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3866,Z1043,Z1043⟩,⟨Z1637,Z4141,Z1637,Z1637⟩,Z2358⟩,⟨⟨Z568,(R u123 Z3254 123),Z568,Z568⟩,⟨Z1207,Z3948,Z1207,Z1207⟩,Z1829,Z2461⟩,⟨⟨(R u71 Z726 71),Z3384,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1414,Z4013,Z1414,Z1414⟩,(R u71 Z1988 71),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3670,Z947,Z947⟩,⟨Z1562,Z4093,Z1562,Z1562⟩,Z2256⟩,⟨⟨Z454,(R u58 Z3063 58),Z454,Z454⟩,⟨(R u6 Z1077 6),Z3899,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1722,Z4157,Z1722,Z1722⟩,Z2378⟩,⟨⟨Z607,Z3291,Z607,Z607⟩,⟨(R Z1321 u122 122),Z3965,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1863,Z2484⟩,⟨⟨Z763,Z3436,Z763,Z763⟩,⟨Z1442,Z4029,Z1442,Z1442⟩,Z2038,Z2693⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2856,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3742,Z980,Z980⟩,⟨Z1582,(R Z4109 u56 56),Z1582,Z1582⟩,Z2276⟩,⟨⟨Z487,Z3098,Z487,Z487⟩,⟨(R u7 Z1118 7),Z3915,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2398⟩,⟨⟨(R u6 Z638 6),Z3307,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z3981,Z1375,Z1375⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3500,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4045,Z1482,Z1482⟩,Z2156,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2902,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3803,Z1002,Z1002⟩,⟨Z1615,Z4125,Z1615,Z1615⟩,(R Z2326 u125 125)⟩,⟨⟨Z527,(R Z3208 u125 125),Z527,Z527⟩,⟨(R u71 Z1156 71),(R Z3931 u56 56),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1794,Z2422⟩,⟨⟨(R u70 Z679 70),Z3324,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,Z3997,Z1392,Z1392⟩,(R u70 Z1946 70),(R u123 Z2640 123)⟩,⟨⟨Z882,Z3564,Z882,Z882⟩,⟨Z1516,Z4061,Z1516,Z1516⟩,(R u123 Z2202 123),Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3577,Z894,Z894⟩,⟨Z1522,Z4066,Z1522,Z1522⟩,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3823,Z1019,Z1019⟩,⟨Z1620,Z4130,Z1620,Z1620⟩,Z2331⟩,⟨⟨Z549,Z3231,Z549,Z549⟩,⟨(R Z1186 u56 56),Z3936,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1799,Z2432⟩,⟨⟨(R u7 Z695 7),Z3337,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1402,Z4002,Z1402,Z1402⟩,Z1952,Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z3625,Z924,Z924⟩,⟨Z1540,Z4082,Z1540,Z1540⟩,Z2239⟩,⟨⟨(R u65 Z399 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3876,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u1 Z1653 1),Z4146,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2363⟩,⟨⟨Z576,Z3264,Z576,Z576⟩,⟨Z1215,Z3954,Z1215,Z1215⟩,Z1839,Z2467⟩,⟨⟨Z735,Z3403,Z735,Z735⟩,⟨Z1419,Z4018,Z1419,Z1419⟩,(R u71 Z1999 71),Z2682⟩⟩,⟨⟨⟨Z188,Z2838,Z188,Z188⟩,⟨Z958,Z3716,Z958,Z958⟩,⟨Z1567,(R Z4098 u56 56),Z1567,Z1567⟩,Z2263⟩,⟨⟨Z466,(R u58 Z3068 58),Z466,Z466⟩,⟨(R u70 Z1093 70),Z3904,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1731,(R Z4162 u56 56),Z1731,Z1731⟩,Z2383⟩,⟨⟨Z616,Z3296,Z616,Z616⟩,⟨(R (R Z1345 u25 25) u59 59),Z3970,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1879,(R u58 Z2552 58)⟩,⟨⟨Z777,Z3445,Z777,Z777⟩,⟨(R (R Z1454 u25 25) u61 61),Z4034,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2048,Z2698⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2888,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z3760,Z985,Z985⟩,⟨Z1587,Z4114,Z1587,Z1587⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z501,(R u58 Z3175 58),Z501,Z501⟩,⟨(R u7 Z1130 7),Z3920,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2410⟩,⟨⟨(R u6 Z653 6),Z3312,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z3986,Z1380,Z1380⟩,(R u6 Z1909 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3510,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1492,Z4050,Z1492,Z1492⟩,(R (R Z2166 u105 105) u122 122),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2790,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3589,Z898,Z898⟩,⟨Z1528,Z4070,Z1528,Z1528⟩,Z2226⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3858,Z1031,Z1031⟩,⟨Z1627,Z4134,Z1627,Z1627⟩,Z2340⟩,⟨⟨Z553,(R Z3236 u59 59),Z553,Z553⟩,⟨Z1193,Z3941,Z1193,Z1193⟩,Z1820,Z2439⟩,⟨⟨(R u7 Z704 7),Z3372,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4006,Z1406,Z1406⟩,(R u7 Z1967 7),Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2819,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3652,Z929,Z929⟩,⟨Z1545,(R Z4086 u56 56),Z1545,Z1545⟩,Z2243⟩,⟨⟨Z424,(R u123 (R u121 Z3037 121) 123),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3883,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u65 Z1679 65),Z4150,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2368⟩,⟨⟨Z580,Z3270,Z580,Z580⟩,⟨Z1307,Z3958,Z1307,Z1307⟩,Z1847,Z2472⟩,⟨⟨Z749,Z3422,Z749,Z749⟩,⟨Z1423,Z4022,Z1423,Z1423⟩,(R u71 Z2004 71),Z2686⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2844,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3722,Z973,Z973⟩,⟨Z1572,Z4102,Z1572,Z1572⟩,Z2267⟩,⟨⟨Z472,(R u123 Z3085 123),Z472,Z472⟩,⟨(R u70 Z1100 70),Z3908,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1742,Z4166,Z1742,Z1742⟩,Z2388⟩,⟨⟨Z625,Z3300,Z625,Z625⟩,⟨(R u123 Z1355 123),Z3974,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1884,Z2580⟩,⟨⟨Z786,Z3469,Z786,Z786⟩,⟨Z1468,Z4038,Z1468,Z1468⟩,Z2059,Z2704⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2892,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z3778,Z991,Z991⟩,⟨Z1607,Z4118,Z1607,Z1607⟩,Z2304⟩,⟨⟨Z507,Z3198,Z507,Z507⟩,⟨(R u71 Z1144 71),Z3924,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2414⟩,⟨⟨(R u70 Z667 70),Z3316,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,Z3990,Z1384,Z1384⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z870,Z3522,Z870,Z870⟩,⟨Z1508,Z4054,Z1508,Z1508⟩,Z2170,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3602,Z905,Z905⟩,⟨Z1532,Z4074,Z1532,Z1532⟩,Z2230⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2950 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3862,Z1037,Z1037⟩,⟨Z1634,Z4138,Z1634,Z1634⟩,Z2354⟩,⟨⟨Z565,(R u123 Z3244 123),Z565,Z565⟩,⟨Z1200,Z3945,Z1200,Z1200⟩,Z1825,Z2458⟩,⟨⟨(R u71 Z720 71),Z3378,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1411,Z4010,Z1411,Z1411⟩,(R u7 Z1977 7),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3660,Z937,Z937⟩,⟨Z1550,Z4090,Z1550,Z1550⟩,Z2253⟩,⟨⟨Z450,(R u123 (R u121 Z3041 121) 123),Z450,Z450⟩,⟨(R u6 Z1073 6),Z3895,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1718,(R Z4154 u56 56),Z1718,Z1718⟩,Z2374⟩,⟨⟨Z599,Z3277,Z599,Z599⟩,⟨(R (R Z1318 u89 89) u122 122),Z3962,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1851,Z2479⟩,⟨⟨Z758,Z3432,Z758,Z758⟩,⟨Z1428,Z4026,Z1428,Z1428⟩,Z2022,Z2690⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2853,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3737,Z977,Z977⟩,⟨Z1578,Z4106,Z1578,Z1578⟩,Z2271⟩,⟨⟨Z480,Z3095,Z480,Z480⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,Z1746,Z2393⟩,⟨⟨(R Z631 u69 69),Z3304,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u123 Z1366 123),Z3978,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1892,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z791,Z3479,Z791,Z791⟩,⟨(R (R Z1479 u89 89) u125 125),Z4042,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2063,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2899,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3789,Z999,Z999⟩,⟨Z1612,Z4122,Z1612,Z1612⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z524,(R (R Z3205 u122 122) u125 125),Z524,Z524⟩,⟨(R u71 Z1152 71),Z3928,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2419⟩,⟨⟨(R u70 Z674 70),Z3320,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1388,Z3994,Z1388,Z1388⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨Z876,Z3546,Z876,Z876⟩,⟨Z1512,Z4058,Z1512,Z1512⟩,(R Z2195 u59 59),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2801,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z3616,Z913,Z913⟩,⟨Z1536,Z4078,Z1536,Z1536⟩,Z2234⟩,⟨⟨(R u1 Z373 1),(R u58 (R u57 Z2954 57) 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3868,Z1045,Z1045⟩,⟨Z1638,Z4142,Z1638,Z1638⟩,Z2359⟩,⟨⟨Z569,(R u123 Z3255 123),Z569,Z569⟩,⟨Z1210,Z3949,Z1210,Z1210⟩,Z1831,Z2463⟩,⟨⟨(R u71 Z727 71),Z3385,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4014,Z1415,Z1415⟩,(R u71 Z1991 71),Z2678⟩⟩,⟨⟨⟨Z141,Z2834,Z141,Z141⟩,⟨Z948,Z3686,Z948,Z948⟩,⟨Z1563,Z4094,Z1563,Z1563⟩,Z2257⟩,⟨⟨Z457,(R u58 Z3064 58),Z457,Z457⟩,⟨Z1079,Z3900,Z1079,Z1079⟩,⟨Z1724,(R Z4158 u56 56),Z1724,Z1724⟩,Z2379⟩,⟨⟨Z609,Z3292,Z609,Z609⟩,⟨Z1322,Z3966,Z1322,Z1322⟩,Z1866,Z2485⟩,⟨⟨Z769,Z3437,Z769,Z769⟩,⟨(R (R Z1450 u25 25) u61 61),Z4030,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2040,Z2694⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2857,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3756,Z981,Z981⟩,⟨Z1583,Z4110,Z1583,Z1583⟩,Z2285⟩,⟨⟨Z490,(R Z3104 u122 122),Z490,Z490⟩,⟨(R u7 Z1120 7),Z3916,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2399⟩,⟨⟨(R u6 Z641 6),Z3308,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z3982,Z1376,Z1376⟩,(R Z1902 u69 69),Z2594⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3501,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1483,Z4046,Z1483,Z1483⟩,Z2158,Z2730⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2903,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3805,Z1003,Z1003⟩,⟨Z1616,Z4126,Z1616,Z1616⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z532,(R (R Z3209 u122 122) u125 125),Z532,Z532⟩,⟨Z1158,(R Z3932 u56 56),Z1158,Z1158⟩,Z1795,Z2424⟩,⟨⟨Z682,Z3328,Z682,Z682⟩,⟨Z1393,Z3998,Z1393,Z1393⟩,(R u70 Z1947 70),(R Z2643 u113 113)⟩,⟨⟨Z884,Z3566,Z884,Z884⟩,⟨Z1517,Z4062,Z1517,Z1517⟩,Z2203,Z2781⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
