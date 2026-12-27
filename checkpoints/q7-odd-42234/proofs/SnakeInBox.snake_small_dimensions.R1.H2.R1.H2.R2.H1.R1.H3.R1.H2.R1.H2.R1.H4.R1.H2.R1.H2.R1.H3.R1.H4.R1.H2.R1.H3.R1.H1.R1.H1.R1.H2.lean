import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3277149) (lf 548883) (lf 548883)) (lf 128654404575394) (lf 128107132035271) (lf 107598382910851810972958756)) (node (node (lf 46732801155093) (lf 1917061) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813353) (lf 941365585509941392) (lf 1056877)) (node (node (lf 1270064576834273307) (lf 117659824472116) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723570810925) (lf 119311441764553) (lf 140754468700348)) (node (node (lf 3422855203) (lf 123159664394326) (lf 3422855203) (lf 3422855203)) (lf 9445602264933595480224) (lf 139103322218701) (lf 3326235))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (lf 15906349229) (lf 120410416455883) (lf 1908841)) (node (node (lf 7822230220957885309060) (lf 15033491552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524816023593) (lf 51133264076821) (lf 8121131093)) (node (node (lf 4093878299) (lf 125356540198966) (lf 4093878299) (lf 4093878299)) (lf 106115557138589) (lf 9150593986187843141784) (lf 8658034753)) (node (node (lf 88255274378863047984037892) (lf 15705309280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412128323) (lf 123710025195679) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 33538661834773) (lf 6241787981) (lf 128108474212521)) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614182553) (lf 120960574849172) (lf 1892535)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (lf 140200686117047) (lf 120960977551514) (lf 3219847)) (node (node (lf 127005875314855) (lf 138555109113976) (lf 127005875314855) (lf 127005875314855)) (lf 125907840344261) (lf 53332690051153) (lf 3522881))) (node (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 14027448523) (lf 8389501005)) (node (node (lf 119307817394327) (lf 109962437656616) (lf 119307817394327) (lf 119307817394327)) (lf 855787295844155546) (lf 66526963769431) (lf 1702428837122097210)) (node (node (lf 53330676293661) (lf 125357748158536) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421873) (lf 68725987057693) (lf 3244301)) (node (lf 128105521160357) (lf 127008023060679) (lf 8302034753247350751392) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 128107668906181) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 16912523388) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 5839167571) (lf 958563)) (node (node (lf 102814874558611) (lf 15436513332) (lf 102814874558611) (lf 102814874558611)) (lf 95509714816837451367415836) (lf 123709622509721) (lf 17249067199)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 9298167940976811344076) (lf 3359011))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (lf 105564995944592) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 102762974726248130400632852) (lf 8389566517)) (node (node (lf 6241394717) (lf 138550679928886) (lf 6241394717) (lf 6241394717)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 141304359002305)) (node (node (lf 99517413499043) (lf 15436906596) (lf 99517413499043) (lf 99517413499043)) (lf 55531042054213) (lf 140202833862815) (lf 3522871))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 93089501971846011145191444) (lf 7315628109) (lf 1117020816129196200)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 9150449853405433495704) (lf 12617996333166656897094) (lf 13872528070710125199448)) (node (node (lf 10805829783) (lf 117660629778496) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 53332555817037) (lf 3326211)) (node (lf 1035927981061849222) (lf 8412634141899923931268) (lf 106390194929471084095537232) (lf 3227973))) (node (node (node (lf 1812127763) (lf 14227767301) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828630) (lf 14966972615) (lf 139104127639781)) (node (node (lf 119309428007061) (lf 123156577386536) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026805) (lf 66526426882073) (lf 68727732019261)) (node (node (lf 106113677910173) (lf 138551887888456) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744825) (lf 123709890978005) (lf 3522835)) (node (lf 128105521160329) (lf 8486466154191170060422) (lf 9445746396616225063072) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 7969930299079227113608) (lf 129757943210148)) (node (node (lf 117110136283283) (lf 11275395112) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136281) (lf 6107619411) (lf 1007699)) (node (node (lf 120407194820755) (lf 17047126068) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 136903762026697) (lf 2105473)) (node (node (lf 29139809902627) (lf 125358956118106) (lf 29139809902627) (lf 29139809902627)) (lf 6644359235) (lf 9298154428528259072156) (lf 3408169))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (lf 3557187619) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 87421443301523) (lf 12080783412) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719513) (lf 121510599237829) (lf 2089209)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 9298023808194401697948) (lf 122610379350219) (lf 1157564759124410592)) (node (node (lf 125905692598437) (lf 17047519332) (lf 125905692598437) (lf 125905692598437)) (lf 97926681115943859833552900) (lf 140202699612367) (lf 3506491))) (node (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (lf 93091568025196665124454420) (lf 15906480331) (lf 15839617194)) (node (node (lf 84628054252200188107210772) (lf 15704719384) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11585104750433446281242) (lf 14564384919) (lf 13872528070709319761976)) (node (node (lf 12819095707) (lf 15436611648) (lf 12819095707) (lf 12819095707)) (lf 1144019871287656606) (lf 68725718605909) (lf 3514795)) (node (lf 10920940896786378424328) (lf 1630279) (lf 141302345490649) (lf 3342663))) (node (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 5436448841) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 66526426865737) (lf 114852675792889672658288700)) (node (node (lf 106113677893785) (lf 123159530176596) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728441) (lf 121510733455565) (lf 3277077)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 1876069) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 8560262142083443753096) (lf 15638257863)) (node (node (lf 117110136348821) (lf 12886007872) (lf 117110136348821) (lf 117110136348821)) (lf 31339638497305) (lf 6107586579) (lf 679987)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 136903761928345) (lf 8658067553)) (node (node (lf 55528357437477) (lf 138553095848026) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 192420978090074) (lf 3424565))) (node (node (node (lf 1188989886728839172) (lf 3473785) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 3691405331) (lf 5436448843) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 2080913) (lf 118208171548823) (lf 118208171548823)) (lf 101716973658265) (lf 120960776315076) (lf 2089191)) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (lf 106115691405495) (lf 122060556427466) (lf 1157563659344150720)) (node (node (lf 8412490009117514285188) (lf 2080998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747289283) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 1319057) (lf 12080021509) (lf 1319057) (lf 1319057)) (lf 103366442524836) (lf 14832738501) (lf 1941613)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 103916399583387) (lf 48934106603593) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 17047224384) (lf 14966841503) (lf 14966841503)) (lf 11806492703664571351072) (lf 53332555767885) (lf 3211529)) (node (lf 128104984289447) (lf 118210990497987) (lf 123709890896033) (lf 3490121))) (node (node (node (lf 46730922074131) (lf 15301640197) (lf 46730922074131) (lf 46730922074131)) (lf 12282290327) (lf 114912858317001) (lf 1135037413930598572)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 53332287234073) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 136353669906516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197630113) (lf 139103053766813) (lf 3490073)) (node (lf 129204227498147) (lf 99135164195684672269221896) (lf 55531981545509) (lf 3490135))))) (node (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (lf 128655344107691) (lf 128107668906183) (lf 107598678058756990325784612)) (node (node (lf 46732801187861) (lf 16643981317) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813337) (lf 1008921229322190992) (lf 893009)) (node (node (lf 87421711769747) (lf 119858847760436) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 136903762043093) (lf 139104060407996)) (node (node (lf 6644080675) (lf 125358687682646) (lf 6644080675) (lf 6644080675)) (lf 9445602264933327044768) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 129206509478091) (lf 8121032805)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (lf 66524816023577) (lf 51132995510293) (lf 8121131061)) (node (node (lf 6241361947) (lf 15436529718) (lf 6241361947) (lf 6241361947)) (lf 139101174472885) (lf 1794139) (lf 70926620958785)) (node (node (lf 95119098552483) (lf 136354475212896) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021443) (lf 123710025162959) (lf 3408183))) (node (node (node (lf 630813) (lf 3309947) (lf 630813) (lf 630813)) (lf 33538930286629) (lf 7315529805) (lf 136904835670185)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 1761463)) (node (node (lf 14832607389) (lf 17047175226) (lf 14832607389) (lf 14832607389)) (lf 140200686117023) (lf 122060489179290) (lf 3227907)) (node (node (lf 127005875298467) (lf 17047683192) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 14027448519) (lf 8389500973)) (node (node (lf 101715631349909) (lf 116559507521576) (lf 101715631349909) (lf 101715631349909)) (lf 103366643761306) (lf 53332287348761) (lf 2072701)) (node (node (lf 53330676293657) (lf 15436677192) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421857) (lf 68725718556749) (lf 3260685)) (node (lf 128104447385737) (lf 127007486173379) (lf 9445746397716005191840) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 2080773) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023607) (lf 6107603027) (lf 958547)) (node (node (lf 120407060603027) (lf 15704948788) (lf 120407060603027) (lf 120407060603027)) (lf 95509714830349899516968988) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 5570601027) (lf 8265136760400524181660) (lf 3391779))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 105564995911824) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 47832446984211) (lf 16912539772) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974297) (lf 102762974708232082422267924) (lf 7852564565)) (node (node (lf 4093878293) (lf 17047142454) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 104575551798932480008470554) (lf 141304358772929)) (node (node (lf 125905692565667) (lf 15705342052) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 122610245099727) (lf 3359035))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 93091568025198314593337380) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 12617996333166656897046) (lf 13872528070710125199416)) (node (node (lf 12819112095) (lf 119859653066816) (lf 12819112095) (lf 12819112095)) (lf 864796144299327646) (lf 68725987057755) (lf 3416479)) (node (lf 1384489) (lf 8412670170696942895236) (lf 106390194929471084095537184) (lf 3342661))) (node (node (node (lf 82814444134824463330082835) (lf 14228168788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146674501828630) (lf 999913480378728646) (lf 130307900350669)) (node (node (lf 6789122479188201341064) (lf 125355600674856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311931) (lf 53332287332425) (lf 68726792364093)) (node (node (lf 106113677910169) (lf 17047289928) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 123709890977997) (lf 3178773)) (node (lf 6789194545579406164104) (lf 8486466157489772093574) (lf 6778806339) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 5839151171) (lf 1007667)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 119311307448473) (lf 8658067577)) (node (node (lf 55528088969251) (lf 15436824666) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703145) (lf 121510599237781) (lf 2040039)) (node (node (lf 10537361557) (lf 117660227125306) (lf 10537361557) (lf 10537361557)) (lf 9298023808194401632412) (lf 122610379350171) (lf 1157564759124410560)) (node (node (lf 125906229469349) (lf 1917158) (lf 125906229469349) (lf 125906229469349)) (lf 112713432342723) (lf 140202699612319) (lf 3522875))) (node (node (node (lf 1695903) (lf 10200743941) (lf 1695903) (lf 1695903)) (lf 93091568025198314593222676) (lf 14027432133) (lf 129758144315562)) (node (node (lf 84628054252196339615170568) (lf 136349643374616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1414197357163462682) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 14966579355) (lf 15705047104) (lf 14966579355) (lf 14966579355)) (lf 1144019321196298398) (lf 51133398294557) (lf 3547567)) (node (lf 97318121824421) (lf 47833655337027) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 84672462880915) (lf 14630821978) (lf 84672462880915) (lf 84672462880915)) (lf 105015642742935) (lf 6510223437) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860077) (lf 48933972287513) (lf 114852675792886373586534460)) (node (node (lf 123705863938201) (lf 125358553464916) (lf 123705863938201) (lf 123705863938201)) (lf 106115557105825) (lf 139103053766869) (lf 3162391)) (node (lf 8560118009301034123400) (lf 48933703852103) (lf 57731139264549) (lf 3408215)))) (node (node (node (node (lf 73733) (lf 3457381) (lf 73733) (lf 73733)) (lf 15906250925) (lf 1663051) (lf 15638257831)) (node (node (lf 6641530511650192507012) (lf 14228185172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279119913) (lf 1744981) (lf 13651140117477859147826)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 9150593986187843240136) (lf 8658067521)) (node (node (lf 55528894308389) (lf 17047437402) (lf 55528894308389) (lf 55528894308389)) (lf 111063963566275) (lf 123710025195735) (lf 3473717))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (lf 3959840803) (lf 5167996997) (lf 136904835915977)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280873) (lf 990910679573102740) (lf 2089175)) (node (node (lf 12684894365) (lf 15436562490) (lf 12684894365) (lf 12684894365)) (lf 106115691405471) (lf 999920078253801626) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 16644915320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840311491) (lf 9371954918371161194654) (lf 3408193))) (node (node (node (lf 1450129) (lf 12080685108) (lf 1450129) (lf 1450129)) (lf 103366442524820) (lf 15906480325) (lf 8389501029)) (node (node (lf 101715094462613) (lf 100066832859176) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 66526426882133) (lf 8389615707)) (node (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441222253865271328) (lf 68725987057749) (lf 3227913)) (node (lf 101716168335497) (lf 127007083520195) (lf 141302345474209) (lf 3162443))) (node (node (node (lf 46732801122323) (lf 15301910628) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 123709085573325) (lf 1067481769849749676)) (node (node (lf 50031738707987) (lf 105565196386356) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311925) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7121298999747529801888) (lf 123709890928845) (lf 3162395)) (node (lf 129205167038635) (lf 99135754527527676485877768) (lf 59930162274341) (lf 3359067))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3318163) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 128655344099490) (lf 119310502125705) (lf 107598678076773038304034852)) (node (node (lf 83417800140907063963435012) (lf 16644087928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279136309) (lf 1008921229322158224) (lf 1657395038865129552)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 119311441764505) (lf 1153060608667254972)) (node (node (lf 1306097771362943011) (lf 15436791894) (lf 1306097771362943011) (lf 1306097771362943011)) (lf 9445602263833815416992) (lf 139103053717709) (lf 3211553))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (lf 106114751766697) (lf 129206375243971) (lf 7047258185)) (node (node (lf 30238247673875) (lf 1884295) (lf 30238247673875) (lf 30238247673875)) (lf 66524279021593) (lf 102762974726248130400632900) (lf 8389566565)) (node (node (lf 2214830101) (lf 15704965174) (lf 2214830101) (lf 2214830101)) (lf 139101174472877) (lf 51133398278171) (lf 8657838145)) (node (node (lf 99517145063587) (lf 138553498501216) (lf 99517145063587) (lf 99517145063587)) (lf 46734412161093) (lf 140202833862871) (lf 3424567))) (node (node (node (lf 1207006484530167812) (lf 3375485) (lf 1207006484530167812) (lf 1207006484530167812)) (lf 31339638464533) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9150449853405433594008) (lf 1761367) (lf 1144050660230742198)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 1810525) (lf 3260675)) (node (node (lf 819747502366670982) (lf 17047715964) (lf 819747502366670982) (lf 819747502366670982)) (lf 125908377247941) (lf 53332689952801) (lf 3178821))) (node (node (node (lf 3422724115) (lf 12885426181) (lf 3422724115) (lf 3422724115)) (lf 31339772796951) (lf 14966989007) (lf 68726792429645)) (node (node (lf 119307817394325) (lf 117659019165736) (lf 119307817394325) (lf 119307817394325)) (lf 104466155389082) (lf 66526426882121) (lf 70926889607277)) (node (node (lf 1297071879269613592) (lf 15705112648) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 141300197744829) (lf 68725718556701) (lf 3293453)) (node (lf 128105521225897) (lf 127008023044291) (lf 9445746397716005126304) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 99516339626131) (lf 2080901) (lf 99516339626131) (lf 99516339626131)) (lf 31339772715033) (lf 5704933443) (lf 958515)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 123709622493385) (lf 17114587327)) (node (node (lf 93469629776035) (lf 17047404630) (lf 93469629776035) (lf 93469629776035)) (lf 6644342851) (lf 9298167940976811344028) (lf 3457315))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 3691421747) (lf 129207314800843) (lf 8121032777)) (node (node (lf 1252030384833749010) (lf 2080903) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 136901614297269) (lf 102762974726246480931749908) (lf 7852564533)) (node (node (lf 6241361941) (lf 105565599039546) (lf 6241361941) (lf 6241361941)) (lf 7084401006900703232156) (lf 104576584825608357357961242) (lf 141304224751809)) (node (node (lf 125906229436579) (lf 136354743648356) (lf 125906229436579) (lf 125906229436579)) (lf 97926090784102505085681668) (lf 140202699612375) (lf 3391803))) (node (node (node (lf 918828892453732484) (lf 3506557) (lf 918828892453732484) (lf 918828892453732484)) (lf 93091568025198314593337364) (lf 13758980293) (lf 130307900137643)) (node (node (lf 18143619751945) (lf 125354526933016) (lf 18143619751945) (lf 18143619751945)) (lf 1414197357230645298) (lf 12617969311018801217558) (lf 13872528070710125068344)) (node (node (lf 14966595743) (lf 123158187999296) (lf 14966595743) (lf 14966595743)) (lf 1144019871287689398) (lf 53332555816989) (lf 3449251)) (node (lf 1333122668064743460) (lf 8412670172895966150788) (lf 106390194929471083827036192) (lf 3162439))) (node (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (lf 170428060852246) (lf 1712209) (lf 130307900350637)) (node (node (lf 7969714099905612644488) (lf 15436415016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504365) (lf 66526963769429) (lf 114852675792889672658419804)) (node (node (lf 123705863954585) (lf 117661971955796) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744817) (lf 139103322218715) (lf 3195157)) (node (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 6778806307) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 8560262138234951729288) (lf 129757741613220)) (node (node (lf 117108525703317) (lf 12214919222) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542169) (lf 5839151123) (lf 811091)) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 136903762026649) (lf 70926889590881)) (node (node (lf 55528894275619) (lf 15705260122) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 1826911) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 3959873587) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 118207768879251) (lf 15033573472) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703129) (lf 119311307415701) (lf 2040023)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 9298010295745849426076) (lf 121510733373595) (lf 1157564759124213952)) (node (node (lf 125906229502117) (lf 16644882552) (lf 125906229502117) (lf 125906229502117)) (lf 117111478853827) (lf 140202699579599) (lf 3277117))) (node (node (node (lf 113260302041222) (lf 10201636888) (lf 113260302041222) (lf 113260302041222)) (lf 101716973625493) (lf 14832771277) (lf 129758144315562)) (node (node (lf 84628054252200188107210760) (lf 138548666662936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559979) (lf 1777753) (lf 16712016057)) (node (node (lf 12819095703) (lf 136352327729216) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 68725718605901) (lf 3383707)) (node (lf 101716168335525) (lf 179225227747394) (lf 123709890961617) (lf 3424585))) (node (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 6510223433) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 17047027752) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860061) (lf 66526426865689) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 15436775508) (lf 123708011454617) (lf 123708011454617)) (lf 141300197728433) (lf 121510733455517) (lf 3326231)) (node (lf 8560118009301034107016) (lf 44535120437257) (lf 59930162520133) (lf 3424599)))) (node (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 12684992677) (lf 181424519471170) (lf 15503777959)) (node (node (lf 7822122132367603810436) (lf 14362402902) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279119897) (lf 51132995625029) (lf 8389599349)) (node (node (lf 2214830107) (lf 119858981978166) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 9150593986187843240088) (lf 70926889394241)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 123710025195727) (lf 3506485))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959840787) (lf 7315497035) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 106115288604825) (lf 120960776315028) (lf 2089143)) (node (node (lf 14832378013) (lf 15704997946) (lf 14832378013) (lf 14832378013)) (lf 140200686117051) (lf 122060556427418) (lf 3187075)) (node (node (lf 100616656707747) (lf 16913350780) (lf 100616656707747) (lf 100616656707747)) (lf 125908377182403) (lf 9371954918370892693662) (lf 3440961))) (node (node (node (lf 1712273) (lf 12214255621) (lf 1712273) (lf 1712273)) (lf 101167217803412) (lf 15906611405) (lf 7315693645)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637226) (lf 48934106603545) (lf 8389615675)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 11806492703664571351072) (lf 53332555767837) (lf 3178765)) (node (lf 128105521160359) (lf 118211393167559) (lf 141302345441441) (lf 3195211))) (node (node (node (lf 29139004497941) (lf 1884165) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 123709085573321) (lf 1135037413930401964)) (node (node (lf 1270046982634954770) (lf 109963242962996) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 68723839311917) (lf 66526426767385) (lf 140754468831452)) (node (node (lf 8265006124671624741008) (lf 17047388244) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9445602264933595545776) (lf 139103322218709) (lf 3244315)) (node (lf 129205167022243) (lf 99135754527527676485861384) (lf 107598678076773038304280644) (lf 3391835))))) (node (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953558569) (lf 1008921229187940496) (lf 1007733)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 95509714830349899919622172) (lf 123709622509769) (lf 17249067231)) (node (node (lf 11208532131) (lf 15705227350) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 139103053717661) (lf 3277089))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (lf 97318323159184) (lf 129207314784459) (lf 7047258153)) (node (node (lf 47830433718291) (lf 1917063) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719541) (lf 102762089264516544363790356) (lf 8389566549)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 139101174472861) (lf 52232909905947) (lf 141304359002337)) (node (node (lf 125905424130211) (lf 17047486560) (lf 125905424130211) (lf 125905424130211)) (lf 55530505183301) (lf 140202833862863) (lf 3506487))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 33538661720085) (lf 7315497029) (lf 1117020816129425576)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9150418326558640242840) (lf 52232641372183) (lf 2039929)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 140200551866551) (lf 53332555817045) (lf 3293443)) (node (lf 1035927981128999046) (lf 7822338331541218279556) (lf 53332555735073) (lf 3195205))) (node (node (node (lf 5570207763) (lf 12885991488) (lf 5570207763) (lf 5570207763)) (lf 170428060852274) (lf 14966972619) (lf 68726792429613)) (node (node (lf 119307280490633) (lf 119858042454056) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 48934106505241) (lf 68727732019293)) (node (node (lf 1297089471455658008) (lf 136352864600136) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 106115691389089) (lf 105180088500219139439820828) (lf 3326221)) (node (lf 128104984289417) (lf 8486430125394151096454) (lf 9445746397715736690848) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 8560262142083443769540) (lf 129757943210180)) (node (node (lf 117108525670547) (lf 10201653272) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136297) (lf 5704933395) (lf 1007715)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 123709622493337) (lf 140754602934462)) (node (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 9298167940976811278492) (lf 3227941))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 3959857203) (lf 129207314768067) (lf 8121032745)) (node (node (lf 1252047977019793426) (lf 10201735192) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 106115288719529) (lf 102762974726248130400518164) (lf 7852433461)) (node (node (lf 6241624093) (lf 109963645616186) (lf 6241624093) (lf 6241624093)) (lf 9298023808194401697964) (lf 104576584816600607743361050) (lf 141304224555201)) (node (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (lf 97926681079912863791333380) (lf 122610245099679) (lf 3440955))) (node (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 93091568007182266614972436) (lf 14832738507) (lf 15839617226)) (node (node (lf 31338296188937) (lf 15436283928) (lf 31338296188937) (lf 31338296188937)) (lf 11585104750433446281242) (lf 14967054551) (lf 13872496542763149099064)) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (lf 1144019871287689374) (lf 51133398294605) (lf 3482023)) (node (lf 10920940896786378424328) (lf 8412670172896167501956) (lf 106390194929469984315408416) (lf 3211591))) (node (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (lf 12819308727) (lf 53331750395977) (lf 139104127639757)) (node (node (lf 7969822190145161576596) (lf 15704850472) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504349) (lf 53332287332377) (lf 114852675792889672658419772)) (node (node (lf 123708011454623) (lf 119860995244116) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 123709890977949) (lf 3227925)) (node (lf 8560081976655523119240) (lf 1646665) (lf 1594329250314862626) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023605) (lf 6107586627) (lf 811059)) (node (node (lf 837756402579759250) (lf 109963377180726) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 123709622395033) (lf 70926889590849)) (node (node (lf 29140078370853) (lf 136354072559706) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 53332690034775) (lf 3391797))) (node (node (node (lf 1188972293469052932) (lf 3449251) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 3691405347) (lf 1679437) (lf 128108608659657)) (node (node (lf 100615985504407) (lf 1884305) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184565) (lf 121510330671253) (lf 2039991)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 9298023808193998979228) (lf 122610245001371) (lf 1157564758855778496)) (node (node (lf 6641602578041397330052) (lf 16913318012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907571876035) (lf 9371954918371161194702) (lf 3309885))) (node (node (node (lf 1187977) (lf 11275378728) (lf 1187977) (lf 1187977)) (lf 103915996881045) (lf 15906513101) (lf 15772237994)) (node (node (lf 84628054252200188107194376) (lf 17046896664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105016045559963) (lf 53332287348821) (lf 141303956185305)) (node (node (lf 14966579351) (lf 138551351017536) (lf 14966579351) (lf 14966579351)) (lf 1441222253865304120) (lf 68725718605853) (lf 3178761)) (node (lf 92919941079177) (lf 113812943986883) (lf 141302345474257) (lf 3457353))) (node (node (node (lf 29138736029715) (lf 15033475168) (lf 29138736029715) (lf 29138736029715)) (lf 12819292311) (lf 1513262256791060552) (lf 1135037413930598604)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 66526963769417) (lf 141304224653501)) (node (node (lf 7084274890716363292816) (lf 15705210964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728417) (lf 139103053766861) (lf 3375385)) (node (lf 102815948431523) (lf 99135754527527676485877828) (lf 59930162520101) (lf 3473751)))) (node (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (lf 15906218149) (lf 113813212455107) (lf 127558852591782)) (node (node (lf 7822230220957683957892) (lf 14630838362) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953443865) (lf 46734814781461) (lf 8121131109)) (node (node (lf 1946378261) (lf 123157516910646) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 9150562459341049888920) (lf 8658034785)) (node (node (lf 88253503491431971867082756) (lf 15436873824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734143692867) (lf 140202833862875) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1482805) (lf 5436448837) (lf 136904835899593)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184537) (lf 118761551593620) (lf 1892567)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 106115691372703) (lf 999920078253801626) (lf 3195139)) (node (node (lf 127004935774371) (lf 2081002) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 1843297) (lf 3506497))) (node (node (node (lf 1204243) (lf 12214902838) (lf 1204243) (lf 1204243)) (lf 103366241058964) (lf 8707854109071898132676) (lf 7315693613)) (node (node (lf 101715631349911) (lf 105564391079976) (lf 101715631349911) (lf 101715631349911)) (lf 104466222637210) (lf 53332287348809) (lf 8255135803)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421881) (lf 68725987057741) (lf 3195149)) (node (lf 128104984289445) (lf 127007486189767) (lf 9445746397716005191888) (lf 3244363))) (node (node (node (lf 46731190542357) (lf 1884293) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558581) (lf 123709085556937) (lf 1135037413527748780)) (node (node (lf 1270064574820999186) (lf 116560312827956) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 68723839311901) (lf 123709622509781) (lf 140754468831420)) (node (node (lf 1335331) (lf 119861129461846) (lf 1335331) (lf 1335331)) (lf 9445602264933595545760) (lf 123709890928797) (lf 3277083)) (node (lf 102266125508770) (lf 128106595147973) (lf 107598678076773038304280612) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1502219c39708652dc6012802909812dbe32d86ec96db08bc1254b6b845a289a3f5c8370fd51f5641b87d496d3212c3d282688f531f0c3d44b67857a0dea590c4df16412d9653e86ca96c713f43684b6185f61aa43784b5f904620825aec6a10c5a13c45adca4116b32ae42524a65836618e430947ed8fda29941264b57873a12925aac22f04992d4e31c860e96a327b43644b4f8c661b425a6c29d15252d2e0b187230b961d363a686d0901f20444074b49802a04543e04b4794fa1bca3cbc2e705bd1e462488b148e971e5c3a5879103992d163dd835696872cec2e54b418dba0bc43784b3f8a62193a3c9c6dd0f252cf634886f096771fc44044b398d3a279c32d89ec966f29ec4054b358e3e13dc3168b330e9a1b22341c6830b912cce38f847509ee1722598c22d04952cbe32c86fe965301d45944b2d8122097a41ac4fb10692cae161809705912ca61ce84be964f13b45204b258cb217f2591c081049d2c8623a85c88f4b20dc3d24b1f8d4213d40408ae50d9d2c7635084f505461b3258dc8b90d7222da58cc7f910221e9a41ac2a302c61b342e5874d8e9a20d258bc7f110612ba63578ae8962b02a42654b1387521292588c7190dd92c3e24484a4961b12242544ac3958617fa585ca3b0bfd2c262b6870094031a7c50047c18866150a3a9c7530f812c1e23a87190d092c160548b03846a09a2580c72508ea1a121d3c3a70bf92bfe1ce84c095fb19643814afb891a123c50547a18f4221443bb473f90821cfa57cc16306b92bde05484cc95eb08241ae4af3845a09a203ec07d04992bc6174835895df12cc12f4aed852e08bc17489f68ebb1d740224aeb8b2a17924f6c9ed10692ba62448ae7810212a239ec629075217f239dc73d0e752b9641d8a6909512b8e17d87170de12b86040824c8fb720fc3ed4331872e11341e6432f8662011c1974a6d864e29b256fc45708a6183a56dcadb15bb160433986fc95b72a0437e86ff0b0629b256cc459078d2b5e22c83cc95ab2b443398675142e0134569c3270e012b4637e86ff064a285a567c98d0a0625f2566c14902aa0e0250bc579142d2b2e15e817501e52b26191825a95131a843678ab915112b1e4348ab18d422a223cfc79f15621b2a562c7230d992b0e51d86c89513136c5444ac195321b2255fc62d0d911f5e41187d694d71a8c00f801d045a29ac3664abd8cb2183a55dc5970b952ae65318832956f08740264ab594c6129a441cab511051fd641b87f48fe321443f84ab58d6621f2559c773107e1e0a558c7531079200e41f8802955f008400d862d153d2ab6186825895570bc41674aa988ea1732553c4910b2e14b23f4c7e91092202a552c69909552a8e191870093d70f0c30747ab93d61e62302c9eb0fd5180630086890c091d363a6880c8ea31fb4378875110991e563ca87558eaa1eac1664aa190921e5a54fc47507f9206642488188ef320443bc4a9d8af62a6e1df84b895331d3441a477b907e1dea54bc835106e1ef2257c7171529129e253868b095d2a5634e86cc95271a8c3664a9186320b7a547c2570c292a26010801d15112a3641a874d0f7a0d5a545c3c5009929d653a80a910ba1af44454a89891212aa3c9c2eb0de11d3e3a78792950f0b9c1ab4a858b5610b42a14a83877212e2540c675009929fe3788a7d906629ee424884694a7008400e8a5294f3099c501879494ef0cf44fc4a7594ea21b20e7c62f039d29d635f887c94e710bc2a14a718ad214f2537c7530f3d29b6192804c94d720cc4248797049d29a63a887ec94cf1fb4532c8110f39298e42487e894c3196c43c481f906a20dc40f4a5f8786184a52ec54b0de1094e3eb882310710926124868d04a5296e3aa87aa94b31ca437e47d98ea21f6252bc6690dfd29562a2852894a7122c25545078e56141c2d285e6947328e43cb4a518e520c8c37f4a4f8d461b3a526c22f05e2092a525c4590099292635583a90c05291e1e284b504be0c84522c31f009928f62278a3c948707f432b4a418d421b2251fc4510a8128f622886fc9477206451cc849106528de4658081120928d60c78614946701d41274a3185be28be0ac853c945b045429e4a2b86760b7a514c8390bfa206e3a7881a944f02a41344a1994321fc2512c0450eba288e39e87cd07a9288629c8a1f88ba193a50ec9a714371ae44cf4a198eaa1f9a504c005033a282250bc5770099285618e89fe942704d4508c6510cae0884228804c8ebf281c4f34741808a1d043af473b8e760012507c42f0ca9283603d808314170014504c0450e7620fc3ae4a0784ce28164188a0390a21e82500c6230bfd27fe338866f009927f621689fb8b6214e24fcc30d05bd27de351824a93eb196c4f9c2fb0ddd27c61d4895e93df10a41cd49ed8dda27ae3a6884a93d30e5c32749e78d3e188c36549e5812e12fa4e6c951139a278e1458922939b1b443668621139a18b4350860f12ea0f0c4b149e18366184a4eac9d513a5276e14b891493ab27544ed81b313bf24544eec2a111b5276e4ea828f051606cc46f49d993b2260427b895c93b31384272895e93af245c272891a93ab09f412c89d393a2245414b88f693a30a1414588fa939f26d44e6c6231351272e4c184e1133927264e489cb12da13844b849cb89da136c4c049c992f2262426b89a2938f1b2434f86a112e5) (ReplayFast.packedGroup 6 0x269c44588f512862634454897d133624440cd8491164e1b7c2a3829b045e20cc59c8a6315421fe43fd83ab074612a44fb852d0bda018c08f8be785da282a5f2c49109952efe5df82a1052e23625dfc8df053623ea5cdcb9b051e0a6c47b4b9b91b20a1446d485b85d2216a5adc9a7131a165c4cd4b4188ca11a420b467983fa19e256dc2cf1279291e04c832104b527d64fa88db054a22fa4fac291051e22ea456c2a5006a0742455c9a70a96266a454c9b10c5623d2453c14d02f122962338657109207fa451c6dd1279228623484670735227e0ab80c4913b11a41f6489b8db626522ddc153022d0fee46b89a711ea25ac27c8475006a0fea2dbc5bb00a616da44cc051009e16f244bc6dd12852216442889709ee13f4465489792be13ec46248859346234c27c896690ef221443b40578c4e18bc4d6404180ae010244ac89511b60a2445d4895853e0a1c45f48938cb626aa442c885130213a44654891897e050425c4531963615c4298488f8db61b7449a4889844e086c1078650910b138427d88c89103025c077487f904e138400c487b8dba2abc376865b120d21de4d1898909c6234a439c90512021384486486385e21b7432d88630f561bba437c049022d21ae32788490cfd210e0c4884290cf18bc36548638336121a298c5310aea2124026485f84ba096c10e81b890b708bc149819b0495215e143835690ab0ef4428c42f0735212632782150cad210e10881b6908308b4523483f8e5e2b6a41bc71b13e900664378018905f21ac41f482d90ce20da415c85f105d20a6444882c904f21dc4154825910a20a2411c88d104d20764408824902b216c411481190aa2072402c87f10291ff643d88108f73215c402405590c61ff2015c8730f71008e011802a8083008c020403d804600f201fc023007d00460088054801f003c02a400d801a015200cc89d003120fe44d8018906f226400c482f912a0062416c8ab003120ae4508018905322a400c4827915a0062412c8a70031208e4498018903b223c00c4815914a0062408c8a30031201644880188ffb225c00c47b9913e0062027c04f003100c60188018805f00bc00c402b80560062028c051003100b60168018808b1ee402240058f7200123bac7b90ee91e063dc87808e8f20143a34749903a1d223a2c81d0e891f8640e87e08e8720bc3a1478f905e1e3a3b7c82f0edd1d6e417875a8fbb21043ee476d90821db23b9c83f0ee51e2641b87888ff72124413476790921d9a3fcc8490ff91eb642487ac8ed321443b4476390a21d8a3e1c8510ff501ae3e1806a8f671f0c3d9478d90221fe20c2c82303091b8642186e08d3720b434d478b90561a6a3c4c8290d351da6412869a8bdf20542f741858f1a06123b3c78b03091d8e3c4818480d71da403540458ece01123b0c76100891d263b18044800b1d2400247478e8e00123a2c74500091d0e3a18004948f1a345f340298052291a59cc6a116b52c7e3898b3895c70a7458f48358e4620d24fac6a513e92b663548bbe8e7b1aac39e4ad78d522b8a557c6a9168129ae1428a6a951313dc5574a4d89b62a22257c28b095d121e3548a4c810f0074043419f803e067a0d0c01f03410ebe01083ae875b00841d64037803600da01cc01b0071021600e808480b7016c5f2448585662e6a241c02915b112060148ad680bb017424243ed80620fb21f4c03107d10fae01883ea87cf00c41f343cb80520f2a020c02b00810f3e02e848684570174241409b80ba1202012c02501350276012809c813f009404f422780b6089a0bbc05b0455016602c817682fb01640be403d805600f201fc02b007d05e602c8178818300b406040c3805a030a062c02d0189071e01781c6838b00bc0e240c7805a031a1e3c029078d028601280a08453016c114417b80b205ea0e4c02f03910f3601483cc879300a41e441bb80520f3a013c027037506e601381b8836f009c0db4ba180b22e82219c44d08650cc6014833097d313a458a4be78d2e08dc0cf85fe97cb083c1144be38cd618425f0c163052a0d625efc04b066d2f7601d80f297b710b429c4bd9885a19525ebc47908212f56216864e97a710b42354baf975e25d2423c8470d992f4601d80f4979f19342a04799906e1e625e6c13106fd2f2e335864f089a183a423c84710652f260a982de978f12444b64bc583f60b725e1c12d0de12f0610a8200904320e44118821160d0ec61fd83fd070e0ec25dfc561177b0c0c3784765808a20143b24bbb8d2a17f25dcc1410bc12ede32c8614976b152c4b7473f8e7e00125d9c045075a1d843e4c82f0f912ec60c7824a8f8f21043e34baf8d7225f25d6c03b01d52eae35989749753062c16e4ba78db6152c37648479092211c3774ba584220b725d1c1fd05b92e860a3813102f12e7e1ce846d08212e76248896e973706cc5564a138782183a33cc2e514260b7233bc677009619e23e6c83f0f992e662ff86010bd60eb25cbc049008e19ea5cac5730e022e4e29e8539044204d451e804c97231a4c5c7c6cd171b28e44fb4b8b8b0e16140264b898b02160c0264b878092012c1964b8589ae2c3a5c1c93d05d6254a5c0c71d16c12dfe11a8266904f209c34d4b7d805e0152589c4eb09162c4a5bdc21906592de6117822d1225140e28184bc96ef22a402a4b758d621aec4c44b73826a)) (q (ReplayFast.packedGroup 6 0x27120c5c18b03fd0e3e5b8838f074229e461acbf513852b4661a89ff15a129e64df88f50d220a6c27686cd10662a8453c895910b62bb44d8818f0cd2184437e86150c4215141ce8b3894f323d414d84ed0d9a20cc5508c33184a206441888b911162234347822f15aa26c4454819b0c06093c1d583a300f61d8e3ae87630e750e8647a83a1052630f44ac43a191ea0e844e18c3d12b20ba435b892b14f22db40c78c4110b626c2620cc011846184253cc22f14f130fe244898c987b22e44468c3515a227fc4df43a19172222c446822f0a460a6c27686cd1066298c55087ad17f2309461989b115aa25641748aed049a064403d83a101fe0b3a1d0c77d0efe1d0c3a4855907410fde2e083f698770e343fd4bf995422064276822f033618ac24f8bf8874312341d084a4987312941ce8614986f0ea43004c358af22b4a619c2ed032e2db2618c1f90ca130be24484ca984b08bc177808304992dc61c78b71184a2712616c24d023e0b3a615c66d0c2930a601a83fc984b0b2c44688b911ea25f44e1857305361c0437e8b9305ce08843cf89b115aa19a4612832c8f3f066c315879f16d9309e0cd8600972b1e6454c824d0d9a01d426a84bc96e30e3c4e282cb11722dc44be4b938e022e4c37e4b7393fe1bfa5b8c5730e021bf41108b71172a2dcc3348673009a309609a813f0a821304233843296e715cc38086fd04422dc45ca8b73027e013451e854100de16ea5b9c2210ae62dc425e84c10a22116c1e4804d072e2dca1c7c911071e269a610c6370c252fbe57286cc871f2fbc1c787ff111623d44e2897d1336122c2a386b513860a6c27686cd1066298c55084a5184226c46128b6d05ce295c4df4c25873a063c30a8c238cd226fa610c19b17f1307e2ae85590e81303614d822f1819127e1278695093e180a60ec191032e2bea60dc6350c253066246848f0e752b9e2778ae6982f12643a14c159542093c03a87f9097a2ca42a286950a59304e319896097df304c1c78911138a2fbc35a89c29653206455086031652093a5f7c9b111ea22a414d86cb10662a845f74c13911a22e44e28c05137d11be2a4846f0b9130460c78616981f184c307821f036d3036176819713ed302e3e687c4980b19a46028b8b0df9302623a8964980b19d437f8beb842619422f7c01d003e093a1c7c38f0bde27142f88b5b0ffe30144e489c3134e23d44c6897d13362fac4884c05980230144df4c07831e184a602c6690dfa1bfc30784590286162a601c547095117be5fa85ee980318d44dc474785260d5a2f7c38f138a24442f88b5b0ffe08bc4e189a7111623d44c6899b0536138424886cd106620c455087fb0fe2132426583910f160ba4576824d032201843a385ee97cf0f0c4b5438f936216dc1658be7071d2ffe0438bfb8e8a1dc25fac6b313712f9e5f3891097e303ec5054be797ce23d25f7c85b0f152f9e4e2878b10b60a4c1748b4595422d12512c76f0ec11e2e44688b9137e256434dc7ef0b0e16144ff8a6d0dfd0e3e5fa869b071e24dc498886111ba24e447c89351266151c0cd848b09ae165c358893f053618ac3668b39106620c41d483ab0746206453187f109521324041807b0f1617fc5f38b91041a28925f3c7f917ce14b21c7c38f17de2fc41178c030d6227245fd86df11ce265c0cd8c0097f72fc45fd898f12fe12245ff4bfb8916286c2cb898911ca21b45fd4c03933a240e4c1859713210e3e1c786930dbe25bc4c7899111ce240c4bf819b09ae1ac44cb8c0185361b345c8883105d2280c4a5834104ce24721c7c6b113920e3c4b989ad11d62674483898313222fae14d822f0912151c3668833106220ec53187fb0fe2203c2648ab30b910e3e4e4838f149b1ae44ba438f871e2624472886d12fe24044c0829b0336122c5f5438f8912286c52688d9121a240c3158b27106620c453187f109920e3c2654a4d891229345ffc87111ce265c5fdc19b05362fae3668bf9106529362a386b9091226d452688ec95670e4425283f1087e1f8234dc9430d362faa1c7c7f914a6151c2548529094a01841c783a915652fd65fa870f0d36250a5f3c4c910161fec07e82310e861df208ec069023a03f234dc7ff0d362442559c80b0ff608ec5fd480b8bda2fea3ffc6df13351a6e34d897c8fdf1bf4380832713fd1a6e34d89b08fc30ebc51187c48d37266c47a869b131a135c4d3469b96b61b1c4c6869b134d1f0e32c86fc8d37122c11785470fc21fcc40584c9099617242e588830d360a0414982990f8614b43ff87eb0f161e223e1c0f901f6059455980ac8d37066c245869b0bd617b43c587e70fde1f0c537852d0a522db407c80fb08722f9a3c5c5ed0bd6129458683a900f62fea34dc19b091608bc3c4878b0d361ffc5348a6f0a5a14a4586885b16da03e421c808105da2ff60b288098e921e1a3f0c547091608bc5318aa10ff21fec52984a5161a216c29485eb0bda0ea41d58083010201ec5fd84c90fe220242e58165083a1f843c34bfb87aa00143e84bf9845e298c55087fb049e2db42f585ed010601ec176873b0eba2fde2ac83ab09492fd63878bea949b08bc14d862b03361b345268b3910660eac1d18a6315421fec58689f70bda020c03d8be697e7165c4994bf1920a240c2cb890097df25c44b7859712d92fb63c2816497d72d6c4e489c31362) (ReplayFast.packedGroup 6 0x270c243818f0c4e0104371873501fe270c243818f05e208bc12680750c4e25ac4d384750c620afc28a88d707f22abc42587d518de306a1fcc22f090e063c178824d00ea189c4b586310a8a130463787d314f60fe215fc9a70e5a12fc557884b109a1f544078c6f0b9e235c0ae82bf01e91cb62a284bc8c4f18fc52f40ff85e2269c14d879f18d626c44be80ff155e212c3cc8a99090e063c5f340ff934e0a6c635854b01fd01f647a838f138a01f439689590526189c47a872d12b20a4c1748b451025216e5bf892a902723d4396895905260ba45b6818f18811d2e24486b58d6a2632313c9b10336216c313874a8ec71adc49546f782c6021a281c4d50a06130c4c683c309be25aa1aec35d0ea6204a1c8cc010c2101f647a888b134e08bc4e1829b00fa25f463184ed106620c44588af910322a841c889b11152066c5fc824f0d1e01ec2ff8603088e0e8c3b14391938a01f437b89a711ea270c631883110721f5c4198aa114c625f41c787370722151437a84ed137e28cc252839d0c2a2bfe4218650946712241fbcc8313190e464e288b9111a0e443ff89bf0cd2312457e8a6c872323d431784ed15f2308c4df84ed053622e4445888d045e31241738a6d13ee093421b818f00f6307461986150ed20e441ce83c1094a0fdc4b546f78dee0e3a400c48b09491bde4d388f5138625f4631883314c62a8441d880f100213b457c88b11172223439b8a330a8a151c63f899b0dee29b44df8afd884e193a519c35511162022400c4ed15f20a6c445822f010231d412782e718ca18bc6348ae30a8a31fa1e9c3d3092511be0b0812d0b9501f64e288f513860a6c31786cb10721d3c03e846f1362066c0e6446f938623d414d862f0d9620c4501838f0e6e08bc5198c8716b501f64e188f5053618bc3658833154220641c78737138a126c44589a7045e01f446b88011362066c3cf824f05de01d457f87ff133611bc2a28b3512d6144c60a8b2901f617ac2f68bfe9003235c47a829b0c5e1b2c4198aa1134e08bc1c788010a8a1bd459a896b0a260f0c25f8075146a093a400c9a711ea28cc14d862f0d9620cc5508c0d1076203c3fc883110022bf2645c3c319112bf64cd87ff14060d5447a89a7045e2bf44c68c878d863206133892a95fb1fc4445822f0922317c3b484c9072220242a489bf18920b9c1268495186528ce14d862f0d9620cc55088b9111a08bc640857305ce29b412683c500ea130203ec8f513860a6c31786cb10662a8441d880f10721d3c4e289a7045e13ec03e89b10336093c23785450b9603340e8446f853618bc3658833154208bc0cd824f00ea206457e407d934e270c27d88f5053618bc36588390fae20cc55089c5045e0e3c637807d05ce1bdc51a89f680fb269c47a89c30c5e0a6c36584fb10662a8460689c5190e222c24d88390fae20ec4078833154201f42f8846f12d622e4446822f18fe15145c585c908e601143f18c8b131a28cc4df4c8b8dbe20c43f888330ff2124426487690a520e4420e4c898a0212e2237c47508de00d43b087c90761321e4e28c81133531be1ce83c318de25aa642cb5b19071afc4dc4aff8ae62bf657f8afc94670f0c2808c2b097e063c5194c818ae631fe62489be98fb141425e4c159542066c127807518f630544cd4c7b8ae612f263cc07501e131de30886150c7e0f1a63ac29915c11eae3d5824c98e70f0c25f449389261322638c48909911d1e174874688c7118c1154c6f88ea30a2636c51118a5317662e853898d7156c5b88a7d155d31a660e849d18cf11cc2e44c65894e12ac2ac8c1c98c70a6c4334c5f8a9a317a404c5cb0b920594239880898c30ba45f0412989be11d459081290b992bf614d879f0c56309c1738afc98bf03e42964c5d82a61502627c13300de0092625c7ad0f7531263348702988f19a430a407d845e0bbc03e4af985361b3451c8c2491630a6c627438f871e244240ac2eb15f11e56458800d0022003c40a438f85960e3c44b82f1045e1e544558c4897cf1b3436584f70c42297c4b54bb589c22632422c55b17691ebe09e80f48f2b23d43ca8281053624ac35b89c28f2b312c47a89a70a4608bc1c782f10596225c3ca897d01fe270c1658897045e0bc462383f985e208bc12680750596225c422888b155e15142af8503097a13044c684d50a2a14441ce88d712d601dc01a8c3309260f4c1fc822f059903fe4be82f10f3e26c407f8a6f109e20f455786cd0a8a200207fc97d05e21e7c4d8822f049a01d407f8aaf10962a645f386cc81ff0bc4117897d0596225c422888b0a8a157c5ca87af01fe0b3a60dcc1b13710fe63d787d50fea0fe42e084c897cf135427b8be7097d200626a84f718a625aa2b3c5670e92200262dc00f0f7130b60078824908b08bc178884494b713ec5a6485d94d62172422cad9109621143cc8a5b18593166512808698af213440785ca892b018424a84ca94eb086408d83348037007400d8a7501a531561e1861698a70f0c25c4c3396da30cc0c88a0a80d3125403484ca98a30ef425c40ff845e30cc126874900c61dfc07f4c4f981a313651c86cc989708bc1c782f10596225c4d3855b18932abc623c755108931161d2896a9887020c1284c3d891e01ec2544b7189da2a521c7c38f122129e638086ff0cea285a1d0c5ed0bd61cfa1c7c9a7071e))) (q (q (ReplayFast.packedGroup 6 0x3d4079806d018d343e04b84bc9a1b06fc0f74d0b882e2fe420c4d0987da0e643274d078cd6193a682c3391a0604cc4fc4d03854e096a680c2eb122533fe31c867e98970c6416e40ff93d203fa42bc23510ae312c1664cfd83fa1952560c6a115812b3e12e8259027e2b3a67dc25919f30c5418b804c99ef097412c86110c2604fc22d8acf8442013245bc621116e2b3c3084cf58c461b22679c6ed0de2198417a875c99e30b7c172814304260132574c4dd15d133be22e81430099305e24b8c1699db0c6c37f48b393fe0cac38046658982183412f43a78d4a19941d3482b9166003c0068011105533ae2b48c2299d32714673c71712b132d6010801f0c0130ce65a82370e8522be619853c902322bc0078011001a2042672c1610aba172a57cc68915f1338e204848294971b7c3fd4493870e124a003c007149530360038c0c948b001c5224c15800e305245cc00711711d2e003874a983b001c60e4b73800e2dca34dc0070d352b3e0038ace956f001c55b4a6f800e29ba5c9c007172529e60038a7895a3001c5684c05800e301233cc0070cf1226600388988a63001c298404f800e013a016c007005901460038050805f001c0174031800e00c25c5c00717152e260038b8895ab001c56a483f800e20fa536c00714d9285e0038a16809b001c0264a11800e28424ffc00713fd28560038a1499c3116c1e442298a2603b210cc2190451337e09a811699bb0f1426044b38282162c25b84b30821336e10881fe99b3084412f4cd78ff620cc3674cd5827a05e25c6c285045a2e343654c95992a208a669c25b04be0aec0dc472d800e1cb2575c7270df9282e17d86f294130eac1d18a088997132c57580d08e5b1cbc39641938332064c5054cd1832a08c41274ccf855e09ea666c0a901a1332e55c84aa99932a343684cc78dde1a3c2ff40c3829e030a662c1990399330e398837e87eb07441fa86848dcf1a443738b388f33156c3cc869915cd330631186d0997f12442cb84ca997b156c5874cbb838208a40f54cb989b61b3265bc6dd0ddd31b63518c6c996b08e424787fa99671a4c1334aeb82ba2baa658c31904bd32be054826c995b0e8c2524cab89ba2c52654c6a70aa21b6c3784ca789161544254488d845a2232652c83114062dfa651c505097d328650386cc993f15142f14c9d84020b8a5c0c6cd15e32a5c1ac4a6984fe2bc2446c27f04cd1e764188a0300151e6617d86a90102156c277824d0f3a1e64534884b09521a445c04007800e223264dc06301f9326654a84cd962e133264bc57309810c1e18387b58e921ed2635c5630dd90d7e12e835f04bd0c1638a828518d5002e116826680131d243da8304800f002c0048007192b1ae44024c938b6614e25b8c71516e13246389869d0d96323e3b48830991b0c3416e4c87891612a2586c6a116192c862cb8b2098eb0d6c093835698df04bc0958b0c98db0bc44234c69833a0bdc4fb45f594f617d43764c658946093a2faca630ff617d42524b0b96161b2a631c5eb0bda1cea3f6c7ed094d052607a80f1029205ea231c41508c610623f4c7e90b9531160418c4387560e8c5054c4189ae122458a8a1915cd30ce2338540985f05441a54c2389fe12f260ec66d0cd6013260dc09704b527ce35489f2982b0ca4195804c94971bfc37e83290656292a55bc6ff0dfa18440a18ab6981b0c6c18e8b8b009a116c37e4bf9872a0fb25f3c2df04260b925e0c1470bc12db65e082e2968b06cc3084af98d2e092a570c14d00b12b3e0d9866d0cd6096412e813f009922d645a800f001a209a504c19514112a2e2f682310ff5299e1268a6709512a0615a8aac8183053c0604a6f897a12fc0a18a8a948b291c5224a5f8c8200ec20a4a398c561b2a519c3bf191122e6007801100591e7e14d879e916313f42738988915305d41bf484d89ea02045a68813947209323f7c4db185d1f9631188ea8307060c0d047d58432089a3d9c7b3109d1f4e07d80f9010d1eee14a8ae08f370ffc1ca83c88f1315a425e47638b061c02396c7ef0b061cb23a5c67315011cd62be84bc8e5b1fbc5b98325171111de23b80450fc91b5e11782ef18851ad62a784a48c4f0ba41ab45158a1a15a4629407d80fa2442281c3f907f61d742af86610dd90fee2b082f50de10fe617986630ddd0e4614f838f82c60d6a15fc39701ff11341e440d58c6e27aa03ec38f11ea01f407f89c301aa0a043b140d591ea035443189b081ab23d407f89c305e20b2c44b88b9134e223415f879b0f3a29bc55087d70ef2203c42787bb155e2b6437785450ab619644be8c6d12d6035426a850309f212e41c888d681ab15144d3855b12fa196445c888d01aa235c28a872d09720e460458095077a0f14411804d03560e4206ac9a70ab623d41fc8acf102a15144d3855b12fa31b44b588f5006a032431385c301aa18c426383fa87f315144d3855b07f225f2313c9a70ab625f432c855f0a8a222c33187490f0e189c46b851518a625ac23a81650b99189e1fc85110dae25ac307863118dd0fe625c8c5318de18c44b542bf91ea03fc4e189a7057e25f41fc84d70d690fe62ad8aaf10960bc447a8487031e0b2c44b874b0fd608bc126807b184a222c2528789073a0e343098c330c7e311215fc487031e23d407f89c3134e189c4b582bf09be1ad215fc8f501fe) (ReplayFast.packedGroup 6 0x2b5241fcb1b107d29b658d8a6c942f2c6c50b4029963600a201ecb1b007900fe58d803e809b2c6c0264a11963628424ffcb1b13fd285658d8a149bbf08340044c8f89121a846478cb89bbb2c6c5be800d0022003c018861e9bb72c6c2ba85710099376612e81a50059375e26d8a40948b025c5224dd5843a009a6e9c21f04bd30b658d801118592dde58d85b10b662dda6e8cb1b171619f26e7cb1b03662d14309845b159d2afe2788abe9b9b0a2c38d869d194a1b2a67ccb1b19f1291658d8c1b04ba291410e81430665372e110821f04c1372604982b504b51db63b687849b8f32942574dc5963627fc3284db996360c7418d82d7009a285c213853e98b72c6c0088c5a99a71c4c38c89a2979305645e44a87897a130428683c8931f2c6c2bd857f0099205e3498a868df7271436d899a855b2c6c6dd85451b7a263c32c86690df627fc33881370282161c2c182ad1b720b8c50e825f04fa07f40c781b919a60aa415982b9102e26c44e18dc38d1e1a1c38f8b0b8c462c2a40bca1d0cd2196440b86b9139d205e34786870d76205c2ff89ad129e264446689830b2e2d2a40dcb1b001a004464a4817903620e440b8a030d261a1c4e486cf124e262451388d2855b2c6c6dd898f13fe160c2c381410df619a432c82ad0d1e24e449889371286370c35886b904be24fc4e7818f0e3e2b0a6e1c4ed09ae2dd24c7cb1b0dfe263c6dd4dc19636003c006801100a90ab658d8dbb055a1bec4c7cc15089e193a156cb1b0dbe36ec6de87ff16e6160c4c782ad0e3e370a156cb1b0dbe36ec6de8b730b06263c2c3896f0dfe050452b89910cb21ffc156891d1b82370e35889969b831a4c347868709da188c56186c9031e20c41308a0304fa099a6dfc06104d10ab6347825f04b6063c15482ad11ce265c31784ed158536f658d85770af230545b94dbb963622cc37e4db996360c645b987011b6f050412d4ce999d227026dac6b1122136ce58d83c318a6183c309889108ba087c0264db1802e10ac1004daf9636109c026856f020e14f26c1c14f1b0536b609c80589b5704c42f24da9821a0b8a6d3c1fb0ca1369614888f697f72fec0424da38ec21e3c42082669b4305d42f34d9f807614726cecc9b0a5d366e1a187949b332ae436744d989b2212c3f58b0e9b2f05540394d9585822f426c9c1bf03e1364647c823511ed363e26b85970b91363613f82689b1724e40cd88dc9b1305541a54d878a8614e409b81169b0b196c49c4d8380e2045a40ac289102922e658d88b8852b0a544ba48b9801a22e214ac909133e254414a88ce908b21144b88551131d22e658d88b88f4f02d404f80f48f431184225822a8f1b0cc42a18539026e11642c940d184fe135c11680a90102058c51387a101a1132e11684890152020426e8283144e1e8c3d38a630ef21e3425485450995360658d800f002200344144d7f87da35f620a841708a60f326b0c3431aed34ae01d81f49623211458846898d2a1a22694c69d1a552a963578aa48a071b742814ad78d522b5a619c6a51a51213614e884c852b1abc14a4b4b89f62d2a559c28316d5163658d8133009916262c480490b191a263448ab296531ab45944a878d2e30ca340c681150d17d635585f49a571c4c6954aa589ea2a92281c7190a052b5e38b8ad69a531c4c6944ac38d3e2b0a0c9c01f0325331e3528cc69413007c50448478d3a211a426c6af10992fbe3508bee9a0f107c6834bbb8d562eea3cfc69f0f3d31063578c40902b1c7440a48638d5a218a5c8c6a317212d2e1518b4a98bf1aa46b04b238d5e2c8a5c6c6a31719282e3548a0a87f71b741fd43f98dba0fe2545c6ad15152b9e3578ae690171b7c62f43938726202a456c6331159356e36e8d5a961b136c5864ca78d4e329a65cc6a1197133463568cd0987b1abc61e4c258d5e30926bdc4ff0e6935e63588bf499b7062466d40c180e203026bbcb1b001e003400888049aeb2c6c007800d002220b2061c071018535ce045807296fb2c6c5be4b3d89da156c368883314c629ec59e84a49ae30c4c3804d6f878613026b6c2e71ad701d412d4d698ab62e126b3c6a905f62cc613f8b30903f207c3684ad7852e0bec5c88ad69acb004c0124c6d8dba31b26b1c081050609326b0c71d1415357e04b8d5d857209726adc6a905e21bba6acc1b31aaf0acc12c4d55841207326a9c4e1197d35460c481b8998b0c6438147b5998a0c263da83089a9f07f43284d4d8d1e17f26a5c09704bd352640d88390d95351e28984bc9777298c40c8bba9a8b0ae4289809717a1350e3948aa297772eec2524b69845a2da26a0c83916be1a1257ac2fd15ea331a660c4fb0e3e330269fc447060d34f600a80248f332a841244295852a1e6269dc2e7031e096269cc2a1147134de32f875c94731a7c51c4d358cb228d2699c1ff0ca134c635382ff0aca1bc2697c6a70ac60e942524d2d86b60bf43a4878702cd201e02288070b3134ae17e8663108d0a7e0d6825e83a300d414f81d09a53196c3118b509a4f0e743074abd8dda0e7455e4d258aa22002691c6dd05d61bba690c42f0a71347e0ff8656954b0a744268081154934762458c029a3704bc1264d198e4e1c02543c659150e1c0a68bc69f0d9228ec3014d15822a0b8a5e1caa114f61a74181824917222f0a689c1150a812ea65d481c49a23)) (q (ReplayFast.packedGroup 6 0x375c278895c9dd3269c38f89c29dcf18ec4dc4ee580223b8e006881c90df0044006886f07993b8609a8d829dbf1aac35089ac9dbb1c4c4e14edb80de3a8276cc8a313793a5674a89c49daf224c3774ed592f6375c4c5496592ca13c44bb4ed3880e114c0dd4ed18092012c1994ecf87fe0e541e54ecd9d9a1a74354890c9d9b2704351890e9d673a147594ecb82b23b0a764c89313793b1e1a4800e9d8b382c36541a38346003c0ac800f1d87054429e4ec197361b4275fcb9b0d953af634e86a712f13aee44b89c49ce339c44be4eb99a46256275bc15902a214ea0d1c1a317aa26fa750c133022d137e03e8942884327644b3898909be268a0eec9c31d4227120e1c6a300f9068e0e181a300a6004c2d889fd0a7222bc2108117008e04cc09a81310406077475ac4090979077600b83c90c161ae435881dd0c913ace4de8eab9d5626d4758c69d0d913aae45188330f5a2424555893a83bb063435e870903ba07641c2834a9d3f063435e81c68387068c02980171d3e182c0e18421085a119c1e386370c823aac4dc4eaf936a332c756c4db1309332e52086a1199531864cf893b12a2242463088ce9d571af40e38eaa946f12244c0898912360c14480453f939226ec34e86c91066298c4bb853f146e12aa755c013031a080c02381170a793a1e4bb89a10a7f156c74341c383463a7c029853f06a6070c4dc4ea994da1c0a753ce151d4b0a9c12c4ea39266122449841c38c16005c5ea863703860f1c0c6804b04053a8638a89a68a7f068c0298017002616c429f811700920f1c1ff840708d53a3674689729d3f068c02983310026005c1e68049022e150229fc5b10a7d3a763648e9b8d3a1a7c4d74ce9856a306a673cce719d13a665df86d09d2f26d4520897485770aec7004e958e32269a6b4cd6913193a4e31b89b89ad3269c6b4897c9d1f156c59c41a383463a3c21689be9d1f068c74749cb939626b25dac9a7176a270a748c7030dfa0c4c39b4e8f99fa26fa746c55b13393a2e12c825f05720272743cb391375068e2d88e870d62068a744c71b0e322532743ce87084237d2743c53f05ae1c0a0d1c1a30c163a1c45783c3078a0b6c16b810d0d7219240c6804d03b2088a743c1a30c1616c41a386b91d0e19040e3818d05b614f2743c017078e113429c41a383460b5c45741a38b621c2435c86470c8a101c0d184090bbe1e320d1c8af077e0b6c086804d0346088c0ec818c9d0b334c4e0871f13493a0e3d188330d92249c4698ab313113a064f986ed128e39fe2ad894c9cfb043409f82e29cf71ae46bb4e798cb21bb26d4ccf91b5139de0aa814f05c939d60a78071018d39ce024804b06692b162768ac49ce313b426d89a70b36263241fc1b3056609823b1c72f0ec620fa71dc00f1c7539be389865b158539b632789be9cd722bc2198540972b39ac2b989c3050a1a8c73482e7172a1ef462683c5078629b44b589590e6e18b453486cb106620c45508a03049a363403a80cb0f12143c46b4c4d8d46130425c807509aa31341264e6b8ae629e437e86690e9604d409f88af0a8210cc2604e698e221c84389895915aa2712733c2e71c2a1bc4673cce7138539961d9841308960e6a70cc04d1c2a3862731c1a51b25398622c8e149cbf12442cb84e1099139762868e52847b08f43b44e5b8a0a343a72cc50517e2025c25e845917163054651c1af04c12fc604b8ca2903f1c8427b881f160103e607c8bf09caf1c8415083569cab0cc42094e538c6e36ca728c2f11ab61ece3d982ce9c9f044c6bb4e4d8e2626da725ca590e020c9c3a54ae78a8e2b9a012c4bf11220092724c3e50061391e27a84f11189391600788229c870bec1ac4e4186720b7a71fc71f134d38f611383849c77003400888229c7301e40c94e378e42256271ac78f0ec138861528e209c6710bc3274e318022003400780189c5f252439189809697152c5a54e2d8c5e23b2710c4fb0c5e38841c84e2b82820272714c04d078a12e210bc217044d389e287898f0979389653e87929c470f742694e21952e1b4270fc9b911ea244453289b09b5f16846d74e1d842a0b7270dc21b044d133626d8489099a375a70cc09304b5385e2a8852e9c2b0c8418f804c9c2714f429c810d084e013264fc2fb0f7a212c1ac8b6102ba327a708c72305462e060b18b809c1f0c6c5e24d198afa3462706c2a9159d382e70588c3051622fa705c2a305222452704c8d10546254a570c5e915c2177a703c6ff0dfa161460a4e058646096437f8aa3043e117433d43918e4a0e42701c1a70c2538060d282589bff169c2d4800e9bfb15f45754dfb906637e63d682cc9bef0c44187804c9beb1c0c6f9c31d1be30c6c0264def8e021bf418e874a9bdb0964595825e9bd72394150894896171a7c5854de984120d5a6f3c6a50d52241a6f2c27d04ba2e6a52ec523111e29726f1c08b1a8d37864d4862b11d933be4d18547132d2c6e58d8cee99e32c6c6784acf96362b3a67dcb1b19f522ce58d88b299ef2c6c67b472d96361cb2003cb1b000d303658d8c0c982b2c6c60a474b96361d2a60ecb1b18392dce58d8b728d372c6c34d4ab796362ada537cb1b14dd2e4e58d8b9294f32c6c53c4ad196362b42602cb1b180919e658d8678801f2c6c007400d96360032008cb1b00212e2e58d8b8a97132c6c5c44ad59636) (q (ReplayFast.packedGroup 6 0x24f27a4ce15107d02860d1860b00aa18842418ce3080e18dc32080a113713d1e4e489c31e8601f47a2c6a30d4223fa7a1c9311d462ce27a0c9550e8e24321b3c36706d2179a79fc4f509b62322050c0a10d7a3ca47174f3d8d5e2432794c72915a938be761834a9c4327241ce8711000e38847178f0b93461c944aa4e2f9c5e2efc6cc4e2192e21c944a34d998d4236645874da1967225c447188c71c42251a050c45918ee1aec794856f1e161af405043638e563682050cec306961cac2f3817506ce0d8c12c80a09e773cec79cc7130e36255279bc4db16713c2e35d8f290a8a1af478587110bce3ce41b3817506c609847878f370e2625ec4c58929121e132c46a4f399e723cee4ab872113813ce638989ba9e173b0c76c839d137a3af41a5872b0bce0d9c0ba836304c23c2c79bc9791312249c48684cb11a53c2e75e8de51d7e3cdc4198a631e16261427484db118d3cde3788f2510953cae155825c9e533b6422c8545073a164c74289bb139205040a189bd1d621a744198a6314f61bc412f8f0b8d3a2614587890b05e224c2773c2eb128d068e78e8055034605642988481002e229400841a39e163c7402a84590f36068c2038f290ad212dc2b98ddb076a3cac7998ee71e6d3cce6188f3297b307e45ec800e9e6f151479a4f3382aa05447964f2b80aa3c740d18f29076a376c2b984b70ad2101c78584590f36151479983431e563cd65e98c311b0200346e088250ffa1b7443f8c329e671af47978dda9d9721dc7658941134a255c4e0890f11aa0ba47084ecb90ee3b2c49b892d118224fc47c82fb1c213b2e43b86dd1e621bc47658a7b1d062432798c2f105d623ea797cc310c9e14d41a58d891e5b01cc0274f2b8c762f4c6bb4f298662120400a8364912b2efc44a89549e4f24e43c9894e9e4b2a6436589b4834711640dd82bf079215d42a1801503453c2e35d8f0b02b21b0c1a94f0b80aa11643cd8f2508123c2a792c45903760afc2ba84b11dfd3c8e70a825a9e3b3b944df4f0b8d86134c0aa83529dff134c6c185429dc700440078ee29df700541cb83649dcb1ae44d9470b9d921c2a74dce9b135a1a944e04ecb8d9220cc53d86f1134a255c70888d486cb0d942a14ec380a605442198542905b16c4008470b94f61bb44de4365826e068e0a8811680ab068c1b280550e1620b41de8ecb1d863c745ed4ec38e1a2f6e6d38e12905b1c2c02a81a31dca20b40ac8f1b17b60edc4114bdb9e420d9254bca2d104521be67c825e8e173b943858ecb00aa20b478d836503463bfa416c05506ca068c6908a2d1046068c1b28055145a34840288ecb1cf51ee614586ca8e170d9431fc3310c9d01564378055077a068c76583650c7e229400688231d960d940d1863f114a39ea31fc53d06de045c0238d3280ab0d9443781a3073a188402a8159114a3c841e0863f0f72360437e8ea90e151ee60ac800d185a004438988230b5b00346168011105e16b42cf80191e163bec45a405586ca21bc0d1839d0c423484790840907fe101c32083c10c7e3b0c1b7882f005a1ee441284d30032015426d8c490dfa3aa41738c150e2220b474c8a971cad0dbe5ed800c80ab20bc414805100aa1ee441280190d4e136c38984890d922ce441e855b0ea622d42f085df02ba0dbc41682eb05420d62790cf070c9d3c7e2168e3a90df068c1b2886f1d963c7c00688af1db63ad407f4f1f83460d944378ee51dff03fc1da88229dcb0d9476589fd1cf503fe07f864e9d6f14e429e82bf1db63ad25bbc6a30d3e241a4fdc92105222332437c3311d6e21bc452853890df0cc4437854086cb0d944fd870305ae39aa4fdc1a31dca0d944fd83bd1cd6045440e49fb9dca3bfc5bb86350c7e3c1c4df89fb1aed2dde0d183650c4226fc19e8b769e3b208c78dc00d08ce344a782c6c91066298c6b489c4985f344c4114b779dfe0e7461785b10b3e16b45bb8d75002200346c08e31139222d438b882f1df712247474c2f9dfe28b477b8efa86cb30bc78286fd06ca1c0a78cc9c31de21b2a78bce1516593c5624489869e271bc4788c55b12ed3c3e787897b0d5e243a787c6a90d4e23fa728c22f1ca13c3675f89c29e0b3c144df4f0b93921674008800d1c62136c4174f0989ca136c4ad4edd9dba2712783c44d072e0f1a782cc2f1dfe3b9430581a30c420d041028f0507860f1473580f71db612f426a86b90d621c343848f030a7210cc2308ef702160134324822504460d8c2f28eb39d662de44844f0586823b6477f860b073a188435c86bb0d621c3438485390a7a10cc226839708c203dc76d83c70812177c74289bb139226f434e8eb11066298c3d68f03133e261465e893111fe2de45554f039c2a097a617ceff185e0d3a775ceeb128d3c06350869d12f5214e04680728037006c4294c2f8e1a30ba77fc05308663ada77ec22f05d20b3a77cc6af00f930be35e8c2f0a793b967728ef9067a26fa77ccee5034639ac08a8ef71d963be41a88efb93f6004440e4ef9868e26fa77bc433072e0142385c70b069d3b9677289be9deb167471d4d8b9b1623e2778c92b050a2442772c1a31cd6054477885b11dc93bce15c825a9de33bc473581511db614e422683971d6a0f22778c1a3137e0cc475b89fb1dc93bbe38b8dd693b7276c493827f12a9276e4e889da9ddb251c14589189dd7) (ReplayFast.packedGroup 6 0x68e76585d503453b2e1e58ec38c7a26ca408c811137d3b06109825e9d0726c434f89c29c8726b4356890c9557250c4e28911112e2aaa708c107022236e66c8804c98ef14e463b85409b3714f475b858d00de3646618804e99c73b6c12f4b7996f2364264fc19b11b531de0a98eda967f14e40d1833095c7232427288c489df268c46984ef12f127464e889db11ed225620484070bbd1e6e15f83c908b214e22ecc573090117562d885b31dc50db60068116868f38546748ba107010b5e2b48480834714e475b8053086503be4dd8b8312ee2cf44d040a197061bc202ac05513d203bc35889be80ab03bc050805508b2068c16b860b18ee369c6ed42d78346015422c80ef01421e6c1e484070c7626e41a4890b1aed068e07781a30d6230020d1c05508b203bc1e4863b136503be050805508b215140778397072a27a444a8b3f0c160edc1de82d7142e15b418d8a7900220f3c1a381a30e6e0db411182db0a8616547a24347905a11aa16bc0ef167e0ef41db860b014227a444a8395072e015422c839d19c615bc02689bf0ade00542a28621068e0cf441680110a860b6c16b82230d7205dc0f387090d763a2c23580c712123c3c04f85d50bb203b44ed8ae31e7225ec4e0898b1c8e3662571c9bb1d8a2a644de8c9f0d2225dc57188d0993f327c4a94ce38b2604346718542967f03bc4f48895072a0e5c02a84591b3615a41da83cf167d36864bb8987069a26ea6cdc0ef112a3b4c1ca8397167f2cfc671c82d137d2f4e0fd8654967f11ac00848a597aa38ea44ac1591d8503be02a80a101de376c1af805501de376c2b984b70aea15a414c80a108b20d1c19e834902f6229430583c310de3b3459f8639079e1aec21083e917a62f64485800d1aea22d445c87951b022094011889497a710841b38ecd0c4226ec36488311406242449289db00152cfe07788a507861ae4324436786ce26944e0872312ad229602a80ef0142376c22c88a50791242e2d88bd2914b204431e8da71365225617d80ed1c21204635c864686cf0d944aa871d13450d9638a8717129903be02a8481090618dc07789b886bf369c4df4295869a20ba13ac2db0a85068e22c8f4d19f6164c00383690e6d03be02a84810906190431b84070816182c14c80a108b20e7431086bb01de068c2b78da70099068e19e8177167e09d41a38f590586068a13aca171b7207ec11141a393920d2419e83470a8a164c742810d027a150c688842d1d8e00346168e31105e12246d040ef88b215141ce80ef0b3e15b41a3833d03461c242f3815d04ea3ce44bd898b1382136c5cd8d9884eb3c3c4de89bb17363afc41e87531216390c4a941a3867a0d1c67c8cfb04be0b2438480e30bcd03be240833d06920d1c22c80ef0346285c18d870914f1068e1618593034604f468841a39d0a26f478789c913761b244198a63052903be22c8f4d0b261c2400340a180aa068c05080ef06be300413a435f802e0d944528159002109d602a80a106be15a4298827486bf015407781a31d26120a1a7c98d069b122479b42998962338a13ac0ef0142068c305805508b215143108299078612dc25885731bb6077413a834d1e960d4c0aa814b06be3b3426f8639044a0f9c39884d30ca210844888213070a0af47418a7b12862abc4e2427586ce137c31c83cf1e662f641a786c3055e08941f4827503d6008c5e9800c89bf3b340ee84de86cf09bc12e42998c1611641ce86210906338c1ff86370c820d2c14c835302aa134c36242998a8a1b0c14c8f4686971c440ee8ad51ea90a667538f4d0e6e3d5a077c0a100aa2cfc35880a10346182c02a84590a8a0e7431086bb06ca03bc2b785690ada120c671840b080e18dc320804d06ce3c3c35e834b02aa052c1a185e705861c440798895136e3c94425829909963cfc4988aaf11fd132e49f8aaf12190a6644a8f2510960a6475f8f431ea21e4c4a3434b86962f6439583630c9e10b46cd882b1c62003440884cb105d0d9e35e8ec1069638541b382589d83052c38485e681df015405083650d76068c2a286211d820f0c25b84b10ae6376c2108f2f1d9a1af435c86491d0a03bc1a18bd90c9e10b46cd8dc1001a360417888250dba362653f8eb081df3b34310834b1b123b2c0a580ed03d203ba708ce1110213cbe02a80a106ca3b046ed84b703460f0c22c86bd0d7219247a48f2e9d831aec05081a30c16015422c86210906338c20586370c823d6422c85450d7a3b041a18f290b2604dc2a1842d001e00343ca8c2d1b8220ac45a8d81060a20ba760c9c9073a0b0c1a58d89029603cc7ad8e211d821a2c6d08f3d12f13b0644a89c91e4a1ef4760893111c6251c3a388fe9d83225479287bd1ea23b0449f8f4111e13d6e7428f0f1d953d663848f4d1eaf36f42c94365802a10bc1b24f55934e1c944ac4ef9928625f477c89109e8b270c7a2896b166a269a7a9c56f00993d464198a63161e2612386cf4f12790286050870d137d3bee2cd8f4d0b25028602a8efb01413d3e557890a853324fc48682f105311fb612f82590556027214cc979127e23c4469890d01020a6411787ec9e9b05040a1825e814302844df4f4b80a60d4a717c2a904b9028605086bd0d761ac435c80550ae612dc0d183c30ad211642a286211d0a19242108e2f1e923b344dd86c9106629ec4de8909155e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3670885af0a792cf602c889514d7166c36247078d821c1c02c81a300aa2f3459e8649055e29ac7398c5917aa20aa62cce110a7a19440ab8213031609ea59ec2e71dba0e7431083c30c820f0444c8e1512fa01f44e189c511ba24dc47c829b16792f363838a6b1ce628944158adb8b42384429e4a6b9c2a11343274a25885a167429c482b8ca2003c10981fe8e0f1b0419780590346182c4158a250c9238bc09f8706944b0e7431083c30d86241644c8edd13923c144da482b865e3b4402c87330346182c41583c70c9238bc25a8c77027e025c216809b15c120ae20484070bd204ec383cbeb0665016677280590dfa1c1c02c87030a7a14e409a844d009a084c6e24789930a2c5446744dd8f1226244bc84dd11a51e2679f896d09d2231a077c1070099016602c85b301de324c29e844d1c2118fe48088ff197a2412077c5b300a610cc29c40598346182c02a862100b20f141e180ef0b3e14f476d878909aa18fc4fe809b0d7a003410181170e5636aa31fc59f0a723b6c07b8ed910261ae435e87110e5620ac4de863f1e62242417d892c90573b6412f82e7136e18fe31f869d136918fe4dd86c9124620cc3d6893d046a2b6a2f7c267124503be07789fd001a03bc35c89fd0943003c4024203985a37046c08d751b9a20aa0ecc5ef10b103be0d1805907860f1424d860b00aa188476c8e6b01ee3b6c25e84d51d0a1ae435e86bb0c9214840648d5d1d9a2de44dd86c9106629ec48489bd124a0a1453580ef057a076429c87070586013408b8207044a017c101837c858704d45e641d98c421b244de883314f6192476c860b00aa07640268117040e0894009805f040a088c101c2e7108e1bc41e68661025a31620ecc60b026a04c410181d906f503be197825f1d650166077859f1132068c305839d0c421aec35c85390a7a11347838edb0812102c2038641112a1784388872b0262016402681171b060324078820700be09f435e8c5b137a0b0c76c823f04be0b9c4da86cb0c7e20cc53d86f1116a3c5425048b59262329448c44a189423aba31fc6c90c7e20cc53d86f10ac6159478a8ccb003a2894042453f985a003c45a8d811d1e20ba077c39d0c4203bc4fe8e850a7e316e4fe8bc18a7a28de007865106da011c0ff453f801e003429f48999d7a3c044e0463f9232251c6e389308b5b26042ad896c8a7f16c42d6882881df01540d180ef073a1aec4dd89c91d0a188478086c91076203c4198a7b1db21ae430586bd0c7e10242058641078226f44cf8f1305ce226421988130b62071c29e8edb1cea3c0c101804d022e004c102822306f203b429f8ea3146e0bc447f4203808e042c101818d1ded226617386bd0a72150463b85950e0e39d47818de5113205742e5855b0dd624c463688fe91330dfc07682c68c7f3c1c1e385390a82012444c40ef8d721aec4dd89c91d0a188478086c9106629ec35e863f13aa03ba409c4330b621c3a077c39d13763a143108f0101de26f231fce851db20b9c4de8f13133d067e71a819e8bb3332c0968b3885af08d449341a38346176416b805318ba10cc21382bf0e0629b420484070dfa18fc39b85a1178214f231fc1a30bb20b5c62e8331057e102463d80530866109c2d98d9a879b1a8c40986ca85af0b5c1e68d8b1372068c2ec863f0e060b5c1e68eb70dfa17443c48c77084e30542ce871105ce3364006800f1b821e546168c5b0f3e1ff231fc63f05ad0f3616b81a30bb23bd43228409079a31ec76d88af1e4b003c00688049e1f01b401643cd8bb20cc41e685389dff1a7c4b94ef585ae068c2ec8bd50c7e3adc59fc6bf0d7216f242fc2c910bd22662d8836c85af26fc0d185d9167e16c421985410e0604d41b642298ab6267a0d1c22905ae068c2d0879b0a7a10242038bc08347068c1148d8b1dea068c11482d70f3614e429e8409080e10b444c85e09d0f0a1414e88be9b170b5c2cf89fd0f3614f420484070bc235360a3889982620db2114c1a31132336411489b88b77003c69943cd89020f341988049009615042dd801303fe194a114c1a31132336432283ff080e242c1148b818b6635da114c1a3113233646c589c30c8a1e341df83ff08120e743108e870a8a15d425b8ddb04522e0474289c3136e3a6c5da8d4c9b23247c270891a970306bc7178b8084533bfc269842d117202f46c8417b845203c415e817a9b17068c44c8cd90c8a1e341df840707fe102c1ce86210d76362c2a284b71bb61af47878f349a9b3a74419881914f635325c0ce851d3606bc12f825d1e060b9c13e82b91d8a21dc4198a7b1b0a255c4d28b8111a9361637986f10dba3612787ce85136a3a6c3288c311c22084c108820f0392013c039825f03d602c413e88770d9620cc40c8a7b136e353643d89390cb635346194ee38222013a765c65b1ab5362e0d1889919b219142048ecb0f19336631e80fe9133068c1ce86470c7e226425b8ddb0d7218846c586510426336244cc1a30c96191c204863f0d7e0efc1ce86211dc61ae46c584bd0122026444c8c310099362e7428e9b138a01f44e1893911ba362c47c8d850c020a6c51d88669dc7068c32584090c7e3b2e1df8e879b3612f2408cec91d360e7419885390b3e3a144e489bb1b423a744198819137a3a342fe86951d0d068e0d188109d8706bc12c41a3937e068c22c8ec30791) (ReplayFast.packedGroup 6 0x16435980de82f327140bc894281bf037c4dc417980fa1aa4488415b80b2300406fc6b100b101b64ba8229136d016631081a30c16016414c80df0ae615b424183ff0c82056c1a589c30ada15cc77c856d0af2285c2b984590a8a0e7400383290e6e05e47818259056a027403684d30b5616bc006417993923c0c03a863f0d4225f20adc1a300b2037c2b984830c8218dc2b68545073a188479486bb1c4226d42b98545130a0d344ba40df82b6270c0ad81a301be016431b84830ad23a1425b863908b2182c0bc8f0300e105e62b48e850c72151431081791d9a29aa0bcc5690c7218dc2a286210d7e10840918e85138a1b2444b883314f6399c3608dec82b71ae406fc15b1dba037a09cc8970de1037e4da815b00b20a6422c85450346182c02a862101be120c3248575096e376c2b48731038604e41128f491d9a05e417389c50c42225c378884b15320f9e3618f1882f3174c1be82bd02f2229c0298acd07ce134a09cc123027228dc36586c313a104e671781388387108409186c9038620cc7a48a7b136e225c40986f083871084364883314f626dc205825f1169037e14c84590a8a182c1ce862107fe0f0c32088990386037c5558efb1c2a179c269814100da096406d809c955727143618ebf106629ec49d8a75955e24422f3c4591e05037e44c840707fe0a6422c85450c421ccc5358efb01be134c0a0806d0b26027406c85e694d72efc3658a37906629ec4e288b5912e1bc4798894281bf101c1ff829908b23bec26986c31e9a09742c982c901be179a31fc6c91066298c253897c869f24c41a689328587251c1a6894883870d3c4be415b82b63a144da805500b2068c0ad81c307861aec25b84590c4219242a2842105863d2476686c9106629ec4db863f10272424178893a8c7f1bc42edc6dd1275102e17382130de2194445142c385861a744db42c38e7210842a286c9106629ec16185310e1d0b0e76c80a11379070e22c85450c160e74310859311321aec4e48e85038627044bc89a313122e143f5884b1e9a132a0e1c5451e861b24219883314c629ec5578f4d0c7d056e02c82990346182c02a86210ad2120c35d840b07fe101c320815b136905de05b88b882b7167c0ad87110e1d056e22c856f009a15a444c859f0a8a0e740e1843302b6179c35e817706c605bc26e8f430d9220cc53d82c310263d3c67185428587242c5ec8e31001a0a520bbc9d505861b2a0adc5450ad2167c2ed872b02b61af40bb443392f60d344c541779db222644db80a110962a644ea86ca82b722642a2890b02ee088c0fc815b177e1b2c35e82c3916a0d344c2415b8d7a193c29a825f04b23c3c164815b0585070e2cf870f08b215bc026821305ce15a444c859f0a8a176c39586511db2070c35e8543137a39d4378884b15323b14365827d01e5070e44c854508661af402989bd0de2212c54c8ec50d9609f468840719286070c488405980b201c44df49058f723baa038cc59034601640388e930e063c841e28c15128624441178b95114b1b04495488995c622c4274895c8ba3143c68745bb937a261c4d08cbd12ed094e1298c28865f01d412f4169928224dc2ad893082a7055c0a9407180b201c44df4153829e14ea0a6cc3f12f9048e4e1869d138901c602c81a30c16054c03886370c722f5479083c5029a048c35f85bd1781048e2df862117aa04e424d8edd0a46003c0b48ecd16f23c344e289c310662e6c53d8aa10f5a07645bc894312222aac1788aaf0246316a0b4cf171045053631081a300b20cbc0a980710c72015431b8f21078a04e456d8731029904e659e89c280e301640a9832f0346015431080710c923c841e281690b76174439885d30d8a222429e84cf097a04e402688a7044a0af41be48899db631f45d045d3998607941c045d18b761744535853c8ba33b6c67586c48b772f343624335812a12f20b4cb3d136901c65ea805503460164197864102d201c439883c11e4a053670888890702053429e407180b2054c5358a250346016403886c485870224101407187822f341ff84090a7a134c038800f005905a602c8153136e188448289c282a70cbc02c81a300aa0cd436086491e42054c15783c50ba21cc4661837d044a01341618169115e16ea2e8c649144a2b6c006800f005a00bc66741538ba20cd419780590346182c31086491e42137c1e285d3096a28dc452814d02ae054c03981451b7128de29e8539085a384451b45d3897a01d436189b5138a174c383c911052e25622e9cecd08423b7436488331542250c4888f3116a9174602c833503463c841e28a2515b638ea26fc2a904b10cd602c8e9303450cbe02c81a300aa1884383832f18b218dc31c83351e420f1470a84de866b0b9c76e85230b7e3c8424d83c51c2a3b345bc8f0d138a270c4198b9b14f62a840ec83350a7a31ec25e85d30ba2143c1638c5b14ea0e0a19ac135066931ee09f833597d60cd262dc8970dde1bc422486630acd316602c89b8865f016438382e71dba068c310832f0c722cf449f88f11382255449386dd10ad2cf64e28905967a250a415ce2705910cbe768870700b224141e3832f1da21b145e6882b012212f4267836e967b25646e6892a9057337c457882a920b3b4402c87330e0e068c1ce862108120ffc1e18b3d120a2f3462c85ab1055316629e8ee109a5)) (q (ReplayFast.packedGroup 6 0x13661878e1c8867376c29e440992b6156c4af43cf8636285a1a2c345001d0f2e6ed84c0878f0f641cd435f822a28b45f382df0a86376c14a8143089e164a1a7c29505b3179420685e2858f0ad470c42c3801a30b214ac56b1ea508162b484b883cf1b24368869d11e60a9446a41c386021bc20adc4b90982025c29040ed836a21ba068c5e709da0f2a02ac0190d66006435c805480b30044089854280ab0b6402a856d1dd2006416c80550ae6034402c86bf0a8a0e7431089e91b41034616c80550ae615b450b80190a8a0e7431080d106622f4c35f8ee91b41034616c80550ae615b400c85d508b218dc1e7405594d60b6402a80d11bb6207406882d913be376a068c0d105b2116400c85d50a8a0e7431083310d7e3b743c6856f009a2f4c6d040d185b2015406888b51bb5034600c863705b2116451b83c68033242c00c83310c9e26ca00cc019013f1ac44dc40198032056c4f481c30d7a00640ad83b700aa0b642a285d512160a542bc856d072e150c6c18015022e051c35d8f290c92272428d80f7142e005c305839d0c420814408870f0df23a2c111809f03ce03b4161897916ea255449388d3121a03444d142c3939a25dc1a782c310660d3459c87ad12021a4477e42958032056c1db8397002a242c2ea82d908b2151402a839d0c42150c09b8117009a164c0a381c30d760a545078213041e0b1c3958380858f22641ce86211e7610cc1af86bd058d0d7e4bc8967127e25544c484d90f250b1e161834f058e1e4c4eb8a7d12090b1e161834f1c4a1b2214ac8991db21c3c388872b0d7a26ec21989230586028453e87b88387006451b815a80330d7c35882d900aa006450b8e0f00aa0b6400c8a1717ce14d414a80191216101c1ff82d9142e0c6c53c87110baa11642a2805508d6070a14ac01905b215b448585d508b20f3a00cc35f1216175416c845900aa0e743108a970812101c1db86410d76006414a82c70da6164a163c56f114e013214ac545052a0b1c14cce8505310b1e6fb856f009a1cac35e836305ba0b1c107837c952f0d7c48585d505b211642a28055073a188478386490a8604dc026859317a61aec14a872b1bee2ebc112838106fa05d413e84dd137636644c342959e7636820e1c3b7073a18845a482950c820edc204860b0d8620b45d481c2879f3c1c1e383cf072a150c235811300210d7e16c845900aa0d7c02686d3821a33c214ac29502261b4c0274295985a003c14a8e3093bf2f4c4df490b93be1ac44858a6b80b228de1cb8e6c92170b6402a890a93bf0b6422c8055146e19141da89de946f0b6422c8055077a277e02c89b31bb62f4c29a8cf0921726fc4538dda916b0ef402c89bf114f20745e9482d806200b4269481d8a6a2f9a409c2130ca90b866fb82e090231c4416c856d0a8a188456a8e210c723c2c325c71f133d0a6644c89c90531175632585d5137d192e4f4864a8dab3b7c77f8978886710cc4e046d383ee0b92325c2d908b201542998cf100b118fe48f855b123114de78889a085b30b6429b83970a7118ee2ce85a1002118d614789188bcf256c27b89708a6f0b641cb8c5d105a0b641cb85368b7738dc4e1453f8e060ee46f84537868e26fa1e5c4f112bd0d2e4ef828b051e237a1a3cc5d17aa004216cc34b068e016402a83cb05b20d2c327805500b216ec1e542d985b2113416c853701d20b940fd804d027e201429f8f1a8b7714dc16f42d98a820b6432a453f82ae01ca1e5c34b17b601621a5c9b3068f0d2c02c80550cf20d2c02c86b917aa01541a3864f089a14dc16f82e50426013409f8e3b02ae3cb21a3c0590d722a5a0e1c1f7031903a60fe82e48033016402a801901d2116425b8ddb034733e45d2886e81d303a436980e90d6603a402c80190346015425e81c3057e12f404885ba8387024404c853e8347182c1e286d519f503a602c80190346102425a81c3057e1e6c68983470c8a0f2c40e80e90a42192c0d28d5c8ba70c3467443cb98ba2f5435c80e90b790d1e00c81a30812016425a81c30f360afc62e8d130c69070e30583c510dd068e00c84bd0132070c02a8059198a0f2c1a3809103461e6c15f8c5d0ba6014459f45d399fa0d2a1a3c0990c160f1431c86c10d7233ec67c804d16561cc416e82df041e0d1a1e5c019097a024404c805900aa174c1e283ca8387015402c8019097a070c04885e7057e1e6c62e86358b3e167472245e7897a024404c81a3877e068a2e9c6450a7f0efc1e5ccf9009a0b740fb88048387024404c83c5034733e402681a305b9006602c805500321164240848319f20b7c08a81c281d3133c29c40df84be03a412c401980b2015406f8d1300320f2c29f863b0b77201467e89b28a7f14fc1a5805900aa037c68986b919fa208a29fc01900b2331402a80df1a2618844028cfd137e1aec408440b9d5a25d200cc05900aa037c00c86351366344c67e880487d32714353897c8033016402a80df0032193c1a5c6b9137d08a64b184e51309006602c805501be39b402c805501be344c66281c3078e114c44c839d0c421aec1f482291d0a272400c829993761b244198a630b7500664e4890b19fa20bc00c804f091214fa114c05501be167c29c41c38c160f0467c886f05ba0b7c2c681a383f607dc40e40df889a0cc467c860b05ba0b7c43781150b1a07ec0fb8ef680b3) (ReplayFast.packedGroup 6 0x3074336856f0a7a04c4085834f0e56080a29dc42d09760a5429c42d985b226da28fc2951b5e14e216cc9b900ba006430582d30c820a5416c8899144a1aec29c853d084e36bc76d809b009a30b409881350e56178426a851f0c423a8429d86091cd514ee364883314f63a8432c8cb712750b6630585150c920b4c6ed8433098214e4213858c85a706c4615405d936e26cc4dc80190d7a017434e8621040a2724364883305a629ec30582d90a7615140b485390a7a109c75086590c1230746ad810702663c0c3ca453b8d3a176c37686591d410b6634e862100ba08144e486c9106629ec00c89b90c161ce43878ea10bb6196430486ed1c8e3a042a282e7121214f4756825e85a710b432786590f5a29ec34e85db0dda15140b4863f0a7608d407b82d280bb006434e89b90d7a182c31086bb00ba190440e883314f61e3475182d91db21c323c6c60b0f1a26ca386c5450e1a376a3c6c2d918a614f420684030f190b662ba8ddb183a30ac108865080bb26e416c86bb00321a7435e860b0c42192402e89d907d61b244198a7b109215146ed81b11856185476c8e78909327640ad853d1d462de407b8eab0f1b041c60e885515b6384216cc9b90032182c0298ea31bb6151434e86bd0c42081416c86410f1a212c54c881d8d92204475f478d8d3a12ec76c870d8dda196430a81b50e1912ee216884885b31a74310864913b206c43648c2b10663b6453d8bb70dd9081635d89b8803326dc4dc8645040a006416c8e9b0c4212ec40e86e99c8a35da25dc9b9003226cc4fe856b0f190b662b48a71112a0b640a384ba803326dc74d89b90c4200647368a1f138d00664dc86bd0d762dd41028e9b0c8a1c3c43f86e90c421b2c762827d0032274243fc34310fd1ba64188a03106629ec40c86211d6a21fc0a8853d0a8a36145b78e310d1e1a4c36e86e915aa24b4499891318be0a2c51388f9116a23025bac0531d6e15142b8878d1d36188476c86771d921bb402a884b15322dd23c6c42d10d508164db89b90f1a1cac1028e9b0c4220764d489511276373432d8d231246212c54c86c310390cce508821306653ad649c894f1b9a24826c8cb6f1e4d1e363c689b69ac30acc791478d840a3a6c4dc86210d7a1aec3c68b75143f20cc53d806d935224ec036865b0dba1bb2203c12b00110db62138a1e840b1914203867700aa08144db8739080e19dc02a8ec91db23a6c3228647137218841b683430d761af45ba883314f63b5c37682e70a8a14f426084b9028e144c62782b306f6077c12c4b759d363a745ba86ca86db101c75a8eb70aea15c41b64b75902221cc1428d90880f19145ba850d14e215a46b081470bc2101c1024d618ad23ada5bac9b71372191c3228e9b1d6a1ce435d86211ac226a46a8893b0cb63a7436e8833186629ec2a286ef1ab614f429c82e71212109c1598cdf16ea2e8475ec22506f521fe008800d1b82003c3fe86dd10fe30cc2a28eb79d6e3a8a6b0cd610e713ad675a89b2897715a4538850d1db612ea75ac42d17aa3ad44354e518dba394275ac45d0a713ace1a4835f009d3abe29e8d4d0bc93ab60a88eda9d4714f476d84c09d43194466d86149b1710b46c54e8f8dba37e2739c97b09b6262a733c00f00221ff23e0c94f133a260c4908e6711990db61b680110f8139b635d89c89cd70ae41304e6782c6333265bcf31196d0d1e21783468797011c1e54b7596ea0132730c0931de5391e37986ef0dba05a2722c3430b661c3a71bc51d082138c64a68793126d38961738313049a08bc4a14e21812a351a68ac65d0eba33441278c190bf612aa507c1fb1a2a283c4114e1d80f6282270ccc77098138364ff85791be328543804de5989e12f26dec4fb09ea25c26dcc8f9053a230268ac1fb1a2936ae08a80509b53144c25c4da1873a18025e7c10d179e2f02584c72f1611366e3818ef3012627fa6ccc22b0821365e6de8dba9b1721245ca4d758cb6156c2768b27186639bc419869114c629ec25482470de535464cf84e11309006666f8097116a00646ed4d1397e2337c7308ce89a0b25cc27a88cc99e30a145794ceb83fa0632671c8c111861e4c46a4cdf8a26343a00ccdcb003108f660c823d0e751e663cc8832893f2064550849f0ff53366009809c956b2ad44194cc3856606bc0f54c9385d20a5c1ab4c7b8672316e6fb8b3c874f0e9c34a8d2e95f7129c252808315f5316618a8ec2987f25142788946985b0a542f281310a7930a615e817507093006217884897cf24ec3c9895097b70d7c6cb800c979b2f042138654978336a40264ba999fa2e8c5d2c4271bed2e566ed8e12878f10bc1e34b759bb60f2c04c8eb496ab33e459e4b498a7a34844eb84c11c223a8259fcc150e052cf616f82dd021a2bf2595c4490bf92c9670a83391a0a0b7457ec1fb00992b8e50b8e1295b7109c22f42058a1a081256ac621073a2c9400c4acd84223542557c56518de1bc2555c7cb07592a5e1ec803094d7391c46384fd12b528de49784f1126127967068ed109bd22ee15082a31175277e2138ea893af024426049cd939a06d450b8c48939b19a457e8c149217236c72b8914920b15942b1875c916b144c4f248a7816600b240ec9751bae2612408c4d51392279443b43cb81320f2a369c8dd051e244a305c6070031179e6fb8e408bab20cc53d86ef1389))) (q (q (ReplayFast.packedGroup 6 0x130209ac6bb1e5e1ac421081350d722e0400c86bd12c6242449d89b71e8e248c31686dd171a0a14423818f0cb2196c30889a8840724ec7a48922826b1ae45c080191dca15cc29e8d210a72080c09a4f2f97023b9435c8b950c163d6c19e835f1e5d3d6e7728b81172a182c35887398e723b945c086b90e1e0d246c58d768c1715cc338831b0e0504d62b9860b1a421e6c1e281351c8d1a6e394869a8f6725444db893b0f66248a568cad10d7239327acc1ab0c213d5e4188a0312762dfc4914f538e960134381821d0c213d463948ad09e9f212c54c86cc9e970ae46e74f4992a233d44db4f4792120bc44db4f0b8c5a258a5b7cb6f1e152e0635c8b809e8b382c3664f438c5a25827a0c62513593cfe31189ae977f2efc1e64f3d9316255c40a892880ab181c02a4f378e4e2b4279ac8eb051e2482140c9ad138223c449f8927050224324f7c9ef00212d9e0b58b668c5718a431588e09e670bec1e6435982c20d62798c86f062a08441714bf997f23022797cd770b6316c46c54de58866376c6f24f2d811612fa794cc7709793c9e15f86568f571aa43d5402f806200bc30f41e98a8614e409b81e89e4b2634488892b1566235a574c97d15d22632791c7531e452f7e0248bde9e470d5c4ac49ef87c627ba790c907045a248273bce77117132ae2448caa804f087c0134f1b83f6307432a4f179d56183c228804c9e2710b45214d63845a358a709c2951c253aae309821f0c1d0d7e755811306be03a40274eab80a63aaa788c65b13612c8e1418b229e1b07240f94f05808a1f2c1d74c09882e1054229822a80db01b44db478d8f1a254a318c8ed0c62258a3c6c9a10f1a30242e6427f84fe0a1c46c4f018af2285c3a58e0d836218420ddc45b03750f3e70683ce9dff055c45c47ab8f561bc277dc42d0a813be611c87429def022405880729d8f058c46b4ead9d663ab46bb4eb3801e3b1c7594a3f8cfe342451f45b38b6216cc006467d8092011c33e4ef599f233ec12d81b5012601325e0c66b178128be51783509dd7185402a86109dc329ec50543cf8dfa0f3c37f4ed19b023ade1a48eb3822603a4756c5b31d663aae2178058963322541254abd8ab6298c53d8abd19792c564668921162a2c6440a4e7f8dba348c73f86ec9d03042c0a247bb92b21eec46b4e798cd2391c66d8650970316c45c04ae995d2235a72cc8d7162a24aa5ffc27f166209340ca8bfe9c2f115c115409f813e26d26f3c225036234aa6b1c6af1ac50a4e28b816d0bc50686357875d0ec21cec3c7807b049a094414981a09b931abc041855d0951371e04184a899e71aac6794af58d4a2bd265bc71f196d2f6e1fc8bda82f700ec0bd4da38642372265ec4d7197935d615c8e5895bb122c70b4abf8d422afa3b1c72f0ec62b7453642c18c8614641604d15996a368a679c65f1a292bee3578afa95eb199c57a449f8d5a127a65bc6a51ae92f6e36e8cf2979f2f3c0264b99822a2f6a0bdc51302f5228e65a8b988047008c65b40a19146028267ac28b1b8d22de0d988b6908332d4420481f8c5a207a40bc68d102d1b9e34f8cf48dcb1b94373487b9bce21ea3ddc6af0f75215642a8a7897ef1aac5fb41a38096068a65ec6a7197939be3118e6e9c2f1b6c70b4d8f8a8e363a6c6c22d1b191b5e35786d69c4315d47104cc3844a330a562c6a115892b9e2458ae69ba311746e8458d8b3e1632736c57309712dbe3908b6e93b708fc4ed4e6b854e2b22444c6c711112c6e1108b1a9a570af46954e67810615745864e478cd21842513c6690c1e289c30849cd8cd227343084e458f12248a71bc4510cf5387667b81b31b6f07240f84d958366137a67bc1ad19ed1b6628c8d9485830b0436c4a279e0e213e66d8654902b08d41448a268267213c3a98814813b01bc099809c9b330c846db4adb933e1c944a84a7994f22b6c60a4863843e096200cc09f00310a0614088629a13117433f4cb7806201446cc4c9388c2112c04d4c5f875225aa616c71b1a452ede0068e669727061c0174b7596ea268c392853b12a92dd6390853b16dd2b462b98b9280332b4400c89b9136a16343254b6f8e3e2532595c71f13412b6e33985770df92b564948715123d2b464da8e4d00312a3e140890c943f02a4146826a803300644da49d19a423b8c29e4895810638723d9c2350dba0bac3d98d2290ff19d40d5861490ab285c37a8849836a185240eca8f0e051e564c38a2711a11e364d0816311a11c360d98e2e8c1715cc75145db92a60a2c4924019803226ca0f4c053002a10a408b8542803300640f486470cd2182c30a89cd15fd04d6624853d043a04d402641e9803226e40f4860b0cd20b4c7948615142e06cc624832d026a14f20f4c019137207a42c6c56d0e4e2e4a0f4c019137207a429dc72915a10b662228b2a83d326e400c82d90c8a07a44dc80190a760b643108e6d138d07a635d81e90a7a34844fe8539084e2cfc4ff81070216003c64a41e99b2e285c2bb85790dea1be40d7805518621634029822b1a122144027825f04b202240f48e368b1b06bc25d800d1d150176083805c8a7724ec4a88909107a1d4c649451f835e137a1a7c9fd1aed0b662b9853d1d6e348429c8203820e109c02ec9ff1c2100664d9805d0032080c3058ea10cda147a101c9b900ba006416c86490a76182c31086bd1d42) (ReplayFast.packedGroup 6 0x8c13a853b0d7222644e489cf138e01b64198a7b00d916ce35c89848a771af413a8ee5170216cc35c80191cf2248c772853b12a2008c4e48275139e29044188a0305162dfc49d45b39dca14ec13a8023139216cc3348ea100aa39e22d9c023123224c411a894705161b54650436d85162dfa13acee517020db42d9842d04ea195a2d9c36d069239ea1b6cee50b662f544fe8b1b06da2cf22d9c5b317023b941af8e7a8b672e0477283cf15c61c2470745b19a56061c0e445159d92273c5a8436f850a0dba265c7610e8602ac134420184220802250c1b3057209621b7c22d191d0d3e3fd88330d910b0e316862f11c10a0e0b188c4850301d4658405780ae1f94478417d82fa3d044b3422b92e227c44ce41e9926213b449b41db86621e840998d9f081d05f63118f42828f0a2c4a7413585162772099c7a11ca9044611a8dfa81df19a472380550c2902f6691893080bb0a5c7a78b6080a3258c31489a8804b37843654023826a1ac477280230ad2167c2868a711e6e27f429c8427004a1c4479d85e31a9a0cf462d40259dca008c2cf85690a72109c35881350a2a3cdc74d8a7101ee34844fe850d1cf63adc0a386bd0d72178c3958e110cb21eca011cee50d62008c742869b16dd008e77281350d62008c1e183bf004a2e0435c89cf00ba02440be82830032076c0288053022203bc29e8ef700e6151425880bd17f221dc099803c80a300341b780511bb5076e0f4867e82fb004c2b989d102f90176011802517023b9409a83b5077e08ac02e86b91aee3adc02780ef0d76006402381f90352284412c825f031a3a7c25a81db17f108ae09a86b10ae63d4459f8c1519be27fc64a80990d7a097c12d81a5059107a6110821f165905f604881350ae61a6c59f8c151bc605f474089fe804b1aec35e822b0d6204d401183c303d21ae44e780251dca0a0443b82c306de151425b84ca85871ac40118135078607a435c8ee5004a0a0c4da81110a7a15143cd4281826a0efc7108de3009a04d41df83c31dca12ec435800d0a6a02c46b9422b83d200940098ee50ae627441b741e98b66009208bc65b11e500967728b81004a01762d88b48804b1ac409a80230d723b9402e80251d6e26d408b86bb03d1045e77281350046009435e805d1d6e2e0435c86b10d76045a0f4c87707863b02077c0ef0865045e00c83c31d36273c2898bf900760a041a78ebe804b04d401186b90049017609a802317020efc1da8ee50ae614f402e8b810ae63d4429e80230d7204d41df83c31dca1ac408b80471c42379428089cf10ee1af44da8b770d9220c45018985119e242449189510152363208bc04d0c16045a012c3b50941008e77281350d622e040f485451bb615c42b986b9004622d40128015012212fc26a85010586006475589cf10f604cc028822b07da2b42099ce9b012206bc6b08b2d1c5e0b9c4608e9d134624fc4e088d3124e25540998d84918320cc4188a7b140636146718f3d128121ee58d8dd2858716c45cc40258d7604d40118ee5170207a435c85730ae2376c2a286b11022009400c8b491d5608ac1618ddb0aea300402783ed035207e42078a1115dd00962b98acf1dc9008e5c081e91dca1ae42b98ddb00460a0c00c8eab0d761ac477281e90d7204d401180250ae60a0c2a289b50f371af44e788771d9a21ea265cee505061ac476680c500e603dc43d890d127e26b43cd89c0850716c475b800c804b144c7964023970207a435c8ddb1b0e00647558023004a135409a85010d6207a42a285731b0e1ae44e78ecd0d7a21ec48689c1124e262446984cb050602a45b4487b8d9220cc4188a7b1406243c43d88f9126623044898db916d5243e4c588d5121e24a414e8b6a85870b0c6c08dc1176e1b746194d879dca07a435c8573159f16c47564023970207a477286b90ae615c46ed81350a26008c5a486bb159d2d26029842d1b0d2b3e00c822b081e30041f640239dca04d42d88eb31d6e008a0f4cb811dca04d44fe8d210a7214f421387a11da20f2c4eb8c89009a07a4751804f0d7206a40fc801907da3a7c0c6841303b62b3c5a44ed1826a2e046d449db93b6274c4864e038c82380a6d2ce871b4a22f2765c6371d553b064e78e9d069f20cc53d834e97bb0af45ee4da99b523cba757c1ad0c29008e00880229ca33d1c49d4e4f8d46093a66dc67b167e30546e94c2b888a10fc2e4434f869e26da5e5c3db07352b46323803d08250dc61b883771a2127360e58dec8f37196c72841358d721ac44da8b81026a1c4456841e98d72393a09acee5026a15a44fe8b810a72109c04d8f3714e21ae40f48eb7028e3abc2f0872b09aa1af4101434f921224ec76589a883d31ae409a8ee50ad20d3a028cc31085a07a402886530122336c76041358d7604d239cc1b5185504d609a86b917021ce434e879b00323b943588f488f372e047728b950b62182c76847398d761ae45c08739003204d477286b10842273435e879b0c62273c45b82b304051e6e35884210d721b244188a031dca2e0409a87391eb600644e6893b130a1b743cd893b0d7a080c49182351796385467488cf01520a44134479b884226a461985450f353d6e3588ee5170204d439c86b900323d264db89cd8ae627343cdcd210f36056a39cc13517023b943588b9500960c543058b3d067a1ce2797c53d189e)) (q (ReplayFast.packedGroup 6 0x36413b86430c42031c051841107a21af402c427786461fb40ef827706f5054e00c836b018e03843218ae30c42028c35e815287db00641b580c701c2190c57186410c42037405182bd00762f44735815d02ea0d861b0897b139225cc4bc896f108a0dde36d8c3286d703741b5401981ba00641b5c097097e337c22c8d608033031c070864315c6190431080dd01460af401d80191a2205740ba80d913922b247428a1d06c225b44bc896f197e2c5c74e43619392287474286d506c2265c4c48cef0b2e2d0c65f4361948220cc4188a7b0fe214541b0898b12fe1b6c32d8b1086c3290441d880f10621fc44198a63099a32fc1e88999108a32f45cf85ce82a73a144e48975138626345ad8a4101632c5c3f7401981c2190c32086d51cea188406380dd01460af401d8053016205540b5815717a201d404986d90096054c1e883ff08020fb41cc801706c200645c4836300b33b744ba89c3099a263200cc975003201645488588803327242a2862100321624139832309520dfc53187110e5220cc36489c286c3055436c804b1cea117c1b0867713f2347a1b0cd4313fe26fa0a9c1550db201d432186410c42028c1b08f0f07661044236847f08aa115c225815306d60c8c381436b93921b54742836a86c3055436c81570c86190436a86210146005c0a781db13923a141b0841108da1e8422a815306d728741b58e9d106620c453187f104f225b465f896e84f309cc13c84a886d725e44cb8989197e2cec6c74361829e3a144e480170daa188405183310902054c1b582e7061a0d841bb888f0d9227021b5c1a51d1509ce245848912fd076e23f8411090217820a7c1a506463a2a070c0c701ba0af401d80e100a602e405b816b1c3a35140a780171afd053e06e82bd01c205ac5e880930172031c05b803b00a6342c0a781551e1e09cc6db8415035e095c1cc804d08ae0b7c42789b281c3031c06e82bd00761d445e881db11720f745a083d701c2004c05981c903e60de41b5870f13711d4606380dd057a00ec04b8089012603643a88f0f04e610541eb88b88ea3005c67b800f01c20f746be42739e1e0ecc70a804d044a09ca063c0dd0c7a1d4445c83df03b6022436086bf018d1d4631e82bd0076398c06e80b102aa05ac0278bd107b6024c20b841508a61b6670a8ebd009918761ef84d188f2104a1b0ce8511320ddc1b089af1382188c74e40dd89a218f406e800c86c31b54422836110961fd428a8c33132e262465f89a28a2b26444ce8cbf1305134606e82bd04b626e4011803b057a037414c850b0a26145c28c84d501460b9c191830d0daa273c7428e9706ef20cc4188a7b0fe20d844c589a5197e26621b0c8451b090a6638686411c3909e64228547133109ce0f9837b04e607220edc2bd00762f4420b841502e2114c0bdce1519460132070c02d018e06940de81f0801b0af401d825b04ba35840d280e103e60d841ba8373058203ac5e8850b03b605ec45c800d0d8a02cc01683d71cc9003601d82bd04b603840f9837301d635841b0837505822f440ed817b0a161af40638015001a2274387417b8a1602dc0ab870f0d89038615e825d034a096c1868d61159200ec0e980e10db203ac5e882790a2e05ec35c861d1cca208c5ba83530e620e0a0bdc2bd04ba069414c40e1857a09740d2825b06420c7c1868d611592373c01d817502d60ddc16080e101e205ec26a81db1d36062c0e486bd03ba284476c89c3133e25d44de855b0a29076e35c875081c300ec07081db0c3a2df423c841685330af401d80eb03b709e40e4400d857a2dd412d8ac91b9e00ec1ba8373001a0b046a280eb17a211e44e784d10a2e104c0ed839d08b6193c14c4823857a00ec0168b93175a0dcc0f94751857a00ec31e8e630ea2208c1ed8e651ac11d4635982bd0c7a373c741803b16ea2b2412d8d61138a0b9c18688971c7611e41ef84170826145c289850b073a269c0ee897d1ad2156c3a84b75816205ac5d64077853a08cc03b8e4e96d718dc3074b6995861a3c3764b618916266a2c0c58118292d4612d8cfb0132087c0264b498cde26fa227cc1d0c2a06d4327844f00992cb615e8bac96570a443664b199ca623f2577c62313612b8e01189b8959f18e47a54abd9292136c4a349dd80660ff22cfc97d18be26c22c6c9bf00471ac401183058d7226d213ac28911a5008e77282750b3e008c571830480471ae42c68e4d1dca2b3c01146e9836a1842011c0230d72277435d86bd0dd22af24eec58d13b92b3e7728acf15c609d42cf830495c710b413a859f1486384c2a18c011b552b3e35e8ee50d72008c13a87110e561c9c4ee86bb157b248c4a88abd046a24ea55ec9750516281c4e84a718c5a37324fec639168927c63c288c093bb1ae475649d199722612487c8df054a230a482c4e50d9123163308c6a9183059c1ad48b792ee136c4c3458d8b1a09d635882751d0a22dc5ba8274916f1ae404f8b2b04eb1ac413a486b92f630cc4b947b3873a129a3cdcdbd118e13b446542758d7609d2305c939128205a4619427584ea14ee35c809e8977298c5508b1909490c1621684bb0cae2d2400981fe84eb1af435c898500462e044e48ee504ea14ec44c860b0d7225d400c83048e130fe44828bda860b267c4db893b12461b741828909157a20cc36686c904fa0a3c45b88ec8c17) (q (ReplayFast.packedGroup 6 0x205449b42bb9156271214cc63f125109ee4c0848912e105360a6802304e509de48a8d01125109ce13b827312d909e665384ab12d20ea44d7427784e62e7211ec9570aa2251a081c10310a5076e67c83bf17e10726761804c82a702a42718cbe829f1c844f341338cba34da072c7010ce22e2206fc9c31dd201c206cccef12f1031e4228999134a151c4bd406d8dfe1bf418d8b88809f2c6c703402f92fa0534255402d87b60edc209402b809a1d2c509401992f233bc13984a8801b006431e802b01120032015c0c7005a013400c82bd007618f4731802f0c3a00ac1ed804e805f18f41d9802e8057031c016804d00320af401d863d1cc61874015804f809e3772015c02b0076006431e85130a2e29940998bca805b006431e80d88033031c015850b0a26145c15e803b00da0c8c00c840d080600b40bd804d011206bc661814f09be0722016c2bd159202240a78c9501ca2b8c19182bd005a054c4df89ff00631094327402d8112053c64a80e50646004420f80df011232540088323057a077c1c287290b6e11aa00cc06d0646031c015850b0a26146400c82bd007600b4112804d00620224072814f192a076c06f81d302a61b1419f827a82a71ca41a1837e80630af4564402d80da00c4735802c8063031c69581af009a069415e803b03e601b41918089172600c40ed40f181123252036c9b700760af40788075053200ac28c89cf0a2e3a140a980190a26226411e802312ea270c4cf8073164e0454036423d80760af40788075053200ac28c89cf0a2e3a1400c84d50a26142c5d6815d143a08f474e883b101e09da0a9c019057a03c403a8bad02ba00ec14c802b0a261464285851709aa054c3108ae31d0a287411e8e9d1076203c13b897b131626642a38aba84ef21142e5890306ee264a11eca1d1d0a22644bc8997138226b44c4865b19de165c62b8ba682a7006415e80f100ea2eb40b580c702f600ec0a981a5100a076e1d9801107ae13420a9c019057a2eb413083731a5503c615e80b5137200ac28585130a2e146426a802311323a144e78a1d01e227044bd8ed5157209e2078ca1d139e3a1444c80f11d3a20cc531827912e903c650e8e85113225e44cb89ad0cb609e43028ba681c3156c4e2403183a600c40e440dd8c823d2a063c019057a024c0b88bac816b19046e74031867e2d9a016c2bd007616c40f9402b80320af401d80f115962f7403a8097011205740b5802d0056031c00780dd0062038457180b481c300c4063801917ba05ac01d82bd01e2025c31e8acf002235f205acc090c82190c05a4031803200ec15e80f101122f740b580c7001e004401840dd89a60f6441640c78056006471180dd018e2b8c06ec277007618f41ef841708f2013406cc1af044a34aa063c01917ba05ac15e803b018e190c35b82c106e20de415d8f0c818f00b400c8bdd02ba00ec15e80f1012e01d456580d91e9602d64e488991d0a28744e780b5018e0d8206cc9c91132188432083611d0a287405a80c79d3a20cc41880c714c61fc413c896d12de131c72f40b5939222644bc8997131233bc13c85970fd100ae016801917ba057401d82bd01e2025c03a8acb0b2a00ac5a0846908ca1884320863d0c862b8c20886d51d0a0e7405a85b51392287474b80c7906620ec531880f04f2172c422897a816b3a144e18975133e13b45b08cca805700645ee816b00760af40788089159601640078a97007600645ee816b001e2b2c02c8011005a00ec15e801901e2022404b8acb105e209c41486bf0d86156c05a86410c862b8c3fe8825005613b41bb40b59c3a35f202cc5b9004616f2016c03b057a00640788089012e09dc0a78c9517ba05ac01683d7002100b601d82bd003203c4044809704ee053c64a8323159600b402681af198608947538d2b0c7a0722016c3b3082211e470b84550e05006615e803b01ba031c070864115c6006468980b504ee0164191814f005a0f64564825901b206bc0ef804d06f60ecc1a9823d082102ce22e858a80b3006405c80b51a260384321864101ba0af401d80b306a601640a98e851dba076c2d28ed306c50d4e00c80b9016a031c57180dd04ee046405d803b0d7622e41a983dd061a0b8c0fd81fd009a00b41d98bd680b303740708643018e00643208d13017202d45718621057a00ec0a981db1da63b3c19888b900b21b544ba89c30df611ac2d1899f164e20cc38588451379054e06e8277003202ec68980c701c22b8c320803b002e0f6411e8153082109de15e809302e22f4211eced30736112c23084348167006405c80b501ba0af401d80b303b60f64208823d08f222e211ec0dd057a08f45e8817102f508f615e809301b21b620edc02d034a22e41ee841108f2385412c40b3803202ec05a80c7057a00ec05980d902e2376400b815387660724661804c8167006468980e10c820cc47678ed3073a190c06386d501722b8c31080dd057a00ec5e8807501261b641d98f0f02fe22e402c8edd12ea270c37d80b30e62267c1bf84ed164e0c34665860b158220c434a848b091a212c4cc8871047a140a059c5a303b501662da846a8033031c070864315c6188415e8019016e02cc1b583ed00ea024c06c827702a60ffc02c839d0d7a3b744ba89c3131a136c1398cca87ff11f445c405980760af406e80e1003202cc1b583ed0126) (ReplayFast.packedGroup 6 0x23c415588d307222ebc3508d790daa2264357890d14320a242d1825f04b20aac27788d300ea28b406c895513461ef43df87eb101e129c27c839d12ce30844da42899af21b5444c8baf0d421abc4868a19145a168c535874b0512275c51d4289975e1a846bc892712aa1abc4868899063224fc60a82e70daa28642d18a2d01b229ac3a58b6f13461a1c30a839d0782259c14488d3060a215c4784305975e35e43508a19134613ac36a88990d5e243451680d90b461a343438d5d00ea129c3aa87e68513058c144835c800f1854182800694d735e45d786a10daa2264357890d0b4626ec1958f4d189128ee62389ba945b008c39b8a788b4735e45d786a1137635e444c8baf0d42168c357890d0daa06b40da86691a65168e6bc8899175e1a84357890d0daa168c50c8a2d060b0c1439b4a2d975e1a846bc86d511321abc48685a30e52270a382c3230e5e1c1250ccbaf0d4235e4357890d11321b5450989c281671c0405986fe8e4b0cac39247af81261eba141c2831289113e22789be9427284c194832b0e9627ba509c72712f127be5c48aea93af0ffc381444f8cd236ec52b80070286113a4bcc6ff0e0219d45c4408d811a32524a5c6750dd1240e5d5897886bb0d7427c48239b5e317203bc4f5169a20cc5508a6301020a74311865f00ee332c5528699104501de040829d19a217ec03b8249025e310a1a8c05306a110c6328865708a210c245cc095028612f2458cd97137d22ae2a3899a913f169c2d48434913b35b465445b185c616c416e4725972e1bfa27cc72509f122264d389591eaa13e623a84f889b30b7c26c8137009921c60478c9490a70c4c16e4851845a2c8a422cd21145a3252416c4e51d3920a60fe82e28f370f0c70144e79112262446984e712cd186e30d88d309e6135472989670d7e22c233fc98f1c51186e27984d51ca61afc44445d58c22183c0da83c5009915fe04c857f097913ce35f84dc89df1e6c27744798c9e108c21a43e9843e06e21f2c6391b9d0e6653588d312f213cc4b34331938a0fa437641bb996a21e2044c2b30c3602240dd8e01192906ee33f83e3001a00641988c1d037619641f283991aae087c68486b90d6611e462e89ee88f33b740c7847882af055c688447984e611e42ea467f8c3602241f1800d00320cc460e81bb0566096410f81a50cfe3254228839a8c370acc12d4619867610d22eac9c11ce625a44d7897b1e7e271c51d8c3688f3270c4cd897d12d6167c23c43318092011c1908093107e19fa00cc019066220a44ff440582fa271a198c40500320f8c19889be83bf077c1c243318646008c6a1845d0662050441f8b96866301342c582251851006619182b300320cc45648259011a06cc4ff8e0486630c8c159825b00320f8c7158aa28207235c148892a80331afc36087290d66175431e803f0c721bd4397871106460f8c159861b04b6186412c8cc300ea02740d280190a8214f422883311c6e119c44f804d10a2040a2eac6f50e5e1ca438886b306460f8c15986c10d7e096c201825900ea027410f81a50032150429e84511c6e119c44f804d085e040e21a81031929006636a84dd0baa268c4698927131200644cb8a1902a517565ad80b191ae24ac4c6897d052202a405844058e5226fa1f1c1c908ba0f8c6a18b4887c7072422d845d13ae299422882b30cb20f8c173830d105a06fc0d2825d0d6612e426a86b918ee175431e81f1080a187a416c3e3061a0b9c0e4845b14ca11742288c95179620b425c84d50d66196435c8c770bab1bec76e8e9b138605f42ea8e9c87c70acc12d82590122069464a86b30392116c1598c1b08a2117425c825b012209640d2839b1c920f8c21a86b909aa0f4476e86c118ba270c46b89c5133624ac4c680a909220a4464c41c98566291c70a81c8905f1bec4198a7b0dda2712416c2b304b6358458d845b098105460a8837a8897112c3274829809230547304107820e1502413c55112f920960ff8df706760e0240dc1751035208e0978cf29037145c5ee481392fa15444cd444188821a12402c02312fd1ff649d89511246205446747ef8c4625ca3f6c20f044d1e4627487908fd314346294751830e071238cc0970e17143c39a46d99bb6337a35bc6df0cef2564011894a8c8718a431fc4f70d9118766ed8e18863b13842e5406d80da1d2c2c1831d0e0118162748a948b7b19a437e860f08b22ada2dcc7010b062dca2dbc983129e2c5449c45b588b612e20e0c1c1137116c60a883508b470c6437f870114ae1d2c33a81371e9a06b464e45899c360e1228cc7190d4a196c5d344f982c613e42e743079c9e27dc095820d060d14563478693172217fc68b8e4f0256083469f450398561292271c72715d6160437f44d194c630e2263c38908390396072806c891b27fc38144818e3e2aa223cc55116b9039650a80e488d7066c59444659a3215f41108aea886b003c40d441f8a1a15f46294415808e07ec6e240b1816232e2206c28b15890386070897c88070acc6e74401813219921ffc45904be3d3425b858a87db0a9416388d687bb1c545a38b2687af01d404b84a912f90ece53f86ca86f32c6c0a18378872f2c6c0a1861506f311641cb881300990dce1598c5886e30d1c617436b8002018c20e8adc86c31b6c19f43538b2e0cfe495802312390b064a6891f1196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110e1d4862909e21a5468b873d033606740ca8c190eae1d742248443094e0ff40408036964718e45714b1581060a141168a4f1066298c5508d1b094d2c4e17d8ca8961717e46324acb961a129461e8c44836f085c1304187830e06da4f8c6b31275013e4da804f1b7527be5658940893f065424f8a8a870705d415883828b7323e42dc85a38b1a168a47cc9411d76008c44745b992861c9c39685b88d631d044f845b98046223c4a085b905ce0ab44f786590cd227fc58d813f127223e449686930d1e1a1c35886bd0d7224fc4e989cf0e42279c58583cd106620642fe839d112a130449849ef8b722fac4f74b118d221a3c34382d907562ce257cc4db12652b762b98ea90e6e1bf2312c6250cbe066461b4acf89162d72565c8610916126c003854709521b6c378812b094a1bb4223820d0eba1dec64d852c958306c45c44abb8ec2205c13442f78cbe0bdc0ce8af9140120de0a78a7d106d2ae649a80231285127e34886950d32127a555c62312412aa660e85d4954b14046d947098e560362356c3e316891aae24983ae87e7143c25e8c5101150fc61f883f30949145635685148c631ab45ff44bb8d5612ea02cc6e300b1074631881d0898b1314722437180460dc2305c6a70e1107a60f4860a954708fc5df4a978c4632da507c023141d1016363840487671a741d9402f800e00ba1eec55b07b9017634e805c95231c5c7994a85800e2c421d2c4f107491226350848894331aac589448189ee1202462c6a71189190e34f86429157008c7384119804639a2048c091192904260848c94821f043c64a40bf817e3252045c08b1929045608a8c9480df01bc64a405f80be325200ac0150231004e009811883a323b4467896303a22542411c8e71023154447143a58916153c1d28b388ffb122c2a7843f16711e5e4cc89a50b2e262a1e5c075194d0b962cb899e84df1514261417982e6026a083c7fd1309038644786ec8053008c4dc86b30052023e3608ae280b305a46918e7f128d00a657182e50046023c08386bf00b200a44e14059939210841e1881080531a7404780230cd2041c74a80591d7619644a1892b19ea256401486ed10962a6436486cd0c4218bc13e8dcf11e900a60838023134e023c60e86690a8a03841e580990c1a00a425e408f804619a43cb89c50cd22b8c3a880590d82008c0838e95183a19640478a1909aa250c4e18ef118da2442047c02300b219a40838e9502f219b43a88ddb15c6041c02c866b0cd233fc04781a7037e1afc309818d078619342908f28811f19b402c875104de376c5718107183a325404784c1097a0f0c35f85208f2f1acc57147518ea2008c61a4751804624440118669138a008c02c894315c61b1c08387510d7e27223a8cae3004619a408386591d2a31b414288a48c3b10d4267c2951045042e4348ab11572375a083c10b0cda0a5460e8a25099e041c00744cf8cda0a54512810b1b5e003a137c42f077a1872085c66d052a09bc3368295183a042c15bc53d144a22aa137cc950c76348202ccd79056e234c01189c300b20b94011866904de3b3476e82b7183a19ac32c84cf0f2e1d44738884b15321b3453fc9b9115f1b0477847979d9a008c76e87971de2043401185e70e0d1e5e086802302361e5c2f3891105f625623cbc79702b222bc77d8434915f05642ca80230a8a10d454289c90d9a20cc418883b14c61fc44078911134e24ac4c68b3505f6310451d47518de618260708a1c899f008c4be44698c5e238a02cc2b7183a0434336805885cb19a44ca40599bb61504457864d05ca0b8c73e815914de133c02c42b7983a043415b8829028614f21a8c0071ad10ade60e810d14e619b4334884514fe32540a08b9884df3074086866d06a219342a1866d183a04343358cf900462f2421a8a8504de3bec2348485164a36647a68751056e182430f86c486a32f045e6426f80462f543358c1d19f22d545e7814104b609bc1a84a7f908a10b42a18137022a01346838c948913136c2448b59197129e60ba85170bc11a3634c868d09da12a2387c89f0e1d127634a86910dda12742fe4a6b9a86117437f4a3b89c231c45c2831d092605945118782945b025c6a182b51c0e372c5c545e98c7200645a245a787c627f204dc5e30bd2169c04d4a19812a15d425e4385812e3caa10bc2170709076e0ed8c1a800b001455549bd936a0c6c50a8b8b0df926d6380858716e50dfe19e837e8293025c0a44995804627121a9c91f06a6246a0a5c38506fa052c66a48df92b2269c580896a91a71674455c5a10869226e09f821d04ae0cb244cc10b1929215e44d89bc8fcf37bc5c5867519d91f56455897c8f7f2bfc62347bd91ce122c4714755931a12444cd407380e632521a1c34307011b564a1822f1221168e49e86df132913e65b0897c89b323d426c84eb8d7a27d226cc4d90e42237a26cc8f5060a1c7c47481750e2209f438988f30646350c37f838504362e221c8c45d16361362182c30517350d7601188f4860b1b04476420f86f6089c10782dc85131f541bf40d982ea145c2f440079af222645d786a10d5e243400383230b46286436a80d901df19a462380ef13ad03666bc8baf0d4226ea003cd79175e1a8436a88990d5e243450c85a301b20cac3a5800681b32ebc35086af1af224341448a1912aa168c4d184df04b2) (ReplayFast.packedGroup 6 0x3ba44e189a70cb2196c4d882eb09aa13ec2768bb511ae25f41e180d513d6314c5f8862115c6151448887070df60bec1d942eb938a196c4d886630cc219644b581231386269c1bc897d0c120bac1c486c91066298c1ff844f8c1e0e741a8cc8306a10ffe31b8ae287132564310862f11ea2d14488870705f601745628691172220cc0c78a6316ae185a175c60912fa26c44e289591116266c37d84f900ba244417586210c5e2d1447a42eb8d920d9459c883305d60bfc53187f90eba1d84653877b0f9236741c483ae86f3271432d89b10cb208ce06a89b8839b0ab44e2812312b23ba44e189a707de18b427b86c9106620ec53d880f06f226c422786590cc2198c1198911039a3bac30a899b05762c741ce8b350dce0b9c36a8b5b11ae25f41ff8e5a839b269c27b862d0d9220e43a78959031e06cc0e642339386269c27b81230d9220cc5508a7b07de2714445829705f612c40c7824904962cc45e18ad700ea08cc49587610a8a18242ad876f010e12f436180c90a4112c609189c3134e13dc364883314f6271417d8eeb1639113e4e189a709ee0ab40918ee90c5a1b2441c8b5f07de237a1bcc9c3134e13dc15681231dd218b4364883916be271432d8b06855b1cdc77489c3134e0de4156896b089e17c4258897d0b3e26fc36a8d97133512c639b84b106f11b562a38ace855b0de439b82ad089f113c4d8454980ea2fba156c3790e6e0ab44be84b1809e26fa237c3d518160eb2156c2ad128611bc11a849f920e24aa237c9c31dd20ab44a1846f0ffe269c4cd854709da188c2458b270d3e20cc53184a910621fc43fc83ef0ff626e435f849e839b23d415081cc893f266c4d3888b131a2d6c72f8495072614a211dc5ed04761da2237c3790e6e22c21bcc2ad1286256439b8ee91386269c48880df0e0e1b5435182e9093e25f43e18833154209344df8075136a30144d8837908de15cc6a389070f5111be4e18959134e1f0c418883310321fe441d880f15422bb435182e9049a01d43ff84b1190a11ba258c4d50a9111be4cd83ef00ea222c23784b1131a14042a4c4bd17162c6c5f544b18c461fc435184911cbe12543b4839318c617e429485490ded0de64b58737134e3ba4156891101be270c38386d5093e25f44a189590f8620cc55089bf180a26d45c386a305d2093403a883b101e0de425884c1192e15143738b3511ae14145ad44b189621bf432c881e86f312f425f837907911f0e35186cd0d96053c26a84f70c4226c46d9896a893f250c4ac82e913861a8c56288331542093403d849f13621f0c4dc43978cd2295c2de8c470dfa0e5c32084828f8718e42de89be893f25644a189c3158a20cc5508c2515da206427686a31116188c17b819514120f3c2a285590eba318c3e185fc879f298c5dd865d15f50d6e31e89b8855b270c5b389b10c463a0c4df89a71dd21cdc5b183cf137a25f427684f916722c9c4198a63093e12a41ad8693055a244425d889505ce2cbc6e1435b8e6e26fc1e789bd09f225f44d38ee916c6270c2768b671d0626c43118b271066298c2548b6100ea127c4188a0312b20d6c032807b00f2244446b831904b60aac6404b61937a25f408d808316e60c64488449f92b209f438382a30632096c46b809301650d6e1e789bd09f226c4311897d134e13b459c899b16c20b2c44586cb106620f440c8a6315421fe43a98bf717de01d45ba82e70dfe02cc09b882906b60bdc24f874286b70b9c4888cb107d20d6c7798ec696eb188c54686ca84631a641188c4309492d9e4df87370cd2295c6f98a3d0c9d2d8e2a289bf16c337c437e47438e921d843bf87430712367258ec6fb05761bc44e24b198b4214f253aca75128529be2b987029463087409f804c8867069c0d8804d113210ca50fc55112ed095612a808d183a18424ebc47f078210624e9c455082114fe25e84b9012a27fc29f490d873a311a46cc09711b1241e36089b89203263450f892a9113028c07b807282972e2c58d821b02951b9e444896a88cf0234039438386aa1b1c67386e6865f008c53d8a63103213b4488869f0c46196c24e8b690952063c19742b1856214f42a0846708690ac60898a3085130d04158817505120e0a47fc323042e096247dc633054a1b3a47bc3ef09e21012440c2b51101236612e81b514de096a45fc69d0d3e1a8c4ab894f0cca23ea33bc5970ced2076248834e86cb1a741b28d888ccb199425bcb8b065212da332c81d0e9602641958664903b236445f881c91b3130445fc3c5167d12de5c581b504be2e2c0da85870e9612dc30a47e78fce22fc5c585730dea06d44eb8614917f3314200874a819713ec2cb8cbf01960c7245ec65f1401070e2a581c28f531a8c4e987a90d8e3d1426a84ef110a21dc45e84fb13ce233472988ce917b1afc4cf47a985d220f43a987a9117e2f8448f47a993a6329213fc90911f622f447b827f0f5232bc35f89008f5336d448688fb0e4223dc45e8db5121a1ea441e88fb04fe236469c8b1d120e23fc3178e9916c6135458c41ef836207ba352c6a50cb630b238dc5510e361e4a0a4c2b902912d661558c1a96ab0a4406b4b4d8aae2ef25a4c49109ca335a5a3c48b07522d0e2a88b3896770e744504b25877e12fa1a1c16f06851bde3ae8133033a1802033c0670ded1d5e35186c91062345c3b48195182d)) (q (ReplayFast.packedGroup 6 0x4067883916be270c311806b12d62c1c4d3406b938a033432d8ee90246269c00080cf106629ec5d3849b10621fc4501883916be206441e89c30c46222c1f780d5047e058c641898d039a1a3c34a86970bda17ac61986ef0a8a15842af8cdf11ae08cc30088a3073a1f143e584c10ef6318c0228075014e0bcc080806a846708240cf875d054a064c3e680a707aa32620e6c98d07de196c24d8623111639bc2fe839d116a235c1198c330dde158410481cc8467063c3498897155a0acc153890111e9058e4e189a709f62ed468988d681ab3ba400080cd019e20ec3bc88310fe2280c41c8833134e03546418bb481ab048c4e2865b14f6244411983ef093620644e18623111603540cd88f5137e320c0b1898c84670c0c2b086f282c7222c311865b09360fbc06a819d1ab6250c5d3899b16be058c2fe81cd0de6091c1218233057710fc1374233831e072c1f7849b16be222c3b086850eb61f2401c83ad092616542e28b9501ae089446b81df86b634aa0e6c55f06f1058e0ca819d0cb6222c34786970bd630cc37789b90abe090c36084cb12550356561860116d2331c2f585610abe0c045d940cf9386188c2f88123134e3a743218b2709f62ed44b5897d11ae344c1f340cd9362035432c80cd0466033a093c50117e2322425f8891007a024402683d913a5033e06689b1138a03544e18ee9134e25f4067883314c63a4c32c844e819f2c9c5b886210c5e09f44dc88f51b9e22ba066c9c3134e25ac27b8ee90246076c41c87d708ea18b4000873101aa27144df81cd073a0ff441d880f1066298c4d886630cc219641aa888b02c61bac59a85cf0b2a049c3a4878702ca00d406780cd11ea129c4be83bd078a077c5ad82bb0c2218e44dc42bb9542063c0d98911049e08b4361892a83bf10cc77541639dd2000439880d5138a26fc0e6839d134e270c091896b03b620cc53d84f70c5a26c432c8b1d1dd6058c4be86090dca1bc20b1c18f138a03544df81231dd2269c4e1896b03b620cc53d8b1d1362000439881cd00aa13dc41c87d708ea18b41ce83fd1076203c3a78aa114c6198c330865911160ef41e2832f11ae0aec0ef875912221d042b08ad9166a058c2e7432f831e00d447a8b450362069c488804d053a121c5c688991286179c49542bb80023ba44e188d7006e072c0ef891101be2e3463d892a83bf0ad45548321183507364d389c3024625ac0ed88390fae11d427b862d1362271433186610cb2222c0e685450dd60aec304855b0ac21d84307861509821f245718b23031e0ec436088f5125600d45c688d7012e24420e6c9a71386048c4b581db1076203c41c874f106629ec531847509ee26c44e2835511162cd42e7815d02c61bc417381270e921e1c0b2860f0c2a063c0e688ad11e907360f081de82c716544e28691112e1bec0b1897d172a3bac10e81ab8356283a0b1c355111612a403a81250e921e1c0b2808112220c3441f825f11ea063c45640d59362048c77489c3134e073406a897d09da058c4b5862d065d058e4e281231386058c5938b710c5e26e447a8a65115d03564d881cd138a048c77489c3134e0d444cd8ba710962a640ed896b01aa13545da8c891122163c1c4823281ab269c4e18ee9024627141a8899b174e212c54c81db12d626c40e68a950d9226e431780d51d96387c1c4804d053a0e0c4484389809230744df43838a26235a1a8c9b1055a048c4e18ee9134e0bac4b5862d09ee0cbe23a826e85d70ffc4f542ad805226fa137cd410d9107360918ee91386269c0e68609078625ac31689c509ee208436441cd873a271409180011dd2270c4d381cd10962e9c376899b0d22225c4df802904de25f427684a516ba2ce4531896b0c5e20cc1e089b911ea2a5463d89fd1de109be4e28ee90246270c00081cd10961bb44df89a7174e266c37982e7112e0f141e18b3d12d60cec59a84350b2a362a0e6c39d134e2a640e683c312d6076e316863e839b1fac1a840019dd2270c4d38959055a048c4e281cd12d60bac0ed800113620cbc13783c30c120e0c4258a99095e127a1c1c97d138a2e9c198899b0d2226fc59c8029071109be4d889c50246270c13789a6865f25ac0ed895912d626c409189a7138a270c1ce826f84de058e4198a7b02c509be54a82970542387a0b1cba7133626fc1ff80290c1d000677482ad039a25ac17581db138a048c4ac89c3134e188c1c18833107a29ec3a98ba7133609bc0008b6914161bcc0c7891105ce058c197897c896334544954163873a22d412c88d704fa0e3a000c959070620f43a988310fe220e45af8833154229ec40c8623138a269c44586090ab615842af816312221c1c17d883705ee1a4c3b08a910ede1f241d6800117c2021a0b1c55f0ac2156c2a2839d0c4625ac44588b511ae32241518163131a2bd41bcc7610f920eb434285c1092509be09189c512b2270c1c1883314f6269c40c862311161b542fe8601047e1a3c2f689b9031e1bbc61982e7025e0824304855f033e1b044e641db938a048c4e189a709aa13ec2768bb511ae25f41bc89b104de0e741df86d519be1514258827d03b62912258c62313ce12c458f46d58c4625644888707106e279c258c68f145109be311895917e22444383883713ce1a4c4198a9114f601d41378a0a86f3394c4dc42eb839a25ac15689c512b2) (ReplayFast.packedGroup 6 0x8b4778897d137e197432f86590d3e188c36488331542298c4d3888b131a0534733836f0eca33cc03a80a50faa151c5ea86e1086a01f40b58b2c814b08b434f86c91066298c59c8acb0bf61d9a03fc96b008601ac00289bf0cb2270c34f8ee90c461b2441887f10dc600044d380a300fe029405d87031d220c9c5368d83077e32244c68cbf1336109c2a040bb814615cc4cd8cbf0d862632052c00106aa0014035878b008624444df865d0cbe19644e1869f1dd2188c36488310fe220cc3d68aa1134e222c4958ef1045a02944cd8cbf131a1404594818f0bf6066c0ca88f501762e2c37c8225044607ec4a187ff0ff61d5c24b876101f20bbc16840bb8e0612f403a8e24814b15cc5378add05ce0efc626407f814624444b589bf0cbe196434f86230d9220c4501883310320d54445897d00fe0294301818f0336065447a83cf0a8a01dc2ae834711ae04cc15e8c191996091405d8af3125502ee01d88a7037a0d6c0f840a586aa188c32f807f12fa028c48889bf0cb21a7c3648831140620cc5508a63111617ec1d180a5017e01dc60f88d70f9e02ec4c683d5099902fe4be888b187a02fc0bf8c431b92020c36b869904a2250c1738339174502fe71988a7017e2ba2052c91119e224aa03fc97d0146244434f86c910621fc44198aa114c62064445899b0faa13e45738cbf187a12946e488d7131a08c42fd80bb0ff63bc43ff8514808701ac00289bf0cbe19644e1869f1dd2188c3648831140620cc5318001134e0c8c37f87030a8a02944be80cf01aa010c03a80d709f21294564888b056a0da446b80c113f201fc03c894318861ffc11d40d78d3e1b244198a6306461c0c2a280d5125620c450183230e06285c051807504be096c0d4827d141e2c0c4a1404393861a7c4df865906461c0c2a280d51256028c4be84a709521a341ce814d09f20f1c2bc8a170086096c13e826a80873c3c66c81a90085035606a897c819f25f432c83230e0615144e1869f0c461b244198a63019e0356735807509521b0c0a640cf8cb20c8c381854513861a7c31186c91076203c4188a031066269c341865906461c0c2a28a6313861a7c2ca80cf11ae0ad406a814d07ae096a06ac50b01ae134a067c65906461c0c2a2892b12fa197432f89c3134e222c1fb829114c61a7c5868b85015201fc1d18aba814b01ac002865900020c8c38189c30d3e3ba431186c914de320c4cd85850a8a20ec40788310fe2269c4c68b5b0eaa397c65f831d0b920f44051815d08da00e472c8e6b039200f425940398a262202002c9c30d3e3ba431186c91076203c41988190be201ac00089a7140217f40c7839d014a046c080846d08ea25ac002803912220c8c02188d702be172c09180d516b615cc06740d58a020352091c9c30d3e3ba431186c9000201ac4198a630646010c46b85f112fa01fc254814d01ae096415986bf15a1035e1f089b881ab0964159803d082210641f0864680870ad412c403992d60e744e1869f0c461b2441d87791066298c4d3888b0336065447a804309360e8c7338895095230f439f898d09f21d6401c80d711ae00ec06a40d782be035a021c23f12d60e7434f86230d9220ec40789a712fa048c641852300861a7c31186c910621fc44d3898d16b6397c249846e8247266c2b98e6d1b5232242898595131a235c0af831c800b11d44b5811b00860e744e1869f0c461b2441887f1111615142e0854d0aba266c4be8c971cda033c6448513122234f44c68d65032a124c02f80048203270c311869f04dd033e191848d0b1902964e1869f1dd2188c3648833103217f415d89c30c461a7c77486c9106620642fe839d1402063c41d877910621fc441c8b5f14c601ac00089a7111602940cd8195033a23d4342875d0ec211b423a87cd0eb625ac01c80cf12fa0e8c44a8c19095217042e38101131a26e431e83e1082600ec46b80d7853a035a080c3d509910356285841107c22b8a067c47512d6222c3b087c9073a1a7c31186c910621fc424d83ad070e035403a80cf11ae077c2898225171612e2067c69f0c461b2441d877910621fc414e80ce81ab325c4cd8e5f131a140425f40cf81ae171424983f6814b270c34f8ee90c461b2441988191402063c2fe88310fe201ac00089110646033c752892b014a0e2c1c38ce911ae26e435f8af7131902960c783231d4a24ac34f86230d9220c450180d504fa0acc15a88f511ae064c11c80a481ab063c1918258819f01ac48880010646270c34f8ee90c461b2441988191402063c06781991aae23d2067c6230d3e1b2441988190bfa25f41d1873d0be2167c48883231402063c3d686e306aa222c3b087650eb61edc18580cf01aa1fec247819311ea0acc55682cd12850356445881704b20a9c49540cf864625f4053818f0d3e188c364883b0ef220e45af883314c6269c34884a904be033c47a86850072003426f85c711ae2d5449540cf864625f44198a630d221a7c05384a90a8a1c0c349818f0326033c46b8a811b4627fc2d140cf8faa15140c7883114060324152809d0a821144753892b014b029413540a7831e01d413082b3056a23d471c88d680d700041aa89c31dd2269c4458123138a0334311865b019e20cc40c8a6314f601ac4be8609066213b41ee849d16d21a3c36e8b11041212a454b840680d72714066865b1dd2))) (q (q (ReplayFast.packedGroup 6 0x1c12121c8e3000e239c3de8c0281cf003426c8117056a096412d81ad036a03c416388ed076e18dc1ed8adf081e039c20941178472045c70a800d0642090c60e88ee84870f045b588ec822f003419188f3061a237436e82e711c6001c47587e5148220cc53d81170ddd08e6289809719d22c9470a42338fe629ec06742318a1e1c9c232857d1a321c6425c88b9181a0cb2112c72b0511076e38f81da83fb28440fe8332843f08dc77c41f19232136c48d41ed92622504654893483bf16e444786df1331071e784895d09e225b2082c34905ba0b7c08281c113fe193a0e0c1fd03f6043c0828425009906c625b84c1078a305412f41ab862635c40d0c3910dfd0676084804c83271544587418d8a1e389c04a867e82ef0af445440b782ea0abc28b8641103600ec5e88de7016e275c0268141086a11f45a08a78816b0aa405a416f8e560d043874151812e357c0d78e2680870c8c7524029876a12e2007c02917aa2fd4371806b00860d1c0078e3b1dc62c62007cc31099e003a021c04300aa26c42a286e317ea270c0358c330ad225f426d816e8053010c5fa89c30d3a1b8c32c8029136205442a286ed10962a6403586230ad225f46eb816f931a1afc571415f934e13b44be415197ea1b8c03582b717ea1b8c0358a250c3a057c0c9817717ea270c01489b10dc601ac10f8215063e054413e82b3056a279c46b88311406097c47a8943125608d463b8edb085e3b8c0c681c70d7e24020a8c21b063e372c76d816f02a1064e0bb8bf50dc601ac1538a250c3a087c18f825882ef2fd44e180291362188c371806b02be250c34e891105e203543cf883311ea1b2c78c829d11ae1b0c4c6882d12d6206c512817682bf057c3718bf5032606741c88c5b108a109c2a0806b0c7604520cec15f0dc60cec71d842d0cae0b5416d81de8327290c21686190cf1057e0af8ba919fa0cec78f415f8dc62fd403581b103420a5408a815f174a0ac2021c6e3112e26fc37d819d0382064c0218cfd02be06c414a41938dc6225c4df819d0df606ac0c981cd9e2638ea0c9c6e30df626fc44b819d0356073458d8192839b1b8c37d89bf0052225c0ce81cd180218ec70941df805228fc0fd82e2839b04541718215147d070637d856f021a0c4415841b1861e283a0d5c5a106760d7a0d0c42f068e2f4c14a419d8dc602ea021c4271bee01340218bd9141d064e512843483230acc556418580520baa0c1c50d153905fe026898f1535058e27a808117dd057e67e8370826713f412988fa8247196c4b941198d72264a080c4750761035e32d899c8183082c71a80c081ab0bc41178e8e819f1c5452e40c18bee060a05fc3c30a1a12fa053c38b1875029602580470b21023e1c6852918e210ec1c987e080f72d94376407189da2c9c4198a63187a2ce46e48c4280ab023c01189b9004601c46bc8001004624ac0388d79111615142f8805512b2270c14a82070ada2714673856912fa01ec48880a711ea02fc4b583ff05f6029435f898d09b6122402e839d18222e4205fc2fb045a13c45a7863300ba20cc5488b8d0d22298c5508083032234bc5ae839f0341029e14a81b10046029a03ec4f112d501c6038807d1af202fa03ec07d10a902fe011806b00f7008c14a81b5014d01c60118911017e35e44e186a311ea18bc08c8f19106629ec060806b00e2285c2bc807d0e960c9443f807a8183008c2a282950ada15a44e28a75061e26fc3a881ab1dd502fe01180bf0ae615a4359806a817f008c31c8f010d6601ac14a89bf03621d44775405580aa029601182ac80ab008c0528911017e3bac0d88a171af2270c59180550c1d02fe6bc88f50536270a05dcd7900d502960118c3500461b1c05281b5142e02c614a806a814b09f40528258814f0ab477540a596363baa03fc92b051e23d202ac27d004608fc14d87071de223d402a86c7004601fc14a81b1044a07040f6407f804601aa03ec055142e19d47ac80230ada11647758f0112962adc10e8d790e22270c038807b941e26fa03bc2410d19010e0898a2a800b25f44e1869f1dd2188c364883b0ef220cc40c806b0002269c2a285590aba010c19187030cb200142f589b9137e006424686710cde23d46d183ed0d8201dc05384a30c0101de35f892b11ae263405885c31999010e4be89a70aba15644e1869f1dd2188c36488331542222c488807b00fe010c34b8a7f1615010e4e18ee90c4625f44d3855d122201ec03e888b000a010c03b88d680ff1a7c31186c91066206437b8ccb0d2a30640ca860280fb25f434f86c910721f5c4198a63103217c4445896b0b3e110c665407b922225f44d3855d0ab2270c34f8ee90c461b2441c87d710662064445808100f6128c46b86f718c60014301865f0336307c3ac803700862a7c4b540438086001403586e300023ba44e183ef00fe01f2021c97d00d6001432c89c30d3e3ba431186c91066298c2f88001014a0c8c0218e6b0e06167c03a8545094d0296000891100d600144e18ee9134e1b0c4c6814d1116197c34f86230d9220cc531897d1cce26fc32c8839014a30f459c8acb046217ec0c240a58a8a1f544ef864e80fb25f4488865d0d3e188c36488331542298c1aa888b12563bc411680a50a1601f418385fb03362c5405d88f480fb2444445807d184a02ee15e803b18f233ca052c9111256) (ReplayFast.packedGroup 6 0xaee0978566856f378403d42ad91261bb214ec6ed10961e94792428d9d0e2e3a144c1150a8109ce4d189891386165c011899684db2e6c4788a8f124d09ae0d68a8083571ca419e81aa83f307e4026424785822602121c2f906b108e62c28b8b14da19d437f420b875229242fe820b033d07b6054828d04d9077e4a686771291016602c86ec822f18ac60988ea818f1c844a940b3931e308a052c2d7127d00e653e8b70800b001435d8c83000b003415a8005004608e401c8323022e02ca01cc0390486001411c800d056a03241f782ad014a031a070c0f104b5031e00386c713921b3441d880f10661fe453d8a630046031c1aa80e103be0a24186833d05ba1fb41bd815d0b9628720efc0070d8e2724366883314f6008c0638273047e0d543cb81df10da25b44bf898117de32a436d8a85025623146ef41df800e1b344198a7b14c6008c063823f06aa0adc5f7807503be1bc437688c5048d077e47c830d04b503864198a7b14c6031c36389c904e6001c165823503da077c3cb80e1111e0fe417a866104d60adc558829c856f25bc2cb897084d7001c15b41df859607b411a883b101e20cc53d80c70d8e2724139800703be038444783f905ea198413582b790da25b414ec0450f960a72135ca63158e1984003804510121f2c14e897083db20cc53d80c7000e07b4135879703bd09ae44786f083bf20ec40788310fe220cc3fc8a63018e09cc0038999131625ec13589a4814b008c11c8273000e003415a83ef02ea145c39582b704a202940ef883310620b9c70a8a7b0ff21fc423f81ed06c61c2411a85950a8a1fec37889991316221c739897b0a5a122407d808e855b001411c800d056a1c4415681750a2e029470a847f113e0d8a052c0231c7a029444f85e2856f0c341bf42ad8d8e3a12129c6c700ae1b3a06cc6c70d9a28e44e5400584a6001436c831f19d1001606c803900090a7653184a50bea029c22383ae80d70c8c6d1848c800b1b1c4e4800d029a01ac71f82511066298c4df8323000e0ad400283d7159100162a28005189226c2144c935126227bc49b425381b200e400682531c7e0ad4363827304a227244198a6300d62b2400389a70faa0f5a135c80b147501ae363806a84a70ad43638097159201aa06cc243007200341f7826b022e0a7421b80d90e22094c11f835504a20a2416589c5102609444198a7b14c6001c37d86f10dda0ab4157824708d10abe31788e4848f136c5588246855b1bec003888b138a25f44c683310766136c12340d9822e0a7423f804b04d605d41218039001a0ad41f786c701b215ec76e8e3d04a20c34144429d9c2a33a41358243007200341f782b50d8e3b7412882891dea1bec4cd89c512fa26c42a88b1e851320cc4c68a7b0d8e3b7437d80071116266c4e2897d1286154465488c509120fe458f823505ea029c782426b8a2e05d436388d304d638545848edd02ea234c28b826b1c2a2c244e2800f137d0946003825110ce2392128c007197211a4365424384a2090a123cc6f1bbd090e121829d113e24aa121c29d0a2e090c4948361056a0a241568039055e0ecc1738ce902ea003412380a5056e0d8c49542b78bae38f2123c29d0a2e05d412385e2855f0a74121892904a224742a8825312310a76121829d0a8a337c14c429d848624a41b0803905120ab41d982e705390ab6006862f11b50a7648f82b5048624a401c8ce9123213b45b8883314c60ab419f42898e2624a2121c243022e1c7c48f4243864600e415a8251123a2b2467480751232039c08b891e81cf122c2a384ed17dd02ce39480b30dfe05c42c4403981ce0a3c01c851305120cfc073828f0486247c674891909da001c15a8547091618bc38f8a411066298c25482ad125208ce03a8ac880730ad4073828f046624a456480750486247c01c8ce9123213b4003862f0e3e29044198a63053a347448e429d81ce0a3c128423381ce0a3c121891f007233a448c84ed056a1c54119883314c60ab414e891c855b35ac653429d81ce0a3c121891f0e2a2494011800e8467039c1478243123e08cc48c403981ce0a3c121891f05ce38541868323063e24a456a869d0512344c04b83bf0db200e448d8353098624740ae8545019e2cdc18e428981ce0a3c19189290d3a003418686d30dba090c56a82e7123e246414c86f110962a64119c62f164d00e6073828f064624a434e831f061a0b9c121891f1a2600e436c891b014624742708233197d09ae23f856b0bc1090e073828f048624aa129c09719d20c7c71342438a2e045c0ba800d056a008c395889f06c6178c23f8e1519d2090a128c0231255091e395892a8487029471e40e7801a08e447180e709aa136c27688e511d205d412188f5048b1cac2d285e28487039c006823911c613b4474811702ea136c47282b511ea008c283872b014a11fc70a8e3c822f05d400682b50e5e23fa073c00d09b208e447182b5022e039c123825111e62b2412c8da300ea06a40268253148220cc5318243142e12344774243801a0914121845708ba23a439780d884a700343f2425181ce08e400688eb06ba0942123c00d01ce08e415a8247159223cc1ae800d11d60946473882306ed091e03a800d01ce136408b8239056a09641f4835d11d6091453188330c46271a122c7bd11ce238c0038243194e12a447488f30a8a)) (q (ReplayFast.packedGroup 6 0x35e428e42c59af20b1227ccd79124d13866bc89c089b335e44b344d79af21482267cd791311132e6bc89c8896b35e436244b39af219221b3cd790c890d1e6bc89ac868b35e432343379af2273a160c41d0a5d0ac66bc887704e2108214acd7906ce267c4db854b17cd0a26321891684eb348c5d3893683fb18a41d48b3883bb036440e8948839b17ac2f684ca833b35e4705892704ea25520acc1df1c621e4c5f940b190621fc45f2400f801e163442b400f801e1bec08c86db016103a6328819d0c9d02c635c89b680ab35e474240239af21c443878e8480231a4c343828b140e1ee2007c0231d76003c0898011039a0452008cc01085e008c75d800f021a013451080231d76003c086804d022614cc1a3845b0581003e0088023001e10bc2a08ebb05be2c6c32740119af2008c0078c35085e150402a89b10c461514539869102b230042988295115625f40ee801116762ce2007cd7900463aec00782e303f602c4158400f9af2008c75d8995001e0d140118ebb132a003c14481fd01d2050c267428980463aec4ca800f17be0a2477d8845066e013409f8eff00e50cde0fd82210ca10a266bc8023132a3aec0078ce709660b9c3498337163612d40fd80750ca601cc2168e76801f35e40118df7001e109c0ee8a430ad60a22259cd790046265461a8ebb09ae1c1c187800f09660a540ee44d79af2008c75d830d068b0c5467c8317084e07f4058828881d3290c074842d0689133e0118ebb145e03a225ac023186a015448889b10c460f32259cefb0a8218642138c5a895f35e44dd44ad9af2255445f80068947144c6d9449d864612dc380448f80460462100c6a5133906260c48200891308b431844879292054c46142838b92172c23a828288ef251c2a3894c88bb11742da433782860cda237ccf916a1113e4f8893e80532e2c014444b831e311a221c29718d106c626081b1078a183459f406580ca36fa220c50118e510fe34a85f9199510ee0518b0284731ca411c84338e52392a0dcc30d04be096c15981b8886307ec5c444198d4217fc39e8de908ed104e30a839d199510464188a0311190fde1168c4c87c337f468c83e10632168a12bccf9078a185412b84c087eb143c15588d88337309c0cd83f4879301242878095098614fc1e4435f84be096c0d9882a805300a41fb433580520cd20e0cd191bfa14341af8734833b07ec0e08435084636c40ce440f88ae112a08cc11913350f7e04e8e4087af2a0c19a43418c72100a14ec18f1b421302138c00d0293144c0a48cde83af18b448241c58c8236ca0c3c7450f0d061626d87170ac60a5c2448a95088e3b8441941378e561c3a066c9b90046264a062c991004626c2016ca031e4900ae31b89eb078619645528e5d1b6613542888513018a29943cd802b0cd2061460e86c1005a21c46b786b90df604da015c0c50f360f0c31b8db30a22397476589eb0be237446b7802d10e21ae401580cc805b031431b83c30c260f6c01681d70c3d04de0ee8ecd0a8a15d4417829d07ad031635c86371b6614444f580c50e960f0c7658b8b098219cc2898e5d0c2602644218a31189e0b8c06f40c58c6e36cc289803d005a144472e8aa507863b2c30989eb030e06b41a086b9155219ac398809909822c6c09e813704b601cc0e283df0d821fb416488250189071613881c4805b39741e1863713d600b45e584611c2d0d0631b83c30c2606b476589eb1ba219f42608f17179602420c3c6371b66144c1e18ecb0c2627ac0c38c0f1086005c1ef8dd10cfa0d021efc637030a187c1ef843087ff069c31c8d9287ef12e425e83bf10e201321f6c6ad0436382a1f4c1b1096a18521f3c69d0a962cd21f0c7270afa22ca1eec6b912450f6625e84b9012a0f147a943d7938224a459588d4879f09f46e783c79176243a1aec35d11cd0ec63308440848b14240ba8244841f05d4155830d0672083a1d6c6c31aa10c762cb831c873f1c7c32e847304dd0e366f98c491582391a1c5c021003a12b21c4c71d0f250e0e28c89a886ff349c252411f89ae31c43448d8e80c7018c08f80fc821f043c16f41bd837a33aa1bcc34b04a10dde6bc8cd286e31a6c4dc436196ee390a00cc32300321c0a1afc57d027e08842da804c86b700ec68642118f321b2a06cc0d909c2287206cc6c710ee27244ec84d506b60d841af88731a1e001404b84bf0a8a0f0c1df82111316052406c88e4829300ec15c87af029103664c1869f1236252414581cb01b220cc53d8793130a24cc35c8cf910de2b342d84211812e343c60a8b8b04be21ec1088651130d0da64c58983131a146440243618e3e26021afc981123608b4142835f13061c7c3af435f8d460f0c25f889100ea36cc32088e50e3e219c4198aa106be28d4727435f983a261a1adc6c113090d662a2848886a336ec2c08b728683359426043018e52001c180874b0b0e2b4a19fc1a51c5d0cee15c8ca2866b024425e43338dea0cd44ff43318e06088c5c5432f812e3bca193cd791d35086e04b82b9036609720f7c21b03dd0c861548dce863f0264424804c862306cc3208c548617213c30a430791361852180c0070e52296437f858514d90be631688fc85df1c7c59984f70e990bae35c89a885b7144c2614197832e0c045c642d7834a064216ac8cf09d22612166c8cd09d2260a160c8a10869) (q (ReplayFast.packedGroup 6 0x203413240b1833a04d438c85b51aea0ac413986750cca07742d4895912920ef4058848e814b067409a809706762e2c26083a1182a0ee4051827d04ba069403980f705ce35d438c82b104e6162c33a86650a3a133c26c80a5089e16d461a848f0dbe05f416780eb0f610e860ce827d18350cee194833a84cb13642478b210a8a2c04260865901fe12ba075c4750fb2203c59085cd0a8a057426080eb073a27720eec19d026a35d438c827304fa162c33a80c90cca16a4256894f12b221944a4894d122a25141de892d0c52123c0558265106620ec35b81dd09221fe440783a110162fb424045a985160f74495427384e6077c14583528b170c6460d428985162484144891e877b14444a7894d0c86251209ac13506961442108cb530d020f145c58ea8810f1a8c30786150c42063c108406580ca021a0f7c42d0a7106fe04c89fd0c7229941e283bd009a02440df81ee8a2f3804048447f884e1952074c0e913f10d8e18687090c3210d408982de848b10bc3274157891e00ec0ba85170e562f4412281571a2205042c585a908fe0d8a122c51702ea2f4412281410a17142c01d87a70c1114d6213864e85c307ec5e986190a6a0b8238dc42d0c311c5e5fe85ce834f069c387c1bf19d51c1621a85a10a711bce216858f0e09043e6a7864f085a10bc2138619086a37dc08743db82ea145c1ed4641884e013223ec47d0c81179e2fe86010bda082400f43ff89162c9c276854715c90f6e01d8bd117ba0ffc78783db0bcd190621a80b90c13142c5ee42858c121bcc14382850a7511f601d864108fa145c5e88b4117711c26216864e8e0f0134086853c8e0b1b6437fc42d0df7167429c46f78cfe025405946db8db613dc2a58c328deb109c29c415781e6055c2f146f387ba1822378c6bb01b11bae0868118860b0a1c488429b847e0a6c18246e98d7a0002373c02b1365128e32084a28dcb15b429c46e18936001c2a28c870ad91b7608a853c85570aac77a46d98ad615bc026406f802a01ba36bc25b04be06cc16446d5877a183a340c6391c1916be2a284a48a4715e42d74501822a0462093c501078632247578891096e049c02585228b5f15dc02645ab802a004c07844398b5e16ac21a43d58dfe1bf42bb8a6c815b144c54d406989220f543e787d10fba1dd405680690a5610e420e42ef89ee1c8c31686d105de151441e875310722d7c3408b008da7151c0fe46178c82185a290c4db0a422902357c60f0c2a190442145218aa227b20d0cb7906260682047c495011d0c0629f830106c10a1e35c8908826b04d427c82870a41047e2cb811e8b1b06742c646a98b6a1aba02cce8900b109e6245827885ef18e417b414b8afa052a0e1c6a903851ab600786ac83d3003c0f440e99a9e03a233ac15104e1164639486748b1f011c78d45238a46163a2c5c5230b211506291858a8027148c00940158a46005208cc541023114e629c81188a7b14f408c4115822a0462363c899023110a621481188ae315c408c45758aea04622bcc579023114d629a8118821b043408c4113822604622b9c573023115de2bb81188b5f16bc08c45a18b4204622cec59d0231166e2cd81188adf15bc08c456d8ada04622b5c56b023115a62b48118885b10b408c45ab8b560462217c42f0231109e21381188d8b001c36446a78dc6003c37843778dc6003c58f41cd8d2e073208fc547023d007600e874282b30ddc0ac42b78d3a0ada2c6c58d0f8112ee25d86a68d5f14c43c646a78d5e299a02cc00700b1157e3538aae84f3157c13c45b7859a16da359cadb18c10fb62a68d9085ef0c841f6414b8dea052a03dc69d00f5070e36d81c2852f0a5c17b42218442218a356c86b120507a60f4844e8407080c04f46a185aa39121a3ceb5068d1a5648584f88d1b0b543c440a18a9a0282344c6c3099507f627881fc82ff14340bf41b1896e06c2319c01d14190bbe31682ee819f1a7406741338c6604ca343c6a70e351a0e18c87e6833f126c47b401f803e067a02ec71700b919e60258f308cef0a5c54840c1803e03021a1c72b068519d61918a6a8ce31ca451646578c82379a0bdc2b302f5194e2a38a1885630ac426542cd859a0d1a324c85d1105191e2c28a3285ab0b5404f42af855e133a0f8c1f109f1191633686e88c7f188c61a463b955613e2085c10b110518c63f789028c572af428844e19e7e138230ece7309c1186e726809e8bb7176c25746138da6113a306ca37089d18267788c348c07259425742298452027a2fdc707186917e670484ae8bef2a244414305860a14822facab11105179e1db8a5e8baf175c14b89510bc31ae44ac45d792121b042e245438a8604622e3c0d108090d7e6bc835e8b8b35e44ed426d9af209b21b0cd7906c109ce6bc82728b8735e442f40019af20002052cd79014916ee6bc85ba89cf35e427344f39af213ca1cccd79073117066bc861a89df35e427740df9af2037a0becd7902f916d66bc8b6e80af35e402b45a59af23cea0adcd7902b5168e6bc8f188b1b35e44e545879af23b722c0cd791dd115866bc8e828abf35e476f44dd9af213722aecd791bd915366bc8f388a7f35e476644219af21082299cd791d2114c66bc88848a5f35e443b451b9af2146a164cd79059114b66bc87328a4335e4478451d9af2268a288cd7912a9141e6bc873689fb) (ReplayFast.packedGroup 6 0xb42478a1d0b2e16ca088c04f06c2005c2eb802d02fa1b2c41d880f10621fc44198421050e123c04d894f129225144a681df0922354c1e9848102522a2c052c9510d8225244328307122a0324055818702c9026e0278017005a0d842eb817d0d9620c4501809b014a02b41778962815b1ae401640a5850e267c44686c1123d026e0278361002e175c016828702fa1af41a984110d9500b60008017802e1af401640958b42167421a402d920e005e00b86bb002e070400b853b0afa005c5758727009e0a1c68c82850d4600b435c89ff0cd22854337833702761b2c04d88310a1e07fa045c6df0b7100b600b87270afa2bac016850f01161d2c33981788117143c393857d15d6119433d8457113e177a016c04f002e15f4393828509ce02944188a03005a37bc5bc879507b900b600b8d1905ce013c143857d15d61194142867b08b60fdc1ee4017986a00b400b804f050a2444495822d137e107c287857d01fe143c2be804f0e1602b425c8075012a01341da848d043a022c1738b7b079a188419b835b00ad03fe4de80ad066637d2016c02d1869019615f8654805b005c287804f050a15f44df806518920b9c0168b79122225ac31680fe80cb26fc00b80c9009e0a142df849b06c205f43658831107a280c3a9891112b224ac116811112860ba453483cd024a059c3b680648223143c2be83c9091a0b9c07fc3cd00ea12f2016c4b907b20f143038df4802f30d400b850d009e0a142be81111af6322c03a89bf005a2de448889591362250c31f80fe8223005c20f89bf002e1434027857d06c2009c4188a0303c212f4016cc4f005a04fc18d8d65005100b62468829008e00a2013cf451d8a188c1664017986a15f44df802d1af613fc25c8017189219a41e2813f17d6013200bc075007e013c162828506c205f47628833107220645508b5f0e9e005c173813f1aca375435f83671b6e09fc5518249045a327c790401782fa013c25c803f058a0a14381865919c2005c01386bf06ce36dc13f89b112d6066c47a402d809e0a1427380a5005a20c207fc2e90799029654982f90da1013e0528711009e03ae06384ae814b044435e825d014a06c460a8585054203fc075817d1cb61c6421086d11062280c18c81d5125a2dfc48a41d5814a09740d882e7182a161415080ff0e3203ac0be8e5b08423322088c11104b226fa088c71901ff03fc35e800103620cac194817f02221b0c07f4111836230542c282a102fa0b9c12e80a509ce1b44791883c81ff06c460a858505420c64173825d014a03fc247811103aa191c12383078a5e12b448a894d0d9a2c5c24342478a5e091c5468306848f26741238a0513cd07560d88c15022203fc2c282a106320b9c12e80a502fa123c35d853103a90c1e7a289e70d16260c2cb85b683ab1b4441e875310621fc4501824706ae121c48a411181fe06c460a858505420cac18c82e704ba029439384e307c2013c22b81d5127a2b841ee817d09aa044436840ff937e013c28381b1063230542c282a104ba03fc32389591362158449581e10c7e28143dc40ff836226fc60a866f0b0a0a8418c825d014a05f407f84e70da209964188a0303c3256446b892b128620544c641d586560ca40bf41b184ba02940ea8f1d03c2025c28981b104be0cbc0c782651a320e842a28b8b035212fc35c839d076a1aec02b848f01b21b4441988310ff21fc420a899f130a354c051807301ee2a9c34786df1a2e24e20f0c1e10d7a09920f0c3a1096e2e2c0f08f1d074215f425b8b8b04ba01d413286b9082a1aec0ff830684cb3c7413283a187423c7424680990e061964624825d014a13041ce825f0d72063c19b833b867626a21d0cf1d091a026402781d50a0e143439a433b8d3e352430043078a5e20c43bb8f450d3e1632167c83103ff280c08341d584ba02940ea84b703fe05f42be86bb08421b4441d880f0ae6151435c8963130a2c844cf42658afa0966283804e83c3097c0d481e083ff07542be800083c3097c0d785c283ab09640ea81e104ba02940ea8d191cb6123c35c899f12c625444c2859705dd078668c848d01321aec16741d584b231240be848d0132013c12e80a50a0e35ec38c84e70da220e43a781d504be096c0c782a90d8207420eac25918921c0c02785070e32123404c8d7b008e012413284c1150e0e540f081d5096907860ff8f2683ab11bc43785c303aa078430f4259937e1aec4df870304b23464247825d014a0c1c04b815b08b6336a183c17d08421b4441d880f1342261c2cb86a885b710a437d42cf89ae12f2158c69f135103ae04b80ea8543305418c8673078a0c1c260427387ae013212ec4af009e09743938c3484cb123404c825f04b6069416440ff89fe03fc25c425d895e013c29d850684b312dc50981b10d0602643a58b3f0e060f14183421991ae0a8c4ac41dd92b20a8447a40eb877e0b6a052c0a50dd21c6412e83190afa0964075889b0982113422d884f0bf103ae12c8049009609f405280eb078e05fc01f825d1976077433983e90cfd077610c81dc84bb15f412c8049014a2d6424685f884b303ac052827d182a2d6412d8259013201340d783c683bb00fc1b381f481d70294058c6bd186902960588c35016202940ce81351aea19d426787190a3a14442da8097056209cc332848f17ca05f43fb87f516be))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4295415d8b2e2612063c6bb0059023e0ea89b280c700b435e80c70b6a005c0ae8063129e26744b98921127207040b3406382ba031c01685b5047e123c00b800703ea07cc24581fd00c6253448a892d0c461b7c11a86c516720ffc1a7883310621fe43f889510d7e219424581df011e2522031c02d0b6a123c2458017000e07640b38833106220ec53187f1101e294c25284a90746018c48986df04761aec1a9891b106a339424a8bfa80c7005c2da81d902ce20cc4188a03051600b42478017000e32cc0f7848b14c612941d184a914a602ac3fc87fb046a06543be87df00c60b020ecc5b503b107ce2da81f3128d07d60ae80c7005a16d4247801708ee07cc2a381d9923e24dc31181d883e718c448c893103b31b140e0c83114060db20aec02d05d605740ea895082bb00b435d819b018e00b42da848f0916070418c8017000e07640b38833106220ec40c8a63101e12a403a8cb104b6063c13e81d51246122c25283a314a61fc450181f3091607f44c2865f0b2e397c511815c83e70cdc2ff81ef8d2e099a0ecc0c7133e075635c802c8383066c01680c70b6a123c00b85450a8e11dc2a9854f198a21d448f86590c461b1441e87531062280c41c8b5f1066206431186850516099c34b84188337005c526802c818f00b439381b1018e066a0d8c3510b0636ea0cdc02d0d7a00b43938725033624f400b80070bb61b344188a0316fe24920cdc4e30e4e123c18c87011712085443d8c4b05c60d24037c01300dd04fe0cd828b027d066e48c84ed123d065634c8cad043d061e2ac8502805b00b400041438cd21bf452b81430ca2193c1098a3d009905e6324885882cf2c9c206863a82c317d4436415d99ca1d742ac8c66827f251c276894c8277122c2a98dc6826b09f41428dcf026904a608985a10a7903ae14589170c522482051c97512122134467402d814600b44df80eb1d2639e2075c9bf1372028c33480eb005a18dc5b58e4707820e3457f4111851624aa051c9b90d7e028c4d88c35002e16ec311898d12fa136c36288311406241c4a18c3512b20db449540a392b230d44df80a30bf60774151828b0632235c49584df1b3606bc5c440a3802e16ec4d88959137e30d4311898d12fa136c362883d0ea620c44198007093e280c5318819186a222c16584db0dc6028c055826706ae31d444686970612082445e405b80b607cc0fa81af031503fe2238449161d03e6213845e805b00b461a40eb998a10c4328404f8a7a07bc0898434805b320c02785bb137e26e44c6801712fa25ac55f883d0ea618b44ac802d144e250c31c88f51cae1d1c1738911189215145c4834d073a1ce2016c017029a19a44be896b157e20f43a9883314c625640168b5d0a8a312466282e70bf60d5a016c669002e25f42788959073a311c5a988f51cae0b9c624802d15fd013e4dc804f002e16ec4ac896b12fa2afc4a1883114060db4452404f8b7626fc4b580170b3e241c00b89591256320c4d8897d09e218b4003814d03fa17641458abf10720b2c41e87531062280c3a7883314c62064278862d11161b8c05180ab06ae099c11687b5009d02b60e584b28157122c1d586b48147105404a856d0dca109c2178df3009a1b740868828809f1a5c116823705b2082a016cb890dc206d4140402999b202745b64017809e005c38880a3137a26d401685b50afa1194196813b015614342f18dff005102ae00b8711014626f4027802d0b6a1af435c86bb050e3014118809f09ce05f414282cf149d028e0758016805b16ec00bc0a3002e02b44a84017809e005c01683c3015619a435786508157005c373802d8156013c01682870bae02b43518f0b0d9620f43a98627127502ae00b804f005a0a1c2eb8111014b10545c580878cd21c0c1738df3078a130403a80868137369c5c5406796a62bfa00bc0a3015a26a40568951014a02b402780170bae00b4143848f06c20cdc365883315421eb443e899f01361b7c11782e900ce110c2f683ad0155026e04d80ad1275019e14382e9045e123c1b0849b15421fec576824d0932125c0ca87450ee2019c07f82e915e1029605689510136013c5bc80ad002e175c0168287091e0d8424d83370d9620cc41e8aa10f5a1d4c43e899f014a04a43488499092e03e449d40a58d1e17ac49d89230d660ba40648243014904a624787fb0dbe24ea07fc36101fd019e0b0806681ff0cdc36540fb89222612055c5eb0dbe188c05540f985d22bb41e681950e761dac16885270a4a20d43e940ab85a20e7c07c40a59dfa03ec244409b805a1aec04d80a38a7600b204dc02d0b6602b44d4802d0d7a044401680ad066e013c00b80d906c2175c366883301561a4c34788310fe2123c09f82870136286c41d880f137a124426483d11aa6028c3508513066603fc2358b290a8a2e2c37c80a511d9044605689b2815702b44d4802d015a005c06c804f06c2175c366883310fa026c09f8a1b091e20c43f88d53092213244d986bd091e12443fc83ef02221fec491868d0156144c1c98a5501fd0446143822d07b902960c7831d0b9207ec01d815d08da0cc407981e5082d026e016853b002e1084016817d0596013c143848f06c21b8c2eb86cb106620c441d881915421fc440781110d2628740ec813f0136253c4a489450a2a354c1e9848102520654052413f802e) (ReplayFast.packedGroup 6 0x203c43e8a630e3e0a140088301050e123c1aa86bb01b205340d58b7912ea017c4c1893901ca292a02fca630a8e02ac25d871f0a8e2b9c6e4805f063a261202fcbfd05da24ea021c01900221a6c4d980338d720066008805f0b02269c0198323003201a4003897d00c223d4317806b1cd6010c03a81b507fe148c63f406b937201ac034800700be057c2c0806111ea18bc364883312fa006400880330646020400280410d7e053428d80870e961c0c2a28523036a1342043c2b502e2024c07a4081803201ac03088f512560a3c034800700be057c2c0862f0d9220c43f8897d0066269c46b803d0d7e263427e8cab0152165426683d1010225ac31b894b082e148c3d08538810318bc36488390e9e11d401a8133073a09bc69a81ce80d70184034805f0b0200644dc89a712fa23d4317800702be1b2441d880f091620c43f8883314c617c407e814280c300640198061137101a600c801100660c8c25b8c7e8033241c4dc89bf002200cc035800511ae01a402f89b11256006447a828f0b0228e44188a0301161afc4a18b05131901ae02f808102be25f44d8892b003223d41478581147220ec407883314c6206431185610066269c445801106aa167c4b589bf0c4a11d409988d700d615145dd84a70b9e19740928bfc80d3017c040897d136224ac00c88f5051e160451c883314c620c401989a70022194c4b58005137224ac3f8806911ad02064d8892b003223d4147805f0b0228e441988190c4600440198323010215cc3818659137e02c414e825e8033004401980870032004415983231d86148a00cc0191371021e0198011056626c4311856100be269c2c0808112fa08cc1ff408180be269c04380811371021e0478032810324ac4d888d70206330441887f100d3054c0a14033920e26fc142811f12221a8c02f85810cd200cc47a80df10ce01a429988330a8a298c040897d02be122c252839d0f7d020602f8581050a2444019811f014a037a019c081023e19a4488892b045a0a14351805f134e160400880c7057a25f40af86cd106620e455087d7010e00cc32b80ef020900ce334801107aa01a402f80c702be269c4b58a2708ea00cc0658c490a460b4c4f48482810f1a8c366883314c6122c2a384a5073a2d4c4dc4081823e19a4142892b1222017c4d3858111ae13ec52d883314c62a84040897d018e037c04d808682871afc4c6411f920e26c431189110d46017c2c085a31062280c142811b801624aa077c01105ce29b44fb83c1089501a6334801100d2148c2bb80ee820b148c62440338c4200cc0f1890d07f9032e0088a6d064a0dd423f84270316213c0f540818102358c42882e7019503be170842d0b1d032e624818f0a8a1ecc623408b80d215e404540c78cd2004410883708163004419180990ae61232047c011064633a2045c9ff021e0042038c439009d01b648f88cb0f222602034c01106261c0c24686eb085a193430c885280cf004415a88fe80c70af41ed40618bd2004202fc0110e5a26fa016c48b178d005e24e801180d2017c00b80110196132a008c011005a1c9c0a1802d018e017e03080b100be0a1403084f900c61e8c016805f00160a1a031c02d00c2018c24780171206122c0368547000e298c252839d00ce027a036c061002200b428e87270286018e257806183aa2544016805f0bae005c003806d0b7e16d4366848f0336122c031826303aa0182031c017000e017c2eb806d0b7e16d403181d50d9a20c450185ee80c7005c003805f005a0a1c2eb806d0b7e16d4366883d0ea60754247806301ce09041ab406d83aa254401686bd03aa267c0cd8721005a123c24580110e4e25e4173806d00be2de414385d7002e001c366883314c62a84125818f00e219a46238aeb073a16ba038c017000e017c01685d70d9a20cc008872712f20b9c247806d01162de46fc893c80cf004402f866900ce311a008c069011e005c00886890336005c003808f00be175c0ea8011005a123c2da80ef0916098c50e80618d860182008c05f011e00b400b80110d76132a008c5b50bae0a1c24781790d7226a400385b512ea2544245833700e2004449140fd8a8e12942cb8e5f1642124c0c387e080e31b344198aa110322a2c07e87fb045a247c31d8547052e01c207ec6970d9a20cc5508a630156110c54585eb0c66093c2f9843e81df16d436640e5823e2672047c02d0a7600b435e802d002e075404786bb0815031e00b86bb116d023e0ea805f005a175c00b808f018e0cdc0038f570d9d031e39380e480bf017c034c1d5013d017e00b805f005a01a407781d5018d03be39381b081971afc063c97509da267a034c0c700be005c45b405f805a1af402f40619076203c41887f110661fe453180611309018e00b897480c3151c25284a90b2e397c6a98d8f0196124c1f8806880bf00b435d802d091e066c245801700c6023c33486b9142616d42f8800700be39e431086c5106620c441d87f90fe2203c4cf854707fe2ce41ce830b188e106c0d984b3130a0fbc72f8d531b1e165c18e838700c21ff4294852b024a0ebc36f80fd0f021f2a02fc02d091e066c245801700c6023c33486b9142616d411f800705960c646628415020a27540778545086a1b340d68bef0c9e10ac211883300be01d420d804d0ff21b5c08d80c9010a1dac3bd8a1d02ba)) (q (ReplayFast.packedGroup 6 0x308c05f8659130a258c0f98611015a040208cc6bd1371019e4a8801180221ae403340118022027a051c30f1789019e0088c3480c715ac21386f30e09011e2cd86d90dea1c1a008c0110d720064008804712220044360892b02be04ec03188f50f3a219a031c063002204640af88d7131a18144188a030d823c92031c9110022046403380a300c61b040af8179827625ac495898d045a281c0eb41338cc211c403d84450265058e20e812c82331afc00840d5974e023c2a889708147004401bc6b900c1004601987130021008e011815e802300dc008828502de26e2008c909027626e435e8923045a004450380b6802300dc00580a313721af4491833d0e560334102813b02323c2c08e897501aa233c15e80108233072c116898509221b2c0358119007a20cc4188a7b1406040417381771566233a080cb8d0182022a06ac48b02c5028e484813b0202028c005813b1276261406a88330d9a32e426a823b0451028e09d80a30203088405bc86711d9028e0058037027602dc5bc893b03b2035441986cd0d96135478581c50202028a05bc00b006e04ec49d81d9045e035441986cd0d96135478580b7038a028a08ec50d0389040615e817508fa142a073c6bb130900de0308287006e08dc6d280550276039c366879d1245039e378806080ef003c65f811d063900de019899f06aa032401b823700c20a1c247826d00aa04ec2a5887d124623b411688670c5e00f441d806b032e203c35d898517fa0c7201bc033133e08e41658061050e123c11b8285001617c40e580c900aa0d5409d854b0de205e43668833107220ec53d87d7101e082c5d381c30d4e198402287490ec21f2c3f1877f0eb600dc03b8baf047a128c785810112ba165c40440778d9a20cc3fc8a630916039c03b84a5025a029c20e423d8be2126c28281c51e1604044b1423980c208dc4cf8287050a015409d823904421b3211cc48f0a960a1c00584d509da13dc11c823b838a25d211ccf0b125e0bc40f542378d7a0182119c9390a3224da118c571078a109c207845e8457152c4b842219066035449d41638aa2058a02ec98d12fa136c2a8805c843f196403d421586720b72109c569042304a437f843482af152c007c00f154d004600881568417003c5a64209801e1482103c0110529008e00880228407003c15b41ff80220da20fec00f055901ee007807a814f003c053401d801e007202cc00f00b107d6007855e83e7003c5a441ef801e0d920f5c00f076507a6008823c83cf004413c41e3802209da0efc011053107660088e5083ab003c46241cf80221ab20e0c00f06dd0176007805c836300440f441ab8022080a0d0c01109c1066e008867c832b004430e418b8022186a0c3c00f07d905c600885a482d300444f241678022079a0b2c011064d057e008858682bb00440b4414b80223b220a1c00f1dad04f60088e9c8277004429f405580220152096c00f1b3904960078d30823f003c694411b801e30ca08cc00f19210416007884681fb003c4f940ef801e1da2072c0110a59037e00785288197004449440c78022255a05dc01111a902c6008897a815f00444d240ab802225a2052c0110b25026e00889ae811f003c376408b801e1bba043c01111e5020638d81188017019c040828700220c9c19b861b0d9620c450186bd0016248a041c00f0cce1bbc10485fe810326e4033c01100ce1ae448889b113ce20c450186c1023501ae00786610aaa01ea034c7090869019e35c858680c3004405d405f891e25f2023c6c10509010e00783030aca020c3d5403d801e0c0c1d9812d079900ce00889b6803300444e240178a7210bc36e400f801e0046008853b1869004600880190e52010c00b86b9036226ca00bc0690022006402185910646350c394848f002e15040238141027a38f4735806704fa018401e8033124a267c468871f04a220c43f88153130d00f60218069002200643948d430b22123c00b8541027a019c030814d09de00f419180471c7a09f40a08e6b000e29442a286690d72094c1a2883310621fc453184fd09de001c4ba84a5130a0e7423184c50b2e08aa00bc069002200640218a510cb2350c2a2872906aa005c34d8b8b00be081c13e82a700c21ae40d582b101b2015c24786cf106620c441d88190ff21fc440781bb133e1c7c49d89870922165c6a9880b124a02a4404406980220064021859114a20acc0348221009901a600880190086350c1598d9880bf00445288d430ce2052a021c0190d7a006414380110602010c3b1803300d20a6c03080d900be20ec40788310fe2280c4198aa114c608e421985450be2123c1aa8087133e02044ba813b187a2b9c492808b00d5020600c828700d20a6c019804300221ca452b85bd01de12ca035c71f09da122c2528b35030e01aa034c0190086004421987630d7a021c11c8061029a036414280330a8a17c41808287091e017c41988311076298c5508a030fe2203c4cf80690102022e2cb8986810f00443948b79067a0682040c71f0b9211cc59a835512ea2b9c09d84a5187a2494035c5cb02ca09a43c187850ee61f1c35580ae80d30a14008823906020a1c3948a5703560e5c1738b791761018635d801880bf192c366404380321af4021803300be26cc396801080bf00644cf828500220c0419b871f0d9620cc41887f11076) (q (ReplayFast.packedGroup 6 0x19d402b83470d9620cc53d865b0116078c4a18dcd12b106be09c81590a9a1a74132802682ff035c32d88cd1306054c490413982721ae401c4139801604e40af803902b200142798a951062280c0bc817e835726c431181968333015c03d41798d7e00e209cc159027200e4015817900ae1afc0cbc15f0d3a1b2c4188a0302ff250c4c688d7160a24aa0bcc0610016060c0e4416f90b6250a0acc6c1007104e600580390d820012093c5bb0d3a2a544198a6314f6129409c8ee71261047657c8930817b07a42a880bc82333ae44a140e78332002205bc69d152a029e53e80d4814316d413a8ba7129900e601980390a9a028478589b9091e1a7405386ca814300e42a680a10d3a26e424780b7040a137454a80a7906629ec05380a112e902de00580e701ba00e42a680a10d3a26e424780b7106629ec4ba80a78aa22f9a01cc00b01ce028434e89b9091e00e40538f0b07321b3c4198a6314f61c4c35d814d12ea15446538ca9094a023c03a82e7073a196441f84b30c1d029e01c80e70be2028434e89b9091e0fbc35e87130d76137454a883314c629ec060893b07f225d42a881d500ba029a01cc00b137200e439580e701421a7424782b502ea02b478587130d9620cc53d86bb038e05344ba855117de32a403a82e7107e06da083c6a512e5039e05089b9091e25d42a88377135103862a88974815b002c002800d0449028634e89b901c2153408e8f0b0d9620c4501811901421aec08340a18232038408e89630142049c4c240a18016039c10d80e10a9a1a7408e8f0b0d9620cc53d80391cb602b42a280a0823b039c070854d0d3a00e408e83c3016e20cc53d87e9001615144c787390141049e27281aa81eb174400540e78d3a03842a683370d9620cc53d893b13521a944a840e183161a7401c89b902de038478580cf0d9620c4501893b0d76233c4918b051309038601c80e11366002c1e18739131e1fa2070c18b137200e40b783370d3a3d5c36540cf8016143c04b82b502ea03d40a8804080b31a743658a7d028500e6019899f019e00e4067869d00b201544dc848f0a96049c78585310d9620cc41d8a7b101e0a0c35d8158819f267c34e8055019e3c2c36589b9091e20ec407854b12c62c8407340cf82fe1a7402c80551372123c0bc84ef152a20cc41d8a7b0ef2035400d899f14f6298c1f785f106aa1a74247854b019e083407083fb0d7a1984053c7610f92298c4918975046a122c25280a7075d05e64cf812780aa1a740bf8179106626e435e812682f31b2c3668621154a0362093c00b1372123c34e805900aa29ec5d386590622049c06c8a9510621fc40bc898482ff01544cf83370d3a1b2c4198a7b13720e0c24741798922165c3504059806601544dc848f0d3a01640bc8f0b0d9620cc53d820682f301640bc803902bb002c04b851318e5016634e80c900aa26e4247835502ba3c2c3658833107220ec5318a7b0fae203c02c80d101aa01ac33180e102fe267a0cac48b06fd05fe34e854b07f6258c2fb84750e2d0386430893103aa010a02cc00b00aa1a740ae8f0b0d9620cc53d805909660ad40bc89b9091e267c0058cf70d3a2e9c067865905ce1b54070415d801605744dc41799372016402a869d004a20cc53d848f035e0654005815d8d7a001202cc00b0d3a01544dc848f02fe3c2c365883314c629ec0cb81af0366086c06880590cb218541ce815d1a4a05e20d7c1870466152c100894c832f002c02a869d02fe3c2c365883314f626e424781970366086c06a86590c2a0e7400589b9091e1a7402a8f0b0d9620cc0688a7b01aa19640d981af038225c42a88ace8383002c4dc848f0d3a015478586cb106629ec06782e71ab106be4ad8409091613420cbc17f137206542474185830a25820cac0550d3a3c2c365883314f626a428c899e830b14644af417f80161a7402a89b9091e003413880dd066e06c4365883314f6061c2a8817880731a744dc848f133e25d401c820682bb0574400893082f3251c4b8854b071105b64ba84f5119d02b600584ff0afe2aa40b080ad096505861e2804b0cd605fc07e410585ce041209dc00b0366185a07ec00b0baa18540d984b28183058443440ad80160f0c64580ad088102fe00582b50a0a2362056c31f0a8a087a033c00b0a1a0cd202ec56505ea1a9a021c0111952101c653403d801606bc0d2898f04e5004611f800b8016030461a400b860a00442eb803d001605c405f80ad019608b40ca813b194100f600885d7007a05c403380ad001602fc02e862f0d72010a060c6b90079010e17d897d131a24ac26d8cb9030a070411681051066010c55080c11acd017601e86b900ce00440b885d702761b2c4198a7b01fa196455082fb03d6151405f800b015a0394030897d00ba24ac4df822d00d21c243dd85a102da1c141498c930bc9002e01e86b9017e00442eb800b007a00ac056817102f104064b5892b14e2250a05fc6bf007902b6360803c80cf00442f0803d813e00cc01e8067002204642e289b91212123c0b889751626212c54c86bb13a100f60198011023217140058067121205c409d82fb124608b401e86211e1618bc1e188ed038a128c26a8c07051900f64dc89090232248c116806705f600442e2800b091e05c409d87b900d607ac5c68677007a20cc2a2854b031e01d453d899f01fa) (ReplayFast.packedGroup 6 0xec063807f091e09c405dc13f014d02b601d8171080a20cc53d817d02ca01fc2478133030e07a4343810680bb154405f403b807200ec02e84eb00fd017601d807f007202b4005805d007601fc247803904fa02ec0dd8005035e06dc245855109e2032c395817505861c4c5ae80bf073a0b9c2c482170c29032e0058039007602ec0dd81af000a06dc278807f091e154424586130d3a03241aa81010e2a0b0c0ed8b5d08ea029c05f83a51076008433182f5101e1c5a05fc69d0d8a29f435340bb80ba00ec03f848f007205740a780bf0d7a04040db83dd051e23942cb83e680bb00ec03f803900ba02b635e80ca80bb00ec03f848f007202ec02e8225015a06bc0db855109e2046c79a405d801602ec06483550376001402e40bb801601fc35e8005019e002c01d807f0d7a001408b8039036e025c0b2848f04fa040438a854b09ee04f44198a7b038a1a9a01dc0390376049c01d817b02f100ee03f848f007206ec09380bb007605642a889fb02361aec26e41278362049c0bd8032824f06c40bd818b0016003403f803b036206cc0eb86bb024e001c24786c5106629ec0ec839d0c2a1964070808e83b300b45a1897483af002c3108402836301fc0d881cf8d7200ca057c48b00aa1b4c05741b180fe1ae40eb405d82fa001c03f848f00aa03440d881190b8e029c0e7811b106620ec330866301ae21e44b08a7b101e11d402e871683af002c006817d007601fc247803904fa1c4c09386c51066298c53d8975113a079a0e2c2e704b5029e00380a70d8900ee00581bb007200ec17b821b02f100ee03f86b9037600e40bc800b00fe123c00681ab007600cc0c2c0d900aa0cdc758883314f606144d486db133d070e00581391a762b0a0e0c2e7027106ee35e807f80fe00e44838110828f18ec3118146836f23841478916835f18d4471407f835e00e4483807e835f00e44838103001606bc4dc81cb001a05ec64180190022071c003815f02fa1014419881914c629ec4c689b1029a25f44b5859f03ea196c69781b6835f241c0d741b78bce04e20d7c0610072040c0d5c151001504e634e86c914fa022a046c00b0dfe10b42b7856b011a150a07ec3c508ba03f2075c0eb0271056e005845508a6056a0cbc4670015032e043828f019502ee0658291017506560f8828b0c55031e063828b0195064e54c828907790446088895882f3233c148892282df23d415288d682b3246414888c6820323a4147891e8077002c28281c91a1e11645f8403980721ae401d801880b30564005403b80721ae401c803b00b21b0408040bd817a023a0acc097053e0fca082c00b0c72086c0d98aa90b820264082825e80b31c4c01c86b900b1049e35d81c680b300e434e803b02f2049c4198a7b02de1964047882700b1049e36686bf038d01664df816f02b2049c2df817900b200ec01c866d0cd61afc0e38a95106620c45318a7b0fe203040c9894312fa24ac46b898d0c1632ac401859883270b1c005417b8682002a0b7c00b02b21a7401d8059007227f4161816f0d9505e601c86b900160164093814f0072169c360803b05861a7402c80390b821b3c0b7c831140605ba0a7c00b056a143c46c4127806e00e2039c6590329016601d812702fa1534093807300b1049e01d8073029e049c247817d0e26224c50f807a829f01cc4df4139928a18a44a741338c1a24bc4988b471271049e01c86b9001605e401d817d0d3a00e409386cb106629ec0ac8f1101160b9c6748196823b29840dd407382f200ec0be869d0072049c365807302661ae44198a63038e1a7408e413380721ae4005803902f21b0403089b103560ddc2a285d0824f1ae40af411d92fa167c0c9898c823315441154073891e01cc4a1815f0d3a00ec0be86cb106629ec4ac86a513610406080895880e7123c0af869d007605f43658831140620cc53d8819007205e403986590376022c047812f023a1b044a182f3136225f42cf898d1256075408c411d80160474247815f0d3a00ec0be86cb106629ec039865901160b9c04788190376126c67480610b7e2ae417982bb12d623d409988d6823b002c008869d091e057c01d817d0d9620cc53d80730cb2023c045812f103200e40e583e3136225f42cf81d50bcd01ce0bc848f02be1a7401d817d0d9620c4501883314f6298c40c80390d8201cc0608943136225f42cf898d12560fe40ea865b00ba04660e685fc80e701cc00585350391023604e817a80e7002c29a8651048a2b34781809903f2024201dc0390d7226fc01c803b005604e42a6869d00e605e4016808d04a220cc53d882712fa023c32c8b6b073a049c3158687023902360058073007200ec0158179005a04e453280dd073a1704413812680e7002c01c803b0c6e191401581390a9a1a7435f86c1029e09444198831107a29ec5018753035e01cc32c811880e7002c01c803b0c6e2dac30883c1076e06b4026808d0d8e01cc21d8942835f078c34a414f801604e401c803b0d821afc2a680dd0b82099454a403b80721ae401d40599706016201dc9bf035e05e409c805b02b2053c01d80570cb60d1a0a7c1af02f204e402d883314f6153434e811880b7153434e8a950d9618ac318814f09b6260a01dc65902f2056409c80391062280c0f0800b0c7a00ec15c805b0ca106be005813902b2153434e8179035e)))) (q (q (ReplayFast.packedGroup 6 0x2e408d85b101b607dc2698615072a03c2034c59b0a120212028c6bf00d2014400281710d8602cc0708337019e01ea059c6bb1e21022641987f9009101a635f8039000a003403486c3091e05c419b8089022201ea044c00d091e0014072859b007214242a28085807604a42ef8461086901a632c814b1b4e011a028c00d0072025c0d58c7d016615142bd80c702a2046c0d28acd008219440a54041800a05c41a58198806f196c746400d806e0032007c65900d2052a006c69d000a05c407480d9001a003c1008119005a01041a58379016e20cc5318a7b0ff2030435386610cc625d4024c00502e203245f7812b008a1d843f1876f06d60212020c041001a0342020c00d0402003c07480d90d3a00140b88337027a21f40448833106220ec06b8a7b0ff21fc44078048801f0014374400d81d20364002800d00820d2c0fc8051133e0574259800502e21a7436688310fe220cc3fc8a7b012e152c5d386a70cb20b9c36a81b1130a354c444800e80a30014074800d008205c406c869d06961b3441881f91076203c3f888330ff229ec40c8337023a267c024c69d000a05c401c82cb0a9607fc5d3800f00ee1a9c2cb849102421dfc10680df087a1d22020c09701d203640028039037a0144093814902d202b432c814b020e06140ad84270ae2081c07c400d81d203640d282e7001a01040248039034a02f4173800502e2057416184b302fa062e32c8138809303a406c8005066e267c2a581ee808300e40d28107012e123c2b8804109820f14024400d8072069408382e70316025c07480d9000a02bc02881bb029200340a580d703de15142a584c1084e081e1dc850081a300140b880390126078c05780dd035e0b9c09980d11e1604e405f86590c2a3c1c1dd853719fa03c2100c00503f3123c00040e9800a1aec000400b81d2002a0facd95001507ce28b800a837f06fc00541f18dae002a0f4c2ab0015079e6a5800a83c7128400541e184ae002a06ec0dd001506e60dc800a83b70f3c00541d986be002a0ebc9e1001507261f2800a838b0fd400541c185ae002a0dec21b001506ee19f800a836f323400541b58a3e002a0d9cd03001506c614f800a8293052400540b5816a002a0d7cef5001506460c8800a835b3a9400541a98c8a002a0d2cb590015068e12a800a833f29dc00541939552002a048c0910015062e1c2800a81e303c400541878642002a0bec5d5001505e61f1800a82ef27f400541758392002a0b5c3730015007e200800a8023004400f41699abe002a0acc70d0015054643d800a829f3d2c00540098022002209fc1a3001504ce6ae800a824f3bcc005411b90de002a08bc55d001504560088dde820f33e4005410199f6002a079cb45001503b6523800a81d7121400540e794ca002a04cc0990015025e04b800a81ab097c00540cb84b6002a042c0110109031e18a800a817b0c5c00540bb861a002a05cc1b5001502c60d6800a815f06cc00540ad834a002a050c2b30015026e154800a81270ae40054051801600142da8149065e01440e040898b6a03544258a9901761b2a03fc00b0a12025c5f886f7078a03b203ec00b0ad21742032c00b012e0e145ac821d1c4d01260058097022e00142dd838516b22b3417381ef0272151432c889300ca1302020c00b012e144c66f84bf0aea15c41da804d10de06a408a86788077166c29c400d8d820142003c00b034a06f2002c00b00720c3415a80071dea09ac250825b009203c4002848f14ee0cf400a8c8d02d61fb41bd40058032002c15a8039061a001c12d80750942174c0af800d00c2083c00282c300761b144198a63194e25f201dc00b00720c3400384a100c2083c002804102ea0ad42e984d5038e03cc301800b01720ad477a8049183a11e2006c00b056a00e4186800704b609ac0788ef500c215ac09482db0869001e01c800d0076001c00c403b80160ad4186848f14ee0cf46468acd0fda09841bd809302d616aa003c9b10016003402b803900c2083c00285d302be25f401d84051066206408e800712d6015c08d85650022298c40c83a707520d5401c82cb0cb604e461b80e70bcd00ee0058039001a083c002807c801b002c01c85d3061a00345d7803b013602ac03f848f067a0224057407f803200ee00580390ba62ebc006830d06aa00ec247833d00fe0226395817680ff15440be80390596015406885c7014e046c41986610cc621e4021ca6314f6010a01dc00b001a00e42e98baf007601f42a8811b136100ee4df80391372002c186808906c500e601d8039014201fc35e819c814300e401d80ad0016028401d807f091e00e40d9821b01ba05c405e80c7016202ac3868169091613c43168075082502f6005803b02e2028406e821b036600e40dd80bd019603ac316891705162512075c00b00fe123c2a8803904fa02fc36282e71066098453183ca819702f401d803909e230fc1458916817b00ec77680388143028401c803b015b06ec1a540a182ca00ec03f848f007206ec06380cb01d605c41a3865b014202b405e8c3f10960a2c54c8919033e245a050c00b0376032c01c803b018e03ac1a3865b02a200e401d80c702ca01fc24785b50142064c42540cb807200ec0dd80c702ca01fc2478171028e0d1c32d80cb035602f44258a99027a065435f80cf93c62542065c00b0072) (ReplayFast.packedGroup 6 0xb9c016818f135200144a882fd0ec21f2445183ef03a100b635e81168047001c002804302ce20c43f880391372123c05d819f067a008c5d180a30372089c04c8091002a1aec1a1817f0059010e4dc80050d760b52020c00502d900f60028d04804702ec10a8acd0359001e0038023007a123c002817100821544010804309b90086245855102ca00e4165813d002202fc59c883305fe0bf40108a6314f61fe4653808f088e01143a487e30efe131c0964043800a1b0c27a819d06ee2332020c00712e900f601c8005017602840cf809d0195008e4d9803d0b76001c002802309ba25d402085510085010609e883314f605940204043807215142ad8211133d000e001816280833c44047403d9366057c01c8005000e00f426e8baf06aa00440308211012a1b6404686190145004609e883314f605942a88011011d00f64d9802382be1b0c0038baf000a3c440118551020601ea011c039000a01c4081854500f50046245855100720b2c09e80bf167220cc1068021088e010a003c02302e2001c011820500a2072c35e89a902ca00140138833103221f4247819d00f6155c2aa8831140629ec008898505aa2544491811f03990046247807b0aae15542ff80830022060407d80ee800f26cc01185bb040a01440e5800511ae2634072821909d201ec09c8545025e0b9c43e803b12b2152c2aa82fd133e1d843c78007125601a44d84007800a00e404d8007036a032c033809903e601341dc842507360fac02988a108f636b42f2403b807200961088060804726cc01c8175017602840e0800d03e60ee4076820500a210941cd8025096a123c0cf833d002a014c1f5818301b2008c016c165027a20cc53d8ba7133d009601c80a101da064405d8005067239040618ccf03a60df41bd8ba10bba00f2006c16b0371001600281cf0032001600281710d3a00ec02080250c420124006802d00b2053c1bc883314f6023c317881080b300b40068049004a010401d869d000a05c431881470aa2016c53e808e801b0124012862100760034002817100721964016805f029e04d4307861105860abc1ce83c1076e02e4058810701e201340b981090c5e05141ac88e28093009400681ab00ae05741614025808200140b8802500ca1a740248209128e016448c828b00f6155c085806b0f7220cc53d808b05fa1d243c3883d0ea600342df80c9118101a634e87b9106629ec04582fd1062280c40c828b1082099a032c059004a0034002817103560d2c03d854501e9012602c8025008200ec00281711292246c4b6828b00910166012804100761a7400281710d7a01944be8209131901262a8807a804b009401d800d0d3a00140b880390cb200b402c805f02ee0d2c365883314f61fe4034810b0d7200141a580410076009402c84910cc619840b8897d104e136c0248ca880d3025c031804b0172046a031c1d9131e078202fc0250d723c4202cc6b913190106020805900bb18bc1ae40598082003403e848f007616fc34e800502e20324016834b06f220cc41c883d14c629ec5af87530182016403d808b025e01740ea8d2d12b10176097894707620bf42b340598076003403e800502e2010401683791066298c060883d0ea629ec1a5848f0b7e0324330866312fa256409286b08083009404981c90082188c0624041805a009404981c90396123c01d800502e2010402c80c512b20444495898d1dde01ec26d88331062158c2b2811f1032280c68a4059801a01f402f4041804a024c0e48068805b1b04012c02512ea0334031805d005a00ec34e800502e215441048deb00f50096031805d005a003400281710072025c2878025038a0d2c03d854500b2130c1e28106804b0034287809700c60174016869d000a05c403280410696151401284c310660e7453d808b05ce079c0c7833a80c70174016803b001a1a7400281710356018c03f80cd01c2023c03d884b032a2a6409e407f819a1af400681ab00ba00b401d869d000a05c44c6820912e9018e00681ab00ba00b401d800502e2078c06e82e7038e04e202ec05d066d00b601d800502e201fc042806306960de44198a630ff20304066802d01c2198433181eb0112102c0244089810a25d2031c08500fe014401c81e9086e018c33186bd007600b4002817112ea15444ac81dd131a222c77781eb09b60222031c03900a207a4006848f00c626fa042c07f00a200340ae84b3136606a40c6407f80a2196401d869d000a05c401c8093037a02bc06e81af026618540e38075073a0eec78386c901e220cc67e8a6312ea3c54255406580ca0032034c48f1e21014632d89a880771afc028803b00bb3c2c06e8e2c807700e400680510d86017403f869d000a05c4042834b00f61b2c2a2883314f6022c17380e10a12123c2cd8069007614f407285e308a204340d7804d01c602e406a408580ba00e4006805100fe1a74002817103c603741738139011630fc4258a990f72246455f891680bb1afc02e8e2d0d7600e4002800d00a219643618069019201fc02e834b01c205c40f5869d0d9625d4245883314c60e2c41e8753041a16fc330808505fe1ac2042c00512b1017601c8005001a014432c86c300d201fc0b88093015e078c06e81af02660b9c785861507763c1c0788cfd0c0601744bb40698a12123c2cd80e500d215ac36c8107035e)) (q (ReplayFast.packedGroup 6 0x4e003805d00010046008800708d20002008c00f000e000c000802b0585003e00380570001001e00386b90005001e34e8003000a00e40af80070b8203ac36080af02ee039c7a2839d08b620cc08d8a6300ea002c35f802e801b041c1db800d033600a2006c039015e000c0bb80e708b6046c0e480010c42069c0d1400b807202bc001817701ce116c08d8005005600fc0df4009811e2004095800e800f2bbc0004003806600047168007091e000c002803901d602bc0b8800912ea010424585510026212c35e8ca9033a0b9c5f7807501a900260008f0b000600e407580090dcd001e01980030002002c00385bb1c5a25d40578041001a122c2a88011137d004e34e80050fd62a646538f4500ea0562008c0010c42001401c8be303b6152408d400d8016010400180011c5a02bc4ba8f0b000e16ec34e800500720184008800d0a8a15ac2b78107023600a40fa807502763d141ce8ab4801b00e405780050026046c04e800c8027000431083c103ad004600180010c4200e40d48187008e12d2005c0030002001c00486e71e15002600180010c42001401c8193017a02640f881871c59001e0018001007203ac7164003866e000600086b900660024001869d0002123c003800502e2002c762883314c600440f880750d76137465389748023000c00081710d3a00140058ec5106629ec004848f05ce32a44ba400b8d7a0002004c9b30006000400380050072002400586bd03e202640b08193183a013405c81fb002e088c0f2802c8017041c05e81608013000c00081710d761a74247800501b21b24419883110761fe43f88779101e1af40ce83070036047c03580230e921dfc004800b05ca00042478005169601b2005c001091e1a7406c86c910661fe441887f11076203c002819d00d60c1c011811f0ef2006c3a4877f001220f43a9838f1301002606c800500720b2c46488cb0a9601da001c0390002001405d819f067a06dc001809d01aa0624001803900020cf409b8001091e00e419e800509de002432c800a8007001c01c80eb00020cf40db87ed033e02ec24780030e560d0c1c0813100260054048813f131e3374026400380220014003803901d6000400186bd13ea067c07b869d091e015436588330ff2261c0ab899e80231aec0004003867a002c05d8c1d0722007a000c01902be000c0008007000a0864002803901d600444fa4003800209f40038005003a0724001401d800209f40038005007200741e3819d015e02d40ac81f50202026417383c501fa185426a818a803b00040038005007203ac0b740038d8227d2000c9bf000a1a74365883b0ef2001c4dc85c1003620c43f888330ff229ec531803905961afc46b898d000212440108959004600944be855119520824653880105fa03fc03c875d003a1dec3ed8002804b1afc4c6800511ae170401c802b0d8200944b5892b059223d401a81530152005c06989a700ea07c4031866b020d008600389b90d3a1b2c4188a030d7e263400288d70d8224ac0bd81ed11e9000600389b90d7e2634002869d0d9620ec3bc85c1003620c43f8883314f6008401386c112b200044be814d1cb2047c2df812503aa201a013c039000a1b0401282c9002e009c05e809903e1009e60e823100990096082865902ed008601c8007021e19643358c1d00f6008408685450101008608382df05ba043457e4017809602e40804011807202ec00283df0365003e2238114800f003c35c80070031003e003803280130154053400780121ae4003400982be00244df400d812a14f2004c005000e00242798021000a001c00484f3027a20cc53d8165001a023c2a2803a801b004400680050012009416483c70072003c089803703d60b9c2d88bc9105207ec00b80cb0a86050432040258d82001a006c00d000a001c00484f3027a20c43f8883314f60594360802712f900460028007001213cc09e883314f60594012814303fa04bc00886c1106226ac449819d0396280c40c89770ac624ac4ac82fd1a2900960028007001213cc0108039000e002400284f3027a20cc53d81650062023c2a28024806300e400380310022001400486c1033a003c089803703d60b9c2d88bc905be07ec00b854302aa1b64213842f032e029201bc545042200da018c0ad0e1d00460068005000e0024279813d106620c43f88a7b02ca0d545d786c1002226fc013c039000a043c32c808f0a8a156c027821104f616542d681df17d2232a010c02112f9003635f8006801326fc0038165000a00e416586bf007a003478886c113ea1b2c03d88f51362222c46b898d125620e441885570aaa13a43a78a030272355400481cd06aa0b240e1400d807a00e400386bf02ca00140e58f11001a1b04013819d106620c403d881914f6280c2ab85550116256417e84b11361003605d80a1038205d40bc800d006207ca01ec03904260182011c55705fe07aa003c0071372008c01e854d0072001405d819f067a02740db8acd01a900f60118171000e26e40118039091e02ec0cf833d036e2b3406a809900aa1fb41a1806e804726cc4dc848f000e00140118043078e00f40708202807b048c010865b0079010e01c80050176067c19e809d01462e8c0dc40239372123c0038165000a126c0218167106620e440c8a7b0e9e21f401183c700a2080c04585550aae) (q (ReplayFast.packedGroup 2 0x18840018007034218bc3168087015603cc05780e70016116c006811a800f000c0008621000a1a74003800f0b82004400483c702e21b344198a6314f6004c2a88073011d002600186b9000a001c00780030d8227d41aa80110b821a7401c82cb02be1b34419883b14c629ec3bc801b002615446548009194d) (ReplayFast.packedGroup 0 0x30d72000461a4003813e000601c80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h23 h55 h56 h122 h123
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3746,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1053 u69 69) u87 87),Z1831,Z2564⟩,⟨⟨Z437,(R Z3930 u53 53),Z437,Z437⟩,Z1377,(R Z2060 u120 120),(R u56 (R u55 Z2861 55) 56)⟩,⟨⟨(R (R Z604 u5 5) u15 15),Z4053,(R (R Z604 u5 5) u15 15),(R (R Z604 u5 5) u15 15)⟩,Z1499,Z2251,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4124,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1637,Z2369,Z3449⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3829,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),Z1880,Z2647⟩,⟨⟨Z473,Z3964,Z473,Z473⟩,Z1393,Z2130,(R u57 Z2949 57)⟩,⟨⟨(R u6 Z641 6),Z4070,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1519,Z2274,(R u56 Z3282 56)⟩,⟨⟨Z868,(R Z4142 u53 53),Z868,Z868⟩,Z1698,Z2412,Z3572⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,Z1275,(R u6 Z1920 6),Z2689⟩,⟨⟨Z521,Z4018,Z521,Z521⟩,Z1421,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u70 Z677 70),Z4088,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1567,(R (R Z2327 u105 105) u125 125),Z3320⟩,⟨⟨Z933,Z4165,Z933,Z933⟩,Z1731,Z2437,Z3619⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3911,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u56 Z2767 56)⟩,⟨⟨Z560,Z4036,Z560,Z560⟩,(R Z1478 u125 125),Z2229,(R (R Z3129 u53 53) u63 63)⟩,⟨⟨Z755,Z4106,Z755,Z755⟩,Z1615,Z2345,Z3375⟩,⟨Z992,Z1780,Z2483,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),Z1839,Z2580⟩,⟨⟨Z450,Z3936,Z450,Z450⟩,Z1381,(R u57 Z2067 57),(R u57 Z2916 57)⟩,⟨⟨Z612,(R Z4057 u51 51),Z612,Z612⟩,Z1506,Z2256,(R u123 Z3244 123)⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2376,Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3837,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1213 u87 87) u120 120),Z1889,Z2661⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,Z1403,Z2140,(R u57 Z2953 57)⟩,⟨⟨(R u6 Z648 6),Z4075,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1525,Z2297,Z3294⟩,⟨⟨Z876,(R Z4147 u51 51),Z876,Z876⟩,Z1707,Z2418,Z3579⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1290,(R u6 Z1925 6),(R Z2698 u120 120)⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,Z1426,(R Z2191 u59 59),(R Z3073 u59 59)⟩,⟨⟨(R u71 Z717 71),Z4092,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2331,Z3327⟩,⟨(R Z950 u87 87),Z1742,Z2456,Z3635⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3917,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1345 u31 31) u59 59),(R u71 Z2002 71),Z2784⟩,⟨⟨Z569,Z4040,Z569,Z569⟩,Z1482,Z2233,Z3167⟩,⟨⟨Z768,Z4111,Z768,Z768⟩,Z1620,Z2356,Z3410⟩,⟨Z997,Z1796,Z2487,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),Z1847,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z457,Z3946,Z457,Z457⟩,Z1385,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z619,(R Z4062 u63 63),Z619,Z619⟩,Z1510,Z2263,Z3264⟩,⟨⟨Z847,Z4133,Z847,Z847⟩,(R u1 Z1656 1),Z2380,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1225 57),(R Z1900 u69 69),(R u56 Z2666 56)⟩,⟨⟨Z501,Z3984,Z501,Z501⟩,Z1407,Z2154,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1530,Z2304,(R Z3311 u120 120)⟩,⟨⟨Z884,(R Z4152 u63 63),Z884,Z884⟩,Z1718,Z2422,Z3595⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3881,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1294,(R u70 Z1941 70),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨Z550,(R Z4027 u53 53),Z550,Z550⟩,(R Z1453 u21 21),(R u123 Z2206 123),(R Z3077 u59 59)⟩,⟨⟨(R u71 Z726 71),(R Z4096 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1585 u87 87),Z2335,Z3337⟩,⟨(R Z977 u24 24),Z1746,Z2467,Z3651⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3921,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1356,(R u56 Z2023 56),Z2788⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,Z1488,Z2237,Z3181⟩,⟨⟨Z777,Z4115,Z777,Z777⟩,Z1626,Z2360,Z3417⟩,⟨Z1001,Z1800,Z2541,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),Z1851,(R u123 Z2628 123)⟩,⟨⟨Z466,Z3954,Z466,Z466⟩,Z1389,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R Z628 u69 69),Z4066,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2269,(R u56 Z3278 56)⟩,⟨⟨Z858,Z4138,Z858,Z858⟩,(R u65 Z1679 65),(R (R (R Z2406 u15 15) u39 39) u63 63),Z3566⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3862,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,(R u57 Z1232 57),(R u6 Z1909 6),Z2677⟩,⟨⟨Z507,(R Z4014 u63 63),Z507,Z507⟩,Z1415,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u70 Z670 70),Z4083,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1561,(R (R Z2323 u105 105) u125 125),(R Z3316 u120 120)⟩,⟨⟨Z894,(R (R Z4157 u51 51) u63 63),Z894,Z894⟩,Z1724,Z2430,Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3907,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1949 70),Z2753⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,Z1462,Z2225,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),(R Z4101 u63 63),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1610 u31 31),Z2340,Z3352⟩,⟨Z984,Z1774,Z2476,Z3658⟩⟩,⟨⟨⟨Z425,Z3925,Z425,Z425⟩,(R u123 Z1368 123),Z2038,(R Z2801 u120 120)⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,Z1493,Z2241,Z3200⟩,⟨⟨Z787,Z4120,Z787,Z787⟩,Z1633,Z2365,Z3437⟩,⟨Z1037,Z1821,Z2551,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1054 u69 69) u87 87),Z1833,Z2565⟩,⟨⟨Z440,Z3933,Z440,Z440⟩,Z1378,(R Z2061 u120 120),(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨Z607,Z4054,Z607,Z607⟩,Z1500,Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4125,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1638,Z2371,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,Z1881,(R u56 Z2658 56)⟩,⟨⟨Z474,Z3966,Z474,Z474⟩,Z1394,Z2135,(R u57 Z2950 57)⟩,⟨⟨(R u6 Z642 6),(R Z4071 u51 51),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1520,Z2276,Z3283⟩,⟨⟨Z872,Z4144,Z872,Z872⟩,Z1701,Z2413,Z3574⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3871,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1280,(R u6 Z1921 6),Z2693⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,Z1423,(R Z2169 u122 122),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u70 Z679 70),(R Z4089 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1570,(R (R Z2328 u105 105) u125 125),Z3321⟩,⟨⟨Z939,(R Z4166 u63 63),Z939,Z939⟩,Z1733,Z2439,Z3620⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3912,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1322,(R u71 Z1991 71),(R u56 Z2768 56)⟩,⟨⟨Z565,Z4037,Z565,Z565⟩,(R (R Z1479 u89 89) u125 125),Z2230,Z3158⟩,⟨⟨Z758,(R Z4107 u51 51),Z758,Z758⟩,Z1616,Z2346,Z3376⟩,⟨Z993,Z1784,Z2484,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),Z1841,Z2583⟩,⟨⟨Z451,(R Z3937 u63 63),Z451,Z451⟩,Z1382,(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨⟨Z613,(R Z4058 u53 53),Z613,Z613⟩,Z1507,Z2258,Z3247⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1649 1),Z2377,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1214 u87 87) u120 120),Z1890,Z2662⟩,⟨⟨Z490,Z3976,Z490,Z490⟩,Z1404,Z2141,(R u57 Z2954 57)⟩,⟨⟨(R u6 Z650 6),(R Z4076 u63 63),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,Z2298,Z3300⟩,⟨⟨Z878,(R Z4148 u53 53),Z878,Z878⟩,Z1710,Z2419,Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1291,(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨⟨Z528,Z4024,Z528,Z528⟩,Z1428,(R Z2193 u59 59),(R Z3074 u59 59)⟩,⟨⟨(R u71 Z720 71),Z4093,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1581 u87 87),Z2332,Z3331⟩,⟨Z951,Z1743,Z2458,Z3641⟩⟩,⟨⟨⟨Z391,Z3918,Z391,Z391⟩,(R (R Z1346 u19 19) u59 59),(R Z2005 u119 119),Z2785⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,Z1485,Z2234,Z3178⟩,⟨⟨Z771,(R Z4112 u63 63),Z771,Z771⟩,Z1621,Z2357,Z3412⟩,⟨Z998,Z1797,(R u57 Z2496 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1848,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,Z1386,(R u57 Z2078 57),(R u57 Z2925 57)⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,Z1511,Z2264,(R u56 Z3275 56)⟩,⟨⟨Z849,(R Z4134 u51 51),Z849,Z849⟩,(R u1 Z1659 1),Z2381,Z3512⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2667⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,Z1412,Z2156,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z664 70),Z4080,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1531,Z2306,(R Z3312 u120 120)⟩,⟨⟨Z886,(R (R Z4153 u51 51) u53 53),Z886,Z886⟩,Z1720,Z2424,Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3903,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1295,(R u70 Z1944 70),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R (R Z1454 u21 21) u31 31),(R Z2218 u105 105),(R u123 Z3086 123)⟩,⟨⟨(R u71 Z727 71),(R Z4097 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1586 u87 87),Z2336,Z3339⟩,⟨Z978,Z1748,Z2468,Z3653⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3922,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1365,(R u56 Z2025 56),Z2796⟩,⟨⟨Z578,Z4046,Z578,Z578⟩,Z1490,Z2238,Z3184⟩,⟨⟨Z778,Z4116,Z778,Z778⟩,Z1627,Z2361,Z3422⟩,⟨Z1002,Z1804,Z2545,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),Z1852,(R u123 Z2629 123)⟩,⟨⟨Z468,Z3958,Z468,Z468⟩,Z1390,Z2117,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z633,Z4067,Z633,Z633⟩,Z1516,Z2270,(R u56 Z3279 56)⟩,⟨⟨Z860,(R Z4139 u63 63),Z860,Z860⟩,(R (R Z1687 u105 105) u113 113),Z2409,Z3568⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2681⟩,⟨⟨Z510,Z4015,Z510,Z510⟩,Z1416,(R Z2165 u105 105),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u70 Z673 70),(R Z4084 u51 51),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1563,(R Z2324 u105 105),Z3317⟩,⟨⟨Z896,(R Z4159 u53 53),Z896,Z896⟩,Z1725,Z2431,Z3615⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3908,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1950 70),(R u56 Z2764 56)⟩,⟨⟨Z556,Z4033,Z556,Z556⟩,Z1468,Z2226,(R u57 Z3111 57)⟩,⟨⟨Z735,Z4102,Z735,Z735⟩,(R (R Z1612 u24 24) u31 31),Z2341,Z3353⟩,⟨Z985,Z1775,Z2477,Z3661⟩⟩,⟨⟨⟨Z431,Z3926,Z431,Z431⟩,(R Z1369 u89 89),Z2039,(R Z2802 u120 120)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,Z1494,Z2242,Z3204⟩,⟨⟨Z789,Z4121,Z789,Z789⟩,Z1634,Z2366,Z3441⟩,⟨Z1039,Z1824,Z2560,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3756,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z1056 u69 69) u87 87),Z1834,Z2567⟩,⟨⟨Z442,Z3934,Z442,Z442⟩,Z1379,(R Z2062 u120 120),(R u56 (R Z2885 u24 24) 56)⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,Z1502,Z2253,(R Z3210 u122 122)⟩,⟨⟨(R (R Z814 u19 19) u21 21),(R Z4126 u51 51),(R (R Z814 u19 19) u21 21),(R (R Z814 u19 19) u21 21)⟩,Z1639,Z2372,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1200,Z1884,(R u56 Z2659 56)⟩,⟨⟨Z477,(R Z3968 u51 51),Z477,Z477⟩,Z1395,Z2138,(R u57 Z2951 57)⟩,⟨⟨(R u6 Z644 6),(R Z4072 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1522,Z2283,(R u56 Z3284 56)⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,Z1704,Z2414,Z3575⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),Z3873,(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,Z1283,(R u6 Z1923 6),(R Z2694 u120 120)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,Z1424,Z2170,(R u123 Z3050 123)⟩,⟨⟨Z682,Z4090,Z682,Z682⟩,Z1572,Z2329,Z3323⟩,⟨⟨(R Z945 u87 87),(R Z4167 u63 63),(R Z945 u87 87),(R Z945 u87 87)⟩,Z1736,Z2444,Z3632⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3913,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1325,(R u71 Z1993 71),Z2770⟩,⟨⟨Z566,Z4038,Z566,Z566⟩,(R (R Z1480 u89 89) u125 125),Z2231,Z3160⟩,⟨⟨(R (R Z760 u8 8) u15 15),(R Z4108 u53 53),(R (R Z760 u8 8) u15 15),(R (R Z760 u8 8) u15 15)⟩,Z1617,Z2348,Z3378⟩,⟨Z995,Z1786,Z2485,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),Z1842,Z2586⟩,⟨⟨Z453,(R Z3938 u63 63),Z453,Z453⟩,Z1383,(R u57 Z2072 57),(R u57 Z2918 57)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1508,Z2260,(R u123 Z3256 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4131 u63 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1650 1),Z2378,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1220 57),Z1892,(R u56 Z2664 56)⟩,⟨⟨(R (R Z495 u3 3) u15 15),(R Z3978 u63 63),(R (R Z495 u3 3) u15 15),(R (R Z495 u3 3) u15 15)⟩,Z1405,Z2142,(R u57 Z2955 57)⟩,⟨⟨(R u6 Z651 6),Z4077,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1528,Z2299,Z3303⟩,⟨⟨Z880,Z4150,Z880,Z880⟩,Z1715,Z2420,Z3591⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1292,(R u70 Z1938 70),Z2736⟩,⟨⟨Z538,Z4025,Z538,Z538⟩,(R (R Z1450 u21 21) u31 31),(R Z2194 u59 59),(R Z3075 u59 59)⟩,⟨⟨(R u71 Z721 71),Z4094,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1582 u87 87),Z2333,Z3333⟩,⟨(R (R Z973 u19 19) u24 24),Z1744,Z2460,Z3642⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3919,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R Z1347 u19 19) u31 31) u59 59),Z2011,Z2786⟩,⟨⟨Z575,(R Z4042 u51 51),Z575,Z575⟩,Z1486,Z2235,Z3179⟩,⟨⟨Z772,Z4113,Z772,Z772⟩,Z1622,Z2358,Z3413⟩,⟨Z999,Z1798,(R u57 Z2497 57),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1849,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z460,Z3950,Z460,Z460⟩,Z1387,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z625,Z4064,Z625,Z625⟩,Z1512,Z2265,Z3276⟩,⟨⟨Z854,(R Z4135 u53 53),Z854,Z854⟩,(R u65 Z1670 65),Z2382,Z3563⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,(R u57 Z1229 57),(R Z1902 u69 69),Z2675⟩,⟨⟨Z504,Z4000,Z504,Z504⟩,Z1413,Z2158,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1532,Z2311,(R Z3314 u120 120)⟩,⟨⟨Z889,(R Z4155 u51 51),Z889,Z889⟩,Z1721,Z2425,Z3602⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z3904,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,Z1309,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z552,Z4030,Z552,Z552⟩,Z1456,Z2223,(R u123 Z3087 123)⟩,⟨⟨(R u71 Z729 71),Z4099,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1587,Z2337,Z3341⟩,⟨Z979,(R (R (R Z1769 u3 3) u39 39) u51 51),Z2472,Z3654⟩⟩,⟨⟨⟨Z421,Z3923,Z421,Z421⟩,(R u123 Z1366 123),(R u56 Z2028 56),Z2797⟩,⟨⟨Z579,(R Z4047 u63 63),Z579,Z579⟩,Z1491,Z2239,Z3198⟩,⟨⟨Z784,(R Z4117 u51 51),Z784,Z784⟩,Z1628,Z2362,Z3430⟩,⟨Z1003,Z1812,Z2547,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R (R (R Z1875 u5 5) u39 39) u53 53),(R u123 Z2640 123)⟩,⟨⟨Z469,Z3960,Z469,Z469⟩,Z1391,Z2122,(R u57 Z2947 57)⟩,⟨⟨(R u6 Z635 6),Z4068,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1517,Z2272,Z3280⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,Z1693,Z2410,Z3569⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2683⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,Z1418,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u70 Z674 70),(R Z4085 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1564,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨⟨Z926,(R Z4160 u53 53),Z926,Z926⟩,Z1727,Z2433,Z3616⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3909,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1951 70),(R u56 Z2765 56)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R (R Z1476 u89 89) u125 125),Z2227,(R u57 Z3112 57)⟩,⟨⟨Z739,Z4103,Z739,Z739⟩,(R Z1613 u24 24),Z2342,Z3372⟩,⟨Z986,Z1777,Z2480,Z3663⟩⟩,⟨⟨⟨Z433,(R Z3927 u51 51),Z433,Z433⟩,Z1375,Z2042,(R Z2803 u120 120)⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z4051,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1496,Z2243,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z790,(R Z4122 u63 63),Z790,Z790⟩,Z1635,Z2367,Z3445⟩,⟨Z1048,Z1825,Z2562,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,Z1837,Z2579⟩,⟨⟨Z443,Z3935,Z443,Z443⟩,Z1380,(R Z2063 u120 120),(R u57 Z2915 57)⟩,⟨⟨Z610,Z4056,Z610,Z610⟩,Z1505,Z2254,(R u123 Z3243 123)⟩,⟨⟨(R u65 Z821 65),(R Z4127 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2374,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1212 u87 87) u120 120),Z1886,(R u56 Z2660 56)⟩,⟨⟨Z478,(R Z3970 u53 53),Z478,Z478⟩,Z1402,Z2139,(R u57 Z2952 57)⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1523,Z2289,Z3293⟩,⟨⟨Z875,(R Z4146 u63 63),Z875,Z875⟩,Z1705,Z2416,Z3578⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1286,(R u6 Z1924 6),(R Z2695 u120 120)⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,Z1425,Z2188,Z3052⟩,⟨⟨(R u71 Z714 71),Z4091,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1573,Z2330,Z3325⟩,⟨(R Z949 u87 87),Z1741,Z2450,Z3633⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3914,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1344 u19 19) u31 31) u59 59),(R u71 Z1999 71),Z2771⟩,⟨⟨Z568,Z4039,Z568,Z568⟩,Z1481,Z2232,Z3166⟩,⟨⟨(R (R Z761 u8 8) u15 15),Z4110,(R (R Z761 u8 8) u15 15),(R (R Z761 u8 8) u15 15)⟩,Z1619,Z2351,Z3380⟩,⟨Z996,Z1795,Z2486,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1846,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z454,Z3944,Z454,Z454⟩,Z1384,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1509,Z2262,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z845,Z4132,Z845,Z845⟩,(R u1 Z1653 1),Z2379,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1223 57),Z1895,(R u56 Z2665 56)⟩,⟨⟨(R (R Z496 u3 3) u15 15),Z3980,(R (R Z496 u3 3) u15 15),(R (R Z496 u3 3) u15 15)⟩,Z1406,Z2143,(R u57 Z2956 57)⟩,⟨⟨(R u6 Z653 6),Z4078,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1529,Z2301,Z3306⟩,⟨⟨Z882,Z4151,Z882,Z882⟩,Z1716,Z2421,Z3593⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3879,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1293,(R u70 Z1940 70),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z544,(R Z4026 u51 51),Z544,Z544⟩,(R Z1451 u31 31),(R u123 Z2202 123),(R Z3076 u59 59)⟩,⟨⟨(R u71 Z723 71),Z4095,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1584 u87 87),Z2334,Z3335⟩,⟨(R Z975 u19 19),Z1745,Z2461,Z3644⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3920,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u123 Z1355 123),Z2022,Z2787⟩,⟨⟨Z576,(R Z4043 u53 53),Z576,Z576⟩,Z1487,Z2236,Z3180⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1623,Z2359,Z3415⟩,⟨Z1000,Z1799,(R (R Z2511 u51 51) u53 53),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1850,(R Z2593 u122 122)⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,Z1388,(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R Z627 u69 69),Z4065,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2267,Z3277⟩,⟨⟨Z856,Z4137,Z856,Z856⟩,(R u65 Z1673 65),Z2383,Z3564⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3861,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,(R u57 Z1231 57),Z1905,Z2676⟩,⟨⟨Z506,(R Z4004 u51 51),Z506,Z506⟩,Z1414,Z2161,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u70 Z668 70),Z4082,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1533,Z2317,(R Z3315 u120 120)⟩,⟨⟨Z892,(R Z4156 u51 51),Z892,Z892⟩,Z1722,Z2429,Z3603⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3906,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1312,(R u70 Z1947 70),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z553,(R Z4031 u63 63),Z553,Z553⟩,Z1457,Z2224,Z3095⟩,⟨⟨(R u71 Z730 71),Z4100,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1609 u24 24) u31 31),Z2339,Z3351⟩,⟨Z980,Z1773,Z2475,Z3656⟩⟩,⟨⟨⟨Z424,Z3924,Z424,Z424⟩,(R u123 Z1367 123),(R (R Z2033 u8 8) u39 39),(R Z2800 u120 120)⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,Z1492,Z2240,Z3199⟩,⟨⟨Z786,(R Z4118 u53 53),Z786,Z786⟩,Z1629,Z2363,Z3432⟩,⟨Z1035,Z1820,Z2548,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3828,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),Z1879,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z472,Z3962,Z472,Z472⟩,Z1392,Z2126,(R u57 Z2948 57)⟩,⟨⟨(R u6 Z638 6),Z4069,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,Z2273,(R u56 Z3281 56)⟩,⟨⟨Z866,(R Z4141 u51 51),Z866,Z866⟩,Z1695,Z2411,Z3570⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,Z1269,(R u6 Z1918 6),Z2687⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1420,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1566,(R Z2326 u125 125),Z3319⟩,⟨⟨Z928,(R (R Z4161 u53 53) u63 63),Z928,Z928⟩,Z1730,Z2435,Z3618⟩⟩,⟨⟨⟨Z368,Z3910,Z368,Z368⟩,(R (R Z1320 u89 89) u122 122),Z1952,(R u56 Z2766 56)⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,(R (R Z1477 u89 89) u125 125),Z2228,(R u57 Z3124 57)⟩,⟨⟨Z752,Z4105,Z752,Z752⟩,Z1614,Z2343,Z3373⟩,⟨Z990,Z1778,Z2482,Z3665⟩⟩,⟨⟨⟨Z434,(R Z3928 u51 51),Z434,Z434⟩,Z1376,Z2048,(R Z2805 u120 120)⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z4052,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1497,Z2250,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z792,Z4123,Z792,Z792⟩,Z1636,Z2368,Z3446⟩,⟨(R (R Z1051 u69 69) u87 87),Z1828,Z2563,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)
