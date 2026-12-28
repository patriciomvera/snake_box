import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2361620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 58827831861283) (lf 47834058006599) (lf 62129722712109)) (node (node (lf 1450129) (lf 16643981319) (lf 1450129) (lf 1450129)) (lf 12550840499) (lf 53331750412365) (lf 8389615675)) (node (node (lf 6789122479188201341064) (lf 117660227125306) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622839) (lf 15101272279) (lf 3514795)) (node (lf 53330676293663) (lf 139100905971869) (lf 52232909938719) (lf 3473719))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (lf 90673421238059478307651620) (lf 1663051) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 14362484822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740197) (lf 1794259) (lf 14020088509751603462204)) (node (node (lf 102815008776339) (lf 14630469704) (lf 102815008776339) (lf 102815008776339)) (lf 67624059232283) (lf 52232909905995) (lf 3293455)) (node (lf 8265006124671490523280) (lf 106115691372703) (lf 12986944728738600517712) (lf 3522881))) (node (node (node (lf 630801) (lf 12885426181) (lf 630801) (lf 630801)) (lf 4228243499) (lf 100344827939109294114947140) (lf 1007715)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730989123407855654) (lf 14832672917) (lf 17248805055)) (node (node (lf 10537361557) (lf 138553095848026) (lf 10537361557) (lf 10537361557)) (lf 9224218816401005428890) (lf 1810525) (lf 3162395)) (node (lf 12148056227) (lf 35738221944865) (lf 9445746396616225063072) (lf 3424599))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 5302214727) (lf 7986667575)) (node (node (lf 118209782210711) (lf 12080463924) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 122609976533143) (lf 141304224751841)) (node (lf 4228112407) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3162411)) (node (lf 1433767) (lf 4765294659) (lf 61030211084387) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 13893165251) (lf 68727060930605)) (node (node (lf 1812111379) (lf 10201735192) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 53331750395977) (lf 2072827)) (node (node (lf 7969822190145161560200) (lf 12483166266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184565) (lf 123709622509721) (lf 3211529)) (node (lf 53330676293657) (lf 1564735) (lf 15101321431) (lf 3391803))) (node (node (node (lf 188423) (lf 57349) (lf 188423) (lf 188423)) (lf 15906218155) (lf 12175256455500821782594) (lf 13577312605488510795824)) (node (node (lf 10182728842672787832836) (lf 15033573472) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846777897163571348) (lf 14430134467) (lf 139105067049149)) (node (node (lf 981871590655615122) (lf 16643981384) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 3490067)) (node (lf 6644080675) (lf 105015911309487) (lf 12986944728738332016672) (lf 3227975))) (node (node (node (lf 1417361) (lf 14630469637) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 14027432133) (lf 811059)) (node (node (lf 47832446984211) (lf 123155503644696) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 120960373522580) (lf 16040845503)) (node (node (lf 12684894365) (lf 138553498501216) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 68725718605901) (lf 3408159)) (node (lf 12148121765) (lf 11806208974138999439392) (lf 1933508) (lf 3359067))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 7449862223) (lf 13872496543863466033208)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 999917328870719638) (lf 1157563659344150720)) (node (lf 12819112095) (lf 139101174472891) (lf 139103322218701) (lf 3211569)) (node (lf 12282290339) (lf 14161584323) (lf 59930565173323) (lf 3539307)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 57729796874311) (lf 138554371571884)) (node (node (lf 10134659219) (lf 12215001142) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 114912791199888) (lf 2056379)) (node (node (lf 50031738707987) (lf 117660629778496) (lf 50031738707987) (lf 50031738707987)) (lf 12953526425) (lf 16711884953) (lf 3244301)) (node (lf 123705863954585) (lf 35738356211759) (lf 14967070935) (lf 3277117))) (node (node (node (lf 1237127) (lf 1187973) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 113263389532354) (lf 1007733)) (node (node (lf 99516339658901) (lf 1187952) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 14832836819) (lf 1153060609606910172)) (node (node (lf 1946378261) (lf 14362165334) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 122610379350171) (lf 3211543)) (node (lf 11476967587) (lf 12819325087) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 1679533) (lf 868357) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 15906480325) (lf 2056371)) (node (node (lf 84023517546408279781031942) (lf 138548666662936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552530086) (lf 103367511432038939215151174) (lf 140753462083774)) (node (node (lf 14832607389) (lf 16643981424) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 12839366271999406604316) (lf 3178789)) (node (lf 1368103) (lf 141300197728433) (lf 15839297700) (lf 3318163))) (node (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 16040730831) (lf 141303956054201)) (node (node (lf 31338296188951) (lf 119858981978166) (lf 31338296188951) (lf 31338296188951)) (lf 106115288719541) (lf 53332287348761) (lf 3219847)) (node (lf 14966579355) (lf 139100906021037) (lf 9298167940976811278492) (lf 3391797)) (node (lf 828759099600830600) (lf 1613893) (lf 109412288176133265261609034) (lf 3342703)))) (node (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (lf 7315267629) (lf 99135164195684672269221896) (lf 1648378493627121710)) (node (node (lf 12013723795) (lf 12886089792) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 5839151123) (lf 14020088513050675347516)) (node (node (lf 120407194837147) (lf 12885819456) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594008) (lf 52233044189259) (lf 3162383)) (node (lf 123708011454617) (lf 11732417495893667069982) (lf 14967038111) (lf 3408193))) (node (node (node (lf 9739988966106397196292) (lf 12214255621) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719399) (lf 6241755211) (lf 1007735)) (node (node (lf 6641530511650192507012) (lf 16912621692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 65424767508503) (lf 14161584277) (lf 1153060608667254972)) (node (node (lf 6241394717) (lf 123159932829786) (lf 6241394717) (lf 6241394717)) (lf 7010609527555859234970) (lf 9224371956933029675162) (lf 3424537)) (node (lf 801734203301724323) (lf 1581121) (lf 8302034753247350751392) (lf 3490127))) (node (node (node (lf 647185) (lf 16912449541) (lf 647185) (lf 647185)) (lf 16040452263) (lf 5436465227) (lf 8121131061)) (node (node (lf 118209782161559) (lf 12080185396) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 103367511432038939215052822) (lf 17249050817)) (node (lf 2214846487) (lf 68723839311917) (lf 14832853197) (lf 3162407)) (node (lf 10846928735012479320070) (lf 9445602264933595480224) (lf 1622182) (lf 3473761))) (node (node (node (lf 401425) (lf 15033171975) (lf 401425) (lf 401425)) (lf 3691405347) (lf 14966972615) (lf 16711876792)) (node (node (lf 84628054252196339615170568) (lf 136351656640566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953526455) (lf 66526963769417) (lf 3350935)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 53332690034719) (lf 3522869)) (node (lf 101166882259080) (lf 1614019) (lf 109412288167125515646877738) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (lf 10994520702001000833058) (lf 47834057990211) (lf 68726792478797)) (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (lf 12148170915) (lf 53331750412361) (lf 8255266907)) (node (node (lf 7969714099905612644488) (lf 119859250413626) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 16711885015) (lf 3547567)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 123710025195735) (lf 3506487))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 58829979623499) (lf 62129722695729)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 1728707) (lf 141304224768237)) (node (node (lf 120409073901723) (lf 15033172040) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 52232909905947) (lf 3326223)) (node (lf 1335331) (lf 12953575607) (lf 106389051217826615441096736) (lf 3547567))) (node (node (node (lf 237573) (lf 589829) (lf 237573) (lf 237573)) (lf 4228243495) (lf 13758980293) (lf 1007699)) (node (node (lf 30238650343447) (lf 10201137176) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730989123407855638) (lf 120960776290500) (lf 16846282975)) (node (node (lf 12684861595) (lf 15033253984) (lf 12684861595) (lf 12684861595)) (lf 9224227823600260169882) (lf 53332555817037) (lf 3195163)) (node (lf 1351843) (lf 11806208975238779568176) (lf 7181459523) (lf 3473751))) (node (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 11215908654132681342992) (lf 6375989323) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 12080513076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 999917878962176198) (lf 141304224751809)) (node (lf 6375858207) (lf 106115557187765) (lf 15101305037) (lf 3309867)) (node (lf 1499303) (lf 6644359235) (lf 67627415085163) (lf 3391851)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 102816082649251) (lf 14430036163) (lf 13429734148749316948012)) (node (node (lf 1812127763) (lf 12080021521) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 62127843418185) (lf 16980599003)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 136903762043033) (lf 3227913)) (node (lf 87045020344130017658339344) (lf 35738356244535) (lf 123710025162911) (lf 3440955))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (lf 11879686309) (lf 120410416455883) (lf 13577312605488242360368)) (node (node (lf 10268876947) (lf 868369) (lf 10268876947) (lf 10268876947)) (lf 828761849185206420) (lf 14430134419) (lf 141304224653533)) (node (node (lf 981886983818403986) (lf 16912449608) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178115550791936065562) (lf 104576584825608357357895706) (lf 3195157)) (node (lf 2886000675) (lf 105015911309471) (lf 12986944727638820388896) (lf 3342663))) (node (node (node (lf 1679505) (lf 14630821978) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 14832771277) (lf 679987)) (node (node (lf 47832447049751) (lf 10201415704) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841239) (lf 120960776175764) (lf 140754267521246)) (node (node (lf 14832378013) (lf 917610) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 68725718605853) (lf 3178785)) (node (lf 1417381) (lf 141300197744829) (lf 1933476) (lf 3391835))) (node (node (node (lf 1695879) (lf 12483354682) (lf 1695879) (lf 1695879)) (lf 12953460909) (lf 100949364644900102929465414) (lf 113643491687329514818043960)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023605) (lf 1777753) (lf 3162371)) (node (lf 14966595743) (lf 103916399665325) (lf 139103322218653) (lf 3244337)) (node (lf 12282355879) (lf 13624729795) (lf 59930565173291) (lf 3342701)))) (node (node (node (node (lf 873787397950718084) (lf 3539321) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009387) (lf 57730333745223) (lf 1957999)) (node (node (lf 10403094675) (lf 12482723857) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1728595) (lf 16846119099)) (node (node (lf 10404224882845128286226) (lf 119859653066816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688377) (lf 1117015867454570648) (lf 3260685)) (node (lf 123708011454623) (lf 35738356211743) (lf 14967070927) (lf 3309887))) (node (node (node (lf 1368199) (lf 10200743941) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 119860593524939) (lf 958563)) (node (node (lf 10537345173) (lf 16643981329) (lf 10537345173) (lf 10537345173)) (lf 34638441930775) (lf 14564352197) (lf 1153060609606910140)) (node (node (lf 6241361947) (lf 14362214486) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 121510733439131) (lf 3277079)) (node (lf 12013838499) (lf 12819292335) (lf 123710025179297) (lf 3457357))) (node (node (node (lf 918828892453732484) (lf 917509) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 15906611405) (lf 1728691)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 103366625961301253300994070) (lf 137454927200446)) (node (node (lf 8117414157133615939732) (lf 16912449648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 12839492372788972978204) (lf 3195173)) (node (lf 10846928735012479320070) (lf 7121298999747529801888) (lf 16040648871) (lf 3375457))) (node (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 13893198023) (lf 17181909208)) (node (node (lf 48930482233367) (lf 123157516910646) (lf 48930482233367) (lf 48930482233367)) (lf 12416639157) (lf 66526426882121) (lf 3227907)) (node (lf 12819095703) (lf 139100906021021) (lf 1826911) (lf 3424565)) (node (lf 96768164659336) (lf 42336097181763) (lf 109412288176133265261609002) (lf 3375473)))) (node (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 4094009381) (lf 99135754527523827993837576) (lf 1958095)) (node (node (lf 14161207443) (lf 589841) (lf 14161207443) (lf 14161207443)) (lf 93091568007182266614972436) (lf 6107586627) (lf 14020088513050675216444)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 52233044189211) (lf 3211535)) (node (lf 7084274890716363292816) (lf 106115691405495) (lf 8265145767599913156766) (lf 3440961))) (node (node (node (lf 684626317392527492) (lf 12214902838) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 6241787981) (lf 974947)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 14832836805) (lf 17249034463)) (node (node (lf 6241361941) (lf 14630600794) (lf 6241361941) (lf 6241361941)) (lf 9224227824150620029098) (lf 9224371956933029609626) (lf 3473689)) (node (lf 1351717) (lf 35738356260913) (lf 9445746397716005191840) (lf 3539279))) (node (node (node (lf 253959) (lf 1187847) (lf 253959) (lf 253959)) (lf 16040583343) (lf 5436465223) (lf 8389566517)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 103367511432038389123694614) (lf 17249018081)) (node (lf 4228128799) (lf 68723839311901) (lf 16980353243) (lf 3211559)) (node (lf 12282290339) (lf 9445602264933327044768) (lf 15973531814) (lf 3490145))) (node (node (node (lf 663569) (lf 15033491552) (lf 663569) (lf 663569)) (lf 3691405331) (lf 16040714439) (lf 2056315)) (node (node (lf 84628054252200188107210760) (lf 138550679928886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 53332287234073) (lf 3416479)) (node (lf 1318945) (lf 139101174472877) (lf 53332690001999) (lf 3359031)) (node (lf 1400875) (lf 1679557) (lf 1941613) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 12027628456416746422278) (lf 68726792478765)) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 62127843434569) (lf 8255266875)) (node (node (lf 7969822190145161576596) (lf 123157785346106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953526453) (lf 14564384921) (lf 3383707)) (node (lf 53328528777241) (lf 9298010295745849426076) (lf 15101321435) (lf 3522871))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 58829979639883) (lf 13577312605488510992464)) (node (node (lf 29138736029715) (lf 14630920282) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 1728659) (lf 141304224768221)) (node (node (lf 120409073868947) (lf 868424) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 52232909840411) (lf 3391763)) (node (lf 2617548835) (lf 12953575599) (lf 12986944728738600517664) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 14362001413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 14832738507) (lf 1007667)) (node (node (lf 47830836387863) (lf 117657945423896) (lf 47830836387863) (lf 47830836387863)) (lf 93696104703966975552176150) (lf 120960776290452) (lf 16846282943)) (node (node (lf 14832345243) (lf 15033303136) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 68725987057755) (lf 3244315)) (node (lf 11611185315) (lf 11806208975238779568160) (lf 7181459491) (lf 3490135))) (node (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 11216124826914795126800) (lf 6375989319) (lf 13872496543863466164312)) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 999917878962176150) (lf 141304224555201)) (node (lf 86441664369572614550798358) (lf 106115557187757) (lf 16980386013) (lf 3522861)) (node (lf 100617059360931) (lf 13356277955) (lf 61030211084363) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 95669055742114) (lf 14430101703) (lf 16980484301)) (node (node (lf 3422740499) (lf 12080783412) (lf 3422740499) (lf 3422740499)) (lf 12550824099) (lf 62128917192781) (lf 16980598971)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 16711950553) (lf 3178765)) (node (lf 87046201075363972919820304) (lf 35738356244527) (lf 15101321423) (lf 3473723))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 12685025453) (lf 120410282221763) (lf 13577312604388730732592)) (node (node (lf 10537312403) (lf 1187946) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 14698569923) (lf 141304224653501)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 104576584816600607743361050) (lf 3227925)) (node (lf 3422871587) (lf 12819325111) (lf 123710025212121) (lf 3457353))) (node (node (node (lf 1417373) (lf 15033171973) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 15906513101) (lf 111830139851395718072385586)) (node (node (lf 84022336846697872777953286) (lf 10201464856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 1761367) (lf 140754267521214)) (node (node (lf 12684861589) (lf 16643981418) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 68725987057741) (lf 3211553)) (node (lf 1482917) (lf 141300197744817) (lf 15839297700) (lf 3440987))) (node (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (lf 864788446912544912) (lf 14027448519) (lf 13872496543862660726840)) (node (node (lf 48929945346069) (lf 12214403126) (lf 48929945346069) (lf 48929945346069)) (lf 66524279119897) (lf 53332287348809) (lf 3187075)) (node (lf 10671579287) (lf 103916399665309) (lf 16980353229) (lf 3309873)) (node (lf 11879637157) (lf 14161600707) (lf 61030076801067) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 57729259986953) (lf 62129856929871)) (node (node (lf 12013707411) (lf 12483436602) (lf 12013707411) (lf 12013707411)) (lf 93089501971846011145191444) (lf 6107619411) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 1794139) (lf 3293453)) (node (lf 106113677893785) (lf 34638576148527) (lf 14967070879) (lf 3350935))) (node (node (node (lf 1630343) (lf 12080021509) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 1679437) (lf 958547)) (node (node (lf 12147957909) (lf 16644186232) (lf 12147957909) (lf 12147957909)) (lf 65425170178103) (lf 14832787653) (lf 1153060609606779068)) (node (node (lf 2214830101) (lf 136353804124246) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 122610245066907) (lf 3375385)) (node (lf 11476983971) (lf 12819292319) (lf 141302345474265) (lf 3490125))) (node (node (node (lf 253969) (lf 16643981317) (lf 253969) (lf 253969)) (lf 16040452267) (lf 8707854109071898132676) (lf 16778936498)) (node (node (lf 100615985504407) (lf 102266661453876) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 103367511432038939215151126) (lf 17249050873)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 15101305051) (lf 3227941)) (node (lf 1324083581831888902) (lf 9445602264933595545776) (lf 1949894) (lf 3408225))) (node (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 3557187603) (lf 14966972619) (lf 17181909176)) (node (node (lf 18143619751945) (lf 12214681654) (lf 18143619751945) (lf 18143619751945)) (lf 101717107974297) (lf 48934106505241) (lf 3260675)) (node (lf 14966579351) (lf 106115557138605) (lf 53332690034775) (lf 3473717)) (node (lf 101166211170440) (lf 1459208065340948484) (lf 109411845445267746617638954) (lf 3408241)))) (node (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 7315234853) (lf 99135754527527676485877768) (lf 1958063)) (node (node (lf 12013756563) (lf 1187912) (lf 12013756563) (lf 12013756563)) (lf 93091568025196665124454420) (lf 6107586579) (lf 14020088513050138345532)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399003) (lf 51133398278171) (lf 3244303)) (node (lf 8264866511433774596240) (lf 12953575611) (lf 1843297) (lf 3473729))) (node (node (node (lf 237585) (lf 12482723845) (lf 237585) (lf 237585)) (lf 7449485359) (lf 7315529805) (lf 974931)) (node (node (lf 17044108140563) (lf 100065759117336) (lf 17044108140563) (lf 17044108140563)) (lf 65425170161687) (lf 14832836757) (lf 17248936159)) (node (node (lf 6241624093) (lf 14630649946) (lf 6241624093) (lf 6241624093)) (lf 9224227824150620029082) (lf 9224362949183415074970) (lf 3490073)) (node (lf 1315075282931302404) (lf 35738356260897) (lf 9445746397716005126304) (lf 3359063))) (node (node (node (lf 385055) (lf 1187975) (lf 385055) (lf 385055)) (lf 1450033) (lf 6376005711) (lf 8121147479)) (node (node (lf 118208171532435) (lf 119858847760436) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 122610110881991) (lf 17249018049)) (node (lf 2080595991) (lf 68723570810925) (lf 14832853149) (lf 3227943)) (node (lf 1368227) (lf 9445602263833815416992) (lf 15973531814) (lf 3514795))) (node (node (node (lf 1187977) (lf 868359) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 16040845519) (lf 8389615723)) (node (node (lf 84628054252200188107194376) (lf 105565599039546) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 66526963769369) (lf 3449251)) (node (lf 35736342749209) (lf 139101174472861) (lf 53332690001951) (lf 3408183)) (node (lf 58827831877675) (lf 1630279) (lf 68727060930667) (lf 3506545))))) (node (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 12027664488512300269574) (lf 68727060930637)) (node (node (lf 1543675923) (lf 10200743953) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 62128917192783) (lf 8255135803)) (node (node (lf 7969822190145161576584) (lf 12483117114) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 136904298930391) (lf 3178761)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 123710025162959) (lf 3359035))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 12684992683) (lf 58829979607107) (lf 13577312605488510992432)) (node (node (lf 29139004497941) (lf 15033171985) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 14698602707) (lf 139105067180221)) (node (node (lf 837756402579759250) (lf 917576) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665770) (lf 104576584825608357357961290) (lf 3424531)) (node (lf 2885984291) (lf 12953575583) (lf 12986944728738600452128) (lf 3342661))) (node (node (node (lf 1286289) (lf 14362386518) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 15906480331) (lf 811091)) (node (node (lf 47832447000599) (lf 119856968712216) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407757334) (lf 118761350267028) (lf 16846151871)) (node (node (lf 10805813397) (lf 136354475212896) (lf 10805813397) (lf 10805813397)) (lf 35738222026805) (lf 53332555816989) (lf 3277083)) (node (lf 12148056227) (lf 11806208975238511067168) (lf 15906414757) (lf 3539287))) (node (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 7449731143) (lf 13872496543863466164280)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 972895731106496662) (lf 141303956119745)) (node (lf 10805829783) (lf 106115557187741) (lf 15101304989) (lf 3178801)) (node (lf 11745419427) (lf 13624713411) (lf 61030211084331) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 963883583311200390) (lf 16980484269)) (node (node (lf 82814444134824463330082835) (lf 12214255633) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 62128917192777) (lf 2056411)) (node (node (lf 50031738740763) (lf 12885491776) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 15101272217) (lf 3195149)) (node (lf 106113677910169) (lf 35738356244511) (lf 15101321375) (lf 3522875))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 120410416439491) (lf 974965)) (node (node (lf 12147925139) (lf 917521) (lf 12147925139) (lf 12147925139)) (lf 846777897163456660) (lf 14698569875) (lf 141304224522429)) (node (node (lf 2214830107) (lf 123159664394326) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 104576584825607806998102042) (lf 3162391)) (node (lf 11208532131) (lf 12819325103) (lf 141302345490653) (lf 3490121))) (node (node (node (lf 1679517) (lf 15033475168) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 14832738501) (lf 2056403)) (node (node (lf 84023517438318590189256710) (lf 136349643374616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7010591510958326464662) (lf 52232641372183) (lf 140754267390142)) (node (node (lf 14832345237) (lf 16912449642) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 68725987057693) (lf 3277089)) (node (lf 12148121765) (lf 141300197728441) (lf 1605796) (lf 3277149))) (node (node (node (lf 1695903) (lf 589831) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 14966989007) (lf 13872496542763149099064)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023577) (lf 66526963769431) (lf 3195139)) (node (lf 12819095707) (lf 139100906021045) (lf 16980353181) (lf 3375413)) (node (lf 12416508069) (lf 945866985711370435) (lf 58830516477995) (lf 3309935)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 4094042157) (lf 99135754527527676485877828) (lf 62129856929839)) (node (node (lf 10403111059) (lf 12885426193) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593337380) (lf 5839151171) (lf 14020088513050675347548)) (node (node (lf 102815008792731) (lf 12885770304) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 52233044189267) (lf 3326221)) (node (lf 123705863938201) (lf 34638576148511) (lf 14967038159) (lf 3375425))) (node (node (node (lf 1122313) (lf 12080685108) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 5436448843) (lf 958515)) (node (node (lf 12147990677) (lf 16912449553) (lf 12147990677) (lf 12147990677)) (lf 31339772698647) (lf 14832787605) (lf 1139548160517701820)) (node (node (lf 4093911069) (lf 138552827412566) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 9224371956933029675210) (lf 3408153)) (node (lf 12013854883) (lf 7084410014100092207262) (lf 9445746397716005191888) (lf 3440975))) (node (node (node (lf 385041) (lf 16644087928) (lf 385041) (lf 385041)) (lf 12819226791) (lf 1695823) (lf 8389599349)) (node (node (lf 118208171548823) (lf 105565196386356) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 103367511405016791359471638) (lf 17249050849)) (node (lf 2214846491) (lf 68723839311925) (lf 139103322218715) (lf 3309861)) (node (lf 1324087979878400006) (lf 9445602264933595545760) (lf 1949862) (lf 3440993))) (node (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 3959873587) (lf 16040714443) (lf 140754200232120)) (node (node (lf 84628054252200188107210772) (lf 12214730806) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 66526426882073) (lf 3293443)) (node (lf 14966841503) (lf 106115557138589) (lf 53332690034767) (lf 3506485)) (node (lf 101166882275464) (lf 13758931139) (lf 109412288176133265261412394) (lf 3441009)))) (node (node (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 99135754527527676485861384) (lf 62129856946225)) (node (node (lf 14161240211) (lf 14362001425) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593222676) (lf 1761491) (lf 114852565098911132447113276)) (node (node (lf 120409073885339) (lf 14362001480) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 51133398212635) (lf 3260687)) (node (lf 8265006124671624773776) (lf 106115691372719) (lf 53332690051105) (lf 3506497))) (node (node (node (lf 368657) (lf 12483338298) (lf 368657) (lf 368657)) (lf 3154468903) (lf 7315628109) (lf 974899)) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 93694038668630720082395158) (lf 14564237461) (lf 17248936127)) (node (node (lf 10805813403) (lf 136354072559706) (lf 10805813403) (lf 10805813403)) (lf 9224227824150619963546) (lf 9224371956382669815962) (lf 3522841)) (node (lf 11611185315) (lf 35738356162593) (lf 9445746397715736690848) (lf 3408215))) (node (node (node (lf 647199) (lf 10200743943) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 7449747535) (lf 8121147447)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 122609976631447) (lf 17248821441)) (node (lf 6375596059) (lf 68723570810909) (lf 139103053766861) (lf 3309863)) (node (lf 12282355879) (lf 1597507) (lf 66528037642313) (lf 3539297))) (node (node (node (lf 1319057) (lf 917511) (lf 1319057) (lf 1319057)) (lf 12282405043) (lf 1712209) (lf 8389615707)) (node (node (lf 119309428007063) (lf 12482838586) (lf 119309428007063) (lf 119309428007063)) (lf 12416639129) (lf 66526426767385) (lf 3482023)) (node (lf 53328528793625) (lf 139100905971885) (lf 52232909938767) (lf 3424567)) (node (lf 58827831894059) (lf 47833655337027) (lf 62129722712141) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2361620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162436f845702f20f6c1348072877b0e240bd801b003206241de884d0cd2202437d8771052a20d44b78839138b09fc17982d292df042c021882d000220a41c58391107a044c14089c50e86115c4b749fd908227ee18989f880072114001885513a702ec4e949f98a0619e24fbc5030ced27d618081e305aa26d4205896493e709cc14d49f1893e139a4f7c503139527ae348839d12ed273634585388007211400180f301e202ec4e689eb107127b613f82f105a527ae0f189c7109a062442089e985f2279e1d182d693cb20bc00a86590cae20d442c827f05e60734153837f0702014c1fd860d0ba127364e6826f04e209dc41a883d13b62104182836313c7073415349db831227724e6c65f05821dec3828807136d27062cb859900e526de4ed866c83af184c2eb400381e603c40ae80bb03a2270406388390006075c4e6885506020b541438675136e20f44208681031221644f0c6d71099273632286390c6220e40e8801b003227543adc8350647268414d41d389422732001c83903a2010c001800110520e2412181d30eb61bc43a1811306460c7416b830110aa197400d89d5106a19644ba89a18ee21bec404866883af02ec4e080c7107207440eb885506020b5c33a87878d7e175a0ebc0bb1382031c41c81d704de07444ea82d9106a09cc0ecc3ad1079075e07880f31382031c32e883903a2057405d8043105a006c00c8003000220a44ea88350cb20a6c3b787050f0e1ef40eb87590eb61bb4378874b0e86044c08a8495134215fc2ba81d9031a08fc1a3832693bf1b8c33a49cd8aaa14e23bcc7030ef127064e08845021602ec4ed885503a227324eec9c71099276e42189d98bbe214a4ebc37b00a5275613f82f305a9270642281d101e603c408580bb1382273442a49d3938e21340c4884113a30c4c4e7c6dd0ce927360bd80e9105e20ac00a850710820c4c01d81f704d220bc41586790cea17641e6840d09ba05e403949cb861a19e2283c189109a141c4e4c6db0ce5271e24f85010b1213924e0c1d113812716417882b0b121a444cb834302f21b4c4e1c25500e52706421801d002e17641fe841b0f5a1bfc407866c937f196441a81cd060a07d24dec80b101a1fda4ddc5450d3526e63d687fb101d26de17e82d50cea0a1c371883d0d022162197c6b506821acc2b58453065d26d6415801513670a2c4d8c289002507664168003105201840ec871d0ebb20143ae49af85fa19d214fc5030ce50a5614a8637053d26b60898687022926ae382878693531b6435847af9022106c38087ae8f5320143d449a785e226624d2c5fb0be12686268899f87fa17624c9c9930ee126661bc83dc932b09fc17b82d493131964335497984e60d3414b497382a2113c029495d87f612fc156837706ea014a43dc4451341213e24f850309c910ae23d842a8a77187423d80728a6b209c3f0442b84b601ca19bc65b12e50cbe1148052824719ec4a186830cfa24e44a48995065e0cdc4a1867b0a6a048c4ca832f12ba1a0c49c88a910f6213c29c853b067a0d044c48997036a11cc2ee432f8a6a048c4ca89430cfa252434189390cf622a443d884f06e60dc4029832f0a7610ac4cb86d2865f14d4091867b065e1b4a4aec535132a250c34189390cf6267c4cc453592ba14d419889788a6b250c341893912ba14d433d865492f3250c341893912ba265433e89490cf60cde19b86b692bb250c43d88a90d0624e44c583af0cf6213c4ae86531312082c1a1495d928619f44a4884f115219ec3418939132a048c43d898b075e1b344a286d50db224542c8892f128e257440486fb0ee21914318853d12f21adc1a2837306de0dc446f805305d6110c14c89a3814613224bcc9430cfa252433d8683127221ec454898b075e164c09186ad088e0cfc218825107d61772091c94310f622a43418939024618744c54123932a250c341893912f2048a4d0c4470d61267e32983310a71048e4a1867b132a1a0c49c8123133b128429c412392861a0c49c88a910f6048c4cdc61d00e526664ca89430cfa252434189390cf6194c35b83370a71265e1d883af00e526564a1867d12921a0c2ad893893272074404497192e200124c8c297037617424c7c3b10b321b4a4c6c0c70585262e2ca859300e5262625784ad0025261e2af8052930b0a34147801293071c6c4c0c0450e1f1bc438746eb8dd600124bfc005008a1bac40a870c92fb209c3bd43f78c1a014a19bc11f024a048c454887b094225e403986b5075e1b6436a8915128a251c4be85370ae61644497895d100e1c143de83f7066e19521fbc6430c7222a443d884f06760a34009860f00a60fdc1f784c307fa13ac268497d9152047c427844712f7183c0294979894219ec454884f12f211d421589430a7219f43428949120a047c02983710c1e1ada4bcc4a10cf6164c29b497785020d8c19e49758cb20a5a4b9c3570d3125c603086ef102e1c6a4b7c6f112db1c6c030466f8dfa207a336c66f0c5e19b24b5c1dd0bb125960f185d892bb25944ae887b109e0b6c17782eb1192237c4b4c6530946129405a801312cf0704155496592ba0b9417588f311be258e13f865492bb25742ef892292bb19744ae866c92c30bac475495f92ba24bc27c891e92bb13bc279892292b723b427988ee92b3255c47582eb11a5255e17082e511ad) (q (ReplayFast.packedGroup 6 0xc05d89d305770e2415d82db05da0b4c13f883485770004021815d10520ac406887310de21d0c089831d0712000c05d89f50575274e4e98a3585da28cc41a49d38032005c07e87370e721cf437d86fd0e02206c3cd8811146a210436f83a30db2274c42689ed10b218bc41a834d137528d61e2834901e22162519c1e313a920b641689ea93eb006c00c801701fa0a5415c873693d72154373c1ed108a02ec4fa425784ae01ca15ec5ab056f1bf43eb42b385721e620f6c8450006006400b883903da210415b82b3057a1b9c14f8855105a03f439e87011022274e33489b70cb2274c42c49c1861219da373c019002e1b7442a86e701fa1cf43808811136e26fe36c8858857320743b842b7800603a400c801714660ae44f582b7138203f439e8701102226fa4e9c9d3106926fe14f885503a220bc4158015007626fc334475b8b06139215cc0bb0036006400b862f0c7e0ae432f88550e3603f439b86fb0ee20a6c3ad883493d728cc001810b146a27ac16d82e70cea21524f5c019002e03f439a87050ef60b041388277106a27ac41e4a35938228ce519865f0dba2152519c0030032005c37386d90dba216442a82e7136e03f4518c811145f1f7439e46e7908613ec27f884d0dce2152515c77b104e1e5a0f6c84503da02ec38d4a258dfa202a3a0c8150e81286624f84e48e371c6c4e04a17901620343cd49c189d620b43398854932f13ac339482d89fe210a38dc71b10aa1b6c42684fb10851c6e27e89dc83db20e4171800302ba006400b80fd0e721cf437e87010f3620440f689c110b20e240218001078a0f1c1a4883d02261d0c378871b105e20ac4168829132e115c429825f00c127fe32f89b6938303c41c4896f8d120fae4178015078a0d144b741ed8e7a1c0440887390dfa1f5c3cd810b03da21641f587390dfa1e6c39b86fb0ee220bc415801b0032266c14a8835078a0e2c41e869105021b34367834304aa27021f5c15d021602ec021882d000220a44cd83c5057a0e441c581130e861bc438d8061136e215436d8853109a121c1f585a90aee21224dbc6570cd1266e1a28357069220d441e82810dc31a4419e41ed81e220bc41586890d9a1b3c2cc8597133503ce32c866881e31b544db88548007042c05d80f101e6000c06388390dc221040f6898b874619ec417882b142e216433f8681109220f4143834313fe1b3c16c82511315285e33d89f7050e0da419e49ad808600044d641ed908220e40bd83a303d9277e41a81e3132907b64208839003600640f6885505fa2824169883504de0a1c41e89df10b2196c1a6829b059f1dcc37e881f142d07b642088390036006432e81ed10b2195c33488090df61dc416789ed106a0a541a282f907ad0b3e41c884103da042c167883d13ff0a1c34882d3079e0cf2167c8590cae28620f6c9ff0cb220d41bc827f05e20f4c15381ed059d27fe08586d913fe20d4512826f04e620f41b48a0c944b006c00c8a269433006c4f68835144a25e250ac2f905a527fe1bc82f107ad1b8600180c7107203cc07880bb0312213437089ff10aa285451549ff93fe286451749ff8cf627fa50aca15145f2164516c68103b12856417882b07660ed450a807294571914318801b00322714514c835144f0a6c512c7710df620244fe4a23860219da505c28705a527f632e86688dc306244268003018e20e44fe89e510aa1b845054a1d85ee19da370c6e110b2196c50e4a2185ee19e24fec189109a000c063883913fa21545058a1f8db6213250ec83505ee143433c432f8d1a20bc00a832e94370bdc33a4a198dc220bc41583b3076a1a24039858d142527f64fe8189109a000c063883901e603c4417882b0cba0eb41d983b5107a01cc50a8859069219a440486fb1036285e34c88530bfa214250ac58d0d121b5c509c61b0d9528463708a0f8a1a19ca4fec0030176042c07880f3018e20e40c489fd10992836346833c94170c042868676941309fc17b82d2940f0d2434d49fd93fa0fdc42a89ff0ca21a24169885905ee196c41a43f7905e005432c8657106a21642b286890dae1ad4358837f07020fda4fec9fd10aa27fc328830105a527fe36d8a0693fb19744ff8a070d1221644fe8691107927f633488090df61dc44fe4a07905e20ac36786cd0b1a163c4cd49ff8036006436b866910b2202437d877113fa20f4348828705a60cf41a2829505e620d24fec01b12f20aee4e288348007042c05d88450576000a4fbc83d0d0a214215dc3eb10921a0c4284003908a000c42a82bb13f91d6e18489f68007000c32c8657106a21643ad884113a70de441780150d121b644b7c6b50d6615b42b7897a8eb7211405d89da800721144e980028a0f0c4c33a43bd8362083215dc5071089000e0018389108a03cc07880bb10aa0ef442082bb10721d2e0f182f905ad0aee0ae80bb0576215432f801b00321d6c42a865f108205ec182874b0712042c1f58849140e0c144ff83d706f225ba1dec38901e603c40ae80bb03120ef442682bd107216240f182d90ca626d420584e8940f0c7441e869112ed0fae25385910d1e14e429f84e907d611142398430940b1a6c501c8091403207440d49ff8db225be33488591012151437d881b0d351d2e420838902f6042c417882b008620b40008829109a06343a586ed0e321d04089839500c2) (ReplayFast.packedGroup 6 0x5ac029819f03920dd415749eb8e6e000441982db06160bfc41a83231071279632c82eb13f926d60f1840b136a0b524f0c9d90e6d277e519883883b3203c37f87ad03b1277632b8859039a0de415747af803a005c3d7866493b71fec3d649d390121bec3b8829b04de0fda191c6590036006432f8271064527162fd85c89387076442649bf83d20b524d6c1cf0b9507660ec8852931702ec13f83f692bb0744160482d8b4a21323adc23100a51d0e18b86748e7b144418b86788e6f215439b800101e220ca39bc001062e20ca391c80d0f811be641387bc8a170adc2d0432f861e03c6288867881a3142c33c40018176000442a80f1018e20e451a80f1018e20e4000885501a202ec00d8019065e18c43228a29138a0eb44fb432f81e2031c41c800110aa034405d832f10820e8c4f688350cb227f41d189ed106a196400d801910121bec3b8829b04de28521fbc1e305a90cbe07880c71072000442a89e501e2031c41c800110aa034405d865d0036006400b86691012204437d87010ee2206c39e80fd02f6062442683f7138a20d414d829513e609bc1a28357107a216436b832e87ef20bc41583b5075a0ecc41e80730b1a1be41fb86cb08e216f42a08565140e21621fbc6d707ed1be634483f790b221441a486990bfa214a167c4a10ca903c6422800110aa034405d80f107ee20e4167884107461d2a167c2ed0cb20b3c00d8019002e18fc14d87710df61cdc39142cf85da196416743f780022154176865900360064138829b0ee21bec40480d10002215432f866881e303c441c883507d702ec51940f1906a2114000885501a202ec417801501e20fac42083f70cae216424f83790df2183c30680530ade02dc35a84c5099219442e3895c8df320bc00a86b90d6615b42b7865100a6073c2e884c105590fde05d80d10002215442289dd05ce197c334880f0dfe1eb437c43eb85ce2114417882b0032005c3a188590eb61a241fb884d031203f439c86fd0f360fac1c4838b0d9a1b3c41e847d0b320a041b789c306751d6e173865f108a0b3e00c8017059e1c8a3a1c2e7108a006400b89ff10221c0439e872393b603f2078c0f1108226fc420800110aa0b9c06889ff101e1bfc3d686df109a1be6429884303b3007400b85df03b107b61408363054d03c6000885501a202ec0f688590df203c40c483f7109903c6000885505ce034400c801701fa1cf4380881101e1075e0e881d68df32164173865f0032005c33488110e021cf407e818913c11b9e03086f90e4507b600b801910aa0b9c4ff88110e021cf407e8189109a271c422400181a202ec0f680c71072000437389df10721d0c41a86e70c8a18c400d8019002e0a6c33987710df61cdc07e850d109a06244e9474394361b9e32286310036006400b86dd10821b9c41a82e905361dc437d873701fa062450f46e7941228b43734001817607b40638839000227ac4ef46f1869a0ca215dc48f0b5100060f680c7107202ec00080d1057619cc4e986f103121434426432f8d1a20bc00a832f0d661ad40a2845312f51bc600c801701fa1cd438287c9143620d44fa86f1068a0d1c42c883d0d1a1ad42a0850d0ab62134424871b892a15d429442bb8576287a378c35713e90aee41c86f10ce21c6c0c482ba8e370aec00b801901fa1ce437e879b0e3628241698835050e27d41a3883c8e370e241e286d5075a21641a4883c8de320e437881890e351bc641c86f10e37210417e86788de320e4510883513ea0d5c373c6d510b10c86253875a83db21140f6850305b619e20f6c8450a0619cc15d884501a202ec00c80170db61b544268859031203f439c86fd0fae213c2b985910b4a151442441d9891e107a0aec5730b5103460f681d880870c0433c40038cde1a6a000c0bb0032005c0858003008618c400080c71072262c42080d102ba215417780fd0e7a1c0440889fc82bb042c4c58841105a042c4c588410c8a18c400d8019002e03f439b87390df61bf43b8879b053620d45048389078a0d1419086e1107903460f6800182ba010c4d687430de21cc431c86310006006400b8001105203440ec86e710aa0b9c07e82cf8e7a1c04408866883b302ec38d88448087000c05d8043018e20e40f681d9059e2152505c1cd06f20a9a167ca35059e210400b801901fa1cdc37d877105f228cc41a89f3133620f2167c019002e0bbc07e873d0e02204432e8a3683b3000c02181ed018e20e405d81d90712282441a8a0b10820bf44cd82d3107a09bc33a801b00321b8c42c865b069a0b3c14e466f8cde1dca505c38902160ba44fa8345063a0d5c41e8859050e28320ecc043018e20e400181ed017607644ef81d913d71b74416884093bf0b6c33a482d85d2277a0ecc019002e03f439c86fd0f36076450d883513ea20b44e9c9af1081266e1cd8a0a92df078c2eb482d82160d14370883d068e286c41a46e1850e0eb437041d983b20aee36e884083b3042c1e286d510b2266c1a481d883db13d442140438006057405d8043000220a40f682b101a21cc43788743022627ac41689d3057628d400c801701fa1cdc39c86fb0dfa1dc43cd89f3106a25bc4208a3b874627b24b7c96f10b20d241e24a398b2e284a4f9c01b003219644f94a3793ca19a24e9c82d13d6010c0ae8001105207b415880d10e621bc43a181150226))) (q (q (ReplayFast.packedGroup 6 0x28341614a4987b222d436e808100fe0c4c1ed49778bf6172a415c345150622e42a085ad950e1a6a17ec6dd010201fc1d182fd07b50f6654188b9136222842a0808100fe018c42e86570b5a22641ec8a81111220ac40586fd103e292444883a305e228ec1ed80e50d76025c4bb4a49936222844588a831172195c2d6889907b229b454088891056201c38287bd10161bf440f85730a8229043218a7092ef020403f83a305e225dc1e98895068a1a0434d482b810201f452482e710552a26040807f07a61b041ee4a8187b216b444c8a831172195c4d888a10cba22c42b9854100fe01f405a830715020422536c07f00fa13ac27b8889016a0c1c08443d9911a29b42d688990a822a0c45c86571512202437d881b151a22541ce808100fe15542d788a507b219fc1a2869a94db150454188b90cae26c4450865d116215cc5364a8d8d020d3434d4a898b5a226454188b90cae26c4450808100fa2924170882b905622422d6ca831172195c4d888a11512206c37d88090b5a22341758a488b5b2a0c45c86571362228432e88b10ae615042d6858514d916b6544881b0df6202454188b90cae26c4450804b008e15c42d68a8b948a29264fe84f31139291617282ef1492224444480d3016a2912544ca831172195c458854114e22a0c45c8a878cfa22b2503c681140d2a1637c87d2950726c403380630ab615942cd4a818b5a29b253fc8b114fb177c44e4779904a1de414b4a7b862619e253cc281067929de27c889c94eb01fc03e82db05c20b9c44688890a0a29ce05a810894e31a5c537c5fd115929b653388a894d7140c0214a698b5e19ca52fc5a50d36296650087d4944701fc03e80d90606041a4d8c49f0a8201fc03e885d0096011c41885890b2215c43448a5914be224451188890a0a036408180ab09ce102c4d886549447297c44888b10b1222a42b98a23116a13f444e85df14c61f5c37e880b0cda0b6c17789871131288e36a85031445297e32f8a5e94b322c4023804b0b1216442b888a90ae6150452c8a5d116a299e532889c930f020403f86d9130d299627c85df14c60adc3324a63891e13e42d04a6184e20a5a52cc047009616242c8857114b2297e45a8a5d8daa0a7a380c7010fb5296e1c486270c261b3252cc659111a1644023804b0b1215c4344849f00ce217441884330caa0a14141801307f2102c1f74a5780fe01f416d82e505de224444480d90a0a041a52ac0d90039291e27e8a4694a7123c2d0477f901a1dfa528c07f00fa0b6c1768a509333020403f82db05ca266444c4a519112036408349a7810201fc4d3470193e21c043fe4a4f8f8a29363ee878294971efc40e8800949301fc03e82db05de041c4444a4785de062433485a5056f0adc4054a418cc22902522c07f00fa018c42e80e501ce0bd40844a438df2201a04fc063008e027c0944a41818e1352164c07f00fa018c42e810302120b2404d80e6947f15042de4a3d8b0a16f251bc08100fa28d618087e094670d1435b4a2d861a19d2376c08100fa0b6c17386ec945307a42ee4a1f83120aea50dc4310a7d1e8634486b08e071c0c3d04a158d221b32506c0c7111127de13b82c293eb123c31249f1891e18b24f6c08100fa078c0f849eb85060a1400949e78d0a09dc32649e18306029c07b46ef902e1bba0aec15d0da5260e4c1806093bf0ff426b421b843608541e449dd84e20b0a4c5c08100fe0bac170898b11312766053829893af0d1c1e249d385d609cc1a389749387078c16c470d8e1a01124dac5730b791bb60fb81e311211bae37686ea931722444c3c3a307b525a60fe82010a52149c0868111084e108c4bf47b1902a1ec2416c09901c520ae17c87e183c607da3d7c37d13ad1cde22684490b911bfe17c82d08ac315a430686b086f70dec306860f03b2014c290c37d0d690dee35886b306f60762267c27104e61a4447441d98ac2261a0b5c69f10321c143f087ff0be21484326410587461a24367401d8a0a27c200ac0bb003a0b6c39b8015106a0bac42082e11072078c4f34015803a0b6c421816b108a076442080150e6e000441980b513b900564f0873709e6197400088330cca1ebc405880f099e1bf437f87d70f5a041400a41d9803a1cdc05d82e513bd007639b801d106a210c0b5884509e60c8c41c800110660bfc39b801d106a1964421816b108a13cc32e80bb003600644e98668803b210c39b816b108a13cc32e800110660c2c0ec884113c202d44ee866b101e1bfc3d6801d020b143c4e1401d93c21cdc279801d002e19b4405880f0dfa1bfc3eb87ad0836133c00ac00110660c2c05d882b002a02d44b48105098a05ec0cc8541105907660008833061605ac42288430e6e20bc4158015131620e44da80b512d2143c42681d90cae21640e682ab055e0a14141838106fe004c02983f90ada13220ecc4f30cba0764334498b800220cc185898a936b1cdc0008833061613cc05d882f1056005405a8969020a1314263817b0296113c4ec80530cda072440582ab055e1bf414083450f3620f41c583c482d70004419850502d6067e05d89c682d71cdc0b58835109a210c27c89eb0176127c27389b505c2067a4dac737108613e44f5873701760c8c0cfc9b5107105ae42688430e6e13e44f58001106602ec417882b002a02d44b48105098a131c272814b089e) (ReplayFast.packedGroup 6 0xc3c041810100fe011c02582bd0ae216fc45c85410db61b7c19a88b51162226444a865714fa281c40f880d1016199c17587da85930d5c32d869a857b22c416482bd11390b2650486a5131622d42d68101061e197c32e889111421b4c24f882b09c90af64c588b50bbe282435285ad02022294187808300fe15043e086d91152226427c8315093e295c36984e50cda0af41c480bb100e222441380d90ef6224437d82c8941316b418789b18d121b2a4d3c7fb0ff1262e2d681010cf219cc35585d70f7b07bc2e545ad820216b445a87718daa19ca2d6c8b10c260404452830f010601fc2a085ad0bf61aac2df88a9113a1f4c27c848f0c4a1fdc3fc880d0ff6202c3ec866d14c626c42ba88a08b5b22c418786891316226436c87bd020a1acc448834506f20da438e888d112a196413985ad101220743b88999852e265e0dd85ca93171724080868900fe020c18787c1115229dc452883110ba15041fc84b5113a195418a84e50132172c0d98012862b1f4c03f80830f8222a44508575062a19b44f287db948a22323e0c6d70b7d0b2e24f84e282030404165850111411eb60e685ce85970404165850d11691c7616d898b1332223237ec71d00c10b2e08082cb09d615042b288b9113a197445888ad0b47177c2998a030cc90bf617782e705da226444889a711190b2e32b85651171040627588a500fe01f4023804b0a8222a42b884bd05960bf408085050a220b6c450889d116a15d43e9866d062b202c40686fc85fb22a4165830f0a8222243d688b50a06228424a85750d121b5436788b10cea0e2428188a109d6168c44c82fd073a224444a8a4104ee1f1452683148b470b6c44e848f0712140c45084eb0312168c3e087db11221f741d682f70f3e22544eb888c8f7b197c08288908f5b222425888a9061e15044588a090d1213ac407880b100e1ef43fd880d104e22843d687d70ef6227427489b10fa6123c1fe82bd0b561074367818901de0e2444c8105073a224444a865f13ed1ef640388270f7a202c40687d7092a15d452085a5112206244cb4a098cc613ac44e85130fa626c433646fd8fae1bf2382c1cd055903ce17680f2859712c4275830f0a821a2438285050a06227444488b513620af4367865500c62174165882c857b1f4c36c866d11622264405848f03120af215bc2b70cd926c653a8a571122265e08288988fa7177c45847058d12018c42e88a1092a15d4382865d116a144407280990ca91c1645080bb09d613543de88270fa61c12415c2cb0ca91c1627585a1138222c2082c6d902091bf653188b08df718dc16146af8b5616d63ee87da85932244172865f07120c3c2d688070e0a1dec16485b51142139405d82c304de19522dac5410aea299a164c541096e127c16488a1111215d45234335859e0eb4448839d11321504025804711720cd42b886db116a22c432f82e50cae16b42d7c8090df6206c29988ac8b5b29f433343358aaa0cd2299c67d0bfa1a5a19ac8b9059e0eb4448839d11320e24348830f0a82217441888a909421954137898505020cd4446853f06ae196c16e83e7115a19f434d881b103e1bec37e879910121dcc1e282990312028c44484c709d614444ff88b48a17003c0928a1a859f0b3c348850b067a14cc04f86548a6714cc32a450b851e0a3434882cf00ca018c02480470a16156c094820d067d142e42e8831130a012c024861106630fe42e442cf8d220c3c42e804b0092011c41886af059e194c4c2828106620e1c36f85710a7e0f9c1ecc6110b910b3e35786910096012402383d9070e1b7c16743d98d5e0d141b1889907b216d436d8691117222d432b85410aaa229433f869b10361bec4048655093e2a2c45043d98d5e1a440258047059f0b3c2b8430f8a82018c42e85731362228445883d9116a16b4448850b05ee09fc1878889132e16bc36088a9141213c452480bb01ca1f4c3ea80af0e0a1bec15487bd103620ac317863509a9265e2d688910a1609fc1ec88b51362019c0318a1d0a1a12c42cd85318d1e1952285c5ad1122142c5418049008e22341c38997112a1b841438531013e29a63488654932f2a0c45c850b1132196c1ec88b5116226c445085730a82281c40d86fb0faa265c454850d14d1265e5368a488b5b142c1ec88b511622a0c4d888a10ae615040338063132e16bc36086bb1152166c29885ad14db13b444e45ad913222e42d68a490fa61f5438286fb0f7a206c1878889148218d43218a070d3622541a28a78861f01fc03e830f0a2229ca2d6c8991172223432d83570b5a206c37d87d5149316844e0c48f1139265e4d888a10cc2142c44c83d9116a2a0c45c85730a82019c03189c1132e19cc33a85110a1a1f0416d88891152166c321864b018e062434785310b4a1f4c3ea87050df61dec40d82c3140e1a6c1c48895068a0d5c53c888c941b1254520499787b2265c45a49c18c6a265c33987c18a22143444488a90cef06245208a850b49142e1ec88b511622a0c45c89b1114215cc2a086dd05fa224433b86350cb622344e084eb0a221434444889d11522904247850b0f8119de1ec88b505fa224436e88b1150622e44d888a10ae615045248389073a225434082770cee2a3434d888d068a0c2454446779032206c38286fb0ef61f5418a867709d6143444e8a5311510c5633082db062a)) (q (ReplayFast.packedGroup 6 0x1fb627784fd11891f764a3893509e2233a3e8c035006617723e4c7c9120619fc34b47cb94560f0a3e4c9050a8a240a3e2c4a913d9142e349850a8027211c00947bb90761f123dcc8570f751ede41b87b88f6b20fc3db479590961ed2039c8310f2900be124882c803f007c017403980ea009c01c400b801601ca004c00900e5001e0038072802721cc00947c590ce004a3ddc88300251ee643180128f6f21ac00947b590ee004a3cac85d002501a60348012806b00d400940338066004a035c06b002500c60188012808b1e5402240618fa20182002c7d100091c4e3f687128def1fb437b46f58fda1bd2379c8050de51d5640287548e5b2014396470b900a1c2a3a9c8170ea51cae40b872a8ec320543b04759902a1d62397c8150e5d1936406864c8e3f203438f47b3903a2002047c81d011d1e8e40e87ca8f1320743c44729904e1ca23c7c8270f9108863d182208ecb1e8c3c7473f8f461cfa393c7dd0e4d1c863ee87208e2f1f7438b47498fba1f12220c7fb08811936401864c8e531ffc326446b8f7611aa393c7b908d51c963db846a88831ecc22047218f6a1102110c765044105963a48164811f1c94047471f8e4e023a38bc729011d018639080608e271c7c03040458e2e0112388c71100891bde3898044800b1bdc00246f58dea0012379c6f3000905ae33e816a92d31a144b445a38cae168a4f6c00b13d9142e257850a952b196c5524a8d8cb62aa2536c66114d9278617489e0950f1a3435a4a798d121ad2528c28914f1279632d8a8c86470b8419149df89de27924bcc65b12f114ee01a853a819f00a4067426580f209920c5c0770315063603b818c81530064054426380f2098a0dec01b0379033601480cc83ab00ac0ea4407805a101a202c02d080900e600b8038931f1b8c54a482d81022ae2248c305150d110e018882c881f00d420741a18d22263a05cc0830921008601080b8833701fc0cd403b80fe0682017c02f0075067603f819c885700d421540e38062038a072c03101c9039e01880e684db020413643e788860f9a2edc68f14a10b1e16382c303a2192c4ef85da957713dc5204ab9844609b255bc28715012ad60c482e907892ace0288386956310342ee4a958d1a2a523f3c7fb0fcd206e40d86688ee720343b947e3903a1f8a09fc13f07ad206e40d8808955f05c419e47198e320182556c22904192aae2c486ce87eb107420f83e107e92aa62a78aa786be1a6a122c247048a0b02552c0a706be0a62551c13b05311c5602287d10e292a8624a84d0953f19f454ec5fd0d311fe63fc87fb0fb12a6e50087be9533074405d82c48ddf1bbc00247698a8a14ca387c263008a1c3c3b447a5900a1e9254bc23b04720b0254ac3690d652a4e22f862c95230ff42ea4a8f8cfe151434b481b903a206c34c4a8b8c261b4a544c64f09c92a1e0e681ec950716443694a31946203ea540c1e305a129f632e865f11dd29e60f482d894ef12842ad86b510f7267429b8235028621ec0294a71903e1f5c2a7869b026e1692536c0c709ea135a533c255041925d64c989748ad715bc2b680528ad315a42b5805288b7116c26843cb879e0f2c1684a53809e01441c14a518d22240a526c9070692245a012c0250b9d292e13b8a4987160b02400c8010c99291e0e185ca84af00cc12b4a3784e609c44744a23893e140c26247db801e00443ed49e78cc2279c5258a408e33205438c43e787ce10c24c3c021004a13224c2c6d30d960e74374473380c2033438f87ed0e65202e13982968e3b1b6416d871d130e22423e0c6d513611ce6138898c8a6314c439c86728ef70a1c32a4739915a14c441588b9116217f433e8101061e15042aa88a90cf21a3c19a86dd112a22641a4869d103620743cc877b148e1f02298c04b009220ac30884bb0b91129e40687388133026451b88b50a06228204cc80b11420404253830f00c6011c033804b09ca288c34785310132261409382910a7e00442184a4787120e2c36786dd11312616080830f1142129c271883110ba102c4c24531820222842538530944728dc4e588b49017228451b88b50202129c18780471062140c42784e31446037c3478a470172131c1f2880a948f040434788a1094e258a522c555020128de2d788a08f0b1e8c3c245af8b5e22c2405c9b30ca916be08084a70a8216bc275855b0a0a22e4444889d0cae177c45685330b46207c32f880d1122202c347866d05da258c4464a1d813a049a504c9b9082d26ce418885d136527b6007840b01c613a22d7ca09061e040425384e501b2222406f84e3105622e432b8a7d106221742a0840b113a004c27f89ed0b5e19b250dc6130c4927b616d8a51111a07044f64a09905622e432b8a7d0a82224432f8a0914ea199a504c6570b5d27ae418885d13d619524c5c31107a520ae2ad81008fb70a4432a479d934e1e723bdc2db078a062418b8888862b13b452942bd83ba175a080c101061e020c03f80470096150415e88b90ae216fc18a877b0db61b7c19a88b51162226444a865714fa295c5038a030ccd1f0651b88908ef70c3c24f84e50c5e020c03f85bf1172150436d86df066a22d44588899112a197c52b8a7d140e224440f80d9101a222444e880b0df713fc3364315861e020c080807f008e012c15e85710b7e228418a86a58cba16b636d88b4862b) (ReplayFast.packedGroup 6 0xaac15385cb0b9e0534228823500a51b9e37387f08f770a3414787ba976b127c28184c29767114c0a880529597126c565448986e21aca241c4890b421694241813713052ec634486d914722eb45d48599175f0e9c3674bad8db21a245d5c61d074a1b3229ac6830a692ea64488009000e002c3dd47658eca1fa2524c91d121a292447d4ba7808a1fac3054b4f89422d3c4ce409b813620325d2c27105ba0b02324c6330c9128f636b8a3c969309844c1402380462d225a5c02316952c760118b1c9667008c599497b804625ea3adc0230eb525ce011897290f7008c43d41d98046076200ec02300392b460118ad080d3008c0344031804600c2035c02300d500ce0118032903b008c40e4035804600d23e8c0230fa115ae011856a8ad3008c2b4437b80460dea3d7c0230f5d014e0118052947b020c03f8a3c974705440a2833e974308b41364b9f804600cc01a85d8973b1ecc404866a92eb0b8432f827112ea199a5cdc6d70f411a861ab86a088cb135c23284d497330be45cbc39b156d2e5606380f68cdf19bc4bc4b9381c20b6256acad509c52e461d68a14971f12542ba84d4971b0e8c5404b8b8ba613a2126c24d04d92e265008798970f1a0434c424384862e1a0d6c1ad034a0a5a5c3c23907851dae3ae876a858f19843bf8723058d2e1612e81f297070d4c14b821507852b862828ae08e171c2c01c4b818eaa06f25bfc75d03a92df6330827105ba0e4c06582c296f71a3435b49d785ba0e2c4eb4b398dde2ce2169c57b05a52de632d8afd0d312c2e1ae8b0a8187030c1614b77936e290c26b4b758ab62dce25084c896e31b945b7c5650d692db60e881f4900b07444024b6b8c9e1b2a3c8c0cb09a90d8637b879106c12da627c85a296cf0de41564b6586c60cea5b1c3890ae61b4a569c38f15a52d8654b862a96bf15d418a4b5d8dae26c25adc25f048a189a5acc1df073e0b5a5abc1850b552d560cc83da96a705dc0b8833e849707d40fc824b04d92636330898c96a31b8c2834b4f88ea14f2582cb05078916ce36a8674807700ec0cd85b302d21b3a58ac50116292d3605a82a896970dfc1c080528eb71acc35885cb02a21d6a5a4c37106e615ac02984510d612d1e19e822706852d1631289bd0ccd2d0e0e685ca96830b0c59b83930e3119263248296967f1a441d6833a967b048c34389049677165c30d86d2967311940b1896c966f0b0c12182c487ff125c1ff84d6966b029413a829892e713144b984c6966700240058030966313fc27a8934965f0fc42614b2d80f601d420f889a965702440104b2993260a62102c1a704220812593c1a9037925de0dd8976964b1d944124b23822204340544b2184be0f0a58fc1990b7517061a2880a88df16ec2e0846f01712c762c5858715a12c6e03d80790c552c6603f8083013216f24bdc60d12f52c4e589807f01060c3c2e04b178aca2c5624f84c4962701fc04185be962300b401484d6831b1d3c0c64b0f869e2c34386854d0c0e1a5a586c54f06a21a6a1a7c34f1617182434c4b09843a1a62583cae70991296652c85aa8e171c2c3884b058e061f7a581c5c30de52bee1ff8afa819f021c0674b018a0a131257fca010ef919be33789e495fb19bc14c4afb892e134257cc54515ef279452c85a0907f15144f2440580f620fa1f1c3e308092bae575853695eb1cb40544af3895e0a2c32a47618ec20812576c54715d9219e2d285a102b2062c246886695e30d1c55a413989da123c18a81390b512bbe24585ff0c492bb6086852895d705c429e4ae983161c4c3a7443b831616a421d85a495cf0504049802095471e243cc43e1883a0f8420f4877805a009c43b886e869709cc1a58aa293b309cc1a589d895cb0d240c483c495c72234003800b00121eda570c49f098d15462a886f70f9d2b7e00487b895bb13f40794323864620e256dc8230b6a1692244c54d09110076282801c85a7120c2d4401d81b20b4c00e82d705120a2c26183e500652b660518a228003006400b800101f12b5e1fc84c288cf119c26841d98d161ad4359860f03b12b561fe841695a70d1c0c083c495a3002c003803294ef102c289487b8d161ad443d86b0930f1a2c2ad86b50d6208d4250898714ee18340298143029a14f4264847507cd2b3e0d885d0959b123c27d85a09597127437943e187c2101a564c18901f52b1e24f8505158b03642724ac38b86126c3d94ac18a0a130a55fc543091312242d04abd8ca20bec55cc0d905a52a964a5848f124927b600c801b053525fe23d840e914b128c1fc83ee910704444bf4877891e1072439c07b00ee16a23cac8a50016001c00487948a6b1e3c29a89690be504be0ac808b025e044a435c18b10cf1bdc3a7486391ba15d446d485d892a135242bc2770581212e4a38545127d211e2cb8599001520fe2468487130520ee05b83770551136606384d8906f0fec2e8483184aa09640dc482d83ce1772413c6810cfa241a40ec0350062139a40bc1890b4d205633f867d127500964a185451275008e0118024901b05d40724805949e0b123f6c7ed1007200c27c84ff1191200e49184fd11851fb64a388cf09f624a23eec7ed0fb91ffe46380c711e11fb63f6892f09ee23223e4c7fb0f921ffc34b414f898e053c2614801850a129432a47ff8d320d3446f854511b91fee33f86811205)))) (q (q (ReplayFast.packedGroup 6 0xfc4024804b0bf6184402388b509f2177c3448787061e295c40785b313b6184c3bc478780e60fe403388a1081e1e1c32c888d00e60fe452289ea8f0f19742ef807f115213e42478665101e17544d38a1a808f012402586110daa011a38ec1d103e5011e2988049009618440398099008e1a2433986b507f212cc32a89eb0f0e0e0a04cc099116222b403e8b51117101f62fe807c81331c7404c88b88f2b127c32a471d916a01fc45484f900e60fc43e9871d105604042d988b10c26123c336880f13b61de654884168b6701fc45484f90bf622c424786250b5f26f43364099916229bc03e40738b5e22842e488b10b6622d42ef807f1152123c024804b0c2217ec2e780990ef2203c4d386250c2617542eb840b035e1a2403987950caa025426447798bbe01fc45484f9061e19b438e88988b6716bc04c8bb5114116be26685cf0b5e012402585c90c22019c2d9840f001e0fb44fb45b38bb207bc2d945af899a012402585c90c2220ac45a85cf00ca018c03386890b5e132432a82a515c619643bc45af80ce1294251840f00e606bc2ec43d9850e0eb416843bd84fe036417a82d4866b0034010430f94ae19b2151c1bb068a01940318049008e019c32a82a315c60e0c32c897501062242080c6891351039e340834d16f1020605a830b055501f634a807f00ca018c033889d077a01f400783f909461eb4571865b010222d42d788a10cba1de418781010d1e195407384c70a262eec448829107b20cd436540e7808e008425e8bbb01ce22423bcc8a100fe22a444e88b509f2019c03280630f5a2b8c2e781bb0986132428980a31776224413882e1144d16be02385af098613242828020810314c45da89f680fb227434a806500c60124033804b00fa078c44880811142103c33085d5115a184433e8b430b962b8c0dd865b04e20f6445a89d111320b7419b83570ef10f6645885df05c226ca040c07d03c622441de8073148a2274266809907b222d432b8a750cbe02042ea87d313650f664e0829f14461aec04a8654810301f41fe81e31122227434a807f1152012402584f914ea27fc40789db1162123c2ef841707e20f6203ec3bd00e6227434a807f1152020403e804900ce012c0fb85d70bb20b6c1fe840f11621844266848f0b9202641f88b13116a13e42ef8a090cd92c4e4e086bd053d0ef6040807d03860ef2522c067094a127c5224787851e1e1a567c3f90f5929ce32d834d0d3127de033853113ee13241fc8a4580e627f6207896a93ef011c4fb8511097e1eb401049f7808e19e44e58317004127065118091109d26ce03f88a90c2622c44e08b44912b13bc5c74265871627da11dc3c5079208ec1324889873a1b323cac4ab095201ca37fc27105891bb61a286e08dcf1b9c30c46a58db229e22d6c3a30dfd10f60078020820710fc21e85aa81071a343bd407f913a040c45c87950106225434083490b5a22d432b807f0dda26cc27986a48ddb19744d946a59036040c45c8a6f116116b636d86ec8b0b0fe4264407f80fe01f416d82ef05d62224446850f14e5027e32d835704e20a62041c6910dda16b4456809f163201fc52280830b72040c45c86570cfa1e543768063008e1a9427986c10b0a22c42fe85df0cca202450083370d3222341a2828110022c4a04fc1031172195c456867d0f2a012402584eb0a1e140444488a105de27f44048a01116218442fe83370d3222341a282811002195425084a3013e12cc0398acf06812c4e094833c936722842808b188f2b1bb436f88988ddb020c03f8a450b7a161458985011142143445a81031172195c2878889010601fc52285bd0ae613ac032806300ce1e5424a86ed100e1be4520889103c62c4c280808300fe29142de806700c6143c44484eb114201943ca84950ae6040c45c850d116a195c32e86ed100e1be4520889109a20ff426a80bb0092012c2ee86c905b2184419889b29693097c5a44bbd83a22e9258cc08300fe228404c85890b712a661d186ce8c130d64304881a94ff0be4540446788d2119a52dc4af024a1a4c29c4a3d838e0ab2376c6ed13f91e1e14680728aaf1a041a4869885fb1174234862482071b5c081806300ca019c2ab8a3d0f2a12543c388b5010601fc2de8573162613ac2878889113a0bf43e9865d0df6201c37c8a4109a2224442dc3fd12c920be52d83c28f0f143458945578aae040230fc2f3054d0eee36b86b4859f17ec30f86b7068a0f0a158cb890789040e45085891631039e26682b101ce0b6c32e806500c6019c185831115c6226453f810306ae22e416788a90dae2c4a167c06700ca018c26682b101ce0c2c57183111132197416d8a7f02060d5c45c8347112a1a441aa8353068a1964333880712fa2df440789a704e22a644588691068a0b6c1dd85fb0b961adc0f78787059d0eee333880712fa203c4d3885b105e2d6c2028b450c5a184c1dd895d92ba175a54cc8b104e2216c41786b50d660c3c2fd86cb16b6184c202862482071964333880712fa202415c8271010201fc03e8975053206ec05181f31532040a073c07f00fa018c0734bbb810201f40f182ff03ed04262518ad6820f07442ec40e78212041c04880e6977302d426243bd83ba07ca124c39b05e201345dc8141028e0ce41e98249077a0a9a5dcc2f105512ede1a488e886d70dac1b680528fe3) (q (ReplayFast.packedGroup 6 0x1e4c1cc49d9816a2b822d7c4f90b5e27c2441c10d110521163568152905b0a2c1448b9e844f05c4143834314ea089c10641eb8b32165c42281eb105a0a245fd85dc905b07ac16c8bef09c220b2422c28b000e07ac53746c5851201a2089c741022516b65ac810088b3036417d82d68427077c16c401383c62594009853b0bad004e2d682890d8a1edc32e828b002625941f281e31266247c2ef82871202194458786630c5e05541da8ab9118a0bb437d8809101e204415c87e3134e16d44ec82130da615cc2c7892f0a262b342a084c284270f942ef865d10e2227c422863f0c7618bc31c861312622bbc19885cf0bf606ec2f985f10c4a0a5c10981ff08b2260a55cc2ff17f916b632e87b703c616b455c891097cf16345ae4ab98d8a1edc32e8b0f108e24dc499862f0c720bac1ab8ab915020bfc4628931153a207c512891f0bbe1bea55cc7b70cba078c1d983b517ce2ac630d85d6908f1a2432a47b783c61edc5c988471562280e30e85d6908f078c3db8b9317de0ecc5f485dd07662fa45fc86c9093e13a23dbc28b05122fec4b246c583c62f5c32e88db0d8a0a2c14487b70816177430e8bf9108d1b165eb865d11b6236458781e30c5e2e4c470879514d21a2447188d511ce177c2fe86c515620ecc5e78a7f15720b6c46b88bb0df6280c2ab46c597262fbc1d986c517d217725fec3b501aa0b5a5fdc40b00692fe60708bcc97df2e4c16c8a6f179a2fbc0184b93876a2e4a5fbc35707892fd6203841c97e720445f8c5b50b512fbe20585dc97db078c44e47558eaa1c425f5c59901c20ed40368a510ba6211c27484ab00d12fa6205840d000e00d2558c1e90012186c5584be78016001c004801295071a3c5414be586922b943cc8a010ff52f8e0fb81f5045609b25efca7317be2f8602983fb09852f7e0278147017216e25eec2f304fe2a025edc27f17b30e8c53f4bd784fe0bcc3f84bd583d6175a5e9c68912c52f462878a7309892f3e0f583b305a12f3630d861d11512f2e37486ca908f211c25484e89793078c1de4bc791e6140453e4a1b875a1a44369423f834a08fc1088a1a86ef06dc0d981f286270c4c1ea83d704d6052c029437586ee0dd40294bb594462ed40a6845100a5286e0ea8a1b03790ace1e182b3052d2f1628182ca8777159434483ba97871a2436b8aaa97832efc46082e511792efe17782e711d52eee342868312052ece35986b10ada2c2a0c8c191076a03540bc4133871604ca5bbc56517352d6635a837d12f52d2e0ee81b8967f18743664837967e0dfc1c08836967f194c32782ad06ce12dc4bd86b686cf194c05b82ac86cb0d9c1b280529667193c2e883fb096a1adc58ec37306e2014a58cc565162f1ad4358837312f52c4e2118982906f014c4bd8836961f127c251897f093e129425181dd00252c36251897f8bae25fc2ec49bb8252014c0b7837104120cea3fdc5150ff626ea023c0471765008e02380229617011c5a54aed808e2c724bdc04712f51d6e023875a92e7011c4b9487b808e21ea0ecc04703b1261e02389868013011c0044007808e001a005c0470015211e02388468ad7011c2b54569808e15a21bdc04706f51ebe02387ae8a77011c29d401f808e007a215c0470855014e02380528ab3011c2ae855900a52ba617784f70cd92a1e24f82870d22271c2c4850101be038436984e308f622a454382550686050c0944ab985fe2ae2571c23305592b7e023800b15bd1ee602387b90b32165c00347b9808e16642cb8009108e1ee2568c0470ad618423f8c047039a1fc2099c2e50265112e2dd85bf089602e2099c6570cbe04cc333436b808e0daa561c38b0265227602382d50bb222742eb4aaf85de19b2548c1451171286650c80e38122038a543c691075e0cec12a86d294eb05dc5574a73808e158c2b380528f6b011c004800700161ed2537c0df05b120c60e1883094c3003c0724a578c3a1b4a45cc16d117129162fe88e0944f0b9c4694a1b8eb21d42504c3b507662b8a4ffc8d909e6236a3b0c35904c20f0a099c8130e06201c4be88090f122804340834904ee281c2ab834f10ae0ca4193843f026617f4386824303561d824fbc3a7074a2b8a4f5c0dd00d127060ee81f49367235413b88d293531114218497582e60eda45cc097024d22d602386cf113a1b2a458c8d711a622ec46a88ad85c60e2c57248a9808e001c59948a181ae139244ec1730855096612c807c91330384272407d808e01f2304c6570c1122463408b0e8e730b7c39c486790e6219a446c65d16ed206e32b881a905701dc57447398cc21ce2169c4ed05a51f4e32d8b0a8fa319644ba46a18cb61a823c3c68116190d3e340834e803b127c00e47798d0e2bb22d9c6831585136633084d88a631a04539430f85f22d62151c501162d095e1438b3e8133011c003800b00121f4203fc04704ad01f60048ad0808f011c44e407386d22a1a033c2770589019617883a305a1018e32d835700970b745304049851a1952023c8ad008e22c403e88b90d12012441586b6809322c4023807d1172012c45a85df00fe22a427c868901322264247807307e201940318067068a012445085cb168606ec571865913be25d4407889113b6078c4cf8416809301f402488b880971a2429886d50d61012624f82a30b95011e03f88a901322264458848f00e6) (ReplayFast.packedGroup 6 0x8a56ec01315b903ce00980f29313004c4c449b7802626da335c0130cd519a600986688ccf004c333466580261992609c3b91901157e345855e895f0a4c25749678cc6304a26fc28312cd026e26f809a808f08d40234c8580ee01e41e447b5876a1ed2641c48f15ed320663e82e3117531fe1db86d2945728ac611c27705c6308a63ec2dd05be23023e5c7cb174908b6500869e845708ac11682ac90f712842ad887a8abf18342af86b0952314dc548853e98f71e2c4f94adf874a0e9c56f4c798c1e07142e84c7788ee10c263ac97b0d6e1744118838298e724c44c688ca98e3250c0c488ca9807073460143b780de0eda637c14300a5308e1c5898c981324641a388e2975f1b7c5d74bcb98122f2c61146398c721b4a636c3a50da12dce0598512933b111429f44ad8d0212b2049c99d01262dca62dc68518b531ae1d986cc98d30c441ed4b8797522e1a633c68f0b221b2a632cc1516e5318e46a82ed117d07c6118822d03e131864a484fd11a1317e23f862a98bb0b844ee4147828e05241544b03851a2c0a129c2530679316e139872898b3241413988de98af01ec03b85aa84fb09f41934c55862206641ee4c5396161ada583c1870b55034e0698030824f049c2ac8b0698a3236417088ec895b0d341398326824f15644ce406b80d6049a08fc4ad0a7214dc08f842d00a52b7e0038ade989f15542614c4d86ba1a6a217c4c3099202d4289406b885e01aa625c91b06ae239260bcc171219312612a82510bb9311e06386fe988b13cc4884c4388f211f42ee4b03841206e257fcb030df92a761ab8a9c882f0a041b18416940f2bfc5034c2d975230b446a4a4d8d361a5c52685fd1212281c48c4c41905a1952609cc13166213dc48f4c3f8a1e2ee261ec07d11520b5a61dc5fd0c4d30e604b8030948b29144714c3782da13a261ac15300a5187e13f861e986708b41c24c31803e0c640f84c2f9262290446542198c5608643124c198d023062616c35711f904fe0a1813e985724641c588f6985309dc47c4b298cb22ca43334091812200c2613c2e105da22f2612c1bf0371308e48489e511c51b1614586c4984318740f085dc983f072415345838b060b2a60ec53111bd306e23b83e698330d341954c158a6e305429e4c17871623ea4d9ca37136530560b880929827231427988c2864314041904c119162237a607c655051e0a3440e4c0d926e239c47d873911a10dae140836a981723d42fe88f698132794603c8e30a662382601c2f312c12f2e299890684b7096c365437b8d1e1b641bd4bc785ea25825d4c34d0692235a1b5c36b05592d3e1728666969b242c4d0c94d12aa25444d088e48bcf179c1934aeb9216239413983288003000441949f384e60d1c194483d93e620f21dbc071076d258613f82aa92af0f9420744af895e23e416e891a895f255c4b041278b2614dc25684af00d5024e0498126939b273453ec6570cb623924e6c9550cb2239a4d0c5fd0a611db61d783b100111bc61da83b30011049e0a081268cbf257c494893509da251a32ec2730de118fe0db86548c730e8c5e5455785e20a9a20bc30716990f4e00988f90cc224d21cfc04f00a20e121cbc395072e25b21ccc269073e0f6a0fac4a1169e0f9c29e40618cb2004c26484c3014613ac4d082988027004c32f806081bb12542ba84ef09a10186432888f0c7218bc31f88f711da177c20b8155139a23ec2ab84f901ba123c1dc83a711ea17f40fa86910d1e23a44788a8f0a8a207c4108819104628944d389ab0b6a19b44f886250b4216ac16d825d047a18541cc817b07a601841a2876d064e07f413141f591ee273447d8bef14fa300c20b855701ba0e9c47a85fd11da1974587863b0c5e18e40fa8ba90da62a3c29987f50c2623c42a087e30be21084575455797de29f460188f7139a23ec20b806f11da177c32e8b0f0c5e18e44798bc7138e2ff40b388bd089613fc36f88eb178219b44048a010aae17f447a45578aae0cdc47488d3180b0a0453449cd882e29f45d889cd01ba05cc4e388f283eb105c47b8a7d17de300c47685df0cba2c3c40f8821144a269c5d488f3178e07d44e38bfd116a22f436f8bbf0df52ea62ef80dd091e0e9c5458624882f29f45f78c030cba2c3c5d4840d082e13a2601c5970b322ea24e6ca7d17862ec406e88f2882f2f342ea41f5802629f432f88f30b122f1c16540dd8cbe004c476801314fa127c009865f09f223dc24785df0b3a23ac5f78a7d0c7227341fe840d1752166406e88fb11ea17f420b866d178207d45fe44179012203c50089db066e105c46987bb87e21eb206ec40d1752166420583fd11ee177c47586890caa1eec47480dd09ca07d43368809101e0ae44ed841707e2173c0dd81cd13a6234a0fac505178103762cc866301ae05cc06e801f14ea2fec2e9828303660c640fa49cd89f223dc24785df0b3a23ac432888f1072198c6018ba902aa166427480bb01ae05b40b988bd178229d40c4866d0c26203c40888f5134e28bc2da8aef0c56189407b85ab0b52098412f85fd027615044c088fb139a25b42bb88f09807186c2ea4c01961e14145dc49d98a0a276405a84c5089e15ac5858bff83920aba5fec4e309ca103406b88a88e17061c0c4870a97df18745acc1e10bad29d636886d30d121ba23c9c76704c50e660b182fd00c2))) (q (q (ReplayFast.packedGroup 6 0x2940d0426388e211f42df4239834a08e410a81d50ed6098a5c9c3570cb61fec58fc02112052bce481853111b92b8e474853111a5039e48580e711c92a461dd8b9b029a25ea541c15b02b20b0a513c5df11b128761738668935313e44934993990e172a4c5c6030c0a1c424c2c3ad0d9d25de279866484b7096c55548b98c3a1b2a454c18f18d121ee1008326857f0e2c16e82be8feb1e244f9479197d62e4a3b6c8ef05c2236a2fbc7110e1a1bcc2fb80c9166d1cce112820c8d83073418582a68d1f25940f1896f157214ea2fbc7190dd6032423245f5847e0c9a2cac7b3101219922c9c1891185164648288f3071624522c1c57d0f2115765778c808aab00a4399453f852e264c334403585d600d41644539944a1992035c48f080227c403585a88a6f164c482447381f6221a217c20d04ad07961d981e505120b621f3c04715c50c8649b88d111ce23ec1768c46853712bc4ac88e484270ecc109428b984e289c45d41d98c6a195c49b88d1157623ea0e9c5fd103507164a988e3069a2422034c0690bed068632c829a82df23844718a9f11cd047e2878b1e82332e1c4bb8978812f07142e5409392f6014c35b82310b9501ae0c08b48806b207c512866880670c2c3f8402180661644250868f004200d403585590ab60dec1198a9109761392035c4a10caa14dc29c8c1b085e02740498bfb186d00d634784a10caa1644024828f11520fe408f40218d1e00cc01a859100422a0c633806b012e156c36086e90bae077404cc3a717d2175204bca830d1e12842c885370a721fd40b78473013101ae01a85910d1e327c01084a10342261404c855b051500d62c884a10d1e0c840e98583012e05b4206840b0a7600d4035876d150501a632085f480671284347803300d215542ca837b0a6d01a608c868f0942195401981d906f614dc29f855d0ab2027450e823300de0fe4034437b88e60f9c2e48c87192d046601981d900421284347855b06f614dc08c847307cd2076404866880d327f4034442f802206cc63b84470ba104662508539085e024c08c8c748feb128429b807100da0f9c04946c18c3a295c36583a50dd1165636b887a8b2723cc52589148863307448242d799062392148c28d173d0766250868f03b204961fc8049024a1952145c68f08e614da0ecc0330d1e047e25080490b9208cc32a8ad1023e04961478b9e80fb063c4c540338b2a164c14884770fea14ec5ac402189421a3c0108591109e2f14206840b006601ae54884311352013c45c40338b222f14205840d0a0612843478049024a2072010c28b13a21284347806b0caa00840ec83f9052201f44d4809d00650a462c985951941076625082330b9e156415081b30992025414840218d1e128432a804903b2326c1478b9f07f208cc2e485590e7a13246438020824f061c1e2406b89421a3c035867907f2195425d81f5013a2e7c0db8ab112ae1762035c4a10d1e01ac11985c90cea156436a84c90c22111c60a407d8c3631fa035c9d109421a3c02486790caa326c11986750a220a3c2ac81270d7a007c2eb806b0b2a078403e428b86021a3c25086c101e2007c4b18af3173e19d41fc828b05ad20361d98b3e8d830a2432a45cd83c62f8a16bc127039607e411785cc824f1284093428b8b2616543608c3d03be0b5c168828b10191fd62c98595001519f647b894b11c619f42a6c35719290b4e24787d50fea0b4c2d485ab13e215f42a64ca587122a2a0fbc07d04b207da515ca2b1159328e4d9881f104a1dcc3818c1106ae0a5a57ec65b15f932862078476913b078c180889d1501327e1d78a56993b186c5a3c4090ba92ace0368069051e142a52dc47908fa1752285cb470685049634981250a16296a4cec04f1565082610483408a172674285407f88ee01fc21585d699370a0432a4ab786022ada23bc5d904b21752019c40f12d600ca239c47708e61752019c40f0066176264cc46d0b7d32266438c88992f08cc2e4844700a508ce2e782330b91325613882dd15f9324e0e782ac99230e74367485190a221f44558982915300d401884e884a7094c1a0431781c222a2068c31701a101f603e8be2991f0c0433a49a98a7e26a429c49dd85ba2772646c1cb0b99322e4bd824f8396172a0fbc24f03ed322611a8386937f03644df4afd95fa1a6a13dc27b0de5321e027804d0c212d1e5a3820c9903123c5a4862a94b3032437f454d8a9e15345a446a194b21a822afc6270f3a0f220ecc6d503b2157c58e4185830a16925f2c25f0c4d2f565208a4f18452ed6527873896e3003c0088290968b0e3c4f94a6f86362f92095c00d0255005e03b801683d70ecc0f5422782ee089a08fc693023d293630e8bd493b30c2c4ec4873808e2ed21b6c28b14dd09261b682488ac31b945b885610f5d120e43984828f970b743e549bb904e2932095c9bb0255261634889849653004c5a24a9d8cfa2a72385c0131651005e00b870a83d718740f545af8bbe16ba113c06d044d182600986089037004c40d4b4f80262d3a4ecc49f13b12a1e1d68a8681cf09cc0734b6980262da2532c01314c9168e00985a298bb004c62e4baf8b1e2eba035c68f00d530661398c188b0714042c1465d8d02197206ec01301b906462c78190976b08d45da439985f20e62600c4cd18012b462298ad0849309fc12440238d1a) (ReplayFast.packedGroup 6 0x9fc05844a98952139a548c56515212a1e32d8a9c894b00845434129894604a2057c0af173d046e08d8b9e824304845cf40df81be2e7a055c0ab173d027604e8b9e812b02545cf4129894a2e7a042c085173d003e0078128801b003409440e5801a039266ec941129215d449b4cdb8e7a26ea65ec575091e2d7c2d4854519a919de5158903197a22fc2a284950ced336646e88d311b2237c46d88d71176151427d867699af1cf44664cd5929224740c488d0937726ec48c4cd39246248446188ed121e1514668c4f10ced065e0cb846e94df0e2c5374ccf92a6251448488cd123230ac537893c999b2414479891511922f5449741b9838e06e2664c1d10bad32fe55881be997b32f447f414b88a60f5c1ea814b045e014a09ec575197d04de09b813d192d33065678b4297672b3c5d94cbf804224f25e3c0b5178d260e087898294731a4451c400380060a5a63fc40b06d92b662a08ad880ff05dc03f4c7d830e16a21e6c7e1079a2f7260acc7d117a234c17488ea956f23cc63f88ee8247102c2ea411d823a2e7a039c0210cf6190c5dd81f70daa01cc6608cbf145215cc6648b3f0b1e048c60a8913125a2adc3a1867311e2231c2758189131e31c62478920982b2eec33d81f70daa28a46648b3f0b1e048c2b98cbf00e6190c3418917126233344658c7109e219d460a8aa5131d33360fb8ccb8daa1d0a664c67b177607dc36a8a2907620ebc3648cc7800e11e42ea4a298d9e284c45c83b1000d263e2d48a85148107de40a8a29129d01ce36a8073131e0e7422981f684a70d04129820c89132c5c2b5860f0911331603781930b16112a661c6531139330649e8683129528a634189408de31bc42068a2898fb304c63e88d6962f1a3458b4cbf8d1a1b5451c4b13884a2c4a65ec8bf09f6241265dc8ef092a23c2050c0a1173d218e46d88df10c6235c5ea88ba81b71b340bb89b08063036c0184bbb9776241c343893a992b325435848898d221b744444cb9995a1b32380c70106252c160c482e3160919de2ba8676996f0084431424b861a07345a181f9045e073412545938b26243a142c283050a2e7a65ac5410a5132ce31986310c0207f42f9456987760dfc1c0897b0ad102c60588cb28ad315a45cd4cb385ea0aa24d6c60f1359163e2c6858e9963146c1894caf8d121582656c47d0b352c1658283128b1f163c0034c3388f205d40034c25802225fa5fdc81f144a199a255c4ab09522e7a5f0c4d109ae15d43ff4bdf816605442624bc5881a296c5e24b3187122ada51cca390b2a259e1d883af000d165651c86cf167e0d962cc80068627123c56b41f786ca1b8c18940ad815a2e7a0cec3f90b9d051e0a3819c83e7004c2ca41bf97c601b40fb417d837e05f4612402f8506070456d81b9005e07ca273c40b0887138c2c3836d89ce110c271422992ce24d446784f51251066e0cd88cf0452127c5988928845313ac3f6856715a2073c2e7819b119e13ac4948b3106da19443f6856715a2073c1fc880107ce08a40578b4b173d2b465398be08b73162c544816782ce16e20cdc4eb18661fb44b3836d0ca2159c40083e7015e16244e384e317f610340e38bdf0b9e014426080b90b7216dc0b386df03350f9e26283e715a120062e585c9039e0fec0294567816e159c262436d8caa20041b64c33893e259a1b6c36d18651fe63fc86289867194c1418bfb09cd2b3e5678adb170f11443d64adb860a20ec1ba8bfe959f0a141418acf173d28365218668827f0f5c1ed813f186526be36e89ae937724f449988e3119a25144a984f10aea06242a2867f15b60b224acc6df1755228627b8a0c8233193c45040c3921e24644ac88eb0c9e004c44b886d1082177c01086890d22244c48e88fd122e195c08c82770bfa199c404880f1402269c1a789bb170e2a3c2a0854b0a92245461f8981118232b430a8617018532b613b86250c4e121454b80c3872e030c4b6411992b21df43c28a010572204c334895909fe2304656811911ad2f0605a850f001125664ac8bc1195b194401946c58d0e10ae010891285ab25bc18b81e312ca10ac0b982d508161b12655c4f90cc932a62f4852698cb15646324ca7805200ac37f8864992f13bc2d24b198d1a2c6264ac44f0eb5305618088f4876b0ed400343b7876e1b3423e86ce95af062427d85aa84b7162412d4223845e09b20bec22303e50596343810f02fa0e3c2c080c50fea059238bc273092a044406080a5166a1c5c3bb4a518efe1e6c1e3400b8776159411a8b9a801315942624007801600240038b9e892f125c2e187b29493112422785bc867f143c56b4339867e194419c48319492243413b88fa888713840ba847686db09fc141844317f6305218bc9650816078c558896f06da2e7c1448a5110620c5a648cb0f0989281650286669907128c1fc84c9008e1742451c021114531fe2ba802111e131de3488c9098eb127c51184c7089e15c2634c1ff064d319e6388916988f245447988c91846241261ec92f126e15144964c3783ba25fa5dbc8eb176e23ea60fc7ff125930761a4869c9837113c0294c1582ea138a104c28d04112ffe60f805297db031c33084f1171d0a460d7897e851f0a3c14841858a8e06125f5c5c50f65103e20784bf16292a060ba859b8042166a3b5c37517fe014a2dfc65117da2a0213ac2ed04ea)) (q (ReplayFast.packedGroup 6 0x11aa2cbc58909c6326422545598d22285436583af0b1d12f63658c6b0b1d11de3448be701b631ac00343658e6e02e218fc72713c90ac624a8581018a135210fc58b113104de158869a811b15d42a286571012201c4088a010df216d434d821f0119044e2cb8364811b1e8c00984ef092a135409b8c9718ae1ecc2948159011a1c3418f811288d3152c553444994e6047a1fbc013092a13cc5ce42cd859a17721cdc27917d50bc617f80d912ca0fdc205882c8493163c36841ed86c60a0412482f10736266c168800f067209440da873303d9003e007816d0019003e61c816d001d110e280840d09c50f36279890082e7274447e873d117e11240b98a5d1422240448283cd11d2078c4b78301003e32fa0b9c909121a11244e888fd02e6235422e89051726208c2da873d088622fa22ec50d13910f9e5428bec82e71cf40b943cd849a2c7a0b9c469120a22fc0b988e91396140c48084490042274448188fd049b1254668417382e6093425f89ca849b0bdc39e801f04fe0aa44b08231145a2f743f083cd049905ce0b98511144105ce4e5850307ce117409484c9015e078c17b827f05a226540b98a6088bb0bdc13f81e908b90f9e17b88ff12121434482848f0a062404275827f089212f41548961068a08c42ac856b120624341f385750b421f54500869d0bfa241a22ec2d1132a05cc072444988ba1b6c22444698a1a272a224ca0f08b90b2e22482ca88bb242448285410042240c2a2890d0d121b5435886b510e6240424a857511fe117428888bf08d2274447e4469891e06244c78c8f11d111764828021120615143b8890c88870c4c47f425b8d12158412d42fb83320bec1ed425b88ba1b5c344825b1786110c4ba89c688bb284448588fd0dae1a242b283bb001615a446a8a5307061964175814911fe24042798021120611bc2878669117e110c40388e9076e1be445080b91369110e406858f14261ed4367441380422eea1f3c827121908f624789f50c5a0bf411e8718877b0a1415641df89560ef456281df15d90c5e41b82d7838e04a215ac58f0d9d057e3af81d4812f02cc4bd85c907f60fe404b8052806711dc01981fb02be0b5c15a831715121ee43618b58862f31fc5e685d516b22fa215ac65102c7070c5a5415f973e253401981ff040207f418d868908ee25440178b4d103226ac40f877310422554472834d139a17f4010893f0cf6057c425851b138e14042d38aea82bf19ec18d88e5069a26ac0af83170569057e0af816315d50ad64d588e5069a09cc18d8855110222cc33d896d0dfa1cac3a98acb037a19bc14e82db0b7e23e459c82df18b62c8c15a8aea862f1f9c42a88811166193c33d857708d2118c22e89470be2140432385c30bde220c22083f1046629cc2614033973e0c6c344847712a200bc5a68819135620843f388e512aa25342fe8021127e19ec2098b2502c6306428d8525006611a4034402f99be1eb41fc802e806725444aa894d0bfa0c6c42a8881116623945a68b25104220641c487e713560c5c60c88f90a46149459c85f8805f19443278b4300661eb41f3801f07f602bc0ee802e88271a244aa802105ae110c4a3884b0825110e4a884770d1225544a685fd173e19443278589138e110c20685a7164a23943f88b4300661eb41f382f307f6286426080b90b712c962988727964a12b22d3c58907120c5c47c838b12361b7c6628bcd0da1104e4a889290d1225544a685fd004224fc5cf831b110219442ce848f186e104c27d87ed0d1e00cc47c88e5169a206441189ab0b6a306425685a7021e04341c58395105618543934c378b422bdc3ea88e5140230da16bc95108ee24a4344895500422e7c275850119be251c42582d695ff01a42fc86170c2a2bfa59cc5c50b8626ac1a685ef02220e5a23bc9510d1225544a685fd173e0c6c23b8b4d167230de2c18cc112352ce632785410f5a337c1fc84c512fe0774057447799460f4c47c89350d122554010893f173e193c40f8c690a82212c59c8477098a042461b80aa98d320644d58823103e2e7c65188f904ee0f4c010893f126a12543448955129a215444089511166194433d8ce1128e24a459c8477006623944e6834d0e52170c2e285ef021e04441cb857f090a18542008727884a1c9a2f7c78f135630642f7852c872f09dc37986ef0dfa0e5c634447792521c8c3bf8021127e24d424a88cf0452308c5368a4112360ff42b986df0baa186c23b819308952ce6494881f0e461dfc40c8277092a25544a68855110222cc33d84eb19be143c47289cd119e0d3439482df0e72031c5368a410e2e170c2e28b371671338641185b516be24a2651c68912aa2e7c18d896f12ca16fc651861b05b60bcc61688e5139a2d3440f8773101606ec4ab85ce801300242b280b3021225ec5688097812e02aa66fc651039a1eb45a184bf07f60ab435382350c2131fe327806f18fe27aa651c2f90b7d319628784c5183b0424055485b90b61342165c0b908da161c1654b9f8d22242a562c50915892ace36a86890d992a764a4848f12a517de33085f685a713b41694a05982a328a001c65b0005263e278898e8643004c19044a1894231924dfc657140900d632b80348a9b196c2a645838d02307215dc4f905750afe13982be89cf19842c14289851226fa090c121156506e614181b88163) (ReplayFast.packedGroup 6 0x280434a867d05262682086c67d032225440128681069a0c6c086894d05b61b7c500865b0d2a0a4c2fe869f055e1504327865105f6233c0cc811f0a1e163c36384c507b60f5c059826707090bee16d82df171a23e2086c67d0322254401282b914021a041a6865b04e60a64051810d05f61a7c2fe894c85f7150458a410d85720d3432d82730532028c4bc867d03222544010893f004a1b7c3c48a010d020bec2fe869f0a821524157864f099211c4345807108ae09241c484ad04220432345c6df15be255c610824888e31b7c30e86c30c36001c0c985bd149202e2157c6df055e197430d8ade85f7064433e894c83230ae41a6865b04e61a045008025027e06444bc89ed0026008431e8789129624ec43e85310d361f4c21f834b0d15064636f865b05b60bb434d81910b1e0e9413483db0332232a0c8c2ed0dbe150408f88ca827f009436f8a01069a196c34a829306362a7c36d82db05c20bb447b88cd0746066417d813f07ae0e641358191070a163c003824902a211c42de46db8cb60d345008a9f00260ae436d89788eab2d6412446db804224f4429887f0c0b18f45008681069a196c298869b0a96262c21f863d0f121a041a6865b04e618143aa87b28c0b1a042e286050db5046628481188f7329cc4d1465d8d9a1b2c1d2858e821b19f442a88810c7a1e24256865d03fe04344c147b58bfa24f2345c7110eaa1a2c3d946db8f1216cc2f586da8eab147456581a718310096500865b069a0c6c3aa87fb128a0d3432d8a010d021a6c01080248ecf1a3c463475f891e0fd23aaca010042196c1a6893d0ddb2a7c49d46db91060caa34bc0ad09911a2e10e8755164d19f6010867c80ff296c03f467d94021a041a6865b08ba19f434d8025953e009233ec45d1402251441f893c8cef246454f89168c7b22bc500834d0cb62a7c455462d804221d22f3cbfb0d2d121e24385770b4115c6142865489eb199422fc9bd0c59113e2e482330c210f9e2ef8caa87530c5c1bf80b509910c2605b897a85c71a3424442d384de2642163c231029a014a08ec68b023a02b40fa8b74815702ac26240c586760eac1d48006818303140608970856b1174048415d8d2201c4036859b193d03b63e0807f156502464e8861301da0244184802102ba0ad446d832f05a50ad649b865b089d057639e815d13a2184c0768091056a0c24010822f19a60b1c489891511d623041f3845e858f03b40ae89d100420ad4048861306120b1c117c949125623ec66e88d119aa08ba163c2b5012203b4010815d13a201cc309830919a60b1c0e28cd905a7007c12542c78042207c411877f0e4616d4169845f11e6311c46486610d220b8c06384f509aa2d8c163445f89da32f2169c81f0e46129c50088a31272212443a893b11e2231c60f84ed0bfa29b4171818901f61054169415d93a2184c0768091056a0c240108635092632ec22784951272244c4908941127613b4247873d118e307c1718a2b031219dc2ed845f103e208c16385b50712057222fca8719362372227c931123e24bc49b8c3d122214cc41185b506261cf446243098f822acc0bb830394b6166a17bc4eb1242231c50f891281e30c0c078423b88f21f02048c09113f1086e0c486a08123184c2eb8091109e078408940918c26048c2eb821b03ba0242116c38b1609086e281849f0c26175c52e845d0042288c263844f0ae2321c3de41c585922a1c01240ed80e6252c17b81c514d601cc4a582f7038a184c36d895311c6196c010893d08ba25142a28cd70e7a22bc429887f11ee09c416f89fb12321d7c33e835703120b2434880a7000604dc40f8819104620941c4839107261dfc3c785b50e061b4c10d85731626169440b823b0a4e03b422f87670c7a2d020e2c6130db6254c471865b004224f422e89450a8a335c39e8933137613c42ba8495111205cc0e289af11ee2fb44f387bf0bc208b217bc021127a11744a280730c26252c36d89530a8a335c18489190312179c51084eb05ee24cc2ba84950b4a1f5450087a30a4e14a42f2810b0b061a74376890885ef179c17b89f88bcf335c47b83091232184c36d895308ba2514010893d0a8a0934499849f19ae008449e845d128a01cc309894b0db6254c2a283090bce301448445e791ee246413b8c2b069222b43cc8a010f12179c34e43098612273a3afc8f712320b8c66746db8daa19d418686d515660e2433a845d0042238c52e83010c93335c49e8945126623dc5da8bec8743237445d88d317da293c4c641478742051a1aec9130a8a2472187c35d1612192215ac61312dd087e391885a81b3036410f8ac7061e161c00342af8dbe2eac15a42538d22094a154c2ab039e25cc26382a907f20a12155c2ab0db60aba3a9c6570cb2247432388d6885715d42154737892a07ca399c57f0b021bf2395c28f14d11c9e2ee82d90c360ed236dcc830509191e36d837f8ad60dfc32346db862e1b6c1c0c97b016e0e0426485c707f20ef236dc5c90db602dc1fd89ad00a51b6e18b84c907f60fe458582850e09191e2b7856b12f6073c32382ad050a1ae61fc85d08c8f15ac0e7856f12f613042e845f985020c5c42345ef8a8a3132240c5770a8612042d045bf8d220d0a2dcc97b0d71169e3488c0e845f123c4c7417d845e0ddc0ee817c83bf0a240ef446b890a185420084250afe))))) (q (q (q (ReplayFast.packedGroup 6 0x9c014802d0042117443a8879092a016427684d30f861f1c4ed873f01021cf44e8886110be21b41748ac8828f1f542d0407594d601d452e888481db2b6404f407593a2117403a8865004221d433f89ef10c209c434a89f905b600ac014886d05920d5c2a6881f0006028c3bf81bb057e172c0b98a390ce2321c63a4081804e00b443f848f0f76106203dc027005213f40c48a310cd101e627c83e7137221da03bc27f004e00a40e68c03010221bc051885f09fe03e203ac02108ba21d42a2887880b315d422e887880af09e413d4055996e237a020c5d5047603b201fc11317f900f603a88b300ee01ec451845d114e00f445b86d50e8619d44438301111e0a7c44f8399092a263a01ec147112e01d4459845d114e228c33f8545007a01d445982db061a222c29c8b89059100f645788a300ea22cc22e88a70a8a00f40a3889700ea22cc22e88a711461cf44fc8887113e09344b7888e807b01d4459845d114e01e402c805700aa010401e807b007e184c42885fd0c521ff42da8c5709d619e20a3c07513a222ca03ac2fb115e01d40e881df111e051c00981e103ba2d0c445865904e2226c2ef8667100e25f416280bb05a213ac15784f909e6229c44f8aed09c90b46457889b0bbe051c17d8b4311161964333880f13b60b4459642fb915e0e1417d888b0cb217ec457814700f201ec22f866685f717ec17d8897060a0c241ee889b039a0d2c155430985f6225c18281cd0cae0aac18488b687bb22bc03c807b070a13d217dc07503a2077c4478147002601e403b82fb11260e2c5288a4a85f72e1c14081cd0102221c2fd88af00f201ec1b580b712f622dc32b889b09fe177c27a407585f62c3c44f83eb114e01d44438509088612a41ee88090012330445b888b0c7a1cac44943dd85f60fac4538075110e2c3c221889b028e198c0048cc1139a0f743334075913613fc22182fb113e0fac453814700ea01dc22c84ff01e63304445444385f6227c1f588a71136051c44b8443110e13fc23883dd0df511c60a3807500ee11664088a2f033e03ea221c2fb07d6229c44f850903be223c58784430716224c2c48691193e2ff2221c1df111e051c009807900ee0f1c3cd877f138e02ec62e82c3111609bc0e4443f8dbe165a17dc2fb099a2c3217dc89b09e6051c03a807b087e0bea004c50f001110fe32b8659116e222c0e683bd016e25ec5a143eb83be223c03b807b087e0e641f586350cae19644c788b71116221c18b81cd016a0ef221fc89b09f2051c03a8077113e110c32b8659161e22dc44581cd06fe300444383bd014602dc07e897b0e7622bc2e889db0bbe10fa1dec37f09920fec1fc8b0b0779110e44d84f9028e01d403d82fb8cd2203c4ed85d907fa0bea1f5c4ef0732116217dc3dd08390b461f885c885132c741dd41df828e01e403b8bd71116196417d889703be19a44088813145e1c0c64283c7068e0e24449828703c601d403b82d105b20bfc1f541df8886077c23882ff051212ac2c48ac488e3229c23882fb112e2f5c4458659028e19a422c881307321c0c44f8c850a720d1c45b8893050e1a343ca4459828e01dc03d8bf30cd10bee22c8bd71116051c44d896507fa0bec1c288ae88b30be4221c557113d0fae05d847285f30be416a43dd8bbe22ba1eac1cd178d0e662ba88a284cf161c22141df910e13fc44d41c985ae07220a3c1df114e11c40a3889705ca223c175888b03be229c009807700f6228c133889f0aea16a43eb872307d62e3a133c147112e0bac44582e5111e0bbc5e48886828f099c45b86d9028d0a9e0e6855084cf195c0ef88a7115e01e402c805700aa010401e807b007e11c444d85df09ea17f4428414785b6051c1338a0b1115099e0ef88a704ce22ba0a3c1df114e22bc0a383791116099e32c82e1111e0e641c2847100ee01ec13385a8828f19440a3826b0ad61ad20a3c2db028e223c170888b06f2073415386511765051e0ef82db08b2221c176888b06f209fc1ea814707b911660ef83a30d12041436688a908fa32b412c8458873315cc08241df83be0e6444782e5112e22bc44d85df00f201ec65788b70cae13d42fe88aa87330e6444382ed05de222c5ed88968733077c102888b05d6196444b8199115e0e14332880f134e2c6c30986df07460e6412443858bbe226a102c27f040a0b5e16b8080840b09fc0e4c0b5010207245e841df85b6158c44b82ef05ca0bac443888f111609fc0ef889f070a02040e081c90409158e27582db0aae227c44d82af09fe221c06c888f05c2222c1a58bb90ace158c3b5455789e6226a2a8c27f06f2155a032c27f00c914e61ab8c848a631b5464a451d87ca1caa256c0b706fe16e21a5c4ff069511c627c889a887f0fc4596438589ee0d2e05a888685f701d403d841d13722622157c4f3161d099e29c87d684830a1456d420582522f42086c2b90cb609cc5008025021a099c15789ed0d020d3434d834b0c7a14c421f8979043a01143f580130b3a1544102887f0c0a182a102c65b14021a041a6810d0d360ae413382af069618f413989ed0a6210fc4bc821d0e2a1d8c3c48a9f05f61a041a6827306523064120820485f71a04500810d0a620ae40128267055e25e410e865b069a1a6c1a5827313da10fc31e87150b3a15443ab80130a3a2c9c3d942af8cb60d34175867684cf) (q (ReplayFast.packedGroup 6 0xff451286590c1a238c27a87af039d13d64bd8635094a15d4317817b0e4613441fe8a250cb2238c2b786890d6a1b640e7ca270cc619b44b2829a82f705ec3a981cf062b25ec2b7837d0d49073e252817b0ea6073c3eb865911b219644718b5f0a8204020e7c37f06f2073c35b84f50ca20fec56d417b862a05ec269cb0b07f6183427a417b82f610e425285470cb2238c46c84a50aea196422a842511c111563eb82bb0302177c41a87f7077a0fac2f288e0862b12940bd8547087215042ba8659062a17ec0e7883511c2238c21288d9077b1fdc3eb85df057614d44f843158d121ada0e7c97b062e02dc269417b8fae1f3425285750cb2108431a86310a5216942d0810b02f6062423f81cf11760dfc18a8b0b0d121adc4bd80b702a50c561fd860d08a9073e2ba87cd0c6a18c4294810b0cb21f5c2d2817b039e238c18a88d8839f0dfc18b83a9016a0fec1de8b0b039e30d215bca6309f20ada29cc7cd0f3606243bc83c507920e3c1cc453583020e62277c1ff04020302252c0210949135e62983fb09e9129626b84a50cb2237427784f5862e0dfc26480b7100113be32c88dd09ae2004252865911ba0fec58581cd06cd135e2528659004223741c0c37f062e0e02269c3670b8e1322252c65700422502245c9370a0225221b3c367016e0ef21d5c287000e0eac28544838092048223ecc270a7d11de4a389350aea008449f43098a5e14ac184854700f1049e1aa812688e708ec02c4057831a0162011c02300ad00f601e8ba688e300f4435445f804600f439940c1804600f4060423d804600f411e4397804600f41cb4459807a008c57f4443807a008c589442b807a008c373441b804600f42fb406b807a008c0354419804600f42ae4405807a15521f5c023007a32021eec03d0e1d0e66011803d16910d8601e8360870b008c01e8882826700f40994383807a2b0a1a5c023007a14d2184c02315950bee011848285a300f40118b40859300f444842af804620aa13dc02308090016011800484f3008c37a426780461bba132c0230de508ee01186ea83a7008c01e896c8383008c01e86fc831b00f4011871881f3008c01e871281e700f437b407b807a1c52022c03d008901e601e871080b700f44c04059807a1c32016c023007a25a2015c91508562442014cc291215009e36f85890b75008e4378059110200ac44286570026009c014802d10fe01e42ef887900f621c427989771012203c403881114020ae44ed86f9145e106c20e84d707e2122c32184930c96125443a80f30a1e217c01187ad10c1008e01e802b110a01644408023004e016c01488290fa60bb454a818d01f503ce02c88810056221432b8079189e21e203dc87f00b2220401588850cae21bc03c887900ea1404011886d0dbe271c2c48cc5179a1b441d2800680eb127c133402b90fe00ac43c8059110201d4437802310da01e432c886106fe040203ac02310da1b6403a40778bbe27d203ac02310da18343d7860f0ad629e2015c023195e21b2011c0230f0a204c079402380b22204011886505ca01d442f802b00f621e403b8885002600a4653826510c221a41b783ba81e70164440802310ca0b9403a885f01e600ae03b888500ea217c02c88810046219417280130056009c01486370cb20b14430878303360c5c0e68a2f01f2028c1de407780b22204011886505ca01d442f807700b22204014802d09262c3c27b888c80ef0164440802310ca0b9403a885f0cae01dc3c2881301e719a427f886e80ef0164440802310ca0b94009802b00520b14132826f14d221a203ac0591102008c43282e5002600ac014807500ee2184010887501e6221432b81c110f2072461f826f050215041628a0710d1070605a830b038221c428282a8838301644408029005a13bc24a888c81e7008443a807710c201d402c8881004621941728013005600a40168bc113b221e443884ef01ba1f1c3a4878510220b1431b866880ef21fc02c88810026008c43282e5194e1e144098659169e177c437407580b22204011886505ca004c014802d0926194c58782d710c2329c3c1874901e6135a011c0591102008c329807505d60bbc43082d710bd01d6011805911022c3c079807510f2008c09481e900b22204587864f092600a4016888d110a01dc36b847710be203430d8ab9000d01de011849300b22204587801309ee2c4437c82ef00ed01d602c888100462c3c0098027005213bc03a87c70e7e070442f82ef1591070602c888100462c3c00984ef00ea1d2440889df10c2194c16b402380b2220413c885f00460b6c175886103c609fc5e389d515722f3c0e08007193a034a011c27910be074c438823b077201644408013004621e42778a0d00e9008e0108875092a01644408029005a008c44280f31119008e28786d7001615941dd8bc109862f7c011838284f3008443a81d310e2125411d80591102004c17784f7141a2c420e9c23b00b222040e9887904f2217c177807a84f3141456381eb007d08ee02c88810cae19644428bd310c1074e010887500b222042c484a5138e2b1c4348bf910de217c3438b5d09fe0bbc43e88850692074c43f40f389e621ba03bc0591102201c39a80f300ee21820c6c6f7031901e602c88810bbe01e20efc50901032fbc01f405980b221ba03ac029171e18b202cc07510e2) (ReplayFast.packedGroup 6 0x7f4100819a86d7007407c8032865b191c0df40f9837e191c07c42f387f20a3a07cc1bf04822d4439e8a5d142218d4317863100421a2436a87710cea323c24484eb056a0b6c0b983b7060e0c2c19685fb12f60d2c0968155043e06e432a8b7112fe02140e880f90a6e164449c8ccd0efa14943fa40f98c6a13ac18583470c6e18bc31882f308c62adc1c587cb0582097c3be80f90f121d1c194852502290d2e2cd88b9000d0cb6358856b09763232179c63509d60c2c1a382f3065a20e447a88bd11e223b40c484250846123c1cc82aa865b0d1c1c5832d13ae2ad41e1824318ce20cc463826108850cb627586370c6a18cc318879b0f321e5c3cf84a70efe1e242da800118e60ca417b851f06950c2e43188d2860f238c615864885e713ac31a862f054620e447a88bd11de23c40c48425084614e41cc8723055623b420884d085571fe42d442a389d618d43178a4b10c60e2c3c187cb145e1d242da826104be0004617844305ed09065a8873d14ba284431b86350c5e230448a89110056243c27d821f0d121b544238675191e12245b882db11d625fc0638805148108ae26584c70ad631e409441f18252127c0f48b0c83b7102c452410b816a0c2c08541bf837e076453e801d0f5a0fe40ed821f03b206fc00e803303e1087e0dc812883e315c453e41db94fa1eb41fc8285093e00cc32a41d9814206fc4e8845d0e7a196c45d88d711be008446e854503b2236c27881ce83b3196c471873d0a06010c46c8503093e196c46f802111ba151445d88d706261f7c5e2870306da3044205872a839f1cf445d81890c6a18bc46d8cb7049a1694469821f0fad06fe00e8955014206ae00e895511ce06fc53d867905b61cf44a9891d003a255402188fb0c6a008422e894119aa253c2138423039e24dc24f8bc506da102c2d3890d068e06ac4eb41cf899a08ba0dfc73d0c6a1434281893712a606fc01089d1045d06fe39e801f060225bc0f1896508f626bc0df41b983ba3092050c1cd13960c343d684bf0555007632b801d125602842ef8952835723ec48e890d0716216431b862f0c621e6c3cc877f0f1220c4193832903fa06ac1c240a1803a195c4958663139a12940dc80a116862b3c0ed89528143007433189cd016a028416d810b839a0aaa050c1b9094a145400e865703e2337449b8663139a02d4495894909f2108431a862f0c6219b440488070f461be45c780dd03b202ec1fe8753114a0c1c142883b09be073c09480a10992042c65a41f18cc6273405a849f0a0a0c2c15441d98cc6007432b81b91292129449584f90cda203c4ed89cd016a14544a98a9d03b215cc2ba8cdd161e2b8428283f115a9076600e86570372252425281d911f624ac27c866d100e20442da86f912fa203c4d388590cc6273431b862f056e0aec55f85410a8e0604600893701ba01ac23083eb048a179421541d9803a195c49581b90cc6273425281d912a60f540edc91d129213e44688cd505de19b440885b50626146415d41d98cc62f6c4e641cf87f60fe41ba8053050a324a0e4c3b3076906e62ce801d0cae24ac33189cd0c5e07340e783fb07f20904142891d0392234400f84ff05de19b440488070f1225f437c81d9161e122c2b38ad10372300c1b5822b0e3a20c20dcc20f003a195c33189cd048224740e68859094a18dc31880af0346076c47d81dd03722c0c0fd890d129e0e2c2138423070a0cb20ecc01d0cae198c4e68241123a2344177801f039a0a8c05180b7015e014c0d181d903b7187c17981db03e10766266801d0cae24ac46884ff10b2129431b86350c5e23ec0ec80c70a4a2cdc1ff808f04ca117a151c1cd18060dac47d8c231219073e331801d0f5a27320cdc3fb07f2014c042812d08e50076323801d0cb2237c1dd8659039e22ec00e88df11b220d40cd84a50c5e0d1422a85fb12f61ab4353812d06fa053447088e311ae0a8c21284230bbe0bbc46d866d101e201c40989a70df21c0c1588399105d073e32c801d11be159428783bb039e115632c801d16ee237a16ac3fb0b91073e4bd860d0d5a065a0cdc01d0cb205ec46c88df09e613fc5878009117505ee275866306fe0c5c5dc819a803b1964331859d003a13e432f880313b2236200ec1cf0cb205ec252864711b620d446c801d08aa118c28c85790202235c47185df091e238421182d5102211e42da85e50b56061c27a42d585aa19b223cc48f101e20444d385b5160e106222ac6590c8e238432c84a502f6191c46c801d11b6040446b88e305aa177c21184250cda0adc512854708a90b5633182db05aa0a6a00ec1cf0cb205ec252864711b620d433185fb12f61aac09688e111c6109421185df09ea1b6446b83bd144a19b416d82ef053622ec52a801d141211e456344f58bbe20d433185730a3215e436c88d707321c042d788bb158e0a6a0e7c65902f6129432386370c6223842128423039e17ec4bd856f11c62c5c46a88d909ea15cc29286890d961b3c35a861307120d1403b832913561fca27ac65911c6177c2b7812d11b620d434486b5029a0df464888d70a0a0ef445d8a25155d073e0e786890d65073e2e487a107f61aa43ad417b8c8e12942ba817b0e46289427a86590202073c47141018d121b6408086b30ada1eba0e7c6350c5e13441fe8659039d13d631a84a50aea18bc0bd872309a2))) (q (q (ReplayFast.packedGroup 6 0x1b42cd41018d120402017c2910b95007600e868903662734017801c836f07fc0fe84428367007434481d8835727ac427419b8f620162080c6d9020106560c3818108310406080897b0ade148207cc49f160102f60e88a4a816b02d44b182f509be04a200ec0bd0142007205ec01d01f202f422e81859292196c46f40bd81f202f401089410cb623720a9c9570465053e038806d194102f607c801d017a05cc39e81ab029e196c2a288bb02a6140c5358a7b11a623645d4822d11ad054e46d84f1039e274446b40bd81f2007439e80bd0e4610840a981ab0cb6236c45d8bed11a6330c3bd40bd81f2007421087d7017a054c0d5814f0cb6151446c8b5f11b502f607c801d017a1e6c0f181ab0e7a196c4e888b0817b03e400e818502e6175c309881f0fee1f9405e86330c6206ac0a7865b0a8a20d44708a450b061a742118cb30be630ec1a881ff07b9061607c801d08420c6c0a9873d0bae184c40f87f70fae02f431881ab029e196c2a28835117632dc4708a4511b61a742788185084630ec10b81cf06c1054e24f850303b6303a0a7c9530cb6238a09ec13d126505064628911143e247a07cc2a1003a1cf40a0814f07f6007404980f90dc6148207cc01d14ba03e40a783f9023a0fec049812d003a049432a8021142225fc0e881b7015a131429885fb056a18d40b984eb06160c1c60a80bd0c5e1b5435a83b706960d140aa815308c600ac55b838b14961f2c3c0878304be09844d38a2f031a1894000843700b1054e27580bd0c6a33340ca819b1182244c48788eb13ea054c5f6419b982a02f4151883911ea22f44788189084610941cc855e832b305448882a311dd053e00e85c90466173c306856b05aa132416386d50d69007600e85cf05aa053a0a9c9a70f85053e0df89cd003a08cc2b585c912f6108432a84c9029e07d405981db1522144a00ec1bf139a0fec1fc811d003a130425c80930caa01340a680ad0d6a06cc136411d83e2310200ec2a1003a23e40ca81bf12520fe40a9891b11ca02f432a8125098a242c1c5811d036e06cc2eb8ab10bb225fc2e58613081e14144a885fb128e233c4fa879d15e1047600e88f902a6246c0df812512160e2c47283470caa12bc1fd89cd012601341fc8855084218dc319862f0c62027429e893f054a172c4a6811d0bf6108c0cd81d6854b007447c81531236242c1c581bf11ca0d1c25783fb139a024c02683f910aa18dc31786310376253408e842303360c9c3c587890ee61dfc3cc829513ba292c1e280eb03a2233c282897e832b06fc0a089cc82a706fc4e6842102a6127c32a81db03ea0fec3d78141032907d62e482330b9e25ec2b581b30d2d054e00e81bf02a607d41fc821f188107d60fa801d037e054c4e682330ad607c426441f5803a06fc0a989cd03ea0fe425c8c4082a727340a981f507f60fe425c84c112fe024c31f80ac83eb1724119897b0ad60df40cac6d90d69054e10f88f911ca273432a819502a606dc4bf419587f22dc42e484c90d5612220a9c655013a0a9426483fb0f5e0a940fa86b712f606540a942a58ade25ec08041f58ac211dc49a86350c5e233c3ee82df018e29043e387850dfe07444bf41bf81f200744aa81bf0bf633040fa86550543127c10f41f5803a246c21086350c5e194c1408285121622941fc840b07fa08cc2e7893505420a9415484c909d61504539847709a22a6c2c141bf8b9617240e383f9025215c20a0c56f191615aa07cc37f0702135a05ec1bf01f20cb40fa860f06d61a8c05e81410b8e09b60ee80110372175c24f8c41093e1b6430e826d18620886282803e828302f408dc1c30b9d02f60df81f506d61ab44bd856f003a03e4307842102521b5c05e890b0236094c14788a507f2042426480b314ed02f600e80f906d606fc36c891b12a20cb4472862f068e02f430986210bae07444b788f907161f2a05ec01d01f20cb4472836b037e1b6448d834703ea2534010893f0846109409486a312f6254409685fb10aa02f41c5838f071a23e41cc8443196607f432a87e9044220b40dd819c817b007407c832d11ca0dac0df86d912360d1c0fa894d0bf618dc3198631017a17cc3b28326817b007407c81bf03ea2534010893f08460dac36c891b12f6047419688e510aa18c40fe8201017a0e1463d411b825205042c2811a823b25342b783df084e047449f40bd837e07d44bd812d003a03e442a8079129a08040ff831b02520dac351856f0c1e108431b86350336099425084c9127e028c0598443070a1c7c05e88ce86d707d40df897b0ade007407c894d0c1e18342fd832d11ca21544c38b17127e242c213842306d60fe42e3836d06ea04a40cd8b17121618dc319862f0c621a2435a8c41068a1ebc47c84af12360e2c0ebc3270f161e343bf87e71496075c2f9437583ba1a2435a87af0372175c24f861d098a31045d0850518610db62b7814d14f10dae00e80f9037e07d44bd856f06d6053401986b486d707d40df897b0ade173c26482d5838604a20fac1bf03ea08c6127856a83eb06fc0fa868d0d6e0b5458e41f5837e007407c894d06d61adc1a285cb0b920fec04987af046204b40a181f5127e0db45bb894686db108c2128427003a03e448d83f912160cb447288550c6e18c44a881c30252310447c84af0716066c19387890f320f0c56983988337) (ReplayFast.packedGroup 6 0x8403f893f0cae2804376429f895613a2148ca4301b9060e4af8669103620241a28a0106761f220b3c1c3138103060ba816681170084045850111de143c45e88ed11ea23c4275804111f2004c47b85df018223ec32b85fd0cca20244038a010df22a7c15881830d222edc6608ae28507119c0e2c61703a5060e02088f911f6195c2ef84eb0cca20245008a9f101e269c01088f10b46152c2a486831072060c0e286df0b6223ac5df8bb70da6182464f83b100b6001c22b839903a6185c61d41838bfa010447c85df1072184c30d861d0c4a30ec0038485175e0e6447540c191da00840458501197623bc28788f516ee0eec2b285fb068a32bc36b8689008223e42ef88bd004223c42758013107223ac5df8ae91012203c40388130f12269c37c8703056220bc12f80c10c4a2bbc23f8485073204b40c1803b078a16f41c4827d967e163a060c6d70d1200844788683008223e400988390c26119c4d886cd0ab215cc1c488e909aa2bec277827d0181022e47688f5004223c402088f9107223cc04588bd0a2623dc2ef848f019a23ec344829111d62efc0c486fb101e204440989a70b6a1c0c56b82bb0a8e150c2b985770af210641cc82828523010447c802111e203345d888fa819b15145b4408b91ea13ac28280e9156e008465d88ef11e623b4478804111f2004c1488809101e201c40887a3134e1be42da8b8f01ba0ff420088f7157e1a0c02088f91072177c247813905760564066808b0a5e10844b588a50109033606684050e62185c10c805a811b20243d18a010d0615145478ca901190a4602088f911e623b408588d30cb20f9c47b4283994a0f1a10dc6570a8a29920f7c2f305a5071632e8559176d010647b88ed043623ec36a873d043623ec5a880a1182a234c141821f08ba2adc45e88f311de13c424788eb031216a43ef87030faa1f8c3d188390cea00844788cbb11ea01cc15a884700821a2430d8489069623a45b88155068e2bc41c6877912fe0f240f782610b96110c2fd81c50a5d086e47680a111a61174479848f0e7a22f422e88f3050623bc278802113a223c460588eb0a8a086a141c45d11e61cf445e802113a223c447688eb09f623dc0c4848f14ba23ec60585450d42140c4e588d2812f025c262426d92aa23ec50e88d08497207c40c89ab0f1e14a4293810f0222007421384250c9a17141cb423b87f60ea2117ccb9153108b64098703100e25f41c98a830789085e1e1815b0791009e2848199004d0846172865904e2202415c829910261c0c403897d1706317455a8079010e2bd2107c575192d0826328865c83fb09c459b41f9844607e20fac66117c107ae0f581128357184c66486fe8123274422e81ab0f5a0dec2e489c512a6024464381f483570fe40d5873d03f906ae4fc830d035507f6010807f126e12544e8845d12fe083c4a941ab8e7a274422e8953004201fc10483f907f607f464385cb0356140c49b897f092a083e0f1822e8357070c33c867303de25fc2eb85d90d7a06ac29d41fd83fa014c2fd824e8413113c4e2804f03fb0ad44a989d106f607d60fa845d129224ac247802100fe1cf400f88d119aa13ec0fe8cdd126e0aac24a825d146a08ba0fec12908ba00840ed829f0a0631d45958095109e1aec32a41f588ba00840dc873d0a060cd463a41d7850628f204fc9d1013d07161928068827b04f44a2416b8286003a04fc0a10042057c55b81d7056a01fc33f802b0d2a336c02a85fd0cb60d5c0e2881f10421dcc3bf87e705ba018c04f827113da07d40b585f100d208fc2e185c504220b140de808704761d420b5c1bb03ae008415a807f00561a542128519084e05ac2e285cf0b96321c2288053041e06f43a8823b010e0b420fac0210d2a336c015807f0cfe01540e2881f0ee6196c0af8ab704e20b744f688250e0620843f3835703ae17f415a863b0cc217c44978425084615e439e88c503122a540ecc3990791057e1808a4d00861734288801e800b00140af41d7928624c4095c575004201fa07dc56d0ad6156c3468b1d02560822078c495167a1eca076ca9707b901fe03f80ed0dba244a076c0ed11ba0cbc00f83b9049503b603980ed0e7a231a076c0f111e201fc36a8941127a117449c80e901da24b460f866109e2071422e8939031209c416e807f0daa25041ab865b103e209425387730efe1c0c07d804b058a0f2401b81bb03a22e12076c45d127201fc36a894101e223c416e893d093e140c07685b5039e207c3b9809f014613142a083131241073e22e81c481db0b741ab865b10461ddc076869a81e303c41fc882d113903c603f845d12721b544a085c90b9e03c42fd81bb118e0cdc1748189103e20943b9870312f22fdc598817280ff1d0c49e893b00fe1a244a085fd0bb61a44283891308ba24e44638c8f11e222b43cc8a01145a2bca03fc74300fe1b3c50981c911e228a40b9867505b619cc1c4845d1272231c0e785031259073e2838913031209dc4c6877f0f3628b44eb88dc80ff01fc64788f10ce6117449c850712261a242ed86c31282175426e892d0e8628ac463407f856a24f464788f10ce613ac33a82db00fe15cc49d845d1272141c48988490d9a1654656892d0e8605543ff88c7031228b446e892105ee1f5c3ec84a70e46269c4f080fb09b210542008418837f0a045b241b380e2)) (q (ReplayFast.packedGroup 6 0xec49c85fd02ae206a05ac03b127201fc49f8cc111ba04044a080d902ee02d44db8809101e04344d389031276176c1ce86d3127a184c2fe82aa82ef330446e8101128201fc01d893f01b206342cc895f136e20240868903127a176c500817702e201b432c893b153e0d1410f8339027e049455685c8831b06340cdcbef0225063601d830283071a2436c8bad0d9e0e9c509800682eb13e424783e70b5e20441e086ae827f240c2ed8048822b04fc489807f127e00ec24f895f022a250406c89b7101228040fb8175066e237432b8699068a075c0e384b90b9d05d649d81150f6a250209fc07f127e00ec24f895f022a250406c89b710121f8c500865703ee2c3c49d8939109205d42bd857d027e240c49e878705920d3c29985fd031a185c0ff819a827f24ec3278653093e04544a081f702ea04fc03f893f0076257c06c89b7102228bc4048a010cae2c3c49c839d03da06fc20b836311e206c446382ad014624f45ca859f0a6504fe2b9807f127e00ec4af80d9136e20243f18a010cae24e442488dd027e2a34481839d0da6184c49e85330bfa1f4c0c181fb033505d61dc807f127e00ec24f895f022a250406c89b7100e1be40fb8b0f092624ec0d189390026212426a817511ba076403288f083b326dc40386f90026135432b8a2514e220442da897d10120ae450084e7157603241388729092e0c3c133841b0e9a10ea0bac0bb093e194c51d82d7183d045608a891302ea12dc25884b5045505d636c864f0b590456186807f127e0224481864f0ca603ec0ba81d90d6e0d1449e8b33058e06ec0d881af0fa223c41d6811483b324f440789a70bf6064603f893f007624e449080770c260af207dc56f01f505d618d803b127201fc49f893d02d70f9c49041058286003205ac03b05610196032857303d624b403f893f0076257c0828941016a240c14380d9136e201c37c801302d602ec26a849314d105ae05a8903075a0a1c4e140b580fe24fc01d806503d6257c082894101b226dc4098703101224e401288dd17b6244c0b583890d8e2b9405a88c682d700ec082894100fe24fc03281eb12be03644db8809004a05aa09acc431501041603281eb020a244c0f1803b0db20e8c344822f02ea27a2082c065007607ac0d9810503c60644481828705b205d46198bcd0bb9041603286c912dd01960f1893d026a240c03f893f03b2244c08280651282273446e80d9021a202416841d9826a240c0c8c96f0112237430d81c917b904d601d893900fe24fc00988490d22327c14383ad130a286c30d8007127a05543c8892d12be078c1ec82d905b602ec0b680d50dc2231c1a283cf12261ba40c4836f163a0c2c46e877b086a19a424988071022204c37c8a2f0e0611944f081d8822b04d416c403b927a0a8c46e8191122601fc01d8941127e196410289210bbe199c4048a01150e24ea01dc2a311ba04540c889130aca2ddc34483bb0dae0224481828906e611342db85bd0a1e00ea151c93d0ad2250403f893f1242177c151828192060a042ed8a690f2a087a0bdc92100fe24fc2ef866d0cce195c0bd8940854706441518912822b04542c7431b80fe24fc32c830d862e23720b5cbdd11b9031614380c502d60d0a08ac11516b108160c8891300fe24fc175820511b90c2e03f893f0cae19644a082e78bf223720c8c2e7022a0642173c6df127a064403f893f05ce237430d861d05fa001c33d86890bb624ec0c98941069a17f406c881b09d6112a182c129009e0fec264843d15ce025419e419b8be601a42e1843908c6066c214419183221b7c3aa419180fe24fc17388dd03220b841d188f083230e2417388dd07460e7451b8903195e23c403f893f05ce2374009894103221df44ae42e785ce24f217ec6df12b22ebc17e865c85cf0b9c49d85fd102a01fc49f80d90cae0b1c333880914021a641a2830513c6082636f8651041225645d782fd8c36001a173c9410dca158432881cd06f212b45b3420580fe24fc17282ef040a23c206cc07f01b224fc17e88f105ce0c0608588c685fb2f5c06cc07f127e237417582e101b2237403f893911e2244c49f865712422e64481810d10120f9c49e40d980fe24fc17688c705c223c4175891305b603640868b9712050366404807f127e195c06c892d00fe24fc490893d05ef177c4bb40d98a1e127c06c42f38b1e1ba216acb7f038104d6346833b06860dcc00740f38d1a1b5c09a855881130b54404810d128202241c4838b0d1223c407986d7097a04d636781158c3a163a079c273068e24f41dc8089058e0e2403f893f05d6196416a880905720a6440885b5021a24e409a83bf04c204542b98a750c260ac4638807f127e03cc59442b1927201fc49f815789f22482079c8490b56040c09d80f30f9e154a08ac3bf022904d616a893901120e2c478807f127e0bac1a388130e060ac208ac93900fe24fc15d892081130c6c209834700fe24fc17582d510261c0c1e2865904e6202415c8299026a2e0c4e98789064e27cc0d38157011204545c0874485ab24f403f893f05d61964168c2b50ccd0b1e03f893f056b177c49042b1879206243b342ab80ee248213cc2790e9d0aa61ee862a854b201c37c880f134e004c23382fd08b62ca2151c02100fe24fc32b8849026623c415188090cce0bac17788dd040b081446342a38692) (ReplayFast.packedGroup 6 0xeb41438691004202840da809f05b1028619d81050685027e5e6806d8d2201bc036809f02da03841d5801113f9027e1d682870d220b6404f8a1b044e05c40da85be813f0a1c1d682d90ba62592048c02103ed01ce00c8a1505e61b4a021c0190ea6246a020c12515c100b63278501138e2c5426180e30596030200cc9d10032243c00c89190086123c06789110e7a2304278815f0082031c0508c150cc2117401588d7016a05cc010803702ba00b45c786890f7e1f0c3e38723076e0ae44d387850fae0d2c37f80fd01b6150430986b50d620d142fd862904720904405402d8086033c00c891109da2464247845d0056028446b80b502e602441ae8af680331cf400c80430142033c05a817302be11740108307006e03441a38041071601cc4628ab503121e7c03285b5027e247c658814080331cf405a817302be01041c580d105ba00b43bf866110ae07440108037092a1ce4021812b068e1dcc00c87230142033c22e83071196027c048877109d6267c0fa402d8086028406780b502e6057c22e8021060e00dc02080d105ba0d1c1c589b300e61e2c3cd87cd103e0c9c5788ad3024e275c1e1826104be04dc04886d50d120edc0b0834b0256125406d86130e86319c419802d0886080413d8543022e0e64201872482c3033c66588c4826f196c3fd40d182be010405080d10e7a304a068c15f008202d40b9838b0142033c46d80b502be26cc02180210e7a0e82067c0a1016a057c4d9804308ba05cc28180cf0d8a235c52e80d101223054616802106ba2bf400180a30376264c63a40cf82c213340108037019e297404840cf816a05cc343815f00820b741a3838b014226cc021865b021a151453781370efa1e642a68003063e335c0c08761034e08fc0de82bf0ea21cbc067416181422364471815f008202d40b9838b0086297406880911176008401b8c2d0a8a2c120aec0b502e6008401b86d515f2024208bc385022d04fe09f815d118904fe276813e82bb13ec48f4157804200da09fc4f11185048e0c38534822f0c242a1852a822b17cc0db85f0813f09dc34383490bfa1514125869c8087027c08a80e908ba245405a817314ba024434083490a0627e402189cb05b601042c88c5911be0614086877d0f32275c0108945039e207c40c8a050ee626ac14c832701d608fc15f409f88ba24bc08a80e9122a213405a8173004200dc34384951286027c36a877102be28b427580410b22311c62c88df199a031c330877d0f060d1c0b2857f0f121d2419383290402044449183ff072d027e22e8091013e250c4978021006e125408a80e9016a25142fe815f188e33343be84eb1402272c218411588ba1cf446440d992222fb446040b58142274406c849f0d22012405a40fd8b421694247859281b306e410f80b5816a1cf4348872b024a32742e4844f12ce114c6448304816b1b5417140b18a16003c0268143085d006e50087a30a8a2a3c31a801d0a4d006600c801b0529022632c866880ff05cc48540658716275c55189f28077185c5f2403780fe24fc49e82b501fa2504091897b025a02d4489807f127e00ec49c80b111ba0224481860d163a17ec49e806511e20364403897d101e269c17580370cf6191431880131092045454b8261027e07440f086ff174a05841c4827b0c4a184c08b81dd1559045e19d8339051e045c5a38006827f17642eb853b0c26055413d8b28824702d4489807f127e00ec05888dd0112240c07e894101b2202415c82eb006e19ec32286310b92172c0dd81c303960a5c0ae8345031a306c35b4115927600ec49c80b111ba24f406c880f134e00dc08a85e318e218aa08ac03b127202c446e893d01b2203c4d389f1124102c605880fd902a00da06cc07f127e02d448982eb0cb200ec49c81570cd102c6323894080a30bd413f8b0b01622ffa01bc06500a2237414088f1006e250406c805111ba01fc49f803b127202d4489830109fa22b450b89b6806f014446e81151206134c01b8285039a0d9c4bd86b8806f00dc36088c6806f24f403f893f007624e405a8913002613f41778189039a0ab430f80a311e20e2c0bd88071022204c4be8a2f0e06292c07e83c703a200dc5c2411585ce01460bb894100fe24fc32c893d02d6203c4d3811500a20644307897b00fe24fc32c80b5122600ec49c8089120624f40b5880f134e15ac09489210e5601dc1fc81090c2613240918b7280a3045403f893f016a244c175808902ee250403288f104e2176c09f817500a215ac09483fb0d6e0d140304175816a244c03f893f007624e404489030cb20bac49e816b10120ae458e86b70a8204a44908a6902ea07ba0c6c6b70d662e8c0a283af0d7e0d040d1828e827f01fc49f81150cb224f40b5880f134e064208ac0b5122602240bb89410bb617ec0c68115027d063605a891300fe24fc01d808912061964175893d02d6202415c815d031a06fc5ac81a3834617520dfc0b51226022448181290e55068e5a383ed07ca001c53482d307620d145a98a74831b02d448980891206186c30e800707620cc4090415d80760574106818d06e2089430d86b30d6e174400386bf096a0cc4241415d82ba327c62484ab081613742d3418d8baa08341b882250d6e174425a851c82d700ec49c807f02d624fa0bbc93b016a244c1ab807f127e0bac49e807f127e)))) (q (q (q (ReplayFast.packedGroup 6 0x199201dc27d0d9d0026013802511be1a2436b8b1916de294c3ad804712f605341508009162a047426480cf003e053c2e381f88073009c46b809b02a20bbc45d82f113fd009646c8025004e026c2ce815d11ae004c41a815709f2238434180cd0bf600e4319801d11c6177c2d7866d1012201c40887e312fa16d42f886130c2a25bc2eb818311a607442b982c10712039201cc0cd0bf6055c470809b09f2009c0ae88d7106a19a44078811144a269c2da8039157e238c27c848f18fa065201cc09b004e235c0ab80cd0bf613e40ae8669101220442da880f13b6269c4708013004a16cc41a85790aee15d447185df091e16bc01d823d0326070438383130f5200e45fa40cd91c6238404d84f9004e057446b883502ae177c24780cd0cda239c4078811144a1a244d389db0b6a048c55f82bb18fa06240ca860100b6011438487a700720fd20cac3bd0c2a01da091c09b09f2177c33688110b6a203c4ed89a7091e20d42bc85770aea06542d7823d00761c1c0e087a903260c4c091803908461c8420e83f3080d064e2a18192832b15dc2bc809b09f2177c33688130e0620442da880f134e0334473848f106a06142d5819f0792150451941858c0217fc0c3819500b6071202ac4f90bbe19b440885b5057606040c28541091e31f40ab8abf10261c0c40386f9101e269c06e840100d60fac2158247059d009604d815711c6009447388d9019a2382012c8e10d12238c012864b04de18dc013809b02ba235c0ab865500aa17ec2ff860103ea236404d8013106a177c27c848f030a0f9c2a08547101e201c40888130d6e016c4d386f90b6a1c0c1a28b0f0306085c141862a83eb09bc3ca8cb680ab1a240fa88e304de009c04d859d02ba1e5446c8055030907d6471802504de18dc2ce802711ae026c41a81570a86151c3ca88d900aa0f9c51283bc824713e424781230b5d009647181f504de18dc04d859d02ae00943448655161e236417b8401052107d60ab85770c6e026c53288d883df004c44a41ed89f2123c15d85170b5507660ec8156833f16ac08181938a8e0e62091c1230b55060e24785a9157e048a013c0270326238a013c02702330e8c1048a7e804f067c36f809b11c607b401381830516073c2848aab033204641248263000d07b64718a270135067e04d819f0516009c0eeca2711c5067e4fb83a50b1e23640cc86df0136238c2ef81830a12098c5b5843e8307026c01381cf0b1e0a2c36f88db11b2060c27988e111ce168c2a0811e804f067c01341d9892a271c46d402791b6234c36f809b0026076440488070202009c500897d11ce0e241d2839d13ee163c46a89b310ae26340e888bb0332186c2ee818d08da28fa0ecc02d0cce026a0cfc02d0136067c0138666833f162436f8c771366234c1c488d9099a026c0cf84eb09fe22ec0cc81d7961e10fa0cfc02d0136004c335880712fa067c16141cf8dbe0e9413481ce8327236404d88df005a055c1f38809020228044738025031900b60808104804f32bc4048a010dbe239c0c988db155606342a080270059064e0eb86df0da2239c4048a010c3a186c0c680070a82064c1b285bc83af234c2c783a50dbe055c24a8573013609a40e781d90622075a0ecc58f074a1b7c0ab84950ae6026c1ed819903af22ec27b8abb0e92204404d89b70202239a0e7c2db16aa0a2a046c49510120234301801a82db0a4c176816d021a23420d9c6330365068e32d81a281e70eb4079400d8a2a00320e6c515086500de216803683971a4c01b41c78cb61a540488aa8837f196c1ab81b78d2a024434d41b58d0a0e5a08ac683022900be008802e8367190418740218cae00820d3c6570bcd068e33f85ee83230c8405a4117822e2f2a0c6c117180d006e33f801a830b177c15b414b808e052a0bdc4a3067d05de63080b482eb0c8c06d40fb851a03ea08cc58b023105ce41e80da82e31db404f416d98c601fa0b5cc51016105864ad80c48187030c069415f82a2057c46b415d82a20574175815f85da1a3c460415d91ae0bbc45d868f02a1006600c826c82a3006414d4145803211da014c019005100ce00c80328287006411440e78032039a0a0c0190c7104fe00c8ade826f0064625412b80322d3208bc01914f9041600c89cc81ff00641e940fd8032197a072c01914e9038e00c87ec81c300643ee40df8032251a06dc01910a9034e00c891a81a300644a640cf80320c62062c01911f1030600c8950816b00644aa40b1803224a2050c0190a25027e00c893481370064472406d8032233a012c8e70a8a237a010ca01004200dc61687fb120a009446f404f92be1cdc488404d8cce0434404400f875a0a1c348802100da013450d800f0142082c0da811305b20f6417f80e4801f0a1c0078213009a286c0368cc6801f0eb41438691004202c40268a1b00da0eb41438691004201c40628251040e0f6404d82531872003c0278145086602d40608a608137008434883ad00e2031412883d9040e01345c88a1b050e0f2c04f838705ea026c4b1409f809a2e440108691075a01c4062825107b2081c50d804f029a0544219809f01a6030607f8108813f026c04f81b301be02d627088a4813f16c44b9404d80da0eb41438691013e02d4026850b04aa16fa026c021001e01340a18a6704ad02d61d6828705b2186c12c409f80da) (ReplayFast.packedGroup 6 0x2c36b8a5300a605340a480950252294c23784b30235025626483f9105a211a045c2eb02bd00e634486d70072127c2808589012900e607f8039018a034c1dd83450dae15945cd86470116143c4bd860d029211ba045c15701a21a0c04f8495001209c405880db0dae050c03680c7162e096c611838b17aa05943be87830afe1e243a48329064e0ffc0888201036900e636b8565173600e4287897b0c1a065a01cc647001215945cd83bb068a1b5c00680cf028602bc403897d12f6183458b8149136611bc04580390cb2050c23e81bb016d00e63448038816f007c07f8b6d058102be04481dd0cd9010e070804311d624543348a4301b102ae615890880730e2401c406f8062073403784750f89025627288b509c5020e13881a080e315e40e9406985d6204c3818127042100b605b8b430f5a0fec1fc805302fa02ba006c0830019009634882fc801b01c4006815700e200b4348815105fa2fbc012402d80e2030405a8105005a04aa012c0250126006a016c071013601fc1a680ab17de01a4138802d004a054440f8773053a028c04a80df05fa193c1278bd0812b01c404d807f021a1f540ab80b1004a151404a40ab805a265a038c07100d101f624f8505049e15ac04b402580d20a2c012809a803702d405880c101be051407e848f0a8a006c0a3402d80d200b4038c2e1001100b60a8831502a201c409f806901360b7c03685fb05b6030405580df0172066c2fd80c105b60544038806901360b7c036813f0156037c05a802d02ae2a3c41089a700fa0974058848f13e218a40198a8a80fb17ec06082db02a201c4034809b05be01b409f80ab01be02e4066807d17de001a03ec18f00fa035c11a8c6f02f103362fd80c105b60544038806901360b7c036813f0156037c05c844708a22fbc0188007031e01f406b839f02f21a44090828f0666058a05cc0b502a200b40ab8a8f104616d42a2809f16be02c2055c1990dbe0f6c0a582690b1e16f422680b880e317ec034815100120b8416f806d062a01c42c686df089202a6135823518a901c6034800905c202d416f806d01820544016815700e2037c54788230b6a1514058809596be027c049c49f044101de1f389bd00ed021628782a102f602aa034c8f7018a05ac469865900d223cc1f388110b6a2024500848f09f20bb441c81510772055c041809111f6151410d81c70fa62a3c2d585790c0e11c2041c10102a101a6062828b02a206640b585df11a6196416d81cf195e024447d806912ee19940b884eb03ad01a62c786df018a1964404880f140204344d388e9073a0f5c1ed824904ba01a43098c5e80d30d141e88a3f0d35014604f82ed118900c6008840b09560fba012c2df00d9003600685fb003a2ddc05a400d8bf6005c00640238076008a00bca4712de078c4b285c90c360f9429d81c9105a00c416c400d803a02d434480c1004a003406f80d10bf603142e48c950db2054402880690bf6291c042809b0d12172464a86d901a601fc1a3838b07e2172c0dd824f0bfe18040ab868301b602c424782a10ad60fec42386b701260254096897300b201e427587590e5a005c3178083052a02a4032c18915e22c14032879f0a362fc2041c34707161dbc15c897d13561e645d28327048608040ea4017891e0d1c159880b0c461dd415c89db0f32107c00b83c480d30fa43ed40518d12172412780510ad61ada028c3fb1639011e22281cc8053127c560400d801a03140148271013600742fc80b4801b003424f80250105003600680690bf6037c322863701a601b404f814501c2011c1378051108e04a40e18b3280a31a2403f802904e6026c18b8962808f055c0c480b50a8a093452f80c50692003c03f400d8bf60334023826f00a2055c1d6884702522ccc07d81af03622dec16c85bf06e603540064083813609cc03f8083001d014603f8273013608ec02840cd818a09c4085809a80e709c403f800f018901a603480c5005209c4248809a80d3011c2fd806900fe09cc153809a80d31a341b486d90d65015e0c3818100ad011e00e80b48077072430d81eb081a1bc4166829e80731b5c01d40258bf62d0a011c1eb16761b4c52b8791000d007606885fd0181002601388d7013600e430e861b000e008c2e9800902a20bbc55c88ba8013026c004802311b2102c46d84f302ae125447185df07ca0ff401c861d0c36001c0aa88e10d06184c01388d7002619b4404880f100e28043f189a70df22bbc268857f003a172447188350bf6189c1cc812d12f6239c1ad816e803b184c319801d134a1722011c0090022009446f8023020a159454881290b09008e01385d903c60544471809b007207444698023144e199a011c61d0c36001c0aa815711c21a0c309800907be009446f802711ae026c00988351012201c50087e312fa292c46a869112ce00ec36b810511ce05bc522818d06b60d642a4807b00f21d8c01182c1058a0e4405d844303b201a41cd8202807317544718009004a237c01388d70136004c41a84090816236446d80390dae041447382f712de175c0a888d303c20e0c46a869112ce01ca01cc02511be156446a88e30136002446c85df07da009c46b883512de234c5b881330caa1a24473400991c600e44048a01004e0024473810502de30b414782a114d100e604d800911b2177c08286670072)) (q (ReplayFast.packedGroup 6 0x141424f804901f21504299894281f3307407c41038a8a0bec2bb802b055e040c02d401780ca05840a5810d0efa005a046c5750119052e1e688fe8097043440e401b80961c6a005c00b003500be025802e8293012c2344147801605b20a2c00b182d05060058176801f002c00740198016006209fc04b073504ce02583f68007012c001412d80961162095c00b1539049e02581f28247012c4df41218096125a01ac04b006904760058c0c8237002c0c8411380162672088c04b0a99043e005837a8213002c643410580160502080c00b025503ee005810481ef002c41840f380962de2076c04b0fa50396025833681c3012c3d940dd8016184206cc00b10b10336025852c817b002c4a740b5801623ea059c00b016902b6005891c8157002c47340a780162342052c00b12a502760058948812f002c4954095801624da048c04b0655023e02583268113012c34f407d8016243203bc04b069a09cc2a780a715f901ce005827304e2243400788fa804b245c012890680e301c4076862680e301ec3f7824507ba2a4c30c40698096181c2a481a680cb3114487405785b62e340064055801609cc039404f80960d7c4df813b0e15012e048800b8202002a021c2b90932029459a831d011d00ee2bc8a830b4900c6122842a805715dc038402382ea20d200bc01305ca292a005c6470056026c069803100fe055c0688683001603043448043002e127c01180c500fa00be1c5834701be02c4247806d01c6019200bc0df028a03f4017884702ae005c01d40438c8e00ac069803101a2002c06086890086127c011865516e21a2424f86550046191c5f7809d0226088c049861b003e033c003837717c627ac5c54043843e183c2b5884701fa05140ab80df008600ee07f803a808720b434780e48077027c04d807f068e02c424780db001a03145b8838b12fe074452587cb0f061e14130825f0b6a11ac55f8056807317241508124805700e4487800b00722454323800902ba13e4044880905721964344803b11fa00ac12785cb0ad606ec2e086b68057191c01d800b02ba055c00480391232245c47e802b093e1a24011865516e201dc48a402b922a13e404488090cb2004c13985b30d06177c40885b5100e1be4488802b009e2e3c06e8139057617141fe8965008500ee01c891702ae00ec24f872b019a32740ed860d039900ee01c89190bbe055c34186470012002c0ae891509f2022440885b5100e1be432c8689002624440158afb171e04e415d804b009e1714021803b0ef5012e323800904de09c453488eb0077004409440398062191c004800b02ba036401c849f02522c3c4af89df100e1be400889b3012e025201cc04b01b200c4209864700121a240ab800b02ba211c137803900aa008c055884311fe2494476803b00fa038a01dc38b068e1964009808900762024408822d00d2127424d87890b6a120443d81b48157211c1378647001219641f3823110120ae432380090cb21a240ae86b7068a266202ac84704de1964344895f0112202415c8173012e31041fc82d3068e23fc02a8900812f022440482b902e6201c4be8789082619640ab8097092a015447f892501c223b204bc013120223bc1a389d3071617d442b4039908e09bc02580d90062191c004868902ae057404b80230826196442989091296249c05588f7068e13e401d80891012204403487890b6a00e455f4097908e09bc01886470012002c0ae8017012b257c0448809057205cc209865902ae02ac47b8909129624cc24a803a80970a84307856b0bf6036401884130c8e002432c868902ae002c0ae884704de012c04a802316e201dc42188ff124a23b41a3838b00c20fc4056866909d6025c07140ad901e01a42118543091a110203bc5fb0cb201dc309809d8c1e15ac4bd868917de175408982bd17d226c436980ad013a05a44224095908e09bc307856b12f61a244af80bd012a310405980e58142042205ec08910120ae40b9880712fa104c32c8157017a23fc492891f11da1254070c38b007502f62fd801300ee184c02a890111de02f42eb40558bbe01540ab404b908e09bc307856b0062191c00486590d12057400989091812249c03084f907f202246208809100e30ac47b82b90f1225f41938ba5047e012a06cc00b124603644a280310016241432380090cb205742ef866710120ae44cb89d281b3191c0048031001624141a3892318b2104c32c815d0026183c2b589450bbe199c3858809100e028c15c878912fa274c06c81f10129036648283470b2217d429b40d787f20a3c3ca402f805e04a2018c00b0062035615080cd86621caa018c2e30d5625ec30682a102ae1cac1fc8c9d021213240e680b30062028205fc0a5017e03da064c687021e2d1205bc38d1641021e24f802280770d1c00986691012201c408822d00d20ae43c4839b0b6625f42da84810532277404381b48047008c0f5803b105a1b4c2058bf909d10046008882d0026055c06e8b8f07fa02ec0f281e90e4d01562ba805480af015c2d585a90a8e02da05cc06b0b5202de02d807080d7151c5ab404382b22444420804311d603a40648279031501560ab8667102216d403588070df207bc06e880f134e0152035c1870a8e083a02ac68902ae2afc15d8055080201ac0ac81848073148c4f9400b8c8e159401c83bb01e6) (ReplayFast.packedGroup 6 0x11c0304015893e0004012801b0026006400a85df17de23b447f8093021a0e2c067801f0efa2ef45f1401580360094000808b13660d5c07d86670246005438540198002022c07d80190042032c40e4025801e0094000808b0f6e03ec01388090cd21a3c0a14027803628040868a87120d0096000808b0f6e03ec4998927001e008e279804b1211006e0008919004a000404580fb0cce202408688fd1232280407688070df225f440789a70046013c4208013121e055c03480790f52006c475802712220194099805f007d009e00080c3123203ec24f872b0092245c64e81db0ed214cc54f8967039a24542a0834502f60c1200dc001011603ec3338809021a006a012c5df121d008e000827111d609cc00dc00f11f90056404854101462c540104001802a003408c8001003602cc0ab801d0015006e00a82f90019005600a82090036008c5ec80fe8047055c00080150036027c24a80b10166026c17e869100fe04343df877d069a015400e820901f60094044881f0ee60a64051802305fa193c36f803117a100960ab8001002a006c04f8495016202cc04d82fd0d2201fc08687bf0efa08242a08025004701b45ec80c5018e29b403383fd020d005600080b301f6055c06f801d151e208c2da8821134e03442a280c101360ee4058800b004e01fc011866f0c7600ac01989f513e2185c10a801500da2b342bc823d0f2500ae059815701be15140588a8f104616d441087e701b600540368077159a15cc2bc81150c262d6415e80990da5009e000815701660074005849f0e56043c0ed40238002008c06281570166007400580fb01be2a3c41185b5103e1dfc3b9809b00aa030403f80e7002a02cc1a680df0162123c2a2806d01c6121c2d5803b01d6019c0fe81ad05a9008e00081570166007417c800a800b0a8401b40018002082402b80fb004602940158095012e0bdc403897d000202f401386df00e6177c0ab81330b8a170c40482fd0d2201f406c820917de2f642c780b5007a029c08e811b018e0e5402180048057006c000402585fa193c36f811f18ca163c0f38a028047055c07d802700020bf4348864f0032006c015849504121b7c00983b917de2f642c784cf007a050c33480231012280415c810d01c203b40a48117117e00942e185c50a9201ea01ec449006302a4127402b923e24042ef804c80370bf432786df0b12140403a84e3198a001c29d8c6c803303ec4848927021a202433484f309fe24cc0ef88cc802309c409085c504ce075452c400180260ee407d8001015602740528011001a02d413881570032257c04a86690aea125440788071022269c4be86f90b6a2a845f684e7012e04ac2ef82bb0272100401582ae803300440068001015602d4052809d01f600540a080a70032202440788071022269c4ed897d145e16d404b812b002609c40ab80970bbe00ac09782b9099a036400d857703821d743d483e1006203bc07a86ff010606940ea40318aee004c13885df00561f8c2d580bf03da14642a181270172086401885ed0bc204fc096401b802609c404b85df0056055c0358abf00360aea015c24516c1006e04b80d90772006c05e861504320aa200dc1c103a61e9402d875f043203bc0d54015893e141404040118002029404e80ab002600540a080a715ba203c403881113b61be42da8157012e04ac2ef82f9012a02840088575171e2d7c09482bb01de1504597841e802b0004052809d002603ec04b84f907ce201c37c81570746021c04a8b8f01761d2a000c3b901f6055c01380150002003407180af00462024500810d029200ac01e80ed00360112015c0270002003400a80e3015e2024086815700562414348849f01aa1cac06b81db088e01ba015c001001a005407180af1012280407d8157151e17ec2a280d5022d000600a802705f200045cc80508003257c0ab80af101220440868a2f000200f406e801b815e202450080ed02ae03ec0a488110b6a201c37c810d0f46151454787690c0e24c402c8741003500560138157077203ec0748105001a00ac4af8023015e2024500810d029200f400a80ed008b23cc4828271125e055c4af80af101203ec00980f1100e1be449185df00d201143d5805f12fa203c4d3803f82ae12543488039054217ec395807107be04fc20d403d81f620245008149102216d44af8945124e04f449981a3151e2afc046803c8057041400680e9004e0ee407d8135015e2024500810d007e00ac482869101f100ae00680af1012280401380ed02ae03ec0a488110b6a201c4be80230772151454787690c0e016c015805d08e22a942d5402b8a8a121c0e9802b0b4a086c433815b18ba23b201fc15701f6003409a80af101228040a488110b6a201c4be802301d2004c4a288f7124e15140d18a8f04e206dc01d8505093e040c11b803e826b13ac24f8080820b0e8c04381e314fe1d2c55c8651179a04d408240dd801e241200ac15701f602bc4048a01029220442da88070df2004c2a281a30ed224c42ba8b8f002a219a043c3a3157a021a028c2ed01f6051c02888cd1186202417b4037839619540928039051e08cc0ed803701b9032e4d4894480bf1254009805f0b02032c42e84db09e60f8a097c57902fe052a03dc07b00f21d5c097414b8576025a097c1bd04ea099200dc01300362e3c097820e81f3))) (q (q (ReplayFast.packedGroup 4 0xa945ad80110505005e0098003002a0254000808b01f6029404b85df0cce201c4be800502ae125440480b5017a04fc1388121026613cc0568b7d0df2203c4d387a301b21f443858017054a2d6c0e9801183821d740084017892a17fc10e85e9083604ec09880cc802b0054000849f02ae1a443958049193a0fe40ed8967039a044c2228029060900560018005016a09c4000808b01f6029404b85df0cce201c4be88090f120ae4056801300fa051407b834713a608fc04740058002022c07d8003014a025c2ef866710261c0c4048789057202b406c80130f6e02542798157001e125403e834704e602dc4e980c9026606a405e8121000a0a940e982670e2e1a3c0534005835217fc10e85eb070a0242001c02500360d5c000808b002a001434880170bbe0a8409288ed0b9e09c40dd80610a82000a00bc0150d220004045801b01f6199c4048a0101ca17ec01c4005800a0004045802500360d5c00980fb10a623dc499892702ae09c424a84f30cd200d44048807045a15242a58a01057203844be86f900c606cc0d4894b0b86106a00ac0050002022c01280fb002a009c4048669028603f400b81b90033074404285d91562054c5394015800a000404580fb1266008c49340058002022c00d8357093e00540028a690e5609bc64e83f903b6) (ReplayFast.packedGroup 3 0xc05880070d220014062815701820004069809b0166151424781bf0222208c05185b515ae2d7c036809f093e0102003c00300fe0004069809b0166043400280c50efa0024003809f01fe06e46118a4b003201b2003cbef000a00044e3850100ea024c2548007019e007c0b389ea8013000c03f800101a6026c05980c1000a03145f78157005e0074049800a800b003c00180b300fe026c3db8101103e1dcc4bc81bb03c606744bf40038012000c0528001015a0364045801301f6025c2ef86671012203c40389a712fa1be400280b504e2005404a8b7d09e6055c24a8133017a048409f801706a60d5420d85ff15de)) (q (ReplayFast.packedGroup 1 0x1c12000c0030002026c002800d01a60ba4347806c800b000c00480df000e1a4404d8005018a09c40598001026e00e415085fb024a03cc11987b88013) (ReplayFast.packedGroup 0 0x45a187ad0216042422883f9003e014c142802d046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2361620 : (runProg 6 (evenMask 217) (s2361620,get4 s2361620 0) p2361620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h84 h100 h106 h114 h115 h117 h120 h123 h127
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2361620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,Z1751,Z2757⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3973,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1249 121),Z2013,(R u57 Z3112 57)⟩,⟨⟨Z574,Z4080,Z574,Z574⟩,(R u84 Z1410 84),(R u106 Z2250 106),Z3337⟩,⟨Z749,Z1526,Z2395,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1079,Z1852,Z2866⟩,⟨⟨Z417,Z3996,Z417,Z417⟩,Z1297,(R u121 (R u106 Z2096 106) 121),(R Z3184 u64 64)⟩,⟨⟨Z618,(R Z4104 u100 100),Z618,Z618⟩,Z1438,Z2287,Z3388⟩,⟨Z791,Z1566,(R Z2456 u64 64),Z3619⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3913,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1124 7),Z1926,(R u57 Z2923 57)⟩,⟨⟨Z478,Z4019,Z478,Z478⟩,Z1344,(R u106 Z2161 106),(R u127 Z3247 127)⟩,⟨⟨(R u70 Z664 70),Z4138,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1479,Z2329,Z3441⟩,⟨(R u84 Z873 84),Z1601,Z2487,Z3719⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1178,(R u7 Z1971 7),(R u57 Z3015 57)⟩,⟨⟨Z519,(R Z4058 u117 117),Z519,Z519⟩,Z1379,Z2214,Z3302⟩,⟨(R u7 Z703 7),Z1502,Z2365,Z3517⟩,⟨(R u115 (R u84 Z931 84) 115),(R u1 Z1644 1),Z2701,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u115 Z1784 115),Z2768⟩,⟨⟨(R u1 Z373 1),Z3980,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1257 121),Z2022,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z579,(R Z4086 u120 120),Z579,Z579⟩,Z1414,Z2256,Z3352⟩,⟨Z758,Z1534,(R u127 Z2414 127),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R Z1874 u5 5),(R Z2883 u64 64)⟩,⟨⟨(R Z443 u42 42),Z4000,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1318 u122 122),(R u121 Z2104 121),Z3194⟩,⟨⟨(R Z628 u69 69),(R Z4110 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1451,Z2299,Z3408⟩,⟨(R u1 Z802 1),Z1571,(R Z2460 u64 64),Z3645⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3921,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u57 Z2927 57)⟩,⟨⟨Z490,Z4024,Z490,Z490⟩,Z1354,(R (R u106 Z2168 106) u122 122),(R u127 Z3257 127)⟩,⟨⟨(R u70 Z673 70),Z4145,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2337,Z3462⟩,⟨(R u84 Z882 84),(R Z1613 u64 64),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3951,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1194 84),(R u7 Z1978 7),(R Z3075 u64 64)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,Z1387,(R Z2222 u123 123),(R Z3316 u120 120)⟩,⟨(R u71 Z720 71),Z1511,Z2369,Z3546⟩,⟨(R u115 Z939 115),(R u65 Z1675 65),Z2706,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1805,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z396 65),Z3986,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,(R (R Z2060 u100 100) u120 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,(R u84 Z1418 84),(R u106 Z2265 106),Z3375⟩,⟨Z772,Z1539,(R u127 Z2420 127),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R (R Z1901 u69 69) u117 117),(R u57 Z2915 57)⟩,⟨⟨Z459,(R Z4008 u120 120),Z459,Z459⟩,Z1322,(R u106 Z2144 106),(R Z3205 u122 122)⟩,⟨⟨(R u6 Z638 6),(R Z4127 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,Z2306,Z3424⟩,⟨(R u65 Z824 65),(R u127 Z1576 127),Z2467,Z3661⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3929 u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u121 Z2941 121)⟩,⟨⟨Z500,Z4030,Z500,Z500⟩,(R Z1370 u123 123),Z2191,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u70 Z679 70),(R Z4162 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,(R Z2351 u42 42),Z3488⟩,⟨Z898,Z1628,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3959,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R u71 Z1994 71),Z3097⟩,⟨⟨Z533,Z4068,Z533,Z533⟩,Z1402,Z2230,Z3320⟩,⟨(R u71 Z727 71),Z1516,Z2379,Z3564⟩,⟨(R u84 Z998 84),Z1693,Z2721,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3873,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),Z1821,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u65 Z408 65),Z3990,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1292,(R u57 Z2080 57),(R Z3180 u64 64)⟩,⟨⟨Z610,(R Z4098 u120 120),Z610,Z610⟩,Z1424,Z2278,Z3382⟩,⟨Z784,(R Z1559 u63 63),(R u127 Z2427 127),Z3615⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3909,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1116 7),(R u6 Z1914 6),(R u57 Z2919 57)⟩,⟨⟨Z468,Z4012,Z468,Z468⟩,Z1332,(R u106 Z2152 106),(R Z3210 u122 122)⟩,⟨⟨(R u6 Z648 6),Z4132,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1475,Z2325,Z3434⟩,⟨(R Z840 u113 113),Z1587,Z2483,Z3686⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3935,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R u57 Z2950 57)⟩,⟨⟨Z510,(R Z4051 u100 100),Z510,Z510⟩,(R Z1374 u123 123),Z2195,(R u127 Z3294 127)⟩,⟨(R u7 Z691 7),Z1496,(R u106 Z2360 106),Z3498⟩,⟨(R Z924 u51 51),Z1637,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3761⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3963,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R u71 Z2002 71),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z551,Z4074,Z551,Z551⟩,(R u84 Z1406 84),Z2240,Z3328⟩,⟨Z735,Z1520,Z2386,Z3570⟩,⟨(R (R u84 Z1003 84) u116 116),(R u114 (R u106 Z1727 106) 114),Z2725,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1025 u5 5),Z1757,Z2761⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3974,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1251 121),Z2016,(R u57 Z3122 57)⟩,⟨⟨Z575,Z4081,Z575,Z575⟩,Z1411,(R u106 Z2252 106),Z3339⟩,⟨Z751,Z1528,Z2409,Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),Z1860,Z2872⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,Z1300,(R u121 (R u106 Z2098 106) 121),Z3186⟩,⟨⟨Z622,(R Z4105 u100 100),Z622,Z622⟩,Z1440,Z2289,Z3390⟩,⟨Z792,(R u127 Z1567 127),Z2457,Z3620⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3915 u100 100),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R u57 Z2924 57)⟩,⟨⟨Z480,(R Z4020 u100 100),Z480,Z480⟩,Z1345,(R (R u106 Z2164 106) u122 122),(R u127 Z3251 127)⟩,⟨⟨(R u70 Z667 70),(R Z4142 u117 117),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1480,Z2331,Z3443⟩,⟨(R u114 (R u84 Z875 84) 114),(R Z1609 u64 64),(R u57 Z2505 57),Z3721⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1184 u20 20),(R u7 Z1973 7),Z3052⟩,⟨⟨Z521,(R Z4059 u120 120),Z521,Z521⟩,Z1381,(R Z2217 u123 123),Z3303⟩,⟨(R u7 Z706 7),Z1508,(R u106 Z2366 106),Z3524⟩,⟨(R u115 (R u84 Z933 84) 115),(R u1 Z1656 1),Z2702,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u115 Z1786 115),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z379 1),Z3983,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1258 121),Z2023,(R u121 Z3137 121)⟩,⟨⟨Z580,Z4087,Z580,Z580⟩,(R u84 Z1415 84),Z2259,Z3353⟩,⟨Z760,Z1535,Z2415,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),Z1880,(R Z2884 u64 64)⟩,⟨⟨(R u106 Z451 106),(R Z4005 u117 117),(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1319 u122 122),(R u121 Z2106 121),Z3198⟩,⟨⟨(R Z631 u69 69),(R Z4111 u100 100),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1453,Z2300,Z3413⟩,⟨(R u1 Z804 1),Z1572,(R Z2461 u64 64),Z3651⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3922,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u57 Z2928 57)⟩,⟨⟨Z493,(R Z4027 u117 117),Z493,Z493⟩,Z1360,(R (R u106 Z2169 106) u122 122),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u70 Z674 70),(R (R Z4158 u117 117) u120 120),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,Z2339,Z3469⟩,⟨(R u114 (R u84 Z884 84) 114),Z1617,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3952,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u84 Z1200 84),Z1979,Z3076⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,Z1388,Z2223,Z3317⟩,⟨(R u71 Z721 71),Z1512,Z2371,Z3547⟩,⟨(R u115 Z942 115),(R u65 Z1679 65),Z2707,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3864,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1065 6),Z1807,Z2806⟩,⟨⟨(R u65 Z399 65),Z3987,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2064,(R u121 Z3150 121)⟩,⟨⟨(R Z601 u5 5),Z4093,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u84 Z1419 84),(R Z2274 u100 100),Z3376⟩,⟨Z775,Z1540,(R u127 Z2422 127),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R (R Z1902 u69 69) u117 117),(R u57 Z2916 57)⟩,⟨⟨(R u106 Z460 106),Z4009,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1328,(R u106 Z2145 106),(R Z3206 u122 122)⟩,⟨⟨(R u6 Z642 6),(R Z4128 u120 120),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,Z2309,Z3427⟩,⟨(R u65 Z826 65),(R u127 Z1578 127),Z2468,Z3675⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3931 u120 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),(R u70 Z1951 70),(R u121 Z2944 121)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,(R Z1371 u123 123),Z2192,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z682,(R Z4163 u120 120),Z682,Z682⟩,Z1492,(R Z2354 u42 42),Z3489⟩,⟨(R Z919 u20 20),Z1634,(R u115 Z2639 115),Z3758⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3960,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z534,Z4069,Z534,Z534⟩,(R u84 Z1403 84),Z2231,Z3321⟩,⟨(R u71 Z729 71),Z1517,Z2382,Z3566⟩,⟨(R (R u84 Z1000 84) u116 116),Z1694,Z2722,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3874,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1823,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u65 Z409 65),(R Z3991 u100 100),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1293,(R u57 Z2081 57),(R Z3181 u64 64)⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,Z1428,Z2280,Z3384⟩,⟨Z786,Z1561,Z2430,Z3616⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3910,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1118 7),(R u6 Z1920 6),(R u57 Z2920 57)⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,Z1334,(R u106 Z2154 106),(R u127 Z3240 127)⟩,⟨⟨(R u6 Z651 6),(R Z4135 u117 117),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1476,Z2326,Z3436⟩,⟨Z845,Z1589,Z2484,Z3688⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3940,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R u57 Z2953 57)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1375,Z2196,(R u127 Z3296 127)⟩,⟨(R u7 Z694 7),Z1497,(R u106 Z2361 106),Z3500⟩,⟨(R u84 Z926 84),Z1638,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3964,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z3105⟩,⟨⟨Z552,Z4075,Z552,Z552⟩,Z1407,Z2241,Z3331⟩,⟨Z739,Z1522,Z2387,Z3572⟩,⟨Z1004,(R u114 (R u106 Z1736 106) 114),Z2753,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),(R Z1769 u51 51),Z2762⟩,⟨⟨Z368,Z3975,Z368,Z368⟩,(R u121 Z1252 121),Z2017,(R u57 Z3123 57)⟩,⟨⟨Z576,Z4082,Z576,Z576⟩,(R u84 Z1412 84),(R u106 Z2253 106),Z3341⟩,⟨Z752,Z1532,(R u127 Z2411 127),Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),Z1866,(R Z2880 u64 64)⟩,⟨⟨Z424,Z3998,Z424,Z424⟩,Z1303,(R u121 (R u106 Z2100 106) 121),Z3187⟩,⟨⟨Z625,(R (R Z4108 u100 100) u117 117),Z625,Z625⟩,Z1442,Z2291,Z3403⟩,⟨(R u1 Z795 1),(R u127 Z1569 127),(R Z2458 u64 64),Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3919,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u70 Z1940 70),(R u57 Z2925 57)⟩,⟨⟨Z481,Z4022,Z481,Z481⟩,Z1346,(R (R u106 Z2166 106) u122 122),(R u127 Z3252 127)⟩,⟨⟨(R u70 Z668 70),(R Z4143 u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2332,Z3445⟩,⟨(R u114 Z878 114),(R Z1610 u64 64),(R u57 Z2506 57),Z3722⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1186 u20 20),(R u7 Z1976 7),(R Z3073 u64 64)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1382,(R Z2219 u123 123),Z3306⟩,⟨Z709,Z1509,(R u106 Z2367 106),Z3534⟩,⟨Z935,(R u65 Z1670 65),Z2703,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1053 u69 69) u117 117),(R u115 Z1789 115),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z382 1),Z3984,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1260 121),Z2025,(R u121 Z3138 121)⟩,⟨⟨Z590,Z4088,Z590,Z590⟩,(R u84 Z1416 84),(R u106 Z2261 106),Z3372⟩,⟨Z763,Z1536,(R u127 Z2416 127),Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),Z1883,(R Z2885 u64 64)⟩,⟨⟨(R u106 Z454 106),(R Z4006 u117 117),(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1320 u122 122),(R u121 Z2107 121),Z3199⟩,⟨⟨Z633,Z4123,Z633,Z633⟩,Z1454,Z2301,Z3415⟩,⟨(R u1 Z806 1),(R u127 Z1573 127),Z2462,Z3656⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3923,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R u57 Z2929 57)⟩,⟨⟨Z495,(R Z4028 u120 120),Z495,Z495⟩,Z1365,Z2170,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u70 Z676 70),(R Z4159 u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2343,Z3470⟩,⟨(R u114 (R u84 Z886 84) 114),Z1622,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3737⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3953,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1213 u120 120),(R u71 Z1991 71),(R Z3077 u64 64)⟩,⟨⟨Z531,(R Z4065 u100 100),Z531,Z531⟩,Z1391,Z2228,Z3318⟩,⟨(R u71 Z723 71),Z1513,(R u106 Z2372 106),Z3550⟩,⟨(R u84 Z978 84),(R u65 Z1681 65),Z2713,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u6 Z1069 6),Z1809,Z2809⟩,⟨⟨(R u65 Z402 65),Z3988,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1290,(R u57 Z2076 57),Z3158⟩,⟨⟨(R Z602 u5 5),Z4094,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,Z2276,Z3378⟩,⟨Z777,Z1545,(R u127 Z2424 127),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1905,(R u57 Z2917 57)⟩,⟨⟨(R u106 Z463 106),Z4010,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1329,(R u106 Z2148 106),(R Z3207 u122 122)⟩,⟨⟨(R u6 Z644 6),Z4129,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2315,Z3432⟩,⟨(R u65 Z830 65),(R u127 Z1579 127),Z2473,Z3677⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3933,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),Z1952,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z506,Z4049,Z506,Z506⟩,(R Z1372 u123 123),Z2193,(R u127 Z3291 127)⟩,⟨⟨Z686,Z4165,Z686,Z686⟩,Z1493,(R u106 Z2356 106),Z3491⟩,⟨(R (R Z921 u20 20) u51 51),Z1635,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z538,(R Z4072 u117 117),Z538,Z538⟩,Z1404,Z2232,Z3323⟩,⟨(R u71 Z730 71),Z1518,Z2383,Z3568⟩,⟨(R (R u84 Z1001 84) u116 116),(R (R Z1718 u42 42) u50 50),Z2723,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),Z1824,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u65 Z411 65),(R Z3992 u100 100),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1294,(R u57 Z2083 57),(R Z3182 u64 64)⟩,⟨⟨Z613,Z4100,Z613,Z613⟩,Z1431,Z2283,Z3385⟩,⟨Z787,(R u127 Z1564 127),Z2435,Z3617⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3911,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R u57 Z2921 57)⟩,⟨⟨Z475,Z4017,Z475,Z475⟩,Z1341,(R u106 Z2156 106),(R u127 Z3245 127)⟩,⟨⟨(R u6 Z653 6),(R Z4136 u120 120),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1477,Z2327,Z3437⟩,⟨(R (R Z868 u20 20) u50 50),Z1590,Z2485,Z3716⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3942,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u7 Z1967 7),(R u57 Z3002 57)⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,Z1376,Z2201,(R u127 Z3297 127)⟩,⟨(R u7 Z697 7),Z1499,(R u106 Z2362 106),Z3501⟩,⟨(R u115 (R u84 Z928 84) 115),Z1639,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3763⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3969 u117 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R u57 Z3110 57)⟩,⟨⟨Z553,Z4077,Z553,Z553⟩,Z1408,Z2242,Z3333⟩,⟨Z745,Z1523,Z2389,Z3574⟩,⟨Z1013,Z1746,Z2755,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R Z1772 u51 51),Z2767⟩,⟨⟨(R u1 Z370 1),Z3979,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1255 121),Z2019,(R u57 Z3124 57)⟩,⟨⟨Z578,(R Z4085 u117 117),Z578,Z578⟩,Z1413,Z2255,Z3351⟩,⟨Z755,Z1533,Z2413,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),Z1869,(R Z2881 u64 64)⟩,⟨⟨Z433,Z3999,Z433,Z433⟩,(R Z1317 u122 122),(R u121 Z2102 121),Z3193⟩,⟨⟨(R Z627 u69 69),(R (R Z4109 u100 100) u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1450,Z2297,Z3405⟩,⟨(R u1 Z798 1),(R u127 Z1570 127),(R Z2459 u64 64),Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3920,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u57 Z2926 57)⟩,⟨⟨Z484,Z4023,Z484,Z484⟩,Z1347,(R (R u106 Z2167 106) u122 122),(R u127 Z3253 127)⟩,⟨⟨(R u70 Z670 70),Z4144,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1482,Z2333,Z3446⟩,⟨(R u114 Z880 114),(R Z1612 u64 64),(R u114 Z2586 114),Z3724⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1191,(R u7 Z1977 7),(R Z3074 u64 64)⟩,⟨⟨Z526,Z4061,Z526,Z526⟩,Z1385,(R Z2220 u123 123),Z3309⟩,⟨(R u71 Z717 71),Z1510,(R u106 Z2368 106),Z3545⟩,⟨(R u115 Z937 115),(R u65 Z1673 65),Z2704,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R Z1794 u100 100),(R u114 Z2797 114)⟩,⟨⟨Z391,Z3985,Z391,Z391⟩,(R u121 Z1261 121),Z2028,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z596,(R Z4090 u100 100),Z596,Z596⟩,Z1417,(R u106 Z2262 106),Z3373⟩,⟨Z771,Z1537,(R u127 Z2418 127),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),Z1889,(R u57 Z2914 57)⟩,⟨⟨(R u106 Z457 106),(R Z4007 u120 120),(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1321 u122 122),(R u121 Z2109 121),Z3200⟩,⟨⟨(R u6 Z635 6),Z4124,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2302,Z3422⟩,⟨(R u65 Z821 65),(R u127 Z1575 127),Z2464,Z3658⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3924,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u70 Z1949 70),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,Z1369,Z2188,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u70 Z677 70),(R Z4160 u117 117),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2345,Z3472⟩,⟨(R u114 Z889 114),Z1626,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3746⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3955 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,(R u71 Z1993 71),(R Z3078 u64 64)⟩,⟨⟨Z532,Z4067,Z532,Z532⟩,Z1394,Z2229,Z3319⟩,⟨(R u71 Z726 71),Z1514,(R u106 Z2374 106),Z3563⟩,⟨(R u84 Z979 84),(R Z1687 u113 113),Z2719,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),Z1820,Z2810⟩,⟨⟨(R u65 Z405 65),Z3989,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1291,(R u57 Z2078 57),(R Z3179 u64 64)⟩,⟨⟨Z609,(R Z4097 u117 117),Z609,Z609⟩,(R u84 Z1421 84),Z2277,Z3380⟩,⟨Z778,Z1546,(R u127 Z2425 127),Z3614⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,Z1110,(R u6 Z1909 6),(R u57 Z2918 57)⟩,⟨⟨(R u106 Z466 106),Z4011,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1330,(R u106 Z2150 106),(R Z3209 u122 122)⟩,⟨⟨(R u6 Z647 6),Z4130,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2323,Z3433⟩,⟨(R u65 Z832 65),Z1581,Z2482,Z3683⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3934,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),Z1958,(R u57 Z2947 57)⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,(R Z1373 u123 123),Z2194,(R u127 Z3293 127)⟩,⟨(R u7 Z688 7),Z1494,Z2358,Z3495⟩,⟨(R (R Z922 u20 20) u51 51),Z1636,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3760⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z550,(R Z4073 u120 120),Z550,Z550⟩,Z1405,Z2233,Z3325⟩,⟨(R u71 Z732 71),Z1519,Z2384,Z3569⟩,⟨(R (R u84 Z1002 84) u116 116),(R u106 Z1724 106),Z2724,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3876,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),Z1825,Z2863⟩,⟨⟨(R u65 Z412 65),Z3995,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1295,(R u121 (R u106 Z2093 106) 121),Z3183⟩,⟨⟨Z616,(R Z4103 u100 100),Z616,Z616⟩,Z1434,Z2285,Z3386⟩,⟨Z789,Z1565,Z2439,Z3618⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3912,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1122 7),(R u6 Z1925 6),(R u57 Z2922 57)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,Z1343,(R u106 Z2158 106),(R u127 Z3246 127)⟩,⟨⟨(R u70 Z661 70),Z4137,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1478,Z2328,Z3439⟩,⟨(R u84 Z872 84),Z1595,Z2486,Z3718⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3943,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,(R u7 Z1968 7),(R u57 Z3003 57)⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,Z1378,Z2209,(R u127 Z3300 127)⟩,⟨(R u7 Z701 7),Z1500,Z2363,Z3505⟩,⟨(R u84 Z929 84),Z1640,Z2664,Z3764⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3971 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1246 121),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z563,(R Z4078 u100 100),Z563,Z563⟩,(R u84 Z1409 84),Z2243,Z3335⟩,⟨Z746,Z1525,Z2393,Z3575⟩,⟨Z1019,Z1748,Z2756,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2361620 ok2361620)
