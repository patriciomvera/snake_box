import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2466235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 128107668906183) (lf 15101321377)) (node (node (lf 139273) (lf 3424633) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 62127843434569) (lf 16980517101)) (node (node (lf 119307280507029) (lf 10201653272) (lf 119307280507029) (lf 119307280507029)) (lf 34638576050203) (lf 66526426865737) (lf 139104060407996)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 139103053766861) (lf 3293455))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 136353669906516) (lf 7315234853) (lf 7315234853)) (lf 12175256455500821782594) (lf 61029942616103)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 34638441930791) (lf 8855446076609906966672) (lf 61030076833839)) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311931) (lf 136903762043033) (lf 17114800369)) (node (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 69825498701915) (lf 3195163))) (node (node (node (lf 7379382255801213173892) (lf 3342687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 14832738507) (lf 66528037642281)) (node (node (lf 30238247673875) (lf 12214255621) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 52232775721031) (lf 62129722499121)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 16980091053) (lf 52233044189259) (lf 1144052860462170336)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 123710025195727) (lf 3522857))) (node (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 17046683754) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 61030076604459)) (node (node (lf 7896026205551489900678) (lf 835589) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 999917878962077846) (lf 8121032793)) (node (node (lf 2214846491) (lf 14630920282) (lf 2214846491) (lf 2214846491)) (lf 69823216672815) (lf 68725987057755) (lf 3482023)) (node (node (lf 89464347826477860678582280) (lf 12483117114) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 9371954918371161129118) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 10994520702001000833058) (lf 13422608456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502109321) (lf 8302034753247350751392)) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 62128917192781) (lf 16980484269)) (node (node (lf 119307280490633) (lf 12214919222) (lf 119307280490633) (lf 119307280490633)) (lf 1414164371814563866) (lf 53332287234073) (lf 210015244501054)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 123709890928797) (lf 3227925))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 123159664394326) (lf 12684992683) (lf 12684992683)) (lf 14631403723) (lf 1612349146718330918)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861798) (lf 6241820693) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 1106022) (lf 102814874558611) (lf 102814874558611)) (lf 12953559227) (lf 136903762026697) (lf 17114734785)) (node (node (lf 2885984291) (lf 119858042454056) (lf 2885984291) (lf 2885984291)) (lf 12953575585) (lf 53332690001951) (lf 3277089))) (node (node (node (lf 630801) (lf 3473761) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 16175145161)) (node (node (lf 47832447000599) (lf 12885426181) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 1540282755513507862) (lf 13577312605488510795824)) (node (node (lf 6241624093) (lf 12215001142) (lf 6241624093) (lf 6241624093)) (lf 35738356244535) (lf 1558296054712582170) (lf 1144050660901912768)) (node (node (lf 56628540137507) (lf 12214681654) (lf 56628540137507) (lf 56628540137507)) (lf 954875284611965060) (lf 140202833862871) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3309933) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (lf 14027448523) (lf 1630363545428901930)) (node (node (lf 18143619768329) (lf 16107044869) (lf 18143619768329) (lf 18143619768329)) (lf 12953526425) (lf 48934106603593) (lf 16712016089)) (node (node (lf 2080595991) (lf 1187942) (lf 2080595991) (lf 2080595991)) (lf 106115691405495) (lf 68725987057749) (lf 3178761)) (node (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 53332690051105) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 12483674283) (lf 138551887888456) (lf 12483674283) (lf 12483674283)) (lf 8560226109437932765320) (lf 1941701)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 12416491669) (lf 101553901350691461298487312) (lf 69826572574827)) (node (node (lf 7969822186296669536392) (lf 12886007872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 119311441764553) (lf 17114718431)) (node (node (lf 35736342732825) (lf 10201382936) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260913) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 136353804124246) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 1908841)) (node (node (lf 117108525670547) (lf 139269) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 119311307415701) (lf 139654084812974)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (lf 12685107373) (lf 123709622395033) (lf 16980582593)) (node (node (lf 1315075282931302404) (lf 131952670539816) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 12953526433) (lf 52232909938719) (lf 3227941))) (node (node (node (lf 9887797121271134814212) (lf 3359079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702695) (lf 868454) (lf 11879702695) (lf 11879702695)) (lf 8707854109071898132676) (lf 15638012073)) (node (node (lf 84023517546408279781031942) (lf 14227767301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023577) (lf 122610110881991) (lf 16175177961)) (node (node (lf 14832345243) (lf 12886089792) (lf 14832345243) (lf 14832345243)) (lf 35738356211759) (lf 122060556427466) (lf 3195139)) (node (node (lf 95668787273862) (lf 139650191573046) (lf 95668787273862) (lf 95668787273862)) (lf 56630151028807) (lf 122610245099727) (lf 3473719))) (node (node (node (lf 1302663) (lf 3408241) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 13893198023) (lf 62129722712109)) (node (node (lf 48932092846103) (lf 16912449541) (lf 48932092846103) (lf 48932092846103)) (lf 16711622809) (lf 66526963769431) (lf 2072701)) (node (node (lf 6375858207) (lf 16107315312) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 105181121517887267174711324) (lf 3195149)) (node (node (lf 128105521160357) (lf 119859653066816) (lf 128105521160357) (lf 128105521160357)) (lf 99135754527527676485877828) (lf 12986944728738600517664) (lf 3506497)))) (node (node (node (node (lf 1122437) (lf 3457359) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 15637979301)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (lf 12349374612) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 32437673631771) (lf 14228185172) (lf 32437673631771) (lf 32437673631771)) (lf 104466155389082) (lf 136904298930391) (lf 17114833145)) (node (node (lf 87045020344130017658339344) (lf 138548666662936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 14630568026) (lf 1433647) (lf 1433647)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 14295441557) (lf 10200743941) (lf 14295441557) (lf 14295441557)) (lf 101167352037526) (lf 118761551593620) (lf 62129856946225)) (node (node (lf 981886983952629915) (lf 16912539772) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 9150593986187843240088) (lf 16712081633)) (node (node (lf 1417381) (lf 102266795671606) (lf 1417381) (lf 1417381)) (lf 5033746499) (lf 69825364418591) (lf 3408169))) (node (node (node (lf 1417373) (lf 3506535) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 17046683750) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 1117024664621220008)) (node (node (lf 118209782145171) (lf 14630469637) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 122060287959238) (lf 1024121)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 69823350956063) (lf 122060489179290) (lf 3285391)) (node (node (lf 89462576903014139050622984) (lf 117660227125306) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 140202699612319) (lf 3391803))) (node (node (node (lf 1695903) (lf 3506545) (lf 1695903) (lf 1695903)) (lf 91882494649641645491191824) (lf 16040714439) (lf 68727060930605)) (node (node (lf 84628054252196339615170568) (lf 1187847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9150449853405433495704) (lf 66526426882073) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 16912621692) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 123709890977949) (lf 3162383)) (node (node (lf 8560081976655523119240) (lf 131954281152576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877768) (lf 15101321437) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 128106595147913) (lf 15101305049)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 62128917192783) (lf 16175177933)) (node (node (lf 119307280507017) (lf 11274616839) (lf 119307280507017) (lf 119307280507017)) (lf 1414164371881812010) (lf 48933972287513) (lf 2089087)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 139103053766813) (lf 3326223))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 12175328513094859710530) (lf 57731273252903)) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (lf 34638441930775) (lf 8855446076609906933904) (lf 69826438324303)) (node (node (lf 10404224882845128286226) (lf 15033171975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311917) (lf 123709622493385) (lf 17114800353)) (node (node (lf 8264866511433774596240) (lf 109962437656616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953575613) (lf 53332690034719) (lf 3522845))) (node (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 62129453998121)) (node (node (lf 47830433718291) (lf 12214902838) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 52232775720983) (lf 62129454063665)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 16980091037) (lf 52232909840411) (lf 1144052860462170304)) (node (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (lf 13758963909) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 1630363545496281162)) (node (node (lf 7896026205551422750854) (lf 1089638) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 122060220711062) (lf 8121032761)) (node (node (lf 2214846487) (lf 15033171985) (lf 2214846487) (lf 2214846487)) (lf 69823216672799) (lf 53332555816989) (lf 3514795)) (node (node (lf 89464347826477860678565896) (lf 131953878499386) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 113263121064070) (lf 9371954918370892693662) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 13422641224) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013001) (lf 1941737)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (lf 8855301943827497287824) (lf 62128917192777) (lf 1135039063399170220)) (node (node (lf 6789122479188201341064) (lf 12482723847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 66526963769369) (lf 1720444884026638398)) (node (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588483047582) (lf 139103322218701) (lf 3162391))) (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 14362132566) (lf 15906218155) (lf 15906218155)) (lf 14631420107) (lf 1612345848116068390)) (node (node (lf 10268876947) (lf 57349) (lf 10268876947) (lf 10268876947)) (lf 1396149973103861782) (lf 12544200349672429617172) (lf 140203907735759)) (node (node (lf 120407060603027) (lf 868359) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 119311307448473) (lf 17114603713)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 12953559225) (lf 69825498701903) (lf 3391779))) (node (node (node (lf 237573) (lf 3490145) (lf 237573) (lf 237573)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 14832738501) (lf 16175145129)) (node (node (lf 47832446984211) (lf 12885991488) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 1540279456911376406) (lf 13577312605488242360368)) (node (node (lf 85837127663781805736280084) (lf 12482723857) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244527) (lf 1558297154224209946) (lf 1135043461647171776)) (node (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 123710025162911) (lf 3359031))) (node (node (node (lf 1302673) (lf 3342701) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 139654620758136) (lf 62126769446959) (lf 62126769446959)) (lf 14027448519) (lf 1941613)) (node (node (lf 31338296188951) (lf 16107217008) (lf 31338296188951) (lf 31338296188951)) (lf 16711688377) (lf 66526426882133) (lf 16712016057)) (node (node (lf 4228112411) (lf 868369) (lf 4228112411) (lf 4228112411)) (lf 106115691405487) (lf 53332555767837) (lf 3211529)) (node (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 48933703852103) (lf 53332689952801) (lf 3408193)))) (node (node (node (node (lf 172037) (lf 3195211) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 1941669)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 12684927125) (lf 132505178595529) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 13422362631) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 136903762043093) (lf 17114718399)) (node (node (lf 53328528777241) (lf 10201415704) (lf 53328528777241) (lf 53328528777241)) (lf 35738356228129) (lf 8265136760400524181660) (lf 3326231))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 7315497035) (lf 66528037642343)) (node (node (lf 14295408787) (lf 1187845) (lf 14295408787) (lf 14295408787)) (lf 855785096552431766) (lf 121510330671253) (lf 131957436039342)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 12685107357) (lf 136904298930329) (lf 16980517089)) (node (node (lf 11611218085) (lf 136350717116456) (lf 11611218085) (lf 11611218085)) (lf 7121298999747529801888) (lf 69825364451407) (lf 3309861))) (node (node (node (lf 1286289) (lf 3408231) (lf 1286289) (lf 1286289)) (node (lf 12819243183) (lf 16107044966) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 14228168788) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 122610110881943) (lf 16175145169)) (node (node (lf 10805813397) (lf 13422362641) (lf 10805813397) (lf 10805813397)) (lf 35738356211743) (lf 999920078253801626) (lf 3219847)) (node (node (lf 100067236438150) (lf 105565599039546) (lf 100067236438150) (lf 100067236438150)) (lf 56630687899719) (lf 140202699612375) (lf 3506487))) (node (node (node (lf 1433735) (lf 3441009) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 14966972619) (lf 68726792478797)) (node (node (lf 84626873552489231146975240) (lf 16912523388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184553) (lf 53332287348761) (lf 8389501021)) (node (node (lf 86441664369572614550798358) (lf 16643981329) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117047) (lf 123709890978005) (lf 3244301)) (node (node (lf 128105521225897) (lf 123158187999296) (lf 128105521225897) (lf 128105521225897)) (lf 99135164195684672269221896) (lf 12986944728738600452128) (lf 3522881)))) (node (node (node (node (lf 1220741) (lf 3490127) (lf 1220741) (lf 1220741)) (node (lf 4094042157) (lf 14227914836) (lf 4094042157) (lf 4094042157)) (lf 58829979623499) (lf 15906414757)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (lf 12617810068) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 123709622509721) (lf 17114833137)) (node (node (lf 87046200935750735069642768) (lf 139648178307096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238779568160) (lf 1826911) (lf 3473689))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 14630600794) (lf 3288719403) (lf 3288719403)) (lf 7315628109) (lf 66527500754985)) (node (node (lf 14295474325) (lf 10201636888) (lf 14295474325) (lf 14295474325)) (lf 855785096552431766) (lf 120960574849172) (lf 62129856913489)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 12953559213) (lf 9150593986187843141784) (lf 16712081601)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 1450199766641705027) (lf 105784551419033653416149022) (lf 3424553))) (node (node (node (lf 1679517) (lf 3539303) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 16107044970) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 118209782210711) (lf 14630821978) (lf 118209782210711) (lf 118209782210711)) (lf 16711622839) (lf 999917878962077846) (lf 991317)) (node (node (lf 14832345237) (lf 14362001425) (lf 14832345237) (lf 14832345237)) (lf 69823216705591) (lf 1810525) (lf 3350935)) (node (node (lf 89464347826477860678582308) (lf 119859250413626) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 140202699579599) (lf 3440955))) (node (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 8781650092566125297862) (lf 13429734148749316948012)) (node (node (lf 84628054252200188107210760) (lf 1105937) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 53332287332425) (lf 16980484317)) (node (node (lf 14966595743) (lf 17046683665) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 121510733455565) (lf 3211535)) (node (node (lf 8560118005452542083208) (lf 136352327729216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485861384) (lf 15101321433) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3375433) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 119311039013061) (lf 15101305041)) (node (node (lf 401425) (lf 3473785) (lf 401425) (lf 401425)) (lf 7084346957107568115856) (lf 53331750395977) (lf 16175177901)) (node (node (lf 119309428007063) (lf 11275395112) (lf 119309428007063) (lf 119309428007063)) (lf 1414164371881811994) (lf 66526426865689) (lf 210015244632158)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 7084410014100092207262) (lf 123709890928845) (lf 3178773))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 1744981) (lf 69826438324271)) (node (node (lf 10404368998033204142098) (lf 15033491552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 136904298930389) (lf 17114800321)) (node (node (lf 8265006124671624773776) (lf 116559507521576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953575609) (lf 53332690001999) (lf 3440927))) (node (node (node (lf 237585) (lf 3408225) (lf 237585) (lf 237585)) (node (lf 4228243499) (lf 15033221216) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 30238650343447) (lf 12482723845) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 48934106488855) (lf 13577312605488510992464)) (node (node (lf 6241394717) (lf 11275477032) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401632412) (lf 1558297154291458122) (lf 1144052860462039232)) (node (node (lf 56628540153895) (lf 123157516910646) (lf 56628540153895) (lf 56628540153895)) (lf 14295834821) (lf 123710025195679) (lf 3440943))) (node (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 1630363545496281130)) (node (node (lf 1253401) (lf 868357) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 1777753) (lf 8120901689)) (node (node (lf 4228128799) (lf 15033573472) (lf 4228128799) (lf 4228128799)) (lf 96111964126363120197550110) (lf 68725718605909) (lf 3547567)) (node (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 117661167575174) (lf 9371950412022486253726) (lf 3309887)))) (node (node (node (node (lf 9798992004) (lf 3490121) (lf 9798992004) (lf 9798992004)) (node (lf 11678351531) (lf 131954818023496) (lf 11678351531) (lf 11678351531)) (lf 8560262142083443769540) (lf 1908933)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (lf 12685090981) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 12483354682) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 66526426767385) (lf 1720444884026638398)) (node (node (lf 53328528793625) (lf 119856968712216) (lf 53328528793625) (lf 53328528793625)) (lf 9371806279240076607646) (lf 139103322218653) (lf 3211543))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 14362165334) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 1106026) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 136903762026649) (lf 16980582641)) (node (node (lf 1306066984232058915) (lf 11275124776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12953559217) (lf 69825498701855) (lf 3178789))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 91277957943850287122169894) (lf 138553498501216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480325) (lf 16712016073)) (node (node (lf 47832447049751) (lf 13422362629) (lf 47832447049751) (lf 47832447049751)) (lf 35737953443865) (lf 12617996333166656798742) (lf 13577312604388730732592)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 35738356244511) (lf 122610379350171) (lf 3162371)) (node (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56629748359235) (lf 140202833862863) (lf 3408183))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 139654889193596) (lf 35737416605737) (lf 35737416605737)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 48930482233367) (lf 16643981317) (lf 48930482233367) (lf 48930482233367)) (lf 12416524441) (lf 48934106603545) (lf 16711884985)) (node (node (lf 4228112407) (lf 1187946) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 68725987057741) (lf 3227913)) (node (node (lf 128104447402121) (lf 116561118134336) (lf 128104447402121) (lf 128104447402121)) (lf 57729796874311) (lf 53332287299617) (lf 3440961)))) (node (node (node (node (lf 303109) (lf 3244363) (lf 303109) (lf 303109)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769480) (lf 1613989)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 12617973924) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 7969822190145161560200) (lf 13422878792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 119311441764505) (lf 17114587327)) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (lf 35738356162593) (lf 9298167940976811278492) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 139652339056726) (lf 15906349229) (lf 15906349229)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 10537345173) (lf 1089553) (lf 10537345173) (lf 10537345173)) (lf 104465954168998) (lf 120960776315076) (lf 139654017433774)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091067) (lf 136903761928345) (lf 16980517057)) (node (node (lf 11611218085) (lf 138549740404776) (lf 11611218085) (lf 11611218085)) (lf 4765294659) (lf 69825364451359) (lf 3227943))) (node (node (node (lf 1417361) (lf 3424615) (lf 1417361) (lf 1417361)) (node (lf 16040468655) (lf 16643981414) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 14362001413) (lf 118207768879251) (lf 118207768879251)) (lf 12953526455) (lf 119311441649815) (lf 16175145137)) (node (node (lf 12684894365) (lf 13422960712) (lf 12684894365) (lf 12684894365)) (lf 69823350956087) (lf 122060556427418) (lf 3227907)) (node (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 122610245099679) (lf 3522871))) (node (node (node (lf 1695879) (lf 3457393) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 16040714443) (lf 68726792478765)) (node (node (lf 84628054144109948558278664) (lf 17046683653) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136902151184537) (lf 66526426882121) (lf 8389500989)) (node (node (lf 10805829787) (lf 16644186232) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 123709890977997) (lf 3293453)) (node (node (lf 6789194545579406164104) (lf 12885737536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754491495030974873608) (lf 12986944728738332016672) (lf 3547567)))) (node (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 7315267629) (lf 14227947604) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 129757942939812)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 103366442385556) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 32437673615379) (lf 14362402902) (lf 32437673615379) (lf 32437673615379)) (lf 35738222026797) (lf 136903762043081) (lf 17114833121)) (node (node (lf 87046201075363972919820304) (lf 100066832859176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11806208975238779502624) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 7822122132367603810436) (lf 11274616837) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 990910679573102740) (lf 62129856913457)) (node (node (lf 2214830107) (lf 17046757502) (lf 2214830107) (lf 2214830107)) (lf 12953559197) (lf 9150593986187708924056) (lf 16711950529)) (node (node (lf 30239321546787) (lf 109963377180726) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 105785658223678075989245982) (lf 3457321))) (node (node (node (lf 1679533) (lf 3359083) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 16643981418) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 61030211084331)) (node (node (lf 6715326495144419672198) (lf 15033171973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 122060287959190) (lf 1024085)) (node (node (lf 14832607389) (lf 14362484822) (lf 14832607389) (lf 14832607389)) (lf 69823216705583) (lf 53332555817045) (lf 3416479)) (node (node (lf 89464347790445215167578120) (lf 123157785346106) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 98530627489893313900199942) (lf 140202699579551) (lf 3473723))) (node (node (node (lf 927837191354318982) (lf 3375481) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 1712209) (lf 13429788191944845393964)) (node (node (lf 84628054252200188107194376) (lf 1187975) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638710399003) (lf 66526963769429) (lf 16980484285)) (node (node (lf 10671579287) (lf 17046839422) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 139103053766869) (lf 3244303)) (node (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912455614661) (lf 123710025179297) (lf 3162439))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906181) (lf 15101304993)) (node (node (lf 663569) (lf 3506553) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 62127843418185) (lf 16980484301)) (node (node (lf 101715094446217) (lf 12214255623) (lf 101715094446217) (lf 101715094446217)) (lf 1414163272302936090) (lf 66526963769417) (lf 210015244632126)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751548574) (lf 139103322218709) (lf 3195157))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 119861129461846) (lf 11611234469) (lf 11611234469)) (lf 13826097355) (lf 1612349146718330950)) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307581975) (lf 5973385285) (lf 69826438291535)) (node (node (lf 87421711769747) (lf 835591) (lf 87421711769747) (lf 87421711769747)) (lf 11658900736126696652828) (lf 123709622493337) (lf 17114734817)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (lf 12953575601) (lf 69825498701911) (lf 3178785))) (node (node (node (lf 368657) (lf 3440993) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 15033253984) (lf 4228243495) (lf 4228243495)) (lf 14832771277) (lf 16712081641)) (node (node (lf 47830836387863) (lf 12483338298) (lf 47830836387863) (lf 47830836387863)) (lf 31339772715033) (lf 1540282755513507910) (lf 13577312605488510992432)) (node (node (lf 4093878293) (lf 12214255633) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 1558297154291458074) (lf 1144052859925168320)) (node (node (lf 56628003266595) (lf 12214648886) (lf 56628003266595) (lf 56628003266595)) (lf 14295867589) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 647215) (lf 3244397) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 139654083887216) (lf 35737416622121) (lf 35737416622121)) (lf 100949364644900102929465414) (lf 1630362445917274154)) (node (node (lf 13745439023113) (lf 1089642) (lf 13745439023113) (lf 13745439023113)) (lf 12953526441) (lf 53332287348821) (lf 1693419987324829752)) (node (node (lf 6375612447) (lf 835601) (lf 6375612447) (lf 6375612447)) (lf 96114251527134608856825886) (lf 53332555767885) (lf 3383707)) (node (node (lf 101716705222823) (lf 138550948364346) (lf 101716705222823) (lf 101716705222823)) (lf 117661570228358) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 12483657899) (lf 136352864600136) (lf 12483657899) (lf 12483657899)) (lf 7969930299079227113608) (lf 1908901)) (node (node (lf 1712273) (lf 3375485) (lf 1712273) (lf 1712273)) (lf 12685090965) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 7969822190145161576596) (lf 12885426183) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 123709622509781) (lf 1720444884026638398)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 139103053717709) (lf 3227927))) (node (node (node (lf 1368199) (lf 3473751) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 1612349146650951718)) (node (node (lf 10537312403) (lf 1089543) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 121510599237781) (lf 139654084813006)) (node (node (lf 102815008776339) (lf 16107044871) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 136904298930377) (lf 16980582625)) (node (node (lf 1351717) (lf 11275157544) (lf 1351717) (lf 1351717)) (lf 12953526449) (lf 69825364451415) (lf 3195173))) (node (node (node (lf 630813) (lf 3539297) (lf 630813) (lf 630813)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 15906611405) (lf 16712016041)) (node (node (lf 84022336846697872777953286) (lf 13422862408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023593) (lf 1540282755446259734) (lf 16175194345)) (node (node (lf 12684861595) (lf 12885426193) (lf 12684861595) (lf 12684861595)) (lf 69823350956091) (lf 122610245001371) (lf 3187075)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 47834058006599) (lf 140202833862815) (lf 3424567))) (node (node (node (lf 1695889) (lf 3375473) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 16040730831) (lf 62129722712141)) (node (node (lf 48929945346057) (lf 16644087928) (lf 48929945346057) (lf 48929945346057)) (lf 16711622825) (lf 53332287348809) (lf 136904768684216)) (node (node (lf 6375596055) (lf 16107044881) (lf 6375596055) (lf 6375596055)) (lf 106115691372719) (lf 68725987057693) (lf 3178765)) (node (node (lf 101716168319113) (lf 117660629778496) (lf 101716168319113) (lf 101716168319113)) (lf 44535120453641) (lf 12986944728738600517712) (lf 3473729)))) (node (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443753096) (lf 15906709669)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 12617973908) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 123709622509769) (lf 140203706269886)) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 9298154428528259072156) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 104465954168982) (lf 120960776315028) (lf 1974385)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 8265118743802991411352) (lf 16980385985)) (node (node (lf 1384613) (lf 139649252048936) (lf 1384613) (lf 1384613)) (lf 5033730115) (lf 69825364418639) (lf 3375401))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (node (lf 11745452199) (lf 16912449638) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 136904835670185)) (node (node (lf 118209782161559) (lf 14362386518) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 69823350956079) (lf 120960977551514) (lf 3252619)) (node (node (lf 57727112241161) (lf 116560715481146) (lf 57727112241161) (lf 57727112241161)) (lf 56630151012419) (lf 140202699612367) (lf 3359035))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 14966972615) (lf 68727060930637)) (node (node (lf 84628054252200188107210772) (lf 17046741118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614182553) (lf 48934106505241) (lf 8389369917)) (node (node (lf 10805829783) (lf 16912449553) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 139103322218715) (lf 3326221)) (node (node (lf 8560118009301034123428) (lf 12885770304) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135754527523827993837576) (lf 12986944727638820388896) (lf 3391811)))) (node (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 61029942616135)) (node (node (lf 84672462880915) (lf 3383707) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 8855378520966094717072) (lf 61030076833871)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026781) (lf 119311441666201) (lf 17114833089)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238511067168) (lf 53332690034767) (lf 3522841))) (node (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 66528037642313)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 1761367) (lf 62129856716849)) (node (node (lf 1946378261) (lf 10200743953) (lf 1946378261) (lf 1946378261)) (lf 16980123837) (lf 1794139) (lf 16175079617)) (node (node (lf 56627600613411) (lf 116560447045686) (lf 56627600613411) (lf 56627600613411)) (lf 11953868503918561476612) (lf 123710025195735) (lf 3506473))) (node (node (node (lf 918828892453732484) (lf 3391851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 16912449642) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 59930564976683)) (node (node (lf 7895918115861830975622) (lf 15033475168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184567) (lf 118761685827734) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 14630469649) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705567) (lf 53332555817037) (lf 3449251)) (node (node (lf 89464347826474012186542088) (lf 12483084346) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98531217821735768159698950) (lf 8265145767599913156766) (lf 3522875))) (node (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 53331750412361) (lf 13429788193594314162220)) (node (node (lf 84122774184073) (lf 10200743943) (lf 84122774184073) (lf 84122774184073)) (lf 33539064422427) (lf 53332287332377) (lf 16980353213)) (node (node (lf 12819095707) (lf 92369177608216) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 121510733455517) (lf 3260687)) (node (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 15101321425) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2466235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4a5aac069024a1dec44687a096a70e7c11e86bd15972a0447a46bd809622c400088ab0e121c1c23280690ef61d4c3d081250b422374397873311da23a435e86e695031c6438d88ed11d21b9c13987598c7e2a0445e41e5817e1d640648acb03c92d46197831283cb2324460818903ca2c6c4768b4185be22b41b783a3159a0a540db81d0963722b400782b38db61b6446888f1067e0b5458d829683cb23045a088c111922cfc459833f05aa0ecc14a82b30e6a094411681e5050d2d3e39e88ec967f1b644784ad7918a0dec47a4acb832e23743ac80c911822b2c07680eb017e2cfc1a38ad716812d3619a8312967f065c46e87590192230456580ed01d62cfc4768b378e461cbc47a88f10dba234429282db0dde2d1445e8b3711c12d2e58f88bc9693077c45e4b478ec21fba5a2c6310e4623d432b88e1119a2cd41e988a5155218aa5a1c885155218a25a0cb3111d92cfe0cb88dd15af1b644788b1f117a2b3c56b4b3d878e017a567c015002209cc3208acf03b12cc616d82b696271d843de4aeb8db21c744784759822e02fc3ac8347162623b457588c90e4a2cc2589c759068e045c05f86db0db223444788b1311921c7c598c8f5151623141ad8b2711812c8e344805e9627235405f819715ea237459288f496171cec382869911d12bae0cb88dd15d62bd60b4804b000222ac1a78355024603443d0888d0f192b7e2e985550ab2138c2208471084d224644988908eb31d6447048018dba23423accaf511da235456580ed01d605a405f804b000222ac56f88c101a22c8c3c5878d0f1e1e4447a874f0ea61d5c3ac87a70f421df44008123024a2c2c45e8b1311ba065c59c88c89627146459b4b0b85f6235459188f5116622b402588b1161623240ce85a11626114c57281cf00fa0dc45934b139162001445580690d521c3c451875f10aa18a431783dd0c6a2cc2585c38f032e2ccc46e4adf802a004415487cb0ece1edc58588bd15be077a585cb0b167a2324179864f16252cf63278b0e9677144c3774b39915a2b34593825d03a12cde00a801105b61bbc3188b3503be2ace559889c966b1ce4383869311d12cce28c82e3159a0adc0e783890b961372591c72316452cc639d88e895bf18dc47487390e762b7a597c6370e4223a2591c72515bd2bd656580ed01d62bd44608b2311c12cb62d087089657065c46e87090a1e2ca62cd84dc964f0b5415b4b258a1e172426e4b23802a004458f88bd0c762c8656781de963f22b400786db11a20b5c0db8299163702cc0064af595ea22f458d8b1d8ece1f2c1544b1b802a00443db8af995d2077a57ac2a90f961d9c43e88e10dce18c4319863911d2233436d86d911a223c41e281b70d021872565c0bf15962bd40648af896330d1c16b82b295f3230445e81bb162d2bd657c88d5159622f457a88ed11c22c2e3188b0f11920bcc377873b0a3a23a431a88cc95eb22f44708639119a2c2c57a88c895f32b2c45e81bb017e2be44608b1785ae0ae257cc8d5159622f407680bf054e2be4476864f161e23241798b1311c12c5644988249627005c00886ef0a321474392873b11ba233447a88e909162c4634983fb0e0e2bec4024b0f832e237428c8b0d85de1bba57cc8d515f2065c46e8b0d115a1b6c468850f09ba137c2e383e2961b2354585c197160e2372584c68f0cf92c1e28b86db0db223444788b05878a161c25a4b038796138a580c2e7036e07da57fc6930dce1c1c57ec87d15f7227c44e4af991922bd445e4af7836e0a5257ac6d911e206dc578c2e715e12bce440888310e52bc619f829495032a044664aef8ba6138a540c8ad001e1b6c36c88d111e206dc2888a8095db0f443134aeb8e4623d2001c8b1000622ac03481cd0efa1ed643d87b495d318ec4704ae78ece1f5a572c8b3115a0b7c15d837106de01f2567cacf0f792b8e1e2841695ab0fdc406c76310192b3e3b088850dcd2b2e0dd80bf159623840e288c1159e18ec56a4acf918203b407580bf159d2b861ed84c708ca189a56fc8c9032e237256dc82d1106228a567c0150022078c3de8761110a2b3a565c1bb017e2b2c4608ad50db223c456d82b895bb1a743834adb85aa232456cc19704e6237456bc73311d12b5656688ec95a70f2c3134ad18a22137a567cacd0dce23b2566c2db05712b2e0e288e095931c7c4784ac7913e2142562c0b905e21bfc14b4ac3816612da560c3c709620a6c19e8abf8676017a55ec51309b9217644f885c9577110c115805e95731a3c5224ab783b62ad64288ab3913e1eda558c37f06fa01f2557c0cd01962a1a556c2a90c522aae3e88aa990ee215a553c37f0bba1c5a552c1330aa92a8e1e5847a954303241554a9f838a0aa254ec76710452a6e2c0805e95331dec54bc0510ee31d4c3b84a958d1e18a23a6c74d000d2a4e00380510e9a222c3b74a9190fa2a3e44f87ca951b01a4246877911162072545c32906252a261ad8706950f07240e58a85800e01a43a8888d0ef52a0e3bd806895030034059829b0dfe12da53fc0b3097129f636d8a1894ef02e425c4a7194e229dc0db89bb14f70b3c4ce4a79943618cc50f4a7794e20b2416281b7134129d62728a6f096a0f14539ca731452141c5014a7389e213d45034a71857e0a52537ca6f14e228542788a1894e313f42758a2894df288451884e71495) (ReplayFast.packedGroup 6 0x130c1cf46bd8d7a232439e872511ba23d43c6c5a70e111af608b839b073e130c47a871911e22d5c190837b1189130e02588b1000222ac38487070b6e16bc1208b54854b032446080bf09ca13e427984f7098603c447688dd119a2dd439e87390e46232447488f50e1222743b387e916ee0e7a151c3f31199048e5c482a5009605a400088ab05460a7c068878d0ea61e84092812311aa079405f86bd068e2b2c15f82b695970d1c0f280bf0026004407e879d0ec6221c15b86e705ae2ba445e46bd8d7a0b4c5a546bd8026004407e87950f321e743b3875f0ec622743f688870d7a23245658ac911e92b2e38486d90b4223c439b88dc8d7b0e6c1cf832111e22b2c35e870697130a94285850d11ba233458388d4854b0a8c05f88ed054a2dd61a38b3096db1c14385cafb10850a96476804b02d2000445582a3053e03443c687530f420494091878f0eae1df446a81e5017e0a943854b4f84ba01f2599c827153b17dc40cc75f108d1c2e40c88b111562a7439e87310e4a1cec46e88f111ea23a42d085610be2210c3b3889d0e161a6434d8068953b0bec46482cd117a2cc454e88f50e321c545b688f0953b005c009870316662d3c46e88d10b42157438484ab153a227240cc013002203f43cc875f0fda211c5668b3104ba20641b9873d0e6223d446e88f10b422dc62b085f090330bec464839b064223c438c872f11ea0e2446e81870b422af42f8855d11a10a96476804b02d2000445582a3053e03443c687530f42049429f812311aa02fc15282df0e7a1c9457a8ab1119a23445688abd08ee17841b882b6854b23b446a8387054a23d21c3cb7116610a9638184e505f62b34598825d0712061c26e42a391aa07940b480bf11820e1c46482a505462062564c6d915912d662d585f508b7116c3824b49801a02cc04f4b0b802a00443188657169120661a38117103223b436c88f10e3e2a2c47a835b1189206608b804b1162004c008800111561cf439887250e76237447888f511d20d841ad81230f421d4c3bd80690b561a642418b0b113a22943b387610f2a210c40c80fd0be62bd4558855b0ac2233446888d915a20f2c2ab841908cd2b7e54787b6854b07940b4801300222b7c1528b5901fa1e543b3889d16ea23745c5804b1162000445587090e0e16ac2d0824916a92dd639b873d17112d6657a88cd09ca2d645b1c8e1038a22f45b182f30ddd2b7e0f280bf15be2dd45c5c8f50e3e1c945c4c8f1170f1b644764b8581fa2dfe4438b7d909a1e725bacb1d058e0b2c45e88ed0e6223c44008b4f802e00442898abd161a137c2cd86310cae0f2c38488cd15aa229a58ec013002203f458e879495bf02fc0788b4f11ea1c9456f88ec969f13945a74ab18a0a13fc5584b5991da142c46e8737167d2d3e5be84dc95eb14242868ab1969e23721c3c8c111aa07940b480bf009622c400088ab15622d641c38af506a20d2447a81230f421d4c3bd8069159f2b7c4768acf0e421c8c47888e911ba142427f8483119a23445688abd0796166c2e988e111b21a542b085f30c5e2b1c4214b4783be09cc3de8b47073d0e1e46088d5022e2dd41c388f10db2230416188d5070e23c45b886dd11aa23b447a8b7f11812dd608b8b7497071a743174b7585862da44768b8311e22d5c5ba4b83959e1cbc47a8b8191ba13fc5bfc8d1157a2df62cd870916f7228c3af87cf05512de61e084b496eb0aa41cd8b6f8f96227c3f44b5991aa2ac446081e5017e0a9c5b78b5896e71d7c4404b6f91aa045c1c388f116e223d45b988ed16de23545b988ed16e2045c1c388f109ca2304161838f07360e7c18d8321118a2dd427f850311ba233439c88e916ef09cc5b04b7591aa23b44688abd030e0e2c12c831696e7045c1c38b3e96e3139438a84dc870f2304161838f159e23d45b888ed0e5e237427f88d1157a166c0c38709070e0e2c44e82590ece0c5c3f4831b07352dc627285050a16143446888dd160a23325b2c88111061fb25b1c8e10cae071445e4b5985862d9447a8b6911da2d8c4788b5916df1fa43b3889d0e12166c5b6cabd10012dae3ae885f0cd12d8e272872f16c52da627285050a16143446888dd119a2c1459f4b67878a12d25b2c4e515be23b43918b6391ba142446688e1038a2d8645e8b538cae2c3256fc5050a16234459288dc959f1c7438c88dd0a1623b2558c8c1058607940b48013002203f43ca87990f3a1d9c3af8763113a1fb44438adf16a62b3c4788347009622c400088ab07360e7c19088c502461e843a9877b0db223b455888f50e121c1c120846500d12ac645988ad116222ac558872108a623a41358068959f2b3c4604b53868e1e643af87ed0f2a1d9c44e816916a623c41a388b3115a012c458800111560e6c1cf8321047a231409187a10ea61dec0348453156223d45afc70908ca1c1a5adc55b0aa92b7e3ce8763110e1e643af88470fda1e543b3889d0f9605a45ad8acf11e22b7c47a8b5d86aa0aa256fc169022e02fc02588b1000222ac5ab839b06a20d2409187a10ea61dec03486d911da1c8439188e911ba120c56f85f50b3e2362567c75911ea0d54383839f0d7b090435e47598e321c6c47688e90dce2b3c3ac4b5b82d20a9c5a988f10f321d7c3f68b59822e0e6c5abc31b06420c4c4624b538f3a1d8c44387990ebe1fb43ca8767113a)) (q (ReplayFast.packedGroup 6 0x18a43618b5507392ac645988ad001e1b744688529036e010414c829503fe12c405d822f0c3a017c341828880970afc37788ad16622b3412e81d10c62005c0088b53119a012c470480790a2227c40247ff81da032400280bf11821ffc46e8b31159a0d1c0dd8b368fff23043ff819711922d0459347ff8026004407e87950ece22743ff88c90e4a23d45ba878c8fff004400980fd0f321d7c3f687950ece2274598834707361e3447a871906f623c419088c483bb04cc2ac40ed91aa001405f80ed01d6077428c85130a3a237446888cd100e232416187ff16ea2302403c01700261cc439d88068fff077428c88dd0a26234428e88cd156223d43ff88e09563005c00987190e42201e47888e90ad2122c400cb3309551ffe27088e90e5a1ffa270c0170022122c31a8b1083bb005c00981dd11921cf4398873b11ba23c447484e111a215a425588250eba211459485f089c3077446482bf002e004455e84df0b361bbc1e5863109c2233424583f70bea1d5e40c880889c3195c45e82c7167223020eec8b3115a0b0c16688c1117a2cc456681cf09be137423b818700f903b646a8005017e005c009801101da138428c85130a3a1bb446e88d1119a1d5c46487310e7623c40ee88e88eaf0d1c00b80130022065c07e87970eba2094255856911e21c6447a8355056e2302270c8d5017e1384464873111e2200439d88e90e4a23d44568abd09be11dc3ab83e289c3235400280bf002e004c00884e111ea1c8c38c88dd11e2065c07e87970f321d743af8825108e201c55e88d10ad212aa403c59b0ba617c42b088d889c303b41a380bf07bb0d5459888c0870f1a9c38240ed91aa001405f80170026004407688c90e7a1cc4392873b11ba23c447a88e9070e144c28e88d1119a07762b4848b095620943ae8807108a0fcc0ee85ee870f005c0098011070e233424583dd11a215a425588250eba201c42283f30bde0f2c2cd84e087bb122c00b8011157a137c2cd83cb07e60a94402438790022af4568859b08ee1c2444e88a30ece1d7c3db87cf07ba0e1c46040ed91aa001405f80170026004407685190a26147446e88d1119a065c07e87970f321e6c3ae875f0ec22094423880b095615a4478872d11d2122c2fa83f303bb166c58140ed800a005c009801101da23d4391872111ba23a40cb80fd0f321e6c3af87610fda202c1cf8273117a2c345a98631119a122c1fd40ed91aa001405f80ed03ba2342458c48b0b3617d20eec1dd1157237439787ff8dba23c23e0c2db0ddd07760098011032e03f40ee879481db235400280bf0026004455e84df0b360f2c07688cd0f8203f40cb88dd0e7223a400b80110e1222743b3880507ee18c43218b0f11791f063ca82a58ece227438440ed8b36004c0088709113a1d9c3ca80fd032e23742fc8b66800b03b4152800481e31a0c02f4005800a03c23ddc7650f8103c65b488ec800b235407880bf000a232427287250e762bd455888f511d22334468875795a20f8455e88e10796166c3498705113a228c3b3875f0f6e21541ee88c116c618b458586370dde0bcc45e43dd85be2b9437781bb16150e1e5b182a8824b220c3dd4005800a230446a80f1017e2dd4092838711e907960c3825d0711049656682db09ca1bbc31881bb002a004409288bd03be1edc0eec767113a2ca43844005818a235407880ed09ca02fc458800511560794153835506a223d456787230e4201a447088dd11d21df42848757119a1ffc1ee8b61002a0044597827303ba1e8655a862a83cb13940f288f50e461c8447088dd11d214244668b61002a004459781c5168d07964708125117a07145c08b350e722274474876704e61fa41cf412589ca048e3278b0c800307940b480bf0246032446082a5000223b409287a10d7b0b4c16888bd11920afc35e47a18022004c07e879b0ec21ef41a38b1f117a130c0dd82bc898700540088af8824b049446484c3057e0b4c35e88bc8ea70dcc59346bd95ee0cfc59f44c38026004407e87950ece227456486d911ea23c4384873716ed0496009801105a203f43ca87990f3a1d9c3af8763113a1fb444386e70db2130c47888f50e3623a458f86411179000609180c9118202fc5ba8123019223040f282a502d202fc5a2800111e9012e5c883d315aa2162000c6bd057e22cc45687250e321c8439188c911e223a446e82cd117a2b3459881bb039e0e0c1bd88e100fa2314229832100021d9c4288b91161a012c36e88d10a522e3a025c635119a06dc57b829902b20d14117823503fe102430e4001809622c400088ab0fd2210c1ce826b00d21dec3a987a1024a16745b84b45817e05a40f28123019223041528b44972318c40dd865711c22e3e4668b8d87a618aa5a2c6bd057e2d14464873d0e621cec46e88f111d2169c384889d0ece210c2fa85f1091615a446688d1171714a45c4c64d0ddd2d1635e82cd117a2b344708b450e122cd45bbc5a711b92d1647081bb071e0afc44e88a30ece1d7c3f4884310aa2d541ce8b4511e21cbc39688dd11d2169c34985f50d8618a25a2c8e103762ddc5a28b0d0a4a20025bbc6f111461d7c416889d0ece210c38188dd0e8e169c32a85f1161a15a44688529119a2d5e1e984c696ab0c6c57b46bd8026004407e87950f321d9c3af889d0fda1af25a5c369056d2b2e1bd83128987) (q (ReplayFast.packedGroup 6 0x2eee059829a96932dc42e9805300ae17242ca8bbb011a022403688fd116e2d2426981d3001a02cc06a84b90c1a18540fc82f905312d2602980570b92174c2ca8b710ba601ac0298b4902720cd438a8bbe969323f445b8b48977f01b402a8bbd841a0c425ddc06d00d623f402a8053116e083400680b301b2027c09c8bb786f62e8e19a8310971f022c04482bf058a0b444a4894101ae145408947e381ae1f8a5bac0b905f12dc602b805316e22dd42e485d30b252dd65c7895916ea2e8c4b84bb3811e023437d86d697471b6c396897496eb17e45b8896512fa25642cd855b174625245d9895516ea25f42cd851d176e25a25dcc8550ebe228c3824bb78d261c14451875f10aa19340478089082a1bbc1e582e3176b189c31b894497672e7c5d8c8430ece22745d7c705175b1a444b64ba392fa25642cd8ba312d12ea6398895097471a4c382889d11461d9c3af884310aa2e7c4aa8ba90db625d45d18bab8a3a1bba5d4c6930e0a22743b3884316ea0bc4175894112a22e9e27f8ba5832e17c25d1c6310cae25145d0c1c50c512e7e27d8b9d891617ba5cdc35516f613825ccc8a3172f220c3e74b9591462e4e44188549723014c45b80d701b202f25c7cb7100ae014c2cc85bf0b2d2e1e38f8950970320c442687d296ef022c04482bf05a2044c4a04b7192b22dc45bac6db12e9206640c888096e301bc035805700a617e42f187190b312da60e28b6384e607825b0c08b011201ac47e80df01c60b6408a4b598e3a164a5aac4c310f92d1e06484c8968b1d9c41484c8968309cc3634b3f868e2cc44a44b398d1a1b5a59bc71912f12cd6348870496670d1c3844b2f8e3225d2594c05700a62ca2595c19715612ca62578592963f109c2ac4b1d869e2cb23f9c8a907361d963b287f296370f4c588c69d0c4d2c3e2d3870496170b6c14a4b0789161b12581c69d0c512be62ad84ba95eb166c2a84aeb81922ba61a482aa95cb156c1de84ba95b307143154ad78f96227c3ca4751911a1d4256ac19515332a640344ad1900e0fc2567c6690cca10cc2104ac98d3a1e0a562c18f06a60e7a54dc2ef03fd2a0638d89708edf1dbc028474f8b3616843a748e985a625123a7c55112c11d363a7874c9193080c10385470a8a046c090841f08362a4a408c88b1021230616e82b49173112c1e448ab946a144c51248258ab21544271809d0b0604d2405c58315351ffe19f82968fc7145426f47d790ee202a3dec59d0be11e761ad878c8f070d54383476383760ae23b0c7671052131a3aecafb111d000600088ec8d7b169c270c3550e11116e1e985a70f1a0f7656d84c68097220c416400188b6000445c80bf0d7a012c29685350a66234446688dd0dba23c439687190e6223a447a83dd1191012e00088b905e2138446e872f11e21b74468804b0ddd138622d86bd000222e405f87590096234436e88f10e5a1c64398864d11d223d427088c88097000445c82f1017e22cc456800f00951d6617886ee8d7b000445c82f1017e139435e88d10172043c3ac88cd09de237430384b68eb30bc45c446bd89ce22aa261c89f1051116e00088b905e202fc46a85210dde130c22d88f10e5a1c64397873111d223d446e88c90c9a138646683dd91c213841a383dc8c3f09cc0f144c391aa000445c82f10a421bbc22d88f10e5e237426188d109f6193446644c38a4202e456284b688b7000445c82f10a421bbc05f88b3115a003c36e88d1009702e4327864d00860442000c04b11da1af4000400580d20d94001c77f10da1f8a000c0010192230402588ed00062c6c46440038002032446080c7009623b4002801300221b6458f88f1117a000c47a8aeb11ba065c07e879d0ec6221c37386410e3623a2001c00311ba1ccc22d864111d1000e0098011032e169c07e87950f321e6c3ce87670ebe1d843b18829113a211c3de8887098e1e343828b590dce0d5c261861f00050e5e31982b387a6189a151c0b30266027a000c04b11da22b400782a31182000415988c880030a8c46088d5009623b40028001017e0054009801105a21b6c58f88d1117a2ba4373887d110a221c3b387610ec61f5c44e87bd0f3a078c0ef80fd072a0e5c0dd8b2b060a2b5c15e445b85a2005400980110dce221444387610ec61ef43ce81e315b203f2153c45908b50a8e02588ed11aa001405f82a711921d64478871f0e6e1cd447a88dd11d20b2c15186e70c662382151c013002221f443f8885110e1d9c3ae87610ec62274412880b0f3a03f415187050d2623823acc04b170d188619482948547005c00980110b3617ac2f484ab11a21374271851107960a8a153c04b11da0b2c46a8005170e23c4153819711ba2bac3998b0711ea23a446683550c7e2bfc47042a7809623b416580050026004407e87990f3a1d7c3b187ed110e1b9c31088f50eb22a04153839e8c43004400980fd0f2a1d9c44e8355163a1c1c31088e08eb72104076c0690eb61e0a025c0ed0192230400280bf0ffe03ac0254ab1891617d2025c04b16622b341a38ab111921cf439887250e76237447888f511d2169c3c6889d0ece210c2fa85f1091615a4466852911a12ac612e81bb0dd20afc072838f059a22f44708ac911ba1cbc55888f095930e3c1a386e9156223c4396871911d223d434985a70f1a227445187670ebe1fa442188550bea) (ReplayFast.packedGroup 6 0x20a43848be916ae2572153c42312ea0a9c1c989550f9625f42118975012e258402980570ab625942c98ae30c622f8c4b447cb884625d404b89610bca023c0448053116e23f402b871d0e3e25942c98951078a2b8c20786310ca20f2c4a282cf0f9625742ce84f1098e2a765aa86e68f970f1426e84b9013200321c9c42312ea18fc3ae809712c2179402980570ab62f9c38e871f12ca164c4a8850707262e3c38b84dd0dce2a741a380bf10fa250444f80d70f960aac4a44be7884625d435b86ff12c2156c5f382a712c92fa61a3806b00a60d3c4a68313026e027426e4be792fa25d42f385070b422fa43a44ae3811e02245714be38d26023c04485a10e0a228c44e8883113e21544218b4912aa0f14569840e88472584396897112da108c318864d0c9e25544b489450d1e1cbc4b2848b0e321cc44be89510b421c141398bd1914a1b2c5b0c87710e9108e4b6872d12e2025c4b085e500a6015c2ad87190e5e25f44b285930b42108c1e288fd00de25a41f184d9166a2d844ae44238e5e259438c872d011e022447e806f082e25541f184d912ba13bc2114b6191460ef41e2888312aa202431a84ef15030f4c24583f08ebb2f443ae439395021c744b2895d0b3a0e4c5b086e697bf2d245edcbcf098d2f46036806f0e361ad204bc603012d2ec61a78706970f1a4c1e983dd0e092ca606482c3168e0d543becb8105551dee1558aaf05511aee3be806887db0f4c26542a78db21b6c4bc858712b1025e27289610116022402980570ab625942c9859516522f6c153810b0a2a14ac29682bf12ba25544ba859d012e25f454086e707272204441884717a1025e29689750a2a25742ce852b12aa0394272855b0726025c4b8863f10322d2204bc55b09ca16741f6878d02da1c14125868d11f201fc5d986310dce21fc43e8893113e20dc41485450a8e131c22e809700d21dfc43687350f22254427080ce87db228c44e8883113e20b44408843098e1b9c1f685ee854f2594272855b054e25d4294851312aa257438c872d084725f42ce897109162ec42f742a7854e25f44a084ad12ca13942ad8b870d7614444ae859d0846220c423877a970f13945c3895d0a222f8c4aa4b879102220c423859d0ef717c40cb8b868d771b7c27289550a762a045ef86e6854f2504256896509ca156c2d082a70a22255435d884b109a229c3bd4baf8c8a1b9a3bdc5a10ef6220c44087050d1a2f9c5d7897097cf2ecc31886e705a6192c4a2477b8ab6211c35dcb490be225c40cb873512a10a9e4b285a10dbe2504272895d0a760fa42118883108e228c1534423811e02244168881098e0f2c20886310dce0b4c3288944854f1e342d08705049623e403f85f10bde063415380690ef61de4446888b1026207435d887f10fa224c44f883710521514263842f0772123c59a84228d7717c40cb89510bde1c145f5894905961b9c39a86bb12e12f6e05f8bdb12fa2f9c1c9c5a109ca23e403f855b01ca1454295852d12ba25544ba84c9105620a44188893113e213441b884310fa229c2a38b490be217bc3c6870512e204f40b082a70d1a092c5d980690c621dfc373886d07261ea40cc4be797b625f42d080bf09ca01ac47e855b12822f9c4ae80e1099220a4418889f109a210c4538bea9753065c5d44beb811a022c3c685f1068e065c4a8833f05aa0eca5f3c94112fa12b4272855b0a22144c4aa89750dfe1bec5f48be712a12fa6046808b0e6a25c431f8b49108e212c441884d1102229c3738709057e0d1c1d94be7971e2f8431886450c3a06dc4a24be58e1617c25edc4e50ab62f6c28885150a2625544a0897517c72f7c54eca810e361c7c373897112a22204245819715392f860cb85f1103320643734bdf971e2e1a540c63f15012f6e4ae859d0e3e25444ae80bf09ca1324414889f1086139438d85ef0be225c40cb848b128214ac4aa4bd196922a025e1c84d10952dde47e88b700192dc62be86db12b12d163918bc88ecf04cc58f475d80de01b435945e58ab6166c5b8875d12ba17945e8897116ee25d45e189510ece25245ee89410bf21c544b28b3109e62f6c05f8b4510851d9e5e18b7116ee25d45e889710eba25742cd855b0bf225943b384f317ba25023b3c95117b6210c3b3882917ba2d1c4a04bdd81160224178852d17952f6e04580890bde17c4245819712aa250429482f117952f660cb8b4717af2f3c2f84bc38bca2ddc392897496ef2f0c5e64b61858a0b445bb89491282034c05c8b6097a32f0c4bc85e50e422f225e7c4c310852f0e3ae8b7100de01ac2be85870bbd17963ae8b7100de01ac2f185730bc92cbe382875f972a18b23aec75d12922cbc4be8bc312f22dc42cd85f912ca2f3c4ba851317a21bbc15f875e97a325f4318864717a219344b8895512d2122c349870517ab1b145e9c89d0f9f227c437475f85d60bbc4a8894506aa1384451875f0f9e0aa40e2896897a325c4336896c979f2cbc5e18bcd8db225e25e5c0b902291d765978bc312f21d745e4c6d912e91d76597897d178625e45b8859b0ab6144c16d86ef0c8e25c45e3831b12da19b459a875d0df12f1e3078294978b0b940894bc396e201bc035857d0b0e17825e0c68f0c4d2d2624585070bdd2cbe02980570b92174c2ca8b49165d2efe05f84de9693014c02b85c90ba6165436f871f1691)))) (q (q (ReplayFast.packedGroup 6 0x1e43d80068f6321ec3d8478f90f61e3a3c4c87b0f111db643d876c8f5f223440947ab911a1eba3c3c88d0f0d1e2e445878a8777224c1dd41ad912606b23d2c893106d1e8e44987d88f3f227c41a414b8fea052a3c0c7f50fbd1dfe3fa879e88cf21342334777909a20c2233c81b08cd0eee3fb83ba849b1f1412641ad8f5606b20b9c7a502e5052e3d1814a80d31e0403447738efe01a2028c77700a11d563b98050800f1d540034aaf8c6625c447586310c7626c40db8639141a0f14498800d016612ec14d815d0c3a08d4227805e950f007c56040038d26000a53ac025155d0f7e0138a86872f1b7c53a42798d1e0e5a13bc2f7181906c60428278833b021413b4199810606620cdc0830339029e041819a8027004c0534015802a06c2068c02501a1073601381cc877f00a41ef4017802e0efa246c087091900e60088038806f004401b4491810e1242247c087091d00ee008803a986b19345d54c3385d6188245cc01f1171128e04784a287cf00c41f343e580620f921f1c03107c5010e0158042893b023c24e44a1811e128224fc08f093d02f600d80bc850f02341434285811a0a12145c08d0515068604581a0807f00ac01f4041805601020d1c08b0345037601680dc81bf00b406f40e1805a0382071c02d01c50f2600f83c88513023414441a5811606920e9c02f03a5074601781d0986310fc2134c2f8c9e1bba616c4f9168d30ae5a3898890ef138c50a486390ee218a42fc89310bd30a62858988984f0f0c30e4c2583020c4a3bcc77900d1308e115820c98431b645114c1f87f20fec1da83be983b092c12482a8983716b4384477580a220fc3ba4c198b5e131a60bc561142d2f562458bd5161d30560198bfd84ca07fa43ac87510ee21223a8c751000d2fee1738bfa8ee32ff42fa427584ea01443b887c8982708fc11e82a88ff722343fd4c11961e303e5e986c6981b00f429a811298172b6c5a34c098a6a1bba603c22706210d9e0e4862880071a5434b806900060d9a602c69d0e09300e2e9871691070f2c23e840e905b220c41684c890a31b143e7c7cf10a1300632b8baa97ff195c3774bfd88fa10525fdc1b70c412fe6448887097ef01a43bc876881e31a1407847fd91161ff242ac88310aa18a25fac35b06092fce544870717df0d3c4dd477d81921df45ee4bed97aa2a225eec0c909ee132a5edcbe70e0d2ece31688551106228c3834bad84b608322c8c5910b1e017a0f8c58b0b1a017a0f7c1f103de105a5d4c5a50bea115c2634b9187560e8c15a4b71830e0e225a7c48b0d1e18d433686c4968b0a6414a815901792cfe4f0832113ed23f6160889d86920aa2425c1c51096189a42bc02f169d20a600d801f0971209e323861c8f97144c25b4791926a01f23bcc88b0ef1179651f85291409033e03480cf0efe21b43c844239052209c0298097084615f44ac857712ca139c4b484bf011e022447e806f0ab61f2c4aa83d310ae25f42f285a717b5215e38c842290972aac15448298ab6014c21180970aee25942be8959104e25c4273896912da1a3c38c897d0b4e1c1444e889f108617942f889550a6a2ea44a048278e5a108e2118971012e2fbc2b9896500a625a42ad882709ca14b4294894112aa0f4c390897d0b4e1cec4a881970be2211c4258883109a20b445384cd0f1a138405f8b3e904f108c4b88827084625c404b805317de15cc4b28969097e20a44aa83d309de215a440c6b50dad215e2d3896d0d3a0f7458748298ca62202413c72112f91f5613986cc884725a45a2805317de209c04b857312ca25a42ad842317ba25544a084ef09160f4c31a87d50c4d209e4b48bef0a52255431a805307a6025c2b98965091614b44a084e50ab61f545a286268fab214442b889f10ee210c402882f07f2132c07485f68f97193441447999106209a2f2c97112fa169c5cf42b185d61d1a029c95d0bca025c02984e300de015c5e68b7680a725745b8897500a614743e5405396e225d45f6871912ba179404b84dd0faa03645f6857d17221bfc02982b1052d0156441879880a701ac029806f00ae015458f831102691f564be85e512ba2dc44ba8bed09b20f2c26e89490e6225441aa872d12e21f54377863117662eb44b48be797ce22923eac97112fa252405f82bf05561f543fa88a917652fb65f68b7112ea257402980570a2614642cc4bed812e2fbc5b889750bca257426e8bed00d623f4037805717ba2f3406e4bf18dba25625f6c09717da15cc5f7c9590dba25e25f6c95d16e225d42f2805300ae166455e80d916ed2fae32386ee9013220c404405580da01541064be98fea1f525f3caa90c4d2f8e1e580bf09c52f3604e8b1e97672eb43834b9d836e07d25b8cbcd16e2025a5c7c09d06252d16347896c95c7131c31388b7955220ba440c08f011223f4037882987ce10522cbcb610fdd0e4e2778b9c854f2dcc3734097812e0a9c02980570b2e25e41c985e51792136421187cb91fa01bc1f1475d8a1a1b9a1c9c05300ae0a9c2ca897907262d144be439392c2257404b805300ae0a9c2ca89790b2e16bc36c89750e722f744b8894107262554211c64d15c50e4e27b8b8712d10a9e04b89610bca1d7421189750dfe0a9c4b88bb30e661924325871b0e6a18c44b2896912aa25144be89510a0e168416786e7110221f4441889f1146) (q (ReplayFast.packedGroup 6 0x6926b1cb57179e2e7a6b0c7191099357e23985569abb34141cd4d5b8b4e24d26acc50f096d355e1788d5581720a5a6a9c4cb1aa322dc3154d4f900e0fe21cac1c501920f4c31e803517ba20bc4198b130efe2fa40f080fb072a0aba6a6c3d907b62a126a5c3410686017a6a4c49b0829351e1898229063135161908c4a8413090c0d582089a870c4c18b82591845350613986410d9534fe1928191074134f61bd83109a772594005883e9a730b6c15a4d378a26136269ac7cf0d8d34ce0be80dc9a6305c454142478556091c1564b3d896e12e40ae8b3c957f30fc55f4d2f89be34b623b83e29a57143427b8a309a53161c2b98a409a4f13ac2644d258e7a27b2691c73d129d3486434867a8eb715cc25b45bb8eb616ea68fcb930565347640e848c9a37172c2e38ca09a33021c04286ca9a2f0d7468ac69b0e0d2c8e3438b229a27161c25b4d118a2e2c12674c5230ae62d9a668c2cd19a132262848c888adb122c2848c8d0ada17d42b78ce88493090412481e09a1f0b340cb839e9a1b06fc3144d0b8f0e004a684c34f1995341e2948cf28edb1db43aa4d058eca213a681c3c51a03144425a4cff8a2a12da67ec23f03c133ee2be84b68ee715f45b340a78ee6029a67cc535171133de33b86c499eb1a9c1e88be7070d33ce1e284b899e309bc33c86c699df021c2034bc581ae14845e24ced8f3e210a675c34f0e1133a60c68a9899cf14a45b34ce58e62273a670c56319c1338e243866f0d89338608d854699bf00d41fb47a98302027a0ccc1990ee71dcc3d444378bea10dc2f84cdd8e6a28f266dc30519b31e8c3f54c89806a0fe464483fa989f00a40118c4f1225335e0e28a52992b32545414cd580aa211a62ac69b18a9334e1af835d150533461a78ccc999f14ac5b34ccd8642332e0cb839a982f15a460b4cc982da059407d4cc1939a33044cb4cc78f460c12662c89918f32f0c2f8456d8ada31e2661c69d14a933062cd85a7190228c265fc9bf131232dc50a4cbd878a187265dcb6712a532e60b285f0996f148463f4cb58b6e0f741c34cb3814a03f2658c5a7099132be5228cad8d3a291a5bdcb7b0e0d32ae4ff834913a132a6040808503c5329e4fb869113f1329628e8416994703244bf4ca1801600ba41ec03507f515c6028883d0ae1327e2398c30993332641824c9d838a2e6a64dc691151132663c088a8992f29143498a48992b15ac2b38a9699271a4c5444c91973e2652647c55d1191323624585090bdd322e2cd80bf157932261da83be990f122c34886c4990b259c4938a989907142401a819701f5320628a8c7f81ae137263ec1c3037e2a1263dc5150969157e2af8c79890a17ba63bc273073131d606b82b6839b078c0f081a7039931ce13988c698e307145814c6f94b6122c5054c5d8c8e31742458a5298db2f0c2f74c6b8fb620e4464830298d31a4c5b68b9e98cf2f3c1c94c6598ca28642748a0698cb139c2778a0098c72b6c3824c618eca22a262fc3d315c531763268a0898b70d6c1554c5991421c1262bcb471395315613486ca98a70d7c1ae8a9898a302fc15b4a9382422a4a627c48b07f1313604380830be925864b0800b0fbd312e13988ac90bb1e7c42e88c90cc931260038814988b31146238a370b5e28a2623c5a10b4e289a622ca4f146a16745214c439496158451f4c4188da11dc20a448386920c841cc44078912120c54c4405880a101c36b4c3f81760cf414b4c3d8192133261dcc3b133a0b4c4c04c3b85960b244bf4c3985a600d40f14c37806200b426f4c0d932a26445a7898697df061407044a388da128a5a8c4f7168d2bfe23b83e69583291c2b08a3a926b24f449a4ab9869e0d6c4dd493d8e1224c45f749398d1e198a49ac9d309c226e2498c35b0e1124b6245803507f124a603b85e2924b007400d8298924301d403885e2923b061406f491997020ab247dc8fb1232141c286898e9233281c285898691f7292c4cb8509141d235e47d88d6922b2ae452340438112010a488c90d133a0b0c4bf490d859a0b044c048fb91f628a427c898e921324142ca84b4920b12e40ad84b49203036415b48fb89e2142c4c548f3907e13c444648db8fbe158441f48d7949628c42798996919f0d241608398918f065c16683a0915b0d2416081c505522dbc1cc489f858207140f080390d9b13cc5a345f38be621d436648938c662bfa006c8eb0019223646b888c9117234c445487b919621ea436c8c310d92136479884c907f237c41f483791de20da41ac8f7106920c647388309037233c40d48139176204a3fbc8e30fed1fd645f87f48fcf231c3f347df91b61f7a3ecc36916a11f1645a87d8805700640154021915e008203ec00f0f89010e00c8042807f006401f40418032010201cc081007100de04080368077020401d4039804600e201bc023006d00ee011803a8017002c03e400d92620032446c91d0019222e48c800c90f72444006486d92120032426c939001920fe492800c906f24d40064835927a0032418c92d0019206e48a800c9027240400647f7925200323fac90500191f9e486800c8fbf248400647d991f60032039c073001901c6038800c806300c4006402f805e0032015c02b00190086010800c8f8b22b4006407580ea0032016c02d001901463f380508f271f9c3c94069907e01a23b9c86d0ee5) (ReplayFast.packedGroup 6 0x18244b284270e9d253621188f900fe01b403588b300de015c4b684270dba25e439687310e5e1c644b8895112ca25f43a78b35114622844528b930f461e945b08bb50cd61c0418d8335129a0d3c1828303022e155c6478960976b25a44b6868f176a255431a8b06976b25a44b6868f011e0224326841516a60f2c5da4df38aa225826f8c1330aad37be05080fc9bdb18d46e54deb8b5e25826f4cb77016612dc67d80969bcf0454089809901c5379630489649bc7123c2fa4de1817212da6efc3e708292a2e1b48ddd029a2a2a6eec2d5052d376e4dc89e918e227826ecc273115a27244e8868f069e1c1c45487650731375e15c8019056d233e1a488cf19b333641814d1585320a540ac8d149bab0a546e9c3310666017a68ac23500bd08fe11f8d149ba30bbc178803e9b9f14dc01f84109b9b2bcc3634dcb89ee317a6e4c5130969371e227815d00bd371612886d69b8719bc20d86629b832524005886c9b7f27f44f3889d139d19ee028886b0cf5357e6af85549b7b250400588128acf12242b38a8c9b7706542b585f09b7336dc15482ab038a03244c84db7953e28aa55fc271153100260048abe9a9700246a54d1b8012346a591c00916452cf60048b3c994300246504073801201ca490c009124101c60048070805b00240164075801201d2017c009005d00c60048030986f002461b459180121642078c00901e107c600481f0968b00245a2480b8012202a55dc0091575017e004805e9b6b1a3c62f4db38b5e1c126d5c52b0219368611782889b3709940fc438d801200bc0168d9b057200246cd871f106a1cc441b8737107e1cd4006833f00e200b4018807300ea21b46d587e7071a36cc38088310d222a24451804b1b421f7c2f085a109c60a5c44686db185a222c05c88129b67366c19f82950012366c39a833f00e62ddc1198297036e2c8c1438153076536ae0048d9b0e6220dc19f8b770c420a5c6d587011a8605345914dab801201c45bb815b1b4204dc18b82270b22362a6d0c57d1b15366e0048737107e1c7c41a8731106e1cd4006833f00e60afc17382e905aa0e943fa881310da190428586e710fa2bec6d087e71b360c4461187009b3700245a6807116ee366c0a881370622202c113829a9b430d6c44987f69b370024038815b017a15f43ef81370b422d3449887e6973b0b9c5ce4d3188b234c26c7c2bf0539362e36d888a9b0f169c2738b289aeb0e945a64a8d8b4e17ba492c2dd057523de06480f691df05f406f48eb8b5e2cd2473c72d1099238e2ce84c691bf0f8c27148d3818e16c426448cb817e1d8a45dc5af099122d62d78708915f1674264401f82ca059c384401d8d9e1c5a00dc8b70995006612e81d08013002447788bb0036007416d8298801f22443f5400991c6002447587f5124a368436f801f003600746c788cb0032003413988d3110a22245b08aa90eca237c335861d0cb2239c1f4868f0cde19c436586270c52115c0e18829116a22bc1d08399001e059454648df801223ac3fa8da1124a234c4428b611b1e232c00c800d04e61b1c347883091a7007c00d80090dce139436d8d7490530c6c14d4019801223dc2728d8710522234469850109fa206c46f8649003123de4738d8f1196002447587f5124a3684373887d15f6362c47b869d176236aa6c5c0090e3635da6bcc1d10579332e34786c691d722ec00d801d11870b5c14c48bf85ae0ad245dc0091b6620dc45d88eb118622fc6cd86811aed230e00487f71b6a230c6d98837199613944928da10dce21f45478a9e9177332c2728925001236cc41b8d8f1196362c37388bb11be230c6da887d151e0aac00d801d05320a6c18d88890eca0e6413988bf05da204c064888d0a1e35e245dc0091b6620dc6c788cb1b6a332c2728925003600746c5829905361b9c18d88890eca0e641cd8273032e22fc17688ba9b6b00246d988371b1e232c46183491b571f9c6d58d769b67332c00d801d0dda0a626d5c01b003a35b619a829a9997363c46588c30036002400e8ccb06921f9c14d8335109a20a46b64ccb924a332a6b7c4ed168d249615f89249997363c465801b001200746b78b970fda36ac6654d6f801235bc41b8dab80121b6c6d54d6f91860aa400d8009003a0a6417787f5038a238a665c8ef1ade0a6414d88df05e20c6c66588129adf363c465801b0012007414c829b05de0c6c3fa839904e635ba6d8c2731b5f122c3654da5817e36926d6c219073136ae414888a9b53145425c476d8eda00da6d3c4630c4d16de5b2839a879f16dc1e784c69b4b06240864da38d221c1a351c6a30ef1368631d88e29b3f095c106436386c6367606282aa8033007c00c849b0a2e105a6cdc01f003a192c30e4d998afa12ea6cbc5a10e12151c1a38117062536561db84209b272fa41564cb98b5232e26c8c0cd0991363e00d801d1b1b0a641d5829a9b1718cc4714d8987a62f726c3c01f0036002427284eb1ae936161948310880f0afc0fa400f916a22bc0078195031e101a6c1c59b0e2d36061af8c1a9827304c3654699873e050c1cc45ab8d3216ac3824d7f9aee20da6bec59d072535ee0e7836f057535e636d88d29aef1b644264d758972222a6b9c1930bed35c60fd81ff04a20a226b7c73911d535b636e88d29ad709cc4674d6987a62f026b3c4ed1651359608a811102ee))) (q (ReplayFast.packedGroup 6 0x14c0044d4b80a6352a68dc0531a352c8e0298b22967b014c59e400b80a6002a2c8c0530b2103c602980f083e3014c0f8480b80a6202a543c053150d2aee0298aba807f014c01f404180a6010202fc05300bd39d6029857f0af6017a739c59d16ad39c605c8e6f82ae12da736c2d109f21b9a1f6c4f507d9397616c80b91cb904663aa81190d7539ae119829a8f23014c2eb85d90f2139a6226844f0975399e533835513f139965638e349cc727140e28a449cc309cc0f081250fda2dda72fc35505552f6e349863517b5374e0298dd29cbb014c6aa82990012396e1188e5982ba0d1206ec4d909c6147c06e4e578b921d2a72ac1b70531394e5fc86c49ca311d4727c55915de1544726c1511c3d392e36d89cc9c931374723c09901b939161be831104b61c5a612c1871849390e1e8847f07f1390602985850b12017a71fcb950c5138f6029800b0fcd38ee1a482c50ef538e60ad82969c6f21643bb84ef0b4e2d5a71ac1c50c7a18aa45bc3d309ee381c45b84cc8f5306143d44e3381b20af270fc17d1c3d06860a981a09c63061c0bf85549c5f04b418b4e2d87c2136263cc19718f123060e788c09c57063c6774e2984021992713c51d1c05389628c84d89c4711042134e2180b2166270fc09d0269387616183491999305e029800b0059159660b8a190aca28da70dc43d0ab215440a884470b3110f6234843d094138660e782b484c309843594e1780a6002c4264e158e462932709c25f1941384606d84dc9943014c6504e0f80a617740058dc11c1b00bc01682bc872b13dc1ca4d5b871e356a03fc2c300fd2f862858be08d63014c0a6805e8d5f1abc03d86b0872b0b041ca4d4d8052353263ec02718f909e627a827880d718e40354e0b8d1e37b20ccc083033132164708c8497c30b445f04e0989da234a61cc6451871381e31a8d689a63021c6984d7b85ba35ea702c50f1a25380e23883e29a6702746994e0180a6002c3fb4dff80a6002c43d48ef813a23ba42bc05310ad37f65118a6d128a28ca6fdc2e519f137e61de861c9bef0f1425d4df385aa0dcc15a4deb86b60aa26f4c2f11869379616d8b889b97015409280fb1196077a56ac18f15a909e631f827907a62b42546c70b1519364e2d085610bdd2bce57986e690a3122c31a868f10a235a2658c5a71669321e1bd82b497e313bc5ab4be795b61e325e4c0d705b20ae25dac06f1bad2e763218c8696ef0c846b54b4581722cde1768298953706dc54d4abf836e25f6173829492f302845be80fc92eb364c42d497189e222ba4b6c3350e0125a605f8aee92cb0b3c373495d86362b2a4acc2ad15be077a4aac6530f81254610e82230741253621d84390bed252606c809e8ed71dac01c494589ce32c2416c82d114525062d084e091f314a45a948e985c630ba459ca8f154122062938bca8e9f16bc5ab46b582da2a6230fc2e50ddd108e1358abe86c302fc59841eb86c21c1a085c0c70b72132204bc643011f00d4166861e811b116423286c481131a445d8407f86aa2a82037c29901322d12036c21d0731015e15e81eb056d014e085897900ae25d45bb86db12b202cc029860d097615f404b4053884601fc02b89750db625645bb80b312d225b40858979011a022435a806d12e21a3c373888510fa1f5c5548afb0c4e18a41e581bb011e255413c895d00a601bc25d84b712ca0ef430a8515091607e44a0883d1289108e02b89750db62564085897909ca37a203fc05712ea1b6c4ac8b7701660afc03f8299128206dc474408f811e02241e2841080df014c4ae896916ee25b4085897900de1c7439b897d12a22cd4564859b176a252428b80d911bd01b6047808d00da01bc21146b592d2042c4bc805712ea023c046806d00de18cc4b884238e361a04440410b80ae2f22045c133062d01fe046808b011201b415f810b01a625240e982c9058a25145ce895080d713d462f405780ae25a44b6807f12aa1934047808900de253428e83e70822184435a89710d1e18542118ce712b214bc4b285351282023436e89790e321c044be86ed0e620c6c38281ff12a222a44a2876518e5015e4a6807f12aa14bc4b2851d12ba015c0378427084601b4035859b0b3a37ca03fc05700de109c4a6842300da01ac6e5896500fe25f43a7859b0e3215444bc89610b3a2fc23a7c07f12fa2f9c4b88dcb12ca25a44b6894d166e122c31a84e5169e21cc43c8b93178635a42f7895d0ad2144c4ac407f97ce25c46e58965091625a44b6868f0c6a015c0378427129a139421188f900fe22cc3a7870519ea228c45288a717262d845e18d6916062d3c67186c50d9617bc2fa895d12f219c411e81450a421cc454b894112a2062c5414dcb92d225b45f389710d1e18d402b806f084e2534272842300da01ac28c895d07a62b8c2fd87230aa237ac4be4be79b961cb44bc894d17ce2fc64ae851317e12f9e32386b50c2625b44b4894d011a02241e986ed0e4207fc4be89450d3a2c3c31e8be68d6b023c046806d00de1b5c39086b49b971ce44b2494d9bee25c4211894d12b212dc047808b00da01ac037805719ce25a41f1896d084e2ddc4aa86350d1e026c05680990aae250426f896112ba372c2cd859d1bc937de211894d12b212d4047808d00da01bc390860d0c2222026fac4e1191f065c5f24bb5811e022c03780570b36) (q (ReplayFast.packedGroup 6 0x28c451084ed132d3e0e7c18a1509f226227f2cb370a753f8e1e988851fc32aa471a4fdf93b227044f783491b6d3f764de8b57138d313662689629fb727944d98a5514c627ec6a289cc9fb327e41a489ca9e733ce44df4fb7813200b279cc34913d90b861708693139624c44f142e193be24c44e341cf9f6e073c15a82bd05c23ce27e9c7171fa615427ebc1b305293f562df84d89fa711d4618422984520a6a7e8c9d306aa26e27e7c4df013230da7e6cb9517613f2e4ff89ef161e27ca7ddc5511f76155a7e4cf2105353f1e5198a5716ae28427e2c349139d3f0e5168a471f4e1e327e0c02d056d3efe1ad89be9f7b3b0467d8fbb83023c827dcc98b09ea261a7dbc00b005a328415e4fb59c3e155a7d9ca4b132e13fc5104fb186b627327d7c9e706b6273a7d6c9e714ae297c4e7869d151105d62a9860902ea3d027d5c9e7069e27f27d4c69d17613e9e4f0834f13ed3e9600581349f473e843838b951f453e867d086930d2229427d1c707114a2d843658a53141a0acc5174fa194a61a7452d4f9f85d60a5a129c25904a608da7cec5770e913e6e51685a7148d3dee1c581871ef53e6669984da9f2f174c26c4f7794d629744d98a5514c63ddc4e64f95939219b44e54f93961e27627c8c57900bd3e3650e8f8d14493e3e14d829505b202f27c6cadd14353e2e0ad815d05353e2652f8a111466295c7038a649f0f0cf47654f858db6275a7c1c50509d6262a74dc2d11d353e0616c82989eff060c0bf809f00e13df652684f114653dee03c817f186215627bccdd305353dde7978f75972a2b7269ac2730d1e19b469a4f73801611cc6f84e8f906a2234418881b1d1e1fda7b8caa51e8a15427b7c33d1775002616a800905293db632e83029ed7297c4e78a5718e226d27a5cf4b14d93da627184d90a4234ca6edc9df1bb6267a7aecf5d14493d9e21f83c89ecb277c34989e29b6f27046db89a69ec729245228a47138a3cbc4d54f61867a0a6a7afc30513c93d7650984e914693d6e5128a01143e285450d8f5987a62f6a6daca611426299c51a8db514b1308636d8c209eaf02bc04f4f5580de0ae27a9ca6b14ba283c5188a5515ba0f4c5ca8b109ea329843368a669e9f287450a89bf1402286c4c488b7143d3d3636e89d69e971b745124f4980f60e127a3c513186d3d1603a8c309e87143c79d4f418aa63c8425b4f3f80163b5e76b8e169e7b002c61b4f3b89ba136406c80309e533ca46754f39813a037a79bca5f0d3a295a79ac2ed052d3cce005800c9e6313ec5144f2f838a2a52790c09b1e413cb602d805d06893cae5088a5f14ae28cc5328999139e22de06488b69e5331846684f27972a31c2792c7090e0e3bdc3498ef89d9b3b345124f23933a39f44c04f21829a04d278fca73141e28c42778a4a971b28d452c8b8d142509e624582789e3b381c3e78b4e9e371c747724f198dba29a278bcd4b0e013c5673189aa86e70dcc3a54f13943a3a0450d4f11867a3c3e16a82949e1b29b452f8e8114ad3c2e36d8a1c9e130ba46aa4f0794d61b645364cc399862972782ca1114663a3c52f4f038db62892780c6db14353bfe0e28e809deb284477a8a649dfb0bbc14a4efb94da28cc2d38a4c9df329142d38a2a9def299c51785a714913ba67748a349deb29b45198a5f149a295c71b8e069de728bc778ca6714a6296c7758eef8d3a2b8a776ca6714a63a0452d4eeb94a60f4c5064ee99426299c5308a591c16266a773ca4f144a139c51a4ee59db63b8e36c86dd14413b8651885a714950cbe380832f0e913b7e76f8ee1131213cc50c4ee189ce13b44c74edf9452285427f898a9dbb26f44e589c9138e2d3c4e24edb94d23b6636d8a229daf1b6441b4ed587be0aa2769c6d91c2d38be6e98e2e9da305f404e80e29d9f045461780429d9b13f42758a4f0b7e28d2765c1b705ce0a72764c85f10a534b626f8d2d09b93b1e0c685f102de03ea762c1c30d4218a2761c82b168d3b066af8c310aad3a3602f833d1d193afe28a8de09d7b145475c80b9096e112c2c88d4b1d7706cc14e476d832a065c3b64eb9817236a2715ce2b073d2a4e08d8a9298ef0b3c63b4c2583020c64612822904193ade12b82bc9c5b14447164eb5839e0af2759c5fb0bf212d2758ceab0bba3aac2ed800a9d5f141428089869d5b002c41a421f843e09b40f14cb3832232ca755c0d909c50dc61b8885705aa0dbc60b82b89d5303c436b4e299c520c42753c18b15313a96005888c9d47024c0684ea1863e33ba74fc5f119da151a74ec64113593a6e285864116ca39f274cc15b01790a260fe81fb045a0a2274bc2d71c313a5602f83c709692dfe16980350dce2dfc07c4b2185a600d45904e938a4e390425b4e9182ba12ea5b2cb650dcd1a961bd8716850f094414346a38d4a1a8a747c69d00d53a3605a82969d171b543688236867b0cf419d805e9d130b94171803e9d0f195c29482e30ddd3a1616b8d149d073a0c4c282c513013a0e16882cb13753a0634e8bb9160539fe39d8a2e9cfb09cc6874e7b807e103a73cc34105350ce618b817f026d0cb6196832b00bd0cde19c833700bd36b620d8a9896eb0a545ba829a80db088c036421f843e36b20dec2c1037a2d7273bc2bf0531371e525855d147d014e0298dc69ba3014c6e84d1580a634526eac0531ba9373e0298dce8013) (ReplayFast.packedGroup 6 0x10d20b3c16f02cd33f60e18cfc82cf059c07d443587ee0fe421a8490a027404c78350ab89ea031c5bf50a783222a62809d07f0c92192c318901314ae29a452f8a11202a429c84e50a98ae64032853c2bf05aa0b647d5899915ba428e57e875ca02741fc324864b0c62404c36c8a0f21462792852c4bb016620da851ca5514ba1a744d9897311da18c484e82bf05aa0b6441b89fb132e02445d88321069e228c4548b930eca41f4581839b07a20f340c58c7ca13b183c819d0330531425643e8afb110a2aa44ea89df13c21a7458882b30e0a0f2c4ec859b2115404e36c9012a0ff182c15250519f421c1a7f7c22b06213e6e2cd8a6314d6297459a88a3114a2e4c5b0909c9d1f41445354d7f9cea1552599c01d0c92170c2e98b330266351c84a90911dc925264a48a10966717642eb8fee929328042b48a06865f28441e98a32854b183c152894916660cbc4058749071a41fc3104b338aee25b2152c949054a29ac4b6857d1e050a9630789490e66192431882a5106e04cc4b68d6d169a15f47db80ab068e14f46968f52854b183c4a487330e6a1924325863112da0cd46b6857d052a140415f86e710fa2bec152859b0a9a2ccc5a642a59afe01d409980ab169a156417c83471c063aac1524d7f87c616043b390851d1d0a9657d82a51df22b747cd4c4992da06e440549499e0e252430686310a7e3e846bf859b208e228c45088a51726217c5b090a311da24cc52a8a6314d2297441b907d1d0219b404886630cca1b1422a842f077210840d58c48a147183c61086d9109a02cc7bc857b0975428636c908f1099427e73a84baa10704cc8418aa4a13b29545078a6314d229747038b4f146216fc525509b94be2f045324f9182662a946a383130ab239d47c8815d213311042cc4e8d85d23a3284bc00b106d425673a8ee4a003002c75284f510353e462ba8f909e0b380c27148df982e237a4a4cf071afe166c3248631129242542cd90010db23c1284aca55141e2974518869d17732ee415949499afe166c324864b0c1a18c42df8ee51d7223ec84a8a551366297474081c5139a20dc09980b31291425675c859b212621f457d8705212a1a7480050958db2297a849c6e70db226d416989989aff3b948478d7ea12312d425d80b90a75423e0998aa50166420c2bd908d83723de2845ceab210941566a38e7483631de43e381b09c4301747104501a0aa13f428050899356291c63889c49d1f3a3c44685a7107d421e7c58f8ea10b00b427150838ab211046e9908186260c5c12c820ca0ff04cc1d28d4683bb380c0ee8030a0fb29545888a5ca0f72ddc2cb87d4a0f3284c5278daf14cd414e82981d0a0ef352c7c75075957232aa839c9e113d2277c4e98ac9137141c64d38a2b17422702837ca1909162802836cdd31d9941ae4d281c5137d3f167e289e6a0d3282c2838a46a0cf27f452b8a5f1592273a832ca59136e29844ff89d113d23cbc55588fc9e27269450d89bf038a3c4a776c9b114a6272c0e28eeca0c727544ee89d71ac6277a830c0070231417e36e8f4ea0bb27544d18a09137a23f44f5505b8db6287a829c25720a5416608682f8a0af14b46f050559402141c50c4fa79f4e1c12829c251046d399e3848f5d166a399a828c9cd06aa27ea280c501140d413e42385f0a09b0b1416489a09ebb27dc27089c89b6b3d746da4bd197a21c12825ca5114c2282c5168a471f4238de71b82b2a09330dc49050479f421c12607c9c906aa27da540cb350d22303a1caca59136e284c51a89d113fe0e544cd48079502201c7c4504594ca1a445364e679cce272a821c9f506aa271a820cfdd1381301e6e98c071ef140fe1948f08a07b0f1c7bc503b8dba286a81ccf4b1f423d6c38386dd206f228c5c98f88a06b26fc36e89ce9d1f3a3c41b492980f624a2814d02914d940ce7db8dd6a037406c38050318d2618b2817d01514d940b67dd8ec1186201e4790449f893e01e42368f40a05727dc4e48a51189626ba814c9e914b2299c4db89ff1a8a274245bc9d513be22dc4f1502794163cbc4d148b793b2260c4dc88b713c13cc64fa8349138d31966328a031e622852766c29b052a0bc405e4c298b363b347e588a317261b6c6148f62a03f259480f50259496283c5358f1f14623b843c68adb16ad408e3498bb09fc323f47f087d091fb071447e4a8194ae28cc5328a4d15022842810c5731dc9407e36d89a4a03b16fc2a8501b878e352a80cc34f18ed405e6758ca70e0940567b58b951f59404e4f28a5d136629544e6869d202331c45ca8a889f5329144ee8fa913e5403e4f08a5f148e27dc4d78cd113253ee663a8bb49a573ee469584f9140540362938de09f4f1c248068fa68577328460b82baa01b1a747fd500b9d7e3a0c47d86e6a01319b43635007867a25f2802c31b01420a6a7acc6d914ca295c5198a111f5e3d627d8c2a711453dde4f28fb11eed400e04e802c995732ac4f44ffd93ca3ff47a950018db2295a7ffc9e713ba15a44eb4ffd869e27ea7fdc9df069e27d27fcc7d710793fde1aa89d29dc33b845354ff593ca3ec47a94fcb85c21c127c9cfcb17623e4c4ee4925805a00bc4924ff38b4e27627f8c2d705293fbe0398ed69fdb29141598a069fd728ac5a389909fd328344ca89cb1dd62f7210ec6cb043a1b127f3c989134a31cc4f64f839f06))))) (q (q (q (ReplayFast.packedGroup 6 0x42be04c80dea15b059c84cc03503393c168598f04a12b175c2ec8ed2a0ff0164856507d951e0aba839c0d5005901fe4518b9700fd1fce3f98adc9fe71cdc4fd45058a16141450c4fa99fe63ea2834c42507cd41361a38ba2a04712842075021949a142c4cc501d88fa1b2a80cca6513fa408c4f3415582a6055414b46d18da21c020adc55902b6426212cc2590625404e1058310a01737c44454ffd9406169c5034f9d810e020c2fb4a918ae62a427cdc0870102256c1e983f89eef0bb44cb4eaf80ea109a717ce2f00bd3aae35383db0c4d3a2e1bc8377212d392e0418085073d32ce00587f4985302fc07b4c1185aa0f841b88bf592023f02578c029004e18aa200c0d908023aaa548c50f096925f605f80fa88c73abc4c4850d14010ebe57d9046854b3a147968ff0821f118c152833f157e043c23182a515e2274452c8a610e6a299c3478a6b0c6219644db8ba105921b6c5548a25110a30a43b942a5821e0a9453584630c1a0ebc5358c111a96160441a8f030d6b02cc25d43af96461a2485742a5821e29ac2318681054a296432589b713fe27a416786310c92284c3998a4f0a0e1b9c43e8a8f11fa27444448765110e2df44428aa90fae1a043068a611d8a0ebc3808d4b085a1ad4819829309763c0a35ac31b127623d44bd82d9051e266c25d8035032e231c5128e4319660e6c07d826d0d690ebe340864b0b02202c6a581b91d160a6c1088fb720a6096415e410f88c60ebc578897d14ba41fc4f28a9114aa0ebc7d0863113f60d3c5d888a3114a22a45c98b610eca2c0c0dd810f036e230c7db8b16821f27ec53184630c6219644d982730d8e19ac608831b07320e7415f82cd031240cc4cb8749052614c408780d3106d25f61d7907f08c62bc44be82d7036e0a647f88d4b0b023eec7db842500ae2c5c718885695e30b5419f82950c2e06e4405870092fb25f445487650c162a4432c907f08c6304418d874919d21b6c4d28a1f13ae40644f6497da0fe2a4432c8fa10e9233a436d89d7176227b22bcc5791e3d205652d8a4718de1b121d7ca911f4241fc2318631075e295453189e51eee29744e6835b0ca22a245078f53114622844528b930f46217c5b0907d0c520d9c67183cd07a2072c40a866b16462fb433185830916106480e8a4a902b06dc5318973126623b429f88370122001c40a84210cc619c408c8305063625f460843af95223e8483f84630c1a18c41d7865115e219ac59186870d12160c8568bf51f0e1cdc0a685550b363f2c82d88a516c21b6c83786c497eb3e847cd88a317261b6c50d8a1f13ae28044df89ed1e72189c5f682c507d6224a578c1b715e23e847cd88a311422e5c5c98b730f46304418d8d4b0b021d2436d8ffd0c4e18a45fa90a9096a3a0c614c4e50dcd2fd636d89d7140226fc4f6895711a2222c5fa83cd07a20b1472f809102d20f7a608cf9d0e010ebe5488fa120fe118c30686310cb20ebc5918689215a1b6c4eb89bf134a286c6088b95174130467d08a891c9626fa1d7cfa1075e1c0418d833f0e9230447cd8ce91572228c4548b970eca30a482682a90db641ac7fe4c299396267463b89ba875f160440585770afa352c0dc87491ec20a541c682bf05d20ebc04d8237042201ec21385590b3630a47d88fca9feb278c54489ca9f372fcc8394ad390c62292548c4630e661a0415287350c92192c306863115a61b6c7fe8a911fea3e6c34e8a1d0afa1c0425d828f21393e6e318864b0c921cd480587331f361b9c15f909ca017267c4e9909512c92a465488c109ffb286c2be84bb01661fda548cffd0d3a26bc4e489f720d2413447e8a910dcd3ff65f988a3172e2e4c5b9905d056618a4838906b0afa402a569c4630e661a0415287350c92192c31888ed126625cc52a89e51366283c4fd8a5d14963ff41a7869d15ba228c45388a9024a2e5c5c98bc30eca23f483e8b031a1a27341e681bb1fea42745698bc9106e0afc2cd8997012200d46848197000e087c18f84370ea93fd68588f1e9f37221443e8aa915f62ec47d389f30b36169c56989ee9823376c5ca907288c73c1c7fa846314aa404c531869314d241fc3188a5d0cda30443288a0f1f3606dc16b88c3052a0c6c81088531122217c37c86630ab610647dd50219c0e2b4c5184c11a026118c5318a6914ba19b452a869312e623b430686310cb226cc7728ce92176292c4cb902114623b847ac8b0f18223a0457188a304d206fc025810b0992030c6a650218a2229fc41b4ff588c6404c531907f0c6242dc3288a0f13ca295434989cd151222945b088a110be29a452e8ff5169e19b452586630832408480e50b788c6273452a901314c61a4c318907f13ca2a244518b93174226ca231c46318421b6485b81b7118602cc42650b78db2404c61084630c1a18c432c8ce9149a42ec85b90b8a17714ac53b50b99332142c84950b794ae2994349888510fa2aa457d8627208e0f2c2cd908b1df542c62728579216234b406c9048a16b034c0164f5989ca29bc53b88d695a72b4c8454463a02641fc306863118421b6452b89e714ca273c3498a8911462e4c5b98629038a26d43288f5914223ae44cc82cb0eb90236046846310e62e4c58850b389c6100620084dca16316fc2bcc4e509b231fc26e8e0311f615442ac85791c3d42be78190ad8176427a21ac0ed1042) (ReplayFast.packedGroup 6 0x384c41b85bd057911be23c847508de15442ac8b1f0b06387c76bc2d91bad08460f989b3003a1964087871f13f61c744f28a5d0c1a298c31881e91f923b5c1088e79218615542a88f2108d211c458f860f1f013f2652a89cd0af22aac7974f05868e1c5a73cced71f0e425a203c9df13c6278434790da83e7101c087801d0e3a1c7c30681f31972430486886591cf215542a8871308ea384c8588a6f21aa3c8408b814f1c3e0af47c28f051f9142c62a890b10aa9436e4f1899f1682274a73cc01d080e07cc65c880b0b0206e473c50d1821e101c00e871d0c1a07cc65c90c10e3e18c432890db0aaa154438981171e4211d43598e1304aa040c74b81b70a02434459b8e830dce221455483851e0b1b6c79c41038ca2043c2a88e030aaa3c147cb8e1f0a7a0414081814f03ea185c38050db803a101c0f98cb9101616040da8e79851615647908e78851711d421341f3880e043c00e81e903e60a2c86d50d58e022c8c30b90d4a1b7155408b871d072e1c7c38b83471c623c847e450d994a6435e4fc89cb11fa26c2869ca5113ee272447e89ae9f9318c43078fc91cee0c6c373887f11121e8c3b2830513c6267c63b89d28517043c0f984070aaa007438e81e90516434c38b50d5829a0a6a869c6510c620074087871f072e045c0db83471c623c84868cb3705363a0c18d86e710fe22143d18aa9060a0e1276dca47032e264a1c2c9df13c627544f08d6913b10a2e76b8f2104c706dc46141f3803a101c087871f10161a240f98211068206e45e3871705360be41c280ab00e1084640586890e3e3e1c14586ff0c1e08420f9c80b0d1206d438b86ff04a608440f98bc683d3043c38f8c031db607a42aa85511e423c147f28e1f1e9234cc0a790b10e02380c30b8f97020a0a720f4c10f18061c7c2c0858303d219648598fe51e92098a7f2c0d9005907a637f86fb1016300c38f81b51fca094c84582111e7607cc0f484d5057143062be90c2a16342cc70f805b084d4016515868f145d3f964058c031db61bec1c24f4980f23d227c3c3810e2d3b6e8588c029daf0e0c38b4e518462053c02f4e4f9bfe0d246e0438584a60e125e6c80b0dfe06cc7f84b33967e40aa203c4070c1a00745998cb9179a3b9265cc07900ee1aca599c4070c1a043c38b8b331dc92f362b990c2966715cc862484188f23942203c4071dc916f604e8bcd0ab211042aa44079082007465c86b300ee101c32c868d0c1a430c2bd85bd084e2cca65cc01d080e1964420868d021e01e423c84751c9e3b94599c60d0c62430c2ac855b0afe045c790813509720244272852b212622144438b7315522f0c36c8a6511e225dc52b8a4d136a297c519899917823b146868d4d0b5232e4063818d02e5101e7728841003a2ccc359825504be01dc328860d0c62430c73a81b51cf629cc36c8a6514ae29345088a331f12122c1e988591552203444283f90dce00cc2034e7b821e1834861857b0ca20f8c2138e4e96673b944208479021e11d472780790ca2183486185591cea3c840da8fe509712c7e29c8e7a9083183400e810f0c620dcc36c89cf14ca295c5268a5f1082194476d89b51e5e2aa444290bb21712106772801d0db2293450885070cb2295c0878373139e1834318837514663e241e9885915521ddc442909117ba1b9c2bd8999058a02e47c389fc86eb183400e810f18061d2c1d383a3218a0dd473a81b50c16084236ac4191271083e601820f21620dd485988de86e70dcc38b4211842208da2dec57b0afe098e8598e1f163d083e1ba90b1182d007600e8b33003a043c38d8ed6803b043c38d900514aa043c00e8ee50e2a1b543248a0f0ba628c41e987910d5a170c78f859b0c62083c0dd82298c5621643bb8b56841f098c3078837041e02cc114401d821e1c6c00e8ee48af3430452a401d821e1c6c802810f0af200744e68a5513ca1924507864b13661ca42de89fb14621e4e1e98fe0803b1e4c00e8383212d1e4e1c0801c8b7b40144f28a69021e1ca44fd83210d9e15e452a860d14ba192c4d9863118060d1c86290b10ab6425c1c089cd11fa1f343e888910f462aa437c83030cba2e822bcc10f0d56114c03d8079200a29a452a860d13ca1924507864b13661c9c39489fb0af228c41e985bd1fc227322dec7270c92183c41b80b309723e0429d457993f6292c4f28a0f0e0614fc25f8c03068e43141c2855b053e15e46408997032e0b3466680350fda1fc402a8bc301fa03ec2f88ec7012616f406887931081401608790050e364344599c10f0e36183438a8b32a1a3401476bced71dc943361bf8f9100e13b5e087871b021e183459990cd211e0df41bf8ed6a19f1a14078812d1afd43368478074a00b043c38d810f200a170c32485d30b36192c31887290db229cc4da89fd059e1b9c43e84c31f8d4016087871b021e401400e50cb837239d484850c988821562863d06b055226fa802d0051dc93f263078fc90aa9401608787290e4e0d1c324864b0c1a18c48628e750af61b6452b89fd13ce26d45088a4d059e141c373887d110e22245478b7d0eca23f44e790051cba2662802c197006a0e6c07e81b9200943162aa84bb02fe3c82861c5551e4212ea860c8fd139942fe51184eb146541562a69054a17b388484150b793be27645ab89d49f4b3e9458f50b18ba6060c0bf8f050ab1)) (q (ReplayFast.packedGroup 6 0x359c3bd8999057e33e20f9c75914ae28cc004872115222d6c0f982db0b32213404e8dd696b7295c5328a110c6a29342458a231466139c00481b714be3e24403868f17260ef4439861d0cd61b12548ca65149a288c51984e713fa279c87789cf15222a6e1a4819701920b0c57587d3172e2df43f680fb1cfa0e7c01989b504ca2a6a548d0eb13311d6681d8b5b0eb2319487889dd13b227a42d38a9115b642da878c75916b61b747a6cc65143228544f68a2514020d3c22d4b5b8dba1d6465b8721143d1d660048f4d0dba2d6c29a875896b7289450a8a1913ae27b41a7878d114e2f0c2d38edf1cb2262416d81971ca22d6c2f850eb85e233e27a6cf4d21d643be16d8cf921cd43b667785f6a1d71c8436e8f5ea1cf39442ccc5990aa9388e2aa8e230ab13d7e7af8e5920f70bdc67c4e599e7226fc4f689890586286450a89ed137e26246668b6f96de2bae1618aea9c73226c3b28e1c9a8b351452445998ab238842208e591c721662726ce4d13ad394605e829705323cb472842318462017a05ec09b029a02f2825c9b718b62672726ca23144a3ce44d2898913da431c5b78cd0893f288c51289a5142a262472689ec8013002424f8fa90afa1ba430684b49f7f0f4c24580351a493ea6004849f0e323ea2145c28b0ab13ea6004849f0e5e127c004864d1f7e31727d1c0d91bad3bc65c383d30b4e2f6c1a789f298bb193439886470c9e18c46a78ef120ca3c9c82189ad148a27d462e82731f453c9e7d0904b0206228c7338bf31f513c1637f8bc697db3e847934bd58e5e29225cdc2c11735127e0048bd521ce18347c98a4518ba295c7828a530c9e26b424f89df0c6229443368d4f138e1c9483d89f4893f00245ea90e70c1a3e4c5228c5d0c9e3c1452b8a5913be294c3188a511f4219b45f68cbf138d05d624f8174a1d31b7452b50e797aa439681d8a5686c30d1c1b04db7a0e22aac6db50df8f3212aa7b4c5550aa2380c7b44ff594ca1a4c5364bd580122f543068ff500121bac86f41039726040c83850e393c628bc4d88a0d1dd6272c7f089f8a1c3217c49c50df97aa183483f857b1cea43740598fa4a1bb06e414c4fa580e201d40398fa4a04700c403a9022a1b73e843478a60a1a3193c84e4ff58dd212d27c9c5730a4a12d25eac0091e0a19343278bd51f26288c5088ff514663e2427483d310b21ddc26580bf21621c940f950b185b6375a7facfbf001132de50e8cb714013e4e5ea8f051f26002432787250dba3f0a6a2c9ab138a35144f94fc39ebe275a7c9c0091a9f193c65fc2db213932de50c8f1d14292f56004864f0c6232fc5369015197e29b47828a650d26002432789b50c9a28445118bd50c6232dc4cc80350a063e4c526848b1a9d32fe5ea80090c9e19347828631197e101e7a58fa11f861cf471283cb1e4e3f6c3368bc115522e4c452887317e6101a7edcb3313c13f0e7d08f271f863d343368fa10dba26fc8378bec9f871b7450e4f2794b626c44e58f271fe932fe0048bd51f2632fc7a54f938a323cea65fc0090c9a3f0c3188f05001219343278bd51f423e4c14f84bf0dba28644d28cbf20de00d42848d4f9a4a0f2c37484d89a4b353c3134bd58012193c3268f050c622f545328a23146628445368a5f1f123bd427483d310b21ddc26580bf1eb61cf40f94bd58012193478286311e962f5436e903913ae0d3c6924bd59e963bc48258bd51f871b745004bd58cda3e8436e8a1917aa28527adcacd166206ec1a38f7515293bc66328a2f1dee3bc23c9c6dd0f263d6a7e0cb93056628527dfc6e90ed908b6116822f05353e4e36e8a1e9ebf287c4d289bf1a8a27b278cc1af01420a62782c647001139ee5b788fc9c9b169c7944e2d97320aba671c5130ed932561b88fc08edb1db426e4bf9832e03f2548cfc30d3a3e4a3c9cfbf13ad1db626c8e0304a911be51a869d14590dd6505869d14250dce50e869d1449040e5cb8b93020507ce4f38a11136a27f43c989ce82070acc82e4009821e18c400e81f314c6183452e81030012194450783731dca2a441ba8cb9108239ea1b9ca690cda29543478a310566214c5c9885f10e6198c5a7841914963b940f4c5730aa1002600e81f30206183408786310cb207a465c846f001109562a88e4d0ab100264d98a6314ba29a43368a550d1e27945188ee52186156c2bd8e75041e27ec85d81b90012265c4e680c9058e07144ba8f2e841f0c845a08bf90df107a60f989b3003a1964081860d021e18c40f48255041e38b4772425594ba29545318a311dca33a41b989cd038a3cbc42d8be92176265c108c0c9058e0ab20f4ca691e323f6c5108ce906e5040e0f98a5d0c1a0074531810f0c621c7438f8a4b13f608440ea8651141e07a465c90c11442098442086b31c26096c12a810310161bfc37d81b5046d098627d848b14aa1a3c4b9893311da28c415983d310b22e4c571880d178621cc2d485a507f21b2c671821d0eda09ac64a85f683d307cc087801d0e3a292c53182110ca2283c24581d50e3e27ec52a8a5d0d1e25cc47686311e0a07a45188f1f05660f4c429885917261e8c4068bc310e60fe43628ce3043a1db433585f70ab61554380811706363d7a108c1f3021e007430686310cb20844130846f908242cc2de883684c332e486089b30e3e27ec38e89e514ba298c7e4846f04c2) (q (ReplayFast.packedGroup 6 0x1d1c0f986471446286472c82db0dde3d3467c849f1ca206dc20482a5104d396651189ed144a166c67588a3172e39644df88fd134a05ec7a64855a1f207cc2ec85d721c21c8450f89ed0642286465b8a1d21ce3d7c34783811d2e34e44d28fe7037618dc42a87eca20f18046f351058d2618d415951038e32295a880c6dd13cd4386005888a84ef1064870417b8a6a00f432b8c410bc606140bd8276a1ff26f462589a2a1f7002c40d50f98e32288a879c68f1439439e6fd8f5ea1b71c9c5314f258e063c927dec57d1f792dfe2868b7e964319145904c25830e3092797c6371e5d3af61768ebca1571adc86d4a8b86662a2a76ac2ab019a032c76a489f97e2227a83cc2d521f1116e277845aa04700ac8114e61858239826b1c4fb1ac532d61ed8cb4992b0b5464a41b1810a06c283ac64521553ef67de8f6696ff19145bf4b218a1a2c82612c07718493b3e67c8ece9c1f176c707456789ce159a603c05d180d40b6259902c9ab70bec6ad506989d22d5a7eac50f1fa93dce7b98aa49ce713bc739503b85f641d27b3c57d09691ffe16a87fe9a571b7c6954d958862365211ac4b31171014e11a8052838f2a5c3b78a83038e1d32793c083010a0e82778c5a91c4f063c2f841c78d2e071c3144bb38d4212a60e586288793169c60241f3801212a40f9830985e2386a0f9c4a9079207cc004830905ca1bbc29a8d2511eb06dc203d0b51bad0c2620384a9079207cc39787311766002447a8fa11c4e277c470892712ce286c52289f51456294c7fd8ef914a2271c5f984e711462284453804b0f462f0c4a284c70ace36ec06680cb0aaa045c1828309063a081410383d58eaa32141ea80069c4f12a41788cf9001207cc2038bb30e621cbc25488f505e20f2469281b721ee3c9a692c5511ece18743438d14982b0bc41d38cf9140123d61788a3514b229845278ee714ce1a3c47a887318ae06dc8758a130c6a0f4c2459079182a349262bca5920ca18dc4db48f585e22e4c7038cf9142512a61e484a90aaa154480184dd1c4e138a254c3c903e61cbc5d9800909520b6c37785550aa202f421e8299052e06dc30a8d4b20d2373a254c1f30e5e2ecc20384a921ce27a2254c407079207cc3978731176641d42548f25114622a4025876511ea3bc44f78a29131640ec73e831b134e06dc1778c569de3101c5d981f30e5e1cc483a84a91e4a228c02588f5172e40a445487651dbe0f240048ef10e5e1cc44dd89c5130239f42d3899d21e63f72778c04b172e1cbc39890ff13223bc487d50ff95d603244a289f2a1f71cc44c2898711fa25fc879c1b705de315c876c6fd184e352a62bc29d017a155247acedf145e265477b8c5689533b7c51a8a2511ea24ec4cd89ff149e299c4e880a5832e2bac16187d3172e2df43bb8bc30fda23dc5a3839b073e12a405285a9063a09ac87650e79dbe27744ec89e3130626e44f085a7181632c27f5cfeb138d40ee4f78a291382262c1618d08a05328544f6898915d626fa1e4c1f310161bfc1e482f103720a521e4c1f30df61bfc40585810e5e2ecc00481b90c3a3bf414a829b079200fc37680bd0ab210f46188fad88e2105270dc5210ddd2fb65338bed14a52ece39681f2880f1c640f9c00903e6101c71285190e461cf41e586ef09ba1ce415f80bf05b60bbc8148fa117662fcc4518b9718b640d25d9c9df13a6278c4dc899f06aa071431b8bb2880f101c175840703e600246e886ed09ba13647d68e1b0eda095465283e118613eb62038dd105b60024390903b13ce27f45368fad173243ca81dc4070e420bbc17882db057e40ec726c6dd1c9a2862817ca11205e18f44da4db793fe293c4cd8cab13a226dc73d8ccc880f07cc00486ef186a14840208db721ce1cec7a5840714ae29945088a5f0c6a43fc87c90fb1eb543fe87a902e880f40ec6db81f30012439c3778521186a010420390f921fb375c87dcfa3005943e60db8ff1075a07fa203c73b0dde148461a804121ea101c87bd0f70c7a18d44d850f7941a18dc4d150f5836e07fc0fd827d03a5439e0f980090dde148487350f394ae09fc878c9cf11fa26d2877c6dd1ca13f064e288fd135539464eb8a1b143227b44c48a25143a0dcc190834f1762065c3f988a9059a1d944d2839d036e2ff26dbc1f300121bbc290872521cd16661f18aee83e707cc39e81f305d61c942cc8e5114ae288c5268a3314ca29b477d8ff509ce1c145c388a31422012c6fe80bf1f82273c6db8b309f83288c52684e7168e33e44cc4e5183e6166436e879385d61c9450d8a19142a289450f85a70d261c14451804b074e28043c990351bf63b7c26480bf164e36de6eb8c2b87462d6e0db8ff08f2733e43c94a918c6e2e823c9ca151dbe30aa1d3c6930c6a3f020fec3a703f91d665158a2f134e18dc6db45998e7607ce00481f30eb2279c52b8a3313fa1c8c53687391fea2ec44518b970ef616644e7477b95d623f44cc89b50a662c323acc1f300121d642ccc2db0b321bbc72886030aa91d660f987230e721b747a5879314363f0c30fc52f16a509fe0db82ef03fe07ec13f81d28b3314cc30f41f38eb2279c52b8a23149a28cc4fe84e703e629b477d8fab19d6116c4518a11172e012c26383d907b61dec2cc89ce8ef71d6452681f314ae28cc5368a2309ce3eac22d90ef142116664bb893711e2) (ReplayFast.packedGroup 6 0x1ebe363859707411dee511866d143915ae2b58193832617c23b8c029004a009c6a945398ca6302213bc73d04ee275c3979100874f0b045ae42778e5e439413b81f30b361ce480b88a300962e4c1d382db02f614e436a90690acd1b5636e8a108a73285450f910514010e9e39c81f30b3609dc80b88a3172e0e9c29c85678dba28ca29cd0171146012c5cb90690dba40d44fe8a110c9a1dea1d3ca2320523f0c299812284ef07cc2e18f4a82f714bc5c440a582f609dc5358a3114aa28844f28a6f014a32d4770810f14963b9439a833f14c629748238b87114622845078b9700962e4c42f8945074e0b543ff82950372202c3808fbb0cd61b521d3ca55098e0f644b988ed139a0d6c5a38f2f14ea0aa44cb89b3057e00f487a4277814a05ec0dec71f1dc902960bd89e5014a28c44fd8a6b021e3b8452a8a2114de32d41a7902519d6228c5cb804b098e0f640b983cb1496251405f88a717861b7453487490d0206f476b8a6f1496265c29c803f032e1dc20decbcd036e43b43804173869e288452a897311da27342bc8d671daa26cc4cb82bf007a04760db81d2814b05ec4fd8a6f1496279452a893312e623b45188a210a7e06f4534871b14c602941d389b302e6166c3c88715047209dc16c899714ba18dc347811d15c6031c06183db07b22a0c6a687af040e34347648ace84ef24cc4b988ed056e02fc08e8a5c82e705ec5108a6f037a29a438d8a6314aa27ec05283a7136618dc5258a311f522974347817305b2265c01f82771f7e283a13bc2d90a7229744fd871b14c629542b38277051a1e4e309870084ef1a3c31b90ed0e020a6c33580bd1682154c13b88708acf1c6c2c0858310161bfc0dc8f8f0536026c14585591cf210f47d641739bae42d45da88ef0372202c2aa411d8d1e09cc31b8ae309920f64417804b16c22aa44238b410d963b146868dbb087219c43b78cef0e9a063c1a6811d02e50e9e0db82d7179a3fc46a586fd074e1e441eac7151d2d0e9e7d4861d07863492052ca4b14c628c44f28a55126625cc4e680a50c6200242cd8791047221544d98651141e098452e40a593ca27341a48a31126623b452e83d513660e9c052899687ab295431b8fc8874f29540ea81b705da074c01e8a0f0c6a09820e9c1ff03f609440e942a5832e0b0c5758ad711ed06f6771817b82f606f20e0c3610e1105ee0bd8a1b0e6243a20bdc7310e4a1cec0f9859b02f607045268a6d14ca3fd438288a300962e4c6fe80bf16622b340dd86290c6e30ac4da417b8e621c9439d81f30b360a945198a23149a23c44bb8a6d14ca3fd44e78faf09ce1c1422d8cb5114628440258b931bfa2d1c26380cd019626641ec83df02f618a431b89b4854b1cec0e0c6dd0e621e4a0dec1f30b360a944938a45143623844b38a2b13be27d427383a714a6227c4948a5916e21b741a78ceb14ae228c45388a9172e012c5e18765128a131c2b38dbb017e2cc44e380cd01962fdc4d682c1037a35ac154831d03820f5244fca1b0dba440a1d3ca1b0e5a43a2152c1f30b360a944ec89d713ba227c1d389e3171a24a44f48b710d262cc405f8c6312892e364eb87192201227e4ec89d713ba139c4e9894b118a07cc2cd89b9074e278c44f89e90d260d5438688a300962e4c4a28b47216e131c4c183db07b205ec53a899f0c6e18a244fc3a713c626e44e989d903e6166c44f87191ffd227e4ee89d709ce418c5ec90eb13050e9e4eb872d22010a960f9859b054a0e9c44f892916e22e6c5c68a3513de28bc69c8b3119d61a4c0dd88a3172618a431a86371406269c60a8746971b07cc44f892916e22e340e88d38971b0e9c44f81f312522dc45f3859b05c634e459881bb017e2e3452789f319d6228c0258c2f09ca13225c6c0bf0b36139c264882f00962aa445190170dba29b460a8a130c6a2e3260ac1851252305c239817b179a23bc2ab4be793f229245338b31069e1e3405f88a3009625125cdc2a5074e227c0f9859b17ce2e6c51a89ef1382399c4518b9711fa2fdc4d34b9b854a227c0f9859b182a317452789f3138a26ac78a8b9a98bb30540f982a5074e227c81d859b09ce317462b8e6708b632d445188a711522e5c0258b9317861d9482e90d3128a131c626800107b23c8c8758e589e47268479789ba9cb3244476a8f2298bb299c86b8b991ccd305615283a7113e2f9c5fbc2ef03e624a462e81b703a607dc6d0829497cf0e9c3a3889f8e32227a570c0c318f92b165a38b8115d5227e0f985d90bae0e9c2cd889f0dba28cc5268e1714ca139c1c08e971a722cc44da81bb017e18dc264882f15522a5452f489f8dba28cc5268977126e27f470b8a65139e139c11c8855136a227c7e38a11105e20cc02583d3091618d43eb8be9108e2b8c1fc85f515d61a5401b818f17ed227e5268a3309ce299432b8b530a6a2a6c4cc48558c6e09cc47e82c10fa21f4c5cb8b1315521ddc3f68ae1113e2b145fb43a783e61c84396892916e20e9c59880bf0dba28cc5268a6d1f562f9c6fe43a78b360e9c42a817b0dba29b44fe89cf136a24f45cc88fc90ab40ec36e8a33149a29b422d8a10874f3b7c36e8a3314da27f44e78b2913310a960f9859b13da21544948a2519d6228c152872d143e0e9c5008b71182a0b6c6fd8d3916620744728c1b700dd30565cb8c152051127e0dd8d38854b)))) (q (q (ReplayFast.packedGroup 6 0x269449e89be9d9b29144d5863d21112fde1bc856917ee17c40cb8edb132224f44c04e7983ee3b346fac0312109252640d89490b363b326a7ca5713fa26d45088f3714be273c31e8ba118570d547ba4bf7933a37d44bf4949940e25244de898706f237d25f6c1f705c214841788bea977f0b6c87e493d8c7a31c20adc1f7127a056a55cc2b920861c222b5c4d909ba0f8473c437986f2280427f898686f313ec284898884ff136426e8e0317ed056e170872d03ee056c32a8e1b008209fa15ccc051eb9056e17183770ace04cc06c8901013e0de415c8f730ba2056a170cf7b1a9e30ac7828f7b17da00fc6a781f7185607cc2ea85d10b360b8445188a5114e22a45cb8b9316c22f0c3b28de91f862efc28e8c350c9a0afc2b58ab921a6431c7918c6f079638c45c1863712fe3c547e4c4ff032e17d4361839e98df10542098445094115ae34989d71c7a27744e982390ad52efe6a78c2b03e6166c17088a3172e3dec0fb8bed114a2d84454876517263f0c63782bf177e30ac7bd8bed03e6166c6a782e111521d947e186ed18dd2efe349905d1dfa3d8c6ed90d317362c44791827307962efa7e1ca4513ea3fec4d68e7d132131be5f681f71856353c7bd81f30b360b844518b97114a2d8482e88a717862e4c3498c6f0d26417477e86e91ec6376c8698b9b16223c8c13983cb12222efe5df904a98df3bf437784e518de3d8c791848b0bea36c40cb897e9bd343644f14bed97da37a40fb4bed9ef6353c6158bed1e0b315c5334bed9a9e30ac7bd81f30b360b844518b9720ba22945b08b931dfa010c0fb85210baa0bc43a386ef1e0a2fb47d08f6309161b1433587010686069408a8fb702253dee0fb8f7b127b14745a9470d8556316c7fb42e185c224f47e8870c9c370bdc70d4f7b9a9e3dec7dfc0411f5b193c7d4c2ef023931be63789f69ef707dc29088c585ee30ba2b5c8c51216267c4c1863704e62d0473e819709fe15ac365895106b233ba6a7c1f7185607cc2ea85d11a9e134c42bc8571599353e16d8d4f0ddd3d7e4ea8db1133d3d462698f4d962e215e42b8b30851332841444efda1ee294c4d6864314113b8e7768f6b0ad2367a766c1f7217a3da273ccd331c45399e1a38adc92fb25f42714c6f948e3b6c63785f49c530d547184e198cd61bf4714437786ee3862718cf75162137f63808451066d373e2c1880b11722c8c0da861c981f17d43858c0491eb23d482188f5180a303a6cfcb9f204e28226a1c9f513423bfc4fb4bf79a661562409c4d91c06154215cc0d906ee0de465082b88acf00b401782b883ef204c0fb8a150e62159a409c1f70e7607dc39281f705d61b7c0528329052e30cc0dc8bfb0e62420405e8bf71436286450f8a1d134a204c51286371bf6169c8358e8097ef07dc39886df014a30cc0dc8329210204cc36e884c85eb0bd467c41f783ee28545fb856698bb06dc77e4bf78dbe2fdc0524aff9a86296247acfa10e19094e1778657051107de129872103ed1dee2ec90cc83ef094c36f80a517ee23d43bd81f70c9a193c4098c4915fe312414c829501560cc4841859b0dba3caa3bdc8f50dbe02945fb81b71b3e286c4f68a1f143a26fc3bd89a508931a3c62e41f78dbe02945fb8dfd03ee112457fc2f11b7601747108df1154a11cc21344498dbe029414c82951baa1bbc05583310a6e420c1e18aff0c3a11246e741f782663bf417783312106175c2ec871500160c64127825703ed37f6015802f18920bbc0fd4d9f91ea1b7c052825317ee06dc6248d9f1bf93126436800d106221343fa887b18921fda6cfc4e703721b7c0528133210642042cd85d90526027c05f80e1099243ac4178aa90dba3e2265bc05b196d359e5328a1110a2297a65bc0590d153126347866d18b923d636f80a504a60b6c1bd8c87166200b47db8133180e367c18c48139436287c65b8a228dab21444f542538dbe02945fb8c4911ea1b5476f8d67102604cc6dd8d470d0a06e471083311c62094c7b9481390da20d4409884d107e21ec2d3888b1cb315a45ec4dbba10604cc5f79081051e027a6b3c6d51892191c36f80a51b76017437785371ace0f0c24c81b71b9e2bfc84180309b77374c6ea8297037202f484046d5989223d432386df014a305434186d5143628644f68a25143a26fc35e88a3172636ec30e81b721d641ac50083d3170536ee21f844b20151b5636f80a517ee1b5436e8a6c8dab312436f80a50c8e0bc447a8bf70dde43ac2728dbb0daa37f636e8a4c8dab169c72c90e90b4e1b544fb89a11bfa27aa36ac35508b61b5272cc9c9138e26744de8dfd8d3a18f462f4dbb8c8e06dc13f8109166d23d632386df014a0b6c37788f50a6e359c0db81b90c2a00fc6eb88ef005a42048418dd315fe36be24c84109acf3754490c6830786209a47ac2db11ea30543418f81104e02ac22589211ee1350e4ff8a6d14ce29844e889b71ea242ac62ec6371e5e1f3c5a04c498dbe0294615cbf70e8d30561788dd31baa0a5c0dc80b500bd2fde19a871917ee2f9c37d85810b06202c6248ecd1baa04cc04586eb169a082c604cf7b0c392f9e19a8be712d92fde19a82db052a31245f3cb23025a350a5cdc6351b5d2e366328dfb1dbd2dc66a3820c92cf0d44135839e928b284c6fd89d0925b0f64313492987a624b2470ca0b0c7a26ba42ac1c31505) (q (ReplayFast.packedGroup 6 0x153e52e8a6314d219b471e44a38b86128c2e981030e2a153c1de8c9f1be220c4006883f111a20dc13cc81b04f21fda2a7c4bb096a14ec05b80ad164637f4039854f16e139be08185c30ba6424271eca0f146229745258a6310a2295270fc4ad09b938362be874a9bcf29944da8b4113f9165e2cb8d6a99c7271444e89f297bf29945268a3317be2842624c1311e7d2a6e081874a8ad709542138e2300b6387a21ecdc11d4a37fc69d8dbd054a38f2206cf790662089c18b438594ca3c4c4fc41f382a6379a081c1030e321c940f982db0ace02cc14c82970372185483f834485472e4c1c241f382061c641bd81f302663e4482a8ec10d6907ce1bd8e0c8207040c2e9851303e635142b541f38206174c2898d4504fd040e08187210e460a8c294864d078a10342eb80750266156421e81f28ef714b446242a382061c8438c87251a8a01047d6877b1892038415147cf8f9e350a3d7c00b0055054e0d281531cdd040e6a287af0206144c2b58ce282071ebc00487210e321c8c392810313ce29944fe8a4d139e266451984f31535040e08185290f5e002439087230e4a339c1e2840d0af612e403c8f491e420a2c38b4e4f9c9e38f2081c7250082040c7d68e2882071c8c39080410e4a3eb47898ee312223f6c3478e790642040a3d7cd450f5d3b0e05684b89a8b14b41788a770c1a1bba599cfbb096d1df61e9877c916f2244761440d8a52339c1e2857b07ce128420647af8e4a1c8c38c87210b36174c2eb87af11f23efa3d7c03f1e9a22dc79587af1a8a2ccc3478ee313e93d36294864d19ce377c2bd84a09e2726544e58a49145e278c5b7cb6f1c393b8e4c889ad1456277c4e38b6f16ed3b265e785f49cf327644dc899f13aa38944c146d593f21b544fb4e4d8f9e36c2714c9f5130a27bc4f589a11c4a26ea606cc0d131d351645b8f2b0f5e2ccc33686d50642244408146d593ea27cc36a89ee8f5f438c52941039dfa2ccc3368103132226b452289f504e6065c3d7410396663bf46a2810310e62d3c87f89ea925313cc31b89289c4b0f4c0e282c7019225d471a4e2193b2275c4dc8d6f1305249649289ec9b7705540d24c9594323f9c50f44d189ae134404f828f0ddd302603b8b70977f27f41aa89ce96e32dc418c493d927a287a3b3c133154a43243b34ad38cc62b4c3834b538dba385a49ec691143920d61aa8b7a8d17077439181f68c3f11d424bc559026601d21bbc2bb06ed0dd61ba8a0886ef305c7a642bb85c60dda0f9c471081907760fb873d03ee09dc2df851909ba3894397873903ba0f845a98bbf0b7a31220eec1f70b7e07cc0ee8e2484ef07dc13b81f70e7a07dc39c893d192a187c15d81f70e5e302465b84971ba61a2c41a822b0115125e0fb82bb0c3e24f464a872f15fe0cb432683470a5e125c1e1840d07963882604c72f0c9a3124875817b026636ec19881b904b23022710cfa120a2228c5c986dd143641ac3174c95927a187c64a82ba9af7374c7f7868a9a8718dc5a04c9583ee43ac0bd8c950266351c6dd4c9583ee1cbc624432d94ae29b453289fd136a273c52f832d172a3cba49ec1f7057614bc6f2461f83ee187c15d492593de26ec6b789848c0307143498b7a857707dc39c82ba8b8b23bc18c4533954a01ca15dc1f704ee07dc39782bb0b3614cc2e2905f1e5517160fb82bb0b8a14cc2fd82db176a183c37745c585c617ec617453383ee0aec2e28533118a010c30082f1220d180629982e50c0242d408942bb83ee1cf415d49019d92198a41ac1b920d90aee0fb872f057607dc3978f911c1a20d243dc6351c6120d6418881b001a1fdc446887b106a21b41e986351c510cb67d0878285770d1c81c41fd83720a6a0fbc1f703fa174c0f982bb0a3a3e5c26e83e10e321c8417a8c1706fa3e446fa42f599722a9a15dc1f703fa174c0f982bb03ee07f42e981f30e3239e215dc7190ba60dec7c88031211507f60ad81f7065a056c39d82f503ee07cc2cd815b0e6207f46a182f3185e14847df41fd82b607dc17a81f30baa174416f81fd1f4632520fec2df185e193c29084d3008235ec15d8ca103f90cb61758c3485eb07dc17a85d50ba20cb40ad851d186a30dc099800b0756096217ac1f7065a1474480815b05ea15aa196c93d124a24040ad832d0b361cec6a1cefd1e96411c45188a5114e2e4c5b08bc31ec63dac76e8ee31e250dae472892b12d62a62196c93d03ee24047b48e2102b637d40998f910ab20dac220820d065a022a4a4c44f0d1524f6398815a924b2fec0ad490183ee2efc0fb815b05be0da4480892485c30e2415d415b82b607cc2cd82e103ee1cb449e89490c8e0c246a18a4513ea29644d6899113be3ca452b4d439a860afc7268f509ebb07144d04f5194da25546dbcb991269350e01f8647186a43bc8174bf79b6e27a25f6c9dd1f8227ca4aac9e721e227f24a4c93d05c207dc32a8b0d12420bbc28e8041023924f617081f702b607cc2ea85d1127a0b6c32386ef09a6375a49ec6551ea22c32490c6551c35056e170815b0ca607dc28e86ef127a0bc428e856b209217442ea8133001609646e9828d1241096612c8316927b07dc0ad851d12aa0b820adc2e10e5a3d2c170872d17da07dc0ad8bbf1a9e39e42cd8ab91146229c5c98bc3127a27d44dd89eb134218f46a1493d92923b345fb8a1b143a) (ReplayFast.packedGroup 6 0x2b8c1ed83d904f6407c37382c507aa26fa13dc95711a229bc442887d1552130c54a81bb099202fc53a827b137d0bd68378a1e826b285450f8a011ad2286a045ca451432281c8348a28803b022c1e2801c8207279419589fa803b04d473a857f02060e5c00e80f1102504d604583c505ea15542a883970d6a1ebc35686ab103604d4757481b872e1c6c0818c488f5f0bd43d790c50e2d1ebe0458d010d6a0bd42aa855102060e5c00e813100ea01cc1f387af1b5e3aba403c8070ab10bd604583c505ea0e5c04586490d6a02cc73a876710250bd604583c50bb2175c1cb808b020641fc03980310f5e0074208849905ea017a409c1b90c391d9e0298e6a8d430e0475a4397872e33a4045439781160f143508397001241fc4098e750af606e430e80530ecd204e2aa87c92185201e2388e228f9332e40bf8716846f099411b413580b601c409a46a1872e040c8478837072e022c1e2907f2142170e2be8b2312d9153e1be9012872f022c081859b0ba60f141cb8a5d14c6292c7ac90bb132e153c2ad8e750af615f40dc8a690cda20dc7b78bbb13f60c6c0cb8cc50df1153e04583c50206429222cc197058623da1cbc08b078a17642eb85d30b36040c1cb8e750afa15347ac90bb037235dc059800b1776027c02980bf17de18741c08e970c62424c43e84c30db2132451943f18db228cc4cc8c2d139d0e5e2e9839707e2176404583c50d6a175c0398ed287e3174c0458b670a560f1435a891d20fe12ec05085d90bae1c7c591871500e625b401782bd087909ee1c082bc82fb27144c08bf9137502b606982d9056d022e056808b0ae615447018fd501161cac056808b0ae6154420c871d020605f45078a5d14aa29a451890db04f31a3c33689011c0d069631c82b282fb022c38e872721521b6452b8a1113fa28cc7c489990c722aa44428e6c811702b40818279141e29745258a5502fa29a40d2808b0e52298c3368b4f10e2217c49c84190aa239d42bd845881170694081817d015a022c3b680090e9609ec73a84ad05eb06e4342861c84f715442aa8e032006138a045c08b034b05f408182790a9e1ca4081827902fa153c00e8a0f14aa28c41e98f1f14d2292c05689fb034a279413d857f1cea15ec07881b90c3a0ef48168299057e0fc43f682f5139a397446189971366333431e8035068e0fdc38b88050d1a2b1c15942f59fc2387417a43f193ca29541e98b9710120cac72e88c3132e26cc31e8cde865727342bc8aeb05eb3ddc4d9417d84f202b4081857d0e3615542a88e0305ea204c27185151a6605f404e832b1e8a4302195c57d0aa2155409685c3176d0bd65078a5514c618d452e8a4b091615f478f8a3107a6381c42c880d07e20ef48484279815a09e473a857b06560bd422cc1b91ede37d217ac32b015a0bd43b6851504f239d4109857d0ab6040c3a586b70db21db42728a5711e225dc49b8a4d1422297c4f3899913fa18e4168875d032e2f84442888711122aa45be8bc30eca17dc22c848507de189c34686a118060d1c1cd839f063e2a5c3e490ad15050fbe1e583ef12f90bd619582791cea02b4403836d0e5240fc60382f5095e3cec72448078656022e13c857b0afa39d4056810315360074867808b1be90cae36c832a8fef0a040d981fe8ecf2eec7d2432b820609e473a857d034a02b4004832b1e3e15fc52b8a3314220f4c31c80f10372187442683bd205a2eec14c822f057e1b9c44287d715520fc4159847d16710cae78f86d914ae29945268a331ace18cc3358807037237e20d2c10304f215f42bd8e75034a0db419587291af6301c18884b3044e401c112c6590c39069613c857b1cea15fc08187f7095a12cc6e98c07081a3de414b837f06f63b440d981a500864162045c1330ece0a2c2ac84690dae0894117808a8fef040c05687f7003a433c865861c8fef040c7068279815a15442aa8e0304f2206c3fb8729107e09ee08180ad0aa209ec8168c31096e14ec7e98f490c2a3e0241fc0ad1ee209ea3fbc279015a154470185550fee206e271809d02fa01d460b47f7815a1544081881b0e3e1fdc13d902d087e12dc29d833d1e111fde55287f69037040c3a58103015a1544848843f0c223c5a2e1c30d15761c0213dc103212109e603d80ad0aa230c403b8533218502b62e185d7015a15ec24e8e750afe09e408185d9003a206c13d9096903709e4081801d0b86175c056857b093a39d42bf871b212a09ee356827b1d5102b613c85c30bb2175c2e98103003a206c84b80ad1d820f1c24e883f01e204ac41b481b84f2040c00e881b0e36174c2e18f1f0bb2175c2cd9091205a3b041e3849d0db23f1c52b8a111c2e1ddc31c883f110e03c430d86e7029e363a41fc6ad0dae09ec02f812b00e5206e2ec81030bae20fc84b85c30ba6206c056c4bb096a14ec0568836907f09e4081871b0b8617642eb85d30db2424470b881b993e37c403944a3850207fc11986d684f3040c2e985c31e3e166c13c855b0afa153c36c8a57146628441e98bde84f3128c737902d078e18547b085c31536040c2e985c31e3e42441de8279141e28c452e8a4b14c629541e9863509162b4470342798206174c2e190911d820f1c1de8f1704f204ac59142799062003441f82791119128e2e185d3094639bc64f8df10fef20c4006883f111a206c3fb8f1d1099))) (q (ReplayFast.packedGroup 6 0x5ce00e859b14d623d44518b93172e297452a89fb1d1e043c71880670b7e15dc7a98a3119d23aac1ec8be702e62792195c32b14ca007436d8a1f084a1d22195c01d065629b452f89cf13fa295c8338355058a18cc4518e3111262e5c1e584e51cbe02fc26284df14650cae19586330c7e28240338ce91e010cae2cd80670b7e1b6c1958fa111ea228c4528b9717262d8468c842511a227b44df8a1b142a0d54162892d1d563b52212c5770bf63acc308896d1f790cae00e8a59146a2894855806b19d2284a13fd0a907e1019e3a4801d80ce1c8c00e41618586265a09ecc171942175a053c161027a029a0dec00b10610076033801d1e35019e00e868b00cd003e1908b77001e1be20bfce4d174103760988e2281ab1a1436b4067803a3b94195806702fe035406e8079037a09fc4128eb1084a3aba13fc32b00ce05fc06a80dd00123cec00e83e108e213542cc85511b9e3b5a06ec61f0d49035638f817f00ce0cac06a88411e92300a06ac17f00ce0cac03c849715de136406a851f01ba3edc6998aa51016160420640d580ce0cac0bf849715de09fc06a80748c4727d45048db11359125e238849684ff007429e827e8b7b0ef425545058a0a262427e898e8b33007429e876c87ab06ec6cd839e83072fb4522417f8656019c0de85a902fe0f542cc417f830605fc4038aee87ab06f403383d5180516a60058df48b3300747724067803a019c772458394ca1166319862884f702ac13141358706002c2b340cb8156222a033c71f019600740de806704f60292065c13501950f5638d86b2826b007409a87ae85171a6471541358db604d20c7c0ab053104d600e8a6f00ce0f542cc832b037a00242de8a7d143a27b41458717068e04d415f82cf134a2f340db85a51a4904d6347801d122e234431986b70dce221443e888916c22aa4261876504e22a5409a81bb031e16944d282731a823b1434c8cee831f16a40c784c9073e02fc1398b1713490a2e00e84591016160c2c086ff037241dc14d809b051516f635b86b30e2e0e0c40945a5836e43b47f84599803a3c0222cc4750aa10f5600e81bd00ce09ee1bd833517462d3409681331f1e0826113820c80cf019c104871b14c5082600e8067014a27344fd81bd06561adc13d820905860b044cb89b3066a3cd4055807484130cac0de8067003a029435b827b146229544e689fb14ba292c53782090f2e214c79789b3066a0f52229c68f04e22ecc6778a830d8a19bc54b420988a600740528a5513f628c45258a6f10be0cd4104882f10662aa43bf8f2f13660f560db8d6d052a02841768459132d082619a801d14aa27ec52585bd041218dc4d981b71ada0a5405082ed132e02f40648459169a132c3ca83470c4641f2104c68f05f627ec4b989330a7e0f543e88b61155209c454a8bb3125a03b403488170f86082456743d5866a0f5455082a9132e07144d98533836e0bb414a43d5868e2d34099883684f71acc2cc909680cf019c065c6db003a1c6c50f4067803a3c2c00e8a6f04f61ebc36d86b711a2255c48b8a191436275c4f689bf14f21a3c29980670b4a032a13dc01d04f61eba138c2710ce21b1a13dc6b7003a0f5419a801d14de29c43738885110e2aa45be86db066a286450d89ed137e2a5483581b704f516661bf87168ad733bc365426f8ce209bc36343ff832e261a13dcd6d052a02841768459131106f600e868b003a3b9438f8791065606f4518807700f620fc3c8827b13ca27ec4e6834906561c6c53181bd146201ec52e800914aa1a3c2cc856b1c462bbc26e83cb07fe147c4cb82c3106e04ac591861d036e26cc31b884a8b3301ec2b585988f230074772871b00f601dc195881b0f2220fe1c08f871c2638cc0394791803a416c00e8f0b065601ec3c8881b111a1c7c36d883e918727744e2834913e520fe00e8a1b13ae27b479c8a79137e0b1441f86e6911b13942b584dc907f221443e8aa9151e2f0415583cb12d1206e0de801d0f5d1e4600e827b1dc906f600e81bd1dc9174e5228633149116f62d48d908a9f0b1453d41bd837a12fc00e827b0db602920dec01d039e1c6c00e827b13ae28640de85a51436245c4ab88d1144212fc5378a79143e28742a7868f070214cc4df454f803a287c5108a7913ae0cac50d891712ae234425f8a6f00ee01ec50e868f0a6626fc7c38e13057a0ad416c85bd01bd14ce16286e7110a21f45548a8f125a38ea13dc32b066a14cc2a7880a837b00740de81cf8e3e27b20dec1bd003a286c51084bf14de08e4195838f0e3629e450f85d31f0e0e043468a1d15c63a5c1ed83d904f6407a0dec01d039e06f44f641cf803a286c25f8a6f14420df438d8a79143e28743478ae307b20f6c03b807b071e09ec19a83130dce407c0e78a708bb30c7454b432b803a1a2c19545d7962e32ca195c32b0f2217642eb801d10271b6c87040cf804a033a2e9ca1514f2275c065c9ed12ae23444df8f39058a1b9c43e8a8f09860aa415581c9019603346a684c686570cac39285d2837b00740de45d3803a06f4195c32b0e420074195871b1dc90e5e4bf8ac513390cae195801d0d150cae2e9801d065602941be8397106d0cae2e9801d06561ebe36d8a148657007419583d58db629e2195c01d1e16007482d86db06550e5e0998b4d0e950cae2e9801d14de166c4f68a1b0d1e) (q (ReplayFast.packedGroup 6 0x2f62305c00b11161cb45a9458f982e328456642538a5e2f42089c00b09ca30dc752825321f6163c27b8dbd02261394005802b182e044605c81108b1f094c87d84e5001630dc75284f71b7a0bc42c742538226163c272800b006200ac12986eb078a104a129c58f1716044a0c4cacd10d9044e2c784e5001600c40158c171942222c3058ea509ce13a42768d3b21f636f45e8800d1972044c0c4819f10ae094c6ff8dc10d161c8c659827312c23ab416085af06aa1384630839e9973002c2c7888b0c163a9427682f11b792f463298d4891e71c842f0460b89ca3cf22c7c00b09ca30dc84b800b1d4a400447984eb09f2222c6de8ccf0b0e3b4a21ec7391a7500b61e2803100e201d4039802b005a33a42918d1112c2104c2078ea50c621924328847d0e3a1cdc700800d19663ab46ff827303eb16bc017c69317a100b61e2803100e201d4039802b1a7600b432486810826104430e85290a2214ac24c87351c02425c7528dbd1bfe3c5c2ad857d0b2225840da859d196618ec5f0402d80ea01cc0388d3b078a00c40158cb91d4a00b42ad857d0b1e258425090230b3a104427285290a5618c432890971b7a32cc5f082d31bfe1b9c43e8afb0e3e411c756402d878a32e4018807500562d9c25d84e50a5600b425084110c163c5a016c0a1005a01c403a8073005600bc3438701071a25b46d08293051e10f40fa8dd699733404288858f20452c162918b0499571b6484b4c9d80161c243c6859b1bea3a922eac5d518db1a2c53fca4d0aca29f22eaca7f111a1d1a2e8c4d909be17542e88d3304b2305a53fca4d18da144c5368d4f078a29fc4264c6d8bce2b0e35e8a3281bf2b0c06f4c498db629e43408c20978b0d1c24f417985e22f1463a81791b7530c601f8416985b112c14d8f8b0966164a601c9d905522e5c451878c872f300c1cb8c2d09da269464e8a1a985b264464e897e9807269c64e8a2a872f2ca41cb8c9d13212fe64e88a35144a266c4ff89e909da2b125f9cc351ba232925f7c41d0d3e198a5f6c95f003a25ea5f3c5a70b3a274400e89c297bf1f2c25c83c70b292f3628386e6925331b4453476d8eda24a25dbc2730c6a122c01a81970bee211c424812510122d845b183f90c4a2e6a5bbc693167318d471b4b018c1a3e4a577c5250eb5176618f85d895a329b42d08a40959f3b6c4fb46bd8d7a266255fcf1901f92aee4f989c5131e2bac4ee46bd93fa1af44e74ab7945228cc2b08a268d7b29b477d8ab680ff01fc35e4ab780fe138254dc79515f62502544cf45209201c47b88f4094fb26644fe89cf144629b4520819709fe16845f2894094f72b144df8197158a27444e18d5b0aba2f924beccab20763f424b4c9c306aa27c248ec98b14522e944f74901a0760aa247bc3210df1049e0938f56896312c47bf488d8caa2c32425c7c307c601e47234841938a16844e1483f8a26048a418c7e915f61fb45cb893519161c32409c8131c8d20965f98fd10e0d206e7eb805e8f87144c3e1481380f206141f18d368f8734bc55e47bd819213cc45747af8a5a3b0a3c8c04b1b110ea65e283a918e91db640284c31ce51ace0dc805e8cdf2b144e845ff879a0f4454245e3888e339a0c9c5630325177e6e38a208acb15945208a4d0aba288a281c379140e140c4c744038806010a2ebcd5701721bfc6a584bd878212f22e1c3990736099c85345c1830a16022ccca23146629042ae87bc8b03177c00e85e28ae3298c52a8a9514b914c600e810e898b099c1a58d0e892f02ec24b84c50536185448244c5892e02ec02c8b3c892f129445585310ae2125c16d84c5133515c605d8299052e185474845318a52147e1e28904898b27440728a59142601047d68e25136d125e3bd8043022b02ec178852d1ce20452226c2c1038a2adc5d044438bce28d46228d6284671adc3a4412d93a227fc4cd82c3032e03243968a67025a08cc4f48aeb054a2e5c05087ed1cfa0e6c4db831b05de06dc14e42338e5a299c4cd8197066a1a2c2be8701088608cc17786ed136e33ec73e80a10fda015407b4233852e375405d823300bd110e34583350afa1c0439684bf088611342a884b50b3614a4774412d868e32ac5a6868b025a170a238c5e7097e290c622856117b1109600e89da865716bc2d089d90a1e277213fc01d021e18346e4868a82e705cc4518f031f422a247c241739e022e4c36d8f2f134905160b9814514d200745358a630b36297459a88a31726273419f8a551e5e2afc4d9427d867e1c020a2c14520b605140b9842514c905160b9859b028a16fc13e87371dc909f600e873714da297c59a88a3009609fa0a2c32b0db629e4195801d02e61b6c512859b143a2cd44538bc3114a2d844518b73127a255c4688a190a7e051450084710dce29bc2ea85d121c2043c50d8e81037641ac13e8b0088e326fc15f82cb059226244d2803d0ca20472195c59b003a11c45368a5f139e293459a88a3114a229c5b98b6117860cac3198a5686570074536869111e225dc252853f028a28441e290bb1332142c195447182e610962be833f0e02184c5dd838c828b141c2458b490d8a17d40a2866f0ce215c2195c2cb0dcd05ce2cd801d021e0cac52e8a6b139a29a45318a5511ea228c0258b931e5e26cc0b98635141e019c2df85c119d228c45108d6f132e14c401e85ff1bbd) (ReplayFast.packedGroup 6 0x1b644fe438b98e22aac170438393fe00744f8424b8e0a092c384433989e217c2144c5af1ddd08ae3268b8b078a37440f6c4170c0a339a094c383001501f68798a1e8063044c39781ed044e044c0f6822b0e5e00c476f8719188a0cd462e803f00fa1cb4398812901362c8c14b896d05b61bac376855b0b26111c2258417072a3d3c77e88f51de6228c453804b17262f0c0458d9f208108ae018833518ba00fc0f6811300fa1cbc1138129013a026c59182971ada25b437586ed0c2a164c22384171a59089e19a83172102016402e822b0b2625b20f9c2db052d07b603e833501662eec14b81b90dda164425b411380fa1a2c0898aa51be2327c35a413d932627242798bd8826f26445298a4516562822089c57d0d1500c619a82f1052e02d46aa868b015600c414a82270e621c64089813700ee083209bc13704b20e2c189407d80ea01cc038807c80630cd40184113866a0bc414b80ab0acd00c619c8ba2805731046374021832e14242fb400d861214840bc8bc901ae07b420184da801738040058c1719420fb4436838d001601f484b813d196607cc6ff82cf0c76044c0068ead0dce21f457d80310056224c3848c9d1e6634ec2708ea5116a1f7c087802107a60a22010c00d00fa002c84b813d196607cc6ff82cf0c76044c75686e710fa2bec4498709193a138475288b50fbe043c69d8f33006200ac0108289a1f60a246c54021801a3ab403e9097027a32cc0f98dff059e18ec08986e710fa2bec38386a916be002c01087c50e12224c64e84e11d4a16e445a87df1a7622143eb84351b7a1b6c854888a89c334ec2cd800b07da21b403e90971e86362a21ac03508690fb603e9097027a32cc0f98dff059e18ec089800d1d5a1b9c43e8a8f038a2d72170c2c9038a37aa144c5231a9106f63478d42801b01f484b800b1b1601f484b800d1da500b60e28885155218ec314400d801604f4659807d212e18ec089871f1bfe0b3c373802d110a2aa438d800d1e5e06f2016c13d196601f484b863b02261c7c6ff82cf0dce21f4261800b005a43ec00e8961182e328443682bd0e3a1c5469d8e7311be3a920a9c639153a0fb209ec00b1c0204f46e081b70b52138444582891d5a07cc6ff807d212e044c0a9884d005a2d1487d8dbd0c721b9c43e888705c2130c5e1864b001a362438e8ea51a76237c0cb88b085c322243b2887d027a37040db85a90016138444582e105123ab40f98dff0056305c65081fb03f20bb41328dbd073e065c69d8b2511663a9209ec1d5027916a60f98dff03aa01f484b800b058a04f443644e180fa1b6c84b42e1868e0a24756801d03e60754170813d1c9d0b860058b71026e01641998bbc851301f484b8ed3182e328400584e110da2c640058289001a0b8443e8afb1b4606f2144c2890e6634ea270c2891a7607cc70084e10e663cca270cdff06aa01f484b82c50226224a170c07d212e07cc6ff84e1058a0b82270c00b182e328458b886c85c3002c03e909702261b64270884c851301f484b81f31bfe044c00582890db2213417082c509c31b6c373888b005a380431c90fa851321f457d81f31bfe0a240058c1719421384384886d071b0d1c15e42e183e61c0c005886d05ae0b8419a8b5a8513166c2d385a91d4907ce03e909700161b641c6884c82a732ac03ec07d1d5a07cc6ff8c1710ae37041aa800b02a600341448cb30582182a144c1f302a6002c01582ef0c9e0a22305c6011c01163e0e28b7a80fb01f43918d3a887b22ec2d78c6283e701f439e8d3a831316bc5c3407d80fa10f487d85e70016054c018802b0e32385c3928dff03121934637418980fa007400581f31d4a25842ce843d21f6044c60b8ca10a6a14a46de888b1cb2062203ec00b02a600347568e010d2607cc2f38ead0016054c21e90fb1c023a942d38113006200ac03e87050c62228c637804b0a6a163c6de8b471b8101f60f98ea51d5a169c38288a3172607cc752892d0b4e002c08987c500fa305c6508705196a228c02584c90c5229d40c4443d83e63a940058153001a380431a843d1d5a1a4c71b443d8016054c0068e01091607cc2f38ea5022600744b0859d1ce6012c42385ef11b635820f9cf3d0dd207ca129c5a116da364a0f9c58f1b823cf428c8d3b0a4236f428e90fb00163d1c4458153001a044c700868b12c215740f98cb3058e2edc1298dfe83e7002c7a3888b03e6054c015828904a71cc45a941f38dda3cf20a9c00b02a63d1c21e4153801600c401581f321f6094c69d86530e7637fc2c78dc11d4a182c294872108263ab43f387df02a62a24005802b182e12cc6d5807f1b791f9e005860b03e643ec329802b006214a41298d3b0e7637fc3908ead082a11f42c78dc1022625044538bc31b26239a305c58f1b823a940058031005607cc87d82530e7637fc69d81131116182c29a8dbd1b0e3ab400e89610aba2f42305c00b111600c401581f321f6094c69d86530e7637fc2c78dc10226105423e868b0e422584756855d151a250221ec1f321f6002c018802b04a6305c28e868b11e6136a0f9c73b0b1e002c015860b1e8e10f46de852d0fce1fd439c81f28fcf182c21e8dbd0a5a002c7a38ea51c020f4c2c78dc10e7637fc7f087e714ee0f1c60a443d8016182c7a38ea50e423ab439d8dff0b1e370403f843c83e70bdc0f94bd18b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255c48b855b1016285c2d0870511421e8c3d2885f0a8a151c20d8117044e275c1a78ce111920c0c332831d00a21d2443586b70cfd0dce0178a1d111605344f68a1b1842017402c81b906823c5c14a829b057e0284055809b0132262442e8a2506e605cc370863b14f226943998ff1050228644df819706aa2b245bd88a3037601540fc803301f9217600e8b5882e728740b98a190e6615dc2fc8603143e285c26e8a151cda2bf447541738ab6179c5f085930b36169c4038876829b00bc610833f029a1cdc50c87350e02287c53c871f144a222c50e809110ba01740dc8f111ec20a544df809b05ce0e946a3817290bb287450d86930ab600bc61088d112ae245c4058a170b421c1445188a117261e9442f8b110a8a151c6e183b908ba045c84089d719c2232408f81c78cca19c40e3414d805e308439b802f18421b7c34486871d1a262450d868100fa287c50e8c49164619ac282814d036e186c4d282d30dce221443e8ac7007e2f041e58b610d8a11f420882f4829b287c50e833f1e223d8414a89bf029a0b9c38f8d7502e502be057829a8d87190416782731a821b9c2f6839e8b9f07840d380148b9b02bc038456b805e308450e866b143e190449e8b4110e221bc42f8afb0cca2ec43838201209a275a204c5cd0b9d0ebe16d8f54841f190c6d8403d99622f4c5ce402f944200bc1078bbb0e7a286450d803d134a1b0c50f86370d16285c50e85a11d0241ac16f8c3514361b0c03e8a1d007a269450f873d143218dc3458a170b423a0483581bb142a2e3456680bf0879083e510802f0e7a2864361868b142e280450f8a1b143a1cc43928a23144a2d3c2d083af10dd00be51086c3143e00f44d28a1b143a27b401789bf1e5e216c5c98be910e60e9c5128a1f13da09cc50d863700fa287480490f8805f288401e89a50d86287c4f68273143618dc03e868b143a00bc39184091446159416d866d2012083c43989d71726321c20ac1bb152910265108719005f00f44d286c3143e27b41398a1b0c6e01f43458a17143a289401788731146402459a8a230b421cbc50c402f807a26943618a1f13da09cc5128a1b0c6e28745c98a95037610545e083cb081200ba20aca1b007a26943618a1f0c6e01f450e8a231a7240241a3886f15f63e32017c6c3143600f44d28a1f0c6e01f43458a17143a00bc4798b890c9a2cd474488a5082a2d8480e4409943600f44d286c3143e18dc50e8b931d8a012c4f68a2504e601f43458a1711a2245c272840914321d1c2d0802f166a2a0429a851d114a229c3388989142a2d845e18193021615aa361c03d0d16285c50d8a1d0e5a1c8439d8739144a0dcc4f68a190aca191c2d08c051146229c5cb8bc3074e1f0416d84e50be2375c0cb80bf131210f41848a14874f26944df906b074d0e7643681970a8217d20c7cbd3166900f63458a17143628744688957122e00f4474818f143e01f42048a19073a2fec398872513ae288c2b28a25036e19b42d08ff110ba0c6c44786f88813139429787230a322804512818914290e764f68a1b031e287c01e8a1d073a1c64512864f04c616944458a01013218d47ad439d9432063c50f803d11d213941718a1b0d1628745118565036e098c3368ff111160c6c05580990df226247aa8b31112a226444d819703760d1c5c98bc30eca2a542fb86c30739063e01e88e909ca1a2c50b8a1b143a1cb4390873b0e72159451289ed1432098c2d0888b180a02ac4538c79131100f632782ef023a063c1778c2f036e193c08e89bf0d1630042048a150c3a345462e86870636288c01e8989036e0bbc3278a17185e05ec2048a190aca18743de866b10562fe644886f8831f06dc1778041031e222a5ddc72514492b162ce8ac496a736c45e98bb0805f280431e872d0e621cbc4798a1f05ea27b4139802e965735744364b19835e372a3b5c9ed134a09cc4688957137e41ac79c88fd0582312c3e88b97063a0c7c58987ed152e078473e876a8b9f173c0054b17868e0d5481a82db1f712a961598b951b652a7630a84ba951b1bbc329874688e313cc23841e581f603f40498012801b0b9463a8bc903ca003216ec2dd16952a266e9828f096e112c25c41118a5a0bc40884a759b6227fa1c4c07900f60e2217ec9ff04e6065c27f85e7148631142f88845109e1e943b28547118e0bf473e412d946a00c42f38bf9025a3112221c4430aba290a4b0cc671ce523d647a88f9144923d6397873105de300425288f502b6311247ac2ef1802129439880310cae41ec2d28bf891e71cbc38c8a190b422892473cc010081237e56d874e86ff1a4c6d9437d86fe0df400548db8bba002a459c8750bdd22c652789ff14ce21b62458020816314943fa84b7016201c20d1cd451a66201a0aac155034521360ea86430d6e213465f89c4909b07545c9829f1ec5206e6958a31132e13dc50747f59c823a522c4c0bb0b1212da302c6050e0114162828fb28fcf266c4c6843d13151f7e4e1855d138901ce3488a6280e301c4039407585ce30fc19e881a80e701d4039800a8f8b29ac4cb8a3f139a279451885af181624c235acd1b09c5182e28784d88b73277c4fa89c715d626422d4c2d918e9159e25a84b7078202ec02f44e18a462d9a26dcafd175d100e05f8b2487db02e42938d1287bb22d456d88ba872b16bc1ee88b4871b) (ReplayFast.packedGroup 6 0x152c0d58a9283c719c41018664839f1dbc3ba8c530ef21f8410283270605071e6e186270a8e1514464811f0242117420f81c682e700bc0a680ad0dbe19242808a010c96269450c80cb144a14c450b8c210e6a1b444f6855b059e2ebc43f887d0f4a2bec58e8d9713ad032e0178c210e3605cc0a68a19005e1b7c0568531142e18c450d8c2111a2255c48b8a1f0e3e27b406581b71fe2194414a89bf14e2280428082ed0dce26244428887032e2d845548bc3156221b42cf85a30ac6114c50e40cb805e308436f80ad02e61c7c0e7860f052a0a6c06582f8839f00bc50f8c21143601f40e789a5029a00bc0b980ad0c621b7c61082cf04e6078c3358b230d8e02d44398505054d078e4d28173005e30840a68a19015a18c438081e305ea0a547c782d9143a262420a83471d350bd630780ac83c7183c7c54173805e308450d81730e3601f20b9c02f18421c6c017814d02e614045008c21067e27b46a5842d066a275c18d86df015a14c450b8631143623444ab8917143e196417a81e3137e3ce416286e710fe22143d18b6115520c1410e862706ce0f3454941e3805e06dc0b98a0118420cfc4f680ad0c62286c16b81e313123d5416881bb16861d720f1c0cb04c505ce017814d1432308419f8d4b085a0cd44eb831b015a18c450d83e90ca2192450f876b02e60b6484e417393da269416786df0a0a2d9464a414d805e308438e802f0dbe02b42988a170c62286c61088d112ae245c51282ff029a0c6c19a833f13ae27b41a78707114622844548b930f461d943148627060a0c0c090811f048606ac2ff8a010ca219244d28c77143d053651280ad005e30840a6873713da078c7f889a502e61a042b54173805e02b4610814d0e6e27b40f1829b052a0b6405e89891fe2269415f8a1b05fe28943188733143e0dcc2c5858d1d3202640b9437384e600bc36f8531142e18c450d8c2111a2255c48b896d13ae28741a78bb11c62228c45088a511522e4c42f8b610eca3b146e18d4104e21a641cf84571d4d078e512802f1842286c17f86310dbe06bc0db8617037218644d281f1059e25b44eb8733143a0d3c5d88a1f0cb238c445188a5112609cc1e5812516c2139436581e308fa00cc207414d805e308450d82ff144a1cdc0a642ff944a1a4c3998a1e829b26fc4f68355005e29c4056863114362dec383906b114606dc3288b73052a1b9c1768462815b286c0178c2111a2255c0a689ed015a19ac34086871892287403e8d4b05fe1c74512856b134a06dc7428d15137e29c4176898915920d545bd88a31c622b4c5cb83b908ba0aac1b180c107bd0bfe0178c21015a1a0450d807d189205344f682ff0722275c1d3834706f60dcc4df854f20d62ab21d3c02f18420e444eb814d13da02b43408a1f0d0e352c50d807d143a1a243358e190626217c35888711ada350c2394391829a27b401786df184202b43408a1f0d0e352c50d807d143a3124591866b074e0d1c79c86c3016a262443b82d10722373437340b5816a1b82361c5050b5229ba1d3ca19029a27b40178c21015a1a0450f86871a962874591866b14360dcc4d282cf037a3a6c4398989172e02d437090c686e70bfc00e8a17143205344f6802f0dbe30840568681143e2c8c09d86871a962874624866b143623444ab8917036e3a1468a89bf14e20bb44c485050dce21fc442887d10be2d845548a8f17de367422942ff805e308436f80ad0d0205343a440ad829a00bc6108373074e289438d8a79005e30840a68373074e289438d82ff068e286c03e8a1f13da02b479c86c313ad02b60178c2106e605341d38a250e3a287444580ad068e1c6c17f40ad805e308438d802f015a27b450d8a1f10ee0c6c20a487793da287c36f89890a0a0b44373888511122aa43b28a95192a06ec45f4415805e007450b8a1b18421b7c380871d0ab6286443b89890a0a0b445f086e70b3a221450a8aa9082a38ca361c88b066a2e8c1898b8f177a026c12b8d6d057a06bc0db89bf134a09cc22642ff829a0dcc1d38a25003a285c0178a1d13da308436188990636352c21682ff066a275a17fc3050606080c17f4899805e286c03e8a79143e05341b983a7144a007444589ed18421c0438e8a19113230b430e4899943600bc0d781b7134a09cc74d844d131226fc43bc0ab0dc30b6414b46c3829a27b40178a1f143601f453c8373074e289450e8c210fb61f743d1880917262dcc5b087eb152a06ec37081b7134a1b0c38e8a188dc3287c00e861d077a1c7450c86c3134a0eec8768a010a020bd45cd83fb04ca00cc0fc43bb985a1c0217fc205040e00bc53c8a1f143623444ab8917023e046c17f8a930ede107c3bc83d71782214c42d83bb0eca0ef463b861d08e706dc4d243a7805e28744f68a1b184223444ab89170d3a0e9c39981f1143e29e44b68f170e02275c216831b069e2ec471888a1114a22a43d18b610eca0c0c182827118ee081c08b89a5036e1874876843f1402155c1e68a93142d0e9e50d802f0dbe287434e89ed0e06222c61086d911a2255c48b86e112da3c5c38089d7085a0c6c3a4834f17621adc45188a1172e1e8c1818305040e080c08b885d142e15542ab8473193e18740db8293051a0e9c3d48fa30b01217608d8a9300a2107c435867f15a51b8650c8a1b143a1a744f6802f0e06308436c86df11a2)) (q (ReplayFast.packedGroup 6 0x25f400686b7015a3c147d090511146229c4548b9717262f0c3b281830e1a260442089c713763f2431343df805613620e3c5f1108e21145c987a510be33840e343278c862d4a17ec00d0d6e02b477e83df20ca3e84193855d05f90e5e375839687bf060c5558f62874f2ecc06280c10bfd0e5e045864d0c1e0a647db86e91a590e464ee89d31306267c4ea8911176d0dce81589e0864f1c0c4be800d0d6e02b47d09051114622944538b9717262d845e1818320ba188c5cf832717422102193c00d015a26b44d489a305ff168463442fd93b627c45028b53135104b61ff89ea8117022c16d90d101160b6c17e872f0e6204b43e085370b4a1c0c00686b7171a02b43458fa11bae311438280bf1146229c0258bc309922474514855d144d0bf6045810982120536055807082130b6c131840681171cc4045814d21d604b439789ef13e627ac05684e70b4e00345c389f4811704b4381803112fa1cbc00686b7015a1a2c7928c451146229c5cb804b17860424326864f18ca410404590b720ba2e7c2ae89a905eb23f451c41098e5e04b4381800d0d6e00c44be8f25114a2d844518b9300962e5c3458c45029a0bc417a90eb01163e8417e81b7118a0474084829885fb003435b8efd20ba188c62f907085eb0bc427286ee829b04b417a800d00621cbc76f873105fa169c381897d0f1a228c02584c71c4224945cb868b0b7229ec1e98981130e053432681b721da317217ec70312fa1adc55d8b9711463c9217ac9c10e620bd20e7c8a10f461e9442f8ce10a8a078c6e1841d039d0bd601889d9025a0d6c006872f14523b7c38186b7015a1a2c7928c45144e229c2ae8bc3123904b6397800d015a0bd434587310e32293c7738a59088604b48758a1285eb1a2c397800d0d6e0bf432785a50e320bd4509863514b10bf6398829f0d161cbc018800d015a1c644f48a4f136e290c52c84430aba251417e899a80370f4c00d42f5988a36d2153cab3011d05364888396801b02b436e86db029a298c5328bd5015a1b740a68a650db6298c006868b147a1684153400d815a0534006899509fe1b7453286db14c600c44f1868b147a157439881c1054f1c6453341c193f2323c675400d8bce053405686dd14ca1b6c531803113c61cc438c89f914ce33ac4518b97009600341848a2f09ce131c87583091dd628ba006c64d0c9e294c5068de920d20034517414d815a1b7436d814d14d21ce405686dd0db629a439d80ad0dba1b6c534872103810a1606489190f79070605686dd03820a1436d8a690d1643ac53f41c1815a1b7452682850db629a43458a410c8e1cec3e08dfb13fa139428e8721133228cc77d8f4b032e1664423884300962bec0e088ba850b02b436e86db14d2295c345864714221ce439d8721149a15947a584fb15a20a1415381b71fe2098c050815914be03c4602882711460ef486f42a785b61f044fe8a57136a18f481981af1bae02fc1538a330a4226640cb8035059a372c82742a787a6116c6a9834703760ad2142cf4b015a1b744fe86db14d240d453e83550612116c519414d8e5a02b436d8a55015a1b6c0a681b71366297439a89fb037206bc3998681106e1c6c53582850d3a202c380896d051a27940528bb11f46228c5cb8578850b02b436d89fb14d602b436d8a5d0d3a292c49988ed12e61b7451f85df0b42301445087a30f4a15142a3841b083e107408b822713ca0d3c4648121023e0c0c63e831d035a21720b9c2850dad053639a87330d0202b436d814d077a1cb452a871b14d605cc74782a70e02156c52e8add11461e6441b829b014202ac28284aa854f1cd405686db029a1c6c39681731d1e29ac52a831b066a352c37f89e5085a10fc36d893311da25cc36e8a5d0d3a2b7445087a3060a0c0c08b82070406155c42e8a3e82e702b436d814d0e5a1c6c5358a550e6a27ec39982a7141e05cc31e89b3106e3fc413183351f6e02ac4f2853d069e34b481242a78d021cb438d8a6b14aa0ef4399864921da169414a829b0e020eec52e82d901423edc2ad880b0a0a12ac8298823057a2bec7334173815a1b6c340814d0e5a1c6c5358a550e6a27ec3998a4b106e297445c869d0e0225b418d89e5069e2ec47a988a3115203645c987650c521d8c15f82d91a12265a0a6c6810e6602b436d88270c3a292c52a86310a62192c3248a5d106e28fc4d98a0f0e3629ac2d0869d154a3a0451881bb038a27345e480d90a7a34b2065c34911fa3f843e687d1172e1e8c5548c6b06062ecc2d182070bfd02b601786df184202b43188531142e053450c80cb144a16840b98335067e275c4f68ceb11462dcc1538a1f0c9619244d2850112c90a9e01786df015a14c450b8c2102e60cd44eb80cb144a0cfc4f6834f0636053450c85a119d622843d183050242047c18188a90eca228c5c98631143623444ab89170d2631dc3138629134a090c0d586510bfe28020b9c14d143200bc0658a250dbe02b42988a170b4218c450d8c2102e6287c3498705114622845c987a50c521d2415389d717f641ac3ec811721aa156c2a342a7805e1b7c0b980cb029a02b43a4838f143618c45128a1f0d2628642988a170b421c144518b930c52189c450885f0f4a1e8c36c88d112ae245c6708a1d0d26370c0f182a7039f2a5c66987750fc20c9c182811f039d0a9e20e83d70cd2) (q (ReplayFast.packedGroup 6 0xc05686db14d6049c00180d304660032093c003015a1b6c04e81b91dca0e3c19f810f147e202c3c9410f801a000c05686db01a6292c4f2893311da25cc36e855d0b42073c382409d8c26000c05686db1dca003406981b912da202c51f8335036e26cc0d78a4b106e185452a8a5d2102090c04e809b021e1c7c3ff8a6b139a168477f410f94ba1a3c35b89fb0e9209cc22689cd1a7a0dec75b820c81a702b436d80031dca034c4f2810f0372184c0f8896c821f003435b80ad0db6000c772871d0d5e20dc06989e50e6e27ec19a8a5d14d602bc14d8b231f6e02ac04d896d0c0a265c5a685770b16180c2fc810f147e10a426e8da314623e0c45185af1652012c4e68c1915463a2a087c33505360d1c7478b4d0136421a069c00d015a1b6c0018ee50e3a29ac52e869101a6228c0ee40d3815a1b6c0018ee5106e034c3438b230c26352c05740d3815a1b6c0018ee50e3a29ac39b89fb069e003441b809114aa2e4c0258b97026a0bec52e88ed12e61adc1218e310ae20f2c069857703e228fc0dc8341024e0a6c14a84a7076a180c0558fcf132e28c43e28e0907b60b5c63e89b281a702b436d80031dca1c74535873713f60d3c52e800d14aa04d41218e310d222ec4450885f03c622a43b287a3106e24cc47689731e2e1c04216831b060a0c0c08b8207040a034c30e810f147e047c08d8a930ede0f5c3bc40d3863606dc14989b3013e09cc2bc80d307320b344cb42438c6218dc30e81b7136504d600680ad0db6000c772871d14d62974348893311da25cc35b813503e20a9c41b86111e2e1c0452a80911b4610b41e1831b114622845078b930f46217c31a8bdb0ae20c1418181e3079a0f440d5824320c10a9e38e8a6b069e3fca0eecbb11fe504d61de8127815a1b6c0018ee5068206e4344805d001a1c745358a5d0d2220dc39b8f1705363edc05589fb0ab6180c2fc80a1176213744518f8321bd039e4948cea811703241638b471702316a001c12721d602b436e808b026a26d40938003186a0afc17582db13fa40d407387231e960d5400680ad0dba07745cb88a30e0e1a4c52b41dd86aa2a7c52b40e7824e1934001851d011630d416d9035015a1b7417589fd057e04d401f8999136a003435b8a4d07be13fc0cb8a570d160f2c31b81c50aca18ac429885910b62c545e187bb17d217dc5b182ad08fa039c2de8bf28007022c05686dd133204d44da800d0d6e28cc276800313fa07745268197054e1d1c00e8a410b321674423884f00961d9426483611cf90a9e05686dd149a27f44cc8a3309da40d435e801d148215945e841dd815a1b7404589fd09da049c326852f0f821c8c81a8f4b165216bc0ee8a408007022c05686dd13321cf40458725015a1b745198a4d1df6022c17587251e960e3c05684ed0dba04d44da8003206a0a9c451804b099202fc6eb42a78116003405686dd072d000e05684ed0dba24dc4bb800d01922d1c163883300962fa44518c5b06c62a84382800314ad04d6093864d0116003405686dd05de06dc83d8c2f02f630d44cc84e5149a28cc09a87251e963bec15384c90096228c1cbccb114bd0a9e05f80c9206a3fc41d18b30826b02b436e8a33149a139483d899905de003435b89fd0e8e065c00e85991482159442388450b3a012c3d28bd9098e22bc2a29035079602fc20c8ff116621a846d087130e2a04d40ff840b08f5049e05686dd0116049c51982a714210bf67d689b4854f02b436e868b1482295c274800d03123d2c3918a4d0aca083e2ce8d62824f049c04580ad0dba284400686b70612010410789fd054e26d417781b7023a07fc1ff822f1fe10a9e00680ad0dba295c31a868b061226640ea8397054e1efc3918bc3149a1594436420f815a022c36e8a110e7a1c9452b868b041d049e04580ad0dba2844318864f024e0bf41538725015a1b74045864f136a295c31889fd072e1edc563808b015a1b7452b864f197e02b436e808b136a003481a8f2f14bd0e5e05686dd13320b3401a800d011e2d8c0d781bb038a0ebc81a42a7815a1b744cc89b50d16295c00686b71e963fd4107873d13fa0e5c3148ba1037640d469c82db176a0d1c0d782a70e0d0e5e05686dd14ae1a2c107873d072d083e7a5800d015a1b745268565041d0e5e55488a510b61eec05686dd14ae003435b8ff51e9626d44fe808f0e0e06bc58b42fd815a022c36e8a11024e266432789b514ae28cc7128cbf2069049e05686dd01161a2c5208a570c62284400686b7024e28cc27483d305fa20bc0258aa9108e0acc7fa8723149a15946be42fd815a1b743458a411832238c70a8f4a824f193c021808b015a1b743188a11024e0e5a107cad118d1049e17880ad0dba295c0068a5f024e0ea417e81790e463d2a093c0ad0dba295c0068a5f0d1e26d435b9035024e3cbc1948b9313fa0cb44398723041e29321cbc2f1178d0bf606b8f5a824f02b436e8a5f136a295c0069035202a3cbc7a5885b0e4a2fa44aa408b872e049c045800d0d6e0c24020873105fa0b6c20a81b71fe20d041ff441585fa0b6c87e808a87ff06dc6b842fd81160c2409387310e320104018872f0d163eb417e4127811600c400686b70c9a43ac61a851d0e5e0afc1758dd105b60bbc38c81dd07be0f2c1f083ff017e13742f08181186e1ea4268812705222c8c1dd861c87ff) (ReplayFast.packedGroup 6 0xe4606983908a430a7c41841a383461a2a1d3c3a714d9023e77e808e87b712fc1ed41f189e607c2238c07f08e1054e27a815287170a7c480418183021f22152c63b071504be0978c0884ef13cc152415b803a056a059c01d04ed01c60598070825f04bc03840a9815201c2099c13300e1026e04d807081230244038408f935a26445048a53011e27d2281c9b516422842280c2cd176d139e4cc89b516fe2842271c5a917920e040e8827b84f601c2268c55d1c4d03362d880cd1a4d131e5208a4d0b3a28ca255c59d07b6012c42384a708162842253c59d091635f42fa8561082911ce51e8a43147228145bb8a26824f0d2409344638ac221b2229c4f70311110e38290171ec910fe11889948753261c4c783a9192110de4d48601147110b65df8a6c88530de42818a18882b29344fe81971331103e5838b4113d5102e5038a05130e26f44f584018ac20ffe2798bd087b73fac7ee84c916ae03244c343d9922226144d082c713750eee2948002875f18dc3ea43ad935616844d443a9931e16844c640d381a627521d3c693149a28cc59c8a10874b27a44ea89dd16ee2762095c12b00e107f625981fd1ce905de25f85e70b3a05dc77b43a3886e378a118cd45000505de00e8a3c8223038c07fc071036e03fa071c0b905e2010c08a80e3078e3554118829881c70444178852d179605dc3d78eb901c50e5e05c8f8086c7035c3e1436191421c2217fc68b0dde183425a8e750226007417f86470e8e0cec5e342ff96021a2a17dc0b91ac90a9e2948a8c853b2914149ccad149d06560ca85f484c3144c4464243980a090c588422794c2089c53342438b3608ce1e58d36845327145f389c0841b122c0734113800615f40898d99041a1c0405d8b22844f284c4288a58841b044c7b38d990dd21bf4149861c8227044c8168cfb0dda0f1c6a5857d205a1c0430d829c83e317d45e78b4683bb1ce44e241db8d2620d20e7ca6513fa2664526886d1421071e51e85a11dd905162ae82fe826b193c70d8fad05de239a087c5a11809040641f800281b310746d640d3930614244ee40b587a608a2057c9a3134e2d5c4d640ab93d2266c33789fe814b0d6c550409f93e20d3c4ed409d935e268c58d89a68133027c0384089875a1b5a033c9b1133e02244d7400d86960d3418e8ea0800702640018ee5015a1b6c033833f071e0274069800d14ba20dc14d8a550a62026c38f868f147e089c0878a6a8133000c77280ad0db6019c19f809d01a6003435b86dd015602bc30e883707860eec7b082950136026478883a5028a2d3440384e3014902be05686db00063b9404e8067067e02ba055c33f015e187445c870080cf027400180ad0db6034c5258ee5001a1adc4fd8067147e177c05a810106360d041a18d4b164602ac4cb813513660b5c06c861d07fe0f0c02040d9800602b436d8ee5016a0034069809d0d6e019c2ef810106862c8c19a8d4b0156292c4fd8a3f0636265c09a89b305ae297452a806f13ca18c432880d9141e14f42cd84dd04c102ae7c080ab106d04d613984ff032e231c3f88bc310da17c4507859b0b3a0f0c518861d080220da080c0ad0db6000c05a80d3001a1adc03385df13f60274525893311da3fc414d82951366028415f82d904e6265c28280bd032e04d44f281c71cfa0e84262834d063a0c7c67781011001071e05686db0006003435b80d3016a027414d829505b2141405080670bbe1fb43cc84ab02030ef4080413595961d22080c003013a02b436d8ee5020202be0578b228203000c05686db1dca027452e80b505360a5416c80bd1fe2034c00686b700ce28fc525861d0c62295432c8fb7044e279406c859b0b3a42cc51840d9801a1a3c00180ad0db627ec0698a4b132e065c28286b700ce177c51f893311da25cc0e340b5801a1adc0018ee5015a1b6c0698067013a273405a8b2302020a6c14a83bb0c3a297441b8a55013602ac3478227132e0be406c89e4820302b436d800302022732093c19705862caa080c003015a1b6c4fd8ee5066a27941a4831b01a6003435b80670bbe0274525883714aa29743478c4b136603fc4cb8197058603641cd90ed0fe2283c5e1886c81ff02ac59b40d9800602b436d86310ca2283c05686db01a6000c00686b700ce177c4fd8a4b126623b44b982c310da211c5cb8b9315d20d9c1d38626816b000c05686db013a3b941a180af815e20da04ec09d0c2602d204ec0ad0db6000c06c8a3114aa034c5258127003a28fc2ce8135036e26cc006863714de2b8c1ec83db039e177c04e89e5126623b44b98ee5067e0a344fd8dd7017e22bc415882f00961e9455488470a8e34343148ef102421d4442a40b5800602b436d80d301b229bc09a8a31036e26cc0068a550c6e292c093801d147e167462f8a0f15c60f641ed83cb039e177c77281af11da25cc380871f13f609cc07f8593016a265c0cb82cd0be2211c092804b03b613247048ae081ff112c2238b1f05b20a5c6eb80ff0202103a06cc0031dca049c00e809d015a1b6c0db800d0d6e073c41b86131f46036414682910e02027c0a881390bba1f220e7c0ad0db6000c0db89b3001a295431b8135024e3b9404e89e5139a2e8442d8be90af21c7c4fd4135800602b436d800d14ba1a3c52a4127800602b436d800d14d6049c3498a54824f000c05686db14ba)))) (q (q (ReplayFast.packedGroup 6 0x3e8437f8723122a00743e48a51147219b41188991001e065c51584f30b3a0ffc2f889c7108a22443d288f70df2151c4ef831b022e2b2a007c6ed001e0bbc3ab400f8ed61a3c4d684d70ea21dac336868f1f421bfc391801d0f920b6c03e89c7001e034a26bc6ed0ead01f637687ae80571bb43e2851d0dde176c3b587230d1a2a9c52882ef135e18dc3ec803f00fa00ac42383cb09ae215c5c98ad913911f66376830880fb1bb43b587190da21c8c48a801d0f92166c3928acf132617c427f87a900f91f162ed87150dda000c1f18b3b0a26137c54487c48f93245456085610d1e28e23e2d00306251dae7d08a67003a28f43918a490dda296c38c8a650ac210fc39289f9032e1dac3e084e50f8a28bc2ce85f1108a22443d285450a8e196c08b88f70df225744f147c58dda1dac16d87568ed71bb47d08a670e4a27e452d871914ca007451e87231492158421f89cb0ed6278c1ff8a2f0f5f000c3d4cb3b0a262a243ccc51300e212e430a829a8f2702fc08b80988ed7272c4fc8fd9064238743f588910f463db437c476385d62cea3accadf16c51d5e59d80028ea327e44fb868f13e901f603e8a1a841f1a3c03e8a3b041e28b2386c73102290bee4f8856113f90456178852d022a0bea385c5090a011bfe8558a588dfb1bf439290aa8dfb1c9452c46ed8dd2000c370c0710c1a12e2368ca5714ca1a3c52f46cd9fea295a361c8b11425194e14c81b9167a0a5a2e8c6d90d5e27f21c1c59d0b4e0e0a1c5c68b0a520e2c6f289ba87171a2c29489f5003a27fc14f86cd11462e5c5c986c313de351447c83d9134207141c580d30da2194c3778a890ba20f2c5c189f68da327d44fc8ca715211b3600e8ab913fd1b0e00e89ff0d16012c3618f9313e6169c36890bb0d9a2612361c04b003a27fc34586c30ae627cc2d383c50da327d44f586bd0b4a2612361c04b13ea1a2c82b898519ce36244f546bd87a613dc61e438d8d7a0e344fd46bd93ea27dc14c82bf1a0e0bbc17882db134226ec0e28e290a2634b405f82ad0fa22aa435e8f2313fe1c844fc46bd93ea0b6c4dd89eb05de268431e82f10d3a31c455488a5104a2a242898e288d5f1ac41a0c59106821aba358c6b106872c8c05d83430976186c14d46b180e2406c25d46878d0e1abe2c886a783721a6e038829a8d0f25b4591868701762a747bc46079c5a250228cc51905e2000c6f080b90c0e3b3a344ca2d200a1d62338cd351c0d19be33681bc8cb33fa4517462197a636ca255c52d05ca1cec3778539095518161ac8c1a8bc7172c70845e185b235522efc513000516f628987c08b33176c46d458b82660262255c6550086110a1b8c3710b51110e05c852d022a1ce46b2431586520b541b48b4b056a400c18a825704121882212c5ef0be210e456a4387870e1a9c6d343a58b6a0d643844391907a1d5c64642a38c861f5201ec66d0079094e2d08be50885034e0698002841f157410740d393be12ac4cf839105461cf416f873b13ba2e2c4f185df13aa260c069848b074a144c392873113d2279c34982ff04a6276a1d2c42513a90a8e4ef83a50a4a1ce44f1872313d21a4c39789e713a612ac4cf82730c6e2784804822b10e6162c15143a593a60e442de82db074a191c3e087210cb10e962de839105b6277c4f18599003a0e9428982fe8b33278c4ee85bd0b32279c25589d5133e277c4ed85611a8a260c06985008b330e44255872d0226166438c89e88bbb3f9469645bd872214a46f243918956277c2de89e30bba17841c8852917160f143268dd10943105c209846b0bc612821c8c9d313ba267c4dc82c10c6e07144ea80e30722034c4c1855b006a38940cb8b6313b21efc4bc87ca8bc316f44f184ab133e17744e989b90582277c31b81c50a4a08ac4ea80e3130600d45b187b7158e3cbc4f045dd8e7a0bac5c589d50bbe260c2de89e30956267c4ef89dd0bc2144c212c9d90bba1db421245e185d62e2c4ea85bd13c6277424585df01a61c944f4873105fe279c4ed85a11b261c2c7e545bd8e4212ac4cf89b90e76274c160873913ba25f44f4864713be07142de852917160f146e88413180627841e585e1170516f6255899f13721cec4e982c10e7227744be89e913be07144ea863d180617846ed44ab85de181432789df1716275459d89d909561c8439d873913d225f422d89dc8957193c59d89d9171627544ef86051372278c25589dd0e461cf42de89e913061a4c4128791114512ae2f389e31716275430284bf09de19bc00e87250e32276c3bd84aa8cdf12fc4f185dd13bd181647482e31d0e1dec292851313aa276430286598a4a277428989d913d2169c4ef89d507a613944f08623980a228c0258b93099a232c5c1461980e2098a30bc5610c0118164ee88e909ca277c00e87250e421c644ed89e3094e2f3c73946018b3a2f5c73945e190b62aa45f488a5055e322c49a45df9a8a164c4eb45dd8bce0e922e1c52d0ddd16f63bd80028b6318d455245a59a8a1a2a2ccc9db13be278c4cf863704e61a4c1c78443114a2d843658f5f08fa19346fd8529078a30c2221c5a10885119623282410ef1164e25280028b1b1a6c1ab8706803f16b400f85f0831f19b434885a1031e2c1a2c5c87310de2e4c57d8bc1166a0f2c2cd84d88aef146c63f456b949a122c53240cb8c7a032a29ec2cd0b85) (q (ReplayFast.packedGroup 6 0x177c391873d12f6253c3498d1910de2bec28c8707127e0d1c1aa82cd128e127c0f045df88860494310880901e625bc0308063008e01940228049190a18dc040808712c6177c4bd86931a3221bc43c8c3515f62f0c4a985390e0a364c1fc859b12be0f2c69b868a8bbf258c079896f00c2018c0238065008a01246428637010a021c3818bed0ac21ae429c8f9d10922d842ef86ca8d73110c0928c350c430184031804700ca01140248c8501e625bc31b808501020afc16d81e10bef07144a345df81e6003a29cc62112a5110e079896f00c2018c0238065008a01246428637010a021c43981d9801e1b2a079c75103aa0e3c07982bf059a24fc29c804308861ae2079c0f31e4e392c18d834703b2251c1aa872112f507660f98fb7166103ce0308063008e01940228049190a021404087ed0fd21fc40928afb178603cc318863d12a61ce42ef872112f617dc3e081af128e07140ec45f780c2018c0238065008a012464281d506d613a456489468bbf258c3788083010e13942ef85290bee00742b244e985b640ca079c809024a01540308063008e01940228049190a02140408083195207840d781bb038a251c16d8acd053202fc05080f3127e14e405c8bc912a6255c4ad84e91f351d4639d894e8dff1cbc4b146fd8e3225ea376c31b067e3c9c4a744bd867a161425e45df89ca258c4bd8c4d0b4e177c4ad46c38db225ca35cc6dd12ad1916297822a8c43258c27d850912ae351449f45db89f213ac4ab80b9127d173e36c89768213017c7208b78818f031c084888d000614a4296804102123eb40018619021114f63398a5c89af24cc4768a8489a32f2400c8c7486bb1864345416782660c5a0a3c4b3095a194a0a1c5110345013e2d184d0809b191437388890eca21f457d8885162600d45be8143009e01341ae87070e12059c29e8249110a2c4c01a8645009a06c40a38a8286bb19143738885162600d41af834f06ba334c0d881478f56173c61c41438286051c07e44a797622acc04b4497944626644e78a33019213b421e868b14810f864d089bb13ea329c2c741158c6e228c4528b9316c23b141378a988213031c084864d000614a41e28b8b092e37440788417104e1264359410989ae04244cd84a7149e284c08a8a3509de26dc4ff81970bb629b452c863d0c2e0f8452182db0d1640cc0dc861500e2427a2edc72d018d042608480e30005061605c8652822b04540c2800289af1cec0634391832e0b3407d4185830a07f628986e10b7906162898185034701c425c4185830a068c42587ca834706141e589b70a26129c11a81fd0e5a125c1f187c317be11dc0d141fd846a156c1de85131426266c01a8a4f0a12299c32183f70fae212436182eb0ca5061628984a7149e284c4cd8509136e34dc26f859b030a391c3e584b90ab60ef40fe8a670c86122c1c841fd8a26137c69b81851c8e12e41e387cb136e266c4e882c7094e1cb45368a590e762fdc24b8dd303fa2f7a253c4a70e72299a253c6b7018d0f8651a84f7146a274406483d3038a354a1b9c52f0456000a1b1c6210d950ac60bf8002818f031c3978593144a031c2928123018e164c51285250e7a2bfc113ccbf0f81031e2c98a25149e031c0bf82b11426299c4db8643001e2984536866d160e21cc5c98a25044e29645d08cbf13a1089e0078a1314c2299c536866d0c862c1c4398b9314b2089c5d08a350b7a2742158ca6114ce29b43368a4f107e089c51a417f85622e2a08ac5931a8a2892063ca4f144a299c007811314b2031c08a89b711ea20fc5098a35188a18d41b1411594b2044c5278a67001e18dc0bf8a35188a0454509836387a613bc57141158e6204545c581071a0d05fe533873102fe045432683c51676041c6d4417f93fe296431b8a4f142605fc1b189d0818f29640898a4f144a299c007899b018e26dc1b98a130e620f821b9ca2514b2003c53381131336031c1b988ab14ce00c43988de518ad0dce0078a670226266c06389b71486293c3b6859d142614a40188731149e37941b940c791ea20fc5098a35188a37b2061c0c701862a121f0c9ff0c8629d4191887887bf1c944fb43af8e4a26ea1b9c99b09e602aa192c4ef094d0c8e16680350c86065c284848b16fa20345e180fd107a21b4172c0a115c9083e17285c2805727dc5058a4710da264a007c76b1f421bfc00787190da1003e3b58fa10dfe00ac392800e805700ac3b5868f0dda3e8437f83250006170c39282f705ca3f6a015cfa10ed61bfc3478723122a0074376802b13260bc418485c30dde083c29a8a0a80571a347d0876b0dfe1c943a8801d0d1e28ec39189150f921bb4072832310da282c001852911f21f04377803f13920ffc5168aa707be00ac54483e11c8a002a192c76b0d1e264c7d086ff003a1c8c3e48323122a0c943a8886d14161bb459f80030a5223e43e08372864b3e8437e876a86471dac7d086ff0e4a1dac7d086ff0e46245400e868f108a2244427876510922d84423804b13261a5c3e486ed0ea20c8c35c832501a62cfc70e8003118e272430c89ae864b1dac3768fa10dfe1c8c48a801d0f921a3c423804b0ea20c943d78a2c864b264c00e8a3b09e6167409e88af05b60dec6284323803a28ec472892b00061be418d8b3f06460c943d48c5d145a26bc27988d319de0eba007c7510ed6) (ReplayFast.packedGroup 6 0x246a041c0250052021448f808301e624ec1b181f10e46133c491804b108e1c643908725126e24bc4878561072618dc489890320f623e447f8ba7122d0d8e49981f5010618cc49780f30e3624ea14accbd036a1642079c085123e009c01280290b5e03cc2674083810a247c01380250052020c49981f11aa2133a0f8c5af0b3a031c3918922810b021449981f1124613c400e893b005200942d384cd004e03ca0fac6d9126d07c6042893303e224dc0fa8295122613d43b84295810a24cc36d8ce9122d07d63198733125d07c604280f58db224ca042c01d1276009c01180290d1602142928f930ae60ef439c892f0d26403447f80f50c5a21644068b67122613dc1fb40f58c6a2d9c4894085803a24ec0138029010a03ce417808795522e0c4954085803a24ec49185a7004a00a42674083804e00940148d5309d6245c27c88ff09ea244c040c4e500cb0f1453b406382560262030c9f3149226ac78a8b62809328f43968a3e808f293452089fd139e26641ff8a32802301140088023153101162608973010a257c34581f1008a33a44a94045810a257c26089730d1607c47c983bd15de028429283630a72256c0308063008e01940228049190a03cc4a180810106021c1e984f707e6203c3bf80f5019213b20f8c08517da0d8c29c895b00c2018c0238065008a01246428083010e258c14a84f3181e25aa042c36303ea25dc29c895b00c2018c0238065008a012464284c112e603cc4a18083010e02144b1829503e2158427989470c02254c7438002810b0d8c0308063008e01940228049190a14e44ad84c112e61c8c4bd80850a5e254c22985a4810b13044b983dd12ae02142d2c73912dd021626089730e4625ec079894305de02121eec4c112e603cc4a183dd09db23a44a343dd86c614e44ad84ed098225cc391897b01920f741aa8d2286c724fc00181f512ee14e44ad806100c6011c032804500923214260897301e6250c04183630b4a25ec391907b12c6254c27786168b4b0d8c260897301e6250c17b808512de19542e1408580c2018c0238065008a012464284c112e6021431a8b8b12a50d8e26089730b4a257a0fac4c112e60d8c26089730dfa07d449f8003098225cc396896f0a72256c0308063008e01940228049190a03cc4a1845311f2254a0fac003098225cc396896f01e6250c17b852d03ea25ec04286310ddd07d6260871912e5021629c895b00c2018c0238065008a01246428085010e07d229cc0f3128613044b982ef098225cc07989430006147e3278b3a89a3144428f44c181e6250c00186d912ee12f60db8071068212ec1e38d4b0535110e1a083f580e212ea14ac59d0b4e2fb20ecc619000506ce05c8b4503663a4a079c0f312e60a5416482cf05a6251c4a7893f07ea256c0ec84e509d613d427885db12ae254c4b184bd0bc107661fa895b01e625cc14a82cf129e076404180870982258c2d385f510922d8422186d912de1cd44bb44c181e625cc14a82cf129e1cdc2e7444383b20184031804700ca01140248c8501e625cc31d8085010e1a4c36543f581e625cc14a82d3127e0b244a382bf03aa134214ac0f312e60fd414a85ce87eb07640308063008e01940228049190a03cc4b9863b12de1a4c68c887310de2e4c5b98afb0dce139438286270b3613041e584d912b50a5614a873312c50a560308063008e01940228049190a03cc4b9863b052a2c4c44286e700061394283834119750a560ec80f312e60184031804700ca01140248c850c76021404081e1195207140d7894706d6253c14a86ed066a1fa44a58afb069e2b744b5429580c2018c0238065008a01246428085010203cc4b9863b03c207144a38ca9035e020c14a829b05b2028449f850b170a1b9a1b5c33f1e1d07664bd81d912de0dac38d897686d703cc36141d981e625cc2e7897b0e3a25ec0ec871f129d0766079897300c2018c0238065008a0124642863b010a0204167836b03c207642fb436b81e625cc167806100c6011c03280450092321431d8087162604943f788730dda1f54001866b06821c020ecc0f312e60b3c378806100c6011c03280450092321431d80850102021c0f08ca9037e06bc00a87b110ce076437687ef16c21b2c58487d483b3258c0798973059e0184031804700ca01140248c850c76021c14a836b05b21a3c49f8d410a162bca079c0f312ee1bf407989770e5a25bc0ec868b12be0184031804700ca01140248c850c6e1a4c68c886f15f61c142d086fe83b303cc4bb81d90dfd0d8e089895e83b3179c1b1895300c2018c0238065008a012464280f312ee1cb44b7863703aa02140438373127e1cc44a7832310f207621b9c0430e190d8e07989770dfa0d8c4b1806100c6011c03280450092321407989770e5a25bc31b86931a3221bc57d80030a521dcc4af85a1208d0d8e079872f12ed03ce0308063008e01940228049190a03cc4b786370886256c1b1837312de1bc44b183f512be00740bf868a87eb021404180870ac216742f9866d12d50d8e221895b01e625bc0308063008e01940228049190a18dc041895306c6258c29c8b770c2e2fb21b1c06100c6011c0328045009232141e980850102021c391897b0d2634641b1887312be20243458f93077a0fd2221c0f312de0184031804700ca01140248c850c6e02140408443024a))) (q (ReplayFast.packedGroup 6 0x326201dc6df003a3c1c36c80030ae639d452681b90e12228c52b853100e22dcc65e829914220afc28386390dcd00de36f801d1e0e1b640018347006e04c47d58faf05aa30fc01d857b1cea06e4788403b9f6a0ada01bc347000600dc2a88e7500e2301a01bc3471f563ebc16a8255056d001636c8b3508be368c1a381710006001412280ed0982205c21088eb02ea0ec4591813b06560f02002c66b0db22cd422f869100061adc332885f10e2001411f858d0d8e1b242e8863f091a2074408842111d605d439b85d2800b1a44335866510be21c443080550db22cd422f84e51b4605c400184a507e603b426080050ed21e143d387f9103a200c40b8017084223ac2a1817507620efc591813b078200dc31f86410dc6123401d86c9084617440cd81e50e6e263c0438a06806f01a43f283f3103a1da4332885f10e221943c0886116e6202437386c70d8a09bc138821b091a0c1c1fb8365059600da002c4e50006368c1a38b3502e219ac36c8633011a1a4c07684c1102e1084475854302ea2c8c09d83b107820cac332886110ca217c5c98b730f0221c458186e70d8e09c4150821b060e0012195c20104062e8c19543b191ba143c46a41759466143c52640178862005a046c693011a1c1445188a11726217c313845d127101e62b98175084e11a403c8609076206820bac57302e901ce0078072830f1a0c30e4131830e04c42a6c1331d81061e1fa81319cea15ec2a685de80e701cc52e40dd826203746128d7e81bb04c46a3818700f203722efc0710819176e33a8673072517665258a311dc2167400e8a3e8b9f000c2e6c3c5217511c651b847113e1172e3498b6d191916e62dc8a2a84330c8c50141b1843206c2266c4cd072516ee1608a9e8b1f1a4c1aa82c10b1d16964d389a9135a26c44bf8453134516465048a2b1472264406484f70879135e0e28e3f0e09011602284d6809b011433d40238046011402641158046011408a40c38046011406144258046011421240d9808a008c06c4465808a008c232400580460114002456d808a1762006c023001915a601180450bfd032e0118045019510d601180450869029e0118045014d0a2e011828a819f01140674275808a09d2211c023008a108a0d8c0230361159e02280230b7514e60118045152513c601180450d4504660228023023113b60118d3089d7008c022856c8333008c0cc44cf804633ba003c023000d1336011874c8983008c0228a8287ff008c02286ba87e70114011877881db008c02280ec80d3008c022806887bb01143ba4051808a01421e1c0450ea90f060228a96872701143b7438b808a31f21c1c38b06c727cc1c189ee864727ac03f898685071cf44dd427f8c7a0aca059c573016502ae0558a3483eb3904291856683e339046ac40f5887e26c451e84f70b5e022a079c63b14a5021e00180b90a563c2419e83c1097102162e385cb0015020e31f8b068047008c493402586461efa011c0851266008c012873703e900964918025010a24cc041891b0db6245c2888b67068207d2012c087004a021449989130a0e313c1c98804810f02144998023125e1cd40fa40298c3a03c42e6829a804f0b9c57b82e70c9606dc14181ff067a1a0c30e82990786053402040258046021449986310c6618e431d892f1226240c0db82e715ee0cf43418c268047021449980f5126e008c31886330c7218ec497891312061a040db8cbd0005008e48780851266008c48382c5004e009401489750c55008e07a8937121e021449980831236009c01181f101e6240c31d80870e360f744974087810e021407a89370e921a0413f890b12da0d04001427f810a24ec49980f3120618ec4878029069e38c4495408781e6240c041891b010a03d449b81f1121e1c74399893b010e24ba079c0f5126e243c0428933036e3fc419a890b04fe248c38e8733127624bc3498fcd01e509fe041891b01ea24dc0db8ff104f623fc19a890b0636098c050808503e2243c4998023004a142c07c805516fa1fb44438d090db61b9c49d89170e362aba0f8c90f12660b4416788ff12063af400140f5810a03d2079c027005218cc8184087804e008c01486930c6e18b455a8b62810b021448180270052021c49b872d0e321cc4018892f1276243c48586930c6e1d7c5d84087810a240c041891b004e008c01480f306c624ec0f883631276156c041891b0ac215a448f891704fe021a1b1c01d0e46247c2b0892281e702144818027004603cc49d87210e4a24bc487863706c623fc16683dd96c61edc1c9cac715e10d8e04289030e4224bc31b87250e46248c041891b005243ac48980431a8a05e448b890709f639944028c4e81e7021448180831236009c011802901e607c649187390e7a24bc48786930c6e18b442d8aa90f7622945b18707059a0b041a388ff0b52241a079c083123603cc48f868b0a26021c37582fe810f020c48d8513004e00940148b3b0f820afc1758907121e0d5415780870fa103ce041891b004e00942d080f3122e144c0f88b3b0f820afc1758907121e0d5430341f1804e00a43188647125e1a4c59740f38b4207c4323864d01e624ba0f8c5a1010a240c041891b0046009418488ff09fe07c417582db121e241c54d839083e3020c48d80851206009c61a89130c7a3a0449540f398d2244a042c0830202) (q (ReplayFast.packedGroup 6 0x26d453280050356000c1228163175e424c15f80b90531058e36c819b012a28444da8a65000a06ac0018245006e221443e888716261f5c54784c316fa058c14c81a7046f149c25c41a78336179c11282bf00061b6404a8a11048a118453289b5006e266401a8249043630e40f081a711a613043d580150426390425d42258db2000c0ba84b88437066c36c8095142200d415f84610006129435f827307f60fe42e883b5002e0b543fc89cf07e633246ce4163910e2df444287d71626118453289b5142223c425280a10172139c4cc80bf006a0b4c52f824901fa106c822868f02c62c9426083ff14661fec3da80c9183e1afc0e641ab8db2000c0d781b91c8240344cc850d006a0b4c3ae888516261f5c61c86bf043500160cd86d914ca26d404a8a11000600140d581af0372390480689990a1a00d4169875d110a2c4c3eb8c390d82086e1fd83bd07e906ae33580950dbe000c11283c7000606ac0388f608357066c36c89b513fa066c36c8a6504e60b3c04a8a1111e200dc001807114be024452b8f790536107c20e865f13ce0c6c4678203139e0e2c1cb858313322aa4442875c800b1b640cd8a5f03361b6453289b50bce025450888f1006e000c20f841d083600140d781b91c8240344cc850d0a06424c43f888510be2d8433286c704de08ec0d5821b096a12ec0ba80a10186139a10dc3c700be024409d84cc800b066c36c809500060014272850f0a4e424c4428aa91f110016002819b0db202545088003046e241410d42378db2000c1e38237047e273c1cb89990a1a424a11bc003110a08dc5b0805f1bce02ec7b0423f8db226d41648003078e29943ae899901720a6c7b08f79063627f46f3859713cd08de532887f110a217c5b086651bce1b1c100833d046d0016308819b196e00dc20d841f0db229942f3809514221b7c00182450436149c849888510fa2d8457d8de7000a1cac783421b80061b640cd809514220914532821b047e273a122c4f50a1a28cc75c8998847f1b640cd89b5059202545088baf110a2aa47978a5684371b644da8a1100060e5c4cc850d05a62ebc4428b611bce3c4402e87f4812b000c04a852303c5025604a81e38006075e1e281a2812b000c1e28095033b0fd4001416b836e26d204ac0370a7e066c36c80030a22131c519852b09ca29340ce855b089e12bc0298595027605440b58ecb1bba30ec04a416b8db2293420a8339108e012c0f140958db2066c4cc8a33006e000c2528ecb136a37744e783f1019220ac419804b0eee1e943bf8be9108e221c2a382ab048e0ab42f786e702d6075c22a80f909820254685419d8336000c01b819d00e21b6400181bd078a14fc0a18a3314ae26d431d84bb0972156c2c284e50a562934263909310fe21f43d284c30a8e1e4c457419d8336000c01b819d0d361b640018a57037a26d431d83c50372017c0a180bb120a28cc25d84e50a4614ac0a88a4d212621f426181e3915e02fc04c419d8db2066c00181bd136a0f146e9833d033a192465e80711cb612ea0dec1b70ca232f20cec19b00061b6452b8aaf14ca0cf44fe8dd313ce0c6c1f488f1006e312c4e78a5f0da2107c20d8203033a179c10d823f0fda1fac3f78b9310be2d8468681e3037a14e432f8306847f0cf44fe8273059e374c18d83a1082a3974667421b84e60b3c3ed87dd0f462dcc5b087eb0dce35042f683a084070d3408f8cdb18ed067601b819b0db2297c20e841f0006295c5578a6511e206744398b93152a02441c5419d8da2297c532827314ae06f40ce865f06963b140e18b93049906765328a5f0da2107420d8d4107e634720cdc6af000505c61a78cc682bf13940018341025701c425b410b8c9232f2082c46108ba2b8a041cb490a0e2062031c19705a216dc3ae403b878e018a01bc0370076018e2218002807700dc01d80030682406a01dc03700060d041a140378db2290436c80030dbe020c8548999083200dc01d806309c22844286804114be19ac00e8f07020a1c1c45188a1114a22a40258b7310be2d843b286650216299431f90930eba1b1c0db8531057e2ff2085c2010db2000c36f90a91332018c2708a110a1a179c52f801d1e0e1adc07886850d0602ec83f85891c5e186c0ba89e705320f3c085820504060a6c7b082bf07e60c6c4fe8baf0f8e06741cc410594be007420c81050005020e20c80370076018c36c8a5f0dbe0074783800301060416822866101e21a0c05d907f0c363de414d89e70636053c18185530f46166c1b040838dbe007478386d9149a018c52f866b00061c1c45188a1114a22a45b9885f16c21d943328201010603c43428683017641fc71784b7078a186c4f384e514220a6414d8f61057e0c6c4fe8baf1a1226d459b899881071b64526800314ca020c508808d878a0fd2031c0031cea000c0388766807700dc001801d0db21b7c031808d0ae639d401d8efb037214c430e85592006387a046c55100c700dc36c86df0006166c01d808d02e206dc4da806300e21b7c00e8f0700061b6425b84bb09ca0f141e38a1100be30fc4fe8709059e136a031c00305220a3425b84bb078a0f1c02f812b00c6057c26981050bfa14ea0b8c003026214c40388b330c3a155c14d8a8702560d12046c0370b3600ec36f801d1e0e000c36c81b900e204c479b85570536279c38781170636) (ReplayFast.packedGroup 6 0x264451c8401138d07be4f58203134106ae001813b0a5a144c292852909ca06ac0f789eb040718f44fa41ef8006139429485250a2614b40d581cd02d6169c0f783db0096228c55c41ef85b6375c47781b082d705ac50341cd940618f451541b185b6375c05f85a70992012c451878d19d60d1c0698d3903a2095c18c41ab934226ac4d1897f134e169c03f89ad133a0f4c16d862311c1069e4f5864313f104ee0f1813b0e723bf209dc1e302763bf20ccca071356190c524413b83c604ec50389ab02d718f4522413b800602540f1810d0c621bbc17887c10e42031c39d83c7057e01c430a84b71ef20a6c2ad80d312fa0c6c0ab8b970276417405f87c31fbe116c2dc41578fb61fb444a8303201e197c37c413b80aa2e5c09d815702cb26044de89bb190626720abc2ad1cbe3d7209dd0430556271a086c1a3000502560028a6914ae025409189b50c7a078c50840d1878a113c22381ef197902560028a6914ae000c27285290a4a144c2968a11065e18f431a89b514ca1cec04a87211585025651982e30e4229b477d862314bd024e30c8fac81071ce439085d480c714a40f140058db2066c04a8a11000a18e452b4005800601c40024037983a12a2002c19b0db2001452680931332020c4e780951422034401b8063136a043452b412188ba11541fc40638db2000c0db82e713fa2f842ad84bb078e3de44f3829b06920c6c031410d83361b6404a8a11000a29342838083139e024c4cc82cb0dce221c5be887d151e221455487d716261b7c0ea8035038a2a7c5d082f91c86140c15681e102da33f410d838f036100de068819b0db200dc0028a4d0126266404189cf012a284428382cb0dce21f426187bd146622243b2888717862df454788851552166c2a08a57021a26d40e28e3517c60ab2086c0411332293450881b705ce27f420a81cf0042192c1f7862b037607e41328829074103460cd86d90126266404189cf012a0a640d781b70a0626d40e28a56819f1e241e140938db2066c04189cf000602e404982bf059205ac14c409383361b6404a8a11000a293428386e710fa130c01b853f019e024c7e340cf800602e46d485151d7e0f1c329859505da055c02190730219024e00186d90a7e166c263851520e61372041c19b0db200dc04a8005010627f414f8a11149a141c4788003094a18644da82cf0dce221443e888711122c4c3eb84c316fa2f0c3b28121027612fc0b18999082a00d41c880fd0142024c0688cdf07f611741f7842f0b361664067819304721e143c483c307e6332410f40d1800612941de83b7002e12ec3fc855b0f163b1c068416381720b6428a86528277284452685070a7e131c7e3412183361b6404a8a11000a29342838037010627f400186df0c3226d416786e7110e2f0c5be887d09862bec29f84a51e0e2b441d2824b165a1c141a3846107e61e1406782d918ea3f1a067ca4d1332105401a819303c9020e36f86d914222934283853f00060e3c16a8c3f02520f1c00982631bba0a6419481af13ce12ec2ad80830e523c1c56880cf133242e4281887d03762bec15a83471659033e5088a5719ea000c0728eb914663f1c552860108b620ac35481650f4a33840cc40838dbe1b6400182d5187e04a400983c70976156c6ee832913ce0a640d78263136a0a7c5088a4d0a0e14fc532856b02763c1c568808316920b4c42388451092210c4cc804b0f4a2d8457d8eb90a8e31542d58d811466048406788ae82771d4c6f981bb0a0642d44cc41298d663c42053c381025100162f3819b0db2025450886df006e000c00281b7014e0f1c03a89fd03662664020850d05a21b9c43f887d0f462bec547813b02ea28cc2c487f50026098c14d8f79045a273c18d89e71b7e0d2457481bb060a02fc0fc8543164a192c7e58f068277066c36c800300ea27f44cc8071036e098c7bc89cf15d6279a053c19b0db200140db85e7012a28440018a5700e20a640d98263044a0afc4cc89cf0192054a014c1b70006192c009861d0052014c25d4005800a004c00184bb0047180c25c401380e2000a002c00300e2001405386df03361b6400183c7077a1adc04a8043136a179c50888f1006e058c4cc9093006a0b4c442887d110e222458987d709862df43b2883d19be10bc22a8491103a207c410878700263de47b089e713fa04ec10983c10046064452b8f0701f6100c197413b91e2000c0f8805f146604ec469805107e60d2c10f40138db2000c1e389b5142212940d781b90a0630e40f8805f012208f4519813b002641d41f941638006149c0b181b91d25058e36c89b500060e5c7bc829b1ec2273c73b89e7063627f45d7834910fa2224547876515d236941cd40a783361b6400183c7136a179c04a8a1109ca1b9428689991bc2061405c82d905d239044e789fd03723de414d8a5713ce0c6c4aa8fe1069222b43e68b9708ba099c3d187ed060a029c1cd40058db2066c4da80951422000c53280050356058c1e381a709ca14344cc818501720e5c1748f790536273c4fe89e7063609cc467866114bd069e0cd86d90006058c1e383bd012a28444da8a65000a06ac230803700e21b6400182991ef23d8414d82bf13ce27f418d8baf040609cc442888916261f5c3b28d6b18ee273c1a5839707fe26643da803519be07343128b6282c7066c36c80951422))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c098819b14d2310c5258029139a2954029806914c601c414d8f611ef20c6c4fd812713c901a60028a4b14d21adc00982991ec20afc03440538c1a0132014c0050262066c011802900a606740018397132e29a46218a4b147e29541e283c7141e23ec78889fb032e180451880711fca186425b829b1ef202640a7813900ee12c46bc40538c2a0136001802307e900a601180290c2a0672014c023000613840028a0f000a000c1cb89970046066c038829914ba098c6ac82d5136628c410f89fa8047066c002813100060134014805300b201c4011405980060e5c4cb8f8b0ab628fc5258595089e187403882990dc2098c14d82d509ca27ec796819700b2050c51885d9048d0166272853b1fca026408b830b057a074403d83e32116166c74f4053805201340cd8005000606e40db8e4100a6004c25c805905b2101a02cc4e5141e292c0db89b303720a7c2ad8a55132e14ec309860f1fca02646eb815105aa017c4fd84470a02298c3a2805907c6029c8458e0f057a1c446e2405980f61aac0b94053800601c400181b91c8200140db804d0286176451883e9149626cc014855b033629a40988a3f14aa23b404a84b909ca14ac0828997007e014c0df81c300b222bc415804b1122211c0c985ef0be210bc0cb818d13f60fcc6ee881d07260c6c24786790df101660028a55012a04140988a3f11da030c20f8a5c80a7001400184b90a56265c27281af026228fc04a8053017e091404c85f1022e03ac074854703be1eec41d4053800a04c451f8a55012a22bc6a9804b0796211c2f7847d0c1e1042014c04d033600140988a3f14aa000c4e68029141e014c4d981c500b206e47208143149628c400984b90a56265c163828480b3000c03880050006156c53484b90536047452e84e50a2214ac291831b0c9228c44cb85d914c622dc33686f880a7000c0de81b700a61a6a014c005139a01340988a3f14aa000c02c83d3019626cc11e899717ba20bc55480050052298c7038a5c81970f4c0018e251c6a265c42c80b90eee39cc11b8a4a80b300144e68a3100b2032c026800500063ae44cb89b314aa23b452e8037035e000c0388d8c806f00d40e282c7012a25640ef80c501821ee43db8ac7151e38d45d080370cc206b42b440cb800606dc173807105310166002804d000628c475c89970ab6066c5348a5513f601642c2844f1496297406581b70c3a192c5318b4f10ea21b2065c005139a265c4fd82c30006066c5348a55012a26cc17c81c5006a01c414c8297035e0c6c0ef87b90f6e224456386f90cb62e8202cc00514ba00144fd804d00063ae44cb89cd020626cc17c822f006a001452a81c50586156c0cd8a69026228fc47680950006292c2ca8059017605440ae8299210206bc4f28959064203040654103833604c40db8103009a000c117c50f034501362ad8005033629a40988a55012a000c1e283c7095a12cc0a38a0f057e18547c58f791ec20a6c02f859513ca27ec117860d14ba09bc4e68171146234b405f907315d2265c02082f90fa207e455481bb152a0132137c00514ba283c0cd82d904c6265c4d9821f0bba28c210fc00514d204c451f8a55012a0f4c27b86710512298c3938f0682e30f4c00183490efa3f844cb823d136504c60cd8003026239d42b9857b003a06e40098f610e8904c6002801d14d6000c52a84190aae154408b859b026227945998fbb0976297430a8c0505362a1c450831b02e227ea098c1310aa1033e10f80cf03c9099e1768eba81bf037c001425580c6000a0bbc177145d093624588b3160d092e1ec8a49140e338c4c789f3135600d43ac4247848a17c211fc5390a8d02560cd8094834f1bec14a413b834e2682083c1070971025600180950c3204ec00289b3047e001409d89b30006078c295803f00e2001409d80030c62078c29589970a46292c28885d9146213941e280950976156c08e81b91cea28fc52a863714ba298c12285f10bde065c23e89fb08220b5439483cb0c463c1a122c847108a012c3d284c90f26151a08ec003078a12ec65e8053053502560018095047a173408e423d81720bb472a411d800a04ec507823d13650256002813b139a265c04a89b3023a08fe507823d8c7a295211dc4d50131047616380050006078c288852309ca28c42ec80c9168e20cc5f482ad038a295204ac003036e02540f18523037a01c46fb87671cd239d4081cf8b0b29025609d8005132e0104002813b141e02543188a550c6a00144e68a0f14aa047415f82e713f6000c0db8a63030e004c7bc89e506921df45188069149601342ad8d58809b001408e82e713f6000c0db8a63030e004c7bc89e5064227341a482bf11da040c241839b04ca06440fc81bb05521f3444887a311ee0c0c29e806d0cbe0132081c9e505ce27ec15f89cd00061fb45cb810315d228c405f850f1a5901a600289fb0006298c0c380131ef2279419089cd0692179c0cb8509047638743f687eb0fe22e5c44887a31786227457488f7060617c40e580c50a7a085c32f845f00d234820c3c3c7030d08ee4fd8c430dee00747838e8f0fe6297209dc003027608e63bd822d91f218647df41ab8ef60bcc5c5804120f23eb209dc003027614a40d5873b1df906ae001813b0a5206ac06387211df9089610d86430816280a10dc995145e28f420089ca8407) (ReplayFast.packedGroup 6 0x3620b8c3d3051105760cb82cd07223a8c07e401b80360aca086c66d049904164de89871406281c5b789ea8207295c5228991135a3ca44fa40eb81d60f6c2778986812b204c3e1402385b6004e0dc8dd4800b169c22d8bc5016900060828023008200040098095000a26044e389bd1f5a040c39c873b138a0f644dd81970e42000c39c873b13762714063815d1382144c08683c70c2a01c43cc89c91ef20c6c4be87f282bb38dc34e89c88207000c0008005020a008c02080130336273c7d6899d137a271c4c084191396040c063815d138213dc5bb8b87031227142cd81e9138505760008005138e272c0098003020a26040cd89cf004626f40208fad133a040c0638693012a27247ca81571dba2d04141415790e621bc5c98afb0485040e00e8723138627142b080e98e160eba046c5c51661001600982db000618646eb8fb7000a185414c4005820a000c009802303fa375c4778fb7017e0f94074852509ca066c04a8005083212ec2ad903303e643740ae8e7500be111c08180c7188a055c0b9808d02e2295a0b9ccaf1452317c5224171800a008c0018013020a07f40748dd7017e3edc25d855b21ba39d420c819b07ca23bc81981f302ba017c2238103018e055c18d84e5012a02345288a2b147222bc21e882b0cb62fe20abc4e50006280c1ba843d0bc902366eb88ef017e000c29284e502ae0232081c7250206396c15a816d8632095c5b8408d801e000c29284e5018e31143f385cb0119055e39d8721018e31140ab846f16da24720abc3d30362188c4fb40e980061b84377402384aa004a008c3c50826105c23583e68003000414f81050336004c12a804105fa004c008819b01d2000414f810500823eb44bf89ad07b226844d189b10046269c3c8877d108e0d54063801d0e4626a419289aa80470004008829f002604140208fad1362268c07489a107b226b44bf80950006144c01189ab0e46031c1aa89af20a238c445183cb172e137c05f8e5e8047106424581970a12055c43680230bea156c57a89a882af21245b08b4f135d04c63e580a118521f0a074c01305d6000c39e801100020a7c0828b8b00823eb44d580e9024f144c090c6e1167503a64d889a3135a269c5bb80378e4a031a008c0130e760004082819b0026004400bc0030e720954020809312fe26d44d689a1134e26ac4d1807f032e13cc0638617003a26a2008c0130006000408287390c8e1c8459d80c7057e000c14f813512fe26b44d089ab0f320d540cb89af06361fca000c29f020a066c009800303aa0044000873b04aa38a4289810d0c2a01c41c687988003004c0078011020a075414f80950006005c5d088590eee00044fc873d05d6095452486590a261c9417f81c7018d000604a8013001e005c5d0885b17d2071400881050336000c000899913fa0b1c15680bf019228cc55e859b0e4a3c32000c0950026003c00b8ba1172621cc0088105000226144c9873d04aa3032000c095001e2e845c9887319e2216c5f481c5000a0b1c54f82ad000205b407489f70cda40243628269085e11541f987ad103a00dc1c940e9838a02540078ba110b62fa416382ad019202fc42c8bc3000603a4379866d145a1cf455e8255148e166c6468a0a81d302540078ba110b62fa41638a9f038a0ab40b6800500022e4c4398cf10d8a1b1c217845504d20fcc3d6881d072600dc39e8255102900de22a842f038a02545d0885b17d20b1c15680c9000a000405f87bb10b22f0c429885f0006199408e803703be03bc074848d024209542cd8abd140504862b785f0823b06a400a40178026003c00881050336025400184a514ae27d45288a53132219b439e8255148a282424580350a122c1c439880900960fe41fd81210772005c3fc87fd102232243de8d94802304140cd8013012a0474007801114ae294452989910cda2d04437887915f62f0c0938783018d049e529801d0e4628e412a8a4508c62822008c09503360474009800f020a0a7c4868003038a2e8442c885b0eee2fa454f82ad16ba0d4c1a880bf018e1c8c12a80110f861962008cba1172621cc42d87bb038a0a7c486827316c62d0422686cb0866088422a8011024e15ac5084127972621cc42d8765201234fc4c9411d8026066c082829f03aa0e3c48680030e72095408e851301061c8408680c7078e18543e180710f320d547bc80bf0f960c6c06982ab0ab62e5c0ab411d8026041414f8739121a1c840638355023a2d745bd8b97053a228c3c6846f1455047614f81c51cc6264403f8a2a820b08c40094103814e1c4c38a847a81d713cc1ed40cb87ba21a433e40c386e614a42eb408d887e28342848ef280d33fb451440538ca2069a026c6511a061344591829480530c7c08d8cdb0735008e245839c8027001452a8003004600a44e6804d00a6283c8068997002626cc7128a3100e23562009c005004600a44e6804d00a6283c52a8003036e004c25d82991ab20f1c15f82e714623de44fd817113c9014e2708002809b00140118003009a0234507404d800a00a44e6804d036e26cc52a8023038a014c4cb81af11da00dc52e4053812a00140018ccf1bc2283c27285151462176405a404d800a00a44e6802314aa000c02683c5078e283c02980b905323d847bc82bf13f627940b88cff1461014e00289970006013400283c5141e)) (q (ReplayFast.packedGroup 6 0x2082032c52917fd011e032808314ae0cbc0838131008e29b450880b31f561ce45ed8a648167295c0838083146601940238a6d0166005439c8a65206e0dfa059c68b1f2602cc2a6415b80962d5a083c131010628cc0328a11008e29b45268efb09de041c5618a57065e297c79b862307920b8c45189b50c7a347a083c10702b6273c107800282b7011c09889fd14da0d540238a4d010628cc0328a1114da116c52b4131810601940238a570e7a1cec1d38a64820f020c03280470c8e3bd2041c1070c8e0c24083873b1332041c323873913fa105404181310b7a056a098c1070c8e01945088131136a295c31e85bd020e1ce4526804715a204c44da82cd00ca284401a8509144615945d3884709d20b6c58c4131820e191c490873b01060b8c3ab40838e72011c041851318d9041e00181070e7a29940328a11020e011c5368a4d14ae04c46a289990c1a37242ad85cb15a2166c0bb41318ec6041e0238747008e041c32781fd0659041e532851916760194508804714da0b6c52f8a57012a10b431a85f9046638c2032c047020e147409880650e8e000c1e284b91d663edc55e4065820e19345d582db020e011c28e8131010601940014107877637948758047020e04c639e873b0561041e0238a6d158614bc39c86cd0456125a023c01d0e4604c410f822103fe07b43928047000633e429a83c5020e0042110c55b19ce159210fc1310a3a078a0ffc1ed026207fc16d8baa83ff04c46fd81ed000614a4743803f002107ee1318dd683db193409841e990e2217c000893882631c840984157806a0e42098c23102ae26d439189990e4a27f420a82cd0e462934508850914ca190c2b5801d002a295c280876d0ab6159451981311b921e6c1de8ff882af000c00e883f14661c8c2638a4d1422193c0ab89990a121c947e3804b108e1c8c526801d002a1c841928a6483a7063438b41678006005c0b38c45035b0bac0388f9f05320cec30a909e83330ca40388f9e82ef00243078c3282cf1c9400bc017188a1c840b381771491059e00b801502ce15842a08363002e311439081ad03d2003c0e9866d0cc6095442f819910e22d020b3c1d30cda0d8c0d681e904e6005c6228721001e000c000866310c6217c12a8d45112e21c437c900902ce08940cc416786360c84069837b1596400c598401782ce1bc400e87470caa1a2c0ab81d503da005c114416782ce034c0f68229003a0d8c063834f0de207a4160868b1df235140e288fd16f62e5c3f6869d201d07b60e9835d03d20d8c00e80c702ce034c1a7868b1df21a7456e88a317260b6c5c58ffd0c7a09fc7188d0d1d8a235451480910b5a15a20b3c59b0d1603740f6816703f6187c1bb41fb8b361bc400e87470d16059c0f686cf041e42c4477855908ea388a0b3c68b03da1bc400e874701ba059c0fd86e90dd6183425c8dd7095642ba0fdc1ed05b61a2c377859b026615542ac8d7f088212bc20641678d1603742cd865505c6055c7438377008207ec47782b706160c3c0b341fb8ab235fc23484a283db1a2c06e8d4501c201c42c541e99356071c4d341e180022b4a0e9ca47145a071e2d3859d018e007400a417f806a13140bf815c837f394c47b41b1948a29244d587cf1ec5069e2078b07134505fe3c783fe81031b7c53788d7010229ca0bdce7b1c39025604a87ca82af0bdc2e140fb8a2637244828594802b0054001402598aa2f4c68b4015802a27c439e8a370e761cc4392817f148200942398a390c9e26a43188a05018e28ec0ab81a6804b00544f887310e761c9439e817f146e00942898472804b00544f882eb0ddd005600a8255140900561f480031a8a01040498015018e1c8451e8a390e4628dc0018d45131a26a407d86eb004a42744e14025859a00d41398635038a00940f040fb800635144c689a9006a00540638721147a28e431a8723146e1c6452080fb138638940e28a271cc21ea406940fb89d206bc012809680931a346c14015846206b44d48049148223644c682cd01f61ce451e8273147218dc34980150b1a1c1c382817b162604943f788731a7e350c3658cf10cee0f04276417b931a06b44d4838f007e03ec0bd8a05006a1ce451e8a390d2600543838347059a06c431b849f16c505ee001864d0a520f140f64015871e01240d689a9131a0b3407d8739147a06c451c86930c6e09cc52088d911462294454812517262d843b28d0d1a8633c469f867707ba1ecc39c8a3d002a0b6c04b817b140906c64e18969086d03ee001898d14720e3c02487030e8e191c51b8197035a26a41668a4101f6270c4b48471144e144c0d689a9038a0b340d88b9717260abc05f84df14760f2c5c141b191462b7451d40fb947226a438186df05b61f0459d8dd709ca17945138c45017e00d41e980fb0ec21e520d6c2390005027e0db864f05de07ec0ff82511b422c2c0e94049871e1cbc51b8031013e06b4513878d11462e4c0d8864f05de06dc02490ed15ed012651d8a270dbe01245028e07147106c61c78031013e1cbc51b81ad144e1e34454876501a61b7c02489a91cfa26348758a0503620c9a0d6c03101a61cbc39686df009204044d481ad140a003c1938a3683631cb400741ad800606a61a08ce6834f28ec51b8a3d001e190c3368b06833b122c7648bf0831b01ec03b858082e71a4c2d8416982d2) (q (ReplayFast.packedGroup 6 0x2ba407e80c512ce0e7c0dd80c10066099411a81f90ca228e450281c90ad22f02024c015147e1b6c0af804d142d003600c89f1002a28fc16881a9146e142c32086e711121d944438bc3110a2d8400c89f1035228dc0cb8015147e142c46c8e9b18e60d1c00685f5009235020aac3350d0e000a07bc1a9146e005451f85070102340c50240db891233da00cca3b04a6055400a8a3f046e00640d48a3701ee270c513833f01b6005451f86db0452059207bc015147e06a400c8081144e28dc0758a4102fa276c07b8c470f3a228c0258b73168e1b6c373898d142e0b24134417d81d6290400a8a3f035200640408a27146e1cd45fd871f147a26a45218cb105923ec206dc87d15f632c466e40198486094c0d48a37147a006411c833f02fa055406d888510fa2aa457d8c9b13b62fec4d48f2f1471055611c80f78e3e290a06dc015147e1b6c3738a1705960d0475f898c8033270c07b81bb03460f2c00c8a3903ba18ac563887d002a28fc36d8229142e2634640847706e100660d183cb1386005451f8a3d003228e43198bc11552221436d8229142e263475f8eb9089601d200cc015147e03dc4e1823703520dac19f81b9050e006416a85a9164e0ecc06d8154834728e44e180f70376094c1338a3d04de2634114888515522c0c0d1426f802a28fc3f1824c84cf005451f8a951552221436d8229142e1f8c4c64253802a28fc51c81dd0c6628f20eec015147e28e431d81dc81ef270c07b8a3d04871cd411c40f79be6290c07b83471792263435b8235050608a60d48a37002a28fc28580eb0dce2904169826f06d503de16a82b4818b062c06280f68353005451f86db142e06a41218266835308a40d489f08487090c1298a390d26057c442887d15f61c1455482850e0d057e5028015147e18fc36c86e702be2902142c24314721a4c1428015147e094c502822913e20d641ab85e716c23504240827f0acd0a1650b8285138618644d442918a1e1fd2144c52705b20612142c015147e1b641298a05002a28fc121863f045227c41aa82c5142e29041f6898d0eba0a0e43e8afb1b4628ea137c1b7135109a611e89a884a7005451f86d904a5099e5218015147e1c7411b4253800634a4270424d8db6285a123d003063109160008b6a848728f4399823981d6290211bc6d9148108d651e8015147e18cc51c4233802a28fc31d8a38845303ac39b8a4083bb009c4d441b381723a4c19d82668353005451f82cf05a226a40d9898c83471ca4521418988121d2a0bec015147e13f42858165942e3c244c640eb802a1b6451f40e994b2007451c40ab846202ac0758063137a26040b289c109ee271c1e9899d0c7a00d407489cb0e721cec4e2822913760f640cb876110861e5440285f102fa0b9466f40e9846203ac0748063137a26040b289c109ee27444e3818916ee00544e2807115dd059607585130dc203ac11880ab01d2018c0d187c3017e025411a83c716760afc4e889c7133a260417589bb02ca06e414d8f79063626e44be89c91bb21fcc4e5819703b905964dd855b046202ac07580e900c626f44e889811c8239d44e28841032e14240b28cd50be1068e28981a281d303ac11880ab007e1c8c07489bd0c9a14a41e28721094103a60d48721015626744e389cf0e46271400e89c30ac208c44c080e9139506a607589c7046202ac4ce89810de21cb407c89cb138a06a44de8233003a270c3b689c106820252119c6f101f227141188981137a142439689cb13a203ac4e38233012a27041148b8684671bc407c89c50e5a272c4e880eb138e08c44c0855b0afa21042e540eb937e1b744e7872d0462260407c89c509fe1a2c3ef89c301d60e3c0cb803104a608ca075c9bf0dba03ac4e742338e322742075c731137502ae05580eb138a0676292812281d702ac4e380eb033a0bcc39d823300ca272c4e089bd19ca15845bb82370029067605588f90462260411c89c109e6179c11489bb032e271c4de82430e5a06744e54243847227044e389bd0462010407589cf0ac2005400e89d116ee272c32a8fa8847303ac2ad80ab046208e404a40eb826a03aa11cc8f9015503ae118898101d626ec0cb85e7015608a44e084f30be2211c02588f907b503ae2f380ab04622604179873b046601944e58229138226f40758bcf191908de00e89d084670bcc28f80ab846626f44df868b13861b7407c87df046e26ec32789c5046226040cb84ff139e1cb458680310a3a1c641298229015508ce4df86dd139e1c641194237937e1b74672423393a226fc36e89cf0e5a272c07c89c5138e1a2c3ef884118d108be00085448397072c1a882a8844312142f5856d0735083652290eb1a8a1a2c5048a1b147213ec36e855d0b42295c018872d13be083452941d7913e27d46a289910e321c8c522801d1472295c2b08723148a295c36e8a1b0442139428481d7141108863918a45032e294c36e8a1b044217c4436859b02ce28242898abd1f6e33ca110ca53108a217c528800f0cda087e0008662836b19241e28523093607d420b81b5007d007e4438bc310fa2bec00f41ff8dba27b44f985290a2627ac0b3896113dd07f62b9854d1f2507b601f8dd11ca906c639289ea8263291452489ab0c6e291c007866d0361041e67589f281f31cbc02340ed85562b5c07c40b381da2082041c48d00a2) (ReplayFast.packedGroup 6 0x1c840078723003a003414f801701a6011c06e807d148e23744d58a4901c2156c3bd809481c319b431a8321069206fc47b8487112a225c4478b9316c22b9c1b38bc104e20c141e6853880fb011c2b0807c81bb04044d0407d808e003c00b80d300fa0a7c09a407d935e3bf44d8848b00f9034650187210e4628a4516801d002e034c0078a2f0c6a122c39289ef0e32011c55b807d8cda06fa034c72500d2166c0e281d50e460a7c00b80d300fa1c6469b804707961c840078efd0c5a216c5c98be910e6435c0c1905d169e434a03ec1d5053e005c06989ef02ce0d2416080470e5a1a22034c0fb03aa1c8c14f8069145201f4071898e80fb1c8c0b581c503aa005c069829f01ca01f41c78721049501f639182c702d627cc03e873b001d01a600b80d300d203740bd80d10c7a06c206ec0dd003a0034390843f0046214c79783de81bb005c069832118961c8421f40d1858e01f4390800e80fb0714314885b17d20ab405f87c280d30074006856103aa005c069829f145a280c0e680e3131605ec28480690d1e0432034ce7f13dd00c64f7836313ee27d44fc89851c1627aa00bc069006203e436e80d113da01f46a2801680fb00c407c86dd00d203440ce89ec802f01a40688985006203e436e89ed0a4a27d403e89ef002e02ac4d08e25045627aa068c73d006300c439d807d00621cb402381670dba01a400b80ab13de27d44f680d1003a0e0c0638d4513d60ae44c288a300961af2068c031001a1cb4023806913e627d44fb8721018e031634e813c806301a403e8017018a27e41b189f713ea27cc01880470dba19b44f686d511f20e0c791809d001903163988c33036e000c03e804702ce1c9406380d105d640fc5c5800f00fa005c05582ff0189034602386dd0e4a031c1dd819901ed03162d285911dfa135a04ec02310a50236062804680d31b7c03480150e421b7c0348015003a1c8c0018719002e02343bd8fbf0c9e14a46738b8b078a0344484408d8dbe01a400a801d001a0e3c39180030e32011c03e8017026208c409d803f002314a4326801080ff1b7407d4069811a000c031838f002e02ac1aa81d31146000c6a28b9300fa01047d6807f001e3bf404e806920e2059c09184ef031d01fe00b838f0156000c6a280411f5a01f439c8071024603741c7801701560d540e988a31726000c39c8ecd1a8a01f4006807f040628aa03fcb930e72005c7668d4500961c0c03e80ab01c239cc237807e8247086450340e19726012c31e81551d9902760fe852517262e5c00b80ab06aa01f46a28123045616442dd809c80ff0e3c00b807d0156351403881ed1f5a018c838806900fe0c8c159899081bb0374070858a83a7005c03e905115721ce40b341a9841a26420d1c1cd134d063e02583da82fb0984001401f8852011c2b286dd003e286a0b2d08d00bd057e45081578f4a08ba09ec5a10046316209dc561001e005c05581670276086c0ab866d027a28b20abc21b004620ac4388155044a069a09dc13b13d627dc4fc89850a1204320aac97f0f7a269a0a6c16716a228a2096c5ef0be2122c09640fb8e32011a07bca0114322fec4d28a1f0c862874345800d031e03ae3988046818b1c6400a401785b6000c00b80c51bae0bfc7db80eb095a1532075c017000604cc25d857b081a39d2062c017022600740018e8705c603141b4864f041e1bbc02085250e8e03ac3fb8e7481d7000c00b80dd06ee04cc6af40c585c60aec15b80c1a0062dc200bc01706f61c8c0608fe520060c646a38b71175a074a060c01706f62cc200bc017011b00c40234017862a005a011c7a50ac208ba00bc6f100461d1c3788023018e00340018647018202345238a07148a1f042728513002e28a446f8c048183191c1e28b8b0a523a240088ca5093203ea046c0030c32000c32385bd011902c62848156811b031c00685a10ac2000c323820f00460b6c3e084e51bae02fc03888ef052e0ccc6e980f1078e12ec22380b10e0a1c2434683470dae02341278b708163228c453804b178622bc48e40238006008c72080b080470174011401f93da269450f8a19140214044c4401981a6279200ac0c714d5003600689db02aa08e2006c015147e00644f8800d058a0b3c16889c3135209ec4c6400d81d6290400a8a3f035228dc00684fd0a0e142c50b8a05131a0d04667400d800603040758a41003227c400a8a3f035228dc006834f0e06236406286e7068221f44438889003e2bec5e18765176233ac5af8c451a063afc502898d032e00841cf822104821302060c0eb148200644f88015147e06a451b800d069e1c0c2ad80030db603dc06286e710fa221c4448afb16fa1d943028bb119d631142f48ebf07360e7c4c6831d063e090423287850f8e03040f240c5800608cc25e89a88183340c51d8a051b464262006c015147e003411b404d80e2185481e403b8a2233ca006c15513b600346a5803b000501261e383f48067053485a82d903f50036521871b147a005451f801913e200344c6853313520b3c32080330db61b9c50b834101ed00ce521800d131a14cc4d4801913e221f4547803305ea270a019c015147e1784126400d8e3628f400a8a3f035228dc00c89f111b2142c1688197001a26a40db829b1fe202844e18a3b04ee0d245138049110a21f4443888915522a3c5be8765113a)))) (q (q (ReplayFast.packedGroup 6 0x10fc50689b100fa065c01a85090c0228bc00485130fda01546f7865280570084023801f0ac2095477e800f00ce023401880090fde1fc45b08bc3034e19b401540318062280c4d3870b131502360108047003e158412a84bf038e02344b0808f89e6261a034c047003e0074006856100ce005c06980ab00d212fc0e3810512c20e12010c6af0e5a003c08982550e5a1c64010406180ce059c030408d803e15840338167011e28344c389eb134604b4682808c811f007c2b089610c2e27e40cb843e80ff011c00f800d018e005c069806702ce040c03c807f09ca2faa03fc8a90eca229c5e188a30096158448e8e73015e261c66889ea80c3031c00b897d07b2018203cc0c7002e019c15f82ef05b602544be816700c336dc03c4021818e007c00685a106f2019c00b80d30e0a229c5e180210aba0ea409681c08043287c4f68a01064e269200fc01701a6018416d80ab00ce00844d589f300fe292436f801f002a29140508c4a803f018416d80ab00ce00844d589f300fe292400f82cd148a3c540ed407f80420254033872d008e059c03f88a30e42019c00b80d3020e031a03fc0671452005c030801f01ca2e5c16d8aba80c301fc063806700c228a400b80d313e60d3c00f802113560b3446e8a45011e292464b8f2504e618dc45188a511522e4c5b087651a861b2c1cc839f0d3201b421c83210316032c7558114811f019c522807f018e018451489f3002e034c3968647008e1bbc36e816709ca286467582a71146056c503406180ce00844d5801f186a281c01a807f018e27cc166801701a602540b58a49192e2ec425388a3035e0494274806080ff01fc0478719008e019c3908a49167600844d589f3186a2914503884d10e619bc523408f80ce28a403f80211356007c4f98a451716281c0b5803509ee38941e980ab0e42292404781bb159a02fc03884cb053220bc0d78b13012d023e16687a116c501fe033807f14310086080801f01ca019c010872d008e1b741168a188043019c010808f01f61b7430c8a18811f019c3a3808f02260032047c0c700ce00841718a49148a28a400f8453140e195c57b81b721d900860338a29003e039400b88c315762e5c45180211e4a031a010c01f01ca005c0338a2915761f4c3bb80ab01f61b740a68a1911f2281a00fc067011e28a400f898f004241ec503872d087e27cc00b80d3148a1c6431a83d3018e0d3c7188a46811f0404010c003003e019c061898e803f011c033898f0dba351450c400985b6025477e801701a600244d889f900fa10fc50681970a1200d405280c7069e342418d8b0b035e372c451905080130b6c021806702f2008404a8009011e0074006871905f6011c00f81ff0241023e4f58021012a019c063808f0d5e1d1a047c9ed0d160514006400985b6010c03381790042005c069808f134625fc2458509032e029406386931762229c5e185f50b360eb40fb800916750296021806702f20b6c04a801d0e32049c00f408f85b6010c03381790042025400b80d30dbe02344c3808f002a007438c801f213a2cea050c32101f5023e3498326811b09cc00b80d30dbe39f4463834f06420232010c0950086019c00b80d313ea29144d68a531412122c13980a1014a05e40478991108e21cc1668e7d032e142401088c7098a0a8c1a6834f12a2253409b814901d2167c64240a58fda023e0928055014228244d68067148a27d404a804302f20b6c4c8808f059a065c2848035157d028604a86df0142075c00a40a1935a27d405582c1002e034c798809514a609cc0338a450142343c0d440a1802e1fa42908afb0d162504006409580ce005c069872d008e1b74323809513ea291450d8b3b0e420afc06380a10156148470e8d451321028636e85bd1435025632380030a261f040338095014226ac00b80d300061c84063834f0c8e2cec15f80ab1cc60a4c5bd409580061c84063864716760afc00b89a105b602ac4be81c5012a27da050c0030c8e2cec178801701a61cb402380030e42031c1a783210c8e2cec15f80a112fe065c3f989ae81431cb40018647002e034c39080c7069e2cec15f806705b602ac0e28521201e025634e8b7a80cf000c39c806680f3005c06980ab1b72316c6518fde80cf067403c801701a61c8c06380d1069e19142928067012a10fc506807d006a13dc05080ab0f822c0477583950019028621f84f70e46031c292801701a603d4064875b014203b2033cd450e46031c25f801701a614944bf80dd0dde1f0415f80ab014a2e5c451806681bb1c8c0638b010b4902566a28723018e005c06980f906420d3c2928273012a1f04580800d116a22a43b28399059a261c0b98990812b351425f801701a603e41908723018e0d3c05583d91ad61fb45cb8db880f319142928095001a2c0403c87c1134e03745174095812a351400b80d30e46031c068834f01560f6407089b1001e335c5bd40e18a4a005c0698723018e02ac2c487f5042635141ec80f901a20c841a780dd134e22f44bf852107360e6400789af03160644135866d01b22b4a06ec01701a61c8c06380ab1a8a0f6407c80d1064235ac62585211455034600b8723018e351404a897d07b20f8203cc52516021bbc7c983c70eb6005c28c85bf00f10256292822680fb10fc16689b080d301a4068807d107e268a03ec7250e32) (q (ReplayFast.packedGroup 6 0x3d62ba800c81db15cc00640eb8c6a19b4347848b03d21b12074d0b900b1038e281805881c3160c02c40df8a46042206ec3350d0d02160428f4281b70dbc46040d3a0420162068c2150239032e7be8058818f42fc02c40c38aa6003200bd073002d00160028cc2818300142ec4045800a0112057c005103502ae0028504815300142b840a5800a15e2050c0051d1d027e0029090812f00145ba4095800a3c7a049c0051981023e00288fa811b001446b408b800a0be203fc005136501f60028a4a80f300144764077800a27ea035c0050e9101a60028a5c80cf00144e64065800a298a031c0050e810186002874480b300145344057800a1d2a023c005141d00f6002853a806f00145184025800a265a010c00514a900760028e83139a05844fd401186f6008415e80111a7a095c0e88021004900461bd8021057a004412b830d16e100461bd8021056e0b5c008837b0632008415e801d006e0604709809b0d4a16042fc85fb096e000a00ec37b06320af40c0801d006f01ec0e8401d800a0dec15b82bd1c261a941d58e5680230dec18c8021057a009401b81d1000a0044010814f01e21c9c1bd82b7057a007403d825f04a210ac146803d0da618346e984510db2016201ec6d70c3a111401e849d07fa137a01ec445080a127201bc72706f60af40e8825f031a1a92012c37b05ae0ada010c37b048e0dec060825b0d4a00843938046804300141bd80c104b6095c80183131722321c352874b0bf217ec2e482d900ee037a008c37b007a0af40b6800506f600f415e82b7006e1a942cd8a69022e004412b8a5706220eac04d80210e4e17ec2e486d1146601ac5088cf31db100860028a690d4226d41bd82bd14ae18ec03d81bb0b36063401283cb07c618ac01d88530f4a0082012c005149a27f41bd82b7057e29a426f84e50dce21fc3d280210fc626645f0804d15f1008600e800d0aca151a008c37b007a0adc01b86a5004a002c204846d00ae0c440a783ab002203c40104057806e1a942048025001611b41bd803d1846008201ec37b01820dec123820b007a400c840403d86f6091c12b8c87041600dc352828f007a011e7f2818c807b001453485fb167a3b6201bc37b006e400c5b8825b063100de1bd82bd056e097c16b81d0804b0dec0974021800a0adc15e81d105ba015c0f386d70e95005e0548098802300140c48716801f293420a83a280131d0c002c005002e0032002c005011a28ac004873d148a004403c8a53001e0194023856100d1005e002808d145601e4529800900061cf45228011003a1cc40638047011626b401e8a50801f000c00482eb002e003c59d87250042031a00bc0090e7a0014522400f80121cf403f40058012000c39e800f00ca011c00281670a261b82002c00300c601e4008807d00ca002439e8037000a011c03080350c7a005c0698a2f11aa28a4349848b0a12009201bc0370011001600486df00ce000c038801100c213dc03e803507a618f400480030e7a12fc03c81d500ca011c0b3808f16ee1d8440283f7077a0bac00b80d321ba12ec73a80f5000a02aa047c0090e7a01e464b84bf002201f431e81671771003e008807d0c7a01e400480030e7a0bac39287311676031c0238167011e003c64b8bb8801f0044047800900061cf4398804705d62cec0b387250dde1394063807d0c7a01e400b800f114600147e5400f8022023c03e863d00f2003c68f408f8012000c39e8731008e0bac59d81670e4a1bbc27280c700fa004403080350c7a01e400b80d3145e2354514869309160096382802511462294453880916c22f0c7218cf109d5018603c801100c2031c21f80090e7a08c44c78b77011a262a03ec00300fa35140018009011625fa046c063000501f603e800300c6000c00489a70117193c0d5407d80121cf41758011002e034c25f84f707a60184063807d068e0d6c05582b7017e132c02588a300ca011c0b380c700f2411a03ec01109ee12fc03c80090e7a01f45248b8700ff059c075407d88b60042034c02300d101e639d800880d321146be40118006095400840658e620022008c0111406018e289800905d60482010c0090b3616840bb800c8023002400880630e7a281a008c00900220b7c5c580090e620024392804700121cec50680211dfa268c50488cd018e1a4c58788a3114222945c987a516c224b468680db19e201940d6800c80cb071c00b80d30ac208fa010c619002300448758110802302ac0328021007e12fc00840218156019400b80d3038e002436f89a30042261c04580678e4a0052032c01701a6071c00482f300ca00844c380c900ce003400e80c706b620b43844067802e034c457804b114601843ce80c680c31c94004403182ae1faa015c5390a950086277808e8013000c6a28021005605f4004402b8012095402080670042223404985368043002412a8041013d007e00e800c801300243908021008e019c12a8009012a059c00f801701a6031c0308fa700f2040c4548765201e191c3e084e5005607bc0d1862307a6261c66889a280570954010804700120254063806700c2005c0b38fa711462e4c4548765201e034c081869d00fe07dc31481bb159a34e403884e911de0e240f985c11cb63cb4213855280130084033874703ae0084023801f003a00342b08255000601a416d802b13f2) (ReplayFast.packedGroup 6 0x66c4cc41078336288a081c19b14c903f60cd8a5681f3066c52640e7833629b206ec19b1421035e0cd8a32816f066c4da40a58336279a031c19b00c5028631e8170813304940ef4095821a07445e4400d801a04147018f988127001c665806881231124010408f81421c1a044c0f709b1020e08880830d9502162b18d7280f701a400381e080b7016c7f28bf501323dfc0834073800a078202cc0eb0e5601f202ac7f5016e07c2029c6370c6601fa017c0ed09c1007642f821e8017002c02986b080170f140de807109761d9c4a440078016001c00e811d00b2164c017871d002a0154688850f1c0a02147e7807b07c50156010873700ee01cc034858700ca00dc58280470c6a0acc1e98aa910f622941a790471b6600642cd8088809706dc16b8f54803b001c0058055003a012c0488093011e00ba049c5770216143c6ac85e309b206841f184950c11024600185c70216143c6ac83e31f9d012e00580070096023c0178093006e008408580470b3601a40028c0511462e4c13f8138811f002c39986dd00b1012e005800700aa007401080770e4e005400281d900fe012c00180370216011c1e9863d011d012e01b80211762228c5c9827f0096011a047c0190c4e2aa44528db30113040c0824051806e36cc5ca827e8097042c001401d801617e40018007001603b47a1810b003a0a2401b8047015e1c9c00a85af0e0a228c025874f004100760028092800f000c03480210cd6002c0338089011e1ccc02c86730cea01dc028804700f2035c00c832106920294325823d036e01c40128041003a02540488007037607e414081f10efa00da003c349113a1f343e887a315520c14181865d040a18bc1e883cd000d02960338349004201fc08980a50c7a07143e68aad0f463db206bc02100ee011c03380c500fe044c31e81c50e4e008403380150142001455640c58c9604da04ac3490392081c038830305321f6c15f8b971139024e3938014811f022403b8067001601a4335811d00ca016438e8587002a02846d188a3172e023c80d84b4811f161c2878527006e0094575896d003102260058055023a1cdc02c40558e7e002a028c00b0216047458280588017002c018c11d0053066c02c400b801601443948014801700840288015003e01f403b80030e3601642b0800b006e030403e8001045e20e40258e73008e1734012808d032e00c2005c051002a007c03e80030e3601642b0806900ee00840008017004a00a40cb808f003200440058071009a01ac25d84b91ba6111c22080310b361c5c1be830b047611ea018c54519da17c2014c001097e01f42b0807700f20094047803102760a7c30c807f0266011c07e80350b46167c014834b07fe0fcc3c785db02ba046c3cb87a50a9100a60cb86f500520e6c2ed87ed0f160152018c077004a065c2b0807900ce0d2400e8e1d0fda00c40148b970b46167c2ed81cb07e5005e28a8eb91bc2112c0848151002d01ae14b829b036e022a005c6ad0d561c4c097800a80a3000c034866b00d6014402c811d012600640028021004e01fc044806706b607148088b7b0c7a0b1c02385cd0049022601980890091024e0288059023a01ac03e80690042001404a8093006e0f244518b97207e2fec091802500fe03140248066818b071410840938042009c03f8093015704cc02340938c7a024c4298aa910be229456e8347000219a41008d8481272c0c5d081bb00ce0da4049409580420164062807c81273f9415e405180d619ac049827c805700ac450810e80571684000869d0f4a217c117854b19c219a421d811f040a085c103830100a20f04267802b0e1e130445383d708cd024e035806900fa03e42d0855b0e6a01940af8b3480d701a409380ab004201f403b813f114e2f0c45087a50f46228c0258b97004a016433580dd053e024c03580190b9a011c04a8701066e0f1c63d8131006d025602380f91ce600dc28a80d71a5901ae02c806b0ab608bc07c406b80ee0d3c02c870300fa01e43358701063601ac18283030d6e17341028217008e039c75f809481cf039c21c847f00a2050421240e7832a039c21d805081bb01dc03380dd003223f411e807e81bb037402c40ab824e0164381807d00d2039406e8341003202ac0358021027601dc1a781970fe62b7418f88a702862f0c4a641438d6e01e40a1822300a1050e03b834f00f21adc09d80511a12085c66c41278e06049a09fcadd180a0d54049413b81ca01dc00e82cd0273186403f408f81ca023c099808c80ab01540ae4137836e013430e413582060262099c3c5028503f631e8035059a065c2f88847108a213c02a8b930f4a1d9407e80b11d8a151c2a28951027e05a2098c3c915b62fc2096c0b9009a36a2093c6f100c10146028886b0cfd048e08080fb00be06e40388f7881130b5430c8c3f028e04a422390fd007b186401f82d500e242746ee8653011200f4208847907cd012616a8c3f009204a2055c4e501562d9c0474119862e09641044045840e0112003c007023104862ad8544823b01a43368064822f0d3408f8304822b1a7c576410b8b9a06d40fa86850215044e2a78067058201fa088c6c708721b2a086cbc904ba16a2084c53f0b29041e29f8138801b154400641058aaa0032081c133001904062bd800c81f715fc00640f98afa003207bc5bf0019))) (q (ReplayFast.packedGroup 6 0x1060018041047a017c00640418082003415f8753008703fc30c8e508083010c02080088087010c00140758c663a72021c075001a010c041c6d900ad01be2c284e0808701d400682bf0b9a010c037819f110101d600181d900de00340d9805f8db2017a00ec01d10a501be020806280db02dc164811080bf0444165810880af02dc16981088083003402080570db2016e08682c50221015e020800d03b2013e36c810d059e02da020c6d9001a010408482d3016e0b2c0ec811080831b64006804102220b2401380b680831cfc36c80870006076406e80f90a0e02542f08141067a000409c8049078e20ac04f87a5024100f605c8299037205d4095402b81ae031c27c85e10211003e17485270309003602086d901fa003406e803d0212003c08186330eba22145548130801b1b6401e804101ae0034007802b00060424395810d020603f431984f90dce22145548b610a46002c1e280b7007e057c0a788831a81010636c803d0212003c08180fd0c6600ac006804101ba1d744428aa90006172407e850f09b20f2c0a740418266000a01ec00f0db2040c07e863300560034395803d01ae173c06e84f50dce21f45478003047a0a240a3403d801a00ac0019073164900ae007800d0db200ac08480d300ae000c1c780fd020618cc3738887178621f42618a8f110a2aa45b0887f10be03e408f801f007a03740ad8085008204440c4815f022608745cd8f2f1b8609d2020c0fd1be606ec0af80e0807b03e400f804102221ef401e404181f2007c3a980bf12e200f609980d68057003c02b80030db203f400781030c6608f408285cd016e035c06580dd00661b9c7f18110801f00f436c802b021a003408980a501fa047c00f80f9008202dc31d805b0212055c06980e9110a21f4443888916262aa454784c316fa2f0c3b28ec511fa003c06e8035022a39cc058817f02de013c1a6855f0326033a007c0d302ae042407c86b707d2000c09980d70b3a234c5d480b3001d016e36c8041016e03e401580fd001a007c2e780dd0a0e2ebc43e8a8f0986051c73984e301ad010636c80f90056043407e800d01fe04240ab80d3036e192c02d80dd008218e43ae887d11122a3c3b281d902d60f54091405b8c96042408680a5003e016c088800302662b1406b405b836e18641318b5b05ae01bc0928159056e017c05382810d56124c06a403d8e4e0032015c729001b003436c80fd014a039c093802b02c2040c0a286331126228c45288a900062e4c5b98b610eca116431380db020618cc086811f016e05246a08c7704e6070c036845707d60c7c145808280571b64073800d024e029407e803d000600ac06e805b022201d405e80b680eb003436c80fd007a000c05280e7024e00ac06e805b0c7208f409f81092146209202dc6b70c32016c05b402b800603f408f810b01f204fc089802b03c1016e31d80e700b61d7404482890211016e31d8127021a0294442887d16261f5c5548afb070e05f40b98ceb163a22d40b1859b02d2136408483cb0a1a05ea01ec6d901fa0034001803d00b618e431d80dd016e042c09980ff02a9016e36c803d0222000c073800d024e029407e813f0226209415281e1114602dc3358b73047a06f402d403d80061b64073800d024e043405280fd0c3202dc31d813f02262ec471888a316e61b9c27281e301ba059c03a8088801b000c36c80fd007a040c319816101ce02940068111025e324c5bd88a3038a2dcc05b80db801608f402dc0dd0eba0422006c6d901ce003401e816101fa040c31980c30512042402d80d706fe13e47d8405b85aa016c87e40c381f2168438288a316e6036c373403d80061cfc36c8027016e003407380a501fa03e42d0803d02220b845cc8930807b1b64073800d01f2168407e8027016e18ec0c680cb007a1b9c5aa8138801b000c36c80fd0186040c31980e701ea00bc07680dd201a0424006875d110a2aa40bc40f58186018a06dc0cb020a034a061c6d9014a000c07e8027016e039c0248111017b0a940894089979a03e2025c2d5030603dc04481b704c6036c0258f1100de02f435a80f51c06030a01ec2d5187e04a41e380f10066126401e412b80e204ac25d8615150d03ce07989b0831b009c0c5400d8a1e03dc03a80ed0019062e16a90fc80930b5461f812902020122082c2e90a2a0612044c5171822022203ac50f01da041425b405b85ae01d4038805a820b03dc2f18f21020905ce1af817283133074609418381ee15da0c0c6db020d05f609388b501ad05ee21a803503860924316417981fa037406b813f034904d67f28071026905de07e8141180a044a0bac0fb0202017a0b9c5b50e1105b627881eb07e5005e0cd801682d7066c7e240d38336034a008c19b0021003e0cd800e82d3066c0ba40e9833603a20b3c19b065d05860cd86cc82bf066c36840e38336038a0aec19b039d056e0cd856a82af066c20a415583362b0a0a8c19b0859053e0cd909a81c3066c07040cb8336032a0a6c19b1e1905260cd8de6828f066c4aa40c78336031a0a2c19b2031050e0cd90928283066c77d413f83363cda09cc19b1f8d04de0cd8f6a8263066c7c4412f83363eba093c19b1f5504960cd8f2c8247066c6df411f833623c2004c19b0011044e0cd8a5e80c3066c03041118336273a086c19b13f9015e0cd80568213) (q (ReplayFast.packedGroup 6 0x1a408e800f00ce00040488076801300040028008801f000c003800d000201dc010861900fe014c139800f00d207a4049400f800a00340184001801a00840008069001e0044003800d002a004a008c005001a001c009806700d21a3c08e801100fe014c00e8ba0802b0164023400f80021cac003800d000a004c01082d500021d4c02180531be606ec00f807d001e030404e80a8801f3f943a94001800a0034003801300420054349800f008e18d40008067023a01a400c8bfb002e01fa00cc00d000e019c34980270031000600680070002003c0238021002a1a4c01185b1006d008e16a81d921f9000600680050026001c010800f008e18d400a8693023a01a4011807f0002005c0334001801a003c02380210052000401b40298316008e002800d000e004c010800f008e01a4075807d002a04743498bfb0032000401b802300ce009e1ad81e080030034009800700d2000413c402396b60cec027804a801f001400680070026008400a8693001e019c08e8069002201fc0298017803a31c2008c0050016000a007c00f00060b5461f812900ba037a007c00500c5001e002800d00c900160028727001a004c0078077000a007c010807d0ac2001c01b80c1004620ac4228e73008e173c00680c100fa00940468ba4800f000c0068013000a007c03e8561001e01dc0038021002e009409d801100ce009c00c804d00fe022c03881c505320a5c01d81af0636011c37c863d006a026444a4027802638e447b4011801a004c007807700fa065c09d8005003e15840108069000e004430c801900fe23dc1908897111e226c4318ae70f3e1d945f78ccd098a231c08b826d00520034013841f01b2046c0a5830701460112013c5490602199a007c729000b000c009800d001e00b400a8021009a01fc002813d00fa042c02380510026003400a802d000a04f403e802f001f000c0068019007a003c03b800d002a0d3c03d400f8026003401e802d002a0084013802b00fe00dc034813d00fa042c0078047015e0282015c00d00320634082806700560092016c003001a00cc01680370042013403f803d00d2001c01c8047003a09fa01cc3c5007100ce0068015003200cc03b834f00f600f60068005002900ce001800d002a0014013807f00320084024806706b607145bd800d057e0b1c01e8024805b000c0068015006600fc00280690042013403f8135011e019c4518b93005a31c201fc00d006601dc00a8019069e01a400380728067000c006802700fe0054010804900ce07140008069000e00143318861172618a4016c63d015500ae006802700fe0b1c01081c5002a0d6c0028b7a8053003403c401380520036009800d0db203f4319863b020602dc02681808027000c36c800d002600cc0158011007e00b406b804100e201aa016c6d9007e057c015800d0026004408880330212043416880fd1cda03240168153016e002c06e4041801a374c1e383310066042408682d1009e01c4069803b09761b9c2ad88871786057201fc6d9001a004c0088111005603f4019804d016e022c0e2803f00aa035a01fc00d005601340208dd3078e1b6407e80130022044405b81c5006600fc08484f9019238946a980dd079619246d7405580660424099807101c606bc14c402b8db203f4006801306da2fec0158d85016e0804089801102be04445d0824510a501060068013002200cc035809701360462015c7290027000c009802b001100be02783310d4d00ae01580330db20424009810d05a203f40738113027e00bc08580dd0eba14340b8888510fa035c5548afb0c4e1c141e5859b0c1500be36c80e70066034c07c86e715fa043a015c00d009a1b64009810d01fa039c0158111022630ac09b402b801a004c36c810d01ce00cc084813501ae39b4442887d15522bec0bc810b02ed004e36c8033001a2fec02b80b701fa039c084804102c200bc0098111038a044c09b814d10a6216c55485b50b66217c3dd8be9110a22940b6800102861eb4156866901a203bc0ef40138db2039c0208161006600345fd8057005e030c19480fd094a2a2c00981290226035c015806f02e20372017c6d9006600345fd805701ce042402a8137155222140a1875d01a600bc06e4055862a0032020c6d9006600345fd805701ce010409f873f01850106020800c8027003416a8a8b015a004c1488062809f143c2c4829080270174009404d836e192c062818701e202ec7bc4041809a00e6038805f097500ce03086d900aa00cc01c80fc80671b6406b80410066016c03a40398db2015406b80ff016e01b401981110082016c0278103021a0394442887d1fc600b458984c301ba1a5c34a8b690b9a00e40838769019a0fca03ac1810dce173427a80dc80db1b64019801f01fa1b6402080e70222013c081858f0219018602780ff00ea03ca02fc10101f60592027c04f0e4e1b6407e804f003e1b6402a80d701f21674040800d01fe02dc00881110c76071405a85cf01b90156006812d0005013e02f804f0db2039c02080fd0b9e037402a80d702ce13d400183950512054202ac04f001a0154001405f809e017c00140558a3602e475c8055078e423202fc0ed2019013e0308041801a40fc001400d8db2013c020800d021a0b44084404f8082003407f804e8083010400680830082003436c803300d9) (ReplayFast.packedGroup 2 0x600140068007001e019c01080690d1e000403f800b047a011c0128635001200dc05780c9003500260068007000a004c004802100d2000403f800b008e03ac03e86350d1e047428785c909b20f2c00e8bc08003004c002800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466235 : (runProg 6 (evenMask 217) (s2466235,get4 s2466235 0) p2466235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  intro h58 h90 h105 h113 h114 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2466235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,Z1833,(R u128 Z2471 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3860,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,Z2017,(R u114 Z2790 114)⟩,⟨⟨Z557,Z3944,Z557,Z557⟩,Z1442,Z2237,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1578,Z2363,Z3388⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨(R u6 Z1076 6),Z4120,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1874 u5 5),Z2601⟩,⟨⟨Z421,Z3882,Z421,Z421⟩,Z1327,Z2061,Z2819⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,Z1485,Z2259,(R u128 Z3295 128)⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,(R Z1613 u64 64),Z2385,Z3443⟩⟩,⟨⟨⟨Z189,Z3757,Z189,Z189⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1940 70),Z2665⟩,⟨⟨Z477,Z3909,Z477,Z477⟩,Z1380,Z2175,Z2875⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1525 90),Z2278,(R u128 Z3311 128)⟩,⟨⟨Z903,Z4067,Z903,Z903⟩,Z1730,Z2410,Z3515⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3805,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1156 71),(R Z4161 u117 117),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2716⟩,⟨⟨Z525,(R Z3927 u115 115),Z525,Z525⟩,Z1409,(R Z2221 u123 123),(R u58 Z3066 58)⟩,⟨⟨(R u7 Z688 7),Z3998,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1552,Z2332,Z3335⟩,⟨⟨Z976,(R Z4085 u117 117),Z976,Z976⟩,Z1777,Z2432,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1025 u5 5),(R Z4107 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1840,Z2483⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3864,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,Z2025,(R u114 Z2797 114)⟩,⟨⟨Z568,Z3950,Z568,Z568⟩,(R (R Z1454 u25 25) u61 61),Z2241,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1584,Z2368,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z4124,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R (R Z1903 u69 69) u97 97) u117 117),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z448,Z3886,Z448,Z448⟩,(R (R Z1344 u25 25) u59 59),(R u58 Z2136 58),Z2824⟩,⟨⟨Z612,(R Z3968 u115 115),Z612,Z612⟩,(R u90 Z1508 90),Z2263,(R u128 Z3299 128)⟩,⟨⟨(R u1 Z798 1),Z4039,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u128 Z1623 128),Z2389,Z3472⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3761,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1947 70),(R u114 Z2685 114)⟩,⟨⟨Z484,Z3913,Z484,Z484⟩,Z1384,(R (R Z2193 u41 41) u59 59),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3986,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1535,(R (R Z2301 u41 41) u61 61),(R u128 Z3315 128)⟩,⟨⟨Z913,(R Z4072 u117 117),Z913,Z913⟩,(R Z1741 u97 97),Z2414,Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3816,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1170,Z4165,Z1170,Z1170⟩,(R u71 Z1988 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z532,Z3931,Z532,Z532⟩,(R u90 Z1413 90),Z2225,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z697 7),(R Z4004 u115 115),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1561,Z2341,Z3351⟩,⟨⟨Z984,Z4089,Z984,Z984⟩,Z1799,Z2439,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z4111,(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,Z1848,(R u114 (R u113 Z2573 113) 114)⟩,⟨⟨Z368,Z3874,Z368,Z368⟩,(R u90 Z1309 90),Z2035,Z2808⟩,⟨⟨Z577,Z3954,Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2251,(R u128 Z3245 128)⟩,⟨⟨Z751,(R Z4026 u115 115),Z751,Z751⟩,Z1589,Z2374,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),Z4129,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨Z454,Z3899,Z454,Z454⟩,Z1354,Z2158,(R (R Z2854 u115 115) u117 117)⟩,⟨⟨Z622,Z3972,Z622,Z622⟩,(R u90 Z1512 90),Z2267,(R u128 Z3303 128)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z4044,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,(R u128 Z1632 128),Z2395,Z3491⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3784,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1142 71),(R (R Z4153 u115 115) u117 117),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1952,(R u114 Z2689 114)⟩,⟨⟨Z500,Z3917,Z500,Z500⟩,Z1394,Z2201,(R u128 Z2896 128)⟩,⟨⟨(R u70 Z668 70),Z3990,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1539,(R (R Z2323 u105 105) u125 125),Z3319⟩,⟨⟨(R (R Z947 u81 81) u115 115),Z4076,(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,Z1752,Z2419,Z3577⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3827,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,(R u71 Z1997 71),Z2757⟩,⟨⟨Z537,Z3935,Z537,Z537⟩,(R u90 Z1417 90),Z2229,Z3158⟩,⟨⟨(R u7 Z706 7),Z4008,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1566,Z2354,Z3373⟩,⟨⟨Z992,Z4093,Z992,Z992⟩,Z1820,(R Z2458 u64 64),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3684,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,(R u114 Z2583 114)⟩,⟨⟨(R u65 Z396 65),Z3878,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2049,Z2814⟩,⟨⟨Z583,Z3958,Z583,Z583⟩,(R (R Z1480 u89 89) u125 125),Z2255,(R u128 Z3291 128)⟩,⟨⟨Z760,Z4030,Z760,Z760⟩,(R Z1609 u64 64),Z2381,Z3434⟩⟩,⟨⟨⟨Z163,Z3737,Z163,Z163⟩,⟨Z1110,(R Z4134 u115 115),Z1110,Z1110⟩,(R u6 Z1921 6),Z2655⟩,⟨⟨(R u90 Z463 90),Z3903,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2167 u105 105) u122 122),Z2863⟩,⟨⟨(R Z630 u69 69),Z3976,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1517,Z2272,(R u128 Z3307 128)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z4063,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,(R u1 Z1653 1),Z2401,Z3509⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3791,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),(R Z4157 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),(R Z2698 u115 115)⟩,⟨⟨Z516,Z3921,Z516,Z516⟩,(R u90 Z1404 90),(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1544,(R (R Z2328 u105 105) u125 125),Z3324⟩,⟨⟨Z972,Z4080,Z972,Z972⟩,Z1760,Z2424,Z3591⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3831,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1187,(R u71 Z2003 71),Z2768⟩,⟨⟨Z551,Z3940,Z551,Z551⟩,Z1426,Z2233,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4012,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,Z2359,Z3382⟩,⟨⟨Z1000,Z4098,Z1000,Z1000⟩,Z1824,(R u128 Z2464 128),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,Z1835,(R u128 Z2473 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3861,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,Z2019,(R u114 Z2791 114)⟩,⟨⟨Z562,Z3945,Z562,Z562⟩,(R (R Z1450 u25 25) u61 61),Z2238,Z3211⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1579,Z2365,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1875 u5 5),Z2604⟩,⟨⟨Z422,Z3883,Z422,Z422⟩,Z1328,Z2062,Z2820⟩,⟨⟨(R Z601 u5 5),Z3963,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1496,Z2260,(R u128 Z3296 128)⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,(R u128 Z1617 128),Z2386,Z3458⟩⟩,⟨⟨⟨Z190,Z3758,Z190,Z190⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),Z2666⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,Z1381,Z2177,Z2878⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1526 90),Z2291,(R u128 Z3312 128)⟩,⟨⟨Z905,Z4068,Z905,Z905⟩,(R u114 Z1731 114),Z2411,Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3806,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,(R u7 Z1976 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z526,(R Z3928 u115 115),Z526,Z526⟩,Z1410,(R (R Z2222 u105 105) u123 123),(R u58 Z3067 58)⟩,⟨⟨(R u7 Z691 7),Z3999,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1553,Z2333,Z3337⟩,⟨⟨Z977,Z4086,Z977,Z977⟩,(R (R Z1795 u97 97) u115 115),Z2433,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z4108 u117 117),Z1032,Z1032⟩,Z1843,(R u114 (R u113 Z2568 113) 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3866,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1214,Z2028,(R Z2803 u117 117)⟩,⟨⟨Z574,Z3951,Z574,Z574⟩,Z1457,Z2242,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z745,Z4022,Z745,Z745⟩,Z1585,Z2369,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),(R Z4126 u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u90 Z450 90),Z3895,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R Z1345 u25 25) u59 59),(R Z2139 u41 41),Z2840⟩,⟨⟨Z613,(R Z3969 u117 117),Z613,Z613⟩,Z1509,Z2264,(R u128 Z3300 128)⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u128 Z1626 128),Z2390,Z3479⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3762,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1949 70),(R u114 Z2686 114)⟩,⟨⟨Z490,Z3914,Z490,Z490⟩,Z1385,(R (R Z2194 u41 41) u59 59),(R Z2884 u64 64)⟩,⟨⟨Z656,Z3987,Z656,Z656⟩,Z1536,(R (R Z2302 u41 41) u61 61),(R u128 Z3316 128)⟩,⟨⟨Z916,Z4073,Z916,Z916⟩,Z1746,Z2415,Z3572⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3817,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1172,Z4166,Z1172,Z1172⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨Z533,Z3932,Z533,Z533⟩,(R u90 Z1414 90),Z2226,(R u128 Z3096 128)⟩,⟨⟨(R u7 Z700 7),(R Z4005 u117 117),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1562,Z2342,Z3352⟩,⟨⟨Z986,Z4090,Z986,Z986⟩,Z1804,Z2444,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,Z1849,(R u114 (R u113 Z2574 113) 114)⟩,⟨⟨(R u1 Z370 1),Z3875,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1312 90),Z2043,Z2811⟩,⟨⟨Z578,Z3955,Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R u128 Z3246 128)⟩,⟨⟨Z752,(R Z4027 u117 117),Z752,Z752⟩,Z1593,Z2377,Z3430⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1915 6),Z2652⟩,⟨⟨(R u90 Z457 90),Z3900,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1369 u89 89),Z2161,(R (R Z2855 u115 115) u117 117)⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,(R u90 Z1513 90),Z2268,(R u128 Z3304 128)⟩,⟨⟨(R u90 Z882 90),Z4045,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1634,Z2396,Z3495⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3786,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1144 71),(R Z4154 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2690⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,Z1395,Z2203,(R u128 Z2902 128)⟩,⟨⟨(R u70 Z670 70),Z3991,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1540,(R Z2324 u105 105),Z3320⟩,⟨⟨(R (R Z950 u81 81) u115 115),Z4077,(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,Z1754,Z2420,Z3578⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3828,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,(R u71 Z1999 71),Z2761⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,Z1419,Z2230,(R u58 Z3175 58)⟩,⟨⟨Z709,Z4009,Z709,Z709⟩,Z1567,Z2356,Z3375⟩,⟨⟨Z995,Z4094,Z995,Z995⟩,Z1821,(R Z2459 u64 64),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3686,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1071 6),(R Z4117 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1860,(R u114 Z2586 114)⟩,⟨⟨(R u65 Z399 65),Z3879,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2054,Z2815⟩,⟨⟨Z590,Z3959,Z590,Z590⟩,Z1481,Z2256,(R u128 Z3292 128)⟩,⟨⟨Z761,Z4031,Z761,Z761⟩,(R Z1610 u64 64),Z2382,Z3436⟩⟩,⟨⟨⟨Z164,Z3741,Z164,Z164⟩,⟨(R u7 Z1113 7),(R Z4135 u117 117),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1925 6),Z2656⟩,⟨⟨(R u90 Z466 90),Z3904,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1373 u123 123),(R (R Z2168 u105 105) u122 122),Z2865⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,(R u90 Z1518 90),Z2274,(R u128 Z3308 128)⟩,⟨⟨Z898,Z4064,Z898,Z898⟩,(R (R Z1661 u41 41) u49 49),Z2404,Z3510⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3792,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),(R Z4158 u117 117),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨Z519,Z3922,Z519,Z519⟩,(R u90 Z1405 90),(R Z2218 u105 105),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z677 70),Z3995,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1547,Z2329,Z3328⟩,⟨⟨Z973,Z4081,Z973,Z973⟩,Z1763,Z2425,Z3593⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,Z2005,(R Z2776 u50 50)⟩,⟨⟨Z552,Z3941,Z552,Z552⟩,Z1428,Z2234,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z721 71),Z4013,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1573,Z2360,Z3384⟩,⟨⟨Z1001,Z4099,Z1001,Z1001⟩,Z1825,(R u128 Z2467 128),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3652,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1019,Z4104,Z1019,Z1019⟩,Z1836,(R u128 Z2475 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3862,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1210,Z2022,(R u114 Z2792 114)⟩,⟨⟨Z563,Z3946,Z563,Z563⟩,(R (R Z1451 u25 25) u61 61),Z2239,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1581,Z2366,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,Z2613⟩,⟨⟨Z434,Z3884,Z434,Z434⟩,Z1330,Z2117,Z2821⟩,⟨⟨(R Z602 u5 5),Z3964,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1497,Z2261,(R u128 Z3297 128)⟩,⟨⟨Z789,Z4037,Z789,Z789⟩,(R u128 Z1620 128),Z2387,Z3463⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3759,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1124 7),(R Z4141 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,Z1382,Z2179,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3982,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1531,(R (R Z2297 u41 41) u61 61),(R u128 Z3313 128)⟩,⟨⟨Z907,Z4069,Z907,Z907⟩,(R u114 Z1733 114),Z2412,Z3539⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3809,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,(R u7 Z1978 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z527,(R Z3929 u117 117),Z527,Z527⟩,Z1411,Z2223,(R u58 Z3068 58)⟩,⟨⟨(R u7 Z694 7),Z4000,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1555,Z2335,Z3339⟩,⟨⟨Z978,Z4087,Z978,Z978⟩,(R (R Z1796 u97 97) u115 115),Z2434,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3658,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z4109,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,Z1846,(R u114 (R u113 Z2570 113) 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3868,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1306 90),Z2033,Z2806⟩,⟨⟨Z575,Z3952,Z575,Z575⟩,Z1462,Z2243,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z746,Z4023,Z746,Z746⟩,Z1586,Z2371,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),(R Z4127 u117 117),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),Z2154,Z2841⟩,⟨⟨Z616,(R Z3970 u117 117),Z616,Z616⟩,Z1510,Z2265,(R u128 Z3301 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4042 u115 115),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u128 Z1628 128),Z2392,Z3488⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3763,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1132,Z4145,Z1132,Z1132⟩,(R u70 Z1950 70),(R u114 Z2687 114)⟩,⟨⟨Z493,Z3915,Z493,Z493⟩,Z1392,(R Z2195 u59 59),(R Z2885 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1537,Z2306,Z3317⟩,⟨⟨Z924,Z4074,Z924,Z924⟩,Z1749,Z2416,Z3574⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1174,Z4167,Z1174,Z1174⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨Z534,Z3933,Z534,Z534⟩,(R u90 Z1415 90),Z2227,(R u128 Z3097 128)⟩,⟨⟨(R u7 Z703 7),(R Z4006 u117 117),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1564,Z2343,Z3353⟩,⟨⟨Z987,Z4091,Z987,Z987⟩,Z1805,Z2453,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3665,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1063 6),Z4113,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1850,(R u114 (R u113 Z2577 113) 114)⟩,⟨⟨(R u1 Z373 1),Z3876,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2045,Z2812⟩,⟨⟨Z579,Z3956,Z579,Z579⟩,(R Z1478 u125 125),Z2253,(R u128 Z3247 128)⟩,⟨⟨Z755,Z4028,Z755,Z755⟩,Z1595,Z2379,Z3432⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,⟨(R u70 Z1103 70),Z4131,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1918 6),Z2653⟩,⟨⟨(R u90 Z459 90),Z3901,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R (R Z2858 u115 115) u117 117)⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1514 90),Z2269,(R u128 Z3305 128)⟩,⟨⟨(R u114 Z884 114),Z4046,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1644 1),Z2398,Z3501⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3787,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1146 71),(R Z4155 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),Z2691⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,(R u90 Z1402 90),Z2205,(R u128 Z2903 128)⟩,⟨⟨(R u70 Z673 70),Z3992,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1541,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨Z951,Z4078,Z951,Z951⟩,Z1757,Z2421,Z3579⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3829,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,(R u71 Z2000 71),Z2762⟩,⟨⟨Z549,Z3937,Z549,Z549⟩,Z1420,Z2231,(R u58 Z3176 58)⟩,⟨⟨(R u71 Z714 71),Z4010,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1569,Z2357,Z3378⟩,⟨⟨Z998,(R Z4096 u115 115),Z998,Z998⟩,Z1822,(R Z2460 u64 64),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3689,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1073 6),(R Z4118 u117 117),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3880,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 Z1321 90) u122 122),Z2059,Z2817⟩,⟨⟨Z592,Z3960,Z592,Z592⟩,Z1483,Z2257,(R u128 Z3293 128)⟩,⟨⟨Z763,Z4033,Z763,Z763⟩,(R Z1611 u64 64),Z2383,Z3437⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,(R (R Z1374 u89 89) u123 123),(R Z2169 u122 122),Z2866⟩,⟨⟨(R u6 Z635 6),Z3978,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1519 90),Z2275,(R u128 Z3309 128)⟩,⟨⟨Z900,Z4065,Z900,Z900⟩,Z1693,Z2408,Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3801,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),(R Z4159 u117 117),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),Z2704⟩,⟨⟨Z521,Z3923,Z521,Z521⟩,Z1406,(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z679 70),Z3996,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1549,Z2330,Z3331⟩,⟨⟨Z974,Z4082,Z974,Z974⟩,Z1768,Z2427,Z3594⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3858,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,Z2011,(R Z2778 u50 50)⟩,⟨⟨Z553,Z3942,Z553,Z553⟩,Z1431,Z2235,(R u128 Z3199 128)⟩,⟨⟨(R u71 Z723 71),Z4014,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,Z2361,Z3385⟩,⟨⟨Z1002,Z4100,Z1002,Z1002⟩,Z1826,Z2468,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1022,Z4105,Z1022,Z1022⟩,Z1839,(R u128 Z2477 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3863,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,Z2023,(R u114 Z2796 114)⟩,⟨⟨Z567,Z3949,Z567,Z567⟩,(R (R Z1453 u25 25) u61 61),Z2240,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1583,Z2367,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4123,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z446 u26 26),Z3885,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1339,(R u58 Z2131 58),Z2823⟩,⟨⟨Z607,(R Z3967 u115 115),Z607,Z607⟩,(R Z1507 u26 26),Z2262,(R u128 Z3298 128)⟩,⟨⟨(R u1 Z795 1),Z4038,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u128 Z1622 128),Z2388,Z3469⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3760,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),(R Z4142 u117 117),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1946 70),(R u114 Z2684 114)⟩,⟨⟨Z481,Z3912,Z481,Z481⟩,Z1383,(R (R Z2191 u41 41) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3985,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R (R Z2299 u41 41) u61 61),(R u128 Z3314 128)⟩,⟨⟨Z911,(R Z4071 u115 115),Z911,Z911⟩,(R u114 Z1736 114),Z2413,Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3813,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1168,Z4164,Z1168,Z1168⟩,Z1979,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z529,(R Z3930 u117 117),Z529,Z529⟩,(R u90 Z1412 90),Z2224,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z4003 u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1558,Z2340,Z3341⟩,⟨⟨Z982,Z4088,Z982,Z982⟩,(R (R Z1798 u97 97) u115 115),Z2435,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),Z4110,(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,Z1847,(R u114 (R u113 Z2571 113) 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3873,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1307 90),Z2034,Z2807⟩,⟨⟨Z576,Z3953,Z576,Z576⟩,Z1468,Z2250,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1587,Z2372,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3721,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u90 Z453 90),Z3897,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1347 u59 59),Z2156,(R (R Z2853 u115 115) u117 117)⟩,⟨⟨Z618,Z3971,Z618,Z618⟩,Z1511,Z2266,(R u128 Z3302 128)⟩,⟨⟨Z845,(R Z4043 u117 117),Z845,Z845⟩,(R u128 Z1631 128),Z2394,Z3489⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3764,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1139 71),Z4146,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1951 70),(R u114 Z2688 114)⟩,⟨⟨Z495,Z3916,Z495,Z495⟩,Z1393,(R (R Z2196 u41 41) u59 59),(R u128 Z2890 128)⟩,⟨⟨(R u70 Z667 70),Z3989,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1538,Z2317,Z3318⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,Z1751,Z2418,Z3575⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3826,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,(R u71 Z1994 71),Z2756⟩,⟨⟨Z536,Z3934,Z536,Z536⟩,(R u90 Z1416 90),Z2228,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4007,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1565,Z2345,Z3372⟩,⟨⟨Z991,Z4092,Z991,Z991⟩,Z1806,(R Z2456 u64 64),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1851,(R u114 Z2580 114)⟩,⟨⟨(R u1 Z379 1),Z3877,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2048,Z2813⟩,⟨⟨Z580,Z3957,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),Z2254,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,Z1601,Z2380,Z3433⟩⟩,⟨⟨⟨Z162,Z3735,Z162,Z162⟩,⟨Z1105,Z4132,Z1105,Z1105⟩,(R u6 Z1920 6),Z2654⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2166 u105 105) u122 122),Z2859⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1516,Z2271,(R u128 Z3306 128)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z4047,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,(R u1 Z1647 1),Z2399,Z3508⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1148 71),(R Z4156 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),Z2693⟩,⟨⟨Z510,Z3920,Z510,Z510⟩,(R u90 Z1403 90),Z2214,Z2908⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1543,(R (R Z2327 u105 105) u125 125),Z3322⟩,⟨⟨Z961,Z4079,Z961,Z961⟩,Z1758,Z2422,Z3589⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3830,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1186,(R u71 Z2002 71),Z2767⟩,⟨⟨Z550,Z3938,Z550,Z550⟩,Z1421,Z2232,(R u58 Z3177 58)⟩,⟨⟨(R u71 Z717 71),Z4011,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1571,Z2358,Z3380⟩,⟨⟨Z999,(R Z4097 u117 117),Z999,Z999⟩,Z1823,(R Z2461 u64 64),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3690,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,Z2600⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3881,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,Z2060,Z2818⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,Z1484,Z2258,(R u128 Z3294 128)⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,(R Z1612 u64 64),Z2384,Z3439⟩⟩,⟨⟨⟨Z188,Z3756,Z188,Z188⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),Z2664⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1375,Z2170,Z2869⟩,⟨⟨(R u6 Z638 6),Z3979,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u90 Z1520 90),Z2276,(R u128 Z3310 128)⟩,⟨⟨Z902,Z4066,Z902,Z902⟩,(R Z1718 u50 50),Z2409,Z3514⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3803,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),(R Z4160 u117 117),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),Z2710⟩,⟨⟨Z522,Z3924,Z522,Z522⟩,Z1408,(R (R Z2220 u105 105) u123 123),Z3052⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,Z1550,Z2331,Z3333⟩,⟨⟨Z975,(R Z4084 u115 115),Z975,Z975⟩,Z1772,Z2430,Z3596⟩⟩,⟨⟨⟨Z315,Z3859,Z315,Z315⟩,Z1196,Z2016,(R Z2779 u50 50)⟩,⟨⟨Z555,Z3943,Z555,Z555⟩,Z1436,Z2236,(R u128 Z3200 128)⟩,⟨⟨(R u71 Z726 71),Z4015,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,Z2362,Z3386⟩,⟨⟨Z1003,Z4101,Z1003,Z1003⟩,Z1827,(R u128 Z2469 128),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466235 ok2466235)
