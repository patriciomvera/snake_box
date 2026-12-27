import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2040037) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 119856968712216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 9150593986187843141784)) (node (node (lf 1695903) (lf 141304358969585) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 140202833862875)) (node (node (lf 3246879176145877778452) (lf 3227973) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 1908841)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 121510599237829) (lf 132507057873101))) (node (node (node (lf 565253) (lf 1040439) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 14295127719955) (lf 9482770506747171700928) (lf 14295127719955) (lf 14295127719955)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 9371954918370892693662)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 139654889193596) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 66528037642281)) (node (node (lf 106113677910169) (lf 16912449543) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 122060287959238) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3260685) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (lf 119310502125705) (lf 141302345441441)) (node (node (lf 981886983952629915) (lf 14630821978) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 8781650092566125297862) (lf 136904835899593)) (node (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 66526963769429) (lf 140203773485231))) (node (node (node (lf 1417373) (lf 8523735103) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 126456051843126) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 84023517546408279781031942) (lf 3227941) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 15705260122) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 15638241477)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 123709085556937) (lf 130857723322538)) (node (node (lf 99517413499043) (lf 16107044881) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 136903762043081) (lf 141303419363561)))) (node (node (node (node (lf 1597573) (lf 2072789) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15704719384) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 51683221266458)) (node (node (lf 139273) (lf 141304358904001) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 116561118134336) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 8191210140627843104918) (lf 15033171975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 14564368533) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 3837138962656239321096) (lf 15704850472) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 84672462880915) (lf 9482761497348356702400) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 53332555735073)) (node (node (lf 87421711769747) (lf 10201636888) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 6375989319) (lf 136904835916005)) (node (node (lf 123705863938201) (lf 10200743953) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 122060220711062) (lf 140203907735787))) (node (node (node (lf 7379382255801213173892) (lf 8389361724) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 119861129461846) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 6241361947) (lf 15435874309) (lf 6241361947) (lf 6241361947)) (lf 106115288719529) (lf 53331750395977) (lf 132506789159081)) (node (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 66526426865689) (lf 9372026984762366017710))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 138550679928886) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 9298167940976811278492)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 139652607492186) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206375243971) (lf 1892455)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 136904298930389) (lf 141303419363505)))) (node (node (node (node (lf 1335443) (lf 1745077) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 139648178307096) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 122610379350171)) (node (node (lf 1187977) (lf 141304224686305) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 125357211287616) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3342701) (lf 119307817394325) (lf 119307817394325)) (node (lf 101167352037526) (lf 16644915320) (lf 101167352037526) (lf 101167352037526)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 53330676293663) (lf 15435874311) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 14295802005) (lf 132507057823949))) (node (node (node (lf 581639) (lf 16712016089) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 3837319128084159971336) (lf 436900846807679008)) (node (node (lf 120407060603027) (lf 12214902838) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 14966989007) (lf 132506789404873)) (node (node (lf 8264866511433774596240) (lf 12080021521) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 66526426882133) (lf 132507192058063))) (node (node (node (lf 630801) (lf 17249050861) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 102266795671606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 15705227350) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 6241624093) (lf 16107217008) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 101553310987325458780586000) (lf 8855486620552901755048)) (node (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 66526426767385) (lf 1974385))) (node (node (node (lf 9961593105864873607174) (lf 140754602934462) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 116560715481146) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 32989107363876) (lf 131956428636256) (lf 32989107363876) (lf 32989107363876)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1744981) (lf 68727060930637)) (node (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 136904298930377) (lf 141303419314353)))) (node (node (node (node (lf 1089541) (lf 991319) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064398032928) (lf 999920078253801626)) (node (node (lf 1204243) (lf 141303956250817) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 140202699579599)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 53330676293657) (lf 16107044871) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 122610110881991) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 141303956185273) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 109963242962996) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 53332555767837)) (node (node (lf 46732801187861) (lf 3227913) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 14228168788) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 16040714443) (lf 128108608430249)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 53332287348761) (lf 140203773485287))) (node (node (node (lf 1679505) (lf 16980484317) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 117659958689846) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 139652339056726) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769480) (lf 57181383196708)) (node (node (lf 14832345243) (lf 16912523388) (lf 14832345243) (lf 14832345243)) (lf 136902151184565) (lf 114912858317001) (lf 131407546245291)) (node (node (lf 88255274414894044026257412) (lf 15435874321) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244527) (lf 119311441764505) (lf 4169459615997977296944))) (node (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 7896026205551489900678) (lf 3244351) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 270246767524872212) (lf 126459138850916) (lf 270246767524872212) (lf 270246767524872212)) (lf 1053962173398221003) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 34088820228122) (lf 50583441154068) (lf 13429734148748914294828)) (node (node (lf 56627600613411) (lf 105563317338136) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 9150593986187843240136) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2040021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 9150593986187708924056)) (node (node (lf 1695919) (lf 141304358969569) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 3246879172297385738248) (lf 3211591) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 62129454243941)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 14832836821) (lf 132507057873069))) (node (node (node (lf 1122437) (lf 843863) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744829) (lf 1810525)) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 9371950412022486253726)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 5436465223) (lf 62129453998121)) (node (node (lf 123705863954585) (lf 16912539772) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 122060287959190) (lf 69826572574823))) (node (node (node (lf 79791760605864921497911300) (lf 68726792364093) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 117108257235091) (lf 3293453) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147913) (lf 141302345375905)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 1712209) (lf 128108474212521)) (node (node (lf 11476983971) (lf 13422960712) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 53332287332377) (lf 140203773452495))) (node (node (node (lf 1679517) (lf 69826371108926) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 15704965174) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 132505178579145) (lf 1071986469458493610)) (node (node (lf 125905692565667) (lf 16107315312) (lf 125905692565667) (lf 125905692565667)) (lf 96114251522628260181950494) (lf 119311441666201) (lf 132507192074449)))) (node (node (node (node (lf 1204359) (lf 2072757) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 50583642390554)) (node (node (lf 270353) (lf 141304358772929) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 117660629778496) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 119307280507029) (lf 3277149) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 138553901154406) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 66528037642343)) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 14832804037) (lf 139104127639757))) (node (node (node (lf 73735) (lf 17249018089) (lf 73735) (lf 73735)) (node (lf 3837174991453258285064) (lf 131952670539816) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 15705112648) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 436900847076180048)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 7449862223) (lf 128108608659657)) (node (node (lf 123708011454621) (lf 10201735192) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 1777753) (lf 132507192090831))) (node (node (node (lf 7379454313395251101828) (lf 68726725247036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 123159664394326) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 62127843418185) (lf 136904835670185)) (node (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 66526963769417) (lf 8855513644349823500462))) (node (node (node (lf 385041) (lf 140203773386943) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 139650191573046) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 9298154428528259072156)) (node (node (lf 118209782161559) (lf 3309863) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 495453140528185382)) (node (node (lf 2214846491) (lf 12080021511) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594024) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 123709622493337) (lf 141303419347177)))) (node (node (node (node (lf 1597587) (lf 1135043460841767092) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (lf 292768064666533936) (lf 121510733373595)) (node (node (lf 1319057) (lf 141304224686273) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 126456722931776) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 119309428007061) (lf 3211631) (lf 119309428007061) (lf 119309428007061)) (node (lf 855785096552431766) (lf 16913350780) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 66528037642341)) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 990910679573102740) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 16712016057) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 3837319128084159954952) (lf 436899747296051232)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 16040730831) (lf 132506789404841)) (node (node (lf 8265006124671624773776) (lf 12080783412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 48934106603545) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 17249050845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 7822230218758660702340) (lf 3162391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 101553901283135817486237712) (lf 9150634525732254580904)) (node (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 123709622509781) (lf 62129722499121))) (node (node (node (lf 1302673) (lf 1153061708313116862) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 117660227125306) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 69825498701915)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 32989107363860) (lf 136354475212896) (lf 32989107363860) (lf 32989107363860)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 34088887476266) (lf 48933972254741) (lf 68727060930605)) (node (node (lf 8412526040113757855876) (lf 98966247473176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 123709622395033) (lf 9445818464107210014928)))) (node (node (node (node (lf 73733) (lf 991287) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 109962437656616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292766964886405152) (lf 122060556427418)) (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 140202699579551)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 87045020344130017658339344) (lf 16107233392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 122610110881943) (lf 9298240007368015970476))) (node (node (node (lf 1122313) (lf 141303956054201) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 14966972615) (lf 136905372803301)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 66526426882121) (lf 131407411994831))) (node (node (node (lf 1286277) (lf 16980353213) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 123159932829786) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443753096) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 15436226662) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 123709622509769) (lf 508967238012370992))) (node (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 7896026205551422750854) (lf 3326271) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090997) (lf 15705342052) (lf 12685090997) (lf 12685090997)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 48384216432660) (lf 13429788191944442740780)) (node (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 8265118743802991411352) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 1204357) (lf 2039989) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 125354526933016) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 1794139)) (node (node (lf 927837191354318982) (lf 141304358969537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 123710025162959)) (node (node (lf 3246879176145877778440) (lf 3162443) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 105015777091751) (lf 15705358438) (lf 105015777091751) (lf 105015777091751)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 121510599237781) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 843831) (lf 1220741) (lf 1220741)) (node (lf 2066251531580122365960) (lf 125355600674856) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691389105) (lf 53332555817045)) (node (node (lf 10403094675) (lf 9482770506746634698944) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 10404224882845128286226) (lf 1089553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 6376005711) (lf 66527500509225)) (node (node (lf 123708011454623) (lf 17046683655) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 118761685827734) (lf 13503584176538181550126))) (node (node (node (lf 110512261243017) (lf 8389492828) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 101717107974297) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 93469629776035) (lf 14227767313) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 66526426865737) (lf 140203773452463))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 131953610063926) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509478091) (lf 15369543845)) (node (node (lf 14832607389) (lf 10201653272) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 132506252353741) (lf 129758144315562)) (node (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 136903762043033) (lf 132507192074417)))) (node (node (node (node (lf 1335431) (lf 1876181) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 51683154018330)) (node (node (lf 401425) (lf 141304224751841) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (lf 98531217821735768159698950) (lf 140202833862815)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465954168998) (lf 139653412798566) (lf 104465954168998) (lf 104465954168998)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 35736342749209) (lf 15301640199) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 121510330671253) (lf 139104127639725))) (node (node (node (lf 188423) (lf 17249018073) (lf 188423) (lf 188423)) (node (lf 3837174995301750325256) (lf 136350717116456) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (lf 3837319128084159971396) (lf 3579091739248066953248)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 14027448523) (lf 128108608659625)) (node (node (lf 123708011454617) (lf 11274616849) (lf 123708011454617) (lf 123708011454617)) (lf 95509714816837451367415836) (lf 53332287348821) (lf 132507192090799))) (node (node (node (lf 237585) (lf 68726725247036) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40686628405315) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3326223) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 125358687682646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 1916933) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 62128917192781) (lf 9150666052579048063176)) (node (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 53332287234073) (lf 9372026984762365821102))) (node (node (node (lf 647185) (lf 140754603065566) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 105565599039546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538930286613) (lf 126458870415456) (lf 33538930286613) (lf 33538930286613)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 9150418326558640242840) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 119311307448473) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 1040505) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666533920) (lf 122610245001371)) (node (node (lf 1450129) (lf 141304224555201) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 15705047104) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465886920854) (lf 17047568510) (lf 104465886920854) (lf 104465886920854)) (lf 15906513101) (lf 62129454227529)) (node (node (lf 53328528777241) (lf 1916935) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 16711884985) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 102266661453876) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 53332555767885)) (node (node (lf 46731190542357) (lf 3178761) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 12885991488) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 13893198023) (lf 136904835915977)) (node (node (lf 8265006124671624741008) (lf 12214255633) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472891) (lf 53332287348809) (lf 140203907735759))) (node (node (node (lf 1286289) (lf 17249050813) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 8560226109437932765320) (lf 59380608049220)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 101553901350691461298487312) (lf 9150666052578913616040)) (node (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 119311441764553) (lf 508967238281003088))) (node (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 6715326495144419672198) (lf 3277117) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30789882642452) (lf 138553498501216) (lf 30789882642452) (lf 30789882642452)) (lf 981897982156300482) (lf 130857454854342)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 34088887476250) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 136904298930329) (lf 9445818464107210014896)))) (node (node (node (node (lf 172037) (lf 1040487) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 116559507521576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 141303419248833) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 138555109113976) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 119311441649815) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 136904835801273) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 117659824472116) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 83418980840616371454885892) (lf 3195149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 123709890896033)) (node (node (lf 837756402579759250) (lf 14362386518) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 16040714439) (lf 132506789388489)) (node (node (lf 23092294615075) (lf 12885426193) (lf 23092294615075) (lf 23092294615075)) (lf 139100906021037) (lf 66526426882073) (lf 131407411994799))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 123157516910646) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 15906709733)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 132505178595529) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 1916945) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 136904298930391) (lf 508966138500743216))) (node (node (node (lf 1695879) (lf 141304359002337) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 15704997946) (lf 4094042157) (lf 4094042157)) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 131956697071716) (lf 12416622757) (lf 12416622757)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 50583239688212) (lf 132507057873125)) (node (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 9150593986187843240088) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 1335429) (lf 2072805) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 51683221266506)) (node (node (lf 1187857) (lf 141304358904033) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 109964048269376) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 140202833862871)) (node (node (lf 3246879176145877762056) (lf 3211601) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 14564368581) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 712759) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750325284) (lf 126455112319016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691389089) (lf 53332555817037)) (node (node (lf 10403111059) (lf 9482770504547611443392) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 1187973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 7449747535) (lf 132506789404901)) (node (node (lf 106113677893785) (lf 17046757502) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 999917878962077846) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 8389492796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 15704948788) (lf 128104984289417) (lf 128104984289417)) (lf 1597507) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 4093878299) (lf 15301910628) (lf 4093878299) (lf 4093878299)) (lf 136901614297269) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 48933972287513) (lf 9372026984762366017742))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 136351656640566) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 100615985504407) (lf 3211559) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497287824) (lf 138553095848026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 132506252353737) (lf 130857655943338)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 123709622493385) (lf 141303419363537)))) (node (node (node (node (lf 1597575) (lf 1876149) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 663569) (lf 141304224751809) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 123158187999296) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 119309428007063) (lf 3309933) (lf 119309428007063) (lf 119309428007063)) (node (lf 104465954168982) (lf 16108044400) (lf 104465954168982) (lf 104465954168982)) (lf 15906480331) (lf 66527500755017)) (node (node (lf 53328528793625) (lf 15301927012) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 14832803989) (lf 139104396091621))) (node (node (node (lf 319495) (lf 17249018041) (lf 319495) (lf 319495)) (node (lf 3837174995301750308872) (lf 138549740404776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 46730922074131) (lf 3195139) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (lf 3837319124235667931144) (lf 436900847076180000)) (node (node (lf 102814874558611) (lf 12214255621) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 14027448519) (lf 136905372803303)) (node (node (lf 7084274890716363292816) (lf 11275477032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 48934106603593) (lf 140203907735783))) (node (node (node (lf 368657) (lf 68726725247036) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035209) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 1917061) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 62128917192777) (lf 9150666052579048063144)) (node (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 66526963769369) (lf 9372026984762097385646))) (node (node (node (lf 647199) (lf 140754603065534) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 109963645616186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 1826911)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661720085) (lf 15705309280) (lf 33538661720085) (lf 33538661720085)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 4228128799) (lf 12214255623) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 8412526037914533249156) (lf 17046839422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 136903762026649) (lf 141303419314385)))) (node (node (node (node (lf 873787397950718084) (lf 991335) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 102265856147496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064666468384) (lf 122060556427466)) (node (node (lf 1712273) (lf 141303956250849) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 131954281152576) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 1917063) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 423386749323493398) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 141303956185305) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 105565196386356) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728433) (lf 68725987057749)) (node (node (lf 46732801155093) (lf 3211529) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 14966972619) (lf 136904835915945)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 66526963769431) (lf 140203907735727))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 116560447045686) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3162395) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 8560262138234951729288) (lf 59380608049188)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 101553901350691461164236816) (lf 131407546245323)) (node (node (lf 88255274378863047984037892) (lf 15302008932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 136903762043093) (lf 508967238281003056))) (node (node (node (lf 1695889) (lf 140203706269886) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 123157785346106) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 7895918115861830975622) (lf 3162431) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 32988905898004) (lf 139653010145376) (lf 32988905898004) (lf 32988905898004)) (lf 1053955576194228418) (lf 130857454854310)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 32989308600346) (lf 50583441154116) (lf 68726792429613)) (node (node (lf 30239321546787) (lf 102264782405656) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 136903761928345) (lf 8892402629997261095088)))) (node (node (node (node (lf 303109) (lf 1040471) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 1812127763) (lf 9482770506747171700960) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136309) (lf 139654620758136) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 66528037642313)) (node (node (lf 87046201075363972919820304) (lf 16644104312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977645) (lf 122609976533143) (lf 9298240007367613317292))) (node (node (node (lf 79790579942186610048679940) (lf 1153058409375531192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 119858847760436) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3244301) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 15705210964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 16040845519) (lf 132506789388457)) (node (node (lf 11208532131) (lf 12886089792) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 53332287332425) (lf 140203773485263))) (node (node (node (lf 1679493) (lf 2089087) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 125356540198966) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 130307766132901)) (node (node (lf 14832378013) (lf 1187847) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 132506252353743) (lf 130857723322570)) (node (node (lf 125905424130211) (lf 1917073) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 123709622509721) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058213) (lf 136354743648356) (lf 12685058213) (lf 12685058213)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 414379549934518292) (lf 139104396091627)) (node (node (lf 88859811120685952419553286) (lf 117657945423896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551866527) (lf 9150562459341049888920) (lf 2072825))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f62328905900e275a45dc0531176246c48284de99f7015402c85830cc933e63d389de99ef206c67989b68f1f025c04a87010f1d33d63dc89de99e721fc6104cf1802604ec63b4cef89e6277a669c76b0da9333e3ae84f6992f325c6678cd299db221404a809307e233ae1a6844299d30e644244ccf999e324a673cc4b136533961fd886e99c720444d94ce18732213266fc7690ff233763d489de99b720344eb4cd98f9e1d7a66bc9d719ab1dac4224ccf999e27bc64b881519a7200c4f34cd186a6047a667cc9700b201543438691101219a2626c095012621fc6264ccd8a9e172c3554c8790f6321a665c5cf193132ae0e986d6992f016402a8c9719561a1c34886649993074c36c4cc78e5e1fea662c81513cd330e3b486d4998312644ed4cbf812e024424c87350bc2136265ec0b705e932ee2df8cb98a9e1aaa655ccab196a325265bc1d305e132d640a89ee996703ac1a5811e996317246284caf8126024418b8337135632b6075811e9957325c02c80550cda19f43354c979396325c40f89ee992f016402a8c970cda1a04335410f8226043c0544ca981ae02a2643cc8713bd329e40589b28f1f1fec3fe87af0f1e276c38289d6994b31444d94ca387162122650c1d305e9327e4028c9113653276165822c993720144d94c9983321aba64bcc93192b1ffc4f34c939032272a648c5b318a1323e3ff866a991b20144f34c8b901e275a644c81913cd321e04b80950f521dfc3fc4c8585961f5a641c4650aed320604a809106a230fa63fc64f0c2d31f610986fe98f7084c37d4c7989ee185a63bc4f70c4131d627b861e98e718dc2bc4c718a9e1f72637c0950122083412442218442104a636c4630da924760c980b3020122be48e88ae917b22f40384b97812e025402c80570f5e2e5c3ce87f698d70a0413d841a98d3153c3ea4c53812a024c198831f18a626fa633c0b305e5319605b857a98c706643584c61871a105262fc331071a0bc25cbc097012a21ec5cb4c5d9176014a62dc3eb088131661f88c57841a30e2456c719188d22ae45688aa98ab203c4d94c53989a26da628c0b70af1313e38989e2989b0fc42214c4b87462122624c0b705e5311e23286d4988b0f744314c43816e074c19982f49883246c48243cd88a2142c24143cb879a01841e54c3f841a09425d4c3c7175130f63d98c3b84221bda61cc349061930de57f87d10e2a2ca424c8aae986b06ac32f86c8986721b443883f5170930362508c0c9863127c61886f50b521ecc3d880f3010930c600a849f0dea1bec3d98216984b145c2414723984a1c8c50d8717154d1c8e3918715144930be3d987fa985b024c04b89cb13a617743664c2b959a1c0c5674c2980ae016404b879d0ff930966128afc984f0ccc01e8106984b2ab438e8a2a8977168c25d85a896cf19545b3487587e61edc43a4c238f6a15743fd4c2187e221c260fc361035a047a60ec5f30d99306e24b86f4983317642d24c178d0a1b1260ac7310ded304e3fe82b10fe5304638086fa981f1a1424a85a6981b1ec437a4c0b84260c42604c1f50621301e3d48b82980b0e8c5d048cd8f5e21b2459c07111662332601c39906e93006417830e97ff04ec1c44bfd8f22019a5fdc4990b492fe61f88bbe97ef0f941874bf5841a1bda5f9c3fb07052fc634c8bef8f8621b25f6c4990de92fae1068ba697d307d418a4be7857202125f2c67d0b452f8e343887097c312642d34bdf87160e0a46bc91b11ad2f76348861a97b71a640424bd9861e10cc1c14bd78cfe13c430e4bd587760e0a5e9c55f0ff12f461d182f8979f0e4c4244bcd8d1e13c43104bcb8cfa186a5e4c34906252f1e3d7886e978b083418a4bc3893e16a25e0c20d06212efe1a0830e977b0d245ddc3f106252ee62e986870b452ede34985a8976b174c2d14bb3871a0dca5d8c35106212ebe2798620975b191430d4bab86c60b7c1284ba9878a019a5d3c34306212e964a28021003e1b625d1c6910b512e86314884891d324644744b9f803e007417a4b9d89322e625cdc4990df52e662ea85a4972f1ebc3fd4b95868e0c425c9c39905e12e4618d82f4971f119436c4b858a7a2e125c6c7c50a7a02125c5c2690ecd2e2610387370df52e1e3d38766970b0af40424b83910221b25c0c50f0c3d2dfe3da8b7d90f621b25bdca03016e29025bcc3ff0d3621da5bbc13b0c352dd61f4838296e711945b8c5af0aed2dbe28d875e96db214c4364b6b8b5616845924b698f5221ba3c6c00303aa1e325b3c65300cd2d961fe838896c70efc3c54b618ec21d9c14c850f00cd2d7e15c81c496bb071c0e24b5b8f821d82464c7c10f7e021245ec8c91163014c45888bc915722ac0014b5989e61d925abc0030f1b014c455891b11751e2e3c6878b00cd2d562788b538d2a185a5a8c3af07052d3e3b58b4d8746211a5a5c4990b412d262328aa4968f123c5a2c4ed08a92d0e4298870968321b443b885306fe186a59fc8c900e12cf609180ab01512cee228875e967303ac2d24b37841a1bea59ac33114a52cce5298b3186762852597cabd0e162b02596cb2b14a60cc45194b2b863e0c9451b4b2996522bfc5848703162d2ca65948af90e162bf2594c7050e262c1a593cacd0b6e2baa592cb25164e2ad42db8ab8964f17042d88aca964b2b0c56a85ad15e52c8e09e800500cd) (q (ReplayFast.packedGroup 6 0x232235ccca90d722a7c44c888f11362b045628ab90a9e35446bbc76b0fa932a61b189c712721e846c38ca915821d1c16f87f5087a1fec1d983b10a2a019a654c7a110de2b1c1b1897f138e24e43d18abd157e1cdc41f88050dea1bdc2ee85e50b3a2ff424f82071aee0df400b83b31951361e3d0897f138e24e44428899111e2b1c5608ac50f462af439b86f50dee128424f820b040e021400b813510020e0c55d8d858716357a35cc6b906c62b0c6a5881b14ad22be33e85a0800722bc0014901923224026c1c20b0df5360613383809aef35dc21f4d7f8e9617dc41f4d678e96359a6bec0a502aa03526bdc1c103e135ce02281169adf070c1c04d69957622646af8ac09acf01141298251100a06fc0f8829505120e026a6c7b910ed1ae66a58a57104e1ae2684c2b307111ae66a58a570d7220045ed46b9956a352c52b86b91aea2f6a35ccab51ad22af424c8d4b14ae1ae46bc8bdb90362b0a35cc6b9086e0b4c55a8d69157a1ce424c8d4b12fe359c4bf89c70bc6011407484d9010a14c42d046b995762ad46b48abd0e7212644bf89c717b635bc6848d791ae61ae4560889d1ada10e46a64d73938e35ca35cc7d1158a227c3b585db108e169c1c586b9087535e62f085a49a13271c4bf8ab51ad22af46b78d4b0e7235e46bd8ac11a1235366a687a7157d35e61da8d789af725fc562876b108e0e2c6bccd09087535be39c84990bc6011412884d9041616942d080e90a6202125edcab51ad22af44bf89c7110a35bc39c84990bc60114128820b17b621942d04d779ac60e0a6bac74b0bc220fa6b9c3b5112a35b25edcb7917b621da6b8c269070135be43f888b138e35b41d788129adb0e0c6b1843a9ad714542694d699a96209452b4d679a0603d40be83829a1305dc21c8d08919321bc438869b1191359634888769ac705d40a981b09ac30e2c4234d5f8ed6211a6aec81d1579356e3b587d69aa3200455d4d4b92fe271c1a48bf7061a083455e8d4b158608246a88d59903a2b1a6abc89b1aab1d2c41f4d51910a35426a9c6291089354643788710a7e061404248c991922afa6a7c89d0ace1fea6a6c9c71272110c21d889307160ecc1d88ac5108e019c3b485630fed352e1a4830d041a205c55e4bfd87120e040ab8b608f2f1e4c5fe47958f2a01943cb4d498f722afa6a3c20d0619351638b8c849a87350c410882715b1350e52c881f14d53506528882714e534fe40c881b14b134f6586881f159d10261098314880f102403f84069a7718f4424814b0d5d34e6251852f0a7a1fda69bc3f91709197e32e865f00cd08fe120823f09b50f260318065079134d60c3840a9a6716b42bb4d3187de039c1874d2f94fa0e4c54a4d2d8a2a15a25f3c03717cd34ae3db8d2987fa21ba693c5bf19053496201869b10e1348e4cf80849a43060c2d448c79236231a68fc45109ed34763d789e29a3721dc43683eb115134666168b731911345e1ea88769a2b0fec18a4cfd90f221b266bc2cb0fb9323e3118bce98df1c0c36a4b73985a2dcc41189da96e7015402c8b730ffe335a5b9cb73191e025c048892700b2191463789c30be2136426d84931002120a637cc2d13be323c32489eb16e6165404b809500ae258403b80590c4612a463787a713c63354673c80113ad31be37a84a309e61d7c400879f112e1fea5b9cc8f185a188c394873513ae270c63789d30c8a2dcc4e34c6f98de016402a86a519ad31be39a89c30e52275c6168c8f0c46192432789d3138e16d46414c2d98de279c3ff89eb18de279c64b862319fa1a94616889b137e20146734cfd98de279c02a805919af200c3364cb18e123322652c5d5169531be4e58cb518de278c6438c6f13c6337464b8c6f13c627ac311887710da22244df8bcf13760fec6884c6f994a160c6374ca59a22323c652864913a6271c63785ab192e32c42f180eb138616a438f854f090e33f2658cca51356271c311880b196226ca652c9c718de16ac02a80590c4627ac33685db0bbe270c4d58ca51366203c66b4ca5816e15fc2328ca513ad33de3dc886c994b203c6524cc18ed6311a637cc6f195f205c4ed4c6f9a22325c64785a301d626ac07880d90b4233dc4f58cc10fa220a402b892712c201643118499093e270c00b85d1042631bc4ef8caf136633a44dd8269038a3454406864513ae1e7c4e9876b0ec2153c3d087d49a2b26cc4e38813016e077c081803d135d32be407881113ae320c4e34c6f862e32bc19f89b3135e07746374d1388ca15fa688c81b136d33f667e84ac9a1f01cc4b08d0981ea340e053838299ef188c64b8c8f0c92274c32789c70b82205440d88170b4616844f789b713b6126467b80eb138626fc4d5854f03321aca660c71f1982270a647cc97012e024c02a8059191e3424332866b19f6340c686ccc513dd233643d88cc9a1320246844cb98b6a32e267cc097012a1da467c87f69a17225c66a89e29a13325c04b8c8f0126015402c86690d9a27ac68489d70c4620444d98cd513c6227462589be9a13015402c8807101a19aa683c03d0455341640c881f13ce220c4f74cc1812e0244380870b19821362681c88d0d99122e2458cff8a9e12b267dc87d0d99323e02a80590c4633ec64789cb0ba6176c4e3866b138633fc4824d0188ae15da67fc5ab1905323e67d805500b220644f385e9191d) (ReplayFast.packedGroup 6 0x384e33986791591384657b8ad90ce22ba2707c25b0ec53836579862915c9382e34c869b001d3826298853b09b1381e1348bfc8a8f15342a388bc9c0b29f454a83d706e9380e7018a15067e27d2701c32b065227c2700c181027d37fe19f803d045d37f6581871b146137ee0bd81b09bf30adc15d81c49bef084437f4df584d236643b04df39b321d7a6f8c0830a6e1d9c4c9826a9bdf1cc437a4ded8a7614dc22a4deb807200d42d240f9830a03e26f4c5310add379e29d84a69bcb03d42d24de39042298a6f0c1810279372e6e58b0e9bbf00f42584ddd961a20945354ddb80fe1a826ecc07d00f21a826ebc7e10fd61d7a6eac18501ed374e6e98dd50b9617445014dd5954a173c4fd4dd395e628342e68aae9ba311dc2694db988de134a2dbc5b71b71373e38b872115fd012e048804a9b9b373450a832313e1373619c832113e9372e3b58afa9b932bac3148adc8b6f16dc56585bd1405269e64b864d134d371e078830e9b8b0b8c1498dc3850e1d822dbc5b70b9e27fa6e0c9730b6e25fa6dfc8fb0c5225ca6dec8450ed6290a6ddc6f70dfe12fc3aa4db995e62b542dc8a0c9b6f009401485929b6b290451e85b7149536ce031813c9b6300e401b86fe9b4f1d7c4c9879e930f07044c34d7b83a62e4a4d3c60f0ca2264c03349a3865a32da4cfc3d70642104a4cdc475132f13cc22a49938ebe0a343b3498f83320ce420d4987851207aa4c1c5ad18e5005e4a8801692ff24f44c1497b927225fa4bbc93512ed25c6498897092b325644c34973928625ea4b6c95512e525a64ae896c92cb253c4b44961926e25924a0c92d12c1246e494891a9233252c48c4915928e2452486c92b121923f649988fc91f7250447d4085924e021247bc92711ed00ce01180329317009c6bd49218556369a025c0230095011e01180468093008c024401b8112006a01fc089007d010e0448042803700ac00d403f805600fa021c02b008502164908084801f003c042400d801a0212005c00b0109005e4cd80169307260c00b497f92fe005a4bbc977002d25c64b88016930f268c00b497b9316005a4b9c99f002d25b64d3801692d3265c00b496592f6005a4b0c96d002d246e4b280169233264c00b4915931e005a486c969002d23f64b9801691f7261c00b48f792c2005a03dc07b002d01e603c8016807300e400b4037806e005a019c033002d01f603e8016806b00d400b405391fa014a476c8fd11f501c648680709183245446048e192322382467c919119d22e648c88b891cb246c47b48d3923623b2465c91b11c9231648d88d280e3232c0384053918a014a45fc8bf00a5230646080529b5f1c1c6234c31801e30c269cc0391a7136b63868cc0986700e4619491d865e2472614c09518512f661fd8bd89aff0d9c6bf4d37807234da6d5c34b1a61314e3848caa8f1f21ec3c74875911221d261ac89518692e3618b8c528aa300e45c642cd811a0b320cdc08b0335067e045819e833b022c0ce40bb803a02ea05ec01d0179076600f81d883af007c0eb40e1805a03820fec02f03f907fe01781fe840300bc100448d80621232234c02108d1010604785508037006c020403f803600fa2aac08f0aa9154e04785528aaf023c2ab40438036010a6bdc2891af5369e04a8da69a5b025c6964c818e6e3202612c029184915be04b856e894f00e425344a38072128a252c039094912060148480809700cc0254569812e15a22b6c0970ad915ae04b856a819f009406740d3804a034a068c02501a1035601280d485c7025417142e1812a0b82173c09505cd0ba604a82e8835f024c0d741b5812606d2023c033008d012601980488363024c0d84b8580722e1207ac03501e903de01a80f681f300d407c421b806e086a10bc037042d03ee01a80fa88fb00a423e40d7804a035a172c09505c907ce01381f28367024c0d9421d806e087210cc0370431120e014848288ff00a423f4485805212120f8c02703e107b601381ec83df009c0f741eb804e07aa6b1c0931ac535f60128d7c9a3f142c68f43cd80520f326d4c5dd0b41369e14382e49b47066419784149b3f05943368d9d80ca0f4a6c5c045023d35b625086fe9acf13c43af4d4b834e11126a4c53f0a621fea5edc7f50a661ff2464c4f10f761d7a447c81f15691ae635c83e514ae0fac46446b9911e1ae46a58a57104235245634b2f808a0482447cd4b14ae209455e46b99a96295c35c886f11911ae635c888f05be0b4c21b8ac1165e2f6c54f871f1b3e2b0a5edc93912fe1ae43808b2f111e10dc6b34b2f911e0b7c56086b9157a2cbc3818da2911f352c52b888f17b535a609c83829acf271c37b820b1b15223e35c8899158236744478ac506c6226c4e389391002359c6b6838b1ad136960a9843e9b4735445614da184b20afa6c5c6f70dea35bc6c54d9f8e0225fc4e389390dee1bd46b78d9d1b17125c2498d8a9b3b2a7c38a8d509b3706041c14d998f021e0c0334d9784c20e02463c8c700e1365634088709b2719bc438446b896212cc224846a9b2318f41d588488d73352c52b86b917b5363e05983ab05e536360a782f29b1702146c583829187014c48688c29b1704d400b4d898c06168a6c3c629156d1afe35f87fc99531fd428a87fa8d73352c52b86b9104e2ad235ccd4b14ae1ae4464c821158d1ae635c897f138e))) (q (ReplayFast.packedGroup 6 0x3354311861b1b7d3f8e012802710ee21b4211842906013e6e4988009000e00147cd8fe31fdb206c4b64fe982723fa43104feb8d2e185a7f4c75d07113f9e02181029fcb251c406897a9fc70fd444288710d363f86413893c9f4302dc7b14f9b9f423e6a7efc3eb076a0e027eec3af07013f6e0048007000a188c30b8dbe9fb30ac41714fd78cde21da7eac33718913f4e43e886c9fa3178c2d14cb98ce232e27e7c7c501093f361cc88469f9713c40424fc984ce1d827e3c3f1178d3ede01180271f6d3f162b384da9f871c6c6554fc18d162dfa7dfc86f10e21edc3da8fbd8d1a02127ddcfa712fd3ee60c581169f6f0b7c1294fb58f6e1ed40424fb38dee0ab41704fb18dea1bec3d982169f5f074c5c74fad80ba008c013824f04a60ab41724fab8012001c002872f0e8e3ea648c8cb112193e9e01280231d513e5639d8f95128d267e165899e9f4b1cd44a54fa3903a2462771c0290046017c26b8ee309b53e863e0894e9f3f37c44a74f9d8e6a128a7cdc0850f7e253a7ccc3eb110a21c27cbc76b002d3e560048007000a1d1c65b890c9f27119c22f8b569f2314dc30f4f8f804a008c0d080e7022d3e360bf84049f17045c7c4c17b03653e1e3bb83a5109d3e163c4878700cd3e0e03180610f393e063a284da9eff04cc30f4f7d8b6631927bdc56709b13de622784a69eef159c3674f7587060a2c1c44f7385961c843ed4f71874e064c20d4041908e21141d383a509fe01027b7c17b035d3db61fd83809ed7274c006800b12e53da630d862102ca1434033478d839a1e327b3c3a90eee211a7b2cc330b413d8e1cc82f29ec31a647afc7c310ed3d764458be29eb705f407a4f59841a0d441274f57815a0bca7aac04509ad3d4e006800f00693d460d681209e9f0cd465b4f4d8f4e1bda60bc55f182d3d2e0e98f4988ca3aca7a3c08f011212cc4e04f458aca1b3a7a1c2dd0ff13b3e4048ece9e831c4c5124f3f816e040279ec7171e713cee05b81029e731dac3ee4f379002275279ac29105c51de646187789e67188c6744f318e4208b2797c1ad0d913cb61978c489e5712dc227847e9e53114c29a84a29e4f17745684f258ffe2c62791c6890d0a39b2790c02b005e263478fc1d304553c7668389fc9e37023c04687da9e33024c04b8c2d0d953c5673e81d313a9325e78a8093012e325c3674cb3835a177c6594f1789ea369a78ac093012e1b32020c0411e27014c4844f11834a1102316c62d0aed3c3e2ef8e4e9e1b0cd41968a989e170e347234f099c262b72783c0b719413c162ed8b4a8c773c0c7828c5d0c761dc44224f058c7a0e744244f0387363c063b988469dff203451d4efd8672066420c4efb894216a277cc4510a1611fa45cc8b9117d3bde4038b208a0b153428287d49deb22fc480846a9de70e647774ef18ed63a6a777c33318910b1e16387730fad151e04785469ddb230c0e98779921e1de2775c73517d9334607585e519a13ba62f08b4a9dcf0f74772c38d1c713b8e297856c9dbf3b7c30b4ee1807a12ba76fc1810c3d3b7635884ff0d5d3b6e10a86fe9db3393c5034ed789ba1d7a76ac20f06193b4e0aa80a5019d3b464048b1c9d9f20345804d8d8e562fb21cbc3971b193b361c683749d9710bc7214ec983920bd2633c39718cd3b1e1b98ec584aa1d82761c08f01161aca13cc39b108e09e41b94ec1818a059a75fc7f30ebe3af628485689d770e4c0cc84149d7326cc005800f001a25026c3c6371b0d3ade3178ce89d6b200c5634eb38e121b62485c80d1605095e15282568c87190c460890a9d6300344864eaf801a25b2717ce2f0175152631d854884ef06ec13b82569d5b0b743fe4d5190063542755c80312f93aa6075811c9d4f0bc41ca81c916ad3a964068afe9d473a4457b4ea190022c0a74fc5e51c9d3a762fb8735107d3a6e4008aea9d331d1441f4e979002289274ac80115213a4e4008a049d2318dc6744e8f88ca12ba746c73117d9027e04f80e09d17070c1354e89817202c462e88bf115622e40fc801b04553a1e1c68da29d0b03ac5fd4e839d02084c2d4868f1cd92fee2f18bfa9d03084c2508e6c9cff11942bd4e7d811202341174e7b8246186a73cc80713a939de058857888bb11742bb4e758c36048c1ba4e7384be1d82738c0b905e539be0bd84409cdb003c00580369cd700f42594e6983a61b6a733c5371a3d399624c87311cc71e9c37a4e6188ae15ea45dc807160518e629088ba8c6b18e431a88b09cbf1ffc5724e5d8c4a395a72dc6350a91396638e8b8e9caf170c6284e55816e27c2729c9d9132222f2728c5d91c9f03ac2d14e4d815623fe1c682f2831f063c46388fe9c97071c62f4e498c4e15262a486aa9c8f0b2c2094e458696390e075830e872b0e54720c1cf05e138fe1a68a8e9c7b2c3c2a78aaa8b6b16d455c85af154916d62d685b5153d38ee31285789c730b2c19684129c6f209c5324e358e521bd2719c52f0ad138c638086d69c5f233c45f4e2d8a9e12c2715caeb159a19c456e49cf939e003c005800d11f538a63dc8a46911f223c5634e279606389640f8acc9c471ffc5904e218ffe2b9a70fc67114e5387651f8e1b8ce228f270ccad10f722b3a70bce1706760cc45094e1794320cd451b4e159c2a0ca419a8a329c2b284c18f8a149c270e344d14e119c22384c56d867b1595) (q (ReplayFast.packedGroup 6 0x21c4437908d8a7e0212843c007000a002418b8805128241a44a3832d065e24ac4949087209e20fc6bf87ff0bea24dc4ac894321171194806c6370aed2f5e003800500120c5c2108955100a2504498805b004a008c013900d17ae24d4196832f125624a4843824f0616045c08e81790bea06ca5ebd00d000e0014004842112aa20144a0893100b60f941f683ef126604f404287ff12b233a431186370c5e25944a18bd711f540360038005001210844aa88051282422c486832d066625dc4948ffb1ff2250c8348947201a18dc6418936a11724c418b8009000e00146a38fa2a11313c43d5875ea09f22048275087a0d2251c0048005000e3d6448c87470e96005c49b90799b5a3fea7acc9310046009c6c2c7371eb1108618b80250012001c00280271b0a250c2108935066241e2210cd85128610848434ff3a0de3fca843c317000e00140048027004a0c04842c941066a420e49590819262205c40a894b12ba3f961f88d468843420449483171262002400380051fca250419a892b0842351c83044219262008c013841f08420c2c1244fe58716002400380051fc9420618b80250012001c0028027066e41e6496880b060225647dfc38b1f3536160048007000a36144a88fbf20c13ee6498802500460f541858fb9082d3efe18b89310046009c7df8935067624ac399820d049d3efe83f889d1f7e41ea6c2d069128e0c5c49880250012001c0028027102e252c83c8d47121a0cd46c250798fa241e483fc93120fb0fc483dc81512b941e618b893100ba008c0138935067624ac83bc20d1a8e418c1244d85925a202c1808d8512b141d630b90738a7e1d7a837c7bf0d2a21da834d0690012001c002880112da24c440b8819102a252c4bf895d20de0c540798fcf20e31bfc2cf8876a0df00140048007100225b440c897f102e252c834881512ba3d844988215010a1a6c836c0f310ee41ae37985a8a0d300240038005100225b44988817103220544a5897f12ba100420180851f9e128434c90678dfe419618585a8a0c70abc1725061902e246282fc8770fc221c282ec34b20b703ac5fb505981d6177c5f2505787f621da7e3c8891f8d415615c82189e7f066479f5053821a03dc2ee81b0a0a30aec10c504f910a3eb2826c2190629088617589350012001c002890d105224c40fa904b07aa0882825c931061a0c54075836e84430fec499838d0442317a824c8892089411e3118844a08b0fc443750058b5600240038005127a37042de90051251410e2918554a083066466586b30a4a154a81fc76b115940f6405892ca07711645ab502390162562334c05b00be19a430886970d2a2d940424fe5901625647cdc637109124c67cd892d1262206c7f25015902225ea7dec68b1f7940463178848a00318bc2bc4e41873e39027f6c27b08251bf610586fc9fc320244544f9b92623f8480889291262002400380051fda3e6c808892920464004074805b004a008c80a503980b6009401185d9202b04647c485a2a00324c480a9000a06b1ccc37b5015a02224a481190350d2240e480a8938a073016c014802500be176440486690b2540567cd89352046250c0028009000e40d434888fb0c4a405480b503784ce0e2281ad035206e24c245cc8b9007d40de40d882512aa252c7e78cfca06b00240038005206a25627f6c5e51fd9235645888d4a06b24c40048007000a3fb47cd89352046250c4018939206718dc6255023a06625740028009000e408c4bf8687202224a481a8931103620944aa894b110621b47e7c7c31f9d40d62ef80250046068c0748118a0672084498503185661d82817c2670ecd40b629e85a0a0570af42065015800a002400387ff20292d961338b64a05318bc625502784da0e1a738c3a11ce14096443886c98c30c641eb8c60a047209c4984fc58052008c3a48fc49fff3ffc4ac8db72043188c625501f805200942e98592a03b06e45ab501b87a60e0a80cc80912b1405e6258958a02300240038005202240564b6881b1261404e1d18c48a023200c49c8f9b126a001400380090ffe25641d1893106323122689c5c71a25403e2ee85a29ff317d47fc4e5983a63962806c3650bee3fe474c8ee31f4b20747d24e9991323a627dbc7471f6d402e05b81d31721402610b86fea00f188c4244f018a6a1bfa1d4c3a91e0140161b08f50a00700a401185670bb6136a47ac8c111e93e6e4988f9b200320844ae4fff800a00240038ffd901225ea7fdc7ff12b13fe61b28f509feb002400380050bba17d42f8893d123624dc7f8c4651ef93f9640289549fc7200c4bd4f51804a008c7a84f9f8bea3d427cdcf9b1fc63f941f583f307ea02140038f9e9fcb001400380091fe23f8c7cd886f111622244a180171fca1a5c34a80851fea259413383890c2a1d9a7fac005000e00244ac89331ff224e431b8ff49ff300240038005102220344a089471fef0e646af4ff58012001c0028ff719d225027f2c943000a001c004895900b638046df8ff512663fdc4a08e9119aa3f927fbc80f19aa251a7facca307053fce13380849fe33e6c7f1887f000e21bc1f583f307ea3e7c0424421804a008c210841d022d3f8e7cd8fe29fdf109c3644fe3800e00140048fe31282249c02e805b00be21dc43683eb07ea222c43f888912662c8c4a18959002e3a444bd880d128e) (ReplayFast.packedGroup 6 0x256467488fd07ca2fdc18680f3000a001c004880912b236dc311805b109221141c5876907060e044b2813f0c22184c15985a10ebe14f404246598cb224c279fc009000e001445a8ffe964741a479f4927924e016c02e805f164600140038009101225641c5837d1092211c4b286230ed2185c278808505761d8279fc87110ee2224377874c916b0bbc49b80b10012001c0028fe3000e00140048805128222d44869069128e1c047d748b5a0d2251c003800500123d647db891920f2005a177c937016241a44a38009000e00141778955100a2504401893908ca22d44a18ff918ca246a45ad069128e200c49c8465000a001c00487ff201a2562244c63719a9117602d8005107e110c0bb905285df02c48418937004a00240038005004e0bbc244892d10160c04408895912723efc4a1845d12c9122649b82ef084241a44a3871903a6122436b9069128e074c3b4894f000a00240039069128e24dc232897b0e32418449b893100121e9c73186f703ea089c11582c1007a34e449486598bb23e9a244d069128e074c0048007000a39a47598769129625943d38e630dee121c0fa84ad044e150c16087f685df41a44a38009000e001400b82ef12f612243b5901889130024003800520d2251c38c801705de25ec4088cab12810bbe83489470e3222b483489470012001c002876b12b2202c7d78940816341a44a38009000e001432c89391f2a25b42448017016224dc177892d101640fc4ac40b1926a002400380051f2a25b405884891f5a24347ed895d210a00240038005002e0b2c014802300be22d426a84d70a86176c2f18f73128615b448d87a11dfa14c468b48b58012001c002849920c112262448933126a001c00280091f1e25041c69069128e196449c842112620bbc4b08f3f1f720c3c1868e1305e624ac05b8209116a24a27dcc933126a001c00280091f1e25041c680b11f2a25b483489470842008c01383d51e9e24ac12982c108253e3e02e805b004a009c180880b079d3cfe0588009000e00147ca896d0052008c2ae84d5092a4212244c0b1005200940118009000e001401384890602250484b897f05de258480189431e7e3e3c2ae849509a93cfe32c8939126a10844988f3f061d3e3e49883f907ee0212177c0b10012001c0028f9512da196449c893520d2251c4988023004e1c642328ff51256093c106825312320b045c7857b016e0bbc4948fb91f1d425e0048007000a3e5440c896c891324c42448fdb12ba0fec43d830f10de21c40c28fb4a12b207c49e4f3f92620024003800501b203ac79f891aa0ef0664080448989123f6c4ae4489800a001c00489590cb224e42448fbf12853f6e0048005000e3e54744c81512d922d607380848913221c7de40b18012001c0028f9512da009c01280b1125a0c041c5880b12b2259432c893920d2251c423876b12a2212431b894308bb00240038005102e206440a894b12fe2574343888719ed02c62108009000e00143809069128e196449c8935123e00647ed89511d1224ac3a48733126e246423286d5171e0a0c0e6857b016202dc05c84890a02141c22e84b3115622d401f4489924a247c00c88b118ba22dc455803f091212ba744c70120d2251c0048007000a074c7fa89610e622464759846708be41a44a381d3124a247c00c82f51c8202dc7444ff5a0d23ebc4a34fdb8842002400380051f2a25b43809069128e24d44988fdb121a074c1658e13044e23f40fa830d07f641ea7edc7d10012001c0028f9512da4184498805d0046009c83b4f958012001c0028ffb1fb6250c0038005001220144a089351f2a225c7d5d095002d3e5621089350cb224e47ed89431f2a25740048007000a3eac4b085f11f4a20fa7d5c9350cb224e47ed8943000e00140048805128241a44a38ff520d2251c2328007000a00244028941107e42547d58950a12b41a45a789469f2b001c0028009100a25041d19069128e220c7fa883f1f2a2d3c00b4fbd92620fec437830d10e20aec7de50178c6e34ca6eacdd510e13f6e003800500123fec0038005001220144a08659127240cc49a46599006001c00280091022250449a8fdb212a407c3118659202d42560048005000e3ffe842896c9fb70024002800712da3ffc48d893512863f6c0038005001220444a08931212a0c3a7edc943001200140038fff123620444a089351fb642561ea880912b20e8c6d14fdb92620014004800710223ffc40c897f01e6246c7ed9018a12721ec4384fdb800e00140048941126a017402d884107a63f6c6df8c4a9fb70e8c4a18009000e00146d18965212623f41c08267010a13c43478fdb1895424e02d800506e20f745e7813d12ba188c5ee4fff9ffe1764842c81912793ffe0038005001220444a085711ffe24d2210c009000e0014210897b100625b44088941210a0cc449a50858012001c002842112f6200c4b6831710224212847c885210f20744ae5051926217947d34f8f92620c3c0758bd7904624f2210c007000a002418b842112aa20144a0893117ae2574843897707e222141878f8f12360ccc495908f030a21c27c7c931062e001c0048005210e25dc1f8830d110a3e3c847886f1f9f001c7e79050a12324c47c783f1061e221402e883f021a21bc2218fb51fb1423e4988317000e0024002908712ee0fc418688850412)))) (q (q (ReplayFast.packedGroup 6 0x88e00280070012256417c8421004e24c4021892d068e25b483489470686243438d8341126a249400c8965074a088c7b8898f108e1dac3ba86d30a4622c449b8907007a39ac82184ae8a4702c44a58931004e010c4968343068241a44a3805d0ed21dac4a887a70e623ecc6df42238012001c0028959004e24c4021892d068224d41a1890d12ca02c44a582c1059625443d388470ed2088c6df896084470024003800512b2009c4988043125a0d0449a834712da41a44a38343121a1c6c16583a504461b4c73584af0a46405483489470eea0be4021892d124a006442488b50c823c4c2aa43a58162252c0048007000a25640138931008624b4210834712da41a44a38343121a1c6c4b288470ed21dac4a887a7074a0b0436c8dbf126e119480a4dbf804e24c4021892d068224d4058894b0e621fdc2a185671286066445a86b2874b41a44a3871b0012001c0028dff044e25840fa8c1485f300240038005004e24c4021892d20d2251c1a0893501b625643bb83a5108d036e81e8043800a0024003804312f603f406d82f9203134263d3875e923f05f407b42f988220bac058894b004e2d3483489471262002400380050ed625444b287a705f2182e3998bf485f3200c1b740db800a00240039069128e24c4013842112ee0d2448681d305e200240038005008625ec0048007000a25dc80c84210012001c002802712620d344b69069128e0d24486871b03a602c44a58d7b11fa0f9436b80050012001c83489471af623f41c5876910861dac4a8896507060e043d3812304ce1d7c26e860b11f604e47e54043a0d2251c0138421126200240038005016e010c4bb834919422432021c0b720d2251c21082f9016e41a44a38421194202c44a58421125602dc8348947124a00a40118009000e006400282f51ce207342bd846708ca117c458896101b622dc39c897f0086126408384d70332176c4a140db924a247c00c8c5d116222ac45b80db1fcd0be61cf81d505f12f5e34985a288bb12942d440b18012001c0028931004e02c41a8845c816302c45eb4bd1a0d2251c0e98009000e00143ff8bd112b122d60048007000a18dc80a40b18162421a177d0691942251a058c2ef1a1224c40048007000a243445a89350dd2108402e83fb0d2202c443888770f423ed47e78017062a03ac48d8e89128636fc1c58f6d056e0214837826c9d1322d449a9069128e0024003800510fa25643b58d449a1324c40048007000a24340138d09125a0d1c22e4dd58d76186a6dfc009000e00144868199131e105416583d512a202c47da88769a1322d449a8d0912650bbe013842105de36fa5efc38d17be24b26dfc933126200240038005102e25541a383531006250448d89391f423fea684d0691c26251a5efc009000e00141c9902285df24c417783fb210d0bbe002805b0dd202c409f8009000e0bbc5ef894085df0014004800711f6202c4ac82ef07052f7e0048007000a2434013842120d2251c49882eb03a634241a98803123624e405b8bdf05f1342645a86e9000e412c6848218916b009c4988009000e00141a6845d902e25b2177c38b1092188c6df862f203e25ea058c931000e01fc079904c80bf03cc18a4027816224c40048007000a0bbc013895d07e20c3c186845d116a25b46ea805f10de21c40c28fce80bf24c41f88009000e0014444888b20c23b8c014802300be3a2443b86f30f8615b426a4e898b3642126eac0b11262009c4ae83f10012001c00282ef08ba22d44b6830f061a41a46ea88890e9e08543778877030a02147b090849bab02c4498802712ba0fc400382ef08ba22d41868e8912a21cc46ea4e8992620fc418690690fa21d3c377886e916b001c49883f1061a221445a87351bab086415d886e916b221449883f1061e0014848883f0bc2375222ec9310162009c4ae83f1061e0bbc002845d12aa1d2c8278d7f1aea375222ed0810161009e1778009000e00140138f8f0e723e8a013c8b520d2251c17780b1084224c402e8009000e00144868e89002e1dac40e894b004e25544028fa51006250449c8d7b11fa0f945fb830d042a0b8c22e889b12863ee631b8844804f00240038005121a41a44a38e89002e22d43b58025004e211c1c583011f8625027cacf9504313a2617780b10012001c0028e891d32178484a4fb78c6e324245ac0b10012001c0028959116a25743ff8e889f1f24c40118009000e0014013824f041a3e8a45ac93107e233cc45a8185061d22d649883f119e621fc186886f05764232177c009000e001445a896d05de4212493c13d0c350bbe49b892712720bbc0048007000a22d44b680b112623e3c7d3907b00120014003891b1262016c1f8830f061a03cc7db894303623ee44ac887f10de110c11c8fce9f7341a44a380250012001c00280270c6e3efc6898301016e25027dbc9311f5f0fc47ae4f8f924e00240038005116a25b405889311f1e0c3c0758603102a3d744ae4f95857640c27c7c009000e00144b6907f01613cfe3178576924f0bbc0048007000a22d44b680b112623cfc83e89269647160c30d49279f1e174c0048005000e1964498805b061e0c34079859b03622c8c80c8009000e00144208f95071621243118dbf124e186a7cac43f08761fc444f4b2392622c8c1864f8f800e00140048811128224c46db86231012) (q (ReplayFast.packedGroup 6 0x27ac04b809300ea01cc03b89cb185a31544f385dd0d8e19f44e7862f1a16339a78cc7690ebd342e7c889eb1a163c6262acc551f5a275a7d9c76b1ea13eb64e58fb31f5a30b44e5809701261b1c2ed89c3196a3e444f58887207e278a62ac9ab18aa3eb47c889eb00ea01cc03b881513de222c4df880f20263ae27d9c68719693eb67898cb49f570e4c4234c5593560cdc62a4fa78a4a14ac3ea4f919f2222344f3887d19693e9640489c69f4713cc30b4b378e5a2cda7c8cc95196a2064789423b8dfe1bd411d87549f1f18944e74f8582760e1a7b8c46513853da63b589e29eb3241c2a94f5380ea01cc03b86370c5e274c34089ce9ea318bc4224f238276187a66fc097012a337a62dc0950126316a78cc5dd192d3c4e4e586871e313b8e22183eb07a13aa607d81189d130e4c7364e8387460bca740c811138d39b640589ea9c0f048408f80a301f538060e98ce296af07345ab4df5901227aa6f9c4d91ef2136a6f5c2df0fe937661e382ee9b7f0eec1c04db7862241541874db184d21d9248bc3b70772019a459c8b3122d2d7e3ab829716be148a6ccc3fd0f8221da6abcd570c2e186c278813912a235a61338381057a1d826abcd5704ce35a430a84f10706061c4a84d698ebe187c29f813912a1355e1c386150ec90e7642288490ee20e7462e4ca78d2604dc30d4c6d8d2213d2627c51b02ca019a5fec15302792f7e2b385e70d892f463998ba984161bda2a4c77518d9052e2a486ab0d5e15140a588bc96cf21fc5f889a712a22d8e34d8b6187ea21c24d3c87f12bb1f144aac3f310dd25464db800d0016003c4b8494f8ace227436749438dee250c37a494b892600e24a3c7310f4e398c37b89438926084c01c493d9f22186a49cc9ab001a003c005891a926f2b4c49aca731dca2a2a499c825159d24c61f88d10925b3a1c653478f8f1e313a002c0051ed124ae0028f22925300147a94925800a3e1247dc0051d0122d60028e6c909f00147414797800a37d23c6c0051c0d01ee002807a8f1700146ec46d3800a37ca334c005134d01e60028078806b001401a407d800a01f201bc005006d197e0028dea8073001401c4659800a36c22abc0050f2d149e002865e8a4700145fe445f800a3662210c00517510e960028b6680cf001403342f9800a2d82177c0050f15088e0028b628443201c4f541d182ca05641c241cb8a3211fa06fc5ed0231036e3d086fe816309cc14d4085851209aa02ec15f0361016e18f82f080530e8c427402588ce117c3c6402383a2072c5ab401981be0402004c5f11d31001e3a3883e800b24c40048007000a0064014892d00460d1c1a2896d1236172480a4023805224b400c85ab126200940118009000e0014402881112da24e42e485b112523aa44bf4029803216ac0048007000a00a418b805b12aa01744948803127202c4042896112863d4449a832d12563f143a58fac80bb017449e805b12aa002400380050b663f8a02ec05b12aa0c5c2d58009000e001440190511272246c058808506660cbc4b089431256355c4bb405b862e16ac498802500460024003800506620cd419b8977125624a47549004805300642d58931005200940118009000e001402d805d12da17142e485c10b622584494894312fe03ac08c80db129612642d386b709a5036e83489470012001c002805d12da006402d85c9125224c42d585b112fe3e9c1a7890d03a60bbc2b98eb280bb016c00c85ab126200240038005010a250c02e892b1eb20d4448c80b112c23f143a58fad211e20fa042c9310012001c00285c30b5a24a44bf835320a1017602d9069128e00642d58009000e001402e87ff12b2021441f80b112c23e944ae8d7b1f7a23f2058c5ab1262002400380050b8e16bc7dd8928810b002400380051136225c7d5893480bb016c4988009000e00141a9834d123624d405b8bd080b700140038009003225ec40489590b5636dc311884500320014004800712f6021440489590b5641a44a389310ed6254402d81d312563f1449b880312da16ec2e8897f12520d3c32c405b800a0024003897b003216ac6db89651012256402e805b12b902164988009000e00144a1880312da37042e789290cb203ac1a5903880bb41a44a388410ed6254402e8b93126501763d4893107f621bc43b88870cd1016e40a880312a9009e3de8fc88033001400480071262009c00c892906a625b483d80050012001c83489471262009c00c8929068a25041a7890d03a60d2c49a835312da317c47e80b11296017402d83fb010a25443d78bc710ee21ec1e98f6d17e638040c0894f12620fec7f94085800a00240039069128e24c4013801912520d144a0834f121a074c1a5893506a625b4210871b0596089c110908480871ee4437401981b60062020c87b10dd00660208019129d01061d28005000e002442289588033002400280070a4625841d28043125a088c1c588111272009c4988341126a2f7c47e8959074e0be41a3896d20d2251c1a1890d0e3602c44a58925003222d4317863f11f622c4483804119ae25443d387311bde1bdc24b8305042a35a40424041a0d2251c49280190aae01042938d448a470e94021892d102224e400280070012009c498834712da41a44568946874b010c4968223102224e4002800700122564834894710862594641852312c1) (ReplayFast.packedGroup 6 0x17f424184da820304044ef4173997e26da080c80313ce03744e18fff020220244f58c9713de1ee4368807500ae01dc02c86f51bde1bfc39c89e31b4e1e7c3b584f50ec23eec74581c3042e211c1c58bf2820320244f58b7313a6025c048807500e601dc23784931b72115427985d509ba273c4e5867101ff18a430340dd81ba1b4468c8c9713de015c02c84a902e604044f180ff13ce0b244df8463135e1cdc0dc879f13be12ae03a805700ee01643dc87610ebe1bdc37a8453040e3a2c25188f709ea04ec5ee446386723272164c0ff13ce118c1648cf9037227aa231cc9713de221402189de859303fc4f382c9135e325c4f78ced136e3234442809501260fac4dd81b913d614144d983590737358422242c98da2025404880570e6e0d8c7de8fdb04a507f674587608373325407fc0ff037226fc64b89ef10fe277c49880428373325c4f780ff16e6274c08089e30a9e173403a807300ee066435986b10cde06e43b489df0f721d8443b83d5125a26ec4048b411f1e271a0dccd1116e6274c08089e30a9e06642e681730d6219bc64b89ef01fe1f543d0887707aa0fec49689ba81ff2dcc4e9810113c620a42a781730b9a325c4f789eb0ed603fc4df88a903321f5435887a1198d03fe36888290952040407f8755192e27bc62c8d1081ff04044f189eb0ed61b4402b80590f3e2dcc4e9854f02e612a468c8c9713de01dc3ea87a10dea03fc4ef4101992e27bc3d7810113ce06e44d7873317ea34420dcc1730372325c4f7810113ce22244df833d10f627ac06e803d0456074c4d981fd1d010aa646088d1017907f65b989d30b9a422a0dccc9713de04044f387af02e6037404b80950ff61fe43998769135e0cfc01e822b1c0222b44e34173992e27bc38c871513ce278c080c88118a9037664b89ef03ea33144e180dd0e021c5468e86f681bb05cc4db81f509561bdc06e872f1036279a06ec9df198a07d464b89ef09561bfc68c807700b203743b480ff8ebe1d8422984a309ea1a447dd861a81bb33144e18b7313a617344f1854f03ea12ac37f848702e626dc6468525095a11944e3846308b61b4437b8755043e1ba44af808712461f543ee82a901ba06540dc81fd11ce22c4001827d1eae338a06ecc970dd22dcc4e98cc5138617340b989b713c6153c0fa89ef09561bfc2438c8d09621f5415480dd095a118c16489bf010e248c35886b3020219bc7d3814f10da21dc3d2887f07d6244c4f589bb11620e6c42340dd96e6274c4af808701ba03fc3588fa711661e92164c7dd13de1ba45b989d3010e248c0cc82c90d621acc3378fa710ee1e941ea89131fc61052292c9e316e6274c66289c30a9e07d425586ff090e1bdc2e687371bbe26ba255cc9719ea27ba0b9cc9713de33d466289c302e6279c64089af007a1c745b989d30b9a07d437f86f7090e1cbc71689e282e705cc03b807500e612ac4df81f5192e27bc1f8830d06823ae40e9821f1e2633144e18719105203f428289bb0a4a10cc1da8bc713d63da436b4525992e27bc1f883150da23464039805500ee016462d8f6d0706340c444813f01ee1d5434886170dee33bc66745059af63c1c7d289ea895733144e18173007a087c64b89ef1e2620a45b989d30b9a07d407e84110332041406c831506220f541fd836f082a3a244dd4173935e07d464b89ef02e626fc0ffc3f1187105ce03b807500e626bc7f28eb9192e27bc7898cc513861c641818b7313a617340fa86e912be021c491819920060c5406c8101020a247405b89c71bea0a9c0ff88e711d6232c47488f111f212ac0b983e300e20e3462f852b0a52149420d8c6b095a0b3428288b089571c645b989d3010e248c3588edd095622fc0ea86d89beb2dcc4e98199082a0e8c6fa500396e6274c1ea83fb1d0e26ea7f2cc9713de3c4c5b989d303ea0d0c18683d507f60fc44dd89bf1d7639b2789c317067e0cf44d78fe5137d33160fa8cc513ce3ffc64b8f1313dd3ffe24c8c92991b0c741958c8d136532fe413881b139632fc4f34cc5992e27bc39a8cf50ded30563d78c14992f325c6624ff9812a024c1a483e50875325e64b8b7313a620744ed87ff13d633e47dc4ff58e5e1bd27f9c7690dad3f9e07b8db69f9f2dcc4e9807500e601dc3378673139e3f3c30d427f84fe0a1420d45018a0e14043594fe382a222c27edc80503e13f3e2798fba9f97084c0f981c49f8b271c8198eb899f31dac4f1872f19f13efe0df81ec9f7b02540488253037e09427ddc07300aa3eec008826902793eee03a805711ee04ec1354fb588a612927d6c637179d06e60dc86d69f231ffc4f54c979006271a5b9cc9716e6225c4f3888719692dce4f18f9113d63eb45b989c700ea01cc03b8811101a3ae45a789d69f5b325c4df888b113634327a9c0110279325e5b989c7192e17a42e98c9313cd3c6668180f6993b00f464e4d0b874e339e320884888c318fc230857696e7339c4f78cc516e617d42b88ce713de20146828353104226da682c09301220154090811f01460352673cb7319ce34146854f1399ea1bfa685c9cb0bbe025c04989cb185a1a1c3634ce796e6325c78985f51911331e337886c993f181c42284dd1e31315604b80950f5e331a5b9cc5513563e444f580970126339c68589ef1032279c5b986cb1ea6327a685c81f18a9339e6828c559f22))) (q (q (ReplayFast.packedGroup 6 0x1dc02c881b102e20644db89db13960fc43dc88770ebe2cec63641fd81ba271a04acd1f0c2d024e459803f13ae201c4f583ad0ed22dcc4e9880d138e18dc40089e700ee01d4039880f1d72025c04a8c4b137e024c4f187fd111232d2049c03f13ae201c4f5880113ce01dc03a8073101e3ae45b989d3101a271c31b88b3075a1da43738c4b137e33a44dd88f5185a272c25487d1199a277c33784ab11f20fac43881fd0702024c4c341fd807e275c1d687690dce071c1c584331faa016c4d589b701d607f247cc07500ee27bc3e787611f9e1d7a255c03f13ae20044f3880713d60eb44ef876911ea30b445984a911f212ac65a48f9807e275c40089e7100e27ac40783ad13be22cc3b486e7130e1d843dc8cb491ef00f419c822e91eb00fc4eb8801191123ce1fd830c91e303ac1a28310916722cc4f1803f13ae1cec4f38727195d22ce01f89d7116623a640089e691cf00fc64548b396e6274c01f89d700ea01cc03b88b3137e232e40389eb101a203c7e248b38bde27ac4ef8b7313a600fc4eb807500e601dc406880f138e3ae431b8cbb19d219bc4dd8cb507d621dc3dc8cae81272dcc04a80931ff210ec1b08d0f1b111e96009813c8f1f27ac2f7c03f1209141604b80910bc6136a1d6cb7313a603747dc89c686b702dc18e82f282030e4c4cf40dd807e336a043c7b913dd01560558106807f00fc401808713d600fc1ad807700ea01cc0808eb900aa03744d58b7313a6271c682863706ca00a44df435b807e03744d58b7313a616ac2f785f7138e422c4e14101900a00fa043c7ff007d015601f805502023e4202ac03f192e27bc43c88811ed227aa01fc0dd1356279c40d89b71032272c0758c9713de00fc043887f137e21ec4f1805500ea01cc03b835b062e0d141a78eb9135e074c1658c5f044e26ec0fa8d1486b703744d589e7103626dc40c89cb01d600fc64b89ef010e277c42881fd80ea015c187831110ce0fec0fe41b9838207b20b9c8f50759021e01f89e701ba26ac5b9807500e601dc4f580870fa21dac45481731d7206e41b08fc3135d06e601f8b73010e1f4445489e701ba26ac0dc881b103226dc82d89ca837301dc03a807302e63ae404389eb0ed63f344dd4173810e27ac3b581b8810f1e3c4f189eb06b6021c01f8c9713de22244df89df02e603744d589e70a0a1e943f087eb0ec21b4402b8849179e0e2c4dd826903da0c041a28d108f4b03744d58b7313a602ac0668c73138d0d6e06e89ab13ce1e3c28289eb13c605cc02a874906b6270c0438849071620444e38b8f08ca071c2bf80ab06011e3e01f89e313d605cc64b89ef111226fc4f3807500e601dc75c833107460bc40e989af0e6632ba2fec2690ec105ce64b89ef007e22244df8173169a06e44d94173992e27bc04b80950ed233743fb405593ce325c4f786d10e021c1438c871313b6270c4f18b971ffe398a01fc9e7192e27bc01f87010e261e3c0b9403f93ce00fc4f58055020206e2282cb7313a61704740408796e6021c4e942cd841a0b26075831083732dcc4e98845010f18dc740405593d6040403a807300ee3ae402a8b4d137d015664b89ef00ee01d40398eb9171a27ac06e89ab00aa0d8404389ae80ab0254049805700aa3b8c22240878202325c4f78d7b0372211a01fc9e700ea01cc03b8d19007e270c4058eb9010e26bc0e982c9059a26dc02d838b1fe62172166c0dd1356325c4f7834b18990b2603b807500e63ae464b89ef13be26fc40d8e13136e26ec1fd8043195d021e06e89ab010e0d3c6884087992e27bc03b807500e6202c75c8b8d010e0b2440482cc88c7081418642cd81ba26ac682810b0622083465742c9815601dc03a80731d720254048805505ea071c12982490e72202410e82a380220352043c0dd1356024c04881210bc6324a01fc9e716e6274c2e5850513c6153c06e808700ea01cc49180771012202c4e38eb908ca12cc456876f171e074c01f88b70c6a15da0b9c46313c5040664b89ef0ed6337c4f140dd81ba276c64b89ef0202278c164817305460b34440888913ce1c1436b876913be1ea43af8ce3137e0cf45b989d313d601d4039805700aa01dc17583d30746016c4db8c4b1726400c31489bb10ee273c292c61507050b3664b89ef19be38c423142a382e627ac164810113c6325c4f78b7313a6021c03a8073124601dc401881113ce3ae419b81d303aa3644292877519be22c444488f3137e06641d1841508360a8c16645258a4a278a295c7a9111214a61f5886e8a4b3f344238b4d13760e2c4df888918b50b2608089e3192e27bc64382c88a0b325c64389ee8593271c08089e3192e27bc4f582c91102337c23187010e8a3dc436a4463992e27bc3688097012a1fec3d48c288593271c5b989d30c6e170c08089e3192e27bc043892313ce0b243bb877519be22244df8d0b1162241c641904085932dcc7dc89d282030b24401810113cd0b260b989eb138e2dcc24489d2837326ec1c58c5a82e73254080ccaf01bb05cc4d98e6d16e6274c06e89c303721cc44f181010912271a0dcc2c9020203744e18c9713de03f43688cf503710b2664d817381ba270c16489e708c626bc640817288c7040462189c68593325c4f789df0f7204044e380dd138603f43688829066e06e439c8f07135d06e65b980970122016437a8bed0926) (ReplayFast.packedGroup 6 0x278e3b58ad10f522b4a4efc805124628f44018ab5104a29644008acd061a276e1a88353143e310c4ff492390e221bc41287ff13961f04589886f05761edc4128803100220144918afd15822924532830d06a20d4c4ebca2b13a7310c50549cb807e1a6c705800d0016254401b80350629248e3e888710d222f8c43788251006200440287c10576372c4898a5d15d629041868b4f1c7d244e6c388448f93037456787c9122621c434d88b5123f1f04582491390022be43ff8b0b100a244c52247c990022be43ff8b0b100a247c52240dd9002201441180dd148a2be448f8827104629844018abd100a291449180dd0f9221c44e58b070f6e22d40c2830f06a60d3450389bb1525272e41180dd1246209c53087c910e21e844008af910062af43b5848915da1a3445a82bb061a0d441a68a271a8a2a4a3e4c803157a20145228885105e2a4c186830f13760aec50380e711691f1e3b58c528ccf1f1c04187c88cc7198c0318666938f1c5463449c38e2a3302011c01f0045009600f8024937f252472949bb865e404a4dbc32d1c8126ce2df8e5a935f14fc6f849ab8e4a37fa4c1c7b317a105c63dc86fe813f05c404f497785663a2a4afc5351f6902160e080849263029c7ad4923904623a4491492d88ae1342491c823100a29144008af9075a037448fc86f122722144408a93169e2c1a1d6c805100603744118827075a298455e8a45080610041fd8a7b116a244c48f8b0717061a2c7488aec923f208c06e83ad104e29844028a4507e22a4c4008b4f15f1247622b804509ae14bc26d49138806100447cc8b511d31efc58248b5807e0034005800f12310eb641383ad116a239e3dc8a62916b201441383ad1466200c52b880114be0f5406e8595116a239c1fa83ff02f2061c0c18a531a8221b4441882f105a2974743898313ea02ac08d48e78a0a02441f986f714a61cdc1d189a3142922d6401882714ae200452f80dd11d2299445a886d1106122452e48b5904e1a2c34a8a5d1b0e33521d6c3d501ba100c1f8840107f60eb447c88b50a0a23a4402880111ce29245218a35120b1dac7d548f9807e100420187c30bde002c048883312520c42473c8010a0a23a447c88e7144a29e47728afc91f3200c6a88a1d14e223d61968d7a91d32e0c397853b0de9239e40088cb11ce1bd429d84971706286c3918cc11455239e380872f0e6a28ac6608a1a91970e8c4d148b59006200406e8a89152207f43e188b50dea14ec24b8b830e462a1c6608a96916b1f0c4008a9110062a2406e882b0e6a21b4543868b0d2a11942d78a8f1b0e15da0fec03f001a002c007897681bb208c413881903d607f406e88010ffe20145808b0b149a22d41f888cb153522d63ff830f061a085410988b50f722c4a45ac03f10de21dc41581850dea14ec45a48cb88060fec541838d075a268c51746e5983614122f7c03f0f86154404886fa875b00fc106873711cd037601f81fd1032209c0f5882316122c74403880b15fe292c1d68aaf0bde2a64372840307f62a0406e88cb145a1ce4473cbf50aa21bea465ce1315fd22ce3dc876081bb20641fd8a811532208c70980dc8dcb206441381eb03fa208c5848b1d0bde2a6418686e501b92156053891e8bdf00fc4d383f110fe33cc187830d10de06142f743ad90322c744058a4b10122b0c4038aff1cb20eb22f7c2130f8622d21d6c03f10322c744048ac3100e2bfc232880b1496208c58481fd104e07ac51680dd1a8e0c4420184011efa283407189290f861bfc29d853510da21443af8b1083fb206441381eb104616541d68b1d100e20244058aff1586292c0fe8aaf0bde0e2c42a8a2d01ba025c1a48a99071a2a041fd8383062a05f478c4855900e2bfc4048ac3155e202c72c8a4a83fb20644058a4b100e2bfc4118b0903fa22cc1a58a990dca0fec7098a808dcb20644038aff1016292c4118b090dca214442a8e1315020e0c58880270f7221dc3af81810a6e1412459c21f10160dbc1f8887f0dcb010c58841fd807e20644058a4b10122b0c4118b090b2a28b406e80970e72283437d86f70aa2100c0fe831510fa2194429817d15e6186c5728625192117be18b88190b2a119465b8f7d012e2832282c03f0016003c0068658875b206441381eb1002200c3ff834706a20d4c110cb01158a29345178c43141d07f601f887110de15443798185062907ae53487ff14cd0376516820d1611025e1a9834f143e20645164091807e2f9a043c00d116901de19684a90037006c11740758b824032039cb2100af207c56b403f80ee01cc03a8b7313a600fc4eb88e71d72015c403880d13d640cc4e34057807e275c02b88e880b318dc72b405783fa26fc01f89d700ae26bc1108b7313a618dc688807700ea01cc4738eb919d226ec6518ff880af01dc03a807311ce3ae45b989d3066a22cc2f789eb01ba271c2e08b7313a60eb43b480dd138e18dc10f803f13ae015c68086e680af0eb43b480dd138e239c02c89c3007e275c04b809100ae01dc0e386e503d6261c26a801513be1d8446589ab0a0a272c253881f010d232e03b807500e6239c65e8eb8916701644e1803f13ae1cac657478f86820fc418644ab874610ce18c82f0812718a45e7405996e6274c02c89bf007e275c03a807300ee232a02cc03f13ae20043c789e71a1a024c1d6876913be)) (q (ReplayFast.packedGroup 6 0x3a2e527881d14893a2614382e09d0320845194e6d807e1adc0d5845f0ff1396e1048c389cb31da44224d198e5e37fa660ce01100a1ffc52688011486330468c8a4f10de2204720ccd51491346670088050ffe29344018a3b1002290c40e881f148a28f47758a3908ca39645248e411a3229042df85769cb31c546694cc1900a1ffc5268803147620045218e59149e207440f8a45147a37fc77587010e5e28e46608a489cb320143ff8a4d100628ec4008a4301ba37fc39787351492270c51c4e538bc2257a718c0ef026e02a268cc8051a3238c451e86851d713906402881d10422914519872f1c7f085437b4e01900a1ffc5268803147618dc7004e31900a34643448a3c9c5b0af440287ff149a200c51d86230c5e37d451f85390c3605fc75c4d038bc2340a700ca410c5e346451f867d147937fe0c386f70dea14ec0484df5900a1ffc52688031476188c3178617147d37c601f813b026604e427884eb09e63ae4033894104ca377c3b082bd1bf20a541c04ddf807e13cc27581330276019c5af807a9a33200c4028a3b0ffe293468c881f149e220c345868d0d0221bc75c8a3f07fa0fcc3178a35179e28da6c4cf9d0ded347610881c49a33201468c8d1d1b0f207c5274d1d8a7e1a343e28eb89a3320144118a449a2313cc2514d0f807e1d142b385f11d321b141b28363008e3e0426c844f184934363a285f109a1341628684f69a072d2c06e4d018b5a19c43554cff94fe29e450b87c714f533e653c81d3142d33d618c832d142933be0c1840499db188430b81590279338e2688453094d337e030866c99bb18dc4254cdb94fe1dac53c4ccf946a00a45364cc7814e04f2662c03f10e224b44364cbf8ed6290c6258a90996b29246258a96995f1c5423285bf19fd1c0e38387031559327601f800b1251326e6c38ab90c5e2b6a64bc0e501aa048264ac4b9097a1472649c2630701323664586210c2e0564289866c991714b4284856c99130f34310861702b2145c3364c8784120c32640c0b7065e41da636c1b3036a056c022811c98b700fc133852298ab05841e94c4d86a20e240e18218985b06144f54c2b88022f9a614c69918371efc4364be78f8221ba5eec365087d2f463ff8b12971b0af43e54b738d322d0624a85a093c7384c51749df8ffe220c43788710d161a344ed87c11625276e01f800d001e002c4ac491d89ae136428884828f93220c4ed8be281bb1ffc06e83d5075a1f2456b8b0b104a29a41f883fb123a2a6c54189df15ea220c4ed49df8d3220143ff8a4d13be393c49149df900a1ffc52685e512473a1c50747c981ba200c40088050f92248c34c89df104a278c43687bf0f6a14f42d085e50bc22afc6e58b411b5e2bea5a0ca55147227ec1f889bb150d278e34c880310022014442888110ce20b42d08535092a27bc4f18abb158228ec5a78a8893c7278c6d78a431522297c4dd8e4f140927be3b4875f1b95278e5438a55147226ec72789fa93bf1f2449186991006200455e8af913be22044168b070b42270c24a8aa893bf277c5498803157a201452287c912461a64436853d137616842f28a0693bf00fc4008af910062af43e489230d3222147b2886d0bc21ed455489c3160d248e3e480dd1246277c54983f507e622d24efc80101ba1f244918af910062af44028a4507aa0e8c4ef888110d220ac417882d160e168c4dd8e391386060c5038a271552024445a8045055e09424efc80501ba1f244918a4510062af44ed903315d9276e01f85dd0d0e168c43685a1125b060c5c24923923a200c40288251466295c4918951057a0ff4528892d14ba1a1c441886c925b201451988031d22295a491c3f503061a6c52985a30bca277a48ec03f08061004048800d001e002c32f8929106a0c423e4c03f01ba0eb4567882514b2100c20087c9001a003c005897e8f9303741d687c90f7e2b423e4c0dd075a200c55a8805147a2b3c4128a5907e22a2c1fd8a730f922004566886d170620ac4168ad316e630ac4e189bb19a62a8448e89fe8f931a2c7488aca81bb200c40087ff01ba1f244918acd156a2b5c4ed853b0a7e14c44378881105620b45698c2b138624b24edc0dd0ffe1f244918ad710022b34438887711062204415882d0f4214f429989e315962b4c4e38c2b125b2a844968cd292471a644388877105a40b23e4c0dd10061ffc40287c9104a248c441882f13b621dc4f78ad715ea2b145268a690d22390c5738e5d141d27be01f8829100a200440187c901ba248c4418885110220ac4178b4113b621dc41689ef061e0614043820f04122e345e88a3d1492290c51d8e430b3e1c0c4e1804719a628e422b84d697a3200c4008b731c862d3450c89f915222e5e6218a88971b1da47ca8dca96e72b3456987c7143d27be4128a5f146629744f78a64968320941868a5f1466297453281eb13df295c52986370ed600a24edc923105a20bc4158881110a209440188010ffe201441487a110ca276c4f5830d14be28cc53281eb14ae254452987030ed6270c64282b11376295450a89f5008a09424f5c2bb010d276e4ed8ad714d2279e07985a293b7276c2d180f301d228cc52b8a5313bf26ec4fa49db94b22ad451e8a8b061e039c4dd89fe924720944018801100a21bc4388923159a296455a8a3d13be0aec043818513b60c3a043c03f010d) (ReplayFast.packedGroup 6 0x23c4075821504260fe4048884f11f62ba460c8ac70dbe25a42d285a90b56177c6f68af7215b115c7c5c6250aed1b7e47883451c860fe410a88fb07ca083407580c11d0a16942d480a90096177c0978f8a87730d141fd88f3061e390c07380e3159e08546a38213010e00d424e87c320ae21bc37a86950d1614dc36f83b7075e0ee41dd813f11520e246eb826c8dbf0d147b68bf3027e0184064826d06021d7c36f81eca15729742e98d3ea1530ab417150a786962fda852cd2b10de1ed464e50a38fe21fac14d50a187860f04033509f8c36185c09984eb00cd42761a98351008d426e1de8d96a13321f45f15097902e206c530432b865627e419289f486570cf41958a529edf1b3c7b786c4a12b0e2c1c68bf314f534063128d00a123202c454508f88023e9277ec2cb1df94236132800ca10f1bfc37b90858e56128a841c7c510dd42061d983b100cd41fe39586e4a0fb0efc1de8066a0f70f941864fed85023fb283cc25d070141de4378871056e14fc0054fcf86fe3f3a6eccdd9144a1c4457c4dd98e0a1c6c513403f807e37625afc03f16bd313e01f8c4e800b00fc002492b807e24aa494c03f1251249601f892491f700fc47d484f807e213a3cbc03f0f2d1e3601f878c8da700fc369400d807e0032005c03f0015003e01f800e9c1700fc7054557807e155a69bc03f1a6d149e01f85268a4700fc291445f807e117a618c03f186130ce01f8c32884300fc21043a5807e0e922a8c03f0aa1011e01f8046809300fc0244b85807e2e12033c03f00cd0be601f82f885df00fc1774223807e088a838d07116021ffc57f5071900e200458e506997fa292c4078afea0c300fc1c0838304c204cc033505b8e621ec424b86f8a0ab00fc043800b001e003401c86f8a0a71ebc60a86f5092e0242828c7050da932b61a78caca09f00fc328864d00cd080640b881b0401412e14a81f0a08700fc1248b9b009141061a78e42a07b221c5f14eaf807e003c7574d23807e1a5434b8d22a07326dc458503190de27ac18a502d8d921b34289856a922f00fc48b502385320a5c180501f807e1cd426a84d10bee011a80cc03f05de1d8280ac5a10b52178c07a4eb1807e003c758492d807e0c4437d892d0ded404e6158b04a00b14e4801c6211746185c7ffc159198d366e1fe8381056e21da235c1871b35063e235818f0d613fe615d82169fe7004c008848300ca07c27f2c03f0cae196c0334fe38c9a187a7edc7650ebe0adc13548fd807e0034005800f11f93f3e15a826a800f0d8c44c80069f8b14d422984f49f7b0054277826c9f771cdc37b4b9b8e722e6a7dac0f10629077e0ef8df89f4f01fc04184a3002603da7d2c7c510ed3e765fe8a4b1b6a206c40c8815146628f4527820d062a3d840798eb90f8a41c2663c17d198d1fb636487ed0d8d3e4639386f69f1f1cac37b4f7182660e1a72cc2610ec136d66da8e59149d3da606180e502353bfe1958a329c53061c0bf861a9b6b2ff45258db51c521a6440c8a3c9c53386c7c74db597fa292c6da8817148936d67148db49c37100c2008eb89b6b36d45238bfd149638b443688510ec20ad475c84031ee136d671688071486202451d80830f8621b4428887d148236d4523875f0ec2232429a8a3f0dea1bfc31281c30aee119451c8739042e1d7c46484dd0a6a28fc37f86250616181c2d48e1a9c5b3e3c1f88a370802100c75c83fb146a38b45268a491f562f3c3b58f691dfe290a7c7cbfd14963dc640d8a329ed3188c3178a3f16aa291a740c1ad0d9938b67408a4d07aa21b44438889148228dc7b483ff1c593da6526886d110e22247b88f691d7136d65208bfd149616ac2e78db50b96168c4f985a1147203a424a8eb89ee328dc52083d507fa38b651a8393179e0dd43118629024638b27b4cbfd1496206c40b88191466291451e8f658942419a789c7b510d93afe3a487fc9d031ea45234e5997fa20545254df181de01e26c3cfb9149933060c180a897fb20145fe8a491be21cbc52387a71b0e28f46068e8d198217744168ebf100a1ffc5268d87147a33042ee8a41100628ec700c6371cb1330674088051b0e28f45fe8a49148e33046038a4f1c02168a740cdf1100a2ff4524872f1b0e28f46068a470f4e1bdc6608c07149e3ae410a8e809b0f20145238cc117fa29246038d86848700fc12180469dd70d9c5974e2d8c3628fa700c0f31d0137d63f98dbd8a5a3af25feccc1100a1ffc526880314762004521876b1c5a28f45fe8a45103a293c6818daf14712ff65fe8e011b792ff65fe8df1900a291440e80dd149d2ff64028e2d147a1f446608a470ffe29344018a3b1dd636f4311862f1bea2ff451f8df10c352ff66608805148e1ffc52688031476188c31b862f1bea290451f84f109d613cc5fe4e2d900a36f47b28d869c0320147b28a4f198237d44018a3b0ffe29343178a3f148e13c47898e2d1d7238047404f65900a200c51d87ff149a18dc5208cc1110621b471688709b7b20143ff8a4d100236f25fec61b0ad63d6c37a84a30bba2f94363817d014e2ff27adc83110561b12720c56b0d8938066608805148e1ffc52688031476188c3178df5147e186c279817d026e102403c4cc1900a1ffc5268801148638046608e409e330d347714f138f7a1f047454ee3830a061c1874cc19982201452387a90f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x281c5498aed047a09fa049c09314f509fe438887711521ed44f5423d8332289c4c88949212621dc58387a105763bf439082cb0432070c6df8a7b0fae3dcc20d83db07b209fc1c885468223042440b8829022203c411e8a0716e62bb42e790b709be18ec549819916a219bc3488adf0d5e18a485743bb87762c2c620c6290d5d2d464389057211e424231dc0f106822d441d7830d1ac60e046b7843b05660a1c01a892904da382c36144e189c21504288845489bf42dc5b9823d022203c4084881721722a4c1a0830d09be222484788730d323274156843d08860f0c0d844df847a205c0848b73216e42e4549834110162c2c1868a0715da173c0888b0714f627644a480f10c76310485d866f0d321a4464e8adf041e18a46a98607006a1aac3b88521088e137a85dc8771a0e27aa85cc817047a42dc5b98aed022203c44148411217a42ec56f8691217142ee11e8b731016205c53d90bb15d942f640b908f1aca2b7c53d886f10f642ee0498b0aa173202c4548870a16f205c11e8b7315da042450383d507f60fc485b4e7b979e0dd43118e7aa16f205c54990b5867a29ec75d90af90162c2a5b9c11101e21a1c5b9888710da423e3db87b512512dce0848817047a04445838b730b56176c2e98aa9157a423c84c8b0b101e40fc57c508f80922aa45838a0701b220a41ea840107e20c1c1858a93211e289c7e3880f0e99423e38f833d007a0b2c081822f082602ac0e3838b06012dce088908f16e6205c11e81110d0e3274200891f10ed423e40b823d160e04240888829155201244078af90e9a423c64e840121322c2c3b588ad10222af2847c687211e168429e8876a11f020c40b8b070212281c1ea83fb07e20c1c1858a7b15260cf47e38a270596202c209839316153f1e128824f051e0b92683cb050d871efc43b423d8222398436186ff0942167c11e4cfb99362122361c11101e20c2c10a8f611251040e19f803d02051b0619f8d0687731bdc10a86e48223044440c8817159e39841dc84010616327429d86fe8773042440c89ff07722a2c0888817159e39844058ad70d822b2c361886f101e221c5668cd515a51b0e3408ac90c5e1b0a360c66f199618dc36143b9822219bc08480f70146206440b8acf10520fc462b8341101642c456b8c9d0d161a542db8acb159218a442486af0716062c180843b1f8e0a3c17141119032205c5678e6102222a2c1f888768223042407b801302221b0429a83b909451b0640c88170d822b3a647c7390df11b0673086ff061621da1dcc819102e2b3c24b823da11e3272088c819102e2b3c730810920ae29cc07b80a7022108ce29784a2822320444058621156a2b5c564810b8c5e2f3a084c819068a0ee48578233047a044407380eb1cc242c449486c100fa084c37b830d0dfe1c041f884970a5e14ec29a8a8b154204244078acd02161b0e4088ab482172e3c0e38301101633b41c58ad720222b22084c81914e602ac06480cd0216042409e8ab50b8a1b0c67d86c7191e2b5a361c819156a1b0c564861d0c4615e2360c11101ce08cc1a290af047a42c4494849d0d8142c610a840106191b0611e90af0222039c3608e618f861f1464e46c1a15e08f408880e701d61bfc1858215046624a4408887710322ad4414868b0d2a2b2c5928ac90c4a15dc22b8dec822308f411990af07720d1440c8bf906220c3c5e081f5042a084c2018037012212743e183cf14e62a2c0888811156a1b04345869515962b24312880b179e2b5a360c8290d8239846f7880b204722a44364e61809617e408e46c1943e2a2c4148e610d8221b2730c33b0dea1c046f785f315a60474165803b04591b0e40c8ab510522b2c5928e3a82232064857823d068a0c4410a8233042600dc1878403012212741e783b9022226bc568411190320334857823d068a0c4410a8233042600dc1878403012212741e78ab5019202ac5e087c30dea1b0c2d581111cc217cc2648acb08aa13b471d8ac89cc316ac40c8ab5105217e4730852d09da1384407875516fe221c33586ca9cc3398422a46c3a15e08f41a28bc10622085418784030466084c01b8091093a0f3c5fc80cd204603243e186f51052047c0d990b1216a1504361886ca16b14b427684e1216a203c3aa50b596fe221c33586c4a16341fc2ad8541079a134a811c8190f86127437a804b099611542778ad0879f382c2d4423d902e206456790af068a390c2018401116a1a647288abd07e203ac47882330772393c2d485ab0bc6177c24d895f15da00dc10281bf009608f405580c90af204f431186250c322b7a11ec301022e05740d94233a15e0ee41a28817103220a400880e301822fe4188830f080602448588acf1b6e1a640548e4f0b52177c297853d216608f411982370602055c405886d11520f3c81187f6a16342bc1dc881921611b06025811d022e1b042fc50b18182038c054812317f20d14188830f0802100c04890b1151629cc1ea880b15ae0e4c1ba50b3823a045c0a981b30d8221b2858c8fb0d3216a2857c3b9068a205c40a881915b22c3472188f101d6085410682130dbe00dc0608e850152012c0bf8117109e102c856c1a702811b7e40a8817161a085440c8ad901d6127c60c85a50b522b1c2d585df030e2bdc048884f1bda42b457443b9868a205c40a881910520ee456c8b0d1c86) (q (ReplayFast.packedGroup 6 0x2cf4304418f96361c0457b8a31134a27b44ad8a1115661d54301803d0a9e39243688571045a0b0c0c741e58e62204430141dd902a024c037809f017a205c37f8b0c828f28442d589ed12b620a457b86030332332c2b881071dba053c15440bd830e14fc15e80b58016003c4b4409f80de205440b8093161a206456c8213013e2fac0b9859f00e21bfa04fc815102e024c586821300de206456c8829013e02d4250859f062a0c440c382c4816b084c63d86ff0a7e01c42048185193a0b1c6fc81e50ea9027e40a809310322b6440b8b0d042601bc24c86ff00e210240c283da80e314fc0c382bd001901be40a881701262c3440c8ad9021202d477d84a109322acc03781dd14621c940498815102e2c3440c8ad91df612645598109142202d4250806f03ba28c401e8213036e36fc54e833d0ba2121c1ea89ed12b6206c05e84af0962038406c84fd06220bf40b483f9150a01c40e2825506f20dcc04f814711a901c601e81b7102a26944f6881915b2071c0f286c1045e2c0c150820108ca23ac5638071176a151457b42fd902a205c586881915b21284162c00d056a0bf40e241dd84260d0c5f581dd030632741579042817b0cf42e889a513da256c175803d020612bc258810509fa064c0708c5d1182234405e80af10222b1a05ec8ab08b202f2070cfed058a08ba037c8150212024c508881915b2205c5868efb09322acc2e8849f090e25a40788beb11c228c2029c03d00a6104c11688f705024072029c2cb058a317402988c51212038403785549df702d440a881701262c3440c8ad90b52060c1858c6a9d1f03c42d44dbf87de02441a083ed1a8b32741884ba7801a2d424a3c21312d102d640a881701262c3440c8ad9021228440b98a31174e16a406c80f301e2203c2d08dfd1022202c5638b211a1607d410a8213193a25a422385ab012620545818109142226944f68817161a206456c80231566176c57b8637162a21144a387bb09de27ba011c1030d82152405a80af0045342e5908173160628c418686ff06821e8416383c1153a2c6c6e58d4498d70f6c37f48e18e4a00f44704ba782e628c424c8ab3007a1c942e8848711c3203c58188111d1e2b1a1edcb1507831ef43dd8c9c858f1ec43d98c9c847b1fec3f9829305c1044611684b10582150c3fd4093902e044420183c101e61a6c5fc8315012641b454940938222100c1e080f3061e0d0c18b831503ea2fe434d807f02120bac40b8829012608f41ed887110ee22a43d082fb177225244ec8a2704322c1c55e8721059606dc68582c70fae089c3b8876b03b2238445f43db88061a6c8368b0a847b100c079830f06860c5c18a869b213221dc17d8a07047a2bb217dc69b01e641aa049c11108060f0481e811108060f0434d881705f6024c1ed8aec85f7044420183c10d3603cc1878343062a01fc82b87af04320bec6b74093902e044420183c118d6024c5d34c6b9aca1ebc3d48b04974f100c34d83db15bd024e088840307821a6c8498817174e205c1ed8092974f2c2c1edc7af10ed0f0640c83c110162b5a1e0c1110806206440b8acf02e604241ed8a8b177e0d040c280ed02ee0c341098035174e0e2c1e083af18d61ebc444887298d72064854844311162b2c4238ba10ed22b4456484f31fb52e9e21f843b111242a4030828f0602204406843db9032044408489ff10522e9c1ed866f0d1a1a5c2db8acb159231060cc8c40974f206449dc8171c310f6e088827f880621da0b9c3431a8d04460848817103204445fc817307aa0fec200827f07b627fc49d8acf139226045458a730c4e0cf428f87c30d163f4c56b818d87262f3c7d5827906e6104c20a814d0a0e0a7c0c688bc87b709fc0b9840107f604445fc868707b62cfc5a885a896e71ee44b24b51893e12840058038967f084c00687c31ad90f6e3438817152629ec45a83bb8b520f545c28535102e1a1c7e98b0b17722af4343881707262f3c80883750c462b7c091861884ff05cc1fd83d502222fe4084881704fe281c54990b515d909fe0b9840107f60f540888bf90212206413f89ff15162b2c5f58a1f1dfa2b4c1dd87af10da19bc1ed8ad710122ad43138695159218ae3128cca8c4f003c005800d12fd0f6e19e8ebb14e50eee19e881914e60f5443488cd1d762b5a13fc1730802044413f886710d23bec282427f82222fe40b9840107aa042413f8ba7077621b45c287c30f5e0f3c7b5800b03fa3ac400689391dfa005a1ddc11102e609fc188831717f210041fd83d5021219bc34c86911c163dac00588fd03fa003449c89cf1d76332c4ac86251ff909fe048869909bd05ce0888315103205cc13f8215010e1a2c36184df15a109fe40b8819159e1a1c85d417382220c3c1a18317062a07d45fc810905d6205c40c827f0cde05cc5038acf1526289c57686990d22021c4f58adf053a0acc0cc85cf102e21bc1ed8b0b01260eec1c043db8332173c4c8894910f636fc5838a7b1dfa1c8416583db199618ac11386b118d6151a0b9c66f03ea0854043851f0f861a6434a89ff127627244c08a8b143e2b2c564819910de2d44420887b15a63bf439082cb199618ac3138227083631ac0b988b107b60f6459f4b5195962a2c56b863b8c52332a13fc111061e0d0c18b831517f2042413f82151ebe021a26fc21511f616a213fc8171052) (ReplayFast.packedGroup 6 0x1ecc00640ad81e60fbc18a406f902a205c586881915b2128424f809b18ae28c403783151f6a03cc4948969058e0b5c050c2bf04ca2c5204dc4a107de0fb45d3406f902a205c586881915b2126455987250046293c19a849f090e26944f6895b03ea085410988fb0de21bcc4b48dab013228442e8803d0d8204440e481cf03a6224c44e8b03095e12c45908af709fa364462e880d115611645634003804620545278817161a206456c8b1b00de000c00880f103262e740a38ab314621c7c04d8b511b560fbc508831503ea1b040e9890a8137008c40a8a4f14622c6c40c8ad9102e2c340788b9d15661c7c008857113da256c4148e8f183216943378a110b56174c01e8af70a9e12cc35886ab032a140c04d86c103ea3ed405e880d1b75000e0118815149e206456c8817161a01bc0508a11066e15c458d89a513da256c0708003173a16942d48147156616ac2e9866f14621c7c01e8af70a9e39ac25886b10d5611240ca850301361b0417882f5135607d413e80ad062a317405981b7115502ce05e86fe8137073c0e98ef4800703840118815149e206456c8817161a01bc0508a11163626944f6895b01b203cc0a88969088e027c0fa8215041a021c51880470a3e026c3908ab30ba2040c01e86c1016602b40e481cf1156000c62e89030a9612342584151902a205c586881915b203cc0708213102a205c6358b0c81c3205440c8ad9102e2c3403780a114222c6c24384a1093e12644b48ab30426174438f80e118720c5451880d90b3a00f408184af0156115c2c9880d1012188c5818cd5164103861f783ed170a1412050c0eb18320d2c0c7406f902a2b1c05080e10822205440b8b0d10322b6403780eb01e628440838a31041a315c1f689290942027e04f86fe80df104440a8817161a206456c81471462041c508834b062201bc721410780462054527833513da205c586895b10322b6405b85c90af215ec7778c43197a140c0a88281160622fc458890111b6041c5598103184e05b40cf86371ded041e58184a909321cac2348c7b088e25a2070c815134a27b40118a4f102e2c344ad881915b20264078814714620cd40708a11008e02dc2e485790af6034c7778c43197a3b24281815108ae2bdc1408b0318ba22ac22c8ab30932176c39584d681c303c40a381930152004c0088e850696429c6d5804b01c2045c42790ac81a726944f680d2814320545638b1b134a27b40118a4f102e2c3440c8ad90156041c57b85c101420264078814714620cd4069c5790af60bd4179863702a2009402940a1815620545638817161a206456c802301a603540758e850696050c559854f014216a40c7c49f181625a2050c81510322b6407590a7150a03f42e08411134a27b40118a4f102e2c344ad866f031e28c419a85790af63b241ca89b30d6218d422c8c5d11b622ac0cd816d02d602820c7c34b0599042624f86fe820f205440b8b0d10322b64011818f112a2c8408480d301d6041a084cd7d01562b1c0848a1101ae17240b1900117962ba20c7c18f002203c4084814701ae01840ad816103260b8c22083ef00162d443428e8e832708541f68fb4831f034c06a80eb1d0a177c0d6806302c6168c36786850ad5051e1a48bc082830f941c1410981e2041e742834b19662f0402540c7841a0d2439980c681c30c440788968818f24b462b409f81e60f6a04dcca50baa14c46dc409388ea3c7c581406f8dbe251a02ac2af0ff1014e45d8b208047205c40a88190212024c5088ad9161a01bc337809f0046121c25085990b3e127c24c865f17d62acc5188725007a0cfc02a83d5030e36fc5a88a9d07ee026c57b867d102a2ba419f803d0e4a174404c89a513da256c40d8819095e12c407084fd028202a405580c70206041c563819308b2014a0a0c4fd024605043068143089618e204dc5d10332332c31184af020e115c05585750b262b1a02ac59f17d628c419f8499156600f42e8849f0b32197c18a8bbf042a24ac54e88fb15ee06640c080550151008e40a809310322b6404f806f0cde205c586810914220bac0c781731462008c4b480f11f6a16945df81f5042a24ac2d58a9d15ee026c5ce8ac7028e002c0c0869301522ba40558e3a828f19bc347862b15d1008e0498815102e2c340c78173146201bc4d289ed02122844223814701b206140f28ab30ba21c941008c9d0a7e1bfc0fa880f160620444058ac700462c82100c201161907960378147030a205440b8093161a206456c81e50d0a003c100c21518d507960378819102a024c56c81470b36061440b8b0d021228440c78173008e2bdc0ee800f042a1bec395880b1a1507762e7881510322b64298868f1bda36e457484571f162b1a0a3c815102e024c586881915b2027c0c78173146201bc337810914220bac18a85a5177e07d410a8a9d12562bdc0a386f50a7e003c3498ae901362e743158ac68137284457b81990b560cfc55987250135051e5088af7033216ac0fa833f0cde1c043778ccb03ba2acc04dc03d0d8208b4083810504f6026c0a341dd973a13245638ded0c4a14143498ae8831f2054084809310322b64037818703ba02441858817161a08544278ae9041a027c05e85a50dea2054508881915b21a1457b85cf14620cfc28f81f50cde205c586882903ca063c5ce84c9158e37b431289690af2))) (q (ReplayFast.packedGroup 6 0xcc419b8097041a034c0ff8a8a81a7083462c82c913f1025e04983370662000c40b8819159e2a4c50383f12081024e00188171032025c567809301d6281c2e480d3017a2c2c0c7811115d9063e40b8003012e2064567809301d6281c2e480d3017a2c2c05b8faf1d062a4a088c0b70b9231ca069c0b70d0e1a445768e3b15bd02f640b8819159e03ac50380b701b2000c6798a93017a23fc53d40bd902e000c6798a930b92206456783fb2132320457640939032205c04b8acf000602f40c780130222024c252819f0d3214f4585905719e629ec43b8a9307aa034a049ce8f0d36024a0cfc817012e000c40c8acf017a063c0cf8aed0c6e004c25286990a7a415c6748a7a833f004c3438e8f0b4612942ef853d140e3f4c82b8b0b1f4229ea0c7c817012e02f440c8acf0ae2000c414818f08061a6c2d1830f20820d245038603152602dc84c8e831615063e40b8097017a20645678003031e1a1c0cf8919040a2ef418a8a9307f6100453d83bb0019067e40c8817012e2b3c0018193033710040cac2090629063e40c8817159e15c4001882915da063c48c819308020824189834f140e180c2d186911cae189456f4193801e126c1e7418f840a2ef418a831115260f541fd834f14f605b67438a06817b205c04b8003017a05b448c8205177a0c541888a9307f60d3c53d8a07071a31220b6c819102e025c5678003022205b434d85a30bb62bb42018819102e025c5679041140e395c3118625194e2b7a0b6c00b092a024a088c40104123ed205ec819102e2b3c00184910b4a2e8c2f185db15be281c72e8aec812f000c40c8097017a24ec10680970e721bda05ec20d1735025e1068003103202f40888a8b012e100c18a817d01ce27fc05b818e812f02f440c8aa102222a2c106821f000605b418a830d012e27fc07b80b7014e063e179838b071a2fcc539416d90320444545820d00060f541fd840114e6189c1c687c30b8a20640a886ff0dee2b4c24387010e5a2b3423286d5095a1f4c20941518f5e40d20a3c4f30ebd044662c8002817b000c05e820d00a6043e59f84010f8a1bfc18a859f1f49041e24f8038820703cc73040bd841a000c050c05300de10045a8817101261bfc3e1809f801e2592049ce8f0d32002a037c053062a3ed473081090069017e2e485c513f5014e201805e8007008c40a8a4f102e2c3440c8ad900062a74198805300de03ac07980f11422027c0fa8215041a084c47d80871462011c4b485a10a7e1a3c34286f51bda19bc5748af70e02332c0ee862515662b1c01e8092813f01bc40a8817161a206456c80f101d603cc0298023149e000c54e8829017a027c250849f193a25a4186836f01420f6c37b40a18dda0914050409f902a205c586881915b2027c03740bd81e203cc08180bd0b41040e250849f020e25a2037c819102a2b6402985a3102e2c342d2849f00de0c540c384a10046293c0018a9d0662041c0818968820f00341fb82b5150a392c0e2410387aa002c1fb8a8501a70e341798b3d06e901be40a8817161a206456c80530b4a1264559849f0b46008c5278003153a0cc44148215041a084c47d892b12d2061c0c08af701320c3c05485cb06de02ac06180d3158d014e0118815149e000c54e8331102e2c3440c8ad9105201bc24f859d020628c40838215042623ec4b48111061e0dbc2ec85df021e2b1c57b813500a62a12088c0b302fe2a1472680a8820f293c54e8a310b3a20a4188831506de02cc2ec85df150a2b1c57b80539c263a440294103902a205c586881915b201bc2ce8023149e000c54e8331041a2f0418a834f07aa28440598a85071a3a1c57b85d318922b1a059c4a11a6e0fdc1fc850480df008c40a8a4f00062a7440b8b0d10322b6403780d901d603cc2cd8a11016628c41068c6a816716ac1988819102a2b640598ab3007a040c05b8ac7020a174c0cc8af6816716ac40a8817161a206456c8ca50bb62b1c6408af680df008c40a8a4f102e2c3440c8ad90b5201bc58180b31566178c5ce8a11158e041c6218a30820f1ce408340b3902a205c586806f160602cc518881915b216a41068315017b1bfc03880bc820f083463d86f9017a0c52059c023102a293c001871910322b64414821f03a6041c5c781f5158e30641b7831080df206440a8ad90b5219bc0118a4f00062a7419889ed102e2c344ad86d1166e28c40378e851832177c5598ac715ee26dc73889b31186243c0598b1b0e4e398c58a40e193d61bea059c9b30e4a0b2c6668c710c6e1dea037c815102e2c3459b8a3110322b642d48023149e000c54e8331105201bc58d836f0e4202cc559872b17da1bec29f8ee313d502ce5088a9d14620dbc165803d181208b2037c727181a1bec37a820d13d60dbc771400381c2205440b8b0d0166083451881f5000601bc38087310e4e2acc58181078046205452781d310322b643608a1101d630645c78ac681c3008c40a8a4f102e2c34059820d1462084c10a81f5000601bc208881915b220a46068e63010e36ac0798a11008e16942d4892b03021a4c57b8ae901c202a44b48111160637f40e981070d822b1c5ce8ab282232034301847108aa13542b184f881c3293c2c48e5d158d02ce001806f102a205c586881915b202b405980e1016a1ecc37f40e1902a205c586806f0f621bfa059c6ff0f62) (q (ReplayFast.packedGroup 6 0x1bcc7da4103824a21dc0818409020e16a2092c4010806219c59f8b510a0a01f40c980bd86161bfa04bcbf1184221c40878e1707aa0fec20084031c3623f459f800b03fa2434785801680ef025c05e8817000601dc5858125160e2c1431187a910ee21b42008403110e22d4576862916aa2b7a092c81700ee2c2c05e8623012e008c5228093144e20645678003024a05145498faf15da18a431b8adf157a185c6b2814d07160e6453d8f6d0eba2c120a6c1cd108d051640b8003004629140498a27066a01dc58581250fa202f404b89d912922064567882908220e8c165841308362d341d4816f029a2c1428386c3116221dc43888db0f8222a445a86a501e6067418780fd06dd04961ea83fb07e229ec7728a9280ef025c0118817148a024c513800319e62a4c0928b0700ee0f541fd819e80ef205c04b800319e62a4c0498a27024a2c1c1658721017a008c522833513b2252440c8acf213221dc57687a1136e3dcc27f86a90a9e106c55483a1101222c44038abd116e2be40e98c4300ed02f604b8003102e072458580bd160e0496849840102d502f605e8817012e000c0e48b0b19e62a4c0e78aed10322b3c0118a450126289c19a82cb131e104c20d8a0702de393c0a285e3199a2aa205ec817012e000c0e48b0b19e62a4c40c8acf024a2b7c0118a450126289c19a838b212a0e3453d90571b3604e445a853d0a7216a430b80bd0c9e2af20e4c8170006025c0928adf004629140e48a9307e233a44248a7b07162c141c18d9b0d8604e445a41cf8006205c0928adf012e008c5228819159e3ebc54981cf18962c2a0e7d0990c923f4c71484010c2e14e445a4125902e04945768097004629140498a27066a20645678003039e2c2c84c8cf307aa0fec2008a9314f605ac7858b06839f205c0928aed10322b3c0118a450006312c7d78a92824b205c0018097024a19d40a281c915260fc440c8acf004629147228a071cba354c55e8c2111122c1c0e6c76b101a2be20e4c8170046312c5224145902e000c04b8023148a024c5138335132225245858cf31526051414e8401212621dc58387a1059626dc7b985470d4e0e8420d4145902e025c0018b0b19e62a4c0118a450126289c0b58b07028a21dc82b83d5033f3b9453d4145866a205c5838721136e0b2c4ec899112921e847b987d70a9a1a9c20d84190742151c46182a7121e089c0e9877a824b205c40c8acf012e067c0118a45000604940a28a06832b2224438416ba1262dfc20188b4828b065458586af19e606645494125902e20645678097033e008c5228093144e0cd44ec89911292000c7288abd032a15e473b85770c12181c58586af0d56051427e812302d6112c6798a93212a26dc7538c5d11ae04920cfc5ab0b9e3b6204bc023102e291440c8acf000619bc343869115da2b7c04b8b0b0c5206564248ce90c120e2c53d812317e5025e001881710322b3c34c869b116a025c43f9012831b03ac050c34b0625025e40b800310322b3c3488adf0d0e2bb404b80a080831edc02040a1902e206456780030d0e2bb454986990d3622d414e869115be19bc0118a450126289c19a8809157a17042bb89b71ce2182430386af0d5613ec0b58521137d025e31288091579024e0018023102e20640498097148a2b3c55e80a10d0e1a6c34c869115da22d456f820903fe2a4c602819e8143206440b8093012e2af45678003031a028455485d50222168c07988b510ee205c48f40a18142206440b8097159e12a40ca808101e611720cac817012e024c55e84a90142000c0e484a5116a08240ff8809012e205c40c8acf01262af4747818d000620a40ca41c9831a205c04b8d07000506360118817012e291440c8acf01262af47288a0700060f541fd83f114f62a4c0e48097102e20645678093157a394450380030806100445a851f07e22a4c1fd8a7b07aa008c522833713b226444a485a1170a3a1c57680d3031a2c2a088c5d51681028640b8093012e2af440c8acf00462914001811101420f541fd840107e229ec7058a931ca2168450381c98ba63a1c57640a1902e025c0498abd0142067e4048b0a8143205c04b800310322b3c0cf8a930142382c10481fe8143205c001809710322b3c0118a4501262af40cf8a9301423ebc5768111002616a443b80f3211e2c1c42488470c521dac5828adf13362be2050cfaf0692028400a838b10122c2c1cc8a7b11e63db45fb8383041203cc6b18e0b001e10ec43b87bf05b209b20cfc817012e024c55e88090822025c40b800310322b3c0498abd0142281c088801310522c2c0ca866f0d0e1a44576863b15bd06562d4887710e2168407985d3211e22a2088c447102e024c04b8abd13b226444a48819159e008c522800309361244554810f0142281c19b880d10122be45858719031e29ec2a48f671b1e31740ca8877033e2a4c1d18f5702220bc20cfc34918722fdc07989ea832b126c087859f032a382a0c7c3990e320cdc2a48f6718ce2e4c7ab8b5682230734455410f8802100c00740a181d639441a78e0b04120c4a04bc8190006028410681ff012e2a2a069c68b1fa5025e0018093012e028440c8ab510122b5c106815115a6205c069872d169e2b32069ce1917e902861068053021e0834050409780463e72049c0230126205c7ce8a448127000c40c8093062e) (ReplayFast.packedGroup 6 0x295413dc003103620545358d3f212e1f1407f8d6514b618a40118a651fae3332117c81b000634fc40a8a6b212e2d9c534802314ca297c0f2c76b1aa5077640a881b000629ac84b8d3f0046299450a8721059609ec0f2887d14ba08bc0ee8c7114aa298c3e284990dfe0acc13ec8510ec107763e2876914c61d8415986ff093207720f2c1e504f7206c00180ff102a29ac84b804314c508be40d80031a7e205453590970f8a008c07f822e83cb206c0018023082203fc40a8a6b212e1f1469f882903c908be2088829100e079645481cd8d0e21da07fc8151036000c53590970f8a008c69f83d505720fcc1fe8a5314a203fc50a81cd03ba0794100c80714d1079640d8003004629941c9819283bb20a43aa86f6839b12640a5c17114c503fe15c88151036000c53590970f8a34fc0a580031036205453590970f8a0ae41f983fd14a2072452f81cd14d20ad40ee881b0006008c532871301fd077640d800308ca073e4048a56839b206c001802314ca241452941c98e5a1bda0c9c33b1c8d03fe07f86d482972954049c499191d008e40d8003102a29ac84b802314a622240cf881b000634fc40a8a6b212e008c52988890d361a644a883f30086000c0a54023902a206c0018a6b212e1ebc69f809300461a1c34d86990d22025c52e809114b60acc0208a6901fe354a0c7c2b9042d008e011881b0006425c40a8a6b01261ebc0c78217057221da0c7c81b0006205453590970f5e23345348093038603fc5a68a33108a21b4443819314b905162d585a081ff1da43b08a628047206c0019097102a29ac4668a690126008c52f8d3f0f5e25bc4da892f0e66081c0e48b7914a20e4c0e680ef0b52121c24c814514aa28cc07f89f5031e211c22d876914c63b5c22641cd820e1bd20e4c0930006425c103820b0e66206c69f8b511cc6298a0b7c3cd09a9025e34d80968297206c53140939036000c0a58a330126008c52f90971a7e205453587af1d1a054437b8a55142a1c040e98b8f05e2295c1d1816a8297205440d800314d6425c3d78d3f029605bc52e86872049052e00190971a7e205440d8a6b0f5e008c0a58a5d0d0e221c0cfccf714c5052e00190970dfe000c40d8a5f1a7e425c24c8a550b96320c0a5416f82de296c34888cd14d2064e31b814a82df18943148a5702d720245344145800634fc40d9097102a29ac24c8a55028a19bc34386910b3e297452d816b199618244fa8123018202a20b5c6250297204452b41458006206c0118a5f212e205453588cd14d203fc4fa85d11022295c232857714c633dc31b888714b903fe0018d3f103603942d185ab0bb2177c52b908b14b9024e40a881b000629ac84b87af0676285439980930ded025e34c80868127000c40d833b142a425c103820b0e660cc45198411065634fc40a8a6b0f5e1bd45a881070d362de407480c1119a29442d180a914d20e4c2ec85df026e33ea011c003212e34fc3938c0d102a206c53587af0dee363452a896f136a24bc011866f0d0e1a6c3488a5d0a0a024452d85cb053a010453486290d5e21144248191050a052a011c003212e34fc3938c0d102a206c53587af0dee008c04888768047000c40d802300ef203c5194023800634fc40a881b14d6425c3d78b7914a22334534880d14ae21b44438e9114b9000e40c80230006024c03b8097147a287c07f87af028a4124545816b10de21ec4438ad7159605bc56687270dee1bd410a853b0c4e1a5c6028ac882df20640118097147a000c07f80770f5e41245458093143e05140b5886f10f6232c56b416b8f5e0fec200840314e6189c29d86f50e4e384c56641459032025c001807701fe1ebc82b8a73119a2b5c0498a1f004628f419a81451af62b320a2c8190126025c50f8077000603fc3d788770802100c3138023147a415c53988cd15ae0e64436888915160f5419a872720fe1bd424e8b4d08261da41608d3881ff206400180970126287c0118a3d028a03fc43b905707aa0fc449b40ff82d6051404b881915a601dc0498003004620a40c9876901fe2b343b58ad715a21d843af853702de1a7431384f3042a10044d3826500f60c5418680e306dd05be04b881903262b4c07f8acd028a1dac56b8023147a024c50f81d30e420cd40018403030a21bc43f8a8b05962fa411340ff83261da43378819012e05ac565814515a6000c03b880715ae2b443af84dd0a6e05bc10a80870d2e03fc5644193812e20640118a3d0126287c569872103262b5c65588071599064e40c809702d62b2c0018023147a064c7e688471aa629cc1c58ac908d61a543134193908205ac0a28819012e000c03b8023147a20a4041807f042a100434e886f11523f344238a73071623cc5f98315069604ec07b416b828a20640498097143e2b4c0018077004628f40a6816b0d16189c10a840110de21f44458ad715162d340b7c7690ed62b4456681710ebe1bdc229908482d721b443b905711160f5449a414d88061a3443b41459032025c49d8002820706041c4846b051609b204bc0770126000c011881b012e1a64081886910ca272c092c215062a01bc2cf8df68207025c34c869b020603c400584012061040e04b86990d36040c43784010a09040e04b869b0f8a1ee47058b3f12c9025e092810310da1ebc04b412580223a3c092840108062d42092ce8f10ee)))) (q (q (ReplayFast.packedGroup 6 0x116e49e8083002a1c041fd869516a6138c23f87310e92086c1bf8457102238b40e281c708b61b6440b8afe88c3090400a84610e8a1cec24044618dc2090400a84570e02120c1e6848100ca144439887491b62020c30f861706fe1a3c33f86950a7e11840e281f310160de4238c3e51a8511a636c8b0088c3086c1f28379101636d457d8cc91451116e5138cc915f10de617088a30ff109061bc8803048111662268b1488971f1c52743a996362b4c33c8af084830de440083790482005424183cd0902019428884b70e6a1d2c22583a8889b207469e444b8cfe36c430f837f089620140f9444b8106071410d83e50ffe0aa65fe82a9162511262248ad886f31b841bc444995ee405c5634447904634f21d4cdb10cce15021bcc241127a0dfc1bd83a90a6a185400a84e308fe04cc03384c90b4214e41bc43bb95aa19e457943a9875224f41bd813306fe090430b868f0a7614fc1dd847700ce0de61bc874f03b60a6c11c81c487b72c9c57f437986f207141098d4287771d343aa82070dfd0ea6120801508ae120c1e6848100c613242658db10022185c30f868f0cfe0dec5928abf0656202c42e80d51b6a229c217842902420e866328a0886570cac58943958c6e2baa195c32b157d0de60df86fe86572c948068aee858728246328abe8483005434a82c30482200400a869505860904401869505fb0f3430b42c7858e0b244fe85b915710b262d685b314050b1e5658ab50b8627fa162c2c5104e24ca162ca5910462982161c61709c60a2a120c6e104820dec49e424184821a5430b853910d90aa66e582a0854f1b5457d42a1969a21145448637151d0a76001824594ce209c56a42418d2a0fac1fd8081002a0044454861709c614d429683cd08fe24f42f385a110221644265837f02661b1c07d8067035e04741b5824504820a6a145c809050b1b8424142818a2211f213dc317063e0c444a8422f80ce13ac36942018ec21e0422f89171ee107760c1817d0711073e15c840c839b05f405380fa833f2c2c3178ade82d7018c03283d08297074c196822a816b003405a40ff913a3d12077c5110a2e1b3a049c3ed0885008e49e8d1f0c3d000e001881b004501de3d587ad193900ee2b38c1c8047024c40a90971a7e29ac077802300ee00ec1fa81cc80ef024c69f881514d603bc03b8a570046425c52e81cf1771008e0118a651a7e024c40a8a6b01de425c03b8a5712a212840a585a10b5200ec2ec8b67126207745348a5f0ed6160c30d8d5314b503be34c869b12a101de0498d3f212e01dc2508951102a29ac07783f50076297452983ff14a205fc24c8a5501fe297c100816b179d03be84b8815039a29aa03bcd3f0b42008c5328d3f102a29ac84b807716ce29a40778a5f045e067c2d4422f8bc6270c52a419f9a7e008c532881514d6425c03b8b6714d203bc52f876b126221140b5c6230c5e186c52d40ef9a7e2054535909700ee2d9c5348571012620a40b5819f03ba0fd44738d8d01de21ca0eec0f51cc2004437a86ff0e5a085a0cfd0970b56008c532881514d634fc049896f136a24bc07485df0bc6398452e8a550dea1bfc31b872d042e06dc4078a330aee118473b8d91075240ea0b5c5a91a7d03be445860280ef34fc01d80ef14ba067c2ed8a5502d6297c2d4803b14ba34fc2ef881514d603d44988183213229a403b8a5b1baa21c203bca530c5e312c03b419f8b4234fa0b5c81b000600ec0a58a5701fe29720a5c0031a7e205440d8a6b14ba1a1c85585a081ff000c69f8815103629ac343802314ca425c4568a630ed61ee47e98a6881df000c69f8815103629ac01d8a5d0d0e008c5328093212e004407785a90b42254473085db2156034c52a8a5714d21bfc37a82170e5a40fc52f403b9036000c40a8a6b1a7e425c07f8a5500761ce40a58a6281df03bc2d4414b8f722fb201dc81b0006425c69f881514d6024c07f8a550932052c10b81c300761da44598a628077206c001802314ca28543908a53212e34fc40a8a6b012603fc52a833b059612640b58a5f029607d4116803b012e335c3eb86d50a861e8422b887709a60f542f18efd13e9052e40d8003102a29ac0a5909682d7239c6c640ff8006206c07f8a5f00461a94049881514d634fc84b882902d612844a8869b100e22a40cf416b8d4a20a40b589510d3616a40e7c183039b239c43b416b8f861a6443b85a919de201c68d40ff8006206c529802314ca03fc1988a331022295c4e1880b14d103fe40d80030046299452980ff08ca05ac52b41978b42168c25080e9193905ae0b58811101228cc5a68a6882d71dac0b540ff9036000c0118a650e3e294c2e586d10a9e12a404989b5125e20545358d3f212e20a436a84ad09661da43b5876d0ede298c2438a690f7205c437a80970eaa21dc10f83d501fe1054359838b0c46073c52d8d571c52101207fc197033222e2049c81b0006008c532881514d634fc84b87c501fe359452d81dd0416024c52a81cd14ba153c2e588770cde08bc53486ab039f18940e7422f9036000c84b8d3f102a29ac3e281dd0416024c52a81cd04f629720e6c81b000603fc40a8a6b212e1f140e68d3e83bb03fc40a881b000629ac84b87c51a7e0774529822f0d0e222c439422f9036000c69f881514d6425c0ee8a5316ce29a43e280ff1aca296c52e822f1b1a) (q (ReplayFast.packedGroup 6 0x21461fe8b53013d0e861fb83fb0741107633f809e8743200c3e9868f00063aba17ecd1f08a201f204ac16d101205b403882fd083a0254401826f074238a4475885091af33e451a43a187da38a41d08447114e13242eb874c87430e843e9873511fd0e861f68e29114e175c408800315022c741d08a4a812b38a417e88d7081e025447b867d1a852406535831f149d23fe77c861691ef107417e8e2911ae103c04182bd055e0c143fc889904dd236e18f8a6291af107417e816d1c5201c41f688d70b0e236a475c3ed0d1e22b246dc8db088e239e34788e1801e002c32f48db8e5e1f4c3478b51193a169246bc8031c521f4c1f68587114f168c2d08c9d01e2155624d8038883b0bf40b68e2900e2102c20382bd057202542aa841d0cfa214640187d28c5712dc23a441d81061a8420e862b10061d32315c4b708de2e64078807a883b200c01186ff096e10722aac16d100605b471482fd08160af41578095010615542fcc67d0fa5155618287f91006228a04ac083012911d622784a28847029c07b441d8e9a1d5437f844f0072029c5f5841c85fb05b4038802302fe0bf434a886b10d21a0418288ad055e1fe4211442f874638e2211c811083b291c53e8b130743372c7e64305898a14442b442fd82da008c0bf807108ae1c0430b8d1f0a1614e4228852d010614d423f807d04e6132426580a70262019c408880310da0aa417e8405085a108c14d81c70c550bf60bf854907e213ec36381af21660c1442842a98fe21d2444481ef07960a6a0b6c3cd02da0aa417e882b02da0f34154861705fa21a44058475095e01c422b8555157e229c1f2841d112a10bc6da861f027635f446b800f0d1e073459283a1023613242fc48d789021e2c264865e914f185c17e8869095e229c33f88ac8aab05b41e682a90c2e0bf44348475095e01c4448855511771dbc00748b383de0a6a2bacf07141115561e684810992187c09d85478cbe1e2a17ec57510b90aa623a816d079a12bc03888bb1166155417e82a90a8e003c3478d4291ab1cdc80445478a8e1202462c00b002d0aa645982fd079a12bc1f288c5001e19fc15448cb8b7e2b2a462c3cd09021cd43a5861f027620cc01a8db68aab01c423a88b311760f3425787450e5e120400785550c2d22ce45d83cd095e22cc30b48bb879a12bc5a988ac88eb05b415e82b907fa0fdc23a445b88b6299c18c8a9888b72cac59a416d80e205b422d441d8852107442e46db9172187a22dc3cd095e116c45d86db1172185c347876f0e6a111a45dc3cd0c3d116e1e68b531172116c45648b9801e002c6d9848291671dbc456c00f0faf002c4b2476f8d1e1f4a1e4c8930ff105b60b687ff079a187c0b6861707920ae415e876f0f491f4e00187d7163d1e96001876d9612207458f43c980fe0fcc434885d10160f240ab87a5090505b61e6861f0c2e1db43e988ad02d9151e39a8546915b0fb415c82bd08eb1ac423a4549814a152223ac6ff0d4d05b61e6861f0c2e1f4c03f86db09920abc15c82bd0d6211d439a8b1502da19f4223416d880e01fc04183d50d4220142d280eb02d922ae40e8b0a82db20740b64475880e0f3430f84750db521461a786ff0e9d1f5e40f8ad488eb132c35884570dfe1d3c23a88128fa71a0422b87011626372c36a8abb1f722baa3b7c6b10dfd1db603f86db0e8a18e2392c0a71262152409046ef9b96211a371c81d157a289c57c8a451886281a23ac3430492071c23a46df949a278c54d46db890212140098db28d83131428884848d6312dc22784808d532a441d18a428d4f14846ee426f8a9a2c52038c0711c5209bc00646758b32128a137c54b04de18ee401863980062c4231ac81d160918ae5898dcb0db618764238a790732290a2a6c0031042299a137c071002a09bc2a686e30b9618740068139030e186468f84eb04d211f43b0872b0e7a1f3a30ec2b90c1b098c0e245cb87fa0ffc006454d84de01c422b83cd0a9a185a2cecdcb162515360c3800d04c602442a6457586f6187a2a6cdb116ba11d2137c6e104dd152e15e82b50ec109be00a8483079a018c1374547962a148640e882114c112ce44e87f888eb1c0423a426f84de12be0c3817f0c3109be00884ae8483100c200800c80e3090425985210a8e132425b847904de13c43af80710c2d09be0408083081e004449e813d00c209bc408854b0a9a155634784468a9b1684223454b8e723f2a2a4c1550279151e370808104820054008847f00c604f449e4521896609041ea84570e021a545aa8617127a138c09188090a4211e44088e2d0a8e2c4c6e58c030daa29e22a3c3d50e021d242a28b01199228ba2a2c461180629e2290c0150dc211fa259c6e10965056e08e811f02b603520b6caed14f62a4c0b68a448a07000c27fc4f915a913ee1f8902289f3000c4118b08872b0e5455d44b3848202041e68011002a120c03184af827a187a22dc6950c3909063708241002a116c3a2847f0a162d4c30b868f0e5e111a238cafb08c31b6452381d31451111e223844d15b1116e23088090482116c257868f0a6e36c458a84710e661132238c461101212bc29b8db10482116c347867f0a6214fc2388809010600541bc806508fe1cc422c44af84821184404845b002a185c271853509e211fc26487310b421162256c29b091b071c23ac6d915f5) (ReplayFast.packedGroup 6 0x2a0c1ee8a9a88d3074c52642a980e20aa41bd880920be01041e686970d2a1b6a1bdc64f18490aa640b84c9098a11a4154807106f6222482f89230f6e26ae16b87f892471a5434b8948923f002c09e44698d02221c36284618c8a30921bdc91f135611842c5802302460dea230c45712450aa6038905f0d2e1a5415490490f6e27ac64e8314855301c482f86970d2a0aa4020893c855301c448f88170e92115c3808ba705522c045178a4d03a611a2154c07120be1a5434b894900e2247c38088170e922e9c40984570b16008c09184770f6e21bc3f8846100f6029c098831500ce0acc1544461841e0afc12a846114f226dc1bb4ba788ae204461283cd0c2e1a044d58923962201d655f807515dd205e038891f1df211fc240875300c6019428885171fc62d4c7f58123027a004400582710f6e0b5415f87f9041221ec44488111356205c4db8e0514c5205e540881714f5247e39887af1df211fc240886f10ee018c0328fe310f61fc444486970d2a048c09e8011001609c415f821516260dee5318d2f1c0902565418af51536248c52640718dc201c42c58095174e247c1bd80710a2e188c24287450ffe24ba613c67f0a813076006896497d3145c2c5848286f71b841bd4b35856a0abc14d48bb87ee409a1bdc095174e247c038862306f622ec327892e923f11443b2854b16760dfc3108187123d22ee0388517090a1324360837b174e113c22880950c46115c42d88bb166a30743338be917d6309c1f3800f0d1e1502613c3a5077a103415a85a10c220e1a5f4c3f717d22faa60ecbb517d52cd659a8beb957e2b444998b10966b2cd42d048bb80e20dec435c623125d1f962ce86d510d512b61fe8695001d0dee1bd858b00e10f2652f831f14850dee5d38451012a01c41bd83a507921236130876487930dec04a8071074a0ef432a86490a2e12143a48731099613243608ba7089e114400a845710b612341f383c9001e202c29f81ef0c420dfc3f2448d877a3074380848d17d6103400a801307f206cc40580d5060a0dbc7f3448d856a0abc256437b80e2145c04a8ba708a2113c36084570e0222ec64486210c9604e41bf837b00ce2d6424687e5a1460a6c02a87e50a82003a45dc095174e114422786c1117630761fe83ff001e1a543da8540974f01c42c58ba698172c0c58d8cd316411cfe39f874908fd216e0c3885a98132c4440b8b0497d72fa42068183030e169a5f4c3f90b421a3c5e5c00d11cd2ef656b882714d10a9e2ce82a6976b1a442d04ba780e22e6e3708c2496ff1d843b284f10f9d2d9e0c18c9c812b1b8404a4b5d8c1e1d7c29f87ce96af2a0459fcce9149524de00984f3126d2cf63258066966b061c3478091001e0af437f440f8102103a595ca4719d229f2214c2bd10d9109e21384290d992c9e0e2807a94c317242d889fe93c7222c740493b904e299a48fc53f001d025604a80711276183c48f81870b16309400a89af001d24ee038858b127527660c1817f015201e24dbc399072628da4d9ce171b9a2a624d5cb0b102e2c724cdca79179e2a4204ac0710b1602524c7c1e721420c0202ac2bd00a9103e041840e92b729a44128b0a9293003c49ec00d0fad216e040817f1a3e18823b7c847162502560388457079a1ac46128013012a1dbc31087ff0e02216c45dc18712b622ea1e4c2dd0791216e0c38649074a188c3488695001e0ad4157885b0536071c3ff8b250db221ae2bb8aba8edf01c428b8485184a1b0435883cd0c4621ac49e8187131e003c4a4876e931f188c4a4895b85720af437f87a492931d1449749479a5e212249ec071127730941e68013126f02543104935958a2b5c58e89338b6215da435c013012a188c310818710d221ac34a800f055e1fe4497c59d095f2114589409582b205fc09e40718dc224cc49b8e29095e24ec4978919012a01c449a84c908de24f44bf881f12d124f648c865e926b3be449a4933926e38a4257893b125e246404a807108ae21ac34a8b3b0ebe3be440489db1266245249dc9371c5212bc04a80711f462ddc84f8617122a098477c893b0ec225a403d807d114e2054757493b80e202542578b771f4601ec03e8e291012276c84f82610e023e8c22b87610f52334c00b4937895e02541e689358eca0dfc30f48a78e8a1cd43e744af8dc2025403884af101224bc0388095095e38a449a88030b0e229c49b89af0015229e20788a70fa524de4978071012a12bc7148935126e132423788e700fa25a440f8626926f3be430f813d00c23f6a49ac92f00e202542578e2907aa2d5447e89db102236d41cc8e7510d63b1a499c00f00161c0436c86d50ed6005c3a4890d03a6204475c492f8a960252257c3cd095e247c49789af0c2d24be1e686da923f0af43af40958dc2025217ecb7705fa185a48cc00b0a6e3c8a487cf2312c9242e31b8abe921316a42d085e51261240e00188ff8a9a2c7a47bc5b112f523ae3e68504915710a47f7447d8a16114423e4851998e186220ec00316390e861ba8a80860b04641838120839f22ac590416d8106101204ac0711c520254011813b05fa185c0b683e707ca0fac0e787d3083a1a8429f853b11aa11620e7c68f013d05b60b6809500e2008c09d82fd0c2e202471483a110a2103481581cf01060abc03d844f08de350c33e86ff060a200c45187f90e99))) (q (q (ReplayFast.packedGroup 6 0xbfa6c6c08100fe04e43e6838903861bfa638c97b122a005c4ac848912e525a6370848100ea1cc440586b100e21c047e58ded1b19108e370848100ea1cc4241806504de202c0388c0b1e461c04809842312d231c41d783811b4a01ec1364da5875e0e048098d6f038236943064c718e622284638867f12ca0bfe006821104c6183417f838092d33d7c6c6442384de01c460590131ebe1ac479188c91bda36c44b48037204e20844b8407584de202c6058f2308ae40742118db100e940d6006820f0c1901d603a8b10884725b44bd807b00fa01e44b985c1084540ae4b6807b00fa01e46c7502799560c541a28efca03b302c7af8502a02704e434186188c1b18340064c1d82723072806c7a9045d3ff63af8ec70f9d302e37083cc84df09bc3ff8c0a9dfb3bf407b4ddb8106376a7f9c07b00fa01e47384fe3904229a2605c26f1006302a669c2150619112e2258a3098171b847f1826f08ae1c0424087450e6a302c0e7881d160e334c57c4fed994e008c68f80810a9133667638efb19b1214642885a29fc709bc7f68fe31fdf1ca439a880309013fb63ff826e9fc709bc4018fe299ff33fc51a4feb904a297a7f3c2e705353f8e038826f1b2a115c38086e109061204358806300ca13243a2874b176a3f8c442880510e221bc0b586971fb210f4220836503613f8e6ca8fe3119720144658a7714e234cc53948cb91962aec5628cd31581232e46589b71a662b5a7f1cd951e3e20147f18abb158a2af45608a1d0f8e28ea7f1c8cb0c6e1b7e36f8b009faf384c52648cb95ea2bac5118a4111ea2a3a2dac5b51542232c55a4ec99d922af21bdc37b15ad3f5658c863715e13b267648b0a9b2b220c6ca426f8dc209ba7e5cbb50dda3592499ca71126629ca7ceca8912662a2a4dbc849136e28d46258a6c89172c2c56b8b1915ea122c55849b3936e26cc51a4f8b928e2c4a7b9c0e719393d7e33e861680eb01d45894313810e32741894f45814e00d278fca8314ee18dc5384efd830a3bf21ddc3bb163d3c2e6648b149e0f05f42d44efd82fa186277dc4f120e90b3e167829a9def42340e24ef5806a00dc5e44edd89e241ca76cc29107a1369633f8616964f1d844f58b270f9d333630d861f0d2a347a652c82715a129867ea8a0886ef0ddc56a8ac30b6628321bbca61156a16f44fe425786ee095c1ba4c81801604c473a49b3874629b245cc1571b49108e0068f6b13b640344bd437b959618dc55a42e98a0a37dc32c426f88460dec13780811dbe347c275828a84df09bc211880905d117e6051803485d30dec1e68ccd0c2d09be211837b194a09bc34085f88587378c58a426f88460dec652826f00e20ba43a6874f0992132c4048483079a018c30f8ca70f4a331c09e880908ae1a54348891f10163fcc4058b25117221fc169886f057609241b082c3148d22e659281b3148e046416142e988462024174842306f63202174c42306f6329413780710d2a1a4468f861f194e202431584570906120445c806300ca13242658739134e1f1466382e9036637dc08c8271057e085440589b3148e2c9476c8abb18ca281276ccabf0aea28a2764c63715d93b1e3af82b70ec93a9e15986fe9d1b0c7c19b89f49d03208452f4e759c32019a738c8b5103a02d2726c25b1c9a01ea666cc2509060f340318065199939ae3e08e0e9c9b080c0e24e4b94be290c18f82f29b1f002c6c74ddd991e01ea6c7c9db116a003448a8d37802e1dac8284423884637746c78d370f4939260ed81c49c77207c5904e2d81be04741b081b29c3729fc6748a489c331f0470bc25b0ec1382e09b80789bfb2bfc58e8cd3162d34de2118ddd1b1e09bc69b874c9b1f1ce44648d8f1df211fc40b875f1fc6018c3de8181123d37b66fe8d4c9bbb108c13787550e9e132425b8d8f1bba01c46f687d31bfb2324021869710ca05c43b082b30a0937b6211826f0eaa1d3c26484b71b1e37740388d4d0fa5377646485a1173a1a4c64e83c10ec21bfc12d89769b1f23246128483079a01943b28edf211a3f6a211c26f1b1d0aa621182a89b1f115c6c787011bba2fa4640c48309020f343588063099232026c7c4570e02363c6eec8110b3a2c4c36a861c884708241868315069e108a6eac7c504161bfa640cc810c3d36e61c5876f8b3a1dba6d9c8771aae185a6c6c59d08ae0f3430b86811b1a2faa6c8c9b7108d363e2ce84570e0230941e686170d0224bc6c6cb130daa0e526abc5391a3d34fe0d2894e9a170e641bb4c8fa11a1d82137cbe904de323c39f874900c601942858817199b187c6f080111fb5323e666826f191e341a1bccedf09d601fc684861b030a1a0c0548d0b06f1342609681371a16019a653c617194e187a683cef91a121d4a666c07104de33346838d37899212dc5da85029a1739cc03c4d0784de1ea477c875e99f32b5c4118b0a999b1cc40218ef91bad332640f8ad099570c3c1868035041e3272653c1810a91329630b8ba790120f32494c21506290aa60058929010e0c52137cba7055201c41378c8f8e621e92640ccc70b4a1f4a137cef908fe12040318fe3198e0604137884f8e661e92137c26f0ea60c5410a884f0fa531ce5798a0d0b862b0a638c4c9098a1b12635c5d317c9312653c83dd152130e609b800a974f205c25b84c9055216843e948179df211fc28b86168db7) (ReplayFast.packedGroup 6 0x192c03383cd1db91f9603a851714c21b8424182851912192c1e686210026121426584c90d823cac31184572082331c09e85a1010205d436687e51bae3ff23f2c7011f3a1d3c3f288a1183e0dda7cec89d1f39410653080750a2e1b8482083cd050a322432580671dbb123476e504395320e8c525504180ea145c53086e1050a12142648f2b0b4140fe540903b979e2a627cec935162224ce4998bcf1f393f7e0018b09104a299a5dacbe30d762ed27ecca4718962a522d3c039006a169a7e5c7290e6a121222cc73b0e8a1212142c28500ea183c7ef84590d221a3c7e587351ffa11fa7e5d03b00ea145c3708484919742041c24459850a1ffc22c8071050a36547ef80750c22145c31184570e0240ec336806102be059437084850e963f641c188ca88b30a143ff8fdf050a01d428b86e108b2376c81d84850e6a2d747e5503b90060a12813c441107210ea22cc6e1050a01d4307851708c219147af84851d8e1cd422c4fdf850a01d428b873b0e8a3f7a80eca77179e2a3a142c2850c71404e34a86972106003a76ec62308ae2faa142c28500ea183c76e8ec71fde003c34b87d294c3162c03a428580ea01c41378517050a11c63088f75209d01d653087ff00e90a9e1a98efc80eb11c403a84510552115c38086e1054d3f6644284411fb221ba7efc80309093f2e3808fdf08ae3f2a7f7c68f0d26003a7efc729088d3f2e2ce86d51c4d3ea629f87cc9ebf19fc341800e9df720ac8414e378e6a012a702c82b0879242e4858aee9bdb0e04155843c9b1f0c5c697cafb0aeb28a45238575157d341e0318de10c3d11c6530873b00ea1144154874708ae1c044028470999b16bc2d989fa994b2a9c55d85c714092e9e1b7830e9737085414e4b3390863812593cb130b3a34bc4234a6180ea11441548638935709b4491c2b3056e1bfa487ca3b03a6287246dcdd50ea90b3e1d88259059d0f7e53383df15311cfe10482be8d63208c568463591b6291a262c259046a0a6a17fcb33064a0ca450c42fd84b20e02154cedf1df63b1c007428b9c6e2b4a03ac28b00ea185c37082fe80eb09bc17e82a91cce3b7c145807500e21ac42628695001a14943708fef10562e6c401829509021d2c0f94525910234aa262c28b05523fbc23fc63516290de66528a6285fb0aa4137807106f20bf483c890e86f3399c7918edf06f21a544b28c9300190de67338edf0d6235bc1c08263001a14ec29f868f0dfe1162154c2a904de248c370828b05ff200c1e642a9851609bc03887ff055226ac30b42a980e209bc6b8828b08ae0aa46ca86910ede200c17f42a980e209bc6b8828b0a4a3c8c7f78ff285170aa423f826f00e20a2c3708379098a115c491850b20fa0ef43d2876f2055131623f86e106f201c413782a905160ef422b8efb098a3c8c7fe875f10ca217481544c580e209bc292828a86f309bc1548a6106f21cfc285892286f32984038826f05520a2c1de86e108fe01d43a984c506f10ef66d8861508450de622b89230a1641f41bc876f07790de6491861507120984133875d00ce0ecc0b083bd06f22462530c47f05160aa413780710f4a1ea4292875e9357142c83049238c3e0df43b2476f8d2e04ec5b2891885170aa423f826f00e2115c30b861b213e0a2c28584f104c21b843b7873f0702098409c8b77052a2c9c09c8d991b1e3aba3b7c6e100ea0aa4137909f04c2186c09c861709e211fc038845707022ddc14a83bd0f1a37e400643bd92823ea448a42a988fe1e943b786e104de01c4666813905520ef43a48ef916a600343db826304060b5415f43bd855209bc66681390ede1b8423f807500e21d4c26283bd0d2a248c020800c9247333409989230f6e098c1c0838b12fe0f4c16882bf041e016a4bfc7b7111226aa1dec0711b650aa61378ccd026604e43b780110dc211fc03a80710e021d3c3a684c9099612dc5da8db30d2a1a04006826307020e2c53083bd1fbe019c0d9847701aa0aa40e68a47023225fc1224a6188ae0a9a4bfca61157d243e30b861b0a1604cc033476f84de0bf4358ce67121d11fe137807108fe232401386e10ede1ac4134800d12b304e41c4476f8e621ccc68346b18dc209bc358876f174e3c8a145c6170a160a2a358c6e104de1ac439c8ef91e461dba358c47f0dc209bc013807508ae1c04358876f02763c8c48c83cd030a1644054476f800625b2358cb771282005c486891512fe256223fc6e104de1ac439888171df23b7c03a87331e4601c44b2847f00ca07cc63887b10a76363463e8d6f0716016e5888afb148e28a453181d300b51ac6370826f00e21ac40118139027625943b78739102e081c4048b131b1a00341318da587020e2c3774d8d8a7614fc37f476f804604cc3aa847700ce09741c0838b077a1dba358c6e104de01d40388457090612041e686b100c6019426484cb0e723c8c76f861701aa07cc4b28c71157e1a3c33f853f06561bfc63e8d6f07160ed40d9836b0242291c5308b1098e31834108800c981709740e24b9b90e221bc34a8df90f9508d611a82be88d311a4517497f8ed639a24b9c07b00fa01e447549699faa2b02211c269071101d64088b9b00ea1324370848080eb201403a42ff92f625644b9901712fd01d637086b1090209bc0388c0b1e46202c22b80750e62108c4b48c711b62363419585a10d1e)) (q (ReplayFast.packedGroup 6 0x11c43b751158f4a417c00187a5021a0ff41ff8a61222a3e7284ac4f121c242545aa50f189e243c288ac7a5000604341fe83ff14c21fac8448b10821b000c3d2810d222a441c0208d22a22b000c3d2810d222a348c588912d8efe152a88ac7a5220f2c4483cc87b220d11661fa83f308b1043600187a5021a222488a90791a461e94444912b8f6e21ba88ac003021a1e941fa83f314c222247ce50e188be422283cc8730f522c42086c7a5021a221c34080031eff441c588410d80062bcc5408b1d15320e4c0868f9b158511667ce8a60821b000c54087a516221ea4086910708b221ba76ec3931f560dcc3b48ec488b3000c54c80030f4a1a5458e8fab0ed23b72086c7a500062c440868afe87431004530410d8fd61ea45408b1d15320e4c5e78623055241e41d0869710d2348c870810d145a384c7bf410d8fde1fac03884590e9220441e5810c8743186c0919115074141e63488d650c360f5483c512987aa21ca893c3fb214a40c288fc00d001e245288dc691223e446a892c90b1895448e523805b952a0e8c02d490b92162c4a890ca9b15ea29a456b9117141d317e0e98c5ea23f441484b8f9d20be1edc5b3511d95f2208c5664c77923e003c63b511b8d2244147ce905f0f6e444c22e5119880221ba889c691030605fc8898620a22f066400c511587aa417a599cb3314c5444e84b87e4a2231a04325910f83561b2a886c3610885442e1fe878d00f544266c88a35169a29b2851c88912a93ac600588fd1d723ac448a823587323d3a086c07b046a019c09880c50b26059c300810d015108d63f890a304b608d2851c25b2145441e3d4886c855313cc15451058d2221b2881c82311690dee56b837b15162f3c539510181ca00d27e7c8691f9e1882266c4cd024143fe36b80250da943f62e785c9157143ee1308f84a1f30acc0e1821ca1ef04ec03e50f58ada134a879ce4f11e2390c3478693012143c64c990c0a1df371c2318ff2a1ab20445264c5d852a35a2483c9f713f22f3c50748c78c8e158436245538f0243520c8cc5d1162231c48381910aa539be0c38e6e9ee33dc409990ed856a0e0a7b5c00f1ed5383e22f87ad1c1d43ae84083e7088143a60918ecc9eff204452541478f1a051c4b6878308be13cc8278f7ea1cf1da47e641e78f06079a872cfab1529438e03e84f6a1c3422400687ad191d437e6748a42a1bb076c12f829aa1b70d840d68444a1b313cc4c950d7979e2a4a86ac4eb1b6133065f58cc10015434e279908911420f32868c1330c41079e1db82db04c2079c14d50cf9c26202c52550cd82723dd483641478f1a051c4b650cb82762fac5e683890d26099c00550c99b6235c42759080a18f0d0418650c587f20fdc53050c3979e2a02860d04f213d337e2798cdea17f420483050bd8f0213ac2b184770c9a1472736c00b1d6114063d682d707ce39b422044fd8332173c28086b309fa414285bc80b216d426e84d83a48aa7154c35950bb84c2019a85cc6470a3942de4d88ce7866a3c52661c3a5213d1166275851c87570eac67342898e02115c661845883730a240dc50b582ea42be0a981ae97bf19145ef50ad81e2124401c405f80be27f42e88a9e9b7f36fc187508b86760cf44f84e3da0b2288a3eacb0f15de38f43ea4e03862e422c70146418c8218fc62e50ab81c600d2845c0c906012dfe7ca908b041e2dfa84bc5a9097e168a84ac1590c41424651c831f14a9423e51d831f14ad422e0e18f94a10b0e641b9507f866a0cfc4f9507982460e8283ad08102813bf618a830d06963bf2839c3b1051a0e021efc3df163d41b6827861a9f973f2c558506b89ee3c8a820c61508aa01ea7e5ca9f0c6e2a9248cc91916ed3e7634a8f129f170fe41fb800c9dbb152c0c38a609d5f13cc22a875f0a7a3ff26fecdb104d20714278876105761f3a66fc49108a9302e30d86170266139c0334beb82762ddc7ba83830c42413c49981650a1a19b25dac13916873dd45a14b47876235bc6054b43800a0e0a59ecb4700f929860058eae8b770034007800b0c4e16ec4b04935a13e24ce3238b3c9143152c37047e592be16a2370c7ad18b511760078c9d08b902861f280a088a313b4007432b80ca337a142ca4f20662a72137c31b1979097614a83d280eb188409d825d04b200e424d83cc80e301d428b845900e2162c7e54071850a01d4038826f10e2214c0388459050a09bc6a688771aae1f0c37688711f4a01d431184512006162c22b8b11065624d4445893288a3188409c8948879b003c09c862084df01d445083cd04de113c32a828508a2188466380130fc90f3603a88a10c9e0e9414285170c46115c3708f2b079a121424684c90b422faa450c28500ea145c3708f2b208209bc00984510c42056466387e5827a2edc3e946c19fb22c4a22cc6c10ffe1162360c075050a11640388b430f49116653086e1050a01c43f284591b2a322222cc8a114c201d428b86e1090a1f9422c84830026132436083cd050a188c64486210c9604f404081751ffa1b3444d8f8a9143298403a85170dc21f9422c83cd050a188c644864b00ce123449747e594c21b8403a85170906004c24284c90d820f3479582850c4601c422b87011912188432587e5176a228409e81750d9a221c4458935126637f2450c07100ea145c53086e1050a322479587e5176a) (ReplayFast.packedGroup 6 0xd3435341558e76111c11c8899107e178430d8617227e257c2d480f3198e018c03088b907da327427885390a5a1e743f940d1814a0554068473b8c461cec44c81cf1a7b20144db473b8c46201439d89b7039d34ce4dd8a108e772ff44028239088e1a9c74f834d144e0b7c3718ac70e762c0a67fca9b1d0e293266dca7b21ae2c2a513ca2719b619b2513c51b144d336e0b2815f0889289e28987fc933735f408b448b8026454c310423984721ffc24548f981e236da474ca4f0e7728c46218a10891708e440182391002122c7f38a4519fe08e455e873b15f2336c6ca888310da23e43a58aa91336119456788e9110621b415e88b502f240b42fa8f7d140d23e667f823919b63654441886d057a1e842458b0b0e762c1c57c876b0e02289c6428a93229623e267fc48b1fce291466d848b047233fc57c8741171a34f267fc48b161629ec39d8ff7160d336e2458a7b16163f9c5228ec919d1256e18d833313e91b7664e800b02b5122e11c88010472200c7f3873b0472358424586dd13361d2c84b85e10b423314442895b1fd633fc6c88cda9337444c11c46dd858a122e6b082391fce1cec3ae86dd09163654441810f821e21b2217c99b1b22285c536842f1469266e53f8a2b1492384c54b410fa2b6100c200899b15f61efc0878241199f002c48a499b933636445b6c82314e5266e4118ad28dbb08e436e90970bc203c407985a1092a12446628c9d0b4e20e42008ed48dbb08e436e8b6d106e21c46158c2908061172245c48b0e96266c36fc6df1505266e4cd874b19b61dac6c88f1f199d336e53f8a2b149223d454b448b8e02122c66d899b872a266a66dcd3319b61dac6c88daf14dd36463b58d909a6734cc5384d618472457c3a58d611f95311e623881d16353f2e11c915f0e961cec3808fcb10622db28afc73b1fce112a623c81d0ed62b1c6238ab2a27f186c30b895f12113f2e89f848b1f9625a440e83951b5a2b1a225c81d039e2c6c2258b02a2bb2c643d18b20a2b7208c56b51578a361e7a89fd13f09172c042458ac4a27f207458d8cd5160544be03c807d00f631da87ac03900fa43d236ec23916da20dc36e48c5801a231288fc52d223714242b5511396da20dc43886dd10da444c61482bd08b943762328ab2a13313ac3238616a07f2074542448b95ea2b5c2d68ab108ca122a802c00b223d336e4b48cda9a672b044828a888ebb2214610473b8472200c69982390e761d746038b0d0e8e1d147f3844716da17943714d338472200c11c875d180e1d146b082390e761d74603881d16061d145598ac708ca2c84542874714622bdc31b8fe7149e0e646218cb71a66284418d8ad91d3e29aa7ffc1bf006d2db65b685a29fcf201411c475d960a20743ae8b149ac3111c5c6c5dd17ca2db62d0895f07411d7611c888110da1edc7ce911b10e20b142018241021e1f5a36ec86d0dba21c23a6c31b149508e6001823916211b768028b8c8743185c7ff862084ff07a414d423984fe201c0018b1d04fe1e9411c86dd16aa0e843e08a61101a203c8a58ac315e618dc5ab46dd8006188c58e827f101e2d5a1d0c00304fe08e43d286dd074244bc53043a1a22a1e9211cc27f000604343d283a10f7e1f04530874d1f46186c30b8137025a13ac3ab875d12da019c0f1880f079608e47f343a180062a6458e8a810f4a1d347d18b550c36185c2758fab0ed20e823a6c003163a188c81f427f80062c443a6827f00061e943df87c114c20fd45b6887f10e12db63a687a5000609fc3df87c114c22bfc086874f162e2c743b58b6d1f46186c30b8137025a13ac3ab896d00ce0b646b090dc96db000c57f810d22ad1d360018b1116da202c0018a9904fe1e943e087bf14c22db4525850304fe04343a6800315021e9489f909701d242640798a0d15e6299c8acc3d71d0d2db60018a9915fe04345408b17120a2c7213fc0031622000c3d28b6d16aa09fc7ef43a19a124514530427f84fe0e825b6d15916da1e928acc00315fe043458b8b1d0ed62a043d2887722b22d5430d817f1f5629841f98a98a2b32bfc8abcb17163a411e3b59046a2ab0fcc1fa8a6087430e8443b51538a7213da88bca7714da2944539911713ed05b6040816ca2a3100443b4239825a04dc033823900f1453e0fe83d712a1453629e853908aa01f23e5c08100fe1f2a8a5c88b16c145268a191479266185a6b3c7bf1acd401629e9004a28b323c640807a8dbb13c436e875ea28713c44c944fb89f621da8a0c4f11b4d44fe15e9113212e2e148028c9c9037206c52f513d82f2060c08f513b9336336e422884919b61dac1c98a96a273242c4224f97801600347cb8914a26f2c1c57c8ec919a92dbe2758b6ea25f0fd443b511587e621da11cc1db038a08e486e4f7f82fe21da257c623095d36662a485928fc3146c30b410d8f4a000c7bf912f0f4a04347bf80030fc2302440387a90efa36623f0c10d00061e947bf8f9d0f4a201c3f587e1222a30246cccd9921a61d845308269226944563f5908918113dfe0018b090f4a3dfc348910790462b527bfc0030f4a441c00187a51efe44540018b1d15862a043d2888711122bcc7d68a98a26b0ffc5f58078a26705d40a9891ea2631434310409f801a027a88ac80d021b043400187a5222a44be6918b111142117c0998b64828f348c3db83fd028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa641e951879fe6432c09d8bcd094a16842d28693193a4616133854b1f0a317614c8b80890b45fc4208801050a454c2f28367090a31748bece011d3f09a46d8876109e2257c3e782bd077a1682242c4f316ba45ac7d1861f1dbe3fbc6be91610236167c4cb8519090931768be8ff291cf454c5ae88e704d237f46d8876103e613c462e87ce91cf17847f98c4711ce0fdc8654db79d3e03ac1a98e430d1e3e2c6db518381220c428c0c035006e0c428bfc7ff039d45f6072813b0b4a2f3425241b1888610f40ae81b0a2f7207c58a5135904e34522a9c82714c50806134913504021eac0068139070e154c48b51358f5a099c1004d5996ca00342e5913499b3356455e4b818f3e455c5c04b5d89e633647578ec716ba322268ac087193a34544a84fcf9f9e1d9a8bccf7504d945de0e6811ca2eb04cc1c4517387fe21c2775c3ff2269333e6679135200a2d96775813b16c944d609c84232269333e1fe85cb07fe003c667513580fe1a5c89a917189e60f32775c7c104ce3bac2798766a2df1a5483784f10f7e2d4c310832b22ae0dfc3b1516d903a312c549516b8656455a8b4c3fd0f82316a8b3c46b1eea31540544c4d861e313418a516598962ff2868c4f121a243828b1cb13157e2bbc8198a949ee322843c1845f213e367c7b85161836605747b8512b80fe04e430d86210a1a367c195866d070e058c660912b09ee0054136512b89e609a403c4f9d8bea381a22cc88908b23e74691915522551166444845910e10876129824f055a0872735c60f074a215c735515f9f5a2c728adc40121e9454e87f8502a25b44b40204d5586c635527bbc5f11eed452e0238df28d7f0d8c35f80069827225c3a28567182544de5488f2d14093c7e3ff8f1ea23b20045664d2d8ff634b43fa51138016003c006880112292f9e1f98be6a2230d942fb8e98a2170fcc87a50f38016003c87950ff81ba111a87ac88122552586005800f001a2582879c00d12f543a63ff8a82a1af1df42a550b385221fe2857ce7721fd42b64008a78a12b17cc0d186c8817302e42bc439d9e060e72716c0451c59320609b8c8084f7327413d48f9802223e2473c69311cd049620081248207061c08150538f7244140218bf110da1a6c82950898f72220c43686810d1621bc0c3905381221bfc28282b50ece152c2878fc4a007152485946bf913a1afa660c13b198138b62f68e2c9bdb00cc87a4c819ace320213dc08704f5377e1f38dec8e4b05f439241258f8a0492081c07f02051d6e3ad8dde9a1f226468749cb8d32272a5afc26916bd3e5e0078f969fdb1a5484a4e039c0638527f5c58d1fd93f4e34890029f7b1cc48294f6991164442799c34521e5383e0308e0e9dd71f048854e538d1a452a3b7c76f16ed22be2e988ae926f24dc7d144ad830e12b26b0c5d91ed134362b38d0c91f7085447d48ab882222aa699c6811fa5116e175845a8ceb14ec33a4cf981063ef2226c85f0899313e14c8c4e8837022c046841a999b1df48444257813a095a01dc7ff007532ae2d18e530b51311e2f085a3215a1682474c8e916052e463fe8bdb0ad100ee400803a971b2b1c54e8a4f1a662c825b6c9eb04a12b3e2fb8eea955317d4482c367107d22ae7e5832313e51c0e1c68f2c885f3b1c0428764841f05b443b415582be0622087cab915123aec4fe403b82aa00ec107810e884f29a451784691721083e10781ce821f33e401dc1550472043c2ee820f0076226c6b0883e80770554087820f1b5217742d1842700762be440e8b02841f17742d1820f1b51109e53d903f041f220c662403b821e05545c6803b120a043c0aa8da9092212542ee85a3007608e421388830d4e3a7c7f580f101e6169c7388cab100a083c15782b50896094472484bd12661b1c857861a884f043c0aa85dd0b4600ec11c883f100a2ff43e48feb089635fc4988f330c35043e88e823902aa043c230842f157a2b3c2138a07199a2aa423290e888c3226c2fa8365107d109e11c8427088d10be0aa810f113600ec11c82c5069a20fc2f8875d0e06311a213c89b0be220fc1b28363008e3654619914b07e622ac21384d70ab6003c230410fa23a043c5b68a7a821f00ec482842f007605541628703021e220c623410f8076111c4028155021e3652217c03b085e24165838905152510be0aa85f1058a10bc44184469fd70d441a3844a885f00ec0aa8239107e20141a8844b1b2a0f54217403b82aa225c7f5803b069a343c5c682c480773fac0aa88970472435c2ee85a3171a159c01d86cd0d8a057c0bb81aea1af0b1486b81548077225c2b3803b0d8a04547c084d9089e1182874cc6517f91afe16f825104a606fc82581f1088a0a5c35f4feb82aa3fac11c8897107e177486bd0d7088d3fc654589f91fe22a1a86bc8971b2a301c5c18f9d0802100c39d4feb82aa08e444b883f1fcf17741624fcb86320c744fc4927957a2a4c52289bb140d055606e81548e77002c0078ced22a6018c286892682ab0a140aa873b1d9344dc585473b888e073c353881d100a3a7c5638a4f00b2284236dc5f7008a322464684da82ab0554142caed103a2bda0aac80502aa1cec1428a8316422a6c36d8a4d21d2186a142c80502aa0a1440281550e763b545388a8914760f7430d81231805336e7648cda9dab18dc4db4285850a2b1a0aac1551ac3) (q (ReplayFast.packedGroup 6 0x11fe0438d44850b20045fe87ff000a0a1466c81cf0c6e3b24674903e88c702dc17b41b185ae0fb40d8443980c601843cf43bd929a26544ee88bc862725144c689d511790016002847e8437146c3cd41dd807200d42d440058ffe0c4c10e9153000a17840ee9111077a1a3c34988350436118c32f43bd8b462d042428931077a2d0c00883e901e907768a980050bc21ffc21c821d03ba1a3c349821b100a200473883e704ce316c85f89eb00ca13ac0f987650c1a146466f854683bb17842d085a3092a12441de826903ba20144008e7107ce35a462d907303e637e21dec5a70bf2432c1f38cc0800b1ffc21c8313043a454c40083bd000a1a3c3498835043620141008463801a0f9c37042018a8e1794100421b8d261a3c86583e7001508064bd890d122a25c448d900b128100168a9913f0656126c231801504d2080486881f3094a0714484821b000a23e2231d15308c613ac3c089bb21a600e21dec7ff100208748a98cd9077a1ffc2cd4463a2a6118c89f4439900a11fc8a986db0d261a3c10e87ff06c61ae418987cf0bc21d2c6ba8e99050a39c41f382d304ce316c1c090bf071227ac1c5843909d635f41258acf1ffa071c3b48cdd19791f3e8a986db0d261a3c400821d0ffe0d8c35c83bd000e0b7c3a388350bca012412882530122432c7ff43bd8d261a3c1428e7117620f9c62d89c707791b6e36d87cf08fd1b6e4009153043a1ffc1b183130bc21d2c5a08e990b461b6c4988b4307d20f9c73847cfa2a608743ff8363062644fc513859b900208748a9859b230e09a46d890c90ec213c41f387ce997b29345348a0f19570c7465e4bb1850a39c41f3826721963fcc2798b590ece271e3b487a11f722c0458c89c71561289e44c82df0e8e289a5c6c08100fe04e403c83cd04da1434465459ba2a63224189821d227e45ac7578ff30937432c09d83e907ce2f3422e44638cda04cc3108cab09e600d2189c21d07ca454c1a68bf701e60c34231868f062627ac62d847e88c7118c10e83e5069a0c3424d847e89db0e2c485449ba17e0194275909f0a3636c47ca4463a2a608741a68bf701e60f946e3830d0b361d6c23180871dea13b424d86210c2e04cc3ff866d0a26145c28d8541132e199c44c82df0e8e1ff210ec6a70ffe20148a9821d00761a4c34786e3171a207466d46e381d60d4c37148e785aa082412846e3a306390a10ec6a70ffe20145fe821d0dc6454c2f091631bca239c5d848f9a1da0e1a41ac4f31fde1eb481746e38d4e1b8c10e91531b6e20d454a880510021ffc110912517f920d640287ff22a623e434786931bca239c7f7800d001620d48c04de587ee1b826bfc7fd0fe60ac41704c8794a627e450c8a91201628da371d1530dc615543534bb19ee22d042d1912b193915562f083510b3615543ad8b4116bb03cc64e490b921621224ddc9090c411b8e37186a685431da415048f99ee223e2493ca051376290a371d153043a0d443ad87ff100a166c47c8abf22a608741a8875b0ffe20142cd88f90dc62bba2aac59b06a22ec42d48cab061e081431083f9012204ec2aa459b86a21d6c2cd88e691f34344895845c8b370d443ad859a8dc72c4c31b8fd88b8716842d18485092a321a288c511153e170c4fd45118b7e17344fe423f8b42168c4af823e8987136426b85110ad9112e6bf87ff1149087635391530ffe229410e86e3100a073c26189271002112a261c5e101d60d4c47c85a5098620fa371d15316ba179410e88050dc52d7610e804b22a6201447c86e390021b8a10ec7ff114a454c10e803b0d261a3c1a8880116ba39c423f8209062203ac024830d056a0abc15e854b0ece092414b8615170123e679980eb06a623e40ad4d05903a2a4a371c6e311d323a45634c8792622f2e3108d050c35087610e87ff10020a1466c859d1f722c4a5aec3511ae9166e34786930b36021c5d848e78d1e1a4c5e5475b87ee321a18cc3190642284a0f4c1e90dcd12162d085a308a608fe4988620843b201466c821d100245fc420828522a62d742f08485047e3fcc4738e9f090a168c5a08de501d232746b4916b0c2e1d6c30d4d699bfa35a45bfc29503e5239e8a985e111ce45ac87785a31682185c30d80f30eb632725aec21d100245fc420828522a645f45ae91851fe620d45bf8e9f8d1e1a4c0068e011d3d2dfe8a991871bfa2dfc0f9832b227d461e8b5861b0c2e04e4278875b08b92dfe1348b7f1b621d8418684f1057a1f3a8c2d15322fe45f442090cb02762f3441a918d0d4d45f6400917f10820a148a9823f22fa461a877c68f0d2640d4825c29703e539262d0895f0c2d08fe400917f16ba454a10ed17f108222944009153043a17846bf8d7506a22d74242865f04d237943478693001a080c72481c51d3e1e7c28a8519047d3a7e2a583bc9bcb168c5a0912b01e91216865813b179a121434991850015121609d8bcd0b462ddc8958d9f22d635a464e421da2fe2004420828522a612140248b5d043a379441a88311c0209a40088dfd1b621d847ff84f10f9e0ac41284de58022454c74f916b209644fc3478693094a3792825c26906a243bc1028f8b1c921a3c84f421d9fe6461c865813b179a20d4418918d043a262c8258f84a31b03c41fb83f9010e0c425aec84109e62d748b58fa30c3e3fbc09982670ece0af48c5c3812313) (ReplayFast.packedGroup 6 0x17448d813902760dfc3338fa322d62d6248dc03b0e6a1ca43ff805d0c42186c28684f322d619b42a58163198201e4333c1dd0ccd06c63ff805d00761e1c40281b08f0f12340488b850ded144e15e87cc84bb0ae437f405d807601743978513181a0972289c05d0ffe2fac01d872f0a26020404187b1047e117437286f5093a14bc03e8207038635bc1c481330f0e226484087e10fe51e1e39789951a7220148c4451380761cbc12ec25d0a2622643ff8beb00761cbc3c380370f1a0cac5c6848d001e124c16b87b31a59097601d872f04ba144e61e8bb5001909763ff8beb00761cbc3c380370f1a097422983cd0c421ecc09986f70cda0ab428d85130fed00de01b80390df51e3630b861b0272123422980388f0f2fac56787a708be19640998bae84bb1ffc195803b0e5e1bec37a87b313d609b409c880503a3367c1c2405d807607443ff8beb00ba097404084a10b4216a42f280f5069a0c344008831042632248a686f484bb00ec3ff805d100209743c38b43027223ac13182a707011e1e01d87ff00ba2fac4008c8704bb2fac01d891b22d6185c7d187570f1a077202ec03b03a21ffc5f5825d06561e1c0408083100225645a28c47047e1cdc17182a7204e01741b28e04988f1ffc1538d6e968b00ec4b98c89135712745a247878f0e1ffc12e892f900221aa456c36304160b4c125478784ba00ec0e887ff17d6126c3c3916b159e009c39a892e8f0f1ffc3948acf0f0e42fa12ec03b0ffe0974456894b9002229e2ce913916250a9e2768b1284bb3c2c30d813903a21ffc5bb803b1f46427c1d88d71006e00e432c807b0df6229c394866683a300ec40082a704ba1ffc5f5916b1912252c04084a1119216842d481d10bca03d44188c7a929700ec15387ff17d62004644825d22d6246c0e888052256367c64988ea83a30cac4b9810708aa143433689ab03a1246e5f5849b004e2426007800d03b909765bb86170c360974250894b0a72242463e81dc84bb2ddc30d88050ffe04cc09c8c4711d6246c1c0825d18e2321e08385a11062231a623c61b026604e430b8b771f4613ac0ee90611097097463842a79096020c04088010076311c39a84970dca14cc15387ff17d6321c00a8b89184a407a643cc8916790a9e425803b188e125c5bb894b00fa0a9c6a14c479096020c040880100761ffc4028b43026635f40d98c4712b20cac6cf838104da070c11f8737106220cc0258121061a123a623c84b01022d0c09981b3100a35f43ff8beb100200ec456894b0c2e01f429a845d17120a9c418848f00963aa25a0c7a10fa92566464909b22d5252e041808108a2185a153c21318fa10241868539054d22b65bb87bb1f461e3403e484b900200ec3ff880517d644ac4568735109645ac6cf8acf070223ac46382631295212e01d88ad0e6a2d0c09987ff100a44ac5f5884b11d6231c48d849300720e0412e8d1c915b1ffc402912b168604cc0d98801007622b48b58d9f12b20e0447582b3056e3eec5a086f6915b1ffc402912b168604cc0d98beb100200ec425861711d6246c1c0825d18e225cc22988c7115a2d0641888330096334c703848e959f2fac24d8027001e003401c80e092b32fac400803b0936009c497c00f0ccd231e37d86f505761f32456c7371b05212e5f588010076126c7d186670e6a038401c86c18f1a1ef400640e181c20ba2333c4a305d21ef400690f31ed6276c8028489002d15563e688d48a7b1bdc10881c312b24152247cabf190e3734697448d8df627ac37a40778e6e128c5c4807688bb14e429a86f4847f1bdc29e86fa80ef128c01b86fa8077037401d40758b9622b201dc00500ea43fc33e803a80eb200440287ff000a111c33e85dd1b52168c2aa8077113601d45a08d0f118e32741f3848e80eb19f42d185551c92257c3238933210201d41c083e507ce08fc22e81ad0a5e1b3203bc447000a177433e80771682168c24686a68aab04e40c18b42891b20143ff8c470aaa03cc7c59035130e2b3c1c04077800a111c33e8da912be188409c85dd1c9224cc03a864b0c46168c40287ff091a01dc360448d800a111c33e8da912be188409c85dd1c9224cc31188010ffe12345c28993125d12363ff867d1b52257c2ee8e49126601d43118801100a0e04246838b0b3a212c589448fa1022d0c5f58cdd070204e409986670f2a123a66ecc27217d2aa644b87471551336e58d8a9d16062d3c5904cbd8a6a1342246cc2716862fac0999061091a462412e8dfd1fe5309e0328647213d01de03b845f0ec52d1e44d85f11aaa11848a5448f9316019c5a382cf1fe6123c7384c0b9f06462a247c55b091e11446134bb1904e294a5b6c68309352b3e4c38a27a2ea097235fc8970e8e1afc5548048938f21541c449bb927239b480290f318863ae24cac2e1050e0a441c04971852e07c217ec2fd00cd25364998c0a92830a348c4838691431df4450491b96ee098c12c8c0b00f522f63138835904e25423e7d03f14f51b861b281ad1f391b6e13089250ec9183644d81ad0bea1b222cdc365035a17d408d448d89e63e8c4998c4f0919126e142813917d6108c03c428580fe02048b8400581ba001210ec3eb10e106c6040912a800b454c002803b0d261a3c10e828503621a9a242c89906c6001c16f87470bca34b40248b6c836322641a686e30362))) (q (ReplayFast.packedGroup 6 0x2c131c28517fd097639781c50f0e004c00785fb0f660a1415888971002302c3fa41c58a7614fc37a41c18ffe071402e803b100a097440081c11066098c09c81871dc6108c45d4263807601740e2880504ba20040e0873717fa00346388263125e2dfc1c08f8b10d507060e0807f0272061c21187cd0a7907063c3800d18e2098c4978a270381097601d8805038a017420687010e6e1ca4289825d125e231c09c878b00f213cc76f916b0ebe01c43768996918f002c00788c684bb144c01d840d0e5201743ca8071020600ec39a8737009620140e2805d0d4223ac12e8599020e167c09d80a91066458447c8161023e035a12ec25d0075144e01d840d0e521cdc38081c500ba144c48c892f804e1ef413387670c2a317447c49198d063d7c00588c783fa14144ed8e6d002e1e847cb8c848a270174341803b081a1ca440281c511d6144c37888bb10660fdc18648bb948e21ae589859d169a378c54e4513881a00ec394879500e209760e2805d124609745ff904107110976289825c8bf71a84083848c881b10340e2805d007617ec43586a1091a1e1c865810690d717ec206803b100a017409c884b830e1e2c01b84f31dbe367c1c1478b830a061c8b346678d422d4424645fb881a071402e803b118e17ec03f8ddb050a1e1c5ff81068bf700ec0e2805d11d604e40c391790711103601d81c500ba1a0c24687870a8e166c400840c8b371ef4133876717fe13cc01c45478d063d7c260c00b006d103601d81c500ba1a0c3c388eb050a369458942b185620ab437b428585660adc37b41c58ffe00ec02e853f0a7638d46c680830102071448d8213081a13020e2c03b100a017429d853f1c6a1bd429b867f0106020441881c51192369c8b58519123226ac2a341c58d1e19fc04180810f2a01c44d5878b12320cac6cf826d1f09017602e803b038a0a1439788970f62157c22e87fb0fe60a4c8a34555959a209c52f44c19b7235ba257c115008d0a564eb8afc850b071402e8295050a185c2968f5a850b071401d805d0ffe2004142886a885712846d4429b88c2226c2f884d91aaa011a14ac05d0ffe00ec0e2828508ba24bc30b428589e21eec8a441c580ba00ec0e2872f050a0a5400a8c3d001a04e45e5429580ba00ec0e2872f050a06c401b894d053610ac1e68453052910ae397807f04b21e1c1c04295853600ec0e2872f00ba0a140d8842b091a04e414a8382853700ec0e2872f00ba0a140d8878d006e253421588970522313c3fa87b3001e04e45a1829587f2350a142c7a7126a08ce13087830ec107060df81c10dee144c1c041c58466005402e87ff038a00ec40288010b3a2f2c09c8c71050a1cdc39a81f300ca15ac2578f5a850b00545e58139001a08441318c71100220143ff88c70f0e14f41588381050a0a5444d846103e60d8c128883f09820122142c015168a13dc30b86210c9604e4425423380ba1ffc0e2803b050a1ca43ca8737100a06c40f78973085608cc4a68065059e0ec4475813920ea0a6a215c1071b5108ce1198284853706c44b987370e5220140f787ff0f2a188430d84531266155412c8b35070908ce119803b100a1cd439b804b038a01744158831106640b414d842b1afa45dc85a442b968623e40bc88ea85370a6c2158b42846700ec39a805d0ffe20145a2856b071607147ad8623046510ae1868cd30272021a14dc51307ee05e42824285838a01743ff803b118e06c408380390f1a114c249862312660f3403f8787050a350c18a830d06a63e9a142c259100a0ab410588010f2a07bc14d838b0467212458941c580ba00ec11981c50e6a1ffc1428935105620c48168179001a31c414b8026850b126c36041c5846609a402e87ff007624d403082850f0e0fe409c838705f20a540e286f31b52350a142c49b159e0a5c6384233807608cc39a87290e6e1c0402e87ff184e24d4402856b00c20a142fd80d5084a10ac3de83c10b3626ea2fdcb7721f6002c6278026885710943d087bd13b607f40078e6d1f2e321400b44258cb213cc6d34285926a018440287ff00fe0a145b68079198205e406b882b0bea1b32119c05d0ffe00ec6138935100a0184212807f050a2db403c8cc103060fa406b82330bca2f92212c78717d62b3c01b878909e6003c3de8da6846700ec02e87ff184e201449a80611a8608cc3c38acf23124182119c3f916d906c609d866716ed017601d81b10e5e01744f58011002a30f445d80810f62303411f86e50dea081c10981c30466012c20680fb100a22643fd842b084a107c41f8387133617ea5a2c0631b3927ae01d81b10e5e22ec3d8845d0dea188424e90f6917706c43ff805d00761cbc45d494b865619b413681651f09246e27889ea83631ffc0d8891b129527ae3dd8b8a92b314e429a8c7c923700ec40088c909e245ac30b4667a26233c20d8c05d0362199c1f483e70019199e3ff803b12361ca439b81b112b2005401d88050cce31c40f98065065631e24acc03b12361ca439b81b10ffe00ec4028667001a31c48258026923701743ff803b11771e1c1f48667900a44aa0d8c05d007606c41f483e70f0e199c47541b1807606c4333805d0a2622ec09c813b11d602441fb86ff020e350a45dc03b100a01740d886670a261ffc310861b0a1a0cac6cf84f71176114c12e85548ccf00ec39a87290ffe) (q (ReplayFast.packedGroup 6 0x1a54131815b03961f5c4048d2b00f6222409d8f2311f213dc4088b448397056c1e687af095a199c5e387f10fd61fbc0e5861508a63a9c1c441cb80e2115430f851d0de204cc6d0806682b720340e583cd02b601c477c8c7f0f29056e1e688030eaa072c167815b0c8a2eb430b8b77027211444b28263040e1f0c780415b9006072c0ad862b0c9e346c3e181b1179604e4262462b9006072c30d8b770272202468d87c3098b098c4b2415b83960b3c4d5815b001d072e40681ca88eb199c4b241cb8d2a0f34401875508ea18ac03881cb1baa199a23ac6970d2a098c45983cd10061d5434a87c5041611d425186fe88eb200c34083fd210611d41e687550f8a37a46ea84530c3e04cc40487951152147484082d3098a019a23ad04f0c9a193c3088259119622a21e6c8a7101a11d40e0c2cf102e3be40e083cc88eb229c34a869708ea1232453c803114e22ec14e491988ba185a45dc2cf0606415c1fd87c3219a3452453c6950d2e1a0440688bb0f5e229c82a888910f621a4408828505620e241c0813323122d14479c5690fed23ae58086a91c95231e10581c8917722ec40488c707d61a046f486970f2a0df43338201050a14748408380918f0fac23848bb9012200c34a8697054e1a0445488a70f8a22ce33387d6915b0e8427b8bcb00c6331a1bec6950d2e0df2453cd2920a921ae43b817f1796188422986f4841f1f0c107484b8f5e2e0a41dc401125120e6200908284e709cc45947cd99da11444ac90e28f1728bc5808fd715051b067bc84c28d6b0cb44f846678d2a1a5c00745fb8d2a1efc878459b8016003c01945998ed6297a2a3d14f11f914f64138acc8a271a545f741038e5e040a247c8850d2e2d82242c7bd175110363dd914086fb128c246425d841a0d444968d4684031174229848c83a31ef43b3407580ba01d434b815b87fe2ed2081c7af20a901d602e803b03a201d40ad830307f60974100801302760df45ff83830d2a41dc68a887921622d941a3810284bb0fec20482131cc223cc37b883910dd080602e81d102b60fec181803b0402103434a8d15216220e4841420183a2056c181805d0076080434a8d150f8a38fa0e8c05d007622141f58f992106404c02186951279056e02e803b04ba1a4434a81d10e6a098c0ad800b07fa3bea131c015001a128c3e28df682b7017412e869101f600ec0e887350e6e012c3948695090a0ff45b29083106e20e4402815a83a3017412e869500760a9c0e8800b07fa098a153c00d0b961f1429e41d19002017412e86950076074443c851304db0ff484141d180ea017412e86910a8e03ec34a803b0a261f141fe8b6500f61bd443784530dee0a14402820b00960744136848e83a3074430f426d826635f41368f89054d151e02e825d0d2a00ec2768513801e00da276c7c500f6124c37a425d80ea017401d82cf06fa0974206800d10562fba206c03b0e5201d41be803b00ba0b3c2068485801e12065b98504881b017401d87c300fa26ac67e8c8886fb00ec02e82cf002204ec5bb800b0c421f0c27884e319fa252a167c3fd1f49097640088050402003401d805d0f861bd425080fb047e081c372891b04ba2fba153c83b022d09b60998d7d0366046212ec04b105a20bc0adc15b091d080602e803b006e07043c38fa5001d07063e1849d0de901d602e803b2112220c3408d9517de0ff403a4103968a367c83540779386297a02ec10300ee017434981c080ef00ec02e80770e5e0714100822f987a0032100c103007601dc397889900ba0714246822f0d42166441f834d10021264242849f0f0e20143338263040108be0e2822f001a151a117c7b305ae30bc65486b721d501de02e80770d26040c0e0cf191a850286143826c80ef040c03b87ff00ba00ec05081c10e5224bc117891b001908be01d805d020601dc3ff80a103821ca4497822f1ed643cc4ed86371f2e2112117c7ff0e5224bc39b8d8d0a6e14fc4649143042e1d9c6e28b8107ca0d341be8e04838307143c3848d0d42127c2cc90cb0cbe2004497800c814300ec40287ff0cfa19fc0e087370e521cd4497804b010e32744dd80a10dc1070633f8787091a1b0433f859b0a8d01de3ff803b00ee1ca439b810300ba20140e0882b106608bc33f88a6845f23ac6388b7f1bbd070601d80770e521e540388737020601741178b13038225cc09d825d0d1e23ac27688f884bb1a846ed82a71b1a050410b41c1802626ac00781c1020e1a82117c03b00ee1cdc394880503de1e5439a810300ba19f433f88eb07ce0b3c11789730946248c5ff422f9266040c01d805d0cfe23ac03b87290f2a01c400981c10de2114c081803b00ba19fc47583e70cfa3bf41bc41c187ce248c22a861509ce232a03bc03b00ba07143c388eb050a2ffc158848d020620140e0801518e208441c483811002184430a90810f2a2dfc1b18251192a01dc240867d0ade14720e0c03b00ba07143c388eb050a2ffc24680390bf6113c22983810076017408184611136201484083b1100207c43ca88ad21721ad46c7883e8207017401d81c10e5e1ffc0e28103002a30f400686830272061c2358423100a367c5a28c74820700ec02e81c10e5e07143ff880502061e9c7318233045e04cc12e8683109509763c3859b20a9040e01d805d0382040c3978805038a1ffc3c3825d006e) (ReplayFast.packedGroup 6 0x22ee59e84e700ce438c096800e89cf018c2738079027921ae0078dec8033066419180188403080453d47cd8d562bd22c2c8bb161513fe653859306fa12fe03d82e90422115625f86f686fb124c22a40c3818617b42c9405b80b618ec27f87a906fa409202dc803000618ec1be84ff20f22c743d488db00b622bc408862316ad016e40180030c760df427f87a911b6016c11c87cd0ca2413c326845f1fda161453047cd9006000c31d837d09fe41e458e87a911b62a0402d823916aa298440887cd21ce292a386c3f30f8221ca27fc37d0e1a18ec3228b551232200c001805b10d613fa48cc70d0c760df446d90990c8a2d542b588030006202458e8bad1f462a0453087c1123245143b489251f563da454c49199006000c386837d10122c7458b88db15022bfc3b5886d1f56222c54c470d901a200c001870d0c46193c499470d80b6200c0018b0915fe24645578b1715e61c3449787a118d21dac768492f86fa3dfc30d4919901a000c4018b1711b62a0431d8aff12322d543278811163a3fdc52549199006000c1be863b14c223ce3e091150fe1236e001863b10062d942fd880911973bac53048bb960e291453d8ff715f122ce4ed8eb911fa3e5c7e64153a212054a457cfa30c2e186c275812d08be3422453c7a904664302435cfa30c3612940be8ba2902f208c56547f19012408a3f5c80d20091f565498b0b1f5629ea3e6cec70ec23af415587f68f1b17ac797460187f61802376c3eb0329122e09d81b10916188429687f7050e0a447c246018606415c7ba87b70f6a04e468a44ad895a300c421841314d9072e0e58a4c8bb32a6c5348a4d15060f5c0e545cb8fee1da4256458585a223ca23ac8030d22140a1bec6911006016c28142a794fa298c5898a47152a0f5c6014201948a0e6458541dd887e3b6422141c1801a11d2070d0810705016e02d80e120a608044448fed110e1a4483c8d4d038224dc1ea87b910060a9c3118651209e193422f85690ec239cc2a5828703ba14143fb8811080605e4399836b1ac2241c4db82cf95ea33fc54142a79fda353449b87b90c2e186c46584eb02fe1fac8a2850484032034070805b0d2235340e08937102e098c3228c6b175a174c0c18d9883831ee434882cf21e22de428240e1901a016c34880e10f5e35940e0807f10d61ccc45941c180b6070407087af040219348828889054e0d5634880830942083c74787cc854f3594048869106fa1bfa100c0e11012070402d87af220a22246b283d504021a4430b861b1df2048c0bf85491196164c39988111b6a176436f84ad0396210c6018a7714da368c4fb41c181c2016c3d78691059e22ec5bc8505094216a42d085d912622c8a0a9cb01149a3f0c51740e180b61a4407081530f861f1415386510c9a31dc1aa81c08aa304dc5e5435582fe060c2458bcb176e005408341c181c20a9c327880300b608042ce81530d221f0c326904f0c461e8443888a906fa16842c287d503821c8c1aa898e86fb127c45685830b450a9e0a987c50f861e84070805b04021a44401861b0e7605f45db880906fa0a9c61b8b16854f2aac38c8afa8383229c588415380b608040a981c109421bd20e0c69110d61e1c6b240e180b608040a98691059e07042e587c303620a9c82780e107fe04e47ba40e18f8609642a880e0854f186c3c68139054d172e34882cf10062de468d90550c9e2462100c69118d62eb445780a702fa128424f8551007222b42e58d6482a71c040a9864f0b3a2d04327880300b61a443f88d65220a22a41fa85050942160c2d0415390061d5402d86910c2e186c77c8153040218043e186ed1e0e1cea300c6910c363594300817f07e2152428285930942176449885a882a71a4430d861710060b3c5bb813908a20774404800d0f86346a02dc63b00b619143408bad16aa3e8c6a6817f094602440b8405b901a18ec3dc805b02a63534436893704c63fb425181710dea024415c87330fd605fc201876120da097c10b426384c610963dc886d1a9a200c827864f22861fc445483f50a09098e6a687b916aa186c100817f0a09054e31d87b900b6200c34a869702b619a413187d71306054c3dc842509e6128c0b880910566010c3f58760884b07446eb82b50085098e34a869704c618ec3dc866902b6016c40188db0946202400984f31a0e109246dc8db0919229e4538b2b125d229e2ce8b2b114d253638f8aa6929721dc107878690d70204435493d90ee24f4200820d20aa14d437c493d8c561012499cb1715fe335458e48cb8c2e117446547158e2a2bfa497cb190e262c02465c61b02fe1e1a459c08102fe100c5e58621002a114c80448a796322bd46348ab08fe31f147d2886d07e622a2300c61b0c2e21dc0bf8405041a3c04282437d8b3a1f52100c8030f8a3e9443683f31fc1054e1be804b0026080437a86f7194e187c22782150b2604f40e6881106d618040a981168faf22244ae46df928e1b7a315c7c5175113165ab8b1c895b072c1e6cb4d1f9a29b20e5ca831d9a2a6a02dc05b0f722d940ad90f11a9a0ffc282415b8d2a1a5c282405b82b6072c1e6905f07d6200c466872711761ccc4088db500b62ef212cc9ab001d072e1e6815b0d2a1a5c13181cb209e183c12c87d708e30ff423842598f5e12b43338bc704b20b443f582bf00e21bc422a41cb8d2e)))) (q (q (ReplayFast.packedGroup 6 0x48c40482a682a717b42c9815301961524663817f0b4621c443b87e70f5e338a04fc0230032203437688030032008c04f904f0c02066c09e829c813f026401186170c362ddc09c815b0a72027a0adc05b0032200c07c80230132056c2ea90570539066e011880300b6006407c85ed03b6066c09c83ff0382188443889190fce13420edc1b10276054c310419b8046006402d880301f202642f6815b209e18043288809033507061ff8876833717b40d9809f0aba136c022819b02220dac05580fb0235066e58888eb2246109c526415b8c2e186c5bb813908a2054c00684f70072166c2b18dd082a7157465e40c3818604f602d85d50b8504360d985ed02b5030e4a38bbc814f17b47aa4099804600643db807f1006016c43b8fbd1811008e40880230b160262011c0190d2a1a5c09e800b0f6e428c00c86950d2e04f4005805b013211dc011813100ce0b4440481ff014e048c7338ca7100611e422b87b70d2203e47c485870186033c0cd87b71bde12d43fb87692212176207cc7310219030e23b806705a211e406f811b1c5a132c25c84c706d63b6c3fb876902a6070204cc80d1022006434a8697027a002c3db90a300321a5434b813d0016026400984710c22188c40188090d2219bc02d85830b1e02a406185b701f209c40868de709a2150c0ed4271842a3052061c13d0132160c34a86970016004c23880191012188c401869100b6030c0868de709ae098e02286de8187260c36f409980321a5434b813d00161edc8518695027a1a5c00581ff00b6030c00c87b700260044348880304c6100406788550bf2187c2c984f708aa01942b1810d1bce09c426a8099008d033e20080ce84c71a44401829c83ff004c00c880900b604ec79183fd070613dc2b1850f12fe2d120edc9470f9907065258aff145a314c584419b9622176458289470aaa2ccc828413d8d2e1a5409e81c0812b251c1ea809482b738b41b5811a827b006402d80c508e9033e0cd8ba6818b3054398821109d902964d88f151359026616a873e803318ec00c86810c8a185c275880300b620344048bad16aa179c04c81310ede029409b8593123e115c3e0815b10ee1da41f9840105d2098c06287d48133204404c40c5a0a2206a04cc63b00321a045d6880d101219145aa8fa30132200c0628457027a38a4067413d810e003401c81712055031631d80190d022eb402d880d101219145aa8fa30132200c2f3859301563b4c062817f019f05f46a68bb90a05031675c8c9d010e29844ed800d04f600cc01c817109ae3a0c3a78c1f03f9026603f87c1019e04f200cc811003218ec40180c50132162c4798b551872186a0adcc811c3241b204cc0c50132016c00c847708f218ec40186910d2a1a5c2b6800b16ca1f0440485870b22369c30a80a9057e056c07181db0e9e452a0adc45708f220240ff858708ee15b4337857101f203f40ad8ecf15fa25144ea8aeb148629e41ed83c907323f3469d82f30ee61dc4717415b88ae07fc59484570b0a0a240ad837d808a37ca15fc2e900e21e7c149828d17360afa1b6c71b145501c603882850ec10ba604887871e561bfa0add0510db2056c23481d304731dac524415b945e1dac51540c580b6006423c8457100603140ad8809000607fe58b8aff163a1dac131415b80b611dc23784790c7610946a687b916aa38a43c38f2b05d1031602d801908de11e422b863b10061a4434a869702b620242c5858704720db40ff87c1019e03143a780470d810db6401863b0032115c02d847908de056c40482390b22161c34b86950d220db43608033001a42343e087610ed2098c2c290510c3a3b3a1b6c47708de11e4038874f0f3e0a5c0308e4d193a38b212dc6970d2a096c0064263962e2bfc6378b0884731a5c34a8b651ab2333c69188b51a6e276a0adc6970d2a1ee4174815b0cb212dc61d40198c76006413184250c9e1934827805b06da160c2c7837d002612fc11c843b0f7e15b400584d11c62129a21dc63b10061fc443b914307ea002a1bec8030c76006413184250b060db4327864d00b60df421d84ff19be169c2d1800d01e63f7a27fc2630c76006421288030a0512fe2fd8eeb001510ee04084f119d90df631d805b0bf63564775886a86db18ec40188f284c72044131413d80fe2d9409e426380b6006430d836d1da6164c2ea88030c76098c281436d80b6186c4048617191618ec2758fa316aa17b406185931bda032c6ac8cc704c6168c11c84a709a10066406881110120064497863b03fe096e3e086688407116c5968a4a83ff1a5c34a88b283b7082461581ff1151033e03180611b4e1e7c2798ddc818b378430f84f309d601ec03381db04063bda00cc8030d22006428140a39d1a3bfc4f940199022016c31d87b902b60df449788090d2e1a543488803101a13fc499861509d611542c980ab019e03140518dfb00ce386412d876905320a4c41d801914962a047e68b1c803316dc00c83f308760afc105836c80332cb400c91171ec64482067c0cf0cb201845c08c8e88ab162425f80a901f23b6c10a84549267329c3b3859305660a1439c8dba86fb13cc1be44ff8bda030c2c984ff019613cc275865900ce423464782971a3924be34b86950d2218ec5b286270c762d9489a4019948227cc5198a3d003228da48cc53508a62f2a46dc3611b15) (q (ReplayFast.packedGroup 6 0xa7202dc6970d2a016c34886272206016c33386970d2a01c6005800d0901016e02d809500e2006401d80a700861f0410a882b0ded01c602d8095003200ec053804310f222145b2869106f6033c00c869100b62d9404a803b014e43d4021888510f201c46a080f7176103e666a8a9081ef03dc7ea8bce81ef006401d80c51f5a29740808a22819f016c04a80190076029c02188790d222ef2038c05b012a006401d80c5014e010c43c88850f822d945388a89158a2874067821500e21bdc51d8729065a35ec55d40cf8032025401d805b014e010c4428a8921ea2b040628a1d16ca29c443c8ac50726267c52b40c58e6e1212053c01900761f0434b86950d220ae415a878702e21d9c39a8d10812b1a448a9801900b602540538b650fae000c5798ac3162e2c7431b8a8119d22114058c76b20d1029e43f8be6812b1a44281801900b62d9404a912d00062bcc54c8ac322be2a0204ac05b0d22025445480a6812b000c3488b1700b62d945408a990f821a5404a8c2b042a1bfc73580b115fe03148678a2c818b016c10a87c10dfe121c00c8ac315e6121410581c90e722bfc061ccaf155d02c63c28f8f0552128a02dc01900b618e401d888512b9026621e84432102428414c815d07a1016e00c805b0f6e18e401d8d1921e90256348829c80b718e44008b0f003218e403a803b15f6201453e8a95148e025402d8a28812b0b2c1c6832d1af6104c58983d510f2420a038c3472161016e39b862a80471ce437e401980b600640118681110e2f7a011c811012a008c31180711006202404c800309890256408802316aa025403880190f5222bc75c880913b6186c09180b111fa345c60140b1804601c404cc8a700310256011807100321ea48a8880300b603e47ef807f01061e1c6a6407180461a4434a869700e202543138019012a1ea400c90491069025600c888917cd01c640880711006000c69140718032008c04a88090132200c34887a900062a0458e8a99013e01c4281409f8ed23eaa04cc8030032008c0018146812b1a5c34a880300b6006407c80230f52202404a80990ca2413c12d880d0c1e117c86c8e0f0ec6348c04389db0b360214143824d1d61026604a801910121a5c34a80230f52027c04c89db11fa07f443783d51db9029e615829c813f025400c88090d2e1a5401187a910d202640438c9d13b623f40fe8edd062a151a04cc01900b6008c85e809908be39d204cc697004602640da801900b6202404a83cb0d22200c04f80f7018a033c7ef409f82623b0204cc01900b617b42c980cb08be386480640958d2e1a54348866f1006016c00c80f9004620240a38b651ab212fc3338f6b03fa166c6e0803909aa135c2a185ed18c624e2011c8110046200c02d801901f2202404c847908ee025404f858b0c2d027e4448d571a3e157461187f305ba1e7204ac05b013211dc237847900460064404809f1fd602546ab87b70f6a185c31083a12266188c328891f0dbe02c442d912f014e030c1028314814f011406f4095813e202401180a70c46043404a8876821b026405385810ca2188c04f8feb00b611bc23c80231006202443b885b036604341318304821b05b4456810c814f026404f80191012016c23784791006008c07c86170c36347c29a81230106157408880a710aa04f46d983d5039604dc0a980611f0604c43fb807d05820b841028311062e12b4523415387aa048c23b80670b0e36d40ed84d8827b008c04c86171a3e027c0b68db2814f016c01180990c2e347c00c855d0106020430d81230a6a027c404847908ae200c07c85ed09b201143728db3162237641ea8db50a8a072a04fc05b013211bc0118019013e355c3db87b50c4206c460e409f80b6026423b88030032008c07c9057013e1944827858d0382029c086813d06f1029e82b80191012016c05383fd193a04440e680fb1282122a053d05717d6359407d409f8046415c02d80991006006407c86171a3e11747ef40998046006404c809f014e22240a987b5032219443268b6118ed064600c87b50c3606540bf873a82a70064444886c814f203405340b18aa231da053c0a70162413c13a864d0ca2188c04f80990046006440487d100b612a440180c302a621dc3d787b518ee06442ea89e6832316dc5888137120e251c4ab89e913422bd45808a8315ae293454d8b0b19960cdc1ec84fd0cee319c0c84153813e02c431180a71012025209bc907128e0b3a061c8090046030a053c80d00b617b4058864d0ca2188c04f80990046200c00c80f91012029c728813718ee100c43b88710f5e1f9c1be86de826f157413184da814f016c2f680b10c9a1944311809f0132008c401801901f2202409b87b50dbe31dc053804509b61f9c4388cc502f2163c06f413780b602c4311809f0132008c401801901f2202409b86df014e054c0bf815b923218820a9c02310ed04de20288768163027c00c880907960264011880300b603e430b861b02a63b4c2c985d510aa056c0cd87b50e7604dc0bf8871062a0c3c3ef87e906de081411880b11175066e0ad80230c36016c00c880301f2027c30b81531da6164c2ea8855101a048c404809910ee0f542018db508a2066c48f855d09c614d403384d503b7011c16d85ca8337018c0308f8309ee157429a87f709aa090c17082370621056e011861b013e) (ReplayFast.packedGroup 6 0x14dc17d43cb889e3ec21d0ca69073b2084590432b95720434195857686ff2ac42328b0086fb27fc5658c9915150dee54d862f15110de61588c2e86db1a24807436b9eea31541c1435d9d9633421aac003163d0d1e39a8741161a1f1c581433799362b9c57a862515890cae2888aa50b8e280a192ce4f06220c3c344868501210c1622e84f685f7061416a42e997ea2cdc1f78b8485cf207c05a42db90fe0fd421f42d58d3a006435042d1834e2cba167c0190f490afe10582d304a10aa624b855909a90a9e66a8b1a851314cc29f86cc84fb0bac5fe427b85c20aac157838084eb039408386fe83ff168c07481fe84e7083c41f88010ffe2ff45818b2104e6226c44b8a9d169e2c6a139cbfd00ba2a143ff8b211d462b1a107c363041e017454e835d149e2b1c1b38a110e062a12107c35d149e2b1c1b18a9d15d21ffc8148b20839318bc64841b190ca219c0c44153900600ea09bcac721ba2c0a029c13d158500660a9813700a61a0444180190076144c061908900ea123c0d84153826e20040298019026e01d4340803b21121ffc4258b26826f18e4001813704e62a0402987bf1a662c74340886d111609d454c4137800604dc02986810c7233dc0a98ad510da21c43e08a61080624ea09bc0530c721a0409b81c9041e454a09bc00300a621f413d8a8114ce222c54c83d7026e2c7213dc0030c722d94465417f8f06370c3fa415380a61a045f1815303fe060c0bf8be5174618842ed895e84eb3eac3b48d6684e713c43df80530d022e2c49a862121b243da138c00f1189083e029868104b2072410780f303fd09663e091508393353420081c8841f014c3408be51746176c35d8fa3094906c60298681001e00340d8413780a61a0409b415b87f621c20a9c42917c5030e3e2886c812b0684886405b8f6e4462029c0531002014c02d80190076054c3dc886d110a353442580c300ea02541078f8d19de056c30d85a304b220dc37b415b8032014c03a809500b600ec0a98d4d0f7221b444280c31096083c7c6815b0e6a1bdc30d8259865645ac4bb8760841f072427888c90fc210320adc01900a6016c01d81530f7221b403a8d4d126e056c251882b0de9054e029880102a5056e00c80750076144c442820e82a70064029803b00b6056c43687af0186054a120c453094506ce39b825c82df2114562415b8032030c029888102a7054c2478075164d054e00c805300ea00ec04a815302de2214433815b04ea14120b7c053003200ec04a805b17de25220adc15300a6006401d809510ce056c39a86e482b700640298075012a054c442840510ce2204061803b00b6322412c815b0c46185c0b789590481056e00c805300760254061805b191209644408c8d00ea054c442840510ce056c63e816f0362150403e84e30c2619b40b1880501520c2c37c87370dbd06c60058bcb036233b20b7c795003201d430d8617036201f4271813100ce05bc40283cb036505be00c807500761cdc0b741b385ce09ca0d8c00b09ce13da0adc01900a601d40618881036200ec04a805b191209642ce8153110a101443384a302b614d41d0880504e20d4c1a881b321be0882138c0c300a6006403a803b00b62f04025900317fa3f3411041b3862e0d4c1a88574836329fc53c819b99aa2a0a0a9c053003200ec04a805b02a621da061c7ff00a7000c57980191586014c58e863703622a040cd80c308b240ea061c00315e600645618053163a18dc061419b800606c45408af300322b0c0298b1d0c6e203c59f40c3962e335457f4053800606c400c8ac315e6066c02d88410c7241e458b805309e23f4c2438495018641c2029c6390006066c04a805b14c206cc0e48807080635943d080f31746121c58490791652014c0fa86ea83673f7c0d98a6084b70bec02941b18006025402d81b104b618e413888ca84b706c4001819b012a006431c88cb0f7e13c45e6906f22de2e2c099813b06fe096c4b641b18006025402d81b1162109d604084a106aa138c7e942718f7e333468d42638e4e1bd212dc45f16b1093622b857e848b43f44fe85c1140508c60748fd0836735340d9905283ff002c484419b80b6006431c819b00062bcc56191530f7221b411884f11192450c0ff87670ed22c5c4bb86ff090e125c55782451f722c72122c019158632bc10242318c72016c0019153012a07241224205908241c20ffc4f1170e450c6eb89770ded076e78186410739073666a8acc8397070c10b41c99a9a1ee42018504838307ec11641b390a638a20d8c1b114c20ffc7f481c083631efc0d8886c8337016c31c80950336140a0d8c4f116a6330c42b82610ec5066e6a687b907fe21b428284f11236450c7e7419599aa2bea0c8ca65063e29220b7c877080624f45a9415d841a07220a9c7c31291051e0a38b1706da2bf20a3cdcf1e8228b2080c101162e2bf438c8aac8203040438a8aae827b2abc2328afe821b2ae45a48aea812b006404a803b00b601d403f87c51f4a21b420083f31056252a04ac05b000602541f988770f822c4204ac0031532006404a8ac315e62c7431b805b021a0ff4861410d90e221dc3db88a8812b000c02d809515aa18e43e0810d1ac903de00980f6826f0e4c73d410d90da0ad413e41018e26253207bc4912029033e1928b30814f322c0b7409589f2165402d8fa50802))) (q (q (ReplayFast.packedGroup 6 0x10fc22282af05c5170e346800c8b7b14ec2ddc185001916de2738b148b671eac3d6800c8b4f0cb4650459b8ec214e43b245938f7635b22c8c7610ece143c27a458f90da21bc6958187001916361a48bf68b170fdc81b440b8102020c2054589955a349c57e458797e2160c2c2c3ff07fa00322c1cbf110e2420c34d800c802f153c00b45818aee2004086457f870641cc0ac806686d735f41b5456d904229722aac89d221d11661fa83f3001908461088df90ded0dde24f82458b421a14105c5a508b2168207ac23f06ee15542d585a50b42061433e86850d0e082c00680f51db61ef458882450b922afa122c815142108fe1228c728417017c11f873906ee16ac2aa85a501e216840c2856d041600442ba892305860f043b04575801a085c6c6423f8b56155411f83768adb1cc4246420b86ee16ac2aa85a50b42061402f820b008e1234395856d0a3235aa2b6c013030a120c40584d30f2a14c41e08f168ac70a5c0f6448d838a1232105c0111016082c407879484170ddc2d585550b4a16840c283c10dea1bfc39c820b1256374a1acc7b906b205c22aac3770932017e02f8a0d1586171c55745138a1e3f142894551830a381a2a4c3e90701151e1f4800c8a8b16a42d184990c0501f60c38d2080f71ccc16f824a80f301e403e807b0019144e3ab86f4889304dc22445058f4e1e043fb84ff8a121d7a27cc7810aca1fca27bd08107d21102276c1ad0be6236a273c20d0e663d3226bc3650bca20fa268cac30c5e2b92265c7b30f620032263c6cb0d92159c2ff44c5925616a2260cbcd09e21a3c30b81590f7623244c990e105de455a25fc4971bdd12e64ff8a1f156a310c56644b78e66085a256cadd0e2e2882252cb010e2e28ba248cae315a6282c5788b190b7219c4620448f9116257223fc28705c511e61a28e4288af2a7400c8a8c86b325dc3b3415d808a393c0758cad02f631b201bc15d006e083459b8b8503060c4219ec69b0d320032198c00d0d16306a173c35903fb226c41f416d8806003206fca8d1e122882066c16d10de14fc438408788ca27ea038c54f1a0100e64428be7185200ce5b1800a802f06642e686b2801f0a4c172400d8016000c530400b8016003c00688b4801f1ba406e800b80160b9c313400d801e01c2005c039106200e42ee8f6b001a003c00581fd12f600cc00b84910076273c31287ff13b633548894039801a2382019c00f001a002c01c81fd006500e606f88bc8067021c4b08745001a003c005803900660cc2043c803001a003c005897b010e1cbc01d89cf100224547fd8465019a3cfa043c00d001e002c4bd8801122a11940668087139e1ffc79f89da810f0034007800b0072021c37d803a8663178419e42718e8e2eaa06fc00f001a002c06f834d2301037e40180de83fb175c32f40df801a003c005897b08fe0d4464e8087172a3ae406f8939016e07f41978e6d193a021c5ca8eb91942444a113c5f10661037e007800d00160d4c8c040cd819a200c06685ab001a003c005803312f6037c31385b31272089c40286dc844f0034005800f006600e42d580cd12f6037c31385ad1ed616bc4b08331002e16cc49c8271062e0d941a9835f06ce07f44a88eb91cda0b2c22b87410e6a245445a81d303f6089a22bc0cd001a003c005897b01be189c01980390b5616bc4b0833d90022472198c7451ef5037e00785ab0016003432f40cd801a002c00785ab0cbe2984066800d0016003c0198c9d0c4e16ec6e085b10b7a25ec49c88111d720cc424781ad1cda037c05582f503a61faa198c1fd14c2189c006800f001616c44bd8457002e203448a8809169e276a066c5ab001a003c00580390066327418b847903fa0cc419e8eb91272169408e8627019a23da23cc5ab001a003c0058039193a11e448685a5091f16ac007800d001600cc64e86271b8216f460f893888f30c5c2d5800d001e002c01c8033193a0cfc49c811f0b4a06b46e0445794c216ac006800f0016115c4bd85b10949115e53085ab001a003c0058039193a115c2d2848e88af11e453085ab001e003400584570cbe370222bc5ab001a003c00580390066115c256865f0b7512b62b384d288af16ac006800f0016115c49c85bd094b197c3134457916a115c007800d0016204475c84a50b761cf43a48915196239b2252c00d001e002c01c8c9d183111e6530800d001e002c01c8c9d08f225842dd85c50ba225ec60c893888f329842d5800d001e002c01c8033193a13642b38f6b1b8217045cc897a84e316ac006800f001600e4019870108f222d42528a610e0a1c3c3858270894b12944b085ab001a003c005803900661c0440088031239129623c88b50e0e444a248c00d001e130223cc00b010e00340078039182109c6138900512c2135c26c84790ace25ec2e08f6a891f0034007800b007200cc2dd8dc10ace1cc426c448b80c2098480c44818f12396223bc5db17c111d60b2866a88e32b1c31b8b2088df0dfc2bb440d9a5a103411e40e581d20394117803488b3167c0c2848c88ab1784228c4990e6a08fe2d081c5091a06142d241df9ff21bea01bcb37093e0834396823f02ba3ed401b840903be2d720d7c6c50d9a057c0d7443b913617c46aa4427939a00644f644258cf219c4535801914b510362b4806505c10f6e590867315cd0f667e2875e87a3) (ReplayFast.packedGroup 6 0x11623b8c7a70ebb3d340bf89768e931ccc16f8deb0fee22746de469d88b20cf4438461d97da126430e8b4a8c2b12643a443778ace22741bc84cb0dc90336829804307e203320cdc19b215907f61a681fc8337183453f83770ffe066a2e5c5370b9500a60148bfc8c1b18543068a6c8c2b18543b9872f100629c44028899000e28d441f880111ae0d941a689f71956294230ac80314e20ddc30a85f10bee29dc4fb88051cae28d230aca6f0c2a17d42f28a73215a29dc3ff8a83100629c423290168c2b27dc537880314e2201451a80b7100629c41bb8d13215918363ff8a8306ee104469e43778ee215c41bb86a51e3d0dde4028a770ae2188c3b98a3506ee1cbc39487370e6a29fc53c804b0c2a1a743c485f5113618340d683650896047c367875d030a14c435146158ee60ddc39a872914f21cbc53f8a770c4617743ce889b0ffe2a0c3178a750cfa10ac36286150ad61424428479d946a1e265368b4f21d10dde53b87730f3a29cc2ee87c90ffe0ddc5428a830c5e29d45f287890ee603c407982130dee0f0453e479d8ffe2a0c3178a750032207c5424789904229423c1c3310df91dce06e87ce8ee3200c538476f835a0d2c221475d9136200c01d85f50c1a3a740d6867f00960484367911b194d1726442875d07e221bc78c85c88d3f200c1a981070bca03ac721803b0b4a393c29d81870d3d1d5e0018a8082bb0d3c2f1815c8e9f21f41988c2b0e97170c43847498bb609123a0c87910dd1cfe57a854f16310f2e2ca82c4855b00541e542738f720ab209dc01904e504be3dc875e80f304bc03c4129825201e209ac13500f103c60788078817f02fc03c40c1818201e206ac13b00f1004e00980d4827f004c09f4011802204fa07dc01101f51cf620180908e7727f45009011141d1c66510862f14390dee1bd8a8c8e2b020c03f82d504b117664458c2b0bb11c4e5738af50ce22b5a248c0e309211c3e0718a0a8e170cf48b9800a8e0b22145f3886d10e21efc1fa800a8e072bd454d8199141d12462488a96866330ac201833087fb220c37e83ff07fa0cc237ec88310e221bc3e085c2821f2b140878a70833f067c55e447188e22bda242c4850b5d1bee5fe8a4a826304c403c45af801a1eec37245898bb6303a1d4c51b087e10f40af829300cd0d662ca86a50ce216241d442ad93260d62071c7ff10062b040718aad055a2b4c2d7835f00762b8c58c862f1002320c57e42ad86ba1f241af880300762b8c5608b190c5e038c1568af0864b03ac192458980322b8a260d01115c50d7e1ae8f2506be4224587444b8bea0d9423081ad0e6a1cdc4ae8e5300961764703435f89820d7c54b844b07e2010c587444b88960a2a1afc80115e2006457186290b120d7c37d4589898200644018ac11d3a2b8c57886290b111bee6258a488983006457188791632221454b888315e218a48b2444b8ffe0d74225880514922c641ae801915c622144418a97180a2bc2225d053161d0d760018b171636207440f8821160e2b4c532835d020f0d4c2f28e4f1672112c6e381068897179459c84a11c9e061c37143ad81360fbc37d848d0616137a1aec003162e20141d68003162e2c6c524835d15822084532881d160e06cc14a43ad8006200458b435d8006200c58b4107820e167c20442e5830e1e1a071c0e305ca2c6a071c003162e03740718003162e1cd40d986270515038e0018b170e6a28ac400880317fa189c57e8ac115a60a2c1d689d30e6a0d4c18780e301ce39844a142e580062c5c40e881f160e1154569405d80ba1a941b382e50e96112c6ba804506ba189c35342e59582029c5718625055b20042c440a7900200ec37586ed09820314006405d85d62b043528a0b0ffe2c644b48e5d15c6017470d400f84a6093c49082ad05ca003c03287651f8a029a1a3c74b16363a2c1a38a3083e325c40f880651721199e33389f514660cbc529442594ba109452c46ed90060b0a375c5e501d22f5a313c62717d91b7e7be8ad8858700ec00c81b3058512e641084b914bd1b7624f86f4818721c45f780c30d830ffc006407790422954532807714d11aee343886c8d6b326c62546a19446310c575469d94e227dc50b8c4314f114462888e570aee021c502469781020694344902c8d2b05e481646918d2227e435a89f28d231a44199832f14311a4651b833914251a0634c8f128cef2a6c5078a69149a2bd48ac8a828cd31efc3e0800c84df280455b8a3f14b609bc510466791563f2c51b4097812e3ea232fca9b15123b54547465d953a207c54540cd80861ee467b818705aa03344d7853b18f9196632e84208ca334c4006464f830a429225cca33142a295c62189f480b712e451e40419f82010402d816c8c8b27e45cb8a368c832a341ee8a74815302a403c40418082170c84940ed93f2310c50c403581da00d2315c2bb055a1fd2313c5e10e6a1264774861d8a7e082a294c8850a511856816806302be3902309c87107ea0032308c1ad113a1112307c3f3088510de3fb84370fe515fe28d8c4f0afd18062e4886e8bff42a4186409385ae024a2eccc211ca617622fdc1ad0be61b3a043c08713f9077e0ef86f48bb31a2c00644d5985230ac692800c849b093426a45d1947a387433c8019149d172e0c382d4896b0b843fb4281896a0a022e1c68b0b85172629f82d485c7)) (q (ReplayFast.packedGroup 6 0x336c5fe4195961e20144018abf0ffe2c4c52381950c5e2b8403a819b100216747e641958ffe2c4c40081948b2b2d3c5fe453da2ba2c2a1cacc9b000a188c29e83948aa71cdc06287a7181a1fa4457800c8a7b1cdc4c18c0d05861fa400687a7115d0e564208c9b00ea066c4b4880117fa3fdc1ca45258f4e1d82269c739187d115e1f8834b035a1dbc21f82910bfd095e338867908ad000605d800104ad112e175885f0cba208452981b31432041c401864487fb0a1474487f68797170c360432795c61c3c72e8a4884db1bc40cfc8210b3100ce400826d0066067c44180dd0f5e1f143e1878d0b860034040869484db00cc13685c30f8a037215ec38b07320e040cd426d806609b4441819f1aaa006440187ff10e2394c61982bd001a156c14486c513c606ac023866b0a2e134a136c32704da0372193c033064e0af40cf8883079603743d787c3001a05e436486230ffe16744028bd1136621321e5d08901b90c9e441887086330af45b34033900a00cc06e420190da44642e1403380664224441886d0b8620e4531403380664224441886f10da37fc39b8a2880674224019821f0606220c2ca820106320c9c18d844b146d08068448a470ffe0804844826d033635ec5894201910608043c18afa8403297c3e4853c833f08040cf88830796100420185c317de00321e5c2012112298c413820121123c9a100c7ff033e3f9c2008403001a170c441878307e208044008f130b3a066c8728b12840317741fe8ad1033e0ff41fd8552833f17742fa88830dfa1f340cf826d10de149443887cb0b861a2c15b83cb138e40c20cfc6fd0bd217c400c89df108220143c687df033e080440087d6864f256c4f9832714651f8655f8a09148e3bcc514478d91061e323efcaab157e200457d80231b5d1f5e2c7884c8f9b1bf47934525910614943a5478da1061d2a136c883018609b42e1470b97fa000c52546f981d632cc5fd804a80e71bc40cd885f00e638947fb8bfc8de71cdc5fa46f190be0d72360c6c110e118ee5438b4d147100ce3e48ad08047008c31d8abe8047000c58880230ae200ec570862f00662a5462580030f9908c619e811104620032304c1230c111ac634489e68c1b220429286810e15176e03185650a2e3dba2ebc805148e175c5708033152a200c8148abe8baf008c0a9403380062c442eb8b151b9622642c780330d61175e40e858e8b7b10ec35f45a5913a0b7c2b38ebe8b1f008c58245319fca1e32019d10b0d0200ca158c3510335008e0118a631b960ac43d785308563008c53182b10a63208458a44bd863a3e82158cdcb00062c44397876911021fcc1588aef0b4a220406185310b1d0ac66e5800316221cbc3b488810fea0ac415744a9910e34ac157c5c310d9008e0118ad1055e45ea206c53b0a6a185a1a8c80300e90abe6e58769020618e2011c5bd097a372c01188fb062a0d443ef4023897a16f407983150de20834187807f09420abc01184a91b9618e41a6836d105e10322dec5bd097a026c42084a10bae003420183f9055e008c2548dcb0bb608343068aef081a1694451460d81e60db431c45db855e1bda2ebc2af042a1bdc2dec3511b951696402860d0fce291a26fc6850d120032126cc7d0dba03c412644bd9b960abc0018ff5162110b6399820d0df10d463978638855f372c3d78b15055e205458842af9b96132c1578ad101e62014523836d15de1f9c0cd83f9061e0c541a686f3152a169481985d7157d0abe6e587af22f5093637c82150989008e6e58aab004604fe3d884be80472aac0118dcb09261cc437a87af162a04fc66440239556008c5148dcb055e0d442168b11049a0d141a58a47152a0e8c7a78afa849b372c1a885f30ace0934398830f06221f3c109809105ca068c1fc86c70236188c06089b6885b225c1a98e9c86a309346e5873115de18e44028353148e0c3c3f3878707f2066a157caab14120abc31c813f15a22bbc4028a4710063edc55f42af8046011c6e587690ace0abc0018b11182617c444b8803001a3e040bd80ef09050abe6e585670046011c09f8ad10e621da41578b1106a21fcc443917a86a3372c3d787d6855f159c2f88897100610b2126c13f0046372c3988769049a121c24b8493055e2824023885500062c441a88c130be2159c44b88030b7a10b67c08c250d890d4606c8ad115de0bec2dc8bcb15c219c42cb42af81ce08bc855424d827e372c39886f50f5e3c2a09fcdcb0e62126463d813f01e61f8209fc8410ed2372c09f80230e621264742804714122e742d485a5157e19bc2d585db0bc22bbc588863719962a545df86ab148e150c05b824c827f1cc424c8c7b00fa132c37c8215061602446bc84df098a04fc2ae8699114610b43fb40239b961da401183510c71008e106905b0e62351c5e08183001a132c15788e7004612f43fb47e98d261a3c00647e790063a4455f41038e5e220441c87af10962f1c3f984030a62040a3f0c4cb0dba03c23efc49f094203cc11780f0859b0d3c166448d8b4a1684074848c81cb127c25080e48faf205458a47d58be6253a3e7c3ed07de00323e6cbfd16211ece44e90a1087e10f40d582dd00cd1e762e18872827f1cc42ae87f2802304fc0be8010827f3d140be813e8f13174c25085a08ee724b4186475783361d5a22cc8890f5221bc436875f0a6e) (ReplayFast.packedGroup 6 0x75c230883f0bba097440f89fe84bb042c44d839903ae20fc2f885ab10020bac05b84bd1dde09b412e86bf14c909b673f8a1a83af1cbc39b870f1dde28aa0ddc09d017600ec0858801073206ec3978737144a3bbc7e68e25140a416413641bb913620041cc8461107e28142f884bd08c63bbc0248a5f038e3614512410b87320c5c1b1836505e6156c05b8e92813b02ec01d809d0732210417583710cbe2a2474a8ff7152e1cbc44b810b107e0c5c1798d7b016e28641af89f8821717c42ee85f51fe102ee04e884101760dec67440bb821602ec1cc81bb03ae150c18b83630ab62004241455b87320bcc5c982eb1af639544874543817606ec0eb889b07320bac1b8880109063fdc37880090e5e1afc3f087a71cc61dc43b384f91f89120e8088aba83af0e64230872f01c63f34808876b1aa106ee0dd846110021cbc56e8ff715c506ee55b8399140212f47778a5b03662882085c84101bf0cdc67440bb8732207455e901115bd02765a683dd0ed2421412a809d01761b4401180df0a4a200c6ae40df88220e642b88e911e5a404406f85250075037e1cc884101be2b6c554873a817702743e88c4b07ba300c0a48b4d0a0e09e40fe80bb173e1de205dc09d1aa210441cc8e910176042c400913682172aa474d40bb865a3a5a04ecc4b07ba300c0a48b4d0a0e421413c841110be07f41cc82eb0906007404e88c3117e238c46788030ab62d3c0dd82f1065a0cbc05d810b1d22207c0eb871919ea1a4471e8a1e83af075c4008e2683af200450280a715b906ee0dd854303ad156e5608f2d0e1d150e1ee8ee50de1120e17982f7065a0cbc00f81bb0e1e230c5a7848283fb07f44e2853d8006200c4f245399ca616cc5f382ae8a4320344e241fd99d215c431b862f13a2273400189e50076148405580b713523cdc2fa82eb06be26b46bd8e13062e0c6c4de89b51f3e38dc0fe435f8e6e2aa42308d9106bd14862b8803b00da01ac034805101160134027839905e60bdc29089a910020c4c0e989ad0e6e06cc23089b518c226f2290c57100760ccc25e89ad036626d228dc0191309146603280610cd507b6180880f03d913de7be8a4e89b7188c40188050032293c3ff8b2100ea0ab2267c1b3007513065908c4b1539004e06b801321560c3a257c727059d126e66688a1001a0fa4235849a894b2d34527448391c6075a1ecc0eb062a08541ec800c8893334c7b9830e87b3177c35843cd802a0452173c81d15bd07263878ac115c6072456940ef9002201452780ef05ce2a743ff8b2110060dde2388c4a85cf0b9c58180ef06ee44443ff880316362c842388cd486ef201452780ef15ee28443ff880316420164563436987fa1d821a3c44916410b9e75a88010ae203bc3ff847116062bdc6938ab2855b33a40cd423d83320ce408240ef900628c411e8b1b112e0ab40778bfd10022c0c0e9872f107e20143ff8b2111d20d4c2308a6b09562a72077c805149e2c340778a3110022c0c09b8cb0855b17d4402880111d108f67508e230ed608f40cd8fcd17f90a364028a4e847b200c3b58ac700ea3d44574422781d20db20b2c1a509ed03be1138b0d100203bc446889702ca2ff2077c0ef17f905965188b1b16061f1c59040ef85d603bc3a282270ffe0d1c59040ef8be203bc173846103fa05945274227900206542f887350ffe2ff411381fd19b5089e5fe87ff14d6089c44d8801153a2c845188b0303a612aa113c7351462200440180ef16062b1c23081d3195628420cac7350be206a42b3911110020a6c02383770926136c5f48d3e82cb28445358a3110062004563900b160505862308365035a110c21f816b0522019c0b281610d9e3e7c267804a822b1d843b2853909e903be08a80ef0ac2150c2f881a900661ffc400823d0c3a089c1a88599032a0d7440f8e2715ae287c38b8d76832b1e840ca83d90de908f63ff8bfd1002200c01d8cd919b6341411e8b19145e14f425282cb0fb508f61d184c107462d3c8088adc822b17c441f8033047a0d4c08a86a6847b1da4077855b0ac217c441f81a9006620143ff880117fa0da43cf828d053208f415683cd039d0ab61c083f907ee003211ec8010ffe03bc2ad81a90be200cc30e822707020fe43c3422780e61662077c5f101de08f428d82ad008e089a156c5f1107e00cc1a981150be21d0441f423d8be220fc36784af09b6146411e40ef81de17c441f8033047a427408a86fc847b17c4113c4db09b2113c34a40ef8be220fc01980ef09b6427435380330be2045630e8d4281df018c2f8883f0066145c28580ef0d8a3dbc08a81a31c120d4c0068ec7162a148430a8d4283531d1444b8567047a06a403285191afd06a611e88030bb617c43a28897107e159c1568f770d8a04540d181a91c12089c006844f1826155c24142ad847a17c43a28897107e176c1a9803310022fa415686a6847b200c2ed85f10e8a225c41f85670ffe34347c081150d9e1b3429d88010dca1dbc1bc823d001a1e9c341866b00c23e0c6bf476f8e8a225c2f8883f0bb61d061a986fd80661a9a372c0650a3635fa2edc567112e1d142f88047044e136c22785db0d2b20044018482880717fc71f86e5105e100c77188768cbb33f41728740839b073456b4645910a17fe4378dff10d917a629d8cfc8b3b1bd425085a310ee060c3c345999002))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc3b0875f0fea1fcc0bf82ab0a5a1424170800d0842019c42e815916ea1dc206dc06d00d601a4028804d009e1c0406d8313024e279485b804f00a201a4035806d009a036c1898701011a023c4f481370e6204ee79c89e0826f04dc4d88811138a013c028806900d601b402680db0626049c4f28701138217142328f46826f013c028806900d601b402680db0626049c4f2870119cd049e3808bfd0e5e1cd43ff880313c227044f489c50ed6119473441238f423c6a085c0f30781036e085872713c21ca44f28701011a022440789b1066a08b40fa80db1e35042e39589c10e521c0424389e502161714290410b8112023c25840ef834a1af42d984b280f70d5c308405986aa007602c80ef1006007421d8a9d0ffe2c845fe83a30be22b1c03d901115d1016640080ef100604dc563801d0ffe016458d8aa9100a042c5088a4f0bba1b7a02cc805149e200c5638ab316422c0c3b580591422171c09b8c6480b303bc02c8737003a118440284a5153901665818803158e2acc00e8b0d02462b642ee80590217007407788970215048e4018137158e007407781231552201427b8a1082472c345598803158e2c0c02ccb1b1b5a388a00ec80301de007403d8af715d2016458d88010ffe2c0c0f28b2080f700ec39b813a80b30a34401801d01de1ffc238800709810076401801d0ffe2c842fb8a11158e2bdc4028059149d0076400801d0bca1ffc1a3401d8ffe012400e847110022c840778b03054e007e1b1889905be1d1c138880504a606fc0f8401d97fa2a743ff8377164100061ad8001016a0d52000c003016a048c58b835b0002240c3d2801d15e63a44561824b145a139c588401d803a02d40918b1706b61e9426589030fa605ac12688fb0ded007600080b506b600747e683991092141c54c83dd050607f400f8c030292230446c816900f628341978f571e5a049c5618605103e383456a85d30d62240a03dc001016a0d6c03d8af31d222b0c410824b14ce28b43e982cd0f4901ee07e8169000202d400e8fcd073221242838a9907ba421414181fd003e300c0a488c31182237447786a5033a09dc1ee829f082d00760918003003a000400f81fd07323f3442482830a0e053c7768001016a048c58b81c706b601ea0a7c0b502462c5c1cc884105d60dc40a1863d02920e5c5798375062e22740d683d503b90076091835b06ba000c05a801d0002071c1ad8af31d222b0c125807b945a240c3d28349041a01ea00ec001016a0e640018a0d059e02d400181c5029e21041758371145a0bcc44e834900390bce05a854c838b000c1ad80b5141a071405a800107320b3e7778ac30497074c752416b816a00041ad816b038b213c516416b83a62bfc39387a4829f22742af814f000602d40408001003e048c0fe83991f9a21243b48507050605ac572863316221de42d981d30ff20b7c516416b8ed212bc16788c90045053e001855f113a00040e380b5073221041758371141a053c56180b71dde12f41798a2d14ce0c5c16f825304961ff4024820d02d60c2c2c49152829f02d400081c7029e28b40e98aff05ee1a140e2850285ef157c44e82f717b61b9c16e847b1fca1554033414f8abe227416f814e85ef1e4c2ab8fe50aa90a9608b811b0be6012a0a7c7fb0f562c4200ec2df0f9e110c0b581a50b4a003402488e680030e6417b801d024607f47e688490a0e053c00086d10ef20e64424835b016a09e415285710c6e118c0018b1f09a22bcc50683e114ce41643e942a5800602d4561880d0001076e07880a880033f34011839905ee21240a7850703b60074178835b016a07f400187d312061e9457f84e71cca3d9c5168aaf1182230c199871d11a223bc5c7800083b7048c1ad835c8247048c05a8fcd0ed6000c7524123873202d41ad88490c4607f41b9800312a62c7c5728ac31d22076c57988d30fa6153433e90590c36283409182a508c50dce1cc80b51092181400184d086b7000c1ad435fa0222b02152c39906ea342c152827686b70e640a980b5109200642688fcd162e1dac752420191162f9c10041d78d0e222c38681d685cb222c3dc820e8403222c1078e530f7e00320ebc88b1852394c006415383ae02d40018b1100060b947e6876901be221c3d4820102a50b961cc8fcd0ed2037c44382e5152a1d8412a835b22520dca1adc0df110e3f3417285c310de1da42a58a9485cb1ea454a416b887a05ac04c425d957618bc56e420f90de21b41f985c282a702d453383d702a5075e05a863901be221c29c41539d8a421206fc019016a0e6442480031c1902d6401809d816a02741cc80df15d24044563410b8e8e083c41f40df816a210401980de816b200404e8399003203bc0a98737100604ec56380b502162c0a05ac01901de1bb4062873709b616dc3d38e6314d610341ad80b514223b7c45785f709e619d2085cff7163502ee0e282e4813b200c085825d013a3a4474d409d821602747fb81d71132042c7fb80bb03af21044b48ce881770e6405d803b04ba3fdc0eb810b04db0e6442083711f9a242c3b481bb8f4e06ea12ec10b013a02ec01d839910820dc47e687691aa23fdc4858ac10f4e226439781bb8eba1d82085c10b1aa2042c04e80bb00760bac3688ff715821cbc23085bd13fa156c1998a1c8217027444d80bb00760e6408581bb1fee) (q (ReplayFast.packedGroup 6 0x1ac06286f300d22ef439b87b90de603140348019002e2b244138a5a802f023c01987370f72191437980c500d2005c2128a5314ba296431481990b721aba00bc7370f7203143228069002e209c54540178066006400b880300a1005e047832300661cdc3dc8645018a01a4314882700da0df43378d4d10960f545698017154216bc1ff8ebb0335023e39b87b90de6031403489ff104e27d2036c803058d01ae37a85e90cb901a63dc833d20a620b42ce40518e6e1ee43228a8f100a1ffc5208af5009f0cdc625404d867a065a007c045001d0106034806b009e01b4026805101b626fc09d853d138a000c4f280db0076273402089c9011e00cc09140418006279440189c50006279406d803b139a05244e88625008226f43ff8bfd189627a20a4c00313ca01a4035804f00da013402880db137e00cc09dc81d13d904de3128d26808301a4035804f00da013402880db137e000c4f28041135a0d8c09b89ed0066200444289d1062635d44e087071006271423285bf1e8d04de034806b009e01b4026805101b620744df41239a02274206dc0db0006279402089ad036620844da40db800627940bf89ed0006279402089ad0e6e036c082c88101ff1ebc2ff40db884e000c4f289ed0066274431489e119aa3cda052c65701fd025644384a91a561ed41e5408d808a0d840d684ed1c0e06140c1853105b20252045c07900cd02261a1820d02e61ce44964041826e279440a806900d6013c036804d00a2036c4df813713ca1c4408289e9008226f419d80891362201c18981d31cf90226082880b13d1010608289e9026e27940b4810513d227b440489c5084e01044e88625026e27942e0806900d6013c036804d00a2036c4df8711011a0224045808f045a1ab40fd866f19e626d2020c10513d205244f089ed10f601a4035804f00da013402880db137e04dc4f28711043e202c02088071c2a0292082c9ed026e279409189b1020a0ca419d833f136a26f44d48bf901d620644e44105824626c40a489e113da01a4035804f00da013402880db137e04dc4f28711011a0224045822d03ea07ec4da878f137a106c20c838b07260f544dc830d062a2fcc1a280d910aa26a481e81050b9e2742091c14913c227b4034806b009e01b4026805101b626fc09b89e50e2202340448335000204ec11689b9136a07d41fd8315024626f4444864f043905264f6806900d6013c036804d00a2036c4df813713ca1c44046808f029e27a40a489b1037e00040fa81fb137227744da83fb0fb61f7418a87a10ed21d843af905704ce14dc2dd4149826e27940a789e9084e27b417581c1137a05244e8862902d63b0a0a4c7d1026e279410f888b02920ca419f89b508ae26a20a4c13713ca01a4035804f00da013402880db137e1c44046808913ba17640a441c1826e27940a789e900d201ac027806d009a014406d89bf0e220234044808b011e0cec73e8cd7045a106c20c876b03f207ec1c981d907c6239446f414f93da01a4035804f00da013402880db137e04dc4f28711011a023c0a789bd10fe202c4d887db02761e8482289b4829f21040a7813713ca0cec034806b009e01b4026805101b626fc388808d0116023c73e81d319ae04ec20d8419071a1dec1f188ed122104de09b817f8ffe27a209bc13717f9052611681fb136904de09b89e11e6e01a4035804f00da013402880db0f8e26fa09bc06900d6013c036804d00a2036c4df821f026e26f44008bfd100a200c18989c50e1205244e0911113520ccc052414980d201ac027806d009a014406d8f4b137d04ee034806b009e01b4026805101b626fc04680890636070209bcbfd065a048e1d1841a81b701b4035806900a2013402783bd029227a409180db100a27940e28811138a04dc2d885c5139218544e04137809e0144034806b00da0134091880f062605244f480db026e04ec10f880513ca07140468089011e071c4f087a71e9a398c44e84f903ea121c0bf90a100ce08b42588fbf03560c5c70189c1097e1f3c21f41c7811a023c79c41c593a205ac40889c50c6e3b0a0b5c5c11022271209dc13b02d6279209dc1230e3604ea09bc123026e04ee40789d4826f05ac4f2814913d20234047871b027602344de816b13ca0cec044871b01b604da0b5c805024705244f4808d00da01ac0348051009a023c027816b13c2048c79e8312824705ac4f089b101b620044f28721037e07d409186f6837f023404483351e6105ae0b5814901b6087c3d381c7037e07144ea877d0dce20347c88e63050a1d7c59d81c30a160a047e287f707fa126c16e826a83bb22e400841bf838e05ac4d880db043e01b4035806900a2013402781dd037e0c4a0eec7a70efa1b9c4068e6316760a0421b83fc838f013c028806900d601b4026819d062607164d881bf837e07d40e9808d01120894114832d066a0ccc38e89bd13ca26a488889c0837f036c7a6416b843e01b4035806900a20134027898702d60c4c0f781f3037e0a5c0e2852513c107160a489e901b60234047876b0e2e1bdc3d087d882d7087c4c3816b13c206763be852482d726c40e3816b100227920b5c3350e4239f20a4ce7902921ffc4f241498292278438b86d1216d05a619a814f901626c20a4c0db043e1ffc4f2871b024e224c4de833b01b602340448137845a07d47a641278f4e) (ReplayFast.packedGroup 6 0x2a3444d828303bb0d345fb83e503ba0502146c89b035a2f72139c2571442200456e871d0e122a8c0ca8ade84e309cc138828384ee0072138c6a504ae28844008add04e21a7c5008c4317f909c600e881f1591095e3ff825704e22b7a12bc80304ae0cdc140c033103a007213bc82114b509ce4018ab684e30174570425797fa1ffc573825704e20e2c1cc819b06c62b9c4008add108a07cc3b4876b15c61d1c16f88991bd610f41f485b284e31ffc4248ae684af312c546418187f621bc29f915b224e06140c08c4c84a721bc2e5875e849b020c03f82d4849733dc02183eb22aa14dc29d8272846f020c3e29086845b020c3da84b484531eec3b3422586b22b4a10fc2d5001a10a4438420b801e2c4a103c309015105b6200816c840b30342658e3f0019064e0c98a2483fb1684250902c83f7245c47c41f98c6a2c420f9c023108907c65798ad5077619c400c8ae483df383442441d99c2a28b43a68a66829f226c1b281ad21b6053a0e3c44302d20e22020c0410ef100ae0158041215d071601580411f2507060209038804b00ac0208024837f01043214199808222c20cbca8f04ae2a2a0bfcaa9222206a20bbc1a3112e17d408f883f0fc6061436640558ff2015417041738f5230ac198879c82df1ce4242403791121a0401b411b8182440408d416b8bc616820b4c2ab08fd05564248a82829f111414982e28297222c34386c8824f06b43ea41239cde1b3207ec6850f1100de43a800c80630d2401b402f89960ee2016c7390932178c246402b824e00b4018802b130203f44c4880312fa16b401740fd80562604019881f134900be2cb881f01fa146c4d2402b900a048c4ba802b12ce053c4c8845512f220044c6871d005d00ae091814b12c6053c4c8845512f200ac0168805036625ac401866712fa171c79d4123829e2644091880102aa1cdc1b187ff00ba20fc4d0858f0dda17744c28d53131105564b3814f132211544bc8801131a1c740a58963100a25ac1998f208297053c4c8812308aa25e4400898d020e1794402896f12d6052c4b3831b0e3a3c820a5c7371209048e3ff882d1342053c4c8815513322264402897512d6048c4c2814b12ce1bb48108552829720044c6814f13221cbc0a5871d02d1052e44c897510022634402802f92d600bc015814a8247048c602898882d318744bc4155934220044c6876b024626247dc8eaa8247225c446889b133226844ba8801131a2d3c091414f8dd2049c40e80dd13490526437886d0a960cf209dc34b07e2390a094c6851e1d049e001899c824720144b5411785da212207ec67b0ce20074019898880e3000c03840db8ba22902038c3ff07060e040628d71026a04ac177875f08d621c443e88790f520984033817d1a9a006403f8081162e2b945848af310a6202456180db089e11b41e78aaf00e22b5206dc51d0ade12ec88340c584d2098409a812b09d2019a053c0c511261dfc05387a70ebe036c42e850d01fa23241d286490ad23d0a07ec77f0f4e1d7c44980db10ba14343ff80a70e9228b43b082051016292c4048ac31f8a1bfc62181c30566283410b8dab14c213bc29690ab1e86429c4bb40db814e1e9c3bf875f0e92012c3ff8a2d0ec20814449880b1496202456183b508420f141e3897709d2139428487f90dfe0b5c21884351886128c135800d141a0a8c0748116814f1e9c05340c58ffe1e943bf8458814f224c398877f1bd6049a03bcfc51b4d01ae7e6819a80bb003c0d98d43002e1ffc00788030366200400e87370c4e01ac26b846111320174053833700ee036a035c7370c4e005c0d98803100a2004007801d018a012403584a1001a048c07e80750ffe3f8c0cd80b517f9048e35f801e81fb03f40d286890bba226c81640fd81fa0172036c06d14d103f63ff8803066e2ff4400808f01b7200c3ff8ac51aa21dac0b7408f866e1444195406b8e6e189c00b87ff001e200c0d98bfd100200740628b890dea1eec006820b0b5617740358337011e1ae42888580811f066c04783991fc501764018bfd00ba2bc2047ccfb1fc501ae5db869312622ebc6f840178e6e005c73186f50f7601ac10585dd0bca023a035c1b3001e350a00bc00f0366350c00b80c50e6e127c2508627001a0124035808f0d1217741b68df102ee081c816882f1f8d023e0d9800f0ffe2014401835d1002023c19b80510741023e03a867713660e54424406b818a00340d988030ffe003c39b87a71e9a081c6f8836d00d601d434985531c16101c5b781550cd901ae3ff8df106da1e9c313880510062ff419b83a100d6168c416808f02521b4c22f8df4811f02a406b80630ad20a843f9406b900620145fe87ff1bfe0604054836b0559005e0d9800f018a1cdc1b3806b0dee081c00b8d430dba2d442f286eb01d2168c0c0817b0152047c05f82370da614147e240179a86005c5a8406b8f4e1eec00680171a8501a6028837b169e0972028ccbf1089005e3ff85e501d220fc1b688a4801f031439b87b90c8a1bcc034806b100601440078801003200cc19b913b1779003e00b80fd0e6e1ee41b380510e1e200c03580c50c8a1bcc03480330032200440285ff105a003c0478ab115ae2bd45738ac50e7e3402047c019066e073400c8337104e01b666a8a5e801f01142d7800f227a262c2914051910217fa00bc7370f72))) (q (q (ReplayFast.packedGroup 6 0x23c2f08510811f2ff400f80190ae221040868d03011d0436086801f17fa00640048699067a05b418682b3057a4042086c01f021a2ff400c8571108220bc419909d060e21c434c833d0b3e456c261808e821b168c34c869b02da3004818409d803e0d4c2f280eb1c9e390c18886990e790156440818102b5007e2b8809d033601d40048bfd003e001c02a8e5d02e9015600e8bfd1002015400f80070c6e072c34f8e271896112c44c8d270219072e00e881f0ae202740cd807500122ff400381cb1cba27fa0e5c0550e5e15c45fe8801000e18dc3138510813b2ff42b8809c82eb007440e844d0d3e281a02ac00700aa007a086c01d103e1a7c1a984471d3a2a8202ac01d0ae220145fe8e91033601d4193857117fa3a440cd8075001219cc400863710920e2c40280510c12050200fc801003e001c00e86371d02349c4108a54803f1a9c39a86271a85001e4008aeb0ae2001c01d8c9b003e05d2003c0070012007c5788fb315d5012600781ca800f001c22a801f1082006400e8571043d007e003801f0bc21d1430e8aed0092209452e4049800e007c2b887450bc2187401d8c9b17fa015444c804880ab001c00f85710e8a178430e803b19362ff441f834d0093312c547401f9596001c00f800900920b244029111148240a45474049847a007c0048007222220145bd9000803f15c403a8805033602745204007847a089444c857110020434575801f0092179426b800717fa1cbc5118cb115d90126024801d103e2b2a024c22515de08f401c87a900aa0122112caf1044a007c2b8827104de2b2a138c019003a00ec083856c84df006440f801c8093205c576401f97fa08f40248801003d073e2948885069a056c83d8bf70a7e30b2024caf10ae2073c1368008803f0124501801f0d4108f64028a41151e15c411e826d80ea095e04e819a847b15c435a41cf8c5e073a112c5711936073e66a8e9a832b1ffc02b40b58876065202bc22500ae115405a81ce843f01d403941a99d6615cc2d340dd826a0e0a02bc80510022c0402b846910022c045588a2f0e3a200c562837f0db1015e10f81a906a602d402b8ab1100606cc585823d01ba208c2fa832515ad08f60d4821f016a2aa4411869f15ad08865628af5066e349a02bc803007602d4400821f099e20145908221020e015a06ec0dd1631089656b80b51c75087e53480b50739082e02e82c28353283c5588803158a171c400837f17fa02dc401857b1589037657a8ac5066e0f6c65d40b581ba082c05a81a916261ee420181cb80321ee437b86f5092e124c2c881bf8566072a0d4c0b50e6a03720bec03d047903fe440872f01fd036e79a843e816b200c558803315ea2b142df8019066e2004237400582fa200c33780b50e0a38440028075033606a444c88050e5e09b406d41a9900202d43378705003a384403a884100e502d605a81a9100238aa0d4c0b5035238444408197108220142488b4f01b506a633781a902fa301c70880b58562201405a80da835306fc0d481971f56066a0dfc3510cde3844438886d07fe087c3df817d95de05f456841a983523bc457841a9844a1dac88e817d8cf219c400e8019001105de065836105a105d666a8af082cb125c2ae84d882af05d40be811e82a7093c14782508053000c57240099c422ff400480331082200c19b82ad15c20024014815315c6095c510880115ba14a43dc87c715bd00a640180090066210419b8a8d02a62b8c4008add0ed600a20a9cae104ae28844028a3f02a62a344008add03a61ffc573800911021ea443788f503360fec2558a5a82a7201451f87ff15ce0024570852b02a6066a02ac72f0c89002612b880104e22b6c00484ad04e62b8a004c055033609c456d801d04ae2884400882902ae2b8c72f889715ce002454686410726201451f8b4d065a104c3b485d705820a5c173400997fa01540cd882902ae397c573839904ae28844008add03a6200c55b8ae304e22b6c1418a5b069a00245c78aa282af201451f8e2100aa066c4008ff715b901561388adb003a095c4008add0ffe2b9c5708805147e09ec0b28a8d04ee2d3c5718897169a1da40ab83f907ee16cc006855f216601520abc165151a09c456d87ff15ce200456e801d100a28fc12b8b4f15c62d343b4889704ee09ec5a28ae102ae0a5c0bb806704c23dd417c83cd00221eb482641778ffe2b9c00e8165151a2b8412b8a2110022b741388adb100a28fc5a78ae3112e2d343b4827b04ee055c14b8adf0eea1ddc0d48aa303a624fc0a18c4b1e9206fa0abc291132a0f4c0ab858a82cb09ec1c5880115ba1ffc57381651abe2b8a0b2c27b076642041388adb11360e2c4028a3f15c2095c510880115ba0594137843102ee13e43cb872f05060b5c10c907b14b50a0e0e9831b05e105de12b8009009628844008add0b6605dc4018a0118862ada137c7810aca226c12b8a2110022b7451f81d309661ff42d981a519d6110c1b2883d014a09ba0b2d0810f020fa41f3841f0b66059213dc01d04f609da0b2c4b30abe15940b2800c84f709c456d8283112e095c4028a3f15c21ffc57381dd151a2d343b4827b07f20fdc2d9800d0abe08cc02a427b912e35c41c0838304c2099c13d829704320c540be85b317a6003214bc72f0f4e1fd2141c805147e1ffc573827115b6200456e8ae3169e) (ReplayFast.packedGroup 6 0x146ae400788ba0902002c805000a00cc0038039001e225c2fa801f0e5e20fc1a98d42803f00140038033088d004e3b08e890ff100460d180e7023d001e00280390066001c00880eb0d4d004600380050072089c2fa80330b461a1437186a6800f001401c8227001e225c003801f009617d45fe857110821cbc60684cb08c209143c3800d0dee03941bc862b0b461adc3b4811906d601aa007c00500722ff44008033003a038c01d8013001e089c028800d002220cc3c38285057a067c4234011800a00e40078227007601440068007003e012c2fa8bfd0ae221040088041009a0acc15b805b04ea04745f2836b00123adc0cd405b800a00e4007822700760144006804d0566007c4c388410ae2001c008880118e23bdc4d98023108d0146342842a809b2ff402082bd0076200402688470ed21d84011404d8f7a1bba020c8410ae200140038039003e00ec0078011002620040718bfd0066101c03a80688023012c2fa889b035a1a5c7cf81fd023e35f4342859f001a248c008831901221bfa008c89b0bea0e240b0400f802600e40718007003e012c00285f5100200cc420800f00221b8444d81ad06ca44f40ab81c6802700ec01c80e3000e007c02580050bea2004019801d0ae221041a9832500e6004483d83e5051a3e7c10983b3002500ee01c80e3003e2ff44008007108215c4002803b0ea21184034401f8ae2007c0048f511002008c02e8571003e00243178039000a2aa407183670bea2ff40038ce9109201440cd838b113611840d68ddf051a436c02d83e9048e1b840068685051216844af89ee80732ff440080070ae200e400f80090c5e01045028ca518a101062b88039003e00240208f5110021dac2b8801f001218bc5fe8007000a40a40268465150e1afc556404d809a1afc03f8a86809b01fc5564041808215c401c801f001218bc00380870af901062b88039003e00247a8800717fa02dc2b888010072007c00480050ed6282c35f902913f100e65fe8801000a00cc00e804100da00247a8876b052a225c026803880ff171c2bb406d808215c403a819b00762ff44008005006600747fb8fcd0de21da401188970e5e06ea020c801144a15c40028033003a010444d806d097101062b8800500662ff41d58801128a0074548902918962d34004863f00ea066c6248ee704f20102036cbfd100215c402d826d04b9016e5fe857119d221240cd838b00ea0772026c0090c5e33a4625901103360e2c0ee80ec807315c425c40079002001a00fc20b0075001e5fe8571000e095a007c0730039001e0028571108201d4003800f003e2ff4004862f0ae20724422876b159a3244502401f800a007c0198007003a118439a844c803f00144208571000e003c4028075001218bc65a80118ae201d4004862f00a1003e03a85f102fe159c44b8805001e004436286cd035e146485a815f02f2406a008c5f102fe225c3a2883f0022201403a80330d4611ac0bd8b4508ea3dda008c567010206bc6a482431c11003e3a28567016a343c14d853b168d001e2b88005100a01d4004862f00660074003843b08aa45b47454007800a17c42288bfd0ae201d4004862f000a00cc00e916d000a15c403a80331136001c353834d07ca0774187830d07660044211858b0431001e2b88075001218bc0f94005900a2004003801f003200245fe800f000a22140268637021a2a42002c00f000a007c00c8009000e01b403f8aa715fa2bec01c8c2900b6056c2f2866f1b2621b418c85a280ff18dc0f28d27155901b60028bfd003e001c31b8d03067a3a440cd916903e5016e4938a90809b007c00c8009000e18dc0f280e31cae282a007cbfd001e0012024cd2b0d020cf4360400f803e001c31b860d03360e6442688810ed2008c3d48148800b023c162800510020124047801f000e041403f828a800b2014400800f000a15c4024808f000e18dc420872f0516016c413806c80930124007c007003e003c0264049803e01244428587033600e42b88005100a1f82024c01f000a03fc0038637100a20045fe80f9052a33544934005800e007c0028735011e0124026c637100207ca002c005011e007c0038801009a020c03f80e2810722045e3407f8c6e072a026c801100a001400f8019000e17942c18f61009a03fc442882b0f8a3e9414280e30dba19bc2c8815b004618ea002c01f0032001c31b80050bca0134041807f0f8a0ae415a87870212164408140059002023c00f80070c6e001444081cb01c500165fe801f000e18dc00287370176030c1564005839a15c42da8005011e007c00386370096087c4198831227a381c0c586ae843f200440280bb0bfe212c67b87a10bde038c391802307ea31a431d41cd9002023c00f8019000e15c439a80490046244a0e5c84100da209c0e641038e5207ca047c08f003e040c0e58125824a0cf20e5c01f011e040c0bac1cb02ea21da0e5c7c30f8a096c00641759eca05b2081c27d000e18dc00f808f0b92040c00c80092022210424881e510021aa2081c8450ed2040a0adc6371975023e4008805003e023c2e4817502b506064388ee30c0105d600f805517fa007c06f819a82b7007c00c8009000e056c54b81e51521056e00f80190012001c31b810d9aa6212462582390d5103e631b809d81f22a5a047c09d1002001c31b857117fa)) (q (ReplayFast.packedGroup 6 0x2dc05d8629163a2a0c5808a2f18be293205dcaf514ee000452040b780ee045400c80c2815f00147ef407d807a04742a5403d800a025405a87a9067a21dc01e807d001a060c05790970ea502be3d4803d023a00dc2088019015e3f140328509096902be3d4811d0ebd01f60028095023a00dc20880b50f52125429a852f0ea61d8c3fb8287045900f63d4833d10ee02bc01e8585023a00dc20887a90ebe08cc05b403d8f520cf443b8037082201f43d48877012a045403b8037016a00643e8816d0a3e16a401e83371022037a05bc52d045900f61ea80d901d6041c0a2803d01b6055201ec411120e1d5c6ec8411174a2f3c1c7839115ea2c045858a2f0e0613f401e81030d6502be00287a9067a21dc1ea886d012a047408a8077006e104405a80190fde1d4c05b81b70bfa1d843af825f017605b408884e5066e019c0a1909701d608fc3ab810721162f3c06d810f12ae2c04507838f0aee15e405781c4820f00145168a0d0672049206dc41121162f3c381841481770cf443b807d80fa101205bc0050ea60cf443b84110032425c2d0807d0bc617540da800d066e198c2a084ef01e23d142fc84050006001427784e5163a21241c580ba812b04743d48019016e17f4013809516f20cf45a8810720ae12dc0b84095823a04bc26e811500ee000c04a4007800e1bd205bc11d025e13743d48761022a01dc01b8411016a0064004814912ee0acc0e180651f8a398c39982170296037c4088337016e036c38940df88221e2c00c800913662e8453b80df1481052e19e906510ed0526002811500ee00dc05a8019182a05440a48b1d150238345e74149882200640048149029626cc4db8ba11b9229dc51182351481052e00c8811066e2f3c3ab414980322a0c5808ab1145e088470990d4824b00145798b1d15023aec506411d800600143b4811500ee00640048af31aa62c72083c107181a003208cc33d10d2360201bc005022a01dc00c8003163a00dc3b480051c1a211201bc005022a000c54c80370f5201dc76b8094822b1dfc43d80770f522df40a482528227006467b81870b86024415a817103a2114c2c84077800a1ea444386bb00ee0a72076c005155e2b0c6d78afe816b02d444387a901da435c15740ed816a221c5b440bb82ce02ea05ac0030169036e0cb901d179e387a05bc01900120cdc303408396f217f4133800d067a020a05ac0050f5202d401b8a990efa0524002887b163a1b4400c880d0d6a41a205ac7a90efa1d7c26e8807012b001400c800903e22c747068606810713bc29a91010b5101de443817280eb001400c8001021a02540f740738006010202ec0b70ec1016e1f5830320ae33942ec8bd913960f4202bc005008601cc6a64055800a1072020c0051621007e06d8442803b03b4073401787e20604438800f061a0aec19e400f90da446419e400b824a05d2002c7ff00ae0014005819b100a200c0008a3a8017200c02e8abf100200740ca8803001e002c0ca800510061ae400b400b803a06540028803157601d400f8113157a020c560800b11361654544400b832a00144018abb02262af402087bb0f7a0154402800b003a06540028803003e01d40418ac10ed628ec5a7884715120e2c2a44055900600740ca800502262af402087bd0f76002c55d801f00ea020c560876b02d2201451d8b4f108e2a241c5808f1e21010600f880300ea00740ca800502262af404187ff00b609a41308267037e010437b8077016a01543af915710623d6c367817b0ae9015627284e9001601546f8836c80b700740ca800510062aec50e801f00ea044c55e808315821c5c02d87ff0ec21d9c21c850f0a263f1417c879f0e6a1bfc1498a9f03ea2ff418d8b4f03a62a240a78f1c81071e9c44b872f09f21bd404186f682270a0400ec01f00b6209400e4083837e3f143b3401d90061ffc02b800501062af4089801d003e208402d41138f7214a2083c267004e144c0e840838ffe015c0028803151201d419b8805189628ea02acd89094d013e0df818f0709010646a86f4803f200c00f403d8b9a05f200fc7ff00ae00140278a89039e2ff40208a1d1aa22014487801f069a41ec0fa888f00ae0014083845513fa2a7c199803d0e3a08aa027c01f0ffe015c0028d5100ea2ff45a78ac100aa1cbc041820501e60db4027408380ae0014447401f8ffe015c002807517fa020c544801f009d020e3ff8057000a073c66c405587f6020c02a40418ffe01d402b80050d72010419b9165151101060d98040821b066c5404105803a2c7a081c1991eb102ce0758e4f0b52127c0598e43062a10240898207026a23ea07fc6690ebd03e61f58d4c81db269c19e40e790fe269c5f7861281cb08342c987cf18ad038e43f8c2917ce1a7201bc889006e0cf43db8954806f22245b08036818b0fc443f8bbb030a0142061c811066d02f61a58448817742ec08a40b78ebe022e1338261018a00342728cf9011502d628a84fe811f0f9c2a340878b2631f405e84c480ff222c2478e53041e1f0c00640738b8622a2036c019001101ae2658f9080d31e9c3fb405d800a065202dc8031052295c00281ea80a318046104029919a1ebc5e3842d0a7605b2004c009005101362ef81ad0295010600f819480771f0419e403986c2352a019c3410aca157c3e787b2803f200c007c033003a) (ReplayFast.packedGroup 6 0x14541214099848a0264125c31f0e1505360a6800c813302640af41c3800204320bbc0e902db178c46d4099900e061c0bb816d03060c5c0e182df0f22222404c41c381b6061c0bb816d00da091437d831d00fa1da40c183170386064210dc7c5118d070e0d6888b0886070c169800d0b86425436585150ad505de3b482450306061c12e817700da1c2c18f831d00fa201c06d824b0d1606b444582650a6206bc317821b10e60fac670810c84371a2c3df853304361b2a132c2d90532436a125c2450e160c7c0dac0db00da06466a9811c82ef05dc12e82650d4a1da40c38317000a24943c280db02062114311862903ba0904004840f117105de12e82650ed209140c3831701460c7c0c88269034e05dc0da824b0a9e1c7c3528a4d02061f74160839a82ef09a4122831f014609943b48187030605dc0d780050f0a361a132c80d048a099418f8a41100e29343b481af000a21147a8862304b109b60ee819884cb0994134c9250009099612e876900c60184403879b023a201c06d825b101a3d440d7425d8efa001212dc23704b307740f7819884af006400241a3903e068a129c11f0aa21b22126c1dd0ebd092e3c28004848f07940d942458006043a121c8950a4e1b3a120c133001108fe6698b5d061d08f606a8208847700342658eda84731c7477042058e4e081211bc1df03ce019a11ac13903e208220c6c55f03de1b2a0c4c1350311025e18e807c801f21fc67983f1001e025c0c6422f832a08242868304842b00341178285042908b600a8c3103e608120ddc72d02a2057c0dd820d040a03cc5e4421581aa0e22050c3e5070241ec6ef843d1ade02820c9c0b301d624a40894171819a057a0a6c1390705044e0f981d900190366079817c819b349c74280c2816304740888e871c2601f41668124813b0ccc03e406f8df6056c0a2860b0249015e385880b0e16015c40780231625015e3b4870b00da00643dc812f0ec2015c10a8259080230ac76d826704ca431c037824d10fa114c4088757046e015404e80cd0162041a066c819109218bc55a40578ed204bc3dc801900ae033467283fb00ba2f5406c40cd8f7204bc00c80cd1016036606c817117f20cf41e840578ed21ee4097801900da01fc021814d0b86015c006905707aa14d437f8811041a203c3ab8055013a0d7c3b58a91032601d204ec39310860272069c66f0459010e3dc887d01a6044c021422d8c5e327a067c0cf021e0c84092406b812201aa115c7310ee5089e1098772844b23c415c847880bb17f402e402990f600a2110c0610db5087e302866a842f1814332420f8c0a198a105c60509e9002630f80088413186c00442079c16002206ac0d5001104c609880088407193400441fd8caa0022096c12d001104ce0998008827304e400441f98ca600220f9c693001107c6341800883df19fc00441eb8cfa00220f3c64b0011077e323800883bb13c400441d98d1e00220e8c4e30011073e2798008839b13ac0044015802a127c0ef408d8bda0232028c3f100a1072e1a58650838b222c22b4021804207120e4c3ed1cb502f63e780bc82ef17b40bb41658e6205920e3c3411b7d070e62783a8812f0aec04b41bf8bbe0c920ddc72d05d1022e134808a836b424406141b3879201d20d7d08f0129068e4808104833f000c092419b8996182a0a9c0450e72054a0ccc6170011065e30c8008832b1884004418f926a00220a9c20d09a6054c8318d4683173c3c26f820901d60d3c1884005800a07e20c3c0050405060e00281d8828f00140a34181800a07c20bfc005049505f6002854482f7001447f4179800a131a080c005020103d600280f480bf001402f4175800a08fa029c00500a504f6002813c82e700148624171800a13ea0b6c00522a905ae00283de82cf00148214161800a15320afc0051205056e002845a82af00143d24155800a1db20a8c0050fa5053e0028b568297001414e4149800a08ea0a2c0051e19050e002836e824b0014516411d800a2bca08ac00512a504460028a98821f00145334107800a2c5a081c005113d03de00288a281bf001440940db800a2c7206cc0051151030e0028aae8177001456a40b7800a2c9205ac0050c0502560028ac280fb00145064077800a2c2203ac00515fd01260028754807b00145944037800a00dc5618af3007a16fc5578e6500321e9201ec005006e2bcc58e8005158618dc424800500321e947328aaf0c6e0e8c6419068806f00143e98019800a02542818003000a045401b8411163a0064821807514950066002801900ee045458e8e0d006e430c002803d023a00dc208811500ee1ea400c85fd16f2079c024866f10ee415c2c2807d155e1254088855d01ee02dc2d486630a8206d42fc8f4509ca019c48b816680fb001400c8077022a2c7470680b515fe2bcc4088d271585012600287a9022a02d403b8037163a0064706804900fa21dc2c28aff0fa221244228f87074e1dd4408800512a6147c5798ac31a4e2abc081849516d61aaa05bc49502d501f66518118807b1ea401e807d18b600dc08a8077016e02ec57a8bcf14ed02ee002807d0f5202d408a8037012a21dc33780af016e02ec23c80c321862c72061cccb141e2f3c4fb40bb817629345e78a34817710444db8005163a2a0c5808c5f145d02de0028019001202d403b8115006e)))) (q (q (ReplayFast.packedGroup 6 0x1640398043015d025e0ea839f086501e60368075026e030a02cc80900f201644058003012a210483886fb023a189472b807d02ae05c40a84059900e01cc02c8003022201d40af880b0df6025c0a2812509ce055a04bc097021a0e340ab84e7196e049204bc77f0486025c0fc8084812f162c83e8383070e0fe4130800d00ce07740fe824080b3055c403800310161bec03980b100ea044403c8059101202cc4318c4507aa05ac0868095023a054406680970f7a1eec089800d03260362059c80b00e6000c03a80790222016440480cf00f2000c08e80590ce60604337811100e620240b583dd01660432067c11d0ce60604337816101661bec0868e8700fa0b3406740b1800601d440580030df6000c08380590f4601dc3d08861000601e402c8821021e202404a811d02a202c4066c6251cae033403e40b1800601e4039809701620432059c09701661ef43dd8b5d02f9025e245809703fa0efc099820911f2044a03cc079000604140398157022203a408683dd01f502e631880b881f7202c37d877f02221e9c0748761021a09545d940e98f4e1dfc44880270466149c42e907d0aca13e4009c733002501e603c807302a2057c046815681cf07ac2d0408d811a039c3de84de81cf02340858476811b126476d808c81c7074c0d440d782220cbc0ad814500fa020c092408d89be3c1203cc80700060414088807302a202340b583dd021a202c03c8156811b02340ab40cf821a1bec1c689a302490236001808d021a044440586fb071a04140a88809012a04f40838e39024a033c02f818b1042043a067c6fb02be062c632807c811b01cc0a880031016057c03cc809010e01e406780270bfa017426f8383016641f41df80d7011a076a043c3f702e61eec250808680f30bbc1118d7107060e0409580790eb2099c006849d0dea05246a38048819f1ef43dd823f001a0f640a180f3178902ae0f8800c814b003409c82088147119c316409785de0912046c4e90ebd02160e682430011020e1a7815280d325641144065819e0bfc0884061835a17ac052404d825205cc1ec404580fa397437d403f875e03a2002c0a3000900e60e7875e800f398c2828e3300d100160c8803f012e060c0c38317020e001c022800501b60584082806d00c200e408e804d005a079403a874300ca010433487610ebe020c87c824f04a20b4c0424065834205da026c005062e061c0c18097000e06440b0810500c200e403680db035e18bc37d80b7022e400201cc06d008a06b42f9888b165e00e41298e0702c6087c346856113c500e62f981ad165e00e40264061832205840828007012e060c0c38317101a01840d6888b011a08c4169860e80c306440b0810500da001406d811d048e041a01cc16300c900160c8803f030e0014210803910ba21fc0bd4039901200140c38183012e00fc0038191062e02ac210813500da21fc10b803900c2069c0b182d305b610fc5978d73001a0fac2f180fb04d6166c0204005830e001443f815e815706440bd40658bc6011464b816c800b06440c38183012e00fc0038135008a0c5c00286230cc2145c0d780af0e7200b415f82a9017602dc0068579034202ac6b982fb01ce068a002c809030e00fc42e83b500ca018c0c18097000e011418b80e30a160534002842f0eca3f6c87c82a3049e09242648435165d05360c88183012e00fc02283170e72053402040e3807e06c428e81af0322061c0c18097000e04d400284dd023a073431286070ce6060407181048363061c0c18097007e001c09a8c8b0ab220240d881a1001a3b1c00241b1800e061c0c18097007e04d46458065062e06c4002885d076a01940318045085e1d947ed90f90546133412741b1830e060c04b803f000e04d4645885d076a011418b8739000a0536217876512ee093a09ac89504ae19642fd8561084103a613280270f76023c0a64007800e057a01dc1dd011d001e0368191000e20240d7803b023a189406185bf1082320c838403b807e061c0c880970306095c03f865900ee013441180ba800f057c0c880db020e061c00381b30ed6001410081b4800f057c1388187032200fc04b8183000e0014134806d01b6030c083803b017603a408e8629197103a607483eb11161d2a074c26716b500ee074833d00763f22074c3eb1eba01b410e88770d8619a42b781a101d206c409580670fca36c409a880d08e6083c28e4007830e057c13883eb032200fc0c1821b0e5a01043dc812f1a9a0cf4003427381b61bec086839900da01045d082e5023909c60c8826f81b6070c37d41ff8bbe07fa134c2d90762098413f4265804e17f43af81dd039e0734047800d21020372126c7bb04990916122875e84af225486d885d05b2149a125c75f046609160e6806683ff137c0ff4243827216cc02e41918496091201fc097007e028e12b815e813300640204097848a028c04b86fa807f057c00180990ed2061c036803f0f2a0804076c19101b500fe404818710fe026401f80030ed201040bf80ed00ed075e0f28106807f0014001818702be091401f80e3104e02ea01fc003062e061c0c1809902be00fc08e806d020e06cc0f280da807f01140d6888b0be6099412181d7007e455c129403f835a2254177803f0072216461a82d309be094a121c1ad04861e5212ec8090129090e44a82650f32) (q (ReplayFast.packedGroup 6 0x760ab815f02a200040088003020e1bec053801d00ea174c07e876b0d621f3c006806f021a211c1c5838104ce0102037c08500e90186053880d012a18bc030807d00be3142035cf51012900ee034806b00760882035c0690762365a034c1eb031d00c60e781988003004400186fb014e047400080b302ae05440af803100ee043440680951f360e2c05c406180621be2027cc5b0a4601360128261046d009611a82590019005e1a4875b00e60fc4027833d0d850046026802100d20094010804d000a005c0cf8011008f41fc04e86fa802301340028021004a005c44e8317016a06b400e8093008e17ac030804b0242004406584cb001a019c2af82dd1e861b3c6278610804b0084026802500d3000c03787a7008100960018099004900860108156809b00840268069000605440ab80a70df602c40b3806b101a02f6808809480d7029c03581c2816301a40a88157009a057c10286890e4e000c0dd880d016a06941f78c31016201fa05ac017113a06b41a58093016a020405e40b58e4e132c00686f704c6157c109849d0fe642ac2ab80bf054901fe37d807f021902c60798409031101fe04a80a71f4201f2035c72703d6303403f822d00d604e411a822f03ce1e9c3be824a80d71c9c035821480ff1c9c4068c0d03d6006c4c1800d027208d40ca81e7046e11f42ab81e880d3013400180250222203403440258006047403f8157009a06ec01280a70c52053a03fc04d0006047437d80a700fe04444069033012901fe0af815702a2081407981f30b5212642d18dab101a02d2012c0410e4e1e9c0ce877d04ca1d7c4c3845d0dce2cec0124069806e0102026c0030132000c37d80a7000e00740a8815f02ae01a402681c280d3001c0ab8151113a01a2026c5d301fa01343588173047e00344c1814280d3001c001801d00f2043402085d301fa023c034807f004e137c60b86c90d8a06ac0d28565001a420417e408383e208ea03fc89d1fca0b741d880828027414c26a80ae800f00040368003023a01d405381d700060264000c0030df601d40538007022200045a781068003054400380b100061bec0ab80a7000204340208111014e399400987691699004e3d380270ebe01fc6de8012812f075c03a400782a2000c03a800702aa1bec02080a7020e1dac08e8085012e043205cc3e520ba05041c08d6302d2110204bc097108a354c3118028810b029c7fb810680f3000c37d80778002029a027c58d03922d72003c0030082000c00e808500ee047405380a300f2354c08e80a70c521e9c7328769000e17f4013805d1946050402786ff0b2604245a8808f01b9028e00180a2800f0b7c3998006801f003c07640b7801e09ca01bc00f006d015600780548167003c08140b1801e03da053c00f01b50296007879e810b20740824079810a007c04781d900f1028e007826e810b007c07082030f02021203cc1dd032901a62e9845f0cb606ac1d980790fd9011e2f387310ace011c0348fe505320a4c3fd84cb034a048a04bc7bd07ce316a03fc07f0fe5022e0e7876680ff36f43af40078ed2001c0114079913a140426f4069913a1cc402385671d5a3f9202cc7a70ace1cc41b440478e62179c0938d3f008e132c0b28d4f05ae0032028c88b02fe010200fc13308be090a00ec00f01bd006e0f58f04802f227416f834900e2066a007c80b100e000c37d808b00fa007403c8003002e006c0ab80af22a6071402c800e803b000c045807d00f2005c00d806910fe01fc00e89a702960d2c1f880510342007a034c00300f201a40a8408b8006097400186fb002e0494621807480f3000c03c801a810703bc2204059803633cc43f83f110de14fc036811d185620240e580951cba01f200bc01b002e052c0a8915300fe016203cc0a70081005e001801b00f2005c0418156802f006c00b801d015d01e6001801b00f20074041c15f01ca010203cc01b02ae3ebc0574071834a0fbc22140698082201c03480030df6057c40481570006049403a801b00e23a1402483ad1c8901c60018095188601f2034c15f003603940ab4017803621fc1a4801680b3006c1a48cf3003a083406240438f9e08fa016c02d007b1f3c224402d8372166c03485628053044c014402b839e0652014c26d01490096285820a8037201c02c880b1012010c001801b0132047404a80b702ea01d4385802500ee047404a85bf018602dc0ba81110e1602bc0ae80e3024900962df80c300ea035c0168125028e074c17a85730db1006e00180590132000c02c880b0e160444012832f00fa05140cf880900da01d4021811d003600a404a8137018605748a9402580b22024036880b0e16000c08880750086047400d803d0052025431280b91cee15dc01580250ed20104178838b071a04345f98f6d00e2022c07f402980ee2094087401b80b22024001809500860474088880b0e16006c0028145065e067c03e8029010601e200dc0590086000c404880b0e16006c02c80218006026200dc095020e01b408e862500ea044408a80b90146397409b8e770aee01f406180250042020c09281470596070445b801a804301d4012810f012e10cc010838b071a06dc08680b10dae1c040a380410f7205bc37a83ff09260372058c76900821ee43b08255037a07d40fb86f70e720492021c0590006010c3a780408087) (ReplayFast.packedGroup 5 0x15e031801c807f0f9c1338076800300fc0004005800a015a019c033000101de7ee800080df046c000406988f20002033c0f50001018e1a0800080c30f0c000405d8192000202dc301000101661db800080a30ebc000404d868a0002022c3570001002611b80090001008e3b480590045007e00f88f9009a0e1a004c01f001200940e681fa806b00d400040138002177c00980e7046e12840f0821103fd010e12d803d8f7607744c940359c8608942058d3501d62f0c01a401d8002010c3d884a10d0a31f4022803d01e213843d940118b66117c3fc400d8002016c007889d05ae0b74028823700ce05e400e8435001a07440cb801101a207b202dc001006622740d6809300a21b2c0ef823721420b7403d405183de02aa023c19503320564369403b807603940244013835a07ac2ef80130d8e447c0cb404580020d041888bbf0b520fbc47d403d8136419a01dc0010682089c1d68bbf047e03c43dd86dc802700041ab85df035a1c940094039807200ec0338e1704be081c006403b807204b46478130806b000423c88f10426024406089d8806300041a0802b049a00f2017c089000100ae0008341049a1f3c0e390c719a608fc42a8213001a00d40c2802a80531cc47a68213005e398c2498035005207c41038059041202a40b1845e8053000410683430455007644e81a503e205e200bc0010e620d041138e63027e00bc2498035038d004e00081ad06ae177c08f4011810207bc7a98196801f000444e834100c606ac0f387b3031a1f3a005c80f0001001e4088000800b0bac000c003014e00040b38005020a01b400580bc800b001442f8150800b000c0038079021a000400181110df6029c4068c4b012a001431b811c800f00440018107014e000408880070df5002e0018011020e029c00081110e162034003cb4f00e9001604a80a70002044437d8c4b2052010431181eb006207ac0348029047a12040f18df8800300440018007000a0004005801d18b204940e280468017000c0008007000a05542ec80408003001c00280030df6004c000800b023a029c0368629001e1da40208ce9025e1ee438a810d00ba016a005c00700160012009d153000e00140ab80030026025409d8003023a01140364013901a000c08e80a702ae01b40088096800f000c00e801300a2000c020801d00261ee40368003014e001c04a801701a603e200bc01d000602dc009c003003a004c10080408027000c0208003023a007405783f122a6029c009813b000e02547cd807f0716005c6b881191b361b0c10c80ad0019001e4068006803b000c37d800102a2057c0ab801d0146010401d808d00c1))) (q (q (ReplayFast.packedGroup 4 0x860218016803f007c00380050006014c080800300ea007436a401f802e00bc0af401d80120154001876b001601d200cc00d00d9005e00580550012000c0aa806d002301d43b5800c801300140018106800b002c0018005008200640bd4005800a002402a8003001b001c035400580aa000c0068111000e0254004862f0042010400284e7006e008c0618053003a005c008401d800601540038095001218bc01080670aed005e001804d00d2021c01a400d80aa000c00380210082005c02980c3012a0024317800d00232dc405d400d8006001c0108041002e030c03a80950012015c09b811c8013000c00f80bb007a000c020800300aa00340888011003e00840048029021a027c01087a70ebe093479480830039007e001801103d600340888041003b000c02a8009021a0e4c7d5805500421e9c02381cd03ba1da43b08039200e0822008c003001a00fa007c00300fa24c42d4848704710036036815f0006001c01080630056227400f800f003a00cc063800d00e20042015c00300aa001c04a8021023a00b40208e01005500b600180630042031c020803108be00b402e806100b501460038094807f04440398007006d00f6413810e80230044020401f8012014444e8063014100260048059003d000601f8001004a15fc11b803d011d) (ReplayFast.packedGroup 3 0x12240284005802e1ef400b8005004e099c47c808b0ece03540e68b5f0149003e00280030012015400681250596051c03a804f0f42356a003c00300aa002403a876b000e02547a88003000e006c082815100120154001809500ea122408e800d021a0494007811107ba0e4c723831700ca0ce40df807c801f000c00280170012015404a80750186122408e81eb001a01240258053024a00ec00a801300be003c82382088027005c00285df035a0114009806e803700240018055000e025403a876b1ea2001c0a8800900aa005c001809500ea1dac00d8fb90239003602a8003003a0034036401d8016007a006c01d0019)) (q (ReplayFast.packedGroup 1 0x2402a80030022005c001800900aa001c03a800d024a004c0008111001e0f5466a8623004205cc03280251c8e0e2c00240138006002402a8075023a) (ReplayFast.packedGroup 0 0x1cc00580030012015403a876b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h53 h58 h59 h64 h122 h188
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z4023,Z924,Z924⟩,Z1578,Z2274⟩,⟨⟨(R u71 Z312 71),Z3295,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,Z2411⟩,⟨⟨(R Z550 u140 140),Z3635,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1316 u89 89),Z4151,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2154,Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u59 (R u57 Z3012 57) 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3312,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2433⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,⟨Z1380,Z4167,Z1380,Z1380⟩,(R u7 Z1962 7),Z2665⟩,⟨⟨Z771,Z3975,Z771,Z771⟩,Z1493,(R (R Z2217 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨Z992,Z4055,Z992,Z992⟩,Z1637,Z2348⟩,⟨⟨Z450,Z3376,Z450,Z450⟩,⟨Z1163,Z4119,Z1163,Z1163⟩,Z1834,Z2480⟩,⟨⟨(R Z630 u69 69),Z3922,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,Z2005,Z2687⟩,⟨⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2235,Z2847⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u59 Z3229 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4071,Z1039,Z1039⟩,Z1704,Z2372⟩,⟨⟨Z500,Z3491,Z500,Z500⟩,⟨Z1210,(R Z4135 u53 53),Z1210,Z1210⟩,Z1879,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,Z2048,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z876,Z4007,Z876,Z876⟩,Z1547,Z2257,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2978 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4027 u53 53),Z929,Z929⟩,Z1583,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3299,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4091,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2415⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,⟨Z1356,Z4155,Z1356,Z1356⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z735,Z3963,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R u122 Z2159 122),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z974 u148 148),(R Z4043 u53 53),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1620,Z2332⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3316,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2450⟩,⟨⟨Z607,Z3904,Z607,Z607⟩,Z1384,(R u7 Z1976 7),Z2675⟩,⟨⟨Z778,Z3979,Z778,Z778⟩,Z1499,(R (R Z2222 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z189,Z189⟩,⟨Z998,Z4059,Z998,Z998⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨Z1178,Z4123,Z1178,Z1178⟩,Z1839,Z2484⟩,⟨⟨(R u6 Z642 6),Z3927,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1406,Z2022,Z2692⟩,⟨⟨Z847,Z3995,Z847,Z847⟩,Z1528,Z2239,Z2854⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4075,Z1048,Z1048⟩,Z1716,Z2379⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨Z1215,Z4139,Z1215,Z1215⟩,Z1884,Z2594⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1422,Z2059,Z2753⟩,⟨⟨Z884,Z4011,Z884,Z884⟩,Z1563,Z2261,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4031,Z937,Z937⟩,Z1587,Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3304,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4095,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2420⟩,⟨⟨Z566,Z3817,Z566,Z566⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4159 u53 53),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨Z749,Z3967,Z749,Z749⟩,Z1484,(R u122 Z2163 122),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3092 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4047,Z979,Z979⟩,Z1624,Z2336⟩,⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1824 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z613,Z3910,Z613,Z613⟩,Z1388,(R u71 Z1993 71),Z2679⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,Z1509,Z2226,Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3195 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4063,Z1002,Z1002⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨Z1193,(R Z4127 u53 53),Z1193,Z1193⟩,Z1846,Z2541⟩,⟨⟨(R u6 Z653 6),Z3932,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,Z2033,Z2696⟩,⟨⟨Z858,Z3999,Z858,Z858⟩,Z1532,Z2243,Z2859⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4079,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1722,Z2383⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4143,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1892,Z2630⟩,⟨⟨(R u7 Z697 7),Z3950,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2117,Z2767⟩,⟨⟨Z896,Z4015,Z896,Z896⟩,Z1567,Z2266,Z2903⟩⟩⟩,⟨⟨⟨⟨Z35,(R u59 (R u57 Z3002 57) 59),Z35,Z35⟩,⟨Z947,Z4035,Z947,Z947⟩,(R (R Z1612 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨Z368,Z3308,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4099,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2425⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,⟨Z1376,Z4163,Z1376,Z1376⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨Z758,Z3971,Z758,Z758⟩,Z1488,Z2201,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z4051,Z984,Z984⟩,Z1629,Z2342⟩,⟨⟨Z440,Z3353,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2471⟩,⟨⟨Z622,Z3918,Z622,Z622⟩,Z1392,(R u71 Z2000 71),Z2683⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2230,Z2843⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 Z3201 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4067,Z1032,Z1032⟩,Z1695,Z2367⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨Z1200,Z4131,Z1200,Z1200⟩,Z1850,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3936,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1414,Z2038,Z2730⟩,⟨⟨Z870,Z4003,Z870,Z870⟩,Z1536,Z2253,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,Z2388⟩,⟨⟨Z525,Z3609,Z525,Z525⟩,⟨(R (R Z1295 u58 58) u154 154),Z4147,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1902 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),(R (R (R Z2140 u41 41) u58 58) u170 170),(R Z2776 u53 53)⟩,⟨⟨Z902,Z4019,Z902,Z902⟩,Z1572,Z2270,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2975 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4024,Z925,Z925⟩,Z1579,Z2275⟩,⟨⟨(R u71 Z313 71),Z3296,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,Z2412⟩,⟨⟨(R Z551 u140 140),Z3644,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1322,Z4152,Z1322,Z1322⟩,(R u6 Z1923 6),Z2648⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R u122 Z2155 122),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u59 (R u57 Z3013 57) 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z4040,Z963,Z963⟩,Z1617,Z2329⟩,⟨⟨(R u65 Z396 65),Z3313,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,Z2434⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,Z1381,(R u7 Z1965 7),Z2666⟩,⟨⟨Z772,Z3976,Z772,Z772⟩,Z1494,(R (R Z2219 u105 105) u123 123),Z2811⟩⟩,⟨⟨⟨Z164,Z3178,Z164,Z164⟩,⟨Z994,Z4056,Z994,Z994⟩,Z1638,Z2351⟩,⟨⟨Z451,Z3378,Z451,Z451⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,Z1835,Z2481⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,Z1403,Z2011,Z2689⟩,⟨⟨(R u65 Z830 65),Z3992,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2236,Z2849⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,(R Z4072 u53 53),Z1041,Z1041⟩,Z1705,Z2376⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,Z1880,Z2583⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,Z2049,(R Z2750 u125 125)⟩,⟨⟨Z878,Z4008,Z878,Z878⟩,Z1560,Z2258,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4028,Z931,Z931⟩,Z1584,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3300,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4092,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2416⟩,⟨⟨Z557,Z3746,Z557,Z557⟩,⟨Z1365,Z4156,Z1365,Z1365⟩,(R u70 Z1938 70),Z2652⟩,⟨⟨Z739,Z3964,Z739,Z739⟩,Z1481,(R u122 Z2160 122),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3089 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u148 148),Z4044,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1621,Z2333⟩,⟨⟨Z421,Z3317,Z421,Z421⟩,⟨(R u71 Z1139 71),(R Z4108 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1385,(R u7 Z1978 7),Z2676⟩,⟨⟨Z781,Z3980,Z781,Z781⟩,Z1500,Z2223,Z2835⟩⟩,⟨⟨⟨Z190,(R (R (R Z3182 u61 61) u64 64) u190 190),Z190,Z190⟩,⟨Z999,Z4060,Z999,Z999⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨Z1181,Z4124,Z1181,Z1181⟩,Z1841,Z2485⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,Z2023,Z2693⟩,⟨⟨Z849,Z3996,Z849,Z849⟩,Z1529,Z2240,Z2855⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3257,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4076,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,Z2380⟩,⟨⟨Z510,Z3505,Z510,Z510⟩,⟨Z1269,Z4140,Z1269,Z1269⟩,Z1886,(R (R Z2617 u49 49) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3947,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1423,Z2060,Z2764⟩,⟨⟨Z892,Z4012,Z892,Z892⟩,Z1564,Z2262,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z2998 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4032,Z939,Z939⟩,(R (R Z1609 u64 64) u160 160),Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3305,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4096,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2421⟩,⟨⟨Z569,Z3820,Z569,Z569⟩,⟨(R Z1373 u123 123),(R Z4160 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),Z2658⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1485,(R Z2165 u105 105),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3093 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z4048,Z980,Z980⟩,Z1626,Z2339⟩,⟨⟨Z433,Z3328,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1825 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,Z1389,(R u71 Z1994 71),Z2680⟩,⟨⟨Z789,Z3984,Z789,Z789⟩,Z1510,Z2227,Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3196 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4064,Z1003,Z1003⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z471,Z3422,Z471,Z471⟩,⟨Z1194,Z4128,Z1194,Z1194⟩,Z1847,Z2560⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2034,Z2697⟩,⟨⟨Z860,Z4000,Z860,Z860⟩,Z1533,Z2250,Z2875⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3261 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4080,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,Z2385⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4144,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1895,Z2639⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),Z2132,Z2768⟩,⟨⟨Z897,Z4016,Z897,Z897⟩,Z1569,Z2267,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u59 (R u57 Z3003 57) 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z4036,Z949,Z949⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3309,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,Z1783,Z2427⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,⟨Z1377,Z4164,Z1377,Z1377⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨Z760,Z3972,Z760,Z760⟩,Z1490,Z2203,Z2803⟩⟩,⟨⟨⟨Z141,Z3097,Z141,Z141⟩,⟨Z986,Z4052,Z986,Z986⟩,Z1634,Z2343⟩,⟨⟨Z443,Z3372,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,Z2473⟩,⟨⟨Z625,Z3919,Z625,Z625⟩,Z1393,(R u71 Z2002 71),Z2684⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2231,Z2844⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3203 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4068,Z1034,Z1034⟩,Z1696,Z2368⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,⟨Z1202,Z4132,Z1202,Z1202⟩,Z1851,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,Z2042,Z2736⟩,⟨⟨Z872,Z4004,Z872,Z872⟩,Z1537,Z2254,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2394⟩,⟨⟨Z526,Z3612,Z526,Z526⟩,⟨(R u122 Z1308 122),(R Z4148 u53 53),(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R (R (R Z2141 u41 41) u58 58) u170 170),(R Z2778 u53 53)⟩,⟨⟨Z907,Z4020,Z907,Z907⟩,Z1573,Z2271,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4025,Z926,Z926⟩,Z1581,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3297,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,Z2413⟩,⟨⟨(R Z552 u140 140),Z3661,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1353,(R Z4153 u53 53),Z1353,Z1353⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2156,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u59 (R u57 Z3014 57) 59),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z972 u148 148),Z4041,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1618,Z2330⟩,⟨⟨(R u65 Z399 65),Z3314,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4105,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,Z2435⟩,⟨⟨(R Z601 u5 5),Z3901,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,(R u7 Z1967 7),Z2667⟩,⟨⟨Z775,Z3977,Z775,Z775⟩,Z1496,(R (R Z2220 u105 105) u123 123),(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z995,Z4057,Z995,Z995⟩,Z1639,Z2356⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨Z1174,Z4121,Z1174,Z1174⟩,Z1837,Z2482⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1404,Z2016,Z2690⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3993,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2237,Z2850⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4073,Z1043,Z1043⟩,Z1707,Z2377⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨Z1213,Z4137,Z1213,Z1213⟩,Z1881,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z679 70),Z3944,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,Z2051,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z880,Z4009,Z880,Z880⟩,Z1561,Z2259,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2980 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4029,Z933,Z933⟩,Z1585,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3302,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4093,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1772,Z2418⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨(R (R Z1370 u89 89) u123 123),Z4157,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨Z745,Z3965,Z745,Z745⟩,Z1482,Z2161,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3090 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u148 148),Z4045,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1622,Z2334⟩,⟨⟨Z424,Z3318,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4109,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1820 u164 164),(R Z2457 u176 176)⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,Z1386,(R u71 Z1988 71),Z2677⟩,⟨⟨Z784,Z3981,Z784,Z784⟩,Z1506,Z2224,Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2360⟩,⟨⟨Z463,Z3390,Z463,Z463⟩,⟨Z1186,Z4125,Z1186,Z1186⟩,Z1842,Z2486⟩,⟨⟨(R u6 Z648 6),(R Z3929 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,Z2025,Z2694⟩,⟨⟨Z854,Z3997,Z854,Z854⟩,Z1530,Z2241,Z2856⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3258 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4077,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2381⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨Z1281,Z4141,Z1281,Z1281⟩,Z1889,Z2626⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1425,Z2061,Z2765⟩,⟨⟨Z894,Z4013,Z894,Z894⟩,Z1565,Z2264,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4033,Z942,Z942⟩,(R (R Z1610 u64 64) u160 160),Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3306,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4097 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2422⟩,⟨⟨Z570,Z3823,Z570,Z570⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4161 u53 53),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2659⟩,⟨⟨Z752,(R Z3969 u53 53),Z752,Z752⟩,Z1486,Z2170,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3094 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z4049,Z981,Z981⟩,Z1627,Z2340⟩,⟨⟨Z434,Z3351,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2466⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,Z1390,(R u71 Z1997 71),Z2681⟩,⟨⟨Z790,Z3985,Z790,Z790⟩,Z1511,Z2228,Z2840⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 Z3197 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4065,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,Z1848,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2035,Z2699⟩,⟨⟨Z863,Z4001,Z863,Z863⟩,Z1534,Z2251,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3262 u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,Z1727,Z2386⟩,⟨⟨Z521,Z3602,Z521,Z521⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4145,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R Z1900 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),Z2135,Z2770⟩,⟨⟨Z898,Z4017,Z898,Z898⟩,Z1570,Z2268,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u59 (R u57 Z3010 57) 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4037,Z950,Z950⟩,Z1614,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3310,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4101,Z1110,Z1110⟩,Z1784,Z2430⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,⟨Z1378,Z4165,Z1378,Z1378⟩,Z1952,Z2663⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1491,Z2205,Z2804⟩⟩,⟨⟨⟨Z161,Z3098,Z161,Z161⟩,⟨Z987,Z4053,Z987,Z987⟩,Z1635,Z2345⟩,⟨⟨Z446,Z3373,Z446,Z446⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2476⟩,⟨⟨(R Z627 u69 69),Z3920,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u71 Z2003 71),Z2685⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3989,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1516,Z2233,Z2845⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3208 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4069,Z1035,Z1035⟩,Z1698,Z2369⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,Z1852,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2043,Z2742⟩,⟨⟨Z873,(R Z4005 u53 53),Z873,Z873⟩,Z1538,Z2255,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3293,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),(R Z4085 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1741,Z2409⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R u122 Z1310 122),Z4149,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2780⟩,⟨⟨Z921,Z4021,Z921,Z921⟩,Z1575,Z2272,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4026,Z928,Z928⟩,Z1582,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨Z315,Z3298,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4090,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2414⟩,⟨⟨(R Z553 u140 140),Z3690,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1354,Z4154,Z1354,Z1354⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),(R u122 Z2157 122),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u59 (R u57 Z3015 57) 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z973 u148 148),Z4042,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1619,Z2331⟩,⟨⟨(R u65 Z405 65),Z3315,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4106,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2444⟩,⟨⟨(R Z602 u5 5),Z3902,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R u7 Z1968 7),Z2674⟩,⟨⟨Z777,Z3978,Z777,Z777⟩,Z1497,(R Z2221 u123 123),Z2833⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨Z996,(R Z4058 u53 53),Z996,Z996⟩,Z1640,Z2357⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,Z1838,Z2483⟩,⟨⟨(R u6 Z641 6),Z3926,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1405,Z2019,Z2691⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,Z1523,Z2238,Z2853⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4074,Z1045,Z1045⟩,Z1710,Z2378⟩,⟨⟨Z506,Z3500,Z506,Z506⟩,⟨Z1214,Z4138,Z1214,Z1214⟩,Z1883,(R Z2590 u113 113)⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1421,Z2054,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,Z1562,Z2260,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4030,Z935,Z935⟩,Z1586,Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3303,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4094,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2419⟩,⟨⟨Z563,Z3816,Z563,Z563⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4158 u53 53),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2655⟩,⟨⟨Z746,Z3966,Z746,Z746⟩,Z1483,(R u122 Z2162 122),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3091 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u148 148),Z4046,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1623,Z2335⟩,⟨⟨Z425,Z3319,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4110,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1823 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z612,Z3909,Z612,Z612⟩,Z1387,(R u71 Z1991 71),Z2678⟩,⟨⟨Z786,Z3982,Z786,Z786⟩,Z1508,Z2225,Z2837⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4062,Z1001,Z1001⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨Z1191,Z4126,Z1191,Z1191⟩,Z1844,Z2487⟩,⟨⟨(R u6 Z651 6),(R Z3930 u53 53),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2028,Z2695⟩,⟨⟨Z856,Z3998,Z856,Z856⟩,Z1531,Z2242,Z2857⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3259 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z4078,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,Z2382⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨Z1286,(R Z4142 u53 53),Z1286,Z1286⟩,Z1890,Z2627⟩,⟨⟨(R u7 Z694 7),Z3949,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,Z2062,Z2766⟩,⟨⟨Z895,Z4014,Z895,Z895⟩,Z1566,Z2265,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u59 (R u57 Z3001 57) 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4034,Z945,Z945⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3307,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4098,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2424⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u70 Z1949 70),Z2660⟩,⟨⟨Z755,(R Z3970 u53 53),Z755,Z755⟩,Z1487,(R (R Z2192 u41 41) u171 171),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z4050,Z983,Z983⟩,Z1628,Z2341⟩,⟨⟨Z437,Z3352,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2470⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,Z1391,(R u71 Z1999 71),Z2682⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,Z1512,Z2229,Z2841⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4066,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,Z2366⟩,⟨⟨Z473,Z3441,Z473,Z473⟩,⟨Z1198,Z4130,Z1198,Z1198⟩,Z1849,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2037,Z2729⟩,⟨⟨Z868,Z4002,Z868,Z868⟩,Z1535,Z2252,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3263 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4082,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,Z2387⟩,⟨⟨Z522,Z3606,Z522,Z522⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4146,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,(R Z1901 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2771⟩,⟨⟨Z900,Z4018,Z900,Z900⟩,Z1571,Z2269,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u59 (R u57 Z3011 57) 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4038,Z951,Z951⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3311,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2432⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,⟨Z1379,Z4166,Z1379,Z1379⟩,Z1958,Z2664⟩,⟨⟨Z763,Z3974,Z763,Z763⟩,Z1492,Z2214,Z2805⟩⟩,⟨⟨⟨Z162,(R Z3103 u123 123),Z162,Z162⟩,⟨Z991,Z4054,Z991,Z991⟩,Z1636,Z2346⟩,⟨⟨Z448,Z3375,Z448,Z448⟩,⟨Z1158,(R Z4118 u53 53),Z1158,Z1158⟩,Z1833,Z2479⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u71 Z2004 71),Z2686⟩,⟨⟨(R u65 Z821 65),Z3990,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2234,Z2846⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3211,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4070,Z1037,Z1037⟩,Z1701,Z2371⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),Z2580⟩,⟨⟨(R u70 Z674 70),Z3940,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2045,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z875,(R Z4006 u53 53),Z875,Z875⟩,Z1541,Z2256,Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2410⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,⟨(R u122 Z1313 122),Z4150,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R (R Z2143 u58 58) u170 170),Z2781⟩,⟨⟨Z923,Z4022,Z923,Z923⟩,Z1576,Z2273,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
