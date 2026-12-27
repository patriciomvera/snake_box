import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2477805 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 5839167561) (lf 13577312605488242360368)) (node (node (lf 6241361941) (lf 10200743953) (lf 6241361941) (lf 6241361941)) (lf 9298010295745849426076) (lf 123709890928845) (lf 140754200477928)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 130307766132963) (lf 9445881521099197104318))) (node (node (node (lf 1188989885655154697) (lf 3350935) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 7315693645)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 6510157849) (lf 141303419314385)) (node (node (lf 4228112411) (lf 704529) (lf 4228112411) (lf 4228112411)) (lf 140200686117047) (lf 69825498701911) (lf 17114816731)) (node (node (lf 128105521160357) (lf 105565330604086) (lf 128105521160357) (lf 128105521160357)) (lf 1026932878448541828) (lf 13208400242012188368966) (lf 141304224686305))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 131956831289446) (lf 101717107859607) (lf 101717107859607)) (lf 1008921229322190992) (lf 1135037413527748780)) (node (node (lf 1677910037) (lf 1523845) (lf 1677910037) (lf 1677910037)) (lf 1126004373065261234) (lf 138003542139035) (lf 2023603)) (node (node (lf 35736342749209) (lf 17046683665) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 1008928926708908190) (lf 141304224653501)) (node (node (lf 1062952877965025444) (lf 14631256154) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 4899512329) (lf 8781695141208057757862) (lf 3449251))) (node (node (node (lf 401425) (lf 3457383) (lf 401425) (lf 401425)) (lf 66524279136309) (lf 51132995625029) (lf 140203907735759)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665325) (lf 68725718605853) (lf 7986798679)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 106115557105825) (lf 1153045214564942032) (lf 141304358985919)) (node (node (lf 106114751783081) (lf 136352327729216) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 62129454227529) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 169328817668149) (lf 138552693194836) (lf 169328817668149) (lf 169328817668149)) (lf 5436465223) (lf 1117024664621465828)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 136901614297269) (lf 8120967255) (lf 132507192107217)) (node (node (lf 12684861595) (lf 12080021521) (lf 12684861595) (lf 12684861595)) (lf 69823350956087) (lf 139103322218653) (lf 1153058410315186360)) (node (node (lf 1333122668064743432) (lf 12080185396) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 15235375299) (lf 130307497681061) (lf 141304359002353))) (node (node (node (lf 630801) (lf 3473729) (lf 630801) (lf 630801)) (node (lf 846777897163456660) (lf 139652607492186) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 1252047977422454807) (lf 3383707) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 136901614182553) (lf 52233044189267) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 69825364451407) (lf 2072701)) (node (node (lf 6789194545579406164104) (lf 119858981978166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 1612353545167495238) (lf 141303956250817))) (node (node (node (lf 1302673) (lf 3440987) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 136355548954736) (lf 135802505322647) (lf 135802505322647)) (lf 1728595) (lf 8523751535)) (node (node (lf 101715094462613) (lf 1089622) (lf 101715094462613) (lf 101715094462613)) (lf 1126004372998078618) (lf 120410684874907) (lf 1859795)) (node (node (lf 87046200935750735069642768) (lf 100065759117336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238511067168) (lf 6510338141) (lf 1153060609606910140)) (node (node (lf 12819226791) (lf 16107651184) (lf 12819226791) (lf 12819226791)) (lf 6107537483) (lf 1908841) (lf 3383707))) (node (node (node (lf 1450129) (lf 3391851) (lf 1450129) (lf 1450129)) (lf 31339772715033) (lf 121510330785989) (lf 1144046262788341966)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 68725718556749) (lf 16712130791)) (node (node (lf 810742502202318980) (lf 12483625000) (lf 810742502202318980) (lf 810742502202318980)) (lf 141300197695649) (lf 1153045214564843680) (lf 141304358887647)) (node (node (lf 132503030833321) (lf 704584) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 57731139051561) (lf 3227927)))) (node (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 1387141674337476628) (lf 15301640278) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449731147) (lf 1117024664621449384)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 8120885273) (lf 132507192074417)) (node (node (lf 14832378013) (lf 1523729) (lf 14832378013) (lf 14832378013)) (lf 1432213955031851038) (lf 8265136760400524181660) (lf 1024123)) (node (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 128108474179749) (lf 141304358969569))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (node (lf 11437512784544570728470) (lf 136354475212896) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405433495704) (lf 104576584825608357357961290) (lf 9445818463007429755056)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 105784551419033653416149022) (lf 1711436586065690684)) (node (node (lf 8560118009301034123400) (lf 131953610063926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 131407277777095) (lf 9482770506747171700928))) (node (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925142) (lf 139654620758136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14698586323) (lf 69826572574799)) (node (node (lf 6789122479188201341064) (lf 15436128358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311901) (lf 9224371956933029609626) (lf 2023543)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389089) (lf 141302345490653) (lf 2089087)) (node (node (lf 1450033) (lf 12885491776) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 57731273498665) (lf 3195149))) (node (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (lf 35737953542169) (lf 120960574963860) (lf 9372026984762097385646)) (node (node (lf 120409073868947) (lf 14630838362) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472877) (lf 123709890977997) (lf 16577781943)) (node (node (lf 100617059377319) (lf 11274993704) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545760) (lf 15504007363) (lf 140204578824383)) (node (node (lf 8855234388183685070992) (lf 15435874376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 66527500509225) (lf 3408169)))) (node (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 99517816152213) (lf 16912449622) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 7584194661)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703129) (lf 8120868937) (lf 132507057856689)) (node (node (lf 8117414157133615939732) (lf 589841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 9298167940976408625308) (lf 1007707)) (node (node (lf 128104984289447) (lf 136351522422836) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311491) (lf 1044961022799544484) (lf 141304358772929))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (node (lf 101717107957927) (lf 131956697071716) (lf 101717107957927) (lf 101717107957927)) (lf 101553310987325458780586000) (lf 1135039063399366860)) (node (node (lf 819742003734659206) (lf 10201636888) (lf 819742003734659206) (lf 819742003734659206)) (lf 138001528627387) (lf 138003676373211) (lf 203417839386706)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751548574) (lf 140202833862863) (lf 141304224768221)) (node (node (lf 15906250925) (lf 12886425664) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 131407143526567) (lf 9482761497348356702400))) (node (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 14698569875) (lf 69826438291535)) (node (node (lf 828750302635278472) (lf 17046741118) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557187765) (lf 53332555817045) (lf 8121147447)) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744801) (lf 141302345490593) (lf 14093884496544902398014)) (node (node (lf 1369155863667154960) (lf 123158187999296) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 119860593524939) (lf 66527500755017) (lf 3162383))) (node (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 66524279119897) (lf 6376054807) (lf 13577312605488510992464)) (node (node (lf 2214830101) (lf 16107233392) (lf 2214830101) (lf 2214830101)) (lf 7084401006900703232156) (lf 139103053766869) (lf 141303956300009)) (node (node (lf 819750800968704134) (lf 126455112319016) (lf 819750800968704134) (lf 819750800968704134)) (lf 13356277955) (lf 195720318353509) (lf 140203773386943)) (node (node (lf 12550840499) (lf 17046683720) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 128108608659625) (lf 3178801))))) (node (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 837769598330101906) (lf 126458065109076) (lf 837769598330101906) (lf 837769598330101906)) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 3473779) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 8120885333) (lf 13577312604388730732592)) (node (node (lf 6241624093) (lf 10201735192) (lf 6241624093) (lf 6241624093)) (lf 9298023808193998979228) (lf 139103322218709) (lf 1153058410315186360)) (node (node (lf 1333096279248805896) (lf 100067638165556) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 14161600707) (lf 128108474425541) (lf 9445881518900173848766))) (node (node (node (lf 684626317392527492) (lf 3375425) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846777897163571348) (lf 131956025983066) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 8389501005)) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (lf 106115288604825) (lf 8120967193) (lf 141303419314353)) (node (node (lf 4228112407) (lf 1187926) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 69825498701903) (lf 17114816699)) (node (node (lf 128104447385737) (lf 12214403126) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276495052932) (lf 1612353545167503463) (lf 141304224686273))) (node (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (lf 1080978823360118928) (lf 9298240007367613317292)) (node (node (lf 2214797333) (lf 12885991488) (lf 2214797333) (lf 2214797333)) (lf 9224227824150620029082) (lf 122610245066955) (lf 2056419)) (node (node (lf 35736342732825) (lf 17046839422) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260913) (lf 1144037465621381278) (lf 141304224522429)) (node (node (lf 11879702695) (lf 15033909344) (lf 11879702695) (lf 11879702695)) (lf 5436416009) (lf 9076843046387410583718) (lf 3482023))) (node (node (node (lf 663569) (lf 3539303) (lf 663569) (lf 663569)) (lf 35737953558569) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 68725987057749) (lf 7986798647)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728433) (lf 1013431976714698912) (lf 141304358953199)) (node (node (lf 132503030849705) (lf 138551351017536) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 62129454227497) (lf 3326223)))) (node (node (node (node (lf 106662426886276) (lf 3408183) (lf 106662426886276) (lf 106662426886276)) (node (lf 1387141674337476628) (lf 139652204838996) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6376005711) (lf 1080992019110461608)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719529) (lf 6510272537) (lf 132507192107185)) (node (node (lf 14832345243) (lf 12080783412) (lf 14832345243) (lf 14832345243)) (lf 69823350956063) (lf 139103053717709) (lf 140754200363192)) (node (node (lf 10920940896786848227336) (lf 116560312827956) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 8338874188302428700867) (lf 125909316706469) (lf 141304359002337))) (node (node (node (lf 147339658625040) (lf 3522881) (lf 147339658625040) (lf 147339658625040)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 139104396091621)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 7084382990303170461848) (lf 52233044189259) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 69825364451359) (lf 68727731888189)) (node (node (lf 8560118009301034123428) (lf 123157516910646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 131407277777123) (lf 141303956119745))) (node (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (lf 5839167571) (lf 7584211023)) (node (node (lf 88520954929289) (lf 14630821978) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 9224371956933029675210) (lf 1859763)) (node (node (lf 123705863954589) (lf 12483493912) (lf 123705863954589) (lf 123705863954589)) (lf 11806208974138999439392) (lf 53332690051153) (lf 1153060609606779068)) (node (node (lf 16040452263) (lf 16644522104) (lf 16040452263) (lf 16040452263)) (lf 6107553867) (lf 62129454243941) (lf 3178761))) (node (node (node (lf 1712273) (lf 3441003) (lf 1712273) (lf 1712273)) (lf 66524279136297) (lf 121510330671253) (lf 1144046262788341934)) (node (node (lf 102815008776339) (lf 1105992) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138605) (lf 68725718556701) (lf 16712130743)) (node (node (lf 1026915284316102788) (lf 105564391079976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 141300197630113) (lf 1153045214430625952) (lf 141304358887615)) (node (node (lf 132504104607917) (lf 14630469704) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 66528037642313) (lf 3424537)))) (node (node (node (node (lf 1613957) (lf 3178813) (lf 1613957) (lf 1613957)) (node (lf 101716973740197) (lf 15435874390) (lf 101716973740197) (lf 101716973740197)) (lf 6375989319) (lf 7449976907)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297257) (lf 6510256201) (lf 132507191877809)) (node (node (lf 12684861589) (lf 1523857) (lf 12684861589) (lf 12684861589)) (lf 1432213954964668446) (lf 9298167940976811344028) (lf 8389615707)) (node (node (lf 92919941079177) (lf 125356405981236) (lf 92919941079177) (lf 92919941079177)) (lf 55531042086981) (lf 130307497435301) (lf 141304358969537))) (node (node (node (lf 1286277) (lf 3162439) (lf 1286277) (lf 1286277)) (node (lf 1396180759429439510) (lf 138553498501216) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 711652314142883974) (lf 1106053) (lf 711652314142883974) (lf 711652314142883974)) (lf 9150449853405299277976) (lf 104576584825608357357961242) (lf 1007735)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 123710025195727) (lf 1711436586065559612)) (node (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113263053914246) (lf 131407277777063) (lf 9482770506747171569856))) (node (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14295916739) (lf 8523735143)) (node (node (lf 720660063086346376) (lf 16107217008) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810909) (lf 9224362949183415074970) (lf 8523817079)) (node (node (lf 106113677893785) (lf 10201251864) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744825) (lf 123710025212065) (lf 69826438225983)) (node (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (lf 120410282221763) (lf 66528037642343) (lf 3260685))) (node (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (lf 66524816023605) (lf 117112082825364) (lf 1144045712428351662)) (node (node (lf 837756402579759250) (lf 15033491552) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472861) (lf 139103322218715) (lf 1144050661371723958)) (node (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595480224) (lf 126459139875010) (lf 140204310388959)) (node (node (lf 8855301943827497320592) (lf 16107044936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 108807751488355205353373736) (lf 3424553)))) (node (node (node (node (lf 1630343) (lf 3211583) (lf 1630343) (lf 1630343)) (node (lf 103916265447589) (lf 17046683734) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 8389533805)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184565) (lf 5704851481) (lf 141303419347153)) (node (node (lf 1302559) (lf 1187912) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 1826911) (lf 17114833147)) (node (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 1062975421309026468) (lf 141304224751857))) (node (node (node (lf 1679517) (lf 3342667) (lf 1679517) (lf 1679517)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (lf 123709085573325) (lf 1135039063399366828)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 122610379350171) (lf 2056439)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751483038) (lf 140202833862815) (lf 139105067180253)) (node (node (lf 12684992677) (lf 1523784) (lf 12684992677) (lf 12684992677)) (lf 40136939708425) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558581) (lf 981901281160872082) (lf 140203907735783)) (node (node (lf 828750302635262088) (lf 1105937) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115557187757) (lf 68725987057755) (lf 8523800679)) (node (node (lf 7084274890716363292816) (lf 126454038577176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557171377) (lf 141302345474257) (lf 14093884494345342271550)) (node (node (lf 97318524526761) (lf 125357211287616) (lf 97318524526761) (lf 97318524526761)) (lf 119860459299010) (lf 66527500754985) (lf 3211535))) (node (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (lf 35737953443865) (lf 52232641470535) (lf 13577312605488510992432)) (node (node (lf 4093911069) (lf 16644104312) (lf 4093911069) (lf 4093911069)) (lf 9298023808194401697964) (lf 121510733455517) (lf 141303956299961)) (node (node (lf 1035923583082487942) (lf 131952670539816) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13624713411) (lf 1603340847951945796) (lf 9445881521099734106334)) (node (node (lf 12148170899) (lf 14227783764) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 136905372803303) (lf 3211569))))) (node (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 136904835899561)) (node (node (lf 1243039678521868309) (lf 3506547) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 101717107974313) (lf 5839167513) (lf 132507192107241)) (node (node (lf 10805813403) (lf 11274616849) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 123709890928797) (lf 140754200477880)) (node (node (lf 1333122668064800809) (lf 12483723316) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 15235342531) (lf 128108474425509) (lf 9408965512754617893054))) (node (node (node (lf 756683911430455428) (lf 3408193) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828761849185206420) (lf 136354072559706) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 68727060930661)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184553) (lf 8120770585) (lf 132506789224625)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 69825498701855) (lf 16846119099)) (node (node (lf 128105521225897) (lf 116560447045686) (lf 128105521225897) (lf 128105521225897)) (lf 8412670172895966150788) (lf 1612353544764842054) (lf 141304224555201))) (node (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 138553901154406) (lf 105015642841255) (lf 105015642841255)) (lf 1080987069898670224) (lf 1957999)) (node (node (lf 84626873552489231146975240) (lf 1089608) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1126004373065261210) (lf 122610245066907) (lf 2056403)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779568176) (lf 1144036915530023070) (lf 139104127525053)) (node (node (lf 12819243183) (lf 15302344804) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 9076870068535266164902) (lf 3514795))) (node (node (node (lf 1187977) (lf 3211625) (lf 1187977) (lf 1187977)) (lf 35737953558553) (lf 6241820741) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 68725987057741) (lf 7986667575)) (node (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728417) (lf 1153045214564941984) (lf 141304358953183)) (node (node (lf 132504104607919) (lf 139650862661696) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 66527500738633) (lf 3178773)))) (node (node (node (node (lf 1122437) (lf 3424567) (lf 1122437) (lf 1122437)) (node (lf 169328549208084) (lf 14630469718) (lf 169328549208084) (lf 169328549208084)) (lf 7449747535) (lf 1117020816129425576)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 106115288719513) (lf 8120885321) (lf 141303419363561)) (node (node (lf 10805813397) (lf 12214255633) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 139103053717661) (lf 2056315)) (node (node (lf 10920940896786848227336) (lf 12080300084) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1613893) (lf 130307766132933) (lf 141304359002305))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 34638441930775) (lf 126458870415456) (lf 34638441930775) (lf 34638441930775)) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 9150449853405433594024) (lf 51133398278219) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 69825364418639) (lf 68726792364093)) (node (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 128108608643239) (lf 141303419248833))) (node (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 139654083887216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6107603027) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 15033475168) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977629) (lf 8191345281055680184474) (lf 1728691)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744829) (lf 6510321745) (lf 1139548160517701820)) (node (node (lf 16040583343) (lf 16912957564) (lf 16040583343) (lf 16040583343)) (lf 1486237360290627659) (lf 66527500755045) (lf 3211529))) (node (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 120960574963908) (lf 1080995317645164718)) (node (node (lf 120407194820755) (lf 14228185172) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 17114783975)) (node (node (lf 1026919682362613892) (lf 11274879016) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 7121298999747529801888) (lf 15504023779) (lf 141304358756543)) (node (node (lf 132504104607913) (lf 15033172040) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 66528037642281) (lf 3277089)))) (node (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 101716973740181) (lf 16107044950) (lf 101716973740181) (lf 101716973740181)) (lf 7449731143) (lf 1630370142700273738)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297241) (lf 8120967253) (lf 141303419347177)) (node (node (lf 14832345237) (lf 12885426193) (lf 14832345237) (lf 14832345237)) (lf 106115691405495) (lf 9298167940976811278492) (lf 1040507)) (node (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (lf 1459212463857270853) (lf 1062977070778040516) (lf 141304358904033))) (node (node (node (lf 1417349) (lf 3342663) (lf 1417349) (lf 1417349)) (node (lf 11437512784544570728470) (lf 139653010145376) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 819738705199775878) (lf 1089553) (lf 819738705199775878) (lf 819738705199775878)) (lf 105016045559987) (lf 122610379350227) (lf 974931)) (node (node (lf 14966579355) (lf 16107044881) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 140202833862875) (lf 14020088513050138345532)) (node (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 126457193447558) (lf 135805324288167) (lf 9482770506746634698944))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 9076653869361651826838) (lf 14295916691) (lf 7449927759)) (node (node (lf 828750302635278484) (lf 16644087928) (lf 828750302635278484) (lf 828750302635278484)) (lf 1423172670715232284) (lf 9224371956382669815962) (lf 8121147495)) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (lf 106115691323553) (lf 141302345490641) (lf 14093884496544902529118)) (node (node (lf 1369129474381381648) (lf 12885606464) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 120410416439491) (lf 62129454243913) (lf 3293453))) (node (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 990909030104334484) (lf 1974385)) (node (node (lf 981871590655615122) (lf 15301927012) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 123709890977949) (lf 2039929)) (node (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933327044768) (lf 1876069) (lf 140204310388927)) (node (node (lf 8855301943827497287824) (lf 16643981384) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480331) (lf 132506789404901) (lf 3457321)))) (node (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 7584194637)) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973658265) (lf 8120868889) (lf 141303419347121)) (node (node (lf 4228128799) (lf 14227767313) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 53332690034775) (lf 16980599003)) (node (node (lf 101716705222821) (lf 139650057355316) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 1062977070777794724) (lf 141304224751841))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (node (lf 105015777091735) (lf 138553766936676) (lf 105015777091735) (lf 105015777091735)) (lf 132506252353743) (lf 1080994217999302828)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 105015911276699) (lf 121510733439131) (lf 2023651)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588483047582) (lf 140202699612367) (lf 139105067180221)) (node (node (lf 15906218149) (lf 14228602964) (lf 15906218149) (lf 15906218149)) (lf 5436416071) (lf 9076870068535266394310) (lf 3350935))) (node (node (node (lf 139273) (lf 3408231) (lf 139273) (lf 139273)) (lf 31339772813353) (lf 1744981) (lf 132507192058063)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 68725718605909) (lf 8523800663)) (node (node (lf 8264866511433774596240) (lf 131951596797976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557171361) (lf 123709890896033) (lf 115457101795695841518534718)) (node (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (lf 119860593516738) (lf 57731273269289) (lf 3244303))) (node (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023593) (lf 52232641470487) (lf 111225344864161882050265136)) (node (node (lf 6241394717) (lf 16912539772) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401697948) (lf 139103053766861) (lf 136905775456441)) (node (node (lf 1035927981128999046) (lf 136350717116456) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14161584323) (lf 195720049893444) (lf 9445881521099734106302)) (node (node (lf 12550856883) (lf 119860995244116) (lf 12550856883) (lf 12550856883)) (lf 14832738501) (lf 132506789404841) (lf 3309873))))) (node (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 1387141674337476628) (lf 136353669906516) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5436465227) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974297) (lf 6510272585) (lf 141303419363565)) (node (node (lf 10537361557) (lf 11275477032) (lf 10537361557) (lf 10537361557)) (lf 35738356211743) (lf 139103322218701) (lf 136905708339384)) (node (node (lf 1333122667527872520) (lf 105565196386356) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 14161633475) (lf 130307497681093) (lf 141304359002361))) (node (node (node (lf 237585) (lf 3440961) (lf 237585) (lf 237585)) (node (lf 846776247694688404) (lf 138553095848026) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 68727060930637)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184537) (lf 1794139) (lf 9445818464107210014928)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 69825364451415) (lf 1144052860663316666)) (node (node (lf 128104984289417) (lf 12214517814) (lf 128104984289417) (lf 128104984289417)) (lf 1026937276964839556) (lf 13208400242012188368966) (lf 141303956250849))) (node (node (node (lf 148439304486928) (lf 3391835) (lf 148439304486928) (lf 148439304486928)) (node (lf 105015642742935) (lf 139653412798566) (lf 105015642742935) (lf 105015642742935)) (lf 1080987069898653840) (lf 7584211047)) (node (node (lf 88520954929301) (lf 14228168788) (lf 88520954929301) (lf 88520954929301)) (lf 1126003273486450842) (lf 122610245001371) (lf 2056371)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779568160) (lf 1843297) (lf 1153060609606910172)) (node (node (lf 16040468655) (lf 15436562534) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 9076870067985174806694) (lf 3547567))) (node (node (node (lf 1319057) (lf 3359083) (lf 1319057) (lf 1319057)) (lf 66524816023607) (lf 12544200348022960848916) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 1523847) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021037) (lf 68725987057693) (lf 17114800375)) (node (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (lf 106115288670369) (lf 9445746397716005126304) (lf 141304358953151)) (node (node (lf 106114751766697) (lf 14227767368) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 66527500738601) (lf 3277077)))) (node (node (node (node (lf 1220741) (lf 3473719) (lf 1220741) (lf 1220741)) (node (lf 169328817643540) (lf 15033172054) (lf 169328817643540) (lf 169328817643540)) (lf 5302214727) (lf 1117024664621465768)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184567) (lf 5839069209) (lf 132507192074449)) (node (node (lf 12684894365) (lf 12215001142) (lf 12684894365) (lf 12684894365)) (lf 1432179870104207390) (lf 9298167940976811344076) (lf 8523849851)) (node (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 130307766132901) (lf 141304358969585))) (node (node (node (lf 1417361) (lf 3178821) (lf 1417361) (lf 1417361)) (node (lf 1396180759832100919) (lf 131956428636256) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 1712209) (lf 132507057823917)) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (lf 9150418326558640242840) (lf 52232909905995) (lf 9445818464106941382832)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 69825364418591) (lf 1711436586065690716)) (node (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1468220762757857351) (lf 135805726957799) (lf 9482770506747171700960))) (node (node (node (lf 1302663) (lf 3342687) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6107619411) (lf 62129856897103)) (node (node (lf 101715631349909) (lf 15301910628) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311925) (lf 9224371956933029675162) (lf 1126035161941164210)) (node (node (lf 123705863954585) (lf 10201137176) (lf 123705863954585) (lf 123705863954585)) (lf 106115691389105) (lf 123710025212113) (lf 1153060608667254972)) (node (node (lf 1071961176731410598) (lf 17047175294) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 113813212455107) (lf 57731273498697) (lf 3178765))) (node (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 35737953542185) (lf 990909030104334484) (lf 1144046262788145326)) (node (node (lf 120409073901723) (lf 1106006) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 123709890978005) (lf 17114783927)) (node (node (lf 1026919682631049348) (lf 116559507521576) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9445602264933595545776) (lf 15369789635) (lf 140204578824415)) (node (node (lf 7084346957107568115856) (lf 15301640264) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432139) (lf 62129453998121) (lf 3375401)))) (node (node (node (node (lf 1237127) (lf 3309885) (lf 1237127) (lf 1237127)) (node (lf 103915996995733) (lf 16643981398) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 1941613)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703145) (lf 6510256153) (lf 132507057856721)) (node (node (lf 14832607389) (lf 12886089792) (lf 14832607389) (lf 14832607389)) (lf 106115691405487) (lf 9298154428528259072156) (lf 8523833435)) (node (node (lf 101716705222823) (lf 131953475846196) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289283) (lf 1062977070778040484) (lf 141304358904001))) (node (node (node (lf 1679493) (lf 3424585) (lf 1679493) (lf 1679493)) (node (lf 1396180759832092694) (lf 126459138850916) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 819742003801809030) (lf 1187973) (lf 819742003801809030) (lf 819742003801809030)) (lf 105016045559963) (lf 122610379350219) (lf 1007699)) (node (node (lf 12819095703) (lf 16107315312) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 123710025195679) (lf 1711436585126035516)) (node (node (lf 12685025453) (lf 139650191573046) (lf 12685025453) (lf 12685025453)) (lf 126457663250566) (lf 128108608413863) (lf 9482770504547611443392))) (node (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (lf 9076653868811560468630) (lf 14698569923) (lf 8523735119)) (node (node (lf 828746454143238280) (lf 16912523388) (lf 828746454143238280) (lf 828746454143238280)) (lf 1423205656265465884) (lf 1810525) (lf 8121147479)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744817) (lf 123710025113761) (lf 14093884496544902529086)) (node (node (lf 1369155862660448272) (lf 119859653066816) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 113263389532354) (lf 62129454243881) (lf 3326221))) (node (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (lf 66524279119913) (lf 120960574849172) (lf 62129856946225)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 121510733455565) (lf 1693419988264484920)) (node (node (lf 127005875364007) (lf 125355600674856) (lf 127005875364007) (lf 127005875364007)) (lf 9445602263833815416992) (lf 1603340847951945796) (lf 140204310257855)) (node (node (lf 12282405043) (lf 16912449608) (lf 12282405043) (lf 12282405043)) (lf 14027432133) (lf 136904835916005) (lf 3522857)))) (node (node (node (node (lf 1188972293469110281) (lf 3309887) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 8389501029)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614280873) (lf 8120967241) (lf 132507057660081)) (node (node (lf 6375612447) (lf 14228267092) (lf 6375612447) (lf 6375612447)) (lf 106115691372703) (lf 69825498701915) (lf 16980598971)) (node (node (lf 128104984289445) (lf 12483739702) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 1892455) (lf 141304224751809))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 135802505339063) (lf 139653278580836) (lf 135802505339063) (lf 135802505339063)) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 13745439023113) (lf 12214902838) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844221082) (lf 121510733373595) (lf 2023635)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 9371806279240076607646) (lf 140202699612319) (lf 141304224653533)) (node (node (lf 15906349229) (lf 1523798) (lf 15906349229) (lf 15906349229)) (lf 5436416069) (lf 9076870068535266394278) (lf 3416479))) (node (node (node (lf 270353) (lf 3424615) (lf 270353) (lf 270353)) (lf 31339772813337) (lf 5704933397) (lf 132507192058031)) (node (node (lf 87421711769747) (lf 10201653272) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472891) (lf 68725718605901) (lf 8523800631)) (node (node (lf 8265006124671624773776) (lf 136349643374616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197728441) (lf 141302345474209) (lf 141304358985951)) (node (node (lf 132503030849709) (lf 131954281152576) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 66528037642341) (lf 3260687))) (node (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 6510272597) (lf 13577312605488510795824)) (node (node (lf 4093878293) (lf 17046757502) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401632412) (lf 139103053766813) (lf 141303956185273)) (node (node (lf 1035927981531652230) (lf 138549740404776) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15235326147) (lf 195720318328900) (lf 9445881521099733975230)) (node (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (lf 15906480325) (lf 136904835915945) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p2477805 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b762cc859707fe18bc01f4ad98b32165c1ff839e94e310a45384acf8cce10a402d4ac18cba016a55ec6e90d9d2ab63698756953b187c30a4a978c3e2a3c30a8a7f913629d6454886694e3073402d47638dce1e3c3bd47418e1a1c643888a1d146629c43a08a970e1a1d0453a82c68e831d043b18a710e2a28d43888a330e322874386892b11e6233417482e7007e29fc26784d10d7e0f44567878494ff1c4451982e912562334173803f0e821d8c5388715146a1c6450e870d11e60adc07887850d7e132c1e9800a94eb1d045388719143a1c345708a7e8e831c6450e874101d21c5451a88f312562af4196876314e21c44519870d119a2a74173803f14ea1df43a386e70c6218d45188a2f155a28aa53ac71114662a74172899105961c5451a8a0f0f1a1e1c3c489d9146228bc53a888d0f7e20041398208957f15bc0054a9d8e3228743a08a710e2228cc3868a97952e1d323a0c8f30e3228744668ab50e2228cc38a8a35119a24ac3868719143a29c43b188f3157a0cb454e84d30e821d3417482e7007e0f4c55882c88e831c445198715146a1c3438c8a1d11e624ac55e832d0e820b1255cc64714592a7655f877d0e8e0ba417386bf007e0fd4269476394e21c5451a871114661c6450e870d125623343b187690e960ba4173803f0e8e0fd454e86cd0576134a54ec715146a23cc4958719143a1d8c55e8667145a198c517871114661c3453887690ef21d2c17488cd05ce00fc3a386351456172c1ff861705ca264416f89d90596283c0e5853f0ee6191416480f1098a2a745188add1356096c56c87c915822ae256cc7ff041601fc23a8ad913fd2b9e12d85cb0d66074c2d18ae5830a2b7e42d88a90fdd2b7612b824f052a02ca54ec715146a1d8c3868719143a23cc4958abd0e2228cc53887690e960ba446682e7007e1d1c31a8a2b0cc62ab4517476394e21c5451a871114661c6450e870d125623cc3b1876b159e109426882b70e951d8e5388719143a1c3447988cd0ec6109455a84ca8ec729c438a8a350e2228cc38c8a1d0e1a24ac4668add153a0ba401f8ae115be1afc3b184cb15c70fd43a34ae18d9a0aec2674adf8e2a28d43888a330e1a1dfc3c689d90f0e28c454e8789145e0b243888a3305ca264413982cb0e2a28d438c8a1d125623cc077805b0cce28b45548a7c953b1c3454e4add8e2228cc38682e7153b0b0453fca710e2228cc38c8a1d0e1a1b343a68a97099d29c638a8a350e2228cc38c8a1d0e1a24ac47988cd09fa13fc01f82e714e21b0454e8acf15ba1dfc53f878495bb12ec1624acf865e0cb402d4a7f8e3228743888a330e2a28d446684fd125613fc01f82e70e1a1dac16286450e3228743888a330e2a28d43c38a3114fe222c3e4885b0f1228bc54e88f312561acc077805b0cce28b42e985a2953b29c410088f3119a002c36686c10e3228743888a3309f21c5451a870d0a7a0f5426a82bd153a1dfa538c71114661c6450e84fd1256233427f803f05ce1c341608acf0e2228cc38c8a1d09fa24ac46684ff007e0b9c27c8715146a1c34479831b065e0cac19689d900b626ac55e82c7097a03c453886e714a929c647988cd14e2002a543c6610f121dea538c3050e2228cc38c8a1d09fa24ac46684ff007e1c5451a870d0d6629c43bd86450cca19845168a87145d2b6e4298ad7913e2232543c70d0e9218dc0de8a2b0b962b5c12c825b150d2b664288a8d0aed2b5e3598ad5845e168c569c80f15a321e44304a718ed61e1c3c48a31145e1b3c5388267070a15bc2b886f7085a28ac516888f085e186432387c110ea19e2567c71114661c6450e84fd1256233427f803f05ce1c34566c4bf058d2b2e03f820c9593045c1614ac781e2133a562c8930aee215e3e18856958702941184ac1875627b255fc2c30d821df255ec53f0a7a016a55dc59b0b2a18140b44ab98d66216c2d08ab78b921c0255ac45908ae002a559c4fd007d2ac6100800a955f1f6c3ddc02b0f761f42556c2cb0d661c4451982df05ca27644c88273155229e2555c6470b452aa64468aa78f7e20041044aa5845e222c551c8a910112a864458a9f8f92216c2d14a978e2a28d454b874b153b1e1c52a4a9b8f0e1df254bc715146a03a407884510e961e343c4878713b228bc5188a0f14ea22343df8853125623cc466800b152e00fc54cc39708d92a5e30b86371456177c2bc4a9590b61682549c1f905b20b0a548c625151f0b3c3984a8d872227b2545c6e10b412a261ea838a950f08844c84a858fb6011a541c72f15031f044504a7f8f161e2451787870f1a276453a8a0e94fb174c36a86f694f705d42e14a798bbe1bda53bc08f08e529d647988cd14ea29542298455001529d653a825904ce09fc13989ab12ae26440fb8a55012a11c43a1822294eb29d42f589ec94eb1b5c37b4a73812a11ca538c5d30bbe28b42b68a2a94df26542e9899694c3298452f4a6784e62682530ca6114ce0594536c9a114d709f44b34a699406174c5024a6794c209ac133816512d529965328a0f093e27a2532c489091a27b2531c9a3091a269a530c2590442297e52e89a104e6260a52ec26104ce261a52dca5b1476290c2e58a4894b7296c51b85d31471296e2e685df1481296650884891455295652a8a5794ae27ec24489fe94af12542418a0e94ab281c50b847f1461) (ReplayFast.packedGroup 6 0x1efc44e8cd38e221cba668c6070e01333e246891a999b1c443994ccb83fa0b22664cc63009a012427c85030a81331e2d28cc590ba330e3df887f0d713306631804d0092150c2778544950729e43128a82997f0b3c6524cbd95e6226a65dc8ad19731f044068232996f1ccc65ac8a5100e0822659c6791963229c657c8a910e132b63978cab990e226a654c1f90585329e04a80da994b2ebc3994ca3975e1d52644cc890ded328630d872e993f191c2d04c9d860a08ba64dc1fd0581323603f8c8c99330c1433d86450ef9325e0478226992b07e41604c9384fa2a8655086f699232ffc37b4c8f81ea0b22646c38d08e5322e428857890c331c436747c390c21f0c407822e9913222c643c7c9114e315e38a8c56990b185c2bb4c838b92168a58fc6b90b462c7c43f4c8186122ea463fc22f18fb22b463dc891101931e62d18c77915a31d6448885e98e708245878af098e300242b94c6f91ba22dc2b8800a98db318449d4c6b85961cca634c01d174d319e4918c6588fe24aa631c91f18bf317c4914c618906248a5bbc6eb16ed317e240891a98bb074c33d4c5b8e2a01ac0348031005e1e6c3aa86410c8a1aaa62cc06900ca0a4c5f64c578c921d5262ac6450ea9314e22c80f298a32e242bc4c4f8af2313643e885098970a4c1294c4985961d32623c29f0e0530de2e485fb186e24ca622c71d188713cc3a54c4187ae135261fc71b0f121d2261ec71b0e8d30ee26b87110e6930e62b986ce905722c41a387c78f8e20aa61bc3ab186b194c2d04c338a421d52618c7230ef92a065408854985f0a240fb8220985b10dc33c4c2b886e1a0a614c7110c3e1cc2613c5fb0f361c0a612c2cb0441308e38f82c0984318642ef8576955f2abc0234c1f814a08ca60ec3ab086e19e44388c1b91522a563708a9498331c5432983091559305e43080a50f86203c1194c158ca6168a609c6450b451f3e3e7802a9823146c3ae4c0f81060832606c9430c9224da605c8a118131f04401820a980f186c541ca83111d30161c8857698070b3c1054c01860a0b025ffc88d10a71efc429857897fb187c2bc4bfb911621f63e4887d0d712fe618d891297ef0b3c3994bf58aee2a0c42a4839912e20e217ec37b07e20e9217dc2fd00720bea5f9c451099d2cd63d18bf1162a18c459a4bf18e961d242868b8c841f0834107825905960dda5c7c43f171d2fbe1458bed82ea06c258ac2f316292fae1fd83f70b292fa6145824e97cb2f945f3c5070c6a1d1a5f2cb3d0e8e1d242848b1497c7100401f85090c812f861fe839e97bf0ff41d24bcd979a2f7c4b685e313dd2f7e2f785e112ed2f7650885cb14252f4e4fc85e9147d2f365e68a38979f2f3c31a863717a52f6e2e48011002623142ee85e917b323444678bd78ada16625eacbcf0c6618c45e9cab3007e2f46179874a979f1d1c3a482f115652f364f985e912f52f2e5e489f10bd225e25e4c5cf0ba225b2559c4ff1565219e39a889b0f92219c43e8615095e1ae25e3c3210e361dfa5e2c2ef04452b0632f8ac096db04442008b6c978707b41b74bc18e2e2ea25dfc1c70d4d2ef60f381b2977706ec01f4bb986121d5a5dbc2a10e092ed6150870297671f24453875c97631cbc5d7cb0911352eb63e4885b0b492eae2908ba98dbe0c243ac4adf95be06225d3c1d303192e9657988509747011c187881d8fbe21bc40e4ba182ca180c2cb4b9f875616825cec08f01e201f258dc29716352e6e0f0836c909f07e416c82208fc7213c3dec0470f7a1f8a5ccc6db0cb21d525cbc2890e0d2e5607882c8972718b401f4b9185de1d2a3fbc7c70fed1fce44887f297132c24428421184222e243994b8f8c5a1ac25c6c63116d92e2e377832116392e265408802970f19342d04b85875616925a8c31516a12e0e0ba85be9703148436e875896ff2dbc3f84b7d8cca1dea5bdc1c900b52de62fd870096ef0a243824b7590022092409c81305ad2dce14d87049003227c4004b7196121d5a5b7c89f10a52db6319803e96d72a8c3f74b698ca616a25b3c8091152208a5b2c7c1111d2d8e28d8b5696c31d6420b875696bf07f416f82c296bb15bc229839b079e0e2a5adcb0b0eb12d66328875496af1f24453875896ab07b41ba4b5385ca0b0a5a8c1fd04a12d3e56885a4969b19845a5c43d0d592d2656885a2968f11b43628746968b0e7401f4b438dd607dc1448250968320140c487f58f861fd259fc6b90ffe22a443e4b3d8c6e00fa59dc5ff16730a943814b378cb61df259ac50b0e8d2cce3998b31911a2cbe44f889c965b1eac3804b2b96121ffa594c29b0e052c9e55187fe964b1c8c18d8a9296471c742674b2190a6168c58fc7bf10b92c760fb828304a12c1658287f4963707b41bb4b198c8a16fa58bc45109de133a403c7c7100d2c56178803e9087227c400820c8f8b1f144214b138f3e1c12420c89f10812c4614f8706961f215c4024b0d8eae2c2e4458b099152229a583c88f112221d2582c87911252c0e147870296030a0c1294aff8f1a1d1a57ec5f70e012bee14d87a90e052b5e56b880095f307dc375828904a52bde3d3870095eb097410685a50ffe2bce454885a95e30e442be4aef8dce1e443824aed85d600fa575c719089a1ae2571c3f315c52ba645388ad0f921f043ff8823101a082c1a380bd046120be41c8897105d)) (q (ReplayFast.packedGroup 6 0x24dc326892309ae0eac2ea8a951152226c55f48dd80d6019c2b445b192462fe42d885f70bf624bc49b891b11ba13cc55ac4871255237630c84d7127e1c4469945b18dd2248c5fc802d0062135c69a893f0e221c042d887a70f5224ac28c891708a22374455889f113a2fdc4858ce10916240a46ec7a712561e3c4a185210dba1ea448b86e91756316c487856d1226229e39281fd0d9d16c669a892317f2135c453891f09de16c4495893f126e186c38889430dba148465648a78dd234d449f89370c3600c4388892317f200b445b88dd09ae117428c872f0f221eac64188a31136250c48b88791152192443b88a70eae0c24487891318b21c940fe890703a619ec2f1892f0ada2ad269ac92317f213cc27c892b08fe247a699c5e119fd21564488854956b2ad4367482d87020f5a3f5c8910fd52046408882d1162344a698c7930e0934be1848d249a5b1ea45bc4d2b8f522dca694c7571a4f1efc4554d2597ee096c68e4d238ba215f2690ccbd0e5d20de44888369a3f07f418a82c09a3b228463d82309a37023c1114d19905a204268bc653128534562ef8cee9a271924688c7150ead343e16f82c09a1b01e40794d0b916e23740054d098ada31b60fb86ce97f320240358067005a00c45fc891f0a22145c6768c6c9a0f1e2432d86ed19f1341658587549a07080c3674ce58ca61d525bcc6e916f12fe65fc850319c9340663b875497f32fe4493880900d6019c016803109ae14542b48ccf1276248c641893f0e2624bc3d38791126e250c3128527195933fe3978cfd914233ee44888550af133de446889f113a330630f872e99572cc437b4c07803a06225fcc80900d6019c016803117f214542b48923180e320e36b86dd12761e444a14c07901201ac033802d00622fe428a8569180e250c2d8c5b11225301e4938923101201ac033802d00622fe428a85690a4e333c49d87a7126e32ac404806b00ce00b40188bf90a2a15a4667893b0f4e24dc603893e98c72c2c37b4bf992362fe449d8c631256140c24c891e98c7127c49d4c618c9232cc62b4bf997f2249c404806b00ce330449b871918c631842e485f70c0a246c49989070c8e33b4495843719ee33e44a186db190533e638d877a990717dc49989430a3e1d54456889110be320a67bc7870f3e250c48b86db0a3e1d540e98cf5915e1a04679c87910ed33b63ce856898c3318c630870099cb24ac48d84871245318e6608937124e1b4437386e9128624cc49186490a4e315c456889110be246c2ea8b9e98c3248c3ce892b090e246a5fccc6317f224ec025804d0cde19b4376878715f92fe6630850317f13306315806b00d21e6c30086b098c718ac035806918c617d4358879b0f423302631c62b101201ac03480670096013433987890ad21ac4495860118c521fe2b681650bf216623eec7dd008d1e0e44f887f15d51e063c086bb0f0532862fa8594978f1e345e345b1806200b42d88ced0a291efe3df889d157d16c62d8879109de318449d4c0789ae2afe3888ca08f831c4460345b1927e16c4195890f0636245c3b387231012135c46e8031005a22dc28c8451157e1b3c55881f9057a242c26a82cf04b60dec388873311421f04401820b199301fc2394abf925616c43b5872310122afc3b18c62957f00b40188519125624fc49b84511012135c0268031157e31be00480f118812afe46e88b718de24cc6648abf125d3326323861b0e22172c397889d0f7e21cc33c8437123516c63918809006200b467285b10f0e1e3c37387930f2224fc49b8785122e145428c8cf30d9633241614cf38c36114426b86cf03fa07e4487890b04b60b3c65a87368b6324ec2d8879517f32fe449545b199ca1c8c2d88cf18d820b02677c6190af116c667287230b620b02664c4bd01e2332436745b19276339410085b119de13bc630cc61123d33be3918049005a33c22d8c93b04021c8c404878519ca0124016892b0b6233bc678c0f5058933be27c8495123d16c63918031005a146428a893f03f2242c0fe890f04c21b6446e88b715621b34365893709ae01340258031005e19b431f8711058a2a0c25f892f073616542d8838a99cb1c8c40484d7009a012c46e8031005e00b445b8743127e339436086cb0d9a07f455881f905761e14487890b06061e5c3c98799126e24ec28a86d904c213541bd866d0c7e1c44541892f0b3616542fc816899cb3394676c79119d7333c49d4ce58e861c8c4048031005a146428a845119821e3c37387850d9e2e54664c04d009631bc3364cc19256318e49d8bf9893e246a404cc631246333c49d880919c2240c5fc8551091624aa404cce5121e20246608cc9005e00b4181891319d307f41958ce78e460b02672c809122e318c667893b199224fc49184d717f21544495848b1206338448582cf04b6338e65a8ccc99c3019c03282a1194d337e25d82c699bb186c33d4bad975a226a5fcc4d718c6248c664893f199e24ec66086e71012245c382825917f2240c5db890b059e246c243892b09de249c3898cb699b71f04401820897f3248c247891a901333045fc89231982333c49d8cdb121e1b943c9806900ce0dd41b98259054e240c0528cdd0f93226c3e48809046533761658cc9127e135c6664cdb8f2601a40338321051e0dd2667cccf124533660fc82c899af1c445fb4cd5911a) (ReplayFast.packedGroup 6 0x28040f682a50f5236e41b786bd05ba0b6c01f863b17d61ac2436c87910d9393628d85629c87390c5034e4b8a4227ea720c1630365376642d85c9123e231c6ec89e71c96280c7208a070bd617945028a0103da1aa431d82dd06e6055c52a4e418b920a947204e4b90b6172448f88c70baa17642e78a05140e28040f686a9054a18ec16e836e9c8f1aec59c4e418dd21c2241cc8390799376642d8dd9140e279c711c5eb140a1eb47114e1b84b2098470d48039122200a71bc52713f921a644f88689bb3216c3d48a0513ce17547208a029b87216c3228dd91b8607b45028e471c6d392608283709c8f19146ed8e0e9b873764322885b0b92247c4638dc305ba0b6c01f8e1d140a279c2ea85eb1406281c722c6e9167538de5038a691c1e38c63768c309bb71b9c6184dc39bb2370c1b747db8e1e38d432b80470fb622643e88e371c6137666ec8dda9c870a8c25189509bb337647074e4190b617241528dde9c7f04d41614e3d889e27ea71dc43f0acd2db63a48b6d0e952aa655486f69c73127c5034e378c4600aa71ac4e71c670b4c3994e318e621cbc16984e5005538be18685250eb1020604082d3041538b615184a512a1216e42d8dc49c5712344fd4e2990be31923eac02b109a1f52713cb650ded389636682c29c47127c4ff4e218e22387e30d87309c1b136c4fe485b9c1a216c152870a9c3b1aa41fd86ae9c37373c4c54e1983aa19ea6e6c437196630ca42dc8c7123e0a947068e19141206644d289fb0dca279c30285ff0c0e28045018a050756386c5058b8710ba216c44f88a9113a21c46e64e1b8756231c48f8e191412189437287230dce1df43228d490b42216c4548871077e19e2706c199134a27ec37289e70f261ea43cf87ab1416281450489ff086e383461988af10f221dc6bd4ab19562002c161807b0d9d386638f82df0e921d2c1b7837103721004088803e9b47368c33c4e178e4a27f428f84db1c2b349c62b4e138cf2384667d88749c1f19245054e0d8f261ea45058e0b8c9228126e1c2a50546370c5034e0982ae0dca703c70f0e61381635d82c09c07280c700c653141537fe01587d111321fec0ea4dfd80fe082a6fdc6170c4a28246fcc2df0e9137de0378107013937d616582c09be7307c4a84df1996219ea6f7c7131bdb136c3974deb901608ca6f4c2091bcf2c9c1194de5814a25426f1c52118ad378662b8baf0e61377e37487069bbb0b2c44f889d0e61376e50287a91b8137663c9879914a9375e2ac836c903b1b8c2d143118c9e011c40e83109bab0fd431f4dd38c4a15e26e8c2cb1b3d373e0b2884e9b9b193438786250cf61cc40e882cb06dd372e16f8c229b9304a4082815c9b8f0544077813c833306643758dc59b5a281a6e1c9fb092225426e0c7ad14a936fe429885c9b7b1c941644dbb8c0e1c226dcc6050e0536de38786250e6106660fe8dad0332281a6dac6251b4936ce65785a29b6319e4657ccaf10b536be3268d0118c90666145824f13f636bc4a889e7090e27fc3d581590e1206641ba4daf891e279a6d6c9fb091a279a6d5c653140536a609882c89b4f113c4fe4da58cf6368e3988b93965e21ca31dc62f172518e631c803d0c75218603d88609b4309cc13089d3062a26926cfc7110e6120ce44b883298cb1b6c6324d9d997a168a6cdc175049d3666448885f0b45365e6288c569b2b178c62e4d939b261b7c3728a1a9b27269c36e89b69b23267c37289be9b1f1b5c36c89a69b1b291c36e8a129b1700ec01c863c8673114427c874b17e60cde26581bf02122b8c01f42558672015419b424d84aa1b041264b838de22e0a6c4c30d0a5e1d626c3c3b3083610a43554d85865229c26c1c50d0a1600fa6c0c5070a1200fa6bfc03b007a0be26bec4370c8e17546bdc61b0cf1345e36a85cd1a2e1bda6bcc2250442044c04d4d77863e02bc1284d758e421c944e74d7394521c8c4e04ad995b235c600985989adf0fec2204d6d8c0e311a6b5c6e315a91f0e37187c30b412dee00c8b7a9ad3198c6b3c32d0ef93596007801308e5358e300859c9ac30ccc3bf4d5f836e0be2575c39115d615dc42b88829abb35442bc4d5b91f6016a6acc6e7142d355e0048d029aab133c268838707ad23de47b88d10015354e5bf81889aa32c3c1044d4f875635362e78d489a970dec1eb4d498b42351e5d285769a8b003c0898b8c9a83003c00984749a7b13cc27c8a549a2f2d3c4494c658c9a168a3ecc8970fb2011a2d8c32b04ad00be3c386e719f100b65fc802d09f2247c49184f318c900b669e893717f216c4491880909ae00bc300802d128630de373878f0e0100b669e893709ae20245fc89230b6200b4277892b005e1804499893f00d601a4025804d0ea230dc33986aa986f1c3c37086170ca62ec4619402f923624fc49986e100d601a4025802f009a00c44978d170e1a1c844a186410ce6187c3558d21186d345e4978d411266246c1d586e11a2e168442e889f113a33063888cc098671c3c6194d438e1e1cba6a0c9330b9e246a68bc9330c8a1d8c68b4d3d8b6224cc3238d3c9a7f074c3414d3d927e135c69b85b11266248c48d83ab151634ee49985d5123534e62e585769a6f1efc42e4bad8baa2eb455f4d358baa316e1d58a958dc2327a016c93f101201ac033802d006214642b487910f4e246c2d889331286))) (q (q (ReplayFast.packedGroup 6 0x22de38f8b5291670c545af405b916e016a410c8b5104100560068014804b00340124023801a008a010c05d0041007e02e801e80b722cc02d4007800e016a002c00500b5002e47c800a91cb23bc00548e391da002a470c8e90015237e472800a91b723f400548a991e6002a44fc8fb0015225e47f800a912323ac005488991c6002a443c8df0015221647a800a91072384005486f91ce002a426c8f10015208646d800a80a30144005404f809e002a00dc01b0015006600c800a802b0054005405380a6002a00bc017001500ae410802a808f213402347d790de1f5a3e9c86f0fa51fa644487e89033225c40c47e191221f82423c89f108d211645488448d73221c35c4881910a1ae23f0c8810d711f7e44186b8808f1f8402347d78fbe011a015c7d700551f4e3e9802a9ca7100401f4e438dc608ba433c71110cd2bd63718af495d3097c57443118c9a0c426e6c6dd1b9931ce2f48c729a6718946994c818dbe32025b6c06716d9361e00d8d8690c301e44304c6f88b231ba5eac7a317a92a5e3888a969c5f1b7c7174d898dbe3622619c6dd186538e636986f69b0b006c6c24b398c0a2ce2621c6f11885366e3788d9a9aef0a346bb4b5383f22d4a684c6f11a1138b62e8857896bf1c7c5af4acf80362b3a0ecc06103b1075e03081d68293017c0a441d580c2075221cc06308712a1e38d8a8695c31b1c5704e1b8e1e2a3a70bc70f15592a763888a9c9c1f1e7c44e4df78536213a6e7c2971b9d35be0358d6e97c3004c5f04bc78dde2f1a62cc5ff18b12f7e0098bde888b01ac22243b380360eca1dac01b07690ede00d83b68747004c1d14025802a0092223c06b088d11060358440888701ac2214099801e026204dc00f01350276007809c83e301a40f841ef80d207ba0fac06903e9056e033815a80470054011415d80ce0572538c01b14e102ce00b80b2816f005c05b40b5802e02d20bcc01902f102e600b80b8873f004c1cf409f801e027a0f9c06903e5057e033815e82fb00640be417f803205fa0bdc01902f50e9600983a48743004c1d043a780260e9a0b7c01102dd05ae008816a82db00440b64169802205a26e4c0671b9137160078df69a970fc46a54d739aea35ca17ec01305f9310e0fe8d9a970f051c13883469677045c28c8ac1807a0c0a0ccc1991b8921de4568c5683330a940cc885f8f521f46303870a83331f4435d81990636282c43b89ff0f56217c3878717141227f416f8c4290bf1f443748a0303320c6c5058a050c9a27ec18a89a50dbe0c143ab88ad1122217c4f385d507562e1a447c6050e1521de4fd880d890e279a3e8c19911da247c18b831900b621dc44787d103da2b042fe86af087a279c4ff8b3b1c711f465028199062a269418d8a0b0dbe0c143e8825905462544324880d112222b47074dc38c92383a6d5c1590ad51f466d58a07140a21dc0cc8315134a0c6c50586df123e0c1446387d1141219246e1898b04c231fc707c3051a21370e16f871f1b9e1d243a5884f1b1610040b0803e8fa3281c0cc8315134a0c6c50583050682383c3e88a011c3621e26d5c88f10ee1c262ff87089b4332c43ab488f911e280c43b8199062a269418d8a0b0dbe0c146e189ff1c86281c6d08e2d054625446d58e17101b203411880a513f538b66d088ed123e066418b831900b607b418a89a50636282c36f83051ca6194c716891f118e17242e68dd90c7628026d0c199062a26946d0826d1316254416c81591635394e16e815706ed390e1528dba9b87370c1528e429c9f1c7c16f8b6d06ed370e7278dc29ca3054c1bb4e4f911e21dc6dd4dfb885610743574dd98d52107c358488f940628147288a0714d2066418d8a0b0c9a21dc18a89a50dbe0c144478a090e3e393c5008dfb19f63762727c1990636282c18a89a5060a386c727488f83320c6c505864d062a2694182870f155a22b4448885f111e29f442d8e1b1401394643b8e19854a1c12632c3b90cf1227638f8df890ef21dc3d68c6514a921de0cc8c65140e0c6c5058315134a0c1450288771c36192443cc6df045e31f46884877940a06646328a070636282c1828341140238644ff87a514121f46312870f0bbe060448e8649155a22ac457889f10f2227443b872f0fa20f9c33c4e1998ca370a707c1990636383a6e1c54714a931960cc83530ff6319244cc6490cf11fee2ff87068fa318943978731020600ac3e888990ff63862632c199062a269418d8a0b060a31945038dc31402386c6e08e4f94061b7c5028a690c9a38b637b8e299c2e223a6e1cc651b82280c0cc831b141628143268c65140e0c544d286df060a370c70bc8911bb322b46884dc38b9a38a2632ca0303320d4c18a89a50636282c36f83050f521e7c5028a090c9a1c3c3ab88ad1122217c42d8a0115631814383485b8b9631920ccc85b0b9206644d288ed118e370c4f38e4f140637640e881ed140a17ac2f08a0714020a94374856d1b720d8c3cf87ab0f2628244ff8a0b086e1b7c70b89fb186622bc43c88770cfe185c2ca8597031e2ac41bc85c29c47015c3374dd993ce393c5018dd90dd238ac5034dd993ce39445038e2d1bb2279c7278a0310b6394450385eb140a247c4768ac11c460dd40a88a549c47279c42d8e511c46281a728c85b054a17243834e4f90b6172448f88c70baa17642e78a05140e) (ReplayFast.packedGroup 6 0x172c3128c508773193436d85cb0e1e18941dc8755115a22bc42a8cf318ca15da1dcc3ab12420ee42e586251c213ea63dd8fa88773193436d85cb0e1e189433c8435077215dc42888571612228c3ab872f0e623ea408187ba9f5732bc33d484f8532213a7d4c4131f4f049c5424fa582ea0a4c0d74fa3859e09c466d4fa18f523c7a5a2c47108e6045c5a24aed9d422bb27cfc58f0b22100a7cec5e70ded3e6e00380169f33056406d4f978a522e627cac5f11c713e4e007801308ed3e46252848f142d3e3e1c6846c9f1b08345878d229f170e746504f898a521d527c3c52714213e1643e87ff04193e0e21f856a9f0307ac3564ad795ae082a7bfc5df12ed2dc65b8889a9efb1eac2b04f7b8f563ae27bcc7ab1e313dde0db81f09eeb189433c4f73960a062a7b8c1590ac93dbe3ce850308ee15ac2b2841d1edb0fdc2214f6b889625ba7b4c37907413d9e22884ef08e11f8e2f18cee8a631f8c2984afd8dd22bf27b2c38108420eca7b1c5090e953d862b2856b083a110a7afcc75173d3d766108f5b9712315a59ec06300c21a0246ec63516791f2e3e588dc9013003c00988c70a0611da3e5c06700d620242b540218fb21f2c0104f598e3a2f3a41fc439005620fa7abc8ab18ad3d5630c85769ea71b142384f5182a20dca7a7c27704de27827a6c5ed0ded3d2e37485fb0e0d3d2613d814706913d1e2368f4586f60fc41d04f439e4e11d23ebc56d0c1d05263eb81489e8307543414f3f886e25b279ec39f0b353cee2288ea69e7301fc22484729e6f17242eb87071e6b1ba437589ae9e67035c06c810d02bd3cc62278cc28fdb1fb42654f2f88b207fc3674f2d8bea15b431585968c3b10d430e86789e5704d403e47ed826a134a3ebc7d70fd93ca60bb85c69e4f041c03780989e4b0fb43dd4f239216001400388889e43122450d4e0d89c63832425cbaf0eb113b627687d310953c7e3008b029e3b194c5214f1b8a42285a78cc28f1d813c5e1cd846c9bfb37f42384ef38e3a13e43a3874b08a23bcc19b4f158dd2171a789c9970c9a2652788c71d0e961d2431b8ab29e1f15b42cb47e98dd61fa2786c12504613c2e3248a2e9e13201442b8eea9e0f112c50d47dd90ae15e20c6c05d00c20632054c2310fba02a2782c64d13b93c0e467862b0c92234a780c64914713bfe32489de97a31c7427f8bd0970f020c5c38b7504153bf622587e09df704bc1b94ef9800e001400c4ef78ada17d42cb4ef385e62c5457183ff09a63bcc23a43378e3a1d2c3a38337099d3bd62118d4a86731c7427c874b0e8e06fc2288d4106723bc4089803f15c6134c779c06f1cfd3bc622884f908e13bbe0dd816888c7118c2be4eed8bee2f5a775c5e915e13ba64ed85f713b9318630c843718c1226621b88989dcf24c45574ee58be227ba771cb6f100215f4646820c9a0b341437b4ee18b3216540de81689dbf2fac22048f383a623ca765cedf086e3b2c4d84edf93a20a3c4d14edd8bee180476a843714813b6e2258eb29db33b644ff848113d93b6623f880c9daf1f1c4584ed58bee27c2769c2a70e152c0e3758b029da3194c6618ecf91561d52766c42907653b2e14789de9d9315b42fb86e90b793b1e229839b07153b162b685949d87106c2204ec18dd61c1275fc5fb0e053af637582950e09249e4938007000a213275dcd19045d3ae615387049d6f282c36e89fa9d6b28fc36e8a108fd30a5438147dd8fd21f72759ccc311553ac6571838b07fe0ff43a34eaf931e14744c64ead9d5a09f413989649d5b25ac13b89869d573aac135827713053aae4b2826112cd3aa638b89c09d4f3a9c7548a1d0a4e283a754c51f0a422832753ca35143614745144ea59462136c5124ea392d6178c4ef4ea1812e0bb41114e9f9d3e259c14089489d3f09b413589449d3b1aec35f846b06f6134a74dc61f13593a6609a80f49d2f28d426d8a289d2b28fc2f389809d2704bc0ae4e918c7600fc1ce859a9d1f109c211838a9d1b013c02985409d1725744ad8d7d129d3a2609c80b69d0f1b6c60a4e7d9cfa3a1630f8a3e9d0729345238e818c8e185273fc13501e539f62bb8a3e9cf7187c2bb4e7993722ea44cf4e778aee221273ac61b0c3e28e26b8c0111ae139ce52389b70dc61692338c42b0ce201542a14e718022003c1124e6f80a6013c2a14e6d8e1e273a735c139016531be72a8c6e9cd304e405c4e678ae216f2732c5e30bda28ea731c16b0451009603280249cc339844b382651289398613d82631291397e51584a312b139764aa80a51351395672a8a0f0922255a72dce590a2a11b272cc473022a11b272bc1fb08aa1b3a72ac4890946254a727c8a9091223826aec84d09b622a247dc1fb11f531be5188a170916257a5f2c991131a12244cc4bd58406005c00c824c96d300ec0794b5f803600642e34b53928e0a544c148ff8b9625e247ec9ad052a256247dc08f11f3089411181bb02d523d6137820891e7051c13d834a91e32d9c1a248ef9386136c4e048ed8f46393a475c5d11ab923a63d28be491cf1c9463748e58e3a2f52471c6db16d1002e469800a91c3232447248df918e238a46dc8c311c1235e45f88de9197235c46d48a9919a22a244fc8d5113d225e46c8896912323144484889917a2222443c8b9110d22164678884910722ec441486f918221ba426c8cb1099)) (q (ReplayFast.packedGroup 6 0x37e645f80030002416c38888cb1bf221ba831c00300021e34465871120b5418616c82c0a0bf2a0c35b50418006000426b84cb1ab92a0e00180010e42410235bc4490d6e35c40198013001e000c00088c90896113c46f884d08ea13e426a84d7119603cc54182c104c20b6445e505d8892000c00084d520834104426505b8b96416637190578c8e2c7a82ac1c703e103ee1a480fb0689414e3c58cf8a0a3034445c504f88962322826c17303c2073a825c5350efd41260b8831d0499411e23988dea08b000c00084d709c6350446f5043861208ba550c5cd15413cc638c8f30a083113c4704d71800600043668d71207f359446f503d85be230281dc70f17ed40e64498ad11d0d40de11788bea0570034008902aa06b179c6485033827604d416250318a722a1a7f5cfe91fd6057a6b8c003000235c4817c89f205b120c470502b83da06ca814c6630cc2016a813c7ab16e540862de85c30cbe05e2784cf090419407601a800d002206bc0d981c303e540560e986e31f56168a809c2a90e093fee2e4800300021eac3c887a711862364005870f0c4a3fde67e8a8e9feb0b3c6394d71800600044649013118e35c424288869ae300040018ff71112405480988c71ff6407446586c1001e003401b8ff5054e0a5446182cf1ae21c047ff800b204204fc0698e69017215a402b84429fff18047ff88cea0433fd400080031fee222480e88cb054e230c16782a911063fec0e9834b200b336c4134d718002000c7fb8889203a232c7fa82a711860b3c1548883052a22fc80a8ffb0d961e443d386ff11b2002c6b88309119e18948124ff5a02a0004007800d01b6035c0a78ff501713fee7fd82590002000c80e88cb202a1b04007800d200a22e457780db11b21c1438381590f4e230c005826f117618142ff88cf077223da802c0010006097c802501da0421b346a0901d119140962f181d319f6209c1a250238a4e2f02810c0030002224480a8503118e1204464501f8dca2b0a80ec8c70902231280dc0db01ae4066095815ea02f000c00085c90bee17ec4678c4d0015405646488cd1fe2404e3668d64a0233464119500f8d821c12806c0570cd9402e18d88c0a0131e4c46d500786361e4c3bf50059fea235a801c6250015400623f88c89fff000c0008607110631cc4624ffd859e33f439b4ffb9fee22f27fcc87d11353fde0fc88c09feb07f44604ff38846134a7f8c47f118d3fbe09983349fdb07e44374feb825a1dfa7f4c12f02bd3f9e17a874b0e9e1b1c0de82209ca71b0435d822304421d243a58091037a394a7f2c2a11fb702541114de7807600e43204c3b85ea0bdc01f40218dd2286c37d86d10d76379c0108c3b12c60aa47f28fdb13f12eee3a487470b2e045c5dd4fe5948e26044a188d91fb228a422789f90e323f8e1d58cc78bba331a7f0c85d0b4930ee61d8a1a9fbb0b9c1748fdc9fbf346435c4fdd9b0600fc1ff87469fb30ce427c874b0e8e0b9c17483ff007d008650d80211fab258c61dc48f13f1008635e8021147e1bf461d86170b2e294c37589b7040a1b4435d86c104b20a9c4f282cf04121ffc551822f060a273c16482c103763f526fec2cf041130ee52986eb136e1ba45238a1b0da21afc12c89f907563f644f28dfd055226042ee85a510ba30ec7edc481141537f64b180a5090a282c6f58c3b859e2cbc4008c3b1bf93f6650d82a71faf123c4b14de9890a258a010cde7071a1bac4db86e914361b4412c8021054a0aa46f489629f8f113c3f04de99436029452989e5059e1b4412c8de88043291c4db894113021744691885110b22bcc55187f71ce608cc0c483ab075a029c05280209bcf08143748a470dfa1bec36886bd04b23f1c5298de705520a9c4c089e5059e082440287f515a23b8451f88eb0ba2185c31281850b4629340e886450d513f5608483029f8f3f1c4e74fcd90ba168a7e3ca1b0df61aec4a188d91f8e1d243a382e71b02360c7e4ca3508fe282a7e3cfc913021ba452382591286236430b8fc705960ba447588dd147d3f1e35f82050dd2291c50d86fb0d761b044a188d90e963f5c7e68a0b147e2fc47ea8fc714993f2637589b714361b4435d86c10d7e09641548fc89faf12044fc4fcd91ba042c1634fc9840a258c05289cf1f92202c11883051f9a3f5a7e4c9631f920814400820b05963f547ebc48514153f562398fcf9e4e0b1a6f3c6bf12c63f2450d86eb136e029436882591bce3f3a7e9c6bb1fa31b041644fcf84b208327e6c4731f973c9c1644fc980fe020c2398a0a8623172c71688eb10a20b3c5798aa30b4608cc117812306212c1e33c8b070ded3f1e32385cb052a26dc67786e316413f160b285969f871b247e0cf8f0aed34761848d1d1c353efe2f186490aee3ef66ca8fbb96de21ca626cc4d19dd050e1688143069520fe398872f05a20f9c41f4f6f8a061d1c3a581bf1ede00fc1fd85610ad60d747dcc12f02b53dbe08781131edd3ede144828718dd3ed61f083949f671b1c6fc4fb1872211347d7cc4d0aed3eb63a089c29b7f24ac00288a898cb0ccc05943b98c4a172c36d864d077236fc2d043b98b96189470883b8906b0a2412743b98e1e193436d8c650eaa104c1dc8757024e172c3128b3d0cf21f643de883d106a3eb42bb885711461cbc2a5c3e70a9610e27d6c41307ca0ebc290843898cb) (q (ReplayFast.packedGroup 6 0x3576001800105960b3c465886f0f3a327638f874a8d6f1d2438f886e85af22fc001800100221adc46c86df11820b5c46a8df71112357446582df0f3e3c2464e8809188a402c42688870e2e11340418f849e13000400182d711aa2334832888709162322781c0831e113576000800305ae23543948d5d11be3c0c81cc0330026003c01b84731f26114428a4f038006000480588871192123c4624d5d85ae2354464847f090a233480588b8916b1af438047d798161cc216bc8c11ae2003c00882d7117a0b6411347c182f2171a16bc8c1117e1adc46c800300021f0444182d7119e1f5c45a88ca9a1f195c3ec48b58e1e098445a8013000600040088bc31c722234449888b165e33cc5848aa319ee3c0c4688bd70ada17d42cd88c50016185c397873109ae0b4c6ae8651150a1eec26f84e9109a343c46f4f0384c22f0c6a0d0391c712f0e009801117851f5e001800111060b5c467801300221f5c5e1c5c90bb6416a3ebc2610006000444182d7119e0b7c38f86f50dbe1bdc446888b16122f0c30b87d70e912f0e46782df0e3e1b7c5e18d410faf1e8c3eb4d4190d21c546a08cc28faf004c008859d0fae166a6a0c44900060004781873f0c2a1d541e384af0a36411a5e1c71f1ae21d2478188179802344216bcbc30bce098436f86f7111a2dbc400820d041240d407f8341116a0b5c40b87d507d70fac2be4cf78dbe0c3411881250eb12f0e2f38bc30e1e098467b4bc384c2179c71c888d1002082436f872d20691f063e08d41178541b62258cc29c2f1b7c18680a3046135762f5870f0dbe22d43aa8e170cf2049c2188435155d350600180010ebe41b41518d408ebf000c00088cd0ebe35723e0cbc30d6e236445f800300021f0483888908f8309840018001001623142f587c11c7141ce31f859ca0e31c3c00980030002004483988cf0c0641c45eb861711ee1cbc2ec9075997a3a1a839c70f04c2179467bccf71c71118e2318cc2a0e3004c00886030b392f0e001800111962f0c836c88720cf0004001902b892223825ecc45108e9205616b87d310292f0e45f82610d6e2364001800105462f0c005902b17b238e2815c8bf04c2222c55188c105be1c7c45f86b711b21b7c6b88c01045d2f0e46082df001a00440f6902b178606a42fe831702fd2f0e3d18bc2a0cb003c0068001054e036c06b814d017141466619045901608ba805c2a71a813e66274872e964f2c9c1054d41801e00347cc4c9d801e003412c825f1f3222e23afc0030002138c822845111bd1ade8058001000641b44658c9d0d6e22fc6b8803320e2227c36c906720ca1e643cb875f00162f6437b888d165e21bc6a0884d1d3235743898c6b0585350664e8001000641b446588bf0d6e41c444f86d920ce41943af8799119a1e5c005886f1a8235c4007800d098a232473482c309220d941af90509a832f6437b888d165e3502832c00100061adc838889f20ca1df46fcc6bf1bf141c63c98ddb118141be373877ca0db1adc64e80010f1a1c6c001906d113e37e435f877d06460c9402d85391c9d41b6464878d0e361b9c3be8323064a016c29c88cd09163ae445c4df99bf2232264ec6b7193a22fa835c3510ac941a61538aee993b32748058780a01b1afc362877a993b000400187990f1a1e4c3cb88cd1196227c00586d920ce2f6437b888d11162cbc5518c9d10de1c8c3c286bf1a83411455f4d0f88a2350264ec00300021e4c44f86d919390b563e9881505a91ade001800111c21adc832900d1a1d2f662e480130022177c2e98bd8a0b72f5c468504f8a7e132a823c4cb109941062718abe9a1f343c0018001207f393c44f500d8d6e419400180011a1e227c19287990a761dfc35f8df98026003c00180010906411a687c3250006000437387930efe14ec09c812f119a2324687848b110d31362f18c4c9a1f003c0068a83854e03423b9c05520191ade45f8a830cc6199c0e381cb20ca1adc3b9844900060004827903e8ee7343c001800111ee1b8c005800d002237e43b98581035a220c2eb90568ee7343c001800111ee1b8c005801300221dcc2ce503d97f61bda6fcc003000223dc687800b0dc6004c00885990ee7172482b46b7917e2a0c33183230cce000c01b805907ae41942b986b70ee6343e6b8800300021c444658d0f10dd1dce45f80030002002c467905b11ed1ade4678003000223dc371800b1ae21124367800300021b9c3b986b7113d2a0e32288bf006a004c00180370002004402d86610856109433288f71bf22a0c81e86c30e36418a81ec0030002002c47b8d71006a00dc820903d0c7e343c4604ad58dc641a456a4d0f8636343a833cd7104b2098483350699ae2096412e90679ce222f281ec01300060004008859d20ce232c81e8748a0cf1724371871120ad417e33c905d877a1682820c6e300060004005878d0f26232c44f87110ba6415a541c8bf0dc6000c000800b08922a0c82f889f0ba641743cc878d119641046ce8abea0bb2a0c6b880350066004c01b800100224174079831b0efe0b0435e82df20c718fc2cd505d9506417282fca8300660004373879320c537e602d842b1bf2417c46a50638efe417418d80f2a0bf1e4c373906520161dfa6fcc05b00060004330800b119e199447b8037006a18f445f86e3084a10ac805905f20c637e4832c7231181) (ReplayFast.packedGroup 6 0x74c01b867a918b22fc46a88c1006a000c00088f70c8e0b5c2e486051106231446c8295051e221c46181d3006e1a0421b88cd0936202246cc8bf11aa230430288c50006000444185c9006a23dc32382d70dd6236446684371bba1e7c46181d3006e1a0246cc79d0e0900de0008003117e23544608037060a23dc32382d710e22c24437832b11b22a6e38a86db0ead231e0e4817a9183004c0088eec806f23044618675006a22fc46a82d70026004401b859d0b32185c36186c9118e2a6c149901c9537000c00088f70c8e0b5c375888302f6074c2eb81cb0cf621d463a8e8715362362463c00100060b5c3758d71049e0a5444387011aca1e744638497119900de01a8003000223dc4608675117e235416b86eb1ae200dc3028883205205ec1278257052a221c8318057027204ac2218ced20b62322831c001016540a64618001118a172416b86eb1ae20154814824f04ae0a5405950298002000c84a888904de074c16b86eb039640a46ee8295110e00740c587ef15e63a1c46c871b0ef940a6323879d0f0e233446c8f1f886e3a1c65786809bbb3b0416b48c1806a0b5c45f88d500b71bac1478b12806b000400188bf11aa425444482d71ae200d400980370022232c02d88d90e2a230400590730c36172430285f7110623dc36d864d212e21bc46d831520c61b0c2d182c11bba2172460c05b11b2000400188cb117e235484a888905ae35c401a8033002600447d08d630c02230c18186170b322f5c70d86c311ee226c36d865316124204688405b85ae22fc46a86eb006a004c00888c111a61e3c78f86010e0616645eb82930d8641fc198833303de016c8148dfb0ec523064608003000222fc46a867520e617dc47b85c92122220c465861b212a222416b86eb1ae2004c00890930b361b0c3238711212e236c1478793049e1df40e5817aa12f074c1678da4a12b0b5c6b8800f00220a241125093806a00dc31f5073806a004c01b801120e5424616b86eb052636e430287932039423e3988825965e209274cce99112541fe36186bd05ae35c43be877f2052198c09c903782f6095a460c2d7065623026e8c89315a237425e1c797178537e64498ad11bf13a665688aaa9bf3191c6e8c6d50b452f0e190877c917f000400188c5091a238245dc5df1ba51d7e3c78b7885af0b5c45f800100061b94470445b85ca089a16bc45b117a35c400780030002004443782d7044e0b2c17288cb0ebe333416b845b117a0004001886f1ae2003c008822705ca40e446388cd044a40dc4508b65117623541508497110d0b5e16b88c3117e2f0c18488d90002000c6fc878b0f2a232c005861b0006000483f889f206e22ec4468b2f08b622f46b8800f002237441134df9800600045e1907f113e22fc16b88c310de0c2446c87231bf23a62842c711198541fe0008003117e0b5c461886f0612236439186e70f223a625e1cbc3206f116c45e8d7104b239c25e1c45b117a0b5c4618d71001e000c0008011206e203c63d8d1915a2209c44a88bb11aa0894113829f05420b2c4418887068e0d140e9814711a623343d38bdb16f223dc2d2800300022de447b88c90756224245dcd71001e004422d88bd044a000c00086f7178622ec14e902ba056221a5e1c5e71786233a83ec4dd0e261cca7f5c7a716f1116e464845b119a3fac46c82d7118622fc18486e504b608bc63d88ad1fe31c545d54feb9192116c4668feb1fe141ee0e984370d013fae7f580010006232422d88cd0912227a828c32d0581402e07782c89fd7116c80588b905ae00cc007800d00021b9c6b290390d8a1e1c7f580d3017239a409b877ea02f3acc5d44fff8bfa16fa6aec4130b412b5612d8cb491a3073419e445b8002000c470900b117222fc0018001210a41ec154888320a22364373879120fa1c6c74c88d1117e402c45c90850006000483d82a91106414446c907d15aa1e4437387010e3641fc463844b0dca0b5c461825b1ae2003c00685351cd2116c06990170d9e154c6ae87471ffe16043054e999ae200cc0018001060a1dfc43785351d312b5638d87910dce2b543bf830511a12b5600180010a6a1c6442648d18f221b9c38085c90e3600dc67c877f0c8a073456a88d116f2199402d8443029e33b283ec0030002232c38882d711860b3c83f88c7089641f2846c4d70ac94146001800120fe231c22588bf0dca0b5c461825b06124144465822f0e1e3f7a845c2cf04b6422666d88ac90971c3c26e8527109640ea828c2d7118622fc1848003000241fc463844b0dca096c844884d0e2e414280bc6e9202e1c02844d08505ae230c45f83090dca096c11784f31aba2a9c4055087859e0d12842d07f118e000c0008483113d420e0538230a1030c14160886ea0ff000c000845d1012232c7c984ef109a1c4c22782d711860b3c83ec8bf0dca2cfe12d8b3f041141ee007800d000241e606b80db20cf04ac05c500b800600048059067113d41de3ac8b610a6141c6400906584b637f2805c00100062384805905b8916233274cce990591402e464900b090a2022805c2d71186000400188cb006a00cc1028303117e232405286e51ae2004c007900b09ae121446f84731ece1afc362884d0e263494182830910de236416187911d321dfa823c6070555402e4648013001e11dc24288c69e131c1438086050555))))) (q (q (q (ReplayFast.packedGroup 6 0x47884e6380023be2729c0011de5391e0008e9080a30004028404f8002013a00bc001002d014e00080528033000400c401b8002006a5afc00116bd360e0008d828c77000431d4d81800236026bcc0011eb1308e0008d7897e300045f84be380022f8a5c6c00117192cd60008b34979f00045e748e9800223a258ac0011629239600088e4956700045594add80022b7255dc001157500fe000803e91b3045c08582c48623097418842179846236410b86cd08da30f61ff83a09847000446c82170d9a014c685862b11ba18d4470844308e2308c049810d0ac6221c24588a89847000402982170c6a0f5c68588dd11b21b1c366804f08e2041c08984d30e963a343c5854497ab12344484b6d8e2e149c3aa48d99122140c454848711c1085e4708891042e140c24388a8842f1b1c3a382170f3a234e45488e11193121c4484217913e234c00586c70e9a1d1c46c88db00021b0436686cb0032006c23888e1042e2db436b8889100209cc4468a7d11921bda5b6c2cb00fe085c444827304152aa60008e6e91b30004177834d06be0b7c5ea48d38d8e234c55488d90e8d2c0608480f295532aa40008d0b1b060b9c4374aa98002234c68586c717e223663cd903e91a71b1c28188cd8f421d1a35bc6b710dd23262e485c311ed1ade00088c90d6e1e3444b879f113e1e9445488d305de342c0fc871f044623643a682c7020e237446648d980021c7c0fc804f022a236407a82c691b313e424a88de91931adc177835310de07e461146b78002234c17780511192236414b81f103721ada46cc0011192234c17780511a16236455486c70e9206e420081f1007e18f408a816504512aa60008d0b044206d46c08d83108722a442188de91b3000446488d305de01443a7874b1fce1b1c38d81f10442225c0cf8e4702ca227c466c8cd1109232600082ef009e006400b805111b223243a586c70d762c0447648c980022aa4177804f0032005c68588c906ee30f40fb82530446394c5b64c3d80020bbc46483771a162aa446c88d3009e0144476874911ba100431e81bd044208a43608b6d02b202545b98a5496db0574281809a9193000417788d9009e014414d8283113e23b44644aa980022364177804f00a22aa41bb829b0506227c4768b9111931d244648897063621ba476c71b11d92aa61778351022204343a586c704452366177836f06e60a6c14c889f11b2041445b886e91b3000444388d305de013c02880531a16057446c88dd110a233444b871b1722154c3c0877f0dda19b246ccc3d0e9d234e00082ef009e01443d188d311b20a6c14c8283113e221c5b680390c661d3c554837302ba30f6281849d11bd2db600088d305060a5c46c87a305de013c0288d0b16da1d3c3a58b8d0c561b1c38d871f02d60cfc1138bdb821a0dca5b6c00111a60a6c44f8299110e342c6c084a311512aa661f874911db1c7c19f48d98002234c68588e50f46013c1a7886f0e3e22dc5c888d5821603d2469c0011a161e8c177804f0032005c02888d303da07ac35b8001171a18ac0b58e6304420454363874a91a700043d182ef11da0dbc1bb88d316da2e34363810d0445234e61f87490d8e1aec129833e8db3098436c8aa8919f102c7d348cd8016192430b85750bbe18e446788cd00021c543248aad060a1b4c00c801704b2093446b830904c221bc46d888903f20b7c38f8816919f177c45688af10aa33cc2bb8679077e2242464cfed00021d1420086171a16232446e8b8d007e221400581bd0bbe088412c88cd97fe38e2464c73b0e8a042c163886e918b088c113829f02d522fe297830b0eb522f63c58c3c91730b3c39b47d182b6159a16bc28b062a310a008c321001b0a2c126400385261f42000c2d70006000400688bd00220a24143902b113d004600688c5117900360018001001a40bc006900100222332421c47f11c100464218010909b1204470401185ae1bac00888cf0006000438387050f3a3fec4654843801a0b5c0018001052a221c404c48511c1003600888cf05ae000c00088df1f26135c00688cb117213bc426871310861cbc45088bf11aa2024149888317b633ea404c2d70dd6202438248438002000c42188de917340e4006cf93000600042818e4f119222e400688d49173000c0008e4f11b22352006c2d7119a122c45c82950019210e7c98011119e0b5c00180010c3e186446588d30a0623344648e4f0916235445c879b1d79118e2318842a1331e243be5095826202ca849c52718ad42463448566a10317f45c1507f8f3a1c027d1cfa3114141ce26b8bf6a0c71134661505b8a5a2e62814c3b90015407618a8dca9f4b138c6994033887a1a9a007cb6f15e10036019800f001a406a404c2d70dd6000400188c51112117400888cf1012232c7fd87069ddb1fcc0c44e71865630c26eec30b155d35c638b85270eb13596195886e9a2f1c6c3c4877e99db0eac68b48d985ae3c643cf9038918b35c473848c38bfe3e9208fc11d023e1d62460c42507ad00de0e281f2806b1e14346877e80271c4454740118026004445f88d5006a00dc469862b1ac500de0018001117e235446088f7006a0b5c3758013002219d432388c50b3a185c46c87030f3e230c80e8037110523660088013118a167430b8003000222fc46a88c111ee191c16b8293051e220c46180378bae) (ReplayFast.packedGroup 6 0x1bbc0fe832b049d443e0b4859a968300745a08c0ea1cb07dc87290b695ff1c6c57f510d91422afa885c60115f522662f78898a2131c3c5d551078106097c105510595d22ea287ec5231731439e04a90cb853a0892821c2cf1969410637687230d9d3c7e1848f6e9ba717dc6ef4db38f523b4a69dc6e70f263ae2677c85711463302675ccf31a7d3386172874c999f224c37b41d783ae0d2a641c31b0ef9317e2e58dd298b31c6c3c68b90981b07dc14488f897f3354c6774bc186422fa23e5c1d30bc6191430c87ca96d719246e64ab588ee11c422983a092871ffc104492384662dac0c4402d924600b455a493f9d722dcc04c493b8012026249bc44b10f924ce6528756923f138c6a14917816642da489c6eb172d243e63c875a906b07dc41a490784fa3e72481c2630dbe17442d188631a32410a3e5ce110cf501ae3248da11b29019e26d8065175e350a032c51f1781013663d8f6e80971b7c821404982fe06a2016c91b12261f2c01689430f224102016c9170f96317c48f8ceb127e012c024804d199e24ec3d38937005a0964032890319c2432c791870704b609bc483890e80cb0194132890e805b019c5fc806b18be247c667893b0ac6146c3e587a7126e33ac49f870f0ea2303448b802d0092013478f89230a8a320c22887250eaa22b463d90e70d9e1ba44998d3b1ebd241e4838c590c0a36ca78fc06717f201ac2b1851b19d624fc38787cb1e3e43f43aa4f1f99d624fc026804b0092317c48f890319c23c8c3e587a7126e22ac597861b1c3530363e58f1f12761e443d38c0ca1cf07f48735103820213b248bc7cb122e1eac8204a8b87562a2a5fccc5f123e13bc5fc510185a243fe2758732898b131416450cb8dd6432a87ecc83124543ee14a8706a1f305ec12650f7a10a3f8287ac88d10a7187c42950f38dde0c843bf50f18bee1c0a497c7251929242e1328083059e2c9c56140698c36425a032c06900ca096413d8271120e242c62c8933077224bc0b28605036543be22c80f10e4a133a6d9c92f1b6624ca876c5ef21d7007413d8ba6a1d322b43aa44178136089a205c40b082e19e2675c7cb0f3a33aa873c90f15870c245614a7b8bf229ea64ccc990689345662b88ad10aa3452872c22500da308a871c78b0e95066e12b819b04a1438638a8754a1bf03c416350dd8bb6168a86acb0919c942ae36586bd051609427aec6d31eb9429e25886130ea9410649d8f1f891a248a685cb2f09ba2afa5fac62517e900b60168cea98cf1d54495c8ad104b31d474345a998ea16a2018cad1115e30ca016c6c9005a00c448f846d06fe11c4685891b0112240c24789228b1320941a34031a1aa00c449b87a718cd00c6018892f21aa162448d85e1072215dc42b88a31e3e24ac86b864912861e1c820893e9e3f4354018892f0b12246c78f89330bc20e442bb885711462144584802d00d6019c2b1879d0f561e4428d893f122e250c62b8fbf1c361b7c48390ab12153c7e249892b1b671e743c8893f0772250a612c5e1214d16260188619125d00c62b6893321aa01ac034804b009a00c449b879b0f1e18043d3893f128619cc355892b0ca6185c2718d4311362c246198922806315bc6858031009a0f5c2b6893321aa00b436486c300d6019c02580490b1224fc30d8c251256158c3c8851b12861b6c62b88ab165e350c26e89271226312607884d2984b162449f856d1266436c48d4b8782fe06b22c4c6bd21aa3094383879f0f3a1e1c48b892b128616244838db31235162612c856d005a1b0c0348065009601240268293053e0aa4487817f1e46240c18481ad170e16246244db3886e15b449985d50db6191c0e98db2984b15b449986470b92181448d8907184a24fc3cf879d0f0e245c495894303a63c7a6d9cdb30d01309630289071236161437f85c90ada24cc32386cb0e22186c86d892b0f56245c0e990971b4a309448550d5805a1b2436186bd0e021f2c49590d50ada18042c08583126624dc3a3891b08da24fc48f90db9afa138c86cc7bf10e5435e21b86791f76429a86ac7cb125600b436480311236434c2368493123d434e1bf83a086231b8c18850d186fe30f2867ccc310162b0a866c44f1d6635c2865c06700ca0124864c0db01b201b405c45c58d7a1712863c6f10d9d431604a8470a1870c548618107057d430e1418222a18307e40fb899ea17f07b435450bd85ca325285dc6190c2942e674389cea16f094c4638250a16b04545f08009013542be1128221022642ba859c1f9044242c617082e3007d42be0df803ea15b080446b50ab9e6a42a62ff8b109c470734711833ea14f186460250a58802045c01f50a383f23f6a850c4cb099a1c94094810501e5427e84d871f0a1236045c6909d85ce1d2284dc71f0e961d1c1748b8ca07f17f40b985be90330c3c40c87cea0730c943bf502f8f1a1c6c33383230ef940ae4878005000e235a800c56f11ad3fee3d18ff383da1ac27f6cb61023e2a127f3cb2f19ad3f7653c8adb18413f66047809701e93e9e2288ff317e53e6e03b8e6a9f27240c0038005110d3dbe12d822e9eb31b3435f824f04a604dc0594f118226026277cc77f1cd6095a000c0011fb13bce0008fdc95db00045764c3b800230ea748c0011f35237600088dc977700045dd4b4580022d12746c0011edd0cde00083369cdf)) (q (ReplayFast.packedGroup 6 0x4946130826b04ce26544bc89dd02ca213a871c5030e36438a927c2930e0d493614281f7215d492e925894d04ce2522925c27f04da26827dcc56b1f721582924c71913813d6600c8f58a48f1c7c36752458bda2c1a921c2ef0d821aec1108749172206f4200863ca483194c6334f4983a63d2291fc74b0e8e18c461d4ecd8b7e3b342e1523d8a0622f25fdc6d517f548ee333877ca473115422988e0a46f1a842b25235858e04cc07a523384a60cf2918c2dd05b600fa234c6c50d92166c1ce8469245f1d34916c2e924570b9c01f52298e961d1c17488dca44f1e2484d509f8f42427a912c315049d488e4b8827d13a948861d5852713d5487e131804aa43b48744bb85db146d48762e685e712f1429651e85e712fd00b601690a4a15f00b485750b3805a42ca84fc02d213d426e016909a800300b40004ef3805a3bca576c02d15d930ee0168c3a9d2300b474848dd805a23725ddc02d17752d160168b449d1b00b47464337805a0cda737c02d1cdd0ce601683389ca700b47294e47805a391a002c02d0009001e01680069b0700b46c1463b805a18ea6c2c02d1b0936060168d809af300b46bc4d45805a35125f8c02d17e12f8e0168be2971b00b45c64b35805a2cd25e7c02d179d23a601688e8962b00b458a48e5805a2392559c02d15652b3e0168ace95bb00b456e4023805a008a538c02d14e100fe016803e91ab0b1c160813311a92a9636a85db154a1bda90dc71f0f1a0c6c7d982c0a43300b47318005000e006c2e052178b9a15da90ac02d09f613dc01f5213812a043c0888fdb0d9a11c2908c27314f92fee5fd8a7ca41f06ec0b7520d8ade227a905c02d18761d24904c1bd044d481e0168007113d356e016853d0a7e356a902c77d227a095a901c02d02ca3f142cc83ff215d48062418a1aa3ff293418489dea3fb1b8c57991daa3f715942b483f9088547e63718c9f15a608c2858c02d216147de08b82fea3eb06fc0de8228a3e7138c66051f18ae2220a848c687212147be01680071105451e01686f104a6170c8a385be9c7f2e4c33c48138216458a20ac13b1c7d0d0e18489e31bee2732091c25d0dc617442be885110b22bcc55187f7100e168c2d2822f04660614104820d082a048c1a180ff0fb2204a8f6c6c10d96170c73391eb839605e28f4c02d0a02141401f51e783fe2be4144806d11f1243e36d890ea3cb13dc26951e386121d6a8f0d1e114a61c4c51451e18e1e1c5c51351df94961c3c5264c918bbe32428eec02d000a001c43747fb8dd21fea698c6e71a61476e2ee85a490bf0a9442f4f2b8d961b2409c8f2aa3b31ba42ff85bea3af080444451d5801202ca8e9c6670f09458e09891628d37159434d8562a3a304340ad51cf8b922ff2416c4cf07e620b28e1c13b2385473630d8996a39717d42df51c989ba350a8e3c5e517f9471638a8758a38704cc59151c181d20b1a8dfd1b3133146f61368982a2fb04ec8be51bb8e1e3acc54d51b98f5a42fa8dbc719198546d630c85cd04ce2ffc53e51b3931246c6246898ca107420c55751af82b215a28d2d1a5131546b63889062a35714e48d4c6610ef5469e0ef86aca34b120c4c640ab8156013a8d1c4430ac14686076804ea33f33cc33d519d8e1e350c36f8ca2a3371c3c6a18baf175146661dc8996a32f05c45f45195914221542bf4d4d872235328c9c4270a8546460bb85bea31f330c455875ca31b1c446518cc0a31733048c4c8a1230f21545fe518589c645b28c1c9970c9226728c0c3ab22ff194c6a4517d8a663c8a8bdc653120545e62408988a2ef05dc8bac28f049d45ce2428946a2e3187c6a44d4f8722353a8b7c71122db3fe43974311939227144b489c712220c444cf516b84b609bc4b3516989aa132c08580f2a2cf00e428c5165939218944e2516380ea03ca8b0c5cf0b9627ca8afc02d000a3a4282cca0320b228b28aec9970c8e26528adce0d13fe137450e515987e60f5a8abc71922ab331464f515382e2093a8a8c5cb20ad453e09c913ca29b0734336501f9546390a593cb27203d452e0168007000a232a8a4cad517ed451e09b8a70a28b1e443bd5143865626fa8a0ca1113aa28544b882cf0c4a09bc475513f9172228442a8c5ea27b072c731513b892e254a731c02d1cc544e6706872ea26f03741645059892e256a40cc2cf10310c4631283109f7f175c82c4f0384ea3c0a768c6191f7d347636d8ed0958709945614c358dbe3472335c25f203d19a636d8c348b8b00b4083803e8b8317142e045138cd20164335450f8a1e00ec289481985a6206286bc5e121ad409613790249da31c547684ac38dba2b0a425c6dd109544d63708f5e9a3b096c68e503584ee40d26f1c6dd1bc53e2e3168f8a9537194c54d503f8cbe40fa6b8c6dd1ae1233e03188ce9f2f1c5c7cb4d698e4635a285ec71f21794126145904880431b9c0104ec78ade3b1a868c58721a144ce23f8a2ca26300b4002800711ed44be24089d0a25b00b4002800711b5425603a9094a25712044fa51298656272a893c02d000a001c5af512592fa05d45215123852a0a444b886d712f92dee0168b7aa24311fc50c4c9d85be327288fc70f1db5246e2ed8e86805b00b448d511d84b6082288dc6e70e012dce3c986e716e5446638f8748a22f352c26551158f0e1c02889c4370baa191c6d88c5aa223) (q (ReplayFast.packedGroup 6 0x28ba991cfd514353b5e52389dd145a284c4bc895b1bc63b5c7a4532194324c7e2438a32a63b29349208a40a63729041d589f29b1b1b6c6c653199496294c50c8a3d146618642bb93179712378a7e4cfc914354c563708d8ca627285c2908a309e4328d47908a50a6231d64987cb890aed4c363a6874705be1eda985c52114554c262718a2aa60f0884113829d01354c165258a53149e3d7451e53039402282c5028f5d140d308650b8a111842285289dd13b2606254424589fea60711fc2428956a277283c89d89faa6031f1c42c52ffa5fe1b943718a12a5ff269c37089aea5fb1c9426882b70e994bee4d189b1135e35f44d552f9818626cc3728a16a5e34bc44cc4b7d8dda2df297ac4cb25e711441d152f18186260c4cb899314ba3f726b2c0170032095c182805100a6013c79192f125e6222c5848d6525364bd432292f9224e4bda97cc04f00a601442b692f7953644c297ac30501863442979c0c325e61bda816d02d11bd4bce97988830be22242979c04f0036014c0288a7b2262176444852f184b20984129902aa5df1c3c33c87311a8610d408184eca5db0f9c27652eb81d24ba608982c6a05340a444252e7a16247026d4c1371b514b960e4833ca5c704c403a80b8a5c318647d752df807600f418052dd84de06228d7c7ad235d2a860618aa0a5b708041644ac788b22b1a96cc165052e08a27b1c86910b923a63d28f6311d13e0e3d68f82a5af0fdc1fe856aa5ab0c741ba445b83f2116a969c4511f4e352c269528b89f21144737874711ba04240898fa72516134a967c03f05da496a947c603240549f63658224a4df15b42e385bd0bf205e28a1c1610451207e26d8d328627207c1894d8f8c4a33f46f746d78ada17e42df40c38186363a36ac57111ad1b4e041894881871b5c36886d324de4a3c061865b22861df4251c79514c9052630d8a1881f307fc10b40c394ca4b3c36b86d512e228542f686d10da64a3c251898d04ee2484359854725a649f429c929306621df43c587991432275416781d30c362a3c84b87d71146229467987c71a7e0d141a5840d01f2030c08e8148a5a70ccc29d8784a59f1b5c36a8971142a17b494784a3131a49bc36986d10d661914332866725260ccc967877f14ca1e2c3cc8a1925a301a44ea4fbd8fc618647de52cf8da61b5c93786670cca4a4c199928f137e4b3609a8ccaa51f1b5c94786d2a597006412b52c986560cc4963c33323b94b1616788f597ee228440188f4a5871c8c16452c1859e32d45fb52bf95fe448e3a582f311b9184e42286130961426638d866321311b5636a86d72246284a95ec02303514aee1988333000d4ace2398e590131448e36b92b322454ac614892b0a56b154423650538a72414a891c6d703024ad46cd912312a612944f452b98e361b3a95bc49913d14ad636b91430da54ace0fe89bea5630ccc957c0af04993ffe32d8ffea55b0b5c4df52ab81061f5a369c6d30dae286a954c2cf068d4a9e148802501a529ee2b68a7aa54b0c5416152a383d63a4c1b952a1888615aa94ec1c50d59128e36986d70946286a94dc005000e225a94cc65d0cbe457a943c6af0d4e06e40f74c8f8fea062a251c4a30666323c36b86d125322864943813525354a1e38d86f5250e1dfa94dc8b7137d4a6625183330dae1b545099297191e07dc368929913aa2c7414181390256093c94d82eb253a4a7e32d87970f014a7637a926906ea1e64637529b86e20db43cb9269036a088294cc6d709460ccc36a8a13252e25c464781f70dea4a6c94c853b18dd4a6e36b86d514261acc322865b142a17b430d81d31b4a0b2c67389bea5331b5c93ec6d124f94a5e0fb82851b35128e36b914309454a560a08aaea527001c00288e09cab07dc1429258894707dc36884a304ae1b5c72a926f02ee398c332853924f9467e30d919e9cab323c72a5291880200fa0f9c1b1035e06d40f9528d83ee0a148a95289807e4a161ce846ca50700ec08684430ac54a064f78c2913ed49fe2b880169847308c04d803902d549d65978dee89471b5436b8a1309464a0c4f444a3a4fe323c36b895309460cc494244a3991e1b5c4a9927f016601dc03686d5142649d436886b3251228642518a0f251a4a443be8d090f2a15445088a1517ea0e342379280a5231b5c947c723137d4a3629a8a0d09ae137423889faa517352c23a52898dea1c6c3be92878f1631ba942d15f0a72128c50752838b9207dc2f285f1142225c42b6828524054a0624e89faa4ff1b4436b86d5142649d493ed26b137d49ee20d83b2a4f307bc6c35277a3d211c293ac6650cce457a939c7b90ef549c60b390af0b3549be36a86d71425323e64786d7137d49b601280d6991f1b5436986d70da2286c14381f706561c8c8888251015e02b450981771cc61994935853d19d20b8c647526b86561c8c3c25269838607c239dc73b0f3e49a41b9836f02220a9c16282c11b9204a410084f301e949a6200873b0372499e46c803ea4cb0a941b7837103ce044401f5263851a2d42930c5fd1ff5497e192877ca4bb35a43be866122bd496e0488222a4b305d43788252a4af120c50852558d461a540e042ed85da0bac01f508d87fe00fa7f6c093007d3c96167870f104e228445683471c362fdc7f680fd1e4904fe167882711420d1c5fb813f2119494e22b845911ed) (ReplayFast.packedGroup 6 0xbf49ba940aa8374a6ca06c007000a481c4428f5d0015502ea06872505fa2b1c2658457282a237c44f848325254e9639282fd26ea505ca054f5596d21c9417e9375060a07340e48317065a0714193937309a6132c07882b7057a01443a68f5494cf299c4d9825b13c1299e52e8a669eab0dfc9ef93d1071a146c2e493431eaa3c542e494191b264e0c9d25419949a4f8c50d8a4713f221445798d349eab364c9c18f5526054d0e28d85c90d5a3df43d985591b264c649a185fd26f64dde95b89d304ce269295bc483256d4d0e12c8025219239845ab89e0a6334e0c9bb93e30eb222b45b286f726853df637c86ce96d33df498c8b68a82707dc5e24b6985fa4dd45b4833f06764f849ef82fd09a6133435f86cd08ae116400b8aa900324e1c12953198e3a4c625b4c2fd282e2da4a0954178a7a132ca0ac45708b2014aa09d351099a503e00380050a6a4d2e46f88e108fe36fa98cd31902664f825b4c007000a2da41d253199efa1c8417e84cd0276503c28d838d0746001c9a585c90e4213342999319137a4fc44e289bb13863e944e45411947e282c4fc8a53149a3e9451a534b860a17242fd93f126962732a07c13b281b5024a05c007074550262998a54a80f1e8c356540596021d327aad4030eb222b442a8c21090628ec7aa8a48a807286c2418a50a8031c544e753fb81864fec52853ff8186290c36d8a509efb015417e8f7d26e64f8426953638eb222b442a9362a70f0d4c9c3537180de4dc29fec6db138d4fee36e8a16a7e31c444e653e788963efa9b9c45708b201427bec1c9039a4f4418286c30d761c8438e85c727ce4fc49b9831d1ef94e1e1a8856a9efb4f2c1c685c91efa146c9d34f7da7964f7c1c685c9274e4e5c9cd8f7d26324c941dc9326a6e71c8412a86c327a207240e686bb0b8e1c7436386c527be0bf41c685c91aea4dcc28d8d8d270d4fe651e8f5514954fde73a8730a6e7172426693730ac2158c37f90a100ea094a9b9d37326314fd602a93f380b2150a9f8d3e7039a1c840e2805500b24f7c17e86ad27c21e9c2a184cca7df27e42498a34a7db0ee452453e78d864f440e481cd0d76171c02a830527cd4fae504849514654fa673d89c4a7cf17241c687210e3a4dec061870d05fa4f84266851b26f24f8c3ac88ad18ea4d1c73d93e59412120c50c53e39cfa294a9f0c3a3074e00245b453df87ee0e9a9eec1c5039a0bb41a683f70d594f6e92b8a00a7b300ec01e82fea7a30de41d1530fa7964e0c2e493d10c0e4f5c51e8a5314961d6430c930ea7af39d49e98759115a22ac42a8b2f0aee1cc49eac9db059e264a9e9ca3f133a29344f28e7d15022a429e8d3cb2706048c9d793cf947e26744db8981148e2794742825d059e23aa9e5d381136e1b8c5234b5781864e0c5ab93cb14a52d5e92580c327424ddc4458b571cf94f369c193c9120e4f2e5ad93a0a79328ec5288759278f2e245fe53c593ee28642478960a787186c6d253c193ea285c247895ea77f222c5848759139d4ef69c4932d0eb22c2c9c853bb93ee123450c53b9827604cc9dbcd4b09994ed60e989daa767055c01f53b181864eb49d7c759269222b29d6c9f9091a286a9d1ce75274628f29d5c9f9146a4ea62508962a65b030c36f89b28d6b146c9d393830a361ad499653a7a7064e5c9d2d39b0eb222b442a85771cea4e8e30c8a4aa743492c37b539f95b629429cec7250d921d3415b84d295b7030c51f89e5149a26dc1338fdc920f030c5298a3f15b6241a9cdca3712562a6a9ccca411da227729cbca53148e293473e885115e62aaa9cac64912054e4e3d88560a7071c449c149079302241c4f25391a716272a9c7c7590eae4c943269326a71b26f424e894aa7173aac37b5389930229444ce82771302291c5288aa5136d4e1e9c28305139e1d649b2c8ad10aa4d929c2ce6d27071c5452946b58d6a4e0636d86df135d1ad635a8981148e4dfe7df89b6a6fb1eb43565201a402282a9bdd33f14a14de6386885116121d646ba537790a2215c58488930eb21bdc5285375827604cc266c4cd0d8a13429b9c9cf138a271c1dc89c8a6e3041c079536f937626fc9b6c48713854dae4c68991090e26229b4ca6513ea285c2438a30a6cf294c9208a44a6974c549a589cea6cb15f44e253639cea4d862bd89c4a6bf32bc6be535d932a263469a8988a6b715841ac8562a6b3035c06c810d01394d4e0619353142d4d5e502844b142949ce377832124e54d564df844b13794d4e06186e114854c269848a00a6a31c8429e84d0a5eb1c8497a534ba6964d3e42a8c751cf64d1a9a6c9f91302294c51f8a1b148e26dc1d58e7b23fa21429a5c8ad0eb14d2642a8c750afa4d1e5088a3713de4d161d58668a62b4c546c68a1aa68728ec73d8a4ea6830a647ed533f9476290c5278a9b171239ea99ecb090e2a2a6c993875895b72b6c73e533b8ca628da99cc7950ac14cde3888756a5eb14f497a5035818640d299ac05900ae0884113809b109e0a1c19e5321a64227da999ce7522fe4cbc6c68c57115a215463a85772663284451b8d3513dd4cbe51a89f9148e39f47dd8d7ca2ff39d45268a411472285498d8d8d22fd048e51e893d148a25fc4da812313354cb65268a410ca6243a995ca53143214845195329a64e0ee4985d30b14214c9e516852114254c965268a150a42)))) (q (q (ReplayFast.packedGroup 6 0x120450d54738c364d5aa38d2b704e6274aa37c9f51462290c86d8a48a8db4adc4de546b811601f2a34ca5113ea285c521946795360eaca32cc770cd14f3630d89c89eab186c5264b69841e160c3908b69073611449698f550eee1b3c03c886e9eab1c847aa86ef16ad2da639093b9041e16442c18b690a7a14d43bb8d4b279a210c36784d300f24dc473f803b02123cf495d820304520a84a31c9bf1376517e247894aa88b27eca1ac9e727e7123c4a8484388ae116442153cd96d24ec629a8a54a6f727544e889dd1a6a277a9bcc0d3047a036a9b1c9cd137a26ec4e389c921b6270a9a7ca530db62912988ca9b13b92da63908b691eaa115c22c9373009e0cd27aac4cf099604cc6a58bb380b20cd25b4c721041e160c19986ef16ae115c22c8359099a03cc01d839e96af1b3c26784cb00f20d62107c305071a17245b484512772083c39292d301e20adc07482bd0e9a0d64265851b16ae0c5c18a831b2706364c7aa930f0a661eac94d8007229611c449f88850dd239ec89888510ca62eca987c51b071a17242a18aa90856109c20e839706fe00fc3e08f7d1f0251827aad3830a360e349b485332536001ca22914a96af2da4228820f0e4a4b4c07883590996146c15b874d057a03a49dc8305071a17247aa9311067a234497281c500a20de41cb837f007e07045ab8f15269e182c0b0930ea69f364c9c185c90c0e05b47f2934d0eb222b463d934f13c628644da8ac312c12d5e6c9851b0b924d8c5ab861102c24bc4533931896af146c2e485fd16ad4d8e9c193b126f52d5e0b690c516ae4f34527531188a21c9426583050b920cb4a0b85350eee001c8a5912d11522214388861f0aee216442b87c711462a3c79186cf0ae6393c6ad8fe50bf617fc7c9800b1e9247ba7aac51b0e4a0c141c6832706564e0c7aa85332536001c8a59293110a1b749884f5588a24da437586cf06fe2aa21accd4b06f6014a107cb692772083c38e92d326e23bc2107cb69277211441828f5526f2083c1ac833f1c4601640e4943527e650b49b187ab08e24dc496986c30d763c5438282a50c154d8e2e4838d0a36364ca2193f126c64c12a21ca1b13f2123452853f3a7720d649f9833ea83722b49b0c85526c14cbe529932f14990d669dc838d063a510c28d83591ef214cca0d53dd83ee08921acd4432772150c213842b0a3611441c693dd051e11c478c937106b24b4c361945f0b9251869999320a8bf4e8c9f883050b9217fc78a8025048e0364a2c93ab0eb2517645688af28b72154679857b13de25dc5158899147151669d586dd28af27a4a2aca0f28a712844a9535ba7722ad46a5841926b55146456944990aa31d42bb9346a8874ee47a28ab4a8670e349eecf2127af27144df89cb138627242908f5c956b1144a19420fa6f23d549f88b6927720c141c685c927ae1eb4a21833f00b207340e481c5286a1ab428d83f70aae364c1d0944927ba181c55a807f26e23a74813934d269222b43ae933b0afa2164403820f289f194c4ca53dd96d24ee47aa9443067e01640e681c9286a4f5c0e293790f5a1ab4a2485570a3617249ee544d9476293c4fa8a171486460630f918098fb26d44cd8a19148a2584329866b18fa1d729eec1c51b260c141c6937b263209641bb93dd14c609848df544b936e09844ce544988a250bca23d42725a5510e9eb93791eaa4fc49dc8305071a172418e8f792886146c299929b000e00148a593fb288b2214988c61f2621510e5b493d727723d14a1d84cca88328fc5298a1b13f23a14523943f87563522a1ec28311f14f5e7aa93b927ae0cfc02c854328694f5e9bc8f55060a0e349eb93af0b9229949bd53d78bf64da29d7c7a91e314de67aa93f116d24ee42288305071a172419d825500b207340e494350a364ebc9f9942d287a1bac238937125a61b0c2e39315287e4f5c9bc93f8a87f11c457c90c5011e02caa1ec059285a182437885c70d8650f2a1bc2930e094ebe5b493b91eaa0ceca1a851b08a20c141c685c9286e17ec238937125a64c549f893af1ae950de5b493b91eaa0cec0e69435060a01642a1851b03924fc4a1b943da5a650ee9b88f66a873275424689d0a86f01641c685c9285e4dec1c685c9276150be35d86c3285d4ff69fe8d74a773015c9dc543596d2114402c80551a9650cea1384cca8634d3c456542f8b8e50b61bc83b2a85701d405954298ca62912a13d37108e1507e4f7940d9422123c4ac53d1859e40929d3c29d04454e961fb84409eab2da439092d302664dc4228847096d30bf45b48725274a4bf49d3876d1eaa1e743a682b727a2115c2694f5596d20bf49d292fd274e1db428d8f55071a507c981940d0f4a2952a06d2fd274e1db428d93750f6e14cca069402a83f2da49d293a70f422952a0ec03f281705b40e053d185fa4f4422c8aa8a7a31c9426980f115514e9e3928746a74b3d545b482fd26ea4f44182838d0b924e94a05941d283e146ca1383a3000e0dfc2158d93274e1f062ff86e90f81509ea05872503fa1bac1d1845706fe1b3aa12c493141d508e22c9253119640a444b48a78dd6229aa10c017216d507e39282fd0996115c1d1541d96d23d54a0593a527061c9417e937527be0c141c685c90c0e17ec1d183a708ae001c1bf803d09a6132c21582bd0a364c547be86ad03de0c549d7934ca817) (ReplayFast.packedGroup 6 0x45c113540b84aa083c26b940b09de13e4a7794e929db17dc4e689c3138e27244dd94ed157d536602b94d8a9e30a149ee54ef841e502c12a860129d153b65c98d7ca9cb26fc052894aa9974d744cb54a193ee28645228d35149551860e6877aa81709542c885832816083a1a9c35106a615a2a1ec49d0906254aa05c3fd1e792d5e22c8b56a53b25f4524899900d227823bbc28727b9095610783fd1ed21724a67845109de13e490a877704aa146c25c813b29d6150c02c841d08560cec19f93790dd60e3486986cf048a171ca304917839a4a7212ad4eb122e083c1fe8f69299e11443bb84f927e2485423584ef09ae0c141c685c91e8a434c1d080092942135436386bb29960954a05931529c9502e2ff940b1c461f02a05cf19287a0d5c1a6940a84ab0cec12a87b500ae1c14337823b05263c5430554cb8b9217ec98a830527e227144e6861f299553ae10794cf29d313bc9b454e782ea171a48bc20f07fa3da4a67845109f61ddc27c93f1242a11ac27784d7060a0e342e4805900aa07340e481c51a964e94a6f800906fe528426a86c70d76171c98a9369122e4de4a72d3a329c3532c99053798f523e0248bc25502be245c30587b5286d245e30386ad004a1bfc9bc8916a9b3016419f4777841e533c27c93f109de11441fe84d7071a172439094d902761db43bc87770a7a50b45bd93a529c2539400383a0a9cb1c140e283310d5a0e84004837f0d9e171c101829f0c154d869d193f10e5e4d8445054e18a7a1de43b6813b29c2538e6ad8e4f800e001472754e1838a1ab4a6e54d98e42533c228820f29be00241bd94d8a9bf083c1fe83a0a9bb4e8ca698a590aee215c451872f29b728cc2448a18a97f4e8ca5f54d9a9421352a6bc0570266352c26a54d583fe21baa69ca3b149e2fd4524540783d6501aa68cc3b1a05533e10794cd87fa0e9a9ccc979273228daa65c72f1142226c42a8b0927c615dc99d8756a987282450c8483149d52fe5b78b2f0e5e4fe2a50c10b026603caa4ed0b1044d509e4d889df2116265a9f6c2670ded4ee6002949d240d4bf6099804f08b2133a5b4c451284e133a576ca3b14a2293c9f68a42841f083c2c893b915da1c94a5f8b690e8e1d3415b82e705d20ad416f92d3007e0fc41cc8c4925fa134c00c80170eda1afc19e82530dfe52825b4c20f0b222bb4a5f87252772160c18285c916d20e6c22892d3298203c415e88910d9e1ddca6186010bee1baca6454c380a6227ca4cc48d25252da6107859115da52fc39293b90b060c142e48b690c0217dc3028025291e3124a4c94c3067a37dca648457000e530426985331cd20af46e286cf0dfa035c89d54c9a796225c00588f7298f2aaca62cc771535530e9c188c70e4a07f418a86eb0d9e115ca0a925311b6232c44b800b1106005c329861b15f2425c791549998921c94195831b282e44b48158007229644c48f7800b0dc62aac7d5c1d30c8e186c7d54b69841e164457694bf27722da4a5c949916ad53063928ac706b2132aa5fc72500b207149b98d4b1892134c02882b701d20e64a3f54b9800a108c624484390861b3aa50d48f277f3124a4d538783fa1c9422b83990d9e08fc8594c498e4a11646244bd597aa23825b4c725158e0d64265845716af40b444f4aed96d22bb438e8747069a1d32576cb692772083c5ab94a108a20e745768601293e0cfc02c8d4b08862ad42a187ab08e24e1c382937126b71aec9694aed841e52841ce845107362d5c5b493b90b220c142e48aed26b60cfca5181c9038a0144a5d94b90a364efc9c889cb0dee096423881a90112008a9ded4a314a2512c37b535b87364fc49dc8583060a172418e935b0a364ef49ff9469275a4da43ac8533115a0014898929318ea002c44894bd8756327a9dec31d0de2449c8bec53326d12bb610794a1073a0e6c5ab93f116d24ee42c883050b92180c2fa8aed067e01448be851b277a52ee1768c9783f6325a8bed3b9067e01646a58ab495db2d5c10785f527fe180ca50839d07364fc45b493b90b220c142e4831d2972146c57689cf0eb222b45b293ff060a51a437b93690a6645f4002827711052bb60fb828315da0882a5cd4a116d24d6e9ad9368a943083ca509495296f18042fb8605295952d67438a44a967387c50254b194a6282c4fc8a4d148e436c51a54af84ba1f0aa56d3f129574d544cf89c712d23efc4e45391a9464e429dfd3f1277d51be503946f149d52a611082290d8e4dc426954a793f2127c51a54a5a716224c56890b9a172271aa51c0c3265a2942a50cb69292a527e7bc936ea93b29542998007000a4a4c24188dea24f19bc893549b91c22f5444f5499a812001aa4bd2b71b595256a3689caa927120c4f35491a8ea282a835c35320d5523e1f8837b073d52364e3864d13912d5e5b493b9041e1c845ab948b88a2511a5abc3230e42160ca078b570dce1ddc3b384cb1a961064a44c56114a952165178aab1459503e22b845910dd2d5e39093b916ae14f4a07534b800e00149a54b69a772083c2c8858316d2095419d805926e6352ca42871d0e9a134c084937101e600240ff86cf047e4f747788d7f073d521e75686f6a90b4ee45b4833b26e60714107859128f60e6c1ce8051290711c4a40c08f011a0beca3fc1c1007d51f695b89d2a8f726f4a3cc9bf28ef12044dd547593f2)) (q (ReplayFast.packedGroup 6 0x39ea713c2591c4d3156a00954d0ded1d963b2953126d233b409f838d0b920e841d1803b18aa09b69fd89cb285e298c130826d287643148df543b92a612344a74e9f939650bc74f90c51d5550beaa586f698ab14cc6a58537285e183462a943b09a531569fd851b2802172436386bb299e457c0f18171049e09646ba89cb0dee222c0e78b0918a950be378942f09a6458c686904f2aa305dc12b542f8de21b1ca178e91800a3a447318256a85f197c0bb942eaa9f271473d885115e642e2aa6c88d11162dbc5848755138a194c73d8a4494bb29745338982a99f1aec363819aa0cf036c47d906701ad4f8e23e8cc299df28fc5298cef27c52f96a678be4aa8f551c4d6554b911a2dbcaa4c9c51cf62732aa3ce9b0aed54c6a989368aa6f132c5ad82fcaa6705f40e7553199da3d141d083a307ee54b6266856302522ad2a95ce87138d549e450950598ea42e2a71cf4507420ff426554cfa18a31ba3b2c13f0e421d9435f80350a6a4dcc8f2530f89f22f7a97ac1e50d59479629e853f29c5413e00280f299db13bc5ef4b5b89962da402b8d4a959b215473d4a8397be0bf49d884ca8ecb04fc54187211e8a0e841d1860d00760fdc1fe91e525ea413c26580f3000a31c433181e3039e1ab40b887650f2e395c4c28a67139627144dd89bf19da271a541c7210dda196c3be82558f2a4da2107ccc1138904fe2e48305041e0ff412a8725027e2b34004845706f60de41bf94d7261e16441cd86010bee1814a758b5b0a264f2c5418039299e001c19e8e0f05b637dc28c93830a6610b421781c103a25414a57551393e62854247895caa0b53843ab8c772a09538632494e0aa0b1d5c4578cf30d0229044f98b9f142953863298a40a9bf532c65e94faa95f52bc4ce54cf804a1c94a7593cb09ae0c142e48317038a50f4a8982cb056e42c417386cf09aa2cec9c186fd0a36154c05c80d9278a1ccc450889b18ea2c24a658759295d2a0e01293cb08ae002439284d7060a2acc01f938301d2045408884f509aa5274a58851b0eb222b44558c75165e5214a5a94fb17ee4cd405c8a8322754cd64e9849313a14c3e12a8725159a115ca6b837f06f20dec09f820f09ae0c141c685c9299e13bc27c94eb261e4e8c5ad938329be001c6c994e10e4a53ac37487c10d9e10ac99a54dfa7064e8c39294eb060a17240e681c91e2a4f2ca70530f84aa1c9409f8acd08ae0dfc10794cf29d6485423584ef29ae0de41bd860729be541419e82db261e09240b6951f8536088a987c20f299e485412a8725027e2b3422b837f29d6535c1bd837929be13bca82833d03d613e427d80092a264c3ca9855058c0e0714a938f7d0492544aa6fc725065a54b4a9c8763083e001a66fc53308592d6e22b87252a721b9ca9b4acd841e0ff409f823f04aa1c9418285c929be160c2c885f70c0a3cf4228921529ae2d6ca759505067a0b6ca8f8acd08a21c942e483050bee53aca8f9215067a0b6c2778447076a337ca9554af948e27e452689b7143626041d58647295d54ae289842d11ce5322a8fc2012991541612a8725027e083c1fe823f29be160c2c886051e7a114490a8b5b09de54aaa75c1fd26b31bac3675335857a13525adc32d06361b9c0fa95130d9d09260fc816c847f18041d0413f841e34f4a8f94eb0736164412a872508ae535c1bf837906f6083c1fe85c92a0a295427a803f027e4e0c11f94a3270e092437986cf057a0ad426a943d069f14cc0034249801202e427a803f08ae1c9418285c90bf200945ad943d000e0cf429984d5057a070499a834f26b20922a1ec1c503812d6e27a8725060a0adc85884d5013a4e2c28d855301a62d6ca995387940e27d46d6c481142d09269c5953311162c24556943d1c1508fe1bd837906fe1c9422b94d70736295427a8009060a0c9c0fe90c7270e001c367851328d20274299823f049210b42ae80d50ecf50f46d6413f89ea115c004872509ae0c142e4832d06560c6ca9c800709aa0adc15e81c10d9e41040fa81a70da21d9c3ba9307085a02e48df809d0aba034c5339525274222344498b65165e2b44a508711027e1cbcaa2c61b13bd5416a75859104aa1c94a8f845729ae0de41bd820f07fa4da427a803f2a0a54c622b872509aa0adc0e086a52a61550e0fe82c6aa8313540858518aa7f120c504553d940228442418a3aaa7715dc42b8b6f114621cc33d8cc1149554e6196853d000d54de26a82bd0d9d54d64d682611325431e0fe90c6974b2e947435533a87a282aa98d2550382245c348952f885a001aa96c32d065e001c29e8661085954ae02c80550a86239c028552985b607ac0e0552780b24e9448b54d78276535aa8fc20f29d2547aa92c9f51486292450b8a4f157e548e65e8d34aa4328644cd89b50cd62582a4ec1f92939547e5f0820eaa3b1bcc36754c7a7fe294452194c71491546e30d89b0aa332acc1738e6eaa2f1c4430d95158c8e425aa89c2b50381544685882c6aa1f26ec24389beaa1b30cc4df550b844208a40fd809aaa1309ac55255078dde31b25e7c79f179d541629985510a9e245c003550389ea00faa80c2a1227553fe9e6872ea9fb28242258a18a77301449dc54f3a9e6282aa7dcabf132d502e1138221050e026a12ad40b04aa53e61cd947aa9ef12044df54f591362c24a4892b729e72a6c50154ef822a) (q (ReplayFast.packedGroup 6 0xa3474990f2a9ef26145fb89b8809301249b454b3ab162612024c0492966272aa5dc0af22bd52ce277946ca94b25c4241896e8093012438e876528f5511ea7b89bc8ecb11445ad436ba7da51f207cc6f101f21b3a024d4470eca172402485f50c060daca4a845113964ffc71390c5294952a692089c69acb112c662436b8eca56ac6b2836aa7230eac32995889acb272c22893911ac94e4e35283749acb389c228847126e2022496986c70d7635929c8c9cb218a389ea1d8f91092227a2530c0fd06950dae9b4876500920e7c1fb948f288e17d430195ab0b2204fc2e4836b25be29843d685610a3614cc4e793ff13961eb460a81e526fa0dbc32282592af130560028bd494c3273c9ff85c913963ab437b889315a24ffc2e48c15138d0dae1b59371099a14cca488a6105062fa40f2937d227a55cc1264be99cc6457c1264a618a3607dc9ff93f127b2272c11082591a0a21be32989c686d707dcaae4049ab56511c3b28be9294616442e4886f28f611441ce8e270bf2510ca7089cb14c64da4238937125a61b1c9c880490a3656a4abc88ad04c231d4a65404994c22ad46a5841900b2158c0ac836906d6008c024539185da0a5c1104e27a6d221bc2c885c91396273c2a3839d08a21174a5184a727220bb49c9851b0a6656a46a588ad1c4e52a29c8d3f1272227344e4888d112619245978cf3167a4bb29c9c39d29760d6455a524ba9424adca59486f8b924e4c2fc886f073a4da42289443139653843d894a308e2298428d95792496025452e4a61aa0a1582437d443139653843d894a3073e29541fb93d90ac2146cabc8a5d14c207ec4375393a92a0e744e59369139e1144a5193f12726146c73c88ad16ca4e4486293a0a7274e4ca82d5b90885533e28d8e79291754144565483a3a21592824d4e11a092fa6a2395ab0eca164409f94830bf24124228948b08e24dc45f492d2a917510ca7093fb27e217243d889cb29161b1c35d94cf2b624da42288533156a1064ace55b19a96457c7488171099a093c28d82591a0941261da8513291e0e7c1fb95b12092337c9b45049a0925682ad8c03b288653841da851327f64fc42e493d92b3646fc4e595b30a36133421691632b6156cea388d04ab631724a6794d50996134c28d904f1a0a05c412c824ca9ab1164ac65483a88e17244e689bf139e272430d8649290626ec6e689c2a907511c3b2813f0b0656aca3d948308a2183ca6a95b72b614bb630d8e1f157e192433c810325d956c637895b104a2449c29995b32b73106455a55b38a6656cc2b05483a8f61144a4195b7aae611c2a41c765027e160c2c894472b5651ec1ce84510c1e1bc4ad881f5224e520c02955b58c362732ad9c3690ac556c6378817700a207fc12b55ab80ae352cad59368aaa7270c4e39553137d56064e69581138556b609c95aca6274c4c52855af9866270aad6c131099956ae29b95aa9e0f3c1c50555a78a6e569c266548da91a1d52ad5d1a1099956a662b89c8aa1b2734a8689c2ab4f04a42b355a5812649daad1c1dd0381568600b80190019567e4ce827313c93c1678289deab3b11c42b591d1019e022406380190499566e0fb828504414af60848d0ca0930a2c00281712092078405692bcab3344f412655979376565624689beab271c8426784d30a7a352aac8ca2d173e27b2ac6c6cd0d7e4b2aa23d58d288d1d9e3b38a17140e563e242895eab1b14fc02b87211a96132c22c804eab170b3c4dc55899836222aa23d49508a21c84a234e4982123922ac3c3ab11262b448ed55858f2e0dcc348877cab0702944ab480d93f620344ff4bdb82262f6a9dcc53d2771560627189bca7af0dbc1b982a31b914ed66a595630a7a1e023b2d3d708b2013c3b24a83a76a25da3b2ca830e3a4f5c22882fd261e11641d2803b01e6134428d8765071a560c29a9580ab074f5c2288a5495af2b5c37b53d795064c3c3b2838d285e146c9eb85352a6e56069819403139627147ae89c8a7af2a0c987871d16b64f5aabfc9ad13663d744d853d7aafe2a0c987942f0a361d949eb557f95064c3ca17871d0a7a352caaa8ef1074555f61308279129155ee52e86f6a05300148145579a70a3412814d14b226240a494d55779362265c130820aaae326ac24489a695074bcc541556589a2158c09480f29d2350ac74853d7871a4f5aa15c171049e095c148942aa9bb01d400b53d7a6064f5ca0154338f0a558c2654a838eca4fc41c685c92aca53741d18b5b07462a0cab89432aaeb0584110557380da005aab8c6bb0d860e841fb954d8c123d149f8838d0b9254b428d85370a664c14893942d27f605cc2e38645288655343aa5433950650ca62acc55139555be4d683b913612fa635d86c7299e2fa40368018aadb0ee44ef556b83c20dba978ca6725e155a62258faeaacf15dc98455658eca18425adcb5b25a654c42385563884a352aab0d20114a1557e0618d04aabb089411393d906be0d742b553e98e624fa44504a83a7e20e342e48a832ab6537626b8ced29b9556e3908b5b25a611c429f937095071c84541555993720c244cf5557920640aaaaac4cb2a62134a3b2d2f30ec9554e2909240aa9b22b49f4c85527d1552e00b8250aa6f1c749698ef12a6304d49b847658eca4c3ca17871d1e8a0e841d184d3007639fc0378ef0a85f1c74a9b4ba5974a) (ReplayFast.packedGroup 6 0x4fc2c185f50bf2581c969839d01e203a401f8b5f248a0b9c3a652458e4a4bcca604b5f81e21c9486386ed208250cc15d85350e9a227c4488b5f0016220c46592f911523aac322861b086e4912b03c5f9004a01243928b570b06431c2fa8343073e523c01d8c490fda132c04e93b92c0e1d1c98687a50ab20ab406d8887910e202446f56078e4a4bce28d92f2ac0b1b04afe52f3a706431ca5185c9112e227c0058eab0c9234125abcb5725e53b5e76b8a46ac0753846514b5796ae012439296030e8e1e74b024ed7948257d476b4fd79fae286ab02c4511db1580e5ab8451074618042e49600a6ff29349bf8980ac03116422488911196494c470800b07561b843889154874717dc1d155ff832a073a3e5c00b11061f2c46d55fd80a2014c0279126abf7292c3248a52abf347fc4d855f78f5a1582af9cb9f2be557d64ee8309135d57ce4f889d11832268a426c8df109a2242af3c71113ba29049dfc2cf1c3d2d5e2288b5686870124392813f03f2579c9df834308a211c4862808f2b97224445484a1110d4e6e4d689db06124e6a9dfc0490e4a0d0c22893bf2be604fc1c68f672096023cafa86e90bf617fc8138883110a002cae58896abeb0d0c9df8f67011e025c09f904b08a2431402487252be633841d0803d07ee577c30387a702d637dc7dc55f383f2160c2c8839d0d9e1bf4859534183f20b649a055f1861257be30f89daabdb0e74a4e55eb83f20e92af4c89f110a002c7ae8896868701240fc8725027e0d0caf3c3fd0749579635f84ca86870d0c1d155cb9da2236aaa7ce7b150230a2aa5d54b04ae0a1ca5b517b942625c44ea917b134d4cfe501896f13a645ec4d2490793c24cfc18489b29087241c528476581de14dc26644c59406120c5094343809204fc3b28c490e4a33840fc85750b0616449df86010bee181479e8df700760fdcad882cb098a210c3da8b770685210e39281f90dce210a262c2cb1bee1c94670904b098a53ac1a14cbd915a31d4a5044c58e4a07e42628df70596412c35f8c4903f2158437f954b06871724a9694e127064c5465e954f1a2247fc1a183091c3e3ba44508c751555553e45688ab18ea2cbca508e871c3e290265ec9af136226d45558cbd1c3d54b69c18a53148e29344c089e51eaa191c0e98da4a77f012409f8765277d4fa64498ad126cb3a1c99cc9f1091a284a999c9b313c20c24a34441783f20b644278416a61f14d499c4fd5891a28523b2c1f90e4a0fc41d2d0b1058101260248be126661c7498787470e9a1e7c7ea8d7f0eca0e927ead3330e3a2f84987874d18760fc47ea84512aaa3bc2999cbe12b72012409f838d0b923f54a96954f0bf617fc7a283a1007600f41fe93332b56114423895550e1a554cae589cf2bca0a9c04489cf2746364c9b293e91399579679384cd0a364d94af1c6df133d572e374828f2b95554e22884712aaa35d4a2ec9c928b327144b489b9283719247de53339e8a0e841fe803d0bf617fc1c685c908a211c4aaa93a30e1a023c862945927564ccc14d89cd27d25174ad453e988a2146c55a90a100aa07c41b682cb27d14ccea0d9325266628ac4ba8ed113b1506e9d1941b2b514cce9928521142225c476889d4a65f1c3498a95531ae94ca6a45950d1cf2194c993517fa65e4c848bf9329266556ae36395aaabc3114423887050d765552aefc05100a6013c8145395948a28f4525897f13c64e544da55cf8d821bf4ae781bb044557761dc89c4aa5b01247ea845117c256e409f838d0b9233b47b3954f0dd217ec7a283a12aaa00ec1fb86c32a5a146c2998537224e57647bc95db9b26273c9b2d3652b515766363870d0b9235d4aeb93651cf1575e37495c72bab05dc127554f97c256e41c685c92a9e2732ae9d419138a27344e383b922fd5746ab990b6aacb522c3aa4fd587462f867ea871d17c2114427c8b5a97c33f5438e804917c21d1c3ce936ea9db168c5094fd580923f54ab2860109de135ca7655cf8d821bf411255659faa0124ab2845108e2573435d936f1ef6518aae6c4512aaa4b4c6a5805726e1559602495b90c0217dc302956527e217244e68969138e273c4e489851372193403455cb84a201b4aa55565aaca3f52ae4c44300ae107455a556588a24314a3154cf939e5384a45950ca96f56b40594fd5809216442c195b9027e3cf45f0948f007600f41fb95650d8e1aeca6792df1faa5724a5b53e7948a292c4bf8a1914124f9c4da55c98c0a1804147824f24d20dbc3d5936e9fab4fc430285f70c0252ac2fb93f10b924dbcae3825122c6552c26680ad0a364c544df94a91fa9571e37f82951f71533eab286bb0d8e0fdca478be10bee18042c895c727e200ec2e493d92b62089c110808700de1bfc1448fb9099a533ca58556587ee523c5f085832ac9571e8138ed8aacb00ecad593f10c0a17dc30095650d9e1baca555565ab5618042fb93f10c0a11649b794ab2aca1afcaa5958d052a3e6aae2c4512aaa11c2ae1ca332b832864245896086230c444c2513f930a44fc4dc55bf950215daadec9f32b7728bc2438a14ab73012409f904b26dd56dea2f89bea84b270c4de847f137d3b6676c89e9284a27eaad8c22704420a8404d55ab8d9a134c3f68d0ca0971b9c390879120955676a748be0ab130bb40e05579939e261481d89b8aabb1bdc13e94a4aa0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c1b746a38f5e4f5a1a7c72506fe115c09f85c90b220e6c2fc8399218e00fcaf595612946146c3518999149e281c4d98a490c36315c324908b233a278427182db2b460d3c51846a3a9464e2c4458b090d45370616d95a290871d6462b95f88d47146c62b85b5940a120c50a424b8196182417e837b0e4a032c289845709a603a43f6813f0732183c8be803f000e076c98c81cf057605c4121c6f32c25032e17e837b06fe1c9422b87ed09a6146c09f838d0b92032c350868d0d46090c2fa85fd04960b2c15d85b521620b641cb87b3108614cc00393fb039e05dc9a19547248916d61bd84570e4a134c351868d01d216d401e83971b820c0a2dac37b08ae1c9426982bb0fda0dfc91887b30a6616d4003424b848617f42fa86a301d21c9409f85c9192a092a922c9b306122782566c9db175226b2125d3830e4a146c1bf8457071a50741ef83972ac2431ca51824b127226645278a3b13ea281c4be89b304ba2ff49e48c7310a20c341698b090f9e343c3aa424b804a092c3d68559055a43243b3424ba9464e2c4468b6f0afa27bc50084931455090e074851b027e0e342e493ff159a0b2c15d8243248a2d7caa788a684871a8c346872508ae00241cd86030732584c8be90b1000e02740e7817d0486092c9368766959b1c9409f8c951599460650489fb13ce46045014b5f93de12345084acd96be1a8c346813f071a172497a917d000e4c6401f8397159a5582a26c49914152b369ff93830a36585ca2695ff2c3658743aa95b3115a2b344cd561da89e194c52282cf13b9586e4c9933b2b6557feaff95b326765866aa79428ac2f1eb42a155ff9326553c4cd5319abfe070297ac60d16bf16441cc9255007d032e17e837b06fe1c9422b84d30fda146c1bc813f071a17245af80cb0bfa4bd40fc82c1059642c417082d907ee210cb05865f0d5a070c2e386d10de2551c4be89e113660c241319318aa8f210caa38a6d94da099c135896aaa8f4e0c98c86f7111a222c5978b092502551c4f18ba91369551e37b888d16de551c184848d13a9582e00381ef120d4bd606585fd05fa0dec22b872509a61fb45af80e9027e582cb0b80070cbe586401e83f725ea0c0ab0cc0cb05fa115c1bd87250fda134c074837f16be17f409f960b2c2e001c32f82bb007e06dc2dac1cf0b6a1b3ab0bc533120e06dc01f839714a9582e0b6837f06f2582c01f83f7218e585c32f86ad03860b0436085c6ac2f001c0bc82c10d8250cab05c37f2c16001c16086c103fa05e4a1940cb85fa0dec22b872509a61fb45af80cb03f24ffc9c187250a3604fc1c685c90c1a45f400381e305820b2c85892452c120fdc1cb86ad0c8a1d544558b2f25021264500954f1411582e0ef81c08197032c17e837b08ae1c943f6917d0a85241e20e842b0d59032e17e837b08ae1c9426987ed16be146c299800727fe0bf41bd87252706115c26980e9001204fc1c685c90c1a078c48382c10596483c92296090196585cb0583f72461032e0f185c902e2073c322868f1a0a096412681a9296e032c2b55617ac1249149ff938314ba4c646828f5f8ca657d2483c60d03c64ffc9c1838d0b920aec0fe9443120e070401f83f70d5a1914a268d052c162972483c5c9032a06840e7836f0c8a241c52e8d0496bf03a43928457027e17242c8839b0bea180c1cc803f22fa001c0ef81c121620aec16d96130a864ffc9c186f32886009428d8b570c8a1ab40e785570486092c06c876696af2d7c3aa89f51486285c7af88ac87471b9c3bf42fd96ae0124a6082fd00921c9477a8c4907461d1c3c3879d155158564cb89b12bf2277c12d8344a5df28444f7848714550e8e02492ef16ae0b2c17e8343027e0e8ab09c5830d9d4d9e373878f1ad139de9c1960929c239dc3aa934f0db6553c51b4e77915a22ac42a8b2f27ee4fe2453d38326cd0e8e77a8c49071a1724444805311961c441d188e1114e002c80493f70c362a0473b52ef85fa2d5c0248725068604fc3a694c10e4a0e3477a8c4909a603a41d1904b0a7a172444488cb1152238438888a70016186c80488851cee2fd442b84e31146237c54788db1a76026423850098016186c38880510b9217dc30288f70cda220c3238ddb212e4022453c5c90c0217ec3c78885112223dc6ed861f07561b843228d488747584c9c18ef51892146c1c685c9094e2084465800b112e192430d88a72bbe39dc2ff83a310ae2dbc448888308ba228c439889925dd229e62488970b92160c2fb88a711ee4f2c9205613a7063bd428d85fb1892172444b88f72c231b6c920560f8db2235ab06c1ef0d59582e3d6937d0c8a341412c837502b2389ab04ca3f2a9e294ab03d4e10ea957a6331879725e94ee63778e90a48b293caa78a3a999f1c9426584cf07e203a401f4b5f9d5a341217ec2fd16ae01241a1813f0b92530428d8ef51892227c44488f716be030c92288970ca61c546824b5f802e006412c8261049a235a17ec049068617245af82fd0bfa3d146248ccea5e7097400e80a51245333e1c6889f1112221444180c304ee15f442b8cce85fb2d7c5ab80490e4a04fc17e92d301e24bcc9dc4df198ae19246f85433884e10ac2e353b9871a530428d95e8a5e71bb4a1992458a6a01448f242fd96be2d5c0248725071a0bf462487ed0996146c9dc95e896bf2d5c02487250686) (ReplayFast.packedGroup 6 0x115c39284d301d21fb449b851b06fe032c1bc813f071a17241cd8e7729d6001c215943b8f8245faa0eca05127f2854242895c8d6b0bf422b837b0e4a1fb42998007027e032c825938309a603a449b851b071a172449f8e770d6a18142ff93a327a74c54a4894512c0d1ad622b837b0e4a1fb429980072096134c074851b06fe0e342e494090d694e669cb95d71b26210a9cbd3152c0d1ad69c187250a3653ac6c986b50dd21b3c0fc939510864f4c5295395a74622b44558855165e15dc51e8a3913264efc4ed46b5a72e4e6435a939b272a0ee4afc5409a7060dfc2e485f7073253ac2899315292205f401f884329c222b445781cf18ea33cc0e881b729420b040fc8cdd284d39de1bf8379071a17241cd8397007e50142ff81db0a264c641658e76a80b182c37486cf057609240e08c87838e070c78a493f927e4ff41bf838d0b92321c7838a531cfa215c9c194eb1b261f7a643c93f190d41860fc9060990f0dfca758d9327fa4e8c9c1851b0b920e9c3d5838d25ae056491b85771f5e21446439356a7fb16441cc917da462568c01f493f8f5600241cb917d08e124de06589370e3a24fa8bac1e506e53a7e39086e7281124de17e837b126e4fc474f80cb0bf6180428d845700120e342e49405074e00ec73f959309a63f249fe9174a81314f429f877d0cc6001aa02c0cb05fa115c49b85fb0c02146c1c685c92ab62d6c4e793f127fa36b45c49548a303273c9f88d8d22eb4d244568dac926f032c3928937127f1e6c3a349378196180449f83a7007a0bf422b837b0e4a1fb4a0484d301d20dfc74f813f071a45d42fd86070c0217242a180592c1624dc0fc8f7ca2eb3a7c06585fb0c020bf41bd8725127e115c3f694090c0e0e9c01e816b027e0e342e48df71f924e0c28d8d8d0a8601640bd9181024607f43759174a3034d2445088ad0eaa4cec8c0865323e628b249fc2fd06f6115c39284d301d20e5c1bf80cb29d61fb4a0485fb0c0e1804004813f071a1724238893f280a4d32a04c53d26ce001aa02c5fb0c02146c2e495eb1edb4e6c9c08715269222b43aa961d2c3124fe01f87a9246207ac49f86fd06dd3a7e06587a71d3e1c743a34e9f85fa04fc0658e9f20964e0c2fd93150f4e14dc300851b08ae0e342e48f6d1d3a4ec442895489d3b0dec22b800908e2578408693711d3a24fc067815a9edb1e9c300851b1eda412c9c185fb262a0e345ad8d750bf636b445685c90bf618049a45403a7924f5e4f4849b12a54f2624092f1890a253a91bc9ef1402126c4ac50e99d0e284a74fc2fd0a6e14cc00380cb0f4e0dec22b872509a603a409f904b0bf61804303851b071a172474f8557246e0e9c01e90e9126e07e45bb82c1059658249cd933f22f61204aa789f6926f4e0c98a8303058207f449b93cf024524de0fe939b0afa4cfc8bd893710a143a69c193150f4e07948745237a7064c543d3838d072e00fc0ef90e98d5a1914a20934921d145f69188cf1127d3a7e22b87250a6e14cc74f80069edb4f7c2b54e9f8f4e17ec303837f29d615ac0be86a50d1e073a065c2fd01963a7c9b4837b099a115ca608009214245f491b80571eda158a91bd37108e24f828bec457298253e274fd36901960bf4004837b08ae42841364c55ab7e30a2136d2370ac5032e17e837b08ae0024065826d0e3a134c3f6940484db032c17e92f104da4da439093fb21ae146c1c685c918aa4c0ca0192b722f9315629990d706fe1aec3088721072e110caa6426da6d24bc439082fd01961c3436386bb27920dfc1bc813f071a35d4a4a85330a6e001c28d84570b923a7c9fd85c90c1a3154136825922a53a7e2fe8e9ea32f1aec3639196a793146c2e485f527fe52a44e753b1961236b4a48534387363b6291dc6ed247537ce6f989a4a5e30bf4065845706f6134c0048e7f21ae00ec5ad83a69d3f115c299800727f6197c74f8f298de23ca286bc39b292936b64378754834b36b450340cb85fa0dec22b872509a603a4065922b27620bf4392837b08ae134c07480cb2456069452a4c638c3216be32490d6834b032c09f82fd06fe1c941bd845709a603a49788c630e9a0aec1c6851b24564c0c6708009013a1fb4299800727f6500c2e4851b22fa182430881730e8e1b3c2ac85af039e06940d3849d01b650ea982c309130545f651d8a490c3245f2915c74d072e48aa631c2fd0e4a0dec22b80cb0fda318c1cb9409213e150a97ad2f52666294297ad3ff14ba4eb47afc6f711162c2438a8d051ebe1d62631c2fd0e4a0dec22b84d301d2318c06552f18732318e915874c8197032c351c53526d1092e0e181c081970bf41bd837f0e4a115c26980e90fda146c09f838d0b92032c125834f27461a8c98193430c22318c94b939f29464bd2631d30527464e0c9e990c72946210c9788c6322f94d0e2e4838d01d20d3c351851b26064e8c30882d72946558497ad2b722f9375e12482c08d471c941bf84570d46431ca5146a381d20d3c3088397071a146c98293a327060dfc1bc85c90d460b2c85892310e624f4c44d8b090eaa210c32286f129cd1a8e0748397007e0d3c308838d0a364c149d19383027e17243518dd7273e4a5c9e94dd78a36375c8beca3b14923d6e7ad85769baf1c9428d917d000e05cc0ed81cf058219140fe8d0503f24bc2351c1e70d4614cc00395a30342)) (q (ReplayFast.packedGroup 6 0x48c4469c37302b21d9a11fc1db019604fc22884fb126e08fc39086e7006a1e1446995b900120dec26a877301e5234e49b81db01960ff4469823f0e4204fc37387850c8a0e8c3c9803509de13e422884d70b9257ac1c690d329d64e8c97f9009143227dc522943f14794026a6f8711274652fc397885d10e622849bd92fb10064192469c23f0e4224dc37380cb09de11441cd96130092080446948c982c2089211fc0cb119213bc11f84f9071a17248bf48c9819613bc11f845103b60ff409f839b088e01243928ed701e212fc07780510a260ed42168dbf11924a4a11fc0cb09de08fc392936e847f24dc0ed80cb07fa180411f80090c0e434c7a284ef09f2485427d845109ae04fc1c685c909aa4e0c824916301e6015c02a93a50ce64de44e79329168621bc8045049a9d64124af5934d2736048c9a488a1198141263d481eb24620dcc1b782a71b9140264e689cf1cda53dc5d7950c9efb19843c086a10859393e72792069edb0eac8fe888a9833278c5228c1913693b5e26a82c904020d6274fc5f7074d3a7630083a696d74f2c98e467192ee27bc44c8a2a868748c416241db83b6032c25c84b507fa04fc33886e720960d0c55984f90f0e1d2417395b900120dfca688ebd227521de4b78a011f7a274a1a1c13f03b619c48258ed90ce204fc0ed904b16d6032c25d84b909ae0e342e48343274621dc9f889c50aee215c451872f264121de9d182c5059621dc2bb92ee90ef215c451873726410d0e065853d027e076c37384b9096a584c1cd8049068608048eb9009119519c606583fd0ce213e443b83a691b351744e74877819619c427c8b6b03b6146c2e485f7262a5244a7088772802559243bc0cb0ce213e45b581db0bee146c2e484f315663a7ca488605004a4c5400484ff097612e409f82e7059222dc0fe8e0f1cde027473486ff01ae3b5cade882510ed19c606584b907fa04fc74e86710a3223649b746719d3a4fd4065867116d6076c25c84b50b923a7c73b943b29cd3d764fb848714313c0e1b986ff06d93a7e06584bb097204fc74f4e9d8ce2032c1fe84ef074d19c65b581db019612e425a851b07fa17dc74e867127ea3c0c1cf94a926dd3c0e06584bb097204fc1cd8e9f80920b241008aa89d3b076c2fb8b6b019612e425a851b07fa04fc2e484ef09ea14cc29b839f000e52449c19397115a31d485c860527fa50225b5c1db01960ff409f823f16d61e3c74f4b6b8196076c30083fd074e13bc27c921509f6434c2fd84bb097212d428d813f071a17248c0851b09ae53ac7e982c903f233bc7b687a924623ae49514b5b8a7a14fc91d800683b7032c0ed84f3126e29525abc2e705890d3e33191a683b724dc52a89370a36032c26b838d0b9214d49c18b5703b64c0ca698cef090628547ae8a1083b724dc9c3946d01962d5c49b81db270e14d49c193fb07fa13d401f86b50a6e12ec25c851b027e172416482c527fa0b841a781fd14ba4124a484b57926e032c1fe83a703b61ad406585510a9e0ff427a803f03be1ab432f853527064fec49b851b09ae16440e08b5729864ec444d8c6a96af032c1fe84f5007e076c35a81df0aa2153c35685910382180c32f86450a6a4e0c9fd851b0b924ff41708b57288524dea7480ca85fb187c67e8c2883b7032c09f804907fa0e7c25d84b909de0b24100805123ca2aa2065c13f05fa002422b837b06fe032c49b81db099653045ad8f031efa3a74390870d282216bc2e48b6aa143270c86d89bc9efb132c35d86c70e1a5304850856307ee110c9ef80590bee18140bd94ab04ae093c14a94b69e072d6c1bd845709961c8435d86c729820024850837f06f20e342e4839b072e3c0ca58860b156a015c02a95ad0cde1f04128828f2aa53c0eae485629cff3c0c4cd4b5b86f6115c26594c10012428413685fb0e42172499749378e3a1d343a384d30fda3df415d8b0083b70bf40658457001204fc0ed893716b639fa8bbd0550ef939feac98e7f0076556c1d34b5ba0964d0a49bc1db126e0bf4065813f2a92016402a8b5b0a8516be9d185af14953a762fb936296b72d6caa4851b06f6115c74e93df274601549f8838d0b920e9c9f0803b09a656ac8bb85ff27a545de30586bb007657642e491772bb53a765ad85c90bee52449f8851b272e22b463a952a9aeb0a6c1104b5baa92015402c85432a9201641cb84430736015422b8009071a17242388b5b1d3a1bfc3d58d750bfe574a6bacd750d8e151c22e93f10a36129c305954d012e4e6445688ab115e21545978cf3139a17245fe892d25da28e2aa6c5c91aea1aec36393f10a3657649ca80931cd609446c995a89d3b3a742b555498d6a4dba41ac6eb1069551e2e494e7939a2dae9d189cf137e27244dd8b6b138539de215866e8d6b14cc29b800683b71ad417e837b08ae1c9426980e90fda24dc065813f1cee14f400381db1db14c660fc86ce9e0727dc504897f147a3c0c4b041db8dce0dfc1bc839b072e1b3c01f82bb280a076c98c81c10ed2068438254a986fe53aca54543b86fe0de41c685c9073653aca1d4e778d6a39dc76c54b59356138c4d245af93ee282451e85af146552c62ff917ea9530dfc1bc87c12962364c9c1838d0b924e5c45688ab10aa31d459794b529524e8cab38d42a953172463a9485104a3b54a20c493140539de35a82fd06f6) (ReplayFast.packedGroup 6 0x3554074803f03b6059c20b4d3d9dde0b02654c0cb158e180c00885c9195233b40fc94911a7a3a7e90686cf1c9f115c44f4d3d8b924ffc30193e919df5574a3e4ceda7fe52449c385c927d2521a654cac727fe1af435f86c10b36132c26780e91952059c01f83d311b6225c44f88e111ee22449c8955c99534e0c9ff824905820c14a348ead0dee222c5b28b092922324e9888757289e2a6c4988f2514890d4e522897f149e278c4da827d1549092e52189e1133226cc8458a9a849306ec18140cb89e213d401f93830c06172406581db03f2059c859841701e2239c164843d06a5076e3d693ff03b60c1418b8319062a51a49c48eab0dee222c5848aad0c8a3e0421e92f683b748c464d9048827f235c47b889f2a12220a065c60327fe17240658a4512fe293c52989e30ca6324a065c5c90022180c27884f5007e092406593ff216207e40b390b3044e166c12c856f2ae6092c09f830528d21bdc4458b0929e6120c50d8a130ca64cda09fc1f91952095c0789443205a4cca065c4d727064ffc89580cb114222b439982cb027e07f40ed82c0827f032c45093830e6622b49ff944321b64cccb0e813f2be657d2065d3ff16ca032ca438a43075627d20edc30503b5032e9ff8c7516ca521c0658a5097bf06ec16249378ade005a124c4d727fe1af4360859b02ce06ec1608305049229145278a53290e2c2c54d4249860a4e0c9ff946929ea521c399888b1612076e09f899d17ee279209fd61d1a21032e3348a428023172406583fd047e00442fb85fb1d3e13e4277813f0e421c94a73413f81960ff411f80110bee076c74f84f90bfe17ec37484d7027e0e342e48249126e0e8c3c287930c8a4e8c9b0897f149628f44f181d32a7524de11f801101960ff474f824909de13e42fd85f72a8d092611f80110dd2032c1fe8e9f08a217dc86986cf1e8a076c26a83a109de13e490a8f690bfe17ec26b838d0b9253aca02824905764e8c3e091d70382191433281d1270633bc024872f2a7628f2024c8a128b6228a008c0cb1a7a04fc11f81db126e1c8437687852ac616ac2d986650efe00d48e980cb07fa135c86b8bdf0092002422b800709aa038c098803f19da13bc36787b90c22079c008820302c25622676c5c9071a4fc48d34bdf87fa239c8eb8bdf19da114426a80ef1c9d435e09f823f03b624dc39086ed0f0a558c33291d30196479486b8048a3cb56748ebc457000e03bc26a4937819634f406583fd126e1c9402494f929d20e9a8d3d46d29a524de49b91a7299a032a8d3c0cb29d208fc2fa85f90b22160c0ed80cb07fa135c09f85c9291e0e7c22b84d5021651ec22b8009218e528c9c194c3270e469c20b938b111a2cbc55f85b4a34f51f4aae888d165e57ac80442438cc61e0211fc23f01960ff412183a697c3278416789988487032c5f084f304864dba8c0c9bd1e7b26fc74ec48512952f8679e824317c20dec22b823f03b6032c1fe813f1d3a1c8482595408497092c0bd4e9d81960ff411f82431e7a3a7426b85c928022734a9394fea2fb1be48fd4fe79aee2fa279ec243047e5252223cb9f13cd090e2c88583047e076c06583fd027e1c9412184471e7a412c1d1948f08ae1e1caa04f7d8e4a1b3425e82c8888f111c06584f3047e295276bc0c314861b8c4d948d390ea146663a881c888f090c7be87250b2208fc0ed80cb07fa135c09f85c9291e0e7c307800908ae1354085803f0a32111c85881f9260d111e22387992462079c4694447a37e5494a3893532a4a530c7f3947c84873df439285910b0608fc0ed80cb07fa04fc12186051e7a523c004845706f253ac26a810b01de35ec223868389e63b62223c10b00120274289802509ae172428c92e3088e48c48be8007085a10bc2ae80d31e06544c0e88cab21b21a0434194e11ea935ee85881f92b61111e9c1851302fa002426b809d088e10b400381cf03a24f9c9c194df201222844528c750f8e4dec167952d2c2a53849e14447804a135c217855d01a6544c2238cab94124f2450c4447a706537c80488a1114631d4679937b059e54b4a708d7a84873df42c8823f03b6032c1fe8243156613fc27982e71cde1edc8be8725291e0e7c223845706f2144c26a842d01de001a121c72501960ff409f9267047e032c1fe80390a323df49ff872503b6135c09f85c9291e0e7c307800908ae144c76b9383048603bc8c09387298646fca3e900904e632aa8c0c37900720ff491893fd03ce001c216855b22ff15741b950098e661cbca7d82cf2a893df6392823f03b6032c1fe813f0c02180c804948f073e00d41bc86ef1fa63df40be810b01de001c01f866303be073a804c7250b2208fc0ed80cb07fa523c1cf800908ae1354085803f0486402417392551cdd090e2c890b103f2502c12150db90ba2b445978893290e4ef44cc903b13c141263d681eb24620dcc1b78159055d402611f948f0e4a032c1fe81db073e115c26a810b0c064ffc2c884d7027e1724a6190092092191489590db1486120c501512b942e3ab48bf50dba1b62b4444994872256281a8bfca17131a27547f3c6f71fce223286dcb9f292627d2824d38301960ff439281db08ae1354085803f01de0de49ff84d70b9241240e082cb0e66228463a8b65290e290c7438a50a17310f466f50498d4a077ca97500987fa146401f87ad03d6))) (q (q (ReplayFast.packedGroup 6 0x3724ac24aa58d7a00d4350856f0d96180c2e48aa523520b2407884c70032552a552cb950a7e14f402892068d4315bc30185c90d420c14195831b1a4a14f45524d25865e0cac1968005027d2a9676b8053158e135c1a98aa513c248344cc4aa59d5a47944ca8965154a260a64ac7111a491a8635e86a3006913261eb8c4889870e2c02842b58986180c06585c9056a0cb4195831b065e1324a5c8ac689933da490342b58022166c15a81f90986032c64a90b105b2086c97a86a108060b2485883d105b203c407784c92a0e48ca97ac0cb059203c40778f6924661bbc6b48be8a467180c2e4817d240e198c02881cf07a61a947cf52079dae001c8159131240e47bc896889127da561c47042b58022166c261860302d2180c06581bb18d633a47b482b5027f0c14196832f027d3da67b49416856b1a8c15a520d93661c445fb804d1141479637b8711111a2cbc5fb89dd12d62a944d051a9806a3a7e25d82c897ab14f48d4413f800e04fa261c0cb04aa130a3eac48f1f251bce4fb83ab1431130e008859b09ae180c06584c3149e1bcc0b38bd5059642c416c83f9199a228463a87d5065a0cbc0f79311182b198435647d583f2032c1648c1501e21b4474f46f38c0605a430180cb036a06ec3ea8b4d0de631ac196832f240d130e008859b0986059c9d24c1583f2172416484bb01de1e0432286630cc2168c8984bd583f20b1c07484bd007e1b3c1fc82c1065a0c6c3ba960c8987180c06584c302d21f5630180cb036a06ec6498c6b19d21bcc182832d065e04fc003866107aa1ab420d8ec68de72f7c25d82b48987180c29a92f7036a06ec6358ce91d560ad4182832d065e2d348f79131154a40aa15ac2c10d8200d20d2d5190e8d06561738ab28197510c8f285c9032a1b2c065920d01e24cbc16440cba3ca032c0d28d9d261906960ca856f0d92032c2e484f30e8e33843a687a505d20b9c01f81a5056e4e748e184cf07a2146c60a832725e906963658b9517a906568f280cb0022166c0ca93d302c627d45598747261a1d34174803f2722227c22c8ac7256a06920cac0cb0022166c3ea91e529c24ffc2e493d302c606540d08ab30e8e4c343a687a505960ba401f93910de60c1415b82b52466146c2aa875b080622b42618c75256a532c38a95b2a4672b1c97e8b2300a2005c35f92328de74f841008459158e4ad436786f327be09329f0c053009e01444448be92c1d4e4622b939107a615547cf53d3a3ca183a9c3c30528d1492e18282c8a3cb032c84f93689ebf3ab47af50df9d0e2b4c0254d9d89f2295a635c20121bd1f5667081671565032e06593ff0b924e0c6358a5114a60ef44ce81f90faa15bc2c288971b3a223437b82592402023c1124d9d9eaa29345978869157e3a0c26b83c718911f569ff8a51077a4e1c4ce43bd948e29343238f55128217241de8b2f10d22afc70f93bf1d06040c1f187d50ffa2aac5688c75112621d437b867b04ee07521dec5c910ba21cc2d08679077a27e2694cf55149a2cbc4348abf26c23a0a635d38301964ffc00885c91b3a4f4c694851b23ca4e0c28d960711562cbc4568c750b0a1b240fc94e10b92341412c90b3044200f41658c6b08da492a694c1f929c24f846944bb197621d5a9f0c6c903b62f529c3c011270e166a9efc0ad0ecd31ae0fc84d70976485497b82c718d64faa9e9cd9d0022166c065938782ca183a9a6d21508e9076e0fc81da9b3b4e0c06593ff002217249a68d9d270e4e6628d9607115a31d49ae91fd266d4e1e36594e127064ffc9c38d299492293c9068b95158e0c1426b8d28a70f1b2ca70938317aa2e54563830509ae1d5c45688ab18ea2cbca5091fd256e06648044bd58ade2f526ced34d019600442e493991b3a0c149c39468a7874d8430a5387a70e4e9456393c3205b115c228902ca7874e9456384cf099603a4077803f07a60f440289306a7334e0c9ff851b2c0e22b463a935d266e1144236859b02c648529aeca4313ea292469a8a16a66f4e0c28d9607115a31d4a7085b526ba56cc933d2b7033136769a680cb0022367436682010b36058c0cf819524ce227c99b9390a4cf1b349cc84cf09aa0fcc933539984021b3428980e901de00fc0e7939907a6132c9d2d21527494ec622b9391899e132c07483d3007d4cde90a92f728dd367699b8a430196292452794e127064ffc2e482c10596367470f538b89ae1cba99bd34d0b924e2c99b82c9058203c407482cb049200fc9d8845727214ec644495a12c1d4e9697b8a56a73322440299498a7230f4c26592f726d14e2e9a68011270f058c2cd536189ae0f1c265534d8196183a9a1d21508d94cde008859aa65f0c14a635329a5ee29525efcbdf02d14b3e14c92cea62300149035307800e3052981c6cd059142b60fe90aca5ef13c4a8152a3860a0b12065d4430196146c9c193ff0022172492a91e4a2eb0c5c8ba5255a92e47f6228904914c943569c391fd1116435499c51fda94a1bdc95b8277131547969208a428197032c9b451a783f211440ed516782ce52720edc0f103b62b1a895c201172907663ec87f903b1436e0dd92148197032c86bc45100224126277846c9ed30f540294ca987aa001a649c03d22cd032e0658a54882f3ab4a43888b16ca2c2464941db89aa0fcca8840cb81962b1c9c186030b9232a4afb843f087a) (ReplayFast.packedGroup 6 0x36b614b81610351321663882010d9d295e52b89cb0b92295c38a8a4327fe32149899240990b427c92a4a57819649549ff85c914ae146c6428a3719ca22b463a9346990b146c7159401292e114427c8dad115a2154642846c9c57525c22884f921361a54591c01108d9295e52b80cb24aa2c8c9f38e2b08a250bc34c4e2b893238aa9f3c9bb14af495438e80cb1646295c22893e19e8e132a52bca570f42426a672c71519c94f7e62488dea70f27a429089eca4ab032c2e4925514764e1c52753d389ca18a46a1536590aa2bc292ac0cb16be4d949dd504988a2412492a53658b92214c42e9364a77b0b840b081f904414e9602983d6a73b4bdc2b053998f5a2c6a9c8c2a302b20dda9c4c10f0acd4b9e0fc92e7007d4a8e32992a2a70f49c4521500ba0164c429aec70f11423774792534d8cb20eb42d0533786520c9c988533380be01841a451ef800a47ba204c4090b414cbe61d874ca65313c42b052fd87da15da97ac4f1080543fe16990fea54b11448244c858b920e34642823e9bbb44046ee4393872618a42bb52a38e2a4f1c3aa527190a635e28cfc7a10e9d3a660948d9d820a056a6bcc85d1d0d29765fe8a3691cb21a45978cc126c22a72125cc7519e6417a065c0cb0e4a092c4e548b3a33e22ba24ec03d24e1092e06587252b2d032e52e824b093a294481680cb05de4a8c96c829702ca27e411086cb0b36237404b944c819729744e78a5d14a2092c24e88e5149a291c3238d790f4a28d49ff85c90196185c46e80e91166512c583843713f1163e0478bd8893b29746ce89cf14ba2944125902d0196237431a858f0c6e4794a4e8a0b012212744b14d9d94ba27949528a4d14a2291c9ff85c9133a3a649084a5d94ba36744e552ed850e1d9a951d2a50c1d49164f88a41185a28b26ceca5d137640b424c848d23fa27ea682c67b12d2074c4dc4b2389e6367252ec24b0196237407482e923522972556c0570a6e355252ec24b0196237417484ff01d24a9430b902d0b92550ca7093ff14ba29244fa8715266623a451884370cf221c458492a30ead297638a8d0514ba23a455688ad16ca49142288a56955b2ab459196069a0b1bdc5858d04a56f21b44574d05a9c234145568b238a360c147128b22a54b092c9b4862b09e62332933c0ad002d49562098c6e94e707dc2cd82250d7a15bcae8441388a229ca205c40b082621d4928cc750cd1493620b92151e85491637b9233093e1264906846d09de264413089aaa467262413089a2a41b262c13089a4a3cb114404b934ca37f09dc1408946a1ab114427790c48497092c4e59255205b163411f4e4f84ee387e4b6848d12e1373e9188dc8877b0dac8ef870f148a26d44f1864d23c50dae3ac87552bf21934afa424b8496032c2c783bd06d64e0c30b93ff0c1e510c926959b07ea10041658c491b9e387c72784ca9b9f40b428d9607115a22ac63a8b2f0e6252821b5c3bd03f2092c065858f0b1a16042e4860f1b9e46fc31f83f508024354a219333288640b428d938327fe210c58593ff06d6298a816cc49205a132a8dfc1f9007a00e493882e1293a0a74635809b21ab1144a8e4aada9c22ab2804c2db05812a965558a42877b4e0c12580cb0b1a4ffc2e4860f077a2a94a21863f07ea10049cc85c90996115cb00469988a211b21dec24b0d32387c065858d0c2e0ef270fc51b27fe29245288c57115a31d49ae43bd8a364e0c9ff85c9077a294c4cd89b529c2098468243bd8c1e4e0c9ff85c9077a4cdc228900908d91a6612580cb0d3218fc1fa84011892132c22b949a8d33092c34c80cb0c2e172416d8e1f148629245278a512706435426b93871486292432389f505821b3426583c70c2a21ac50b8c751a69435683a8abe9c3f032c12593830b1a185c9ff85c91c3e114423684ef1e42538480489f7133626d45258a3304c210dc5835009a7fe135c277872f1142228c63a8b6519e61bdc97d8c6f1d0e494270fc6990496499c3074d2990d2185234cc24b019616342e48699154a18fc01d83031a51306645688ab18ea2cbca50937b151e532a552c1bf1a511a66065824b2706185c2e48699154a146c60c938327fe172452e86f711162c244218a53077b0ef44ce4d29a7064ffc25381fd0582510c18294e128d21d5c9b488ad115622bc2a38c75165e33cc95b91fd2942281448e92ec954b4e0c34c8d2908a22a9460cca49149e2f8470f4aa5a7fe297455286f714a62c2c60c4d29a7061a649ff94c30e622f8452e86f7112646fc5688a8f26f52a969c186992012135c26583c727fe297437b888d10d234a4a7086148d334ffc450889b16ca2c249de94e10eae55ec676424b8196163c2c686030c5e18b431d86950d321a5c074824b246243546e48aa5235307e41634dc983fa4a92552d23101d22a9409d83171b92114490a84d31f4e001c1eb4dc98a364e0c9ff85c91b914356074841726525222552c36f06e6054c157424b81d21724552824b1ebf07e4a88424b8a3603a430b824b2a8600b40898bd927064ffc6e4d0d52921092e9c193ff049633b475686f71ebe223452989e5133a34965978a8e99db49145284aa58d2e1a5455281f9293a53bc086856726d1105e90a8bf284974e0c9ff938906a6105c1254aa581d22a945f98cec954b13ec994484f8d42161435e80350a6a2a9416c884f1526)) (q (ReplayFast.packedGroup 6 0x4c545cf885d15a22dbc457875729e60e4473e5547a80a2e7aaa2d44f1339550632989f8aa774cec51f4ac7aa4a18042e4878f0dce1c841d18bd50ef61914331868500222b1c2288ab309ae13dc27d8c4106664bfc4e389bf139a45c4450820ea2e331d4a9d4d47953a2712563d5250f1e1c84373877b0cc619145ea83a30c0217246a38ac706664aec8989293000a1b84448888511be0eac1c891709a8f180432293f10b92351caa089c69a8f4bfc32289e9143227ec50894ed0c3e0e446a35541a5fe4d543ef8ad12a772e7c4dd552f836a06ec1b9552d88a213e419b552b8c6a13f43a3552784ba2662409c4cb10261352a92d5971395540e1918325262153e69a994f59dfa285a682cd05139153c64e98987181e2532a5ec9c7139226eca5e89bea7170594a784b018e421e2c27991fd0ee653d435f8459188a1dfc580938b229953d6279878b066d4e2e21284cca5fb284c3238a14a4e7191c40e4bb380ae2eca903c05700120f5407984d4a3fb13cc3c5900d066d469e1f492fca09f0a1c05950398c8e400e30d909713713d4621484250716014a76bc799207133be1e9804e987f2afc4e44c138dde49cc3c2484fa7861cba350c12d026e0362251d1650e5d0d4e002900311090ad60f3836c847f21a430a8647139106966548572827f00ec2008c52806b032c35180cb047e0d4c0d286030e4230fc251813f047e00d44fa8a4301960d4c2518a17075606943908c3f1dae293c301897d0cc22f5480686bd056a1c4430b863b23b603a442e84cf165e4e2a251c0cb034a304c06581a50d410d4e01a89ca8253198c1918780806b08fc0658035034a04a41a941a58e4218ac0d24353847e00d40658721187e180c1a98c13027f128c15a862d0d0a239c09f87808947304c0658721187e180c2e486bd0ade213c6b48b4d0636128a609c0cb0e4230fc30185c90d2a1e5c15a856f109e2d3419684a3800a481a1a9c5c9019608fc30180350e4230fc25180c30cc21a845ea8781201a1af4182831b056a33bc30b863b111a03a459784cf09ae334c1a946a181961c8434a82b50d9215bc35081db00a52d36390832f2256013a251c0cb0e422d3425181a58f120692251c0cb0e422d3461f86030b920ad4350884f0946469c18d832d065e481a5a6c62f0c7603a420b44a381961c842b786a1234e014a01ac0cb006a04a629a8a64806b08fc301902d01961c842e48c13006a1af425187810d0a1a3c348859b23fa1e0433086630c8a1afc3908a6502524bdc8278b4d03763d42827c0c319de224c56894ed29ea26ea094c4cf0ace04160948105209d53d60618b9f138d503e10689849827032c11f84a318262994a7a83250646503c3908b4d0ac2132c21f843d2a052d3639092f709ea13c431781eb169a3102a7ac0c30c061724677889315a226ec4df89c701862e129f0c48d13754dc61e8803ea30b0fcc26a4c13847e40b48fe4ac78e4253e2251c4a301952ace5f98bd902664dc211fc0cb29ea2acc9f080cb158e356c11f87971476293c29a935329ea1c841968d690d82461474f86bf18264024320951d87fe11b2609c0cb0e4253d456393e11ab60cb411f87971ad21b0451d8a4f0a6a4d4c8c28e9f0d7e2c8a11fd3e1019653d45638d5b065a4d4c29a8a4f14761c8460981f9230a1144a8e823f07fe0e928c2c61f0e2228c48c28a16982727845278a3b0c3e1c442e48ff713312b1e9f080cb0e4253d461f8ed7149e290c51d8ac7006a1afc6ac8c130d2a1e540088a310e22187ca8e9185940e112c8c2551da7c2293c51d846d0b925472563c0cb27c253d45278a3b0e420cb419793110b9254745638f68aa3b135c8c554f5a7c2272a609c721006a1afca7a85c91825546639086ef06660cc45ea9310aa170c948ee525d83fa49725e1c6ef178553d6a7a885c9827304c3c054f58e4223943228780a4bb0cac377925d2409489e0038884987f0caca7a4ab3a44e2acc31982e7187d49ae377926aaa1327dc5c28a18950f2a1c3779508888f280c22389faaa13015c02c8661066a1e02620d04f000e3102a81cca907ad53e63778bd529f14f86a4b80cb26d214d4390845109de4f82a7fc3310ef953e6377877b006a198c199914aa9eb1bbc01a54ef80da02caa73d581041d534e9b88474a3cb00e48f254d18d82088aa66c32f298f001c00288dea987327472954bf89f2114438e874b0e8e0b9461d83ff07ea55545ec54b7915a31ec561482b90562a6aa58c47129521a62a55cf2708e152a679392d2835306ec0db81a8a34b4694908947c8a33146445654a5852e0bbc27c8ab309fe0584a855499a3ea4852a49ca2f09122852a44d3bd242951c61dc8a2ea8df135c457856319e610bc33c4f5988ae11647ac546984c208c252bca2d0912284a304ca2b092a2802065ca5701961822a2ec273128d516e50283b91411513650a83b9143150ee22884f908d950be6a2874694af295ca2154178f461d3c1bb81531719502e26b8cc0a7131a5c9c48b8c961f15f4587911c9df704ec77d5409801e35e2715c71504ba38aaa02c85310b94ffe0088402a7fb0b6c91892f71c754fae1e893eb0805314e2658c5309a14fae342842ca7d31c7427c8bf10e8e2e346a2810925a62f629f3c44b1349495631982f10e9d36fe0038dbea48348c418b83729c5735e4231cb6f08c5) (q (ReplayFast.packedGroup 6 0x4164ac0829b054a0c4289fc9cd227e5404ac0d2510dce539e07987069973029465c47c9814a1f2289fc9c720b227244e291652b0244fa82cd2510e421b9c3c7876307462f54331950b139a270c92887210f1e0e8c3738bd50ec6198c07987030c8a4fc4a7395d32bae4bfc14a9058abaf574c97f86e106664a4aae9c721137a574c14a8333092e3e4aae9c8a1066a574c3f08133078e112426a55d39142228c3f0886d2ba2112c54e8a10aba32a745005471946628ac51694711469516ea2d8a00ab931f8479255b984e2020c604cc091e4956ce2e7954ea4a349444e355af837600fa928c9cd2b024942629c06f020e026a5e7c2a90e0d1a0e2ee897681e703cc38e868308a213e4460c4712b9a11b2341c0f32a4a2f3c62986010d061c743c3952b1cde0e8c01783370e8e115c46e88c1229a04249a855ad8e8e1d2c6bf81bf0c7956ae4c59179a2f22632ad3c9c512d23ef44dc5561942227547de8970a84318644c9486190c2306a9c4c99312ca36544c34c1b8012116446084d4979f5494079871d18a62f3c3ce84f3188a54ac3a388dd09a304240878d5509a210642b34bcf81e65494629871d179e180430285c91392271c4e7864d137e25a44dd89c313720eac21b81d3183621c434053638e3a39bca958c3aa073115ca104c53aa4a03cc38e90391db21e742798c450e8e4e240df8bd11afe18f25e8cc4509e61c745e88b1515c60fecad38c52a1430e0400d503981e6549476c813f8e3a1e742798c450e8e30ec1fa83fb2b4e04fa801c1d30c3237c2079c0f3138d3ff62408a0281e7273407993632a4a3ff48169003254a1a5cab086050b924fc49af89c92072549439085c9137e267c4dd83ab21414d7e4cb899113124d7ca655363939a54947fe86972ac21c84a86860501e617249f88985139240e681c8968a0071a5ca928ffd2ac203cc302936320061c843c8954720d2518aad1c25d04ea2522801c9cd0e42543437387910ef619142e489c927e226148018968ab434b444b8559d958e25b4aae897091e323c47b753638d2e4d8aab0cffd205a5584952936eab131eac0ac82a723f6015c86454cf875645528a2c63900213ff64e68ffd138942863c98d3b0746252c18280a504be47e27fed4cf1ffa42844df87210c4a45142e486e11376270c21b86471b622e7aa67c6971391451622884ef254a2da47a287ec9ffb190c4e28ffd25fe428439095250dce1a5c2e489c90c4a26fc4de89bb07223b64a1f864522893ff685087212a4a1b9c07986972a1a3ff43c8877b0c86271432289bd139218944df89bb1a9f1b846a74ffd939a27142e489c90c4a56044dc8ffd13095066a2683b928b627cc98d8d4ca5470e447d751f5942a281424089f2a2e3506451f50a18d2e4fcc4e64de9949619345294a7381aa157c38246439cf6282211fc1dd039d06a65058de9143503ce850845101e640b423686430e4229cca92869703521bfc14d95468353428490a80f3205a059c9f884f70c861c8422891e514e61a5c2e4823f011e561c2b792070b360edc30b81a91d8d232663a917129d9190e85080f3205a4a9434b85c9299d08fe0b3927d23ea166a079d0a108a2549434b959d053e4a8c390864308da1a5c8508a732b3a4a8ca92829f0e42190c9d193f11192479437384510b9213dc90a84130046561c90383b701e61b2c1c581a9878e4bfc11f885d297903ce22886cf2aea0e240d484d502fe01540795587809e014c0288c40aa8f1b9cac4464388a2190a951ca7321421a5c2e493cb0c72004495292ef2642561ca7092a32a8e5132321cf4529c6004426583970c8611ac8fa48c98b1e07ec04788c92429567634b860aab130e8c3bd8bb322994d0e9928b6a94e742842289525051207dcac4902d0c0a29cc24e934294e716142c08a72ab1307dca9286eb2142114434b95890e421b3c31c801123ca15cc409c1f70dd61c84367920707124aec4098b42ab1318e400892a50b924c8498a92ef24e2561e52689f91436191caa350a1939a558439095250dce1a5cac390a120961e443bd914d204e2eca850c6972141561eab095250d2e0a2457790a1937642844e455618d2e1724ab055858d7a1afc36086bb0dfa1be424e92f72af7132cab3c561083255961f78442aac3273c4dd93f1262a55844df83ab26aa4552ab0d4e1142a4d5c4f9955d998a2e7aaadc0b700f9554e1c889f8aa9b06d40db8226a833282c4fc8391283138fe71f872ea7e74fcc4e75121a24228ca913c005244d54363c990f2a7e757744e44d27947228ac9848a111a4e378a833c0950542419a9c9cee310b94bce4b789a513164bcc4a853658f4e181c01282a702b203642b490c9026e4e4a7b5c48127e52e960ac80d9219204dc1b84ac79ed625c234bc9c7139a1a5c34a80112a4a1e9c5638601174a114423684d724a3273c107889b1612194ca864fc9a4a2228234bc9c7139a2b1c4e785c92a4a1a5c30089c52546194c7e452a38db64e1c9514fc98db626fc5cf8ad1115e56ba6b2d36511592e96a928601158e3f244de85c9138a26ec1c88ba48d2f359422884ef0ac211b434b80109acb271ca928601158e17244de8d651cf7286424089f69acb26ec98a89bd27e239ec51f8a111aca4d1a73dce7b1379552e4508e069cf726fc1c88e7b10a22bcc1d58669139d55263298a1aa9e7) (ReplayFast.packedGroup 6 0x59be39286e726ce1e3c5ea94cd298e14fc1d14c4b8dd607f46254db1886e34d42ea8db0832b1c943a381950e9159b6196832f244d44ce8998a12acd70cb4197912ca99b0cb4a66560f8e1e583ab34d4c72ccf4a4c2409642accb282c51a8f0714a6138c9c18e8522d953ce4fd8a0313a628044d28e0113ce0c242e794f2a89b5134508556faade26d2a2dd45b14155916ab689da9ab71e5c390966517aa356ca819644accb1c843cb877f17aa540ab31c16502ff06cc0d781c302fd4b3e0b392ceacc331d4a76565f90ba476ab2ec7210a7a14fcb2c91dcacb725ac86189a0acb31b9c1989646acaf172c4698d94acab156486456538c0e5822b25d64b0e015946380870b0dd60aaab27c5d5151559363d58ed302b20a9c30380252192036c06c80ad22be02740f2831d17b5592e010870aac7b078cb1e4d6f8d5e35bc35456498dce0c8cb23c78f2c8b198c3be5643800a001c448564184e22522b1fc2a91b7158f630386a8ac771c74474563983761672b1bc14f0ac9546639086ef2a321dfaadcc2cf2b714bce37092f298fb1c5463e48c188a223029c7c751271d01ae30c806aa87f173ca1f50cd8e2e4332746c79d1d1954de1009536a50713e4941563582764b32b08c7152c211cee39d8e0eac67173c54553b18e4a4ec2939c7252255430e2eb927297cf0b8c86148e98f4a23a45f38b14ac531b84117555d84be303a6eec70f1bb901265e68048a5e7173c9794c7da5fe31f241fc063107d37562b78dd4a67b1b84aae4e2b8dc638aa421c751108536366c6933ca71f4c549c74ef98dde3be2035c71500d50d8e1418362a3771b6c8dd535f8b3e4d7a478c25b11e14e5e3a89396a87f1b84a1f54eda5fe53b2ae3c28f2b8d50469c19410a61b1c7c9864b4184ea2d02902c6ef2409433636e90cca07b030c81e4b0781862c1a9b2d3651da54ff63d693fc83b301840ec56058dc2168a915c71f2455437e13790dea90f030ca4355378d9658129dfc711277d541618b82c0a743030c9d0542b80aa50aa941d53728752b5e0618ad686d30da4a825029800e40a2648c0c319211d1608a92828e771d1439d520b807a482a485c6e51215497636e962886a7001c1a94e9f8e464972543c789150d12e625c8e9ea69b1b749a651d78e4a475aaf5c03d2bd52d6e3908b5aab9b11acae6547388ba51ca9f6c0c327d9535622b94d4a54f4a9c06a51db8dc6476a90dc2df243558c636f91e29fbb030c7ee48bf8dba22fa000c71d00013d360618f4ca8d3030ca344ce58db6339276bc53b1dad36b60f38dacabab1bc4aea52e78e4a4b9a5eac72117a93da63908f6896af1c7c5ab54078c66501aa5cd4b921dd54e609d95389fff1bb47ff52eb8e4a4baa5e0c6ef1781474e37691d2a18707dc8614f9d81863e72779c71f1de51bde06186f694f3030c53c55ff868257fa92ac7a324a904a63cb8128a3fb14d48fe552b8e3a54aa8cbc31d232d31ae3928c6a94cf081453354138506504a713c6f51c4d58be21383b294f71bc453d528b8e3a4a2a670c71f19c10f861f083cca16b11ac85a502f8dda40ba7c5c56d1f154af615d92bc9b1b1d446c6402d837e00b2b16c05f00c20d2ab15c64f150958a62908ce4ac4f18ac3a3560d8032005c12954ad8d92115c56c4bd189961b3c1c4857289a30fd431e4311862213443ce960d295913461888ed9027f1c74279813f188a1d1c0df8bd11afe134417c56258dd61c02b10c6b11bb21102a12c0f30e0137966f289fa9bab16546ea838a86c70594acd83630365448689085dd0baa25ea890c9f30bae25b2188c0f3284a0c4414d91212c3f1eac385550b87ea1652890d50b22422822a85c9bf01e65094188950b2c3e0a6c4de961d262a5384b1089c2ac47175c4ba5621889639b47598c32ac3f03cca1283110536273cb0ec6e70f261c0a188d42501e60c44b09c6eb051e1c1a188d4250622584c4e6561b8c9a112c2ea955cac2726fc07992ff1da64d544c2899f1296421412f80a51bd52c9e041825f164d0c4618894adac26271a188d50b284a0c443738793167252b2a85c9c7284a542cb09c9c3137e4d544e785211a39551e405866aaa171ea43738721074604a45ea950aa84b2734079961312260c44a1296132a8e586c98a8e6d138e4d544e7899f13720c244e4864d0eae4214455561b81e61e9cb0b9462ac3327544a6848f13a1585e150870aaa8f03cc373872120961e443bd913f039a551cac08334ac2703ccb0991812c2b1bac87d55c992922404ae45613ac1a4c54736891126aa26e44e78985133e583e18495c984b65722b06d4250f22446e079911a9b3b159c6ce84ccac17251c4ae80691289551e3c887212a8d5826154870aac031aec35f86bd099e135497b948f0c5e1652affd05904ca251aaf9c94712c62404ae455e195ba18ecaeec1b50d61576e63d8e42abb31fdc43d55d797661e12ac0c7210f1e0e8c37380f30e061d8c33095812ba7116422b804eab0304cca6b84cf09aa0fcc1eb856f0d9e084c2cc4311862227327fac3912a9d3b4e3d58ed286233fd418880f3138e4fcca80c791223544fe37582890e053fd689f89bd1fea0a9c79e5251a792284a7fad13f137a09644e289b91e7a0a84154898512d23fd44dd513f86221e9c079870a969f2d3c407505984b6097c4a64311939a4944390913f2a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x29345298f551d063d8c69a572fa9c21d5ab76c8ad115631d4597937b29422fdca65569185125a44b4e56959db25c9497b84d7032a1c949398f7d259656342b786cf03f23f2430281630b2e185ca489383262a5384b9995f52bf2537c39795a1914252b463a89a71a6a268aa6fca19141227dc22596949f935a64b789383262a5384b7694df2e5e57d4afc8fc92b3a568430d83ab212e2742b97d6ed29c24e0c98a97330eae186ca134fc9abea57e47e48abeae4b3b640ca90ef2e4a5cbc1829252ae6753843ab88ad115631d4597937b29425cc670d94caa4a7115c2249253119646ec44b572fae4a115c87780172b195cb64ef89a1295a388200bd0ef08ae005ab92d0ef0e4a5c94b95d4eb259615bcb94c3052e4f224400588f711c2225c1d585d529895c9639294c1099e03a426590ef01363b6405c958d0ade0f541e993b10d9e110c2af81f90c0a158c6e2802502b6035c37f8560ab1b224400588f711c2236c44b88d72a170eac2ea96e4a59707f4a75856f126e4b2a1a3c11f068d005e00b958c81373b640ca8725262a015c077972101361af435f84cf09aa135c97b8fd3291e04b48be855f202a33bc73d9383274645c4a56872e8abf16640de859481373b640ca972101de1c9498a809b202a33bc73d8e75270645c4a568d4309ae43bc2af54ad9142226c63a8b0917724dea8b8ca4722e2458451f4bb9a9c22ee23b2c0ef0e4a5c9c3b24cef936e55bc4d7474584b608422afc76519de2ab204dced9032a5c843a280ef00ae1c9498a9383295a4c8ca70855f060a04b4b0c8757115a22ac63a8b2f2942026cb9393748137135c27884f525ee2fdc39988e70136532c16581f902ce089a2afc1952e4203bc3929273200202d409e93030e4a133c367855f03f23c22a56c0ef00ae1c9430287012a16157c27892f711ce058c05a94ad027a1354a6b83d70ade1662a85c0ef0e4a1d942678aad291e1b24a85474580ae3b640a79723004a5c9435081370542034c3a2809d21de13c447357259db25c8c02b814f23f603bc0ca872524e640049819724ae4f158c1f78aacae4b5c8c0128725099e135436784f5291e07e404e8ee10dfe036ab91c2a915615c8607787252e3f0ca466541958f3a13cc6228195245a0fec2b056b7a7465adc51c571d86361dfa64ac9d3141232544c54c2391f21b3c6388c22a33326544ce899b2332264ab68c1e5063a5b42b01d6031a85118e9e58981136e28fc739825d08c62172b8dc92d155d5c66200863e9b770a943d48dba914f4d3c453473b8f3e1ceab8bc33b17d15c564568c7511c547060fc8725238256c28f9c4e323e55c4e4cd89e31e3e26d2b88c6b10d4e071c0f7570dae1a27bab87ca2d2e1625d2b86c9f12a8225b448189a2ae17177474356ed948a278c4bf89f70bba5bb2b83c79b032a426c27fc4ff1719048e5048a3d13ee0e4409153098e66381c30f9308a3e747ccb8389da82ff05bc0bf5709947a27dc2e79408ae0f350c81d97058c3e264ab81c8a117ed5c0667295f50eb15bfe4a88a0913160b3c57456fd89422542b7dd5ff2ddd5be64da8bf71305598e302829f2cc55bde5158a2f184a27b2b79d6f315f15bd64dd907b12d15bce5bd8b4283e7398c0f956f1a24229044bc85ef13e15bbe18496ccaddb266c522897f21be26d2b75c9d9145e28cc9df89909b730a4c6dc515989aa456426756e993c6292c7de897eadcf146cb0856e586125312b71c8771409454e0fe832722a55316a628668adc327744c38e2b12d55b7e12d826312c95086a108996adbb096c1184c0f8226027a3adc75b19ca57d2595c983135e25246728b2b181d5b6e2eb90deadb332bc86156d782c6165ab6ac327065240a2b69c1bf06055b461ba836f021e0572b67c6bf0e055b3663f8756ad9707640c256c986361e4c39dc73b19395b1e37393670f1e2f54949967d8e4a59f2b62c5d124e15b0e4558ce4ad833ed42bf56bf8dce1e3c6b656bd8c3e466ab5dcd952d73214c43956b193c626d4b58897ead6f28dc4ed8977147a175c0e987112d6b191c6d24aab8b96214c42e8aaaad67425416456b18c8e595ab4cd699148d5abe4e98a01140a282c035896ead5b538468856ab945628bc0358974ad5317844f856a795e6430ab52ca37147228fc4bb85d727351d6ea70875aa3c71d5438791e2ad470ca40588b42a3c7278c8f189b4a8b705ac0dd8c6aa02b516c50150018ade400400588cb1106236c80a88f6ad4300ec01c863ea02b191c30d90149d13444c4e841db83f21c940ed80f11d1246a410e807cad3f00e40b38adcad3b07e4858822318a646a29efc3f107320ff49ef569b8756476a81cc6eb051207e4392969329d63cbc81c569993ca294c52689b713023d54b4bc647202b175c80a56958baa4cf2b48c2a12d215a4e302829f24055a460fc90b12166088c0b38091007d5a3e67086350c6e4b9a856c59b0022165a2d8ce63000e457c81590ad0b615a36373872526ce1e3c5ea966b225a14fc3bf568b8c0230da479c2cf11e5478e529932b23c55a26242894cad0f31ec02556858dd65a0e1498ab0ad031b9c392895d26ce1e3c5ea967d1f2559fe3738725132e4d9c3c78bd51e4659f629f967b865e1dfab3cc7110fc159de12d804aaceb25bc137804b134959ce3c38e6f9cde54aea95922c8be717ccb38c3ab11c5) (ReplayFast.packedGroup 6 0x378211ec2a702b243220bfc7ab054e2e9204dced9002e14cc28d8725013612ec279817f202a39eca3a880903fa5b54164417f9db2026c27980170aa213d427884bb096a146c392817f29223d7c289417f8dd607f475e8b770e0a0b2404f823d00fa5caa04dc0170a364c5404d817f29223a4480a93831f923b6c3ad4e91802e146ca48817f01363b6429983b70e4a4c543ce874b0e8e48b41fa8c491d222f4435e86bf1d625632748d41f1d2222b43ad4e91a88a2154a0e8c2518974bc44f44bd1a0262dc630587009013405498a83bd223e3f220bfc09b1db2005c29b85330a364c54375949102fe40a480a96d527064e8c73d9607101222b4946885518ea5bc45fe934682ff005c04d8ed90e4a1e743a587471d7a48b41fa817e8ab307f4375829318962dec128417f8a365244a7081fd0dd63b6429b85330e4a156426982b71d225bc4b71961124a1026e00b851b262a3b640bf809b0d7a1b04375938317a25244a7083bd0a2622b4457969318ea33ccb788b6b26f653b430d8c5d11ef25bc240896c8a272f449c19315077a494c40488ad2a3647343968c7b1e3e5cb204dced902fe005c28d93150136008c2899383288a4c8ca709607115a31d447b96632de224de9e494ec91ef4e0c98a93232c0e22ac59793c524a620243968e2128392026b0388ad115631d459795848a27026c00b85130ab3115c22c8f9b2e525352289ced9002e14cc04d851303fa1c94367856f2e5631241eb83ef00763ee2289d6830136144c14490e50e0e161481c45139db2005c0bf93830a364c54b4196f12922581c4568c7529424dec4558b2f29c2026c29b85332996582c70d86170a261bfc40486c908ae16542ac839e90133b6400b968303fa14cc39286cf0ade15641eb8c492e524b2a2acc03d02d21674a4793df18922022289c1fd0e4a42dc84a915f064e0b2204dced902fe005c29b851b262a5c8c9c180252de2026ca488bd10eb62dac4568c7526f6144c5db82a12ca9144e4558b2f115a31d49df94ca82ff1c943ce952b0e95026e29b85330e4a3af414a855901b202b449b915f26e653aa00bd3151db206549c18017202a4e8c8b88e7b1f92112c04d84d722d9026e76c8195002e405473d91712706026c392931521de23dc35f84cf099603bc9ab8c5316e21bac36090151cf60a940bf82d929a105fe0119171202a4e0c39293150a2617240bf92312a0a32a4aef417f807a05fa9abc7ab1ee123de76c8195002e405473d917127064c5447b8b71ade2144a47bced90136005c0ca90151cf645c49c187ab262a0a9438185c90a273f2422593a30a2628dc95189f08a273f24a7093a3283227bcb0d8a38802f3b6404d87ab032a1c9400b86eb16e213c497b94af004a562447b94af09ae1bac9ab83050a2552be152860503ce058c76993e7804606ca9abd23119e12dc635f87252af521362af859507ea00fa00bced901361eac0ca87251672009400b84d709e2213418283152b12144c47bc29b2d39144eb789383262a4f0ca57969129c22dc4289484d9db2005c26b809b0f562ce4b788025032a1c949398f7d25964f0cac496911e0e538411f8513114231d440e94ed0896280a289cabf26ad08fe9f389a6802f3b6404d87ab16725bc48778017060a0c6418a8317109a43bc39284cb1952532200bd0ef1db2026c3d58b392de2144c0ca93830e4a005cb4a84cb047e0f1c2b788cb001623dc44b86470c363a1c7b1cf630c295a56877884cad234e0cad0d5a126fe291aad0d315289a52b4a6fca132792280aa56d4e12de256747df8a15267a27caa26c9a7274b268c55dc48f1291213622b884c847f43bc39286cf099e132ca60817d03f203bc0748abb007e4e9411f8ca8957700f41fa8abaa7874e0c5228a53149650a4a6f4017a1de1c9400b92ca97631c3c5d84fc9a89a284a0d2c95b12ba0ee44ac409b9db206543929315034a1afc375809b202a33bc73d9383274645c4a708cdf2e5e52b4455872f10d24f0a04dc1a50dd61afc04d8ed90e4a3f2400480f1225643bc26a833d09e201641eb5585ae624dea7e4ced9032a0694375809b2b0a02e47e4958cab0b4e0c98a8ed909ae13c427a92f72846494c5238a1b1e0e27e452694cf8baa533aa11c1671af5494e5e89383262a5bb4b9795f52bf2568455f4fc98d7e1af439284cf099653049d880e907aa157c302917d2b0a1bf4012815b1b8a035a5e8ca19148a294c52589f713c6542c4da41a59db2065498a8fc9202a39ec0d28cef27064e8c8b894ad0e5e135c8778cdf2e66494c0fc872517a1337eafa95f906125a420d2ced9032a3f240d284572845069676c81951f9245c4a7093a32706405473d809b0e4a4c54a758cdf060a0c9c3ab88ab165e1cbc26b81a50995337e39294eb1f92321476c819522e2144c9c181fd202a39ec04d93152bbe53849d18ed9070a0e2426a84cb09ae47d439788a1114631d4679937b19be5bc462e9347283225e266fc2931d22094466f90950ab63af2b22d64513b95a461dc89da9f93026cb4a9691067a4dcc76c972509e2026cb4a9691067a0164473830525ee135c0ca87252e4e15bc36781f9057a3f2426a8605291e157ab48ced9032a5a54182969108b2494ab48d695060a3b64b9284f109ae06549c18725262a53ac2b7972701e213541e396912dda5cbc5238a1b13f2)) (q (ReplayFast.packedGroup 6 0x3c22007ced9002e427c17181e30fa212d42e487250f4e4c54814812318e61c3c0078ac703de1a940db82c5206e53cc2b0823f0c3e4e6a7bed5f11d3533c66788f2298e7282c4fc89e5147e26dc4ce8981059e5b7c6394ac79db22b1c21e9668958f048c3878ed90fa21c943d393150d5a185c81b94f31bce5b4c1628561047f1c3c26b84bf2b5633c485c83a91efa437c99d8af1072221447d78af3158e08fc22591db1425437e49982cf1fa13df6afa86532b3a3f446a690df135933c68f7912d2262437c815426d876a42e2007c1e305c6005c76c909f0fa240a409184b50f4e4c540779383279e40dca79800f05563f4c382400f9db2427c07781230b921c943d3814f04da04f426b8fd301423df438284d504b20f1c67890e518fa4f540078230a1cb33c463e893304624cec007c00f101533c6afa865319e240e6225933ca06f5c344e850299db249cc3d386eb03fa3af4b908f088fa314cc29b9668896b078c00b8ed90f4e12d489f87d1067a015c077867303f21c94943843f2a211f4676c80170f4e12d4b0b81f903c60b8c84f872524e62e948148765101210f43e895eb25ed40a60fc8e1d0d5242c43208de7037a56c225ac1e3002e3b643d384b52ca13f464e989dd13aa27446a789da9ebf28645048a45147a353c4fb4f09816640da25ac1e3004a005c76c82e30e4a1e9c75e87010d7e12d419e805701de053c09b84cf01a613c427a88e7013924ce387893298fb269c4d28481134512d63608725096a2e960f781b7058112d636084b50c8a1d9463e8ba5253531f6392843d1bb2158401682c0974b47bc89692272aae44c23b2c0570ce512d6943843d1fa603bc8f7912d244e44c494d902b1e46174486f41e3802e3b643d386070eca005c76c909f0f4e000c3039609096a14cc29b8e7b03c6008c392931518fa0c1446892e52c7a38740d68617037a1c0401f86c101d20b1c16581a9174a274c4d28a091316379461a4ba59d6224dc5d2912f08961c3c24295c9128d3ac69e489a698fb181c84f87a718f939ee94993c9298d12d676c80170f4e181cb048023000612d402a81e31cf60a7c0d881b325ca05849398e9980a23a4697b93b09cf7005c25a81e300aa3b643d386072c12008c00182e3213e39ec46892e52c7a38740d681bd0c8139ee00b84b51db21e9c30396090046427c63ecc7d0e013896052894c99e327544c68a11152e286266cc7252606133a63ec1e30c0e1c94360890b2c7a3f4c0748b87ada60b02485c05500b21c9489e82c9058206b40748248896b3b6400b87a70c0e12d43b2c29f0e1512d676c80170f4e181cb0480230006427c25a833d121610f43e892f703d237640de8b86896b005c76c8057096a04b433980ef0c0e427c39287a70eca1c0427a92f70d8207a435496d3058d2efe010899c974b24844ea898d2b72254a49bca191412266c5938960896b03bc3d386071fa61c02171ced9002e1e9c30084b505c614cc29b8937174a20247588bbf11a207145c786a90c5e4b9a5dfc72519b203a431d95eb007e10fc5df8b8e974b24dc76c82e30a6e14cc25a80170c021c943d396170e021af435f9669174a23440e286af0d52153c31d80e909a6523c7704ba58d821af484f87251fa603a456e8249058124de76c82e30a6e14cc25a80170c02427c39287a72c12008cb31890b03c62e3c5d280e9126e0b2c1638b2b8d821c0249bc0171db2427c25a82e30a6e14cc3d386012c12008cb31890b03c6146c0d4893711a24b94b1e81b10c2e2caa49bc0171db2427c25a82e30f4e1804b0480232cc614dc299890b03c62e3c5d280e90e4a24da595c25927064c5463e8b2b13a6269418496ff17512cae98a8b2b19e22634955895299e35a242258309090a57ca63ec9e3136a0c2463e49378f4e1804b048fd11e110b8e25a80170c023b6439287a7126e0b8c02c843d067a49cc7128e910fa213c427a92f70c76508c6ec82ab036e33c43814e25887a18043d396090fa213d497b863b03d237623e8c7250ace3a640ad84cf021e3892171ced9002e24dc25a909f1cf63a447af880905c613c427a92f711ce508a171c7a721de0b8c8e0816727620142171d0b105c610fc3e84f5f9d223ac630087a72ca13a460128601213e1c943d396170e021af435f86c12c0203a49718dc50c762b7406985950492523c16084cb11a20cf40e2855d0d5d39ee76c86010e4a1e9cb0480232cc6242c0f18b8f174a13d40748d54974b078c300863b007e58f40b1913d0359242e896914b2526531c94d902b1f26242c79149378c023b643d380ef2c021c0225ac0170c023b643d3962483bb3e6ca6a41a786fe0e7a00bc01728f5026e30d8df0802f4c5476c80170a6614dc04d87ab1ef2069c2a984f109e64bdc0ee902922964a4ca639131253640aca57870f089652b20eec1dd2481069e76c80170a6614dc04d8f790f56327425a9029202a0c5c73d94751f92069c24281a4834f1eac76982a702b2432430581a706e912d676c809b0f56327400b85371ef2146c2898ba5062e144ca22949129c24e0c3d59315278612d46f096f12a26315c4568c75126d3786152956a974b14dc2998809a5261f563ea96428a273b4c15381592192181401244b5a9224c5416584b50c0a3b4cb0388ab165e381c30d941c896b524498a8025047a5114ad0951328e6) (q (ReplayFast.packedGroup 6 0x69e21e85330d5e07ac1aa92f70acd05f600b8ed9213e003c0be805900aa593411f885f05c612d40d38645270607741b3846283bb2f2c0ee89ee834f005c007817d047e3b6442f805900aa593484f82e3096a069c2e483a9a706118c223836787520d9ca04925086cf2844225836688c7291c50d89f9133a0eac23144478ca649421b3ca11267a28da171c6eb051e2d4493980b2834f079439287a71c3a069a11fc1e50e4a3b643d38601171e069e918844682fb005c76c800f0e4a1e9c0be82e310be009411f826d0eca39ec21e8425034e1a14348801125ea48c47818157007e375ca9441a7802e3b640be800f0f4e1c9442f823f004a09b40d387651cf6109421e81e31bb20d9c223cb2b05810f4650889ef146e26b4b4d897687530f444c443678e4a1e9c9fe835d005a579438142e38e4a3b643d386010ce610f4299842503c62e3c6ec92311c1218ea0f1c7a703d64bdc2b384cb06ce5b3a0bec0171db2427c00787250f4e05f442f802503c6172411f938304da069c93980b51b8e39ec171861700a632a485c95ab075212d42238462896b27ec50189e725e62802223d31507a2111c5088a372a7640e2223d2510ca635321e8c9f1134627bc715896c85c710f43d3937900224bdc9d88567076a055c9f5803e84db4d9429b823c847f1bac0fe828f1d7a5acc5a841e39db205f484f87a71da62c0c0d39273016a371c73d843d0d5e1a9c0f592f70c824ec41e8826c834f14cc29b8e7a82fb3b643d3860110be05f421f81e30d52069c0f5816883c710fc918862f0c761a7c97b815701d22f6c08c41a78c02358c0d3859682fb1abc35381eb0c764bdc091c1570ad5003e00b8ed9213e1c943d382e303c6003c09181f9047e111c0e681c727060b0416590b1087e05f42e484b482fb4e0c3d396170d624c8c30b817d097d111e76c80170f4e0b8c0f18123047e003c84f8447038a12f42e49383098652449cd903729e612048bd44c394122914b848a52897f294ca148f5e897b387435490b125ce31ac01c8ac6888f24bc16584470b924e0c25ac643096a282c4fc8ff5147d12d69cd90371fea53ca223ced9125e42c421f87a72c2e3b643d386af0d4e077c6f392f71f7105f681b94f302fa2f2c0eec683146d05f67fa939a8247003c0f180171db2427c17187250f4e4c540be8645039a072c9c18447024631cc81b94f303ba2f2c25f89ac83bb4e6c61188ad0eae45ecafa8f7d1a9d05f600781e3002e3b6484f82e3262a05f428d81dd060a0c9c0e2812318e61c3c25a85c90eb222b463d84bd184640da25ec9d32cea262a25aced9213e048c28d80250e4a1e9c35786a90aae185cb2887010d8212d463582cb074b1c3c3ac8baf1c0d07760be851b001e078c01280171db2427c17187a7262a07742ab843f0a9e12f42e49383074a146c00b8ed90f4e3af4991961129bd12f602c87252ca21c0475e86c1096a002426444b59cd2034c6e292e9013907760be851b001e01641db81e3002e3b6484f82e30f4e4c5425a85c9270607741d2c12318e640dca799701184622b20eed09f0e4a1e9c37581fd1d7a07746428e6b04ae070c16082c9074a1ab225ac7250d5e1a9c0ef8de70c825b4c1fa83ff058231ac36586cd0985111e37581fd1d7a5acc12b417d801e078c00b8ed9213e0b8c25a85c902fa0c14193812318e61c3c63e903729e64e6c30f87d082fb12d42e4800f03c6005c76c817d0d4a54cc00b8ed9213e4e0c1719273001e01540f187250f4e07f475e8e7f01665354a75857307120b0426582cb09ae524498a84bd0e66228463a8c23140638042234c2390aa31d45789346897b27c44f4954113de58140e7c8e510b905f639287a70ac24bdc0ef86ad039e00b416081fd02f912d600781e3004a005c76c909f05c61e9c25a812318e61c3c25e8305038a1aa430b8c7d206e53cc3e8d315097e2f2c1c893492dc222b4450870f151e55143ab44bd9db212f421f84b500aa1e9c93980b90fa213d42ae809d01a659423e8ccd901d200fc0ef9532897b1e9c35781df273912d602a909f0e4a1e9c37581fd1d7a0c9c93980b304ae070c16082c90d520e9607496d2801f078c17180171db21c943d387d1096a003c0fc823f097a1a3c3b2833d0ac213c41d244bd9db2005c3d382e303c6003c11f87d1096a172425e843f087a308c89692932c8644c494d902b0612519a611d0b103f21c9407782c6897b07e439287a7097a0cf49398ba50ac21ab427884f525ee2b1e0de8d7a897b1e9c25e8aad825a15a225ec0ef03f236f211fc1f90e4a1bac75e82891eb2308a007c00f047e12f43b2833c897b3b6400b87d1096a08fc34787a71d7a5c8473d84251b3a13d40ad8568847f003c76c801705c6078c3e887a7047e0cf4096856903c60b8c00b8ed9213e1f4425a823f024631cc387800f067a04b409b8057060a1724012843f097a13d4473903729e64e6c04e839101a64d2492888ad153512fe50889db125a264c225960e897b03bc3928aac847f3b6439287a703fa3af4b908e7b087a12f435681ef036e00e411f44bd887a427cb9087a71d7a07f43928de72da608fe0ad82c70ac612fc25e90b929d60e141da400f9db2005c84f82e303c61f4425a85c90f4e49cc00786450eca08fc0918c730e1e40dca79939b15e22144579848129d908fe37581fd1d7a) (ReplayFast.packedGroup 6 0xc542128f5e874f505402c8725040e1ba418884b50996135427892f701e2014c1d8838b074e52bc5704a73840e1c9404e94151db206543748a730bee18e40088a892a6e1b3a539ced9032a081c392809d282a367402c80570dd20c4425a84cb09aa13c497b80f11b8a014c1d8838b14e62b86a75817894e71ba42de864509ae4e0c0ba80b91b2629cc6558023074e058c2cb861703721cbc0d988a104b231ec57093c91436269cb7d89d495c337cc4fd4753949a26046ca8a3e85771ba4380409d840e1ba404e85fb15ee3b620d8c75717fa3c0204ec2070dd23c5476c8195040e02742fb86390bfe1c943748d9d11ce05b4afe81b11d2200f46e082db224e03bc6e782ba83633b640ca82070dd2239cafe809d0bfe17dc3928d9d02da18e49d185c9270606c41d481fd1b262af415d80ef224e2b8426b92f70e5e070445281d10f8e1d4cafc899713be25ec4d88263210d1d4e397889b1612228c67988a110aa19ec78085770ea63f441c8864913f12b8639293b1099607041c08c8685771ba447395fd0bfe17dc3928d9d02da065431c84d5099e0e0497b8c73287a0b120d8ced9032a081c3928d9d0bee4e8c2ff85c927060b2c1d481fd05762b846c984d509ae0f1c55e87331142228c44d885519e621b45848db703623c026dbcdb72bf219ec54e8a82957b294c81289b48753081c3928abc836315dc3a990a11fa1027676c81950e4a081c3748f0b18fa3674473801b1bae0de41c084f109ea4bdc8eb84d5013a015478490df0abe18e40d887ab1b8248c4932816c83633b640ca86392746081c37485bf038e191497b84d70e4a3c2c6ce938321720b040e081fd02da4b8c5398023036209641d48cab27aa1cbc4508855100653c416789971267262c61289888753364c0d483a90e6624cc450880304124c14a7843a9875226d2539c2a914e542e610386e900aa1c9485c50df80aa367437481c302e63b8431c816d038242e695e86cea1430e444fc90398c9227ca3a9cd9329221d4c4214f019e0228fa812c9e30612130a6dbd025133a36dc4c95025a07236dc52689e5204a26026dbc70f0eae22aca138b2f1b6d40e64ed8a3f135a40a63878ff4a04b189481248e78e4a03c447390ee9aab2cec6aa8ac180762b027fad08b0ead392e6c996648d0f17ec3748bd70b2a064434387029a9b1ba42e0823b0e0d349e3248e688093364c9d19383282216bc693872f113601245848d4d0eae1d641c88e4b18453f4675b96ae9ebf10843e04f5987620e2a473d18511cd3d464d089b5296a5be278ac45708b257f2785c45708b23792784cb8716f629c42df4f03839a19ba734c7151cd139fe32487150c3239a630a92b71a2138ae0e48f149c03116410092469bcb006400d85c29baf1c9426584cf01de42845c34dc7ae0e081c2fd87250dd2170c2de8019227a115c0778d9d16760b12544c3b1151136760fc8abc9af716bc69393a305964c2444d8049161235341c889fb13fe378c5024d4d93d227b46f189f299b31e7c64e4c9580b2015c22b8ca9099531f62e185bd039619ba430c861040d31ce33787c098473c2c51a4c0f88ae57f25edc29318852ee638a8eda970f170c89e85bc857b17fc37482bc90c31ba4afe480995fa081a25ac425084216f2188c5bf0852170a15ec3b30032170a103ced9001e14d418881950e421b9c3c8877b0c8a412c197832d057a081cb378bd52d8e590c91391312296187c6a742079db2003c29a8311032a0af439086e70f221dec322904b065e0cac8038bd1040e12d4212841f274636747af84d709e213d497b91f510c235ec0b081dd221a215463a83d18af20f4225ac32f065a590ca668007244e0014898914b2526002c3128d4e840f0cac97f87210a6a1dec322832f060a12d4212841f274636747e88f5f09ae56ac16788b91142200c3698207134a379464a46d3abfe5902103d11d0da6081a15ec00f10125a2c15e4809801e3b6429a831120960cbc19686e70e42401c3c8877b16922024212841f1b3a05fc27884f525ee1164a114b4985422bba15eced9001e14d45a4831082ff135407882bd02fe1b3a25ac32f065a0c1479194cd2cd616c48a59293096a3e4a5a4c535032a412c19592ff0dce1c8480387910ef61c04302902d1656505421284d501e205fc7a84b2b865e0cb41828f232cd616c40038005229647bc25f800a964f48c41b845598eca1562563c2cf2a9d24deaa089f0925f28642408a088ab3457c2ac48f18f4e594a3e8c44727a91d9614991528d3f06944b046919bce2e1a342c3b9120625ea170c2e1058d1a0e5dc84468a27175c62e44c9a70629145298a4b13c625fc4da8bb918ee430a261ca53147a292c4f1806b12fd12fe16781d311e112f65228a5314965c4c4bf8de9101e175c5a444b5859e2c9a231c5d7212d111eab689dc8753278c184893686cf05ec1274355981e0b1a171c56f00a108fe11f8e1b04db45cc4c6423fad1227520f1d5e7132905fe2b7805282fb5a84b69401786121934b66400fa8f63b6400b87a70e4a003c0be81f905b20a6c11181e3062a05fc62982c682ff3b4c0bf86070049078e16c8a9306e20564629417d801e005c76c909f0e4a05f418c8315062e078c42f802504da12d40ee83a883c73b643d386010a2639ec21e8533034e10940f18dd90c5e18ec97b81572121)))) (q (q (ReplayFast.packedGroup 6 0x65619691d2813f19941d885bc813b012439282070dd21e4429a904b0ef62df40ca832d0c8a5334b35914b000e0014005861b013a17fc2fb91ef2cda590c6ca8fbb1849027602482070f220aea024c725040e027404f8571009203bc09d88608093081c02485fb069a08fc1aac7a9160508fe11f834d00925c1c10385fb013e15c404e87250a864fd45548427083a10ac07894b90b82324c0ba81ef2a8600b4355434d840e01242fd86e9069a1ea4380434d847e0124b838207013e1b2c04e851b0e4a0d340788a96869b15b42b886d51152225c46f888511b6232c27196bc847f081c7f58049840e027c2b886cb0e4a1ba411f8049062a0a3c5ca960c8093081c1a685ff06aa08fc04f856d0ae21b2c04e872527ea2aa407894b90592135c182804905be31aa1a6c355047e081c04f85710d960274392854327ea2aa4213842b01e2170416481791c8a0d346354355847e081c04f856d0d961b2439287ab1ef23914012823d016e221c078945b00fa37dc1aa48878ae2221a11fc23f1db12a5e9fa83a894e731ecb6e43a9867a0b2211fc207013e0ea42ff85c9013a146c299823f152e15c447088970dba29ca54bc005064e49ca11fc09d040e0ea42ff85c9013e1b2c28d87251b2629cc07882c7013a364c103809f0ada146c1658a9727064e8c11f4a978e4a1e74279922d15c63122539c56d0ae247c40058897110a400c46d43a9813a29cc8c98207013e15c4365809d0e4a0ea402c842b00a603c41648d4d067929ce103809f0ae2027429983b307530ea45bd8f030b810ea653983a9243129ce73b83a9a4e6014204fc207013e34b41d44861a5b6013a343c70f194a1d521d4c09d075214dc76c43a9813e027410386e907521cec18a8317224e39dc21387c103610ea610386e91e2a081c39286870bee18e400885ff013e027437483a910c257f407894112706150c9fa8d7b286637240bc48619512150a1d4c2070d0e17fc2fb87251b3a05b431c809f013a1ba42999127062e37041d492732bf90ea697b809f040e1ba404e8533224e0c5c3d587250d0e17dc31c8011274617fc01285c90a3621841c084d301d200fc2018557075207f495e823d1b260dcca0e81d11be206a2430c3170e4a0e2c263876587a60d0a343c2070dd202740d8809f165a150a1d3c9e3061226d204fc2070e4a1ba404f85fb1e163674b83809d074e14dc07787651bca1a1c1c087ed167640ca343c725040e027404f83a700aa03bc09d96351b265c1c37485fb1e1636743b28537270606c428d85bd0b86371c322817909a60f1c77a86871c96478c45688ab18f62cbc4348f5110c2574498491f327aa276454b899090c3266c78f89e2874f1ba42fd81b11e120e9c9398de4874f1ba42fd81b1000e150c32f8ae10f4e29cc35741b1884e10ac2de409f840e1ba40d88e01181e081c37481b11c02027c04e872529d60e9c02a804f0cde2af443087c0957b1c940d8809d013e0e9c10386e91c02013c63e886187021fb427e922d206520265268a3f0bc227e21d3c207013a1ba470092472bfa150c392879d09e6311491692bd07a6134a0d8c1b108b2115c43041b1813a081c0d885f70bfe17243928d9d0a3653ac9c18d93157a0e9c9fb93d51012265c4ce8983130e2594184806a90132af49c183a727ee4f549d18a8f13a627946438842847f2af41d38730836306c43da8809047d1d9609d92da8b5f1ccc31293d4847f06c404f809d040e1ba463e93f52706081c392809f013a146c374912701de58d409d8e4b1b26210c4558b2f047e54dc164423fa7460e042d787ed09ae350a0d8c2070e4a367404f809d0dd214dc5c38f09270608fc93992cb00360de477085950c2e06c4b918caa8363146c6c98ab12e4609640d8423f840e1ba404f809d0a6e3c245c387251b3a449c939801b06f20e04570823f02da53ac31c93a32706027428d8725040e1ba46c983a7157a1cbc9fb84d70596134c0e080e9007e29cc201423f840e027429b86e9013e449c3b2823e95c3071c0e185be94e7155438043a79142226c42a8b091086282c5268a3f184a27e211fc09d2746081c3928d9d1b264e0c28d82070dd21c1c12c82a9195606c60d48843115a22ac4018b2f29e208fc70d898a813f027439282070dd20164a198427085616f42ff941515c1027610386e91db202742fd8af6813b3b64103809d0ada15c436586c903621eac722809f11ce0144027966711bd027e392805700a603c489590ef28b60c5427a8df7004a562404f955a8363081c04e856d1db206549d185710d921c940d888e700a2013c00588cb112e221446d866f0c92486447285c90bfe21cc62e91ee83633b640ca8207013a15b42b886c90e4a015c02c805301e244ac26a8305067a10942108d4d0b9217fc2d691e70361027676c8207013a0e9c2fd87a70cba10f435786a703724e720d8c1b11432294c36e84c28363373c7809183274606c452689e527a226020d8cfd11b9e3c048c193a32706321c77f8a8f1142215453981b09b9f36dc6e78dd7add228f26e7d3a32706373c52689e5133a425c4c04dcf8dba1d5c45688ab10aa2cbc9fb8bfd27a936deab08a14990f4e8c4559395165e0e4470d89d098e70e446254a738af23ad21d3c2071db2027402c81950e4a1ba4a0a8a73074e17dc31c8011151257f4078912b09aa) (ReplayFast.packedGroup 6 0x214c50846978d2e26aa6e3d2ff142a4c6c51c91611a07214c7f04c1d8bc62fd2595c17f0f224dba464c08908e5230624389ba88271144862809505425264150841300221c1a34bc9a3134e26c4a8d9112888b277c1f7c61b11910b8e4dd81cf982e252a0bfc8d70dce114439082e300b214f45ea83a30ef6191421284cb09aa135c90a84ef07de0cac0bf82b7039e1a5c8098f2708891a5e14f93bc839f54b431c845103ea07040b68bb7039e230452241cfa74623240e78a4b2d6228f20e7d6f10d2e073a464cdc713bd230652089f1146e1f563888d328d2f1f54545869710ba239451541cfa9da073c5084697983a1a5c4ae47d593e6268c4f7965712d91a5e88989b1182e25ea1f7c2e30a7a446a171c8d70dce1c8417183ef0cda1dec3be853f22624a4c37091dd0faa404c5db8d5516550fbe17188d70dce19d49f488c920262edc61b87050c0209641f7967d2d1a59fc898914b23de489c167861f11d50fbe4648c370b921b9c5db8ebd27d20b8c46b872127e20fbc34b88c1139a191429f84d71bfa44b4b818f2291930b8c37388c90456340cb3e85b09a071b9c39092c72cba1dfa464c67505c61b9c464967d2d8e5a04652c48f2c852d9e1188b672551232617188d70dce114439083ef11925afc7008721066a1de409984d522b200241c48d029193235c17183ef0dce1c8446486010e060aac6528e018efe14fc8ee4ca5866a1de4ac048c991ae0b8c1f7864527d2114439081dd139a477429f83a329ae2acc26b88c9041d0fbe37387210ec61df429f833485c7329446b86e70e420b8c9f48d690cc65964b2393f1038a35bc2e489cd07de2edc46084d7138e53dc4508c751cee26fa1f7cca505c64fa43738d690e4259643319647038a35bc30386010b9201542288e010d9e3a241f78de71a1a394c0388099138e26fc4a590c112d2305c4dd43ef9ade11443568011088211d41f795549d134fa474489cc9c034fa430089cd0b9231c46ea8e011d13135c10788a118ea26fc4e38e77a5fe2e144dd48c9a5fe23244504e0188a211d4aaa838900a137f697f88c99192271a6ead0d100213296228872109de4a9429a911685c7235c37384510e420b8c3be832d06724fc46528705176e111412c898500fe57344e6846d09ae562c1084ca5865a518a171c6e70e4207343bf8ca505c53556000943a994b11140448701202611441db860b205a11b425b890b9d8e0142222c70108a23bc42398e0122890b8e39086e708a20b8c36788d700aa19140e6913d038e3294744877f1cd60edc22281fd168609349f882932de22cea263c39b2565111639086e708a21b3c744877f11ae4f14222946303f2392c02884c70c72507c48580112565242e74493a30046114438181ad04b205bc9078039058a026425d8475071a15fc428885915e6201c6fe937a898f18141cd855f1ba91116228946303f235540288ec70736131c25b84751e220b12171c72100aa19140e6913d194a3a24171863911ae1b9c3bf86cb1df239dc011844528c612e416082c9098e242c62393ff2161242e0e381cd12163c440088bd89d13114427c94bf0e96000478884749cef40046aa4e5388a2564c5ec4e4ba6be2652700c4510e0240b42394df39b463074765909712d9371e4ee89d91d12275246bc79311ae371c6f0c7210a7a2df26e3c7210f26235c6e08df3190e34ec7c98dbf09164a4a6e0c3232475235e3c986e70e42235c29e9007284932ae60b896091af235c6438d3b000a0c8c652d27328c5235e64387930dce114439088d70a7a401c6f048d79956235c6438d3b0e42371c652805119561e4c37387211a76321c46b8dc7194a0c8c3be86451be63704700856f1aa938063c996c91ca532963c986e7000e15cc59c8ca49be713bc29a904b20d62bba6f0c77b084a45a2655c4510dce1e4c65587210d9e080419c807111ae1c0422884731b9f40b48a24cab990e1b9c2288721195614f402983d5200e45a2655cd3b1956371e64387930dce1c84a868321051e1df47359598995732ac1528d309b830a943c986e7064637840f0877f06ea043c7494cab8e421b9c22886cf11ae321c69d8793194a0c8c028904b0efe1df432283b719562ca410196c91aaa0e6c7704d55a78a544cb78941f274635544ba897912da444c4b84d559aaa35ec7168fbb25f535566aa89f09af7207442e8b6f1c5935565168d4d886e1f8c7dd8678995711443058ec7205a12dc2364ca5a3de001c7c991310cda40ac00590c30efa1b8c1348863060a3aea46bcc871a761e4c373872117aa59246dd91ef22be001c00296431f2623841a691311926305c46b4c9386420a3c87c4c1787561b8460b434d8bf60d3260bd1db04d2305a643c7930e4214fc19283a298d70ecc5c34c0f95b23b840b4803d073d2e560ba8293228e366a46fc5e111bd04fe3ce813e967726e44e48969139a01a44c24abd937627242f78968952f1ba42ff924e91bf26f49aa89bb25462712454c01b0032014433785c0910f1354265810b240d027610386e90e4a012404e853f065e59f4803904b0f0e03bc197853f00ae1c9416481f91aaa0b1204ec049040e1ba404e85fb0f1e4d9c5ea834d8cb6486204ec34d01391b562b885be869b012439282070dd21e4c18d90072476412c29e934a85775bf44f3423f865a48ea04ec09d1db1)) (q (ReplayFast.packedGroup 6 0x83e39087850266456426a83811ccd07ce05981f503e616ac46b86e708a21c1ca1d846d1cb24e8c4e484d709ee26e44e6820f114633cc05981f5179a1c8437388d702fe3214577845113860bfc4c288fb188233f402a86e70e421e14099915909aa15c41c087c098831c8462091692b0e199c8e98571070238aa67ec6450cf2317479f4c858cca575a638c571076507d6373878f1d7d07ce46b80b303ea008c29e853f03e616ac5778451179a50ec23693a309ae272425bd5c3096e31964ec89d51837121c4e844b7841e270c4518cf3096e074c61589ba8b5702cc6e981f50b5507ce37385ff0e061e3c3b481f302e64764473c5c10ae258ba3b1c65b0ec507d6577817f0166235c22881f50ff6396429f80251fd24322448c0b30e42065446b86e708a23784b3e877b11ce489c003912d23de19147de800a8b572bbc05986e708a21c847a587fb0e0e50ec23684d70b56367447d85710016224446587d5110916ae228847300fe11b426b943b11ae4e8c0bf80b30b3e4acc93983050b56204c52545ab8b56278c519897f147a25847a493010fc516ae2d58e610b62231e4c88887928e12844c445b1859e3a220facaef02fe02cc2cf88d70dce114439084131e961fec383943b08da11cc9d1802509ae01fc0fa86a10f0a19146eb85b110272cac4ef45b1847216ae77484c78faa274211cd10d10aa32144398b2f117253ea0facdfd219105fe390845101661b9c0bf8295051207d42b685f71e5e131c6f241f582fe02cc228872103ea3d142d582390a7a50b42d884f72b8916c61d090d318ca199c79442399e8a1b9c390869729c615c444392bb0d9e1dfc11c86ff0b8516ae7a2872108a202cc11586e729d615c486994e309ee14f429f8c4900a216c20fac28905260a542d58451016605b4373943b08da11cc95984f71e4e07fc03681f50a7a14fc00283312aa107d600488d708a21c848ac8c1b00b21d8c0fa8639290116ae14482950656114493992b282ff1c8422880b30dce05fc01185ab0ada17dc6848f2f1bca1c0c1cd8ee118e23a4a2d5c721016605fc2d586e7102657347a587071de24512409c72102fe16ac05986e708a21c8438384731026231c29e853f1cd65bcc959417f8166374c0bf4c85979a2fa633c867b15061f8c79f8974902702cc37384510e421c1c72c8473118e4acc0fb88132c19231e0ff8f2f00da16b412945ab8dce0cac0fe96b304a105fe57780b311ae1b9c2288ebd08263d2c3fd87070f0e4e8c31c801108da135c0bf89cd179a26e417f936a896f25d4222c971090e25b20bfc0b30dce1144390832b29d607f425c85ab0f0902ce0bf87870f2202cc99042ff917233f44e241e386621e12059c1e302fe1e1c46b86e708a21c8405988c7088a07dc14495070ade583404793dd0446059c2c591e505fd111639086e703c602cc0bf8787118e4fc425b878f0f22235c2228e4b059e11441158c85059e11445588707205a2fa41388ef984de2512749cdf302c606cc0dc859c9be711449264c8584b20a4c5f495cd08e2135c61f88a319e656f430d96f1190a28b44f884371d9532161678b4d0c8e25d46f9897097d311b423984d700fe0842485cc752979231e0f184510e420cac93988c6896f078c0bf86e708a21c8414a8707205a11b42398089118e03cc29e853f0eda12dc1db890b17d1231e373832b259502ce46b817f0f221e3c22281e30f0e1b9c22893a30c7202cc20982950e0e392c2e4860b002211b423984d7011222e445088a318ea33cc46380f324d619149229605142a283c57ccd7d13d1231e29e853f0eda12dc1db8be902e2014412786cb071502ce46b817f0f221e3c22281e30f0e1b9c2288721118e392c57c829318e23a4c935832b03fa32143b980b304a13a4e373817f03c6235c3c887870f1e11144638e4b15f20a4ca738c718a7a14fc3b68be902e2093412781ff1cd52be616793a31d2630a4b788cfc918f078c37384510e4207dc14486cf18e22be400c8389118e05c41bf91e518ca204ca4484ca98cb14f429f8006918f05ec0e588c7216e39ac3c24af9851207dc3738af918ca093a0f1c17f0f0e1e440f19320965726c459589969817191c71f4b2b8e221d16167874491d70b3c45c825b18151a5e1bc94e283c723ac0bf878f0f22235c2228b2b1c960b3c34b89af15aa078a765ca412de234fc4bc469782fe1e3c3c888eb1656392c46b84450d2e56f4763c25b059e32d49df4ebb942a2e7624389f2969b1c44a8a4b2b88a21b9c595872102fe1e3c3c388d703f2104c36780230ade598c5a69001016e2e72749d3d52d6d3a4603f8e7789ae11c2657ccaf0a252aae5b78b2f28163f0a475c17f0f1e1e4446b844502fe1e3c3c3879111ae1b9c4758aaa9bfb057c086811108e132369c991da91d7104c22893a31c960b3c73b88eb13e226bc51b87110bc2096c64648eb88a24e8c2098e4b1cee1a5c12d8dfd059e18e49d1845111d60aa4383801108da11cc26b807f1d13302c45c48eba7464504b5b88eb222625b273bc2cf148226c451c825b22c21c44646d54f191a1f5a729c005000e002a555c17f0f222aac4ad8a2d1c0312844f84dfd941e27b4a9196ea9b8f1c443238da2955705fc3c8878f25fe371c5558a0f13da28ac69a85d528092aae6fe8aab13dd37f63c3878f2746444c2ea8d7d10e6) (q (ReplayFast.packedGroup 6 0x9e650c8961133626d413c8c1e91cf299c52f899891b755f48de8946905b108441648d78ee604cc3c248918e424142444c7110c2a29fc9fb482f98ea430a409c56d20811f0621983e19f6a20bc1f044b98b4229120f1c6ef03c5090e4dd89c503e758cc4df40c988a2133c7938bd88133283cb198a2a80f30a1c12840198e42114404c81f309de132c1e384b900f20064064824313ea290c5278a1707ae1f04524424383e6026406482432b2d1f2e2e985d913e5090e3cc872108a213bc265831b276a11b2064c72108a202640f984ef09960f1c25c8079003203244fa8a43149e285c1eb8a490486272a1ebc7110c8e186c7b18d348193565c04c81f30486032486a8e2684871c8458b80ef08a213bc26587950f9610fc21e83d719520cb412147cb89de4c3a064c7cb00f24ce406489f313a226243ead21108df2cc49df40c988a2006404c81f309de1c8458b84cb01de03243e5854700f2117425387d481931bbc0fe926b06561094ab1913d049e4ee412b82b3019211ba3eac71114be4ce42ec86f7111a224c44a8b2f10022b443e3937b29962a3c5fb82cf277e188cb1691032aed1f2e04c81f309724eea3e0c9cb0032356c360879702521c8418d87810cc2402a39bc1e71c811b560f4816103651a8e4e8827313111a5e2e685d913dd08562e982148c23237401f874d0376165a12ac1e9036606f43554245853a480a10ac5eb13e1083e779874a839328f44cd903512fd0416076915880f3085437684510e42026412a81050ada1b3c03c86ed0e42196c3bd8785041e16fc3cb8245039101e630887210dda04142b684510d9e095404c82150d2e132c26a84fb242a01e4686855f0736013a34bc56d096a352c2ca96a110991846082856d04aa026437684510e4213e42658699096a352a082c099042a1bb4228872103e613bc58b84cb1e8a2acc3bf91d30f0a1e5433281052aca158a2d8c5eb13dd07263768785190a07242b88f0883931bb43c28335190a07241d985c0841f1bb402b820e8a7b178451d44c79496177c51e44bb8ae2013a12ac01929d2095434c82e18b1a004212ac09900321c8417086ed0cb60952170c01929d2006430885c90132085422887210996133c1e38f4503e612e425d82e10f32131c32285b316d214f444689cb00321bdc71390492562297a29ed3f110d2351c52590bb1479131e39086ed15661e1225dc4510e42133c02a94d289731e2ca9642e18dda1c846f0877f0266001417044b798e2170212ac2550ef50e3e1c78aae85ff15c4544800685c332a4a4d42038ada0e6c10186ce857b43bc7b442398dda15c404f4215813207cc3908195003213bc58b90ef01de3da4109d643252612349884203840237920f9c01926d1064651d861f149d05fe2f285e712d902ce1678ad681331a8c00cc17f0166235c37384510e4207cc00c856d0bee1b3c04c81910736080c6429159285a31ac03c85c300aa0af40bc42038a7a14fc635419188a2157c2cc9215042611d4038820281331c843738451016615b436785f72ce636741008de50736157c2cc85951dc248540c8972308ea3ffcb508098803305fc05988d70dce00641708019042a07cc0bf80b30dce114439082ff04721a5ca7180090ae21b3c8f6829f040508e610a80191e8a02cc37387210a7a14fca1682392b890066059875f042a3d140f980b30dce114439082ff00320654a718571013e475a00cc1f3042a0bfc0598f450dce14f429f942d0472312400c42ff8dfe0044000863880331b9c3808b870ed215c400c85c0847313dc27c90d30c7200445c3421582fe02cc46b86e704720854170c78f0bf6196c1704215847207cc0bf80b311ae1b9c2288721287611b423993a309ae085420982a901122f3410186cf0ae2236c46582ff11110856228846d09ee11cc72c823903e605fc05988d70dce1c8425b8c85042a4acc793800922b108562288215011e1b3c2b89586896f114423684d7287608e495281f30166235c373853d0a7e12dc2ff829f0e024acc3b48009000a0ecc0b985c0896f27249d18bcd096d0b866f087210ef61df429f83350392239c784423981661b9c39082390f1e2f542fd865b2cfa1f0211cc72108a202cc95281f304b205fc46b86e705c20654a1d846d08e64e8c26b807f0972104c1548089179a22440bc86ff0472292c4f18a3313ee25fc51e899b086e34fc7718872847308e44ef84c713b508e659582390b62191436a888889731144952846d08e601fc26b88d728764e8c0f9825902fe02cc39084b9053e4acc100927320820c149908813097627544d089db13a225344c385e11556551a25dc4bb0faa16c44c944bb8b62262225cc2ab1b3a023c2b895ca85c3114405992a503e609640bf88d70dce50ec23684732746135c03f82e108260aa404484b90e6e54e425d88ca8e6f1c845ad877d0f96221225dc53d2a7259ac2d88888897312ec26b88d7274607cc12c87210eda0b1416584b92dd61cdc7ae48fb890e27da25cc8a11006082c9b542e188a211b425d921508e602cc46b86e705c217fc14f870125661db410084b885c31c84155821505c11f066b392188b5707e417041f38166374c0f980b303ea1b9c38287070f0e45120f9c0b303ea1b9c22887210b5607cc2b685f70abe165438192150f0e11d431f83f52aa907ce05987fb03e5) (ReplayFast.packedGroup 6 0xcd429aca53149e4e0c19bc9b513c6131c13386492abd0cd62778725066a083ca1d433588a2146c00c92b5071a14f415ed39f2afe528c62b813f115a28ec4ed8b6527d9078e9f68b0b2c6104fe30c8f5a806b1c9422880190f6e00d452584f9041e11b201ac51b0032528c01a8a53149e26d44f18c57098e2c2c9f6403580321edc392845109f2083c3a5922d15c61fb462493f505fe2aa200cc1e30e4200d47e885350f2200641038de108c6027429f813e83c71c8401a8fd10a6a1e4400c82071bc2118c64390691cf504fe7e880352096006404e87210a6a1e441038463066a3fbc09f80351fa21e4400c820715fa574c00c8035013a1c843738fd10a6a1e443bd89c5040e1d8c32289bd1392186c0f189b911ca135443983c71b2a222462382cf1309078e4e485c90bfe17dc6828fbb1e0504fe7e880350a6a006404e813f1399069e0dc81bf06e506562fc8fc4806b3f4429a8d61066e00d46f0819514921984a8c878103c603cc0d38bb283c700d47e88535066e35840ca8a490cc21e041828019140e2f546ac844b03c6293ca8c89b30da20c6c4f082bd12fa098c8429044857b358401a819514920cdc5ea86611fa210f435f8891152a28ec0f18191149e1c4400c8a071ab2112c36881e90d5e172462241959ac200645038337006a19d40ca8a4f1bc24d4c50b82bd148506566f08fd10a6a065458040359ac2006450383371fa21e54524878b149e285c01a8a4326a60af6323844b0e22186c3f0886b1142505442740359ac23f4419b85350e421bb4332878522523d7419b82391fa21e6437687210a6a19943c28bb31ac21e2c52780190f2a29245038035282a227c15e80f109ae20b455f926f114228ec42a8f509ebb4be46b08a171eba35847e8879913c226cc4be86ed0e4214d419b86650f0a0c143c58a4f0e221e54524861b00321014503893904c6112c661916d101613ac27490829ebb172497c8d611fa200645038a1708961e2c52787110f2a292430d85f9147631167948fae866f358401a9311188a0cdc4e54c459ac2272c00c8d61140e285c225803526221c84077832f188a332c97c4c459ac23f443c58a4f006a4c443ca8a49188a59e44504f51984a27d274cc94b220e261229fc53f23b922467e885350e422242427c7111fa214d4390884e9cd71bbc195877e9c57120c53e8a129bf3189c7cc483f907e34fa6e3c5d31bf1358600c9496988b03bc7e885350e42388455f82cb09ae3d7436684ce952b18bc6b081b50d59224697b84cb1ea2133a19bc32f01de3f4cb3e41959fa214d439081e30efe13cc8fe842526a20adc6224035806a272c00c946d006b006401a87211fa214d40ca832d0efe1e0436086d10cc60b041658337140e285c524871108963fe47104337832a3f4429a832d0e421dfc36082c122560cdc16d8e98866f06547e88535065a1e043318035003216d47e88535065a1c843bf86c10582118c19b85d305963f4429a80190c3638846e388a1085e2d948d2932921610cde00c84c4806b0cdc01a89cc88c71bb4333877a806b3f4429a91fd006a199c5804337832a3f4429a8721065a1dfc0f18a4f14320064a9f41e38d7e3f4429a84f3066d065600c947b0e423f4429a889103c6072c32283310dde06543c587990f2a01540fe912b059239aca158a951486293c52489e1133225f4388861b08c52a5600c93e5152a2854509898d12e2174c38892d0952b00642418a0313a629a4502898b2a2e25ba448ca951396065454a8fd10f2a29243c58a4f0e221e644f08019140e3fa471588909fd31c440fc94f9133222849df4a95832a00647e8878b0f321e542a38fe9152a26fa7f4c1951fa21e2c3cc87951fd228544ea8a19134e284c2e993ed111a2cbc44893bf03f226327ffc71127ed3fa60ca8fd10f2a00643c587990a8e2a562418a949ac31af485648919c420b2c4484a959412269450189d314d22814388861b04ce1bdc2468647111a224c5838b2f15a220fc1d68a94832b00647e885350e420654a4a453f8dde1c8429f8d609fc3198c7204d0d9a1a28526cacd9513890e061c083b29fa3006476c4fc38dca433a6cacd9512d13ed607791589eff18bc3554f698ada17d42de4f638b4627744f8907b12f13d7e4d3826113193d7639080ef065e0b0a7a8c0e926e101e60fb8078959f1bb453d81751e7e4ac45674f3f82ea1b5a03cc0af00f13c2e3648f0a9ccb17ac2f6896c956739945248ab3147139967328f7f12f93cbe29e8a49147216c62f289f28a7b16c429e89f49e5327d41c88a3a951b27fc5468a2a9e2b280c4e989a5140217349f64f118ada472a01acd07006916c62ef85b09e0726ec61289c49d27099c4ed4e899a962132733cadd02c600fa535c2cf0db113fe1338a6a806b198c01a87891cce403427f4e6b83ee093c827825689ff071435484ff066d399e33187890f01392e2fb856d170d0c061b7837524620bb40df810f0601390637794fe9c5753e44504d678d2e27c46adc5e5146d351e75189da9a1b1b944d84cfd9f7630aa654c7e313b532164bb8a83030931c651587e312e9316ea168ee098831f2c4f885eb14812f664fd8a0513ce316c5014b69984a28425add6f713fd2cc60f586a89657487437b482d905a135258bcc492b89295e2e68a569567179c4bd4a8991261bda53fc02d2411))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x395e72b856d0bf65a7c7c5839b08a6396401f4fe993c613744e94e578bf61ba472b87009fa705e41884e578f4e17ec2b686e91bca3f4c72b8ed89fa715b42fd86e91bca07ecb4986c51fde015c02a8fd31fd202c40bc83b30b853f4e7f7805500ae1b143c7879b0ada17ec3748de503f65a4cb4f863b007e16541f883b30b8605e4b518fd30e4d3fbe2b685fb0dd237940fd96932d3e2bec8008fef0c761654a168d8700b207ba800c6e91ed219747254fef8bf615b43748de501161b143c7879b03f63fbc14482a1016e01f407280e70e4d3fbe045803b0f1e1e6c2b681fb0bf65a7c3748afb044642c408491f70ada0eccb1784b5099a1c9a7f4c1fb01be51aa7e9c1f7016203b45a1807d26ea022c1fe803e9fa31ba438087a70e0e0a847e2c957141e123c4f64f99915a31ec90f4bc1a3c2294c6f4875482e305c45e04f5dab161f5a7adc71f0a06083a7a8cba9061229ce53988ac9e531c945f94f159356147c4d44f03abc6210a62fd5590ead301eaba803e97a7258c12f85750fe626044fc8bd3180d2f2e51f8a5310aa2f2c8e38a509797294c401906504563c5451f8c7513ca317c5268f4b10be291c5e58e730756286a62fca53147e3c5442a8f0318bd232622a88c898bf317c5234f21945247847e34f15a92228fc401885505520a9c14a898113ca26dc88e89cf05960b3c529871f1e422fc478a4f21900628fc1548981054e279414a89b7223a0b3c52988550f363c563f18a4c9e0728fc42a8f4b0ff629343f189809dfb036c06b8477022240623e5c7cb145139ee3718c750f6d39e62f1862519f502fe428885915461fdc4038233031202fc1064e6fa47211b226cd15b144e28cc26c8a089bc31c7c6f04e298e3e1e746f0c7490e8e0b9c6c04c09859e3022384c6e90e113746afc90cc9b2b113c8b64d6182721502538c56d170629ec18f8a709a2b1b2c366838a8d6f021c35b45418a8200642a14aa5954a2922065c01901953226226844b1419321e1769143007d31167e48a1a984f00642a0878097cb002405c4bd58d8e1b0c6cd8175228d2ee63a383fb0ad52a5620f842b0ad1225e54a8097007227e45858963112e47a42508a34912f11dc238839b08aa225a54ac6bd0d825a4c54a4b0185363a8254ac6eb16022a52585d72316030094572c0970542484c06d4a9593f2258c4db89810dd2291c52fcc171435243e1318ae5103922463238a4691131134514484f8f3a1d243a3850718751f2e02489ce8f6f17545c247218dd2309a308c1f9044642cc04b81bd007d182673c8baf2af116c6167830919b63c9229ac6dd04e20c24561849598f63c92219c11311b9101638e95cc83c70c2471493ec806b00d40f184050866281c00c94a300322944524851b112110ce527963b09f21c7400c943b1de24a0c969930d020e2372202c1e3006a2994202963b27c9101624a93ba857b047411741e3806a146c00c94a303c629445278a490e2a315c45682bd092a101215ec01914a2292438a94a30a36315c45682bd080b53d450342bd947600645288a492946146c62b88ab115a215425382bd0bc2114400c8a510e2a2924324886921760f1c38e84f90fda117430c84a70a8610141f0857e857b117451887150c92315c4558869217622bc67988ad10aa186433c8433086e0f842bd41e38a360064a5181e314a6292c51e84c70579078e0f18035092a16d401a84950a360064a5187211a2a4f6a24ac7a509e6530a0f1c1e30a6a28bc24a8a048a6b146c00c94a30a6a177c51f8c57115a280451f87151dfa284229ac84f0c110af662b861918a1078ea4981e30bbe29620f1c51b03c655c427c8451057a09845f242bd8032528c64441e380323c8201ac03503c6292452182bd0baa27d215ec0192946146c528875b115a31d45218a490c8e20744d941e3806a146c00c94a303c6293452089df13621d6c4568b650f964fb20f1c1e3003200d428d82bd14a64e0c4da89e3148a538413385d32abd0af610a801929460af428d85350eb622b45b293a10dee297c86a8a948a6b006452389b713ca191c6e893ec857b146c00c94a30f6e39bc9b185b083c700d428d801914b6078c5288a4919da290c323890e83c700d452d851b0032078c15e853483c729344ef89b129c2078a15ec51b0032528c15e953d0c221d6c4568b651e2a29e4241947d04ce269a308c019148e26dc8da89e4857b006452d851b28760e3415e4035806a15b44448a49149618442da48898032528c4448a4f136a278c133801914a60c2432493832d99222601a8889139615b4308946c952b4ddc37b45b194be16c437b4889806a15b4308851b0032528c73787b70aa25a3c4448a950bd6279c24189e89113146c00c94a3152a0064a518a5f0dee222c584851b0032315c90046118e3a0064228928b09f21edc95a9283073a4b4c17080e90c2100d601a88890b6a2922444c0350a360064a9e88892946177c54a48898a3600644448a3b147e3c044ed81e31359222601a851b0032528c4448a95940e2944448ca171772315a444c035109f0064a51851b0c32365c390c019240116c64458b092b52273a29fc7152abd0cde5059553147d0cd67948a06806b146c00c803528024a0c5258a53066e293a01ac51b003200d45268a4913be26c451c8715175222b45b285b127d900d601a851b0032) (ReplayFast.packedGroup 6 0x257246ac7150dba378c45588b1108e1f1c46a8973089e12ca46ac06b1e92256222dc05308b618465cc879d2275116e46a8ce10c22237404b845b0b2611da308c61111aa3384172871f217a07e4163813319e2114c2288fd9187a11da678c46d08e20ffc2e2461191aa33845cc81f905ca00f401c86370c2233c437d84512876434c92348d597321e1c0fc82e50e3e394c46a4b9985ca1c7c3a58b991b7e0064729c4f900912e66172871f0e921d2c2008b9903f2394c01f91a900de482a729c039022a23126dfc2e50e3e1d2c0fc88d480a707e417282a12146088c04e8091010e33c2028c05300a2013c0024cf183f20b9438f8cf09abb1e7c3ce82e513b2357415090a3266935763cf894d0f3e1e7485c89d899e348d485e4cc583f222ac4238ca58966326606e82c697330b9438f87490e9623745bcc10b23510e0e76683830b85249e3128dee91970bd43a448a98c3227ba442c5e717f920563118d4281ff083410480ff1029220e5cc86591ab92086323851286a7030c4498ad121b90d3646e82e905810cee38a8e2e849b1c6c59a4213875647e200dc3210499005666291da800f331440e4005a2be001c73180050426006c72983531f2600543758ebd052a5834126878f0f5207f419d401586a63e4c00d8e53000a001c1099293110640ac3728015225a208494d86e7069a1e3c61b9013176e44c4b21860123de3c8c1d588850b4a21744318b6f0fee15f41e092dc802b0d4c7c98005000e084c9498015047a45a2410d29322d2084c41083531f260a84154801b1ca6220c3d38b7919e120861a98f930036394c10996691106001c002801522be3d2c06c80d7012a04340af88f119e10d4e65292928037084c949964300360d4c243848f1b7e3e4c577879d0f564a6c8a5912d115240ac36f9669000e0014410801522be035c04a807f097e3c8a454c007000a1bacb0681fd2e2d12fe184825b18110d4e00d9643042659a44418007000a00548af87050dd61ba4373902b22624a6c94983ab0c9a121c2478dbf1f26035c11e8095225a3c8c184825b0f85006eb218675042659a40038005002a12fc00d86bf0da21bac37486e7205644c494d92930c9a121c2478dbf1f2608f41508353225a3c8c8a583092051006e25f96430cea084cb348007000a00548af9293090e123c6df8f931d7a45cc154902b23de1b9400d88cb1aaa140c493844f06a61b143a388dd110a1c6462643538a06458423680cf25ae4a8200dc4bf0426590c00280072526123c7c98eb9225a0aa48f781d305423c8c12c86751106006c16788a92262392c44283531cf21c848ee882710ea4a6c3918c98915359a410996432526123c7c984871b7e3af481586e50e0219d4441859f07562f448608927089e455a25fd6432526121c2478dbf1f26084c3c8929b0dfe001c33a8005115244c436d87ab225a1e748a5961505420aa48158f2323de0c2425f517d889e31328b9c09302aa034a8b8d0e30a0606fc45e51618a0611c244fcb6f1a45220e44f913111064c442ec96429107227c8988007000a220c00585d52c85220eb21889f2262001c00285dd11064a4c243848f1b7e23c47c9489f8b92001c0029293260e227c374870122c21e9c8b4cdbf090e590a8b0c6e9000e001400d8e4b110a002c2f09642a2a73b4c3d58f2705361c2a162c2c50e09451602489cc858b1c1c30387b4857f0b1436382bea2830c147a4512f84de3202895c1db144d44a6374856d1d92449e8f585c2a23f1bac769815926ca08f402b917ca23704440ad46558796195430a4b3396661bda88bc453073611d4016859aa21b249400c8940a2071c4c88151078a421474881c9b7003226a2872c7232e39437e4d789b72796193428f87170ea9435632685d5006143461ff8b14a1830b8495250a1827203627e8c653006300c45454d9d87fa145257dd5bf1a8523867bd8ed30dd2182a390ccfb2a95076e7f585fb03b61c8461b8a348e43076c390875f14351c860ed8f4b054217ec2458c3712c5076e7a582a105123fac72b85fb0dd22bec8248fd103b61c8450889db12b22ad44d641db8ea20a841448f3b0a3e148450689bf0e4a36742b881db11c11c867e88f4b05120a8439090a112911c867a58fd10e1e0a8439085fb0dd22bec8608cc0a19f00e428a50c191362c245d4894d2173122c4ea50a18942268a843c9c32107252c835c4a11375413e529851f144d1c862fd86e9172e1c82825ca0f1432136c506502188463582390c6e90e4217ec5884ab5a96e4422390c5fb186e135c82487211e960a847e895c109ae41247e884db20412aa622883591552013ca608ab4a0433f447a582a10bf61ba457d8feb20421144238846d011e1cf46f28aa929821b0cae6473d8ae21cf2810ca291352283481089d69fa317ec7e850218e1e2eac4568c7b1586487c4a2473d86f24082390ce570bf61ba457d87210f3648fc362904b05ea087439e8c3b2e220fdc23a504b8f3648fc363874f0c662e3404b88c4a0933fac76c4f079e0e00646d348d1858e0b0409988d09fdf0ecc93d80591fdd41160bc85c0a06b0e44adf4da79b4e32244fd5025aab2273a74dce9b13694066a7282349d0b3a14529500d943e187c513500b9cba2832803c9f7072228f2801c9a90612275a7f7c65d250d395e5bc8e570f4e3b626d3cc891b4d)) (q (ReplayFast.packedGroup 6 0x1ccc25982cb01ba0afa934c61f12ed4026200802d201135de927877c815b07f41b6926900720afc16086bb0e4a35dc93180ad01e949a60fe92691c0a093a968c48312e14b1e0f292d4a5631bbc8798ed7256118463088950a33f140c8cf5127a24e16f2865c08721954af617792b78f4a1d3a958c53900093abe4c68eaf0a4200644ce52af8f3a5822955c1fd1309451600c91449ca709ec00e8e52a5470e6401f4c478c0a311a950c1b502d14a6e0da81eea5331e6c3008700994315b4650529383de1aaa946c1fb00a10bde94982f505ee237494652938e361e2c945528d9b0222f2945c7490e9618dc6c0408b81160142944d6871159451e0bc85c2a25314e48a34c0f8ada3b848948c0f076250b283dc5ef20f54a0e2f78c5ca4ff0a846e952659bc632c444c52538e3623a2928c71b0f0e46ae1d191ab0ef9493e2158540a49b0c146ed52459962315a920c6bd0d825a4a91cd4b70ead48d61b88377038a07c28a3c53b0009366e1008050835f4edc23640b18162014209bc1750bfa366c92c8137228e4a6493f85c1015a49ec011825502de06ba913c291255d487e3d3964a98b7080c77045c38622316c2e152138f3a3af2204c5cb0c9e102433c48b780ae22da75fc6e91d7d397672e89d7186a26a25e5cbcb1141482e450920996ca1bda903c77b0efa35a4901c13b000947f61458b50a3f3024c08b8470a3ef48b43cd850b213547ce150809501ad47c61538b12a3df286c4fc8487146947ae22d89cea3cf27cc4fb89ef077227c25edc30517b5479616382c102660cf28eec2a90ff5475e3268b6c9b731bac6dc51d3865e0cb400251ab88561dcc2a050af88fe2832804c2c32012042c01f4ea1963611c478b808d811a0142747c4ef1e5116961dc931b0b491f4616787d09cab1e9c711d3832c0d2f065e08a449bcb37141644dad83ee23e268ac6eb03ee0a2485b8055026e32460bd8834990f15b45eb859707fe42ba62cc32506460012603c7950d8a1afc8d54bc592ba124450a4a77874229dc0284b91891e27d25c3ce2727812c6e8f492888d6f023c02845b78b2e16540b3839d007d144604b850508e10f6622a845300a106ce9d18c90833f06c45c3418f8bf216da066ca3f1456147c50f40c786320012048c3d901220bbc14b81ed0f462e3458d8111282d024610b80910f4a3b62048c29707b2063c1778217019a02440fb81751caa4a5ca09959b018e451c0cf8376819b0bbc00c8c590802033408a92d91b15033601f851103ce4e42048c3d905de0a5c04885f91b1606cc36381f917221004643803f03ce0ddc1b780cd029a53645bd8dac8367085c048829707b20bbc110819f27223b620c7c6cb0ae21adc5e2409187b20a5c04881bd02ca18f49218401031e1b0c5c8409185de0a5c114822101221b1c5c88401007e079c0d980cd06ed063e1778297037a05940c7863d080232720c7cc071a2a0dbc0f0818f0cdf16fc188866e9a2b04b4a6c8f08980f0ddc1b8818f1c4616fa5dec45908ae0142594cea90ea916de2b6920287b3085c3b386e90bfe2ca210bc21704320ffc20085b707b20142594c79f16511b563248a48835717f40f681aa8b6f023c22a847487b3114c2364219852e3a841768c06842f0a5c36586c103f6085c6f283d90b6e0e6c1ff8de7190e025410c91d28b6f0f6410b86cd052e21fc31c81ed0b6e100423a809504324f9a2dbc3d9042e21fc31c8de7052e321c01f809500461b521ecc2170d8207ec3658de50d8e0a5c59a85b710fe362c1ec863d190e06f404a8bbd0c7916de14b839b07fe362c31e8c87037a02548e9421783f20a5c2fe85ff0bf2085c1ff8d8b190e025471389ca842f085c1ecc4010d9a11b210bc5f90bfa07ec0fb81f90d9a0a5c17686391b1618f410b8c8703ce02540118dad0b6e16cc68a8e8f23ae0f64a52846ca3af015ca6c836d06de1e940ae4e8f8d821b3436580190f1a0f647478cf8a3a70ffc01f8bbd80462ef28e5c3ff08e9471e1658414a38348c418c8372a37b282c26e8a288cbf197c32e8004987f149c51348ef91de30fa8dac7a5162a0dc28d4c3e71a7d46964a989e9093627ea8c9ca4f0d0e29428c2c793160545a650f85e312e5457e50a895d091628ba8abc7991b81452e50085df140944ee8db88aa958b2b1437b50a791162c244468847214d44c600492b2a237446c2b0421d843a1d3a896c09522c14376226916ca17b431423983fd022e145285cc9e50032275a815c5030e952d561518b54a05310dc26d8e3e9f27113c99e4f8d8a064584236807f071a3e32791c71f1bc2237428482e90e95398e4db89a71b262db2729c5ef0fea2e9a6dfc29b2c3d357635f9617218a0254ae791e899c31d443c8964a992f0ff45dd4c498cee0d2a5ccc333000923165d9877d08561dfa45bc059067918461c8894e88b7116c5cc879b0f0e1e7c3ce805303f20b944628a1513aa286c30888b714220c1489d808f04460a7c14489711b2601aa46ac2890445231646286118c22116c1728455011e325c0b38d8308e118460298610918b2e643ce87870b1e116c3cd805305ca1c7c6ae88b7060a235451a848b12c5163e22d8b990f0e012472990ef18923bd42c748b788b607e4172871f116e01bcaf588c491ab3a9c89d86dd03f211540478223118a0a7c2d5847101ba135cb5588d50916) (ReplayFast.packedGroup 6 0x1c741a6879d13b2003c4ef801913ca27542908bbb071a4b4c074854313b604fc2f089d0833f163c6078019001e067c5268a150dba1c741a6879d264a13e4228846d25a603bc778809301120e342c78997040228e466c821300a253041bf839724564fd42a094eb245a185c42189b12bf24794456825b0d82215463d85772c5217240d88a40840313e4228871d040211b477880930a8508062c7800f132e1c741a6879d08a20064109895d04021d02607c4f908a21c74a584741949a285499280510ade53ac4d880a51ea1080627c871d0401067e3a0871d09f2163c228800f0032084c2368ef1071a4b4c0748f270a86067c60793cb1e8a132c28d9397115a215463a93310c3204fc69c96a8981f1c74375829529d62aa66ea8706833f1c7427c845108da4b4c074854301de33641a6879d02be3bc42c78f2701e21d04324801904261ba4a608aa90a3615c4915837929d6185c0cf85c90dfe17fc01280d90142303c4b28fbd1325303e60789671ea31b7c7a84c0f8c92074c7de8df10dbe26b23a0c34d00321e748f74213842600649c19401069a1e7438a91ee8a870e7446e922e8403114400c80f1040243bc7d3854323860b221a6cd550139084e386871524924cec573800f08b61e1c109930308c6303c91d91290e821c641a6470985521c22607c71924921c3499d8ae70f0e084c231832d22521d04007930308b61c541a6c98f069a17fcb25446387462df423187e9865e00121a6c973069a287c3f188590f8e5b244eb87870dce1fa44aa8fbd0c8a45043be434d8f0e116c2fb909d0ada303c77081fd06560d3464b47e992e6275c22d89eb19fa287c84e87e899fb17bc0e9861919fa1f8a3f4c5f70fd2303a573c71125f5084e386933b0dce003c924878700ea4c0cb64845b0e3228844c789a913ae191c9a282130f364cd48098a1f15ce25ca109d24908b61c644c7870d26761b9c007878700ea26a4b6489d704b64c0c5108741265226a45108787001e1b9c8098212a68b492499d87190f0e27f49a286e7001e1e1c5e88955090a283284ed2291b0618dc84e4213a016283492889eb060a175410953459e463b6203ac1fd065639ac3be842b0ee6481467482c905d201d407a533b8e2a1c645145057801e1b8cb789056a66b1e7479153298e32191c988c9eb12e65b6483d530f90ba2072984c00f145e484c4d840178dc6005a983c6e30b3e261c4ce8f132ddd2bee2f7839115f54c1613786df0b6139e65488e7911412bee3128afaa3f759144f1511b952a107c88d415b82b6468e09691fa8d3f1a7c4b14ef9a346253477c8946a347468c13a827112d5468e4c3827b12c9056e8fd91a302b54c0e38c8a22a60325544a78fb112b1411e38090470e094bee38c8a26a0531c4c81440e181c20b22499c9971266264a5b5c7151446147c5b552f79d661d5a82cd5ff20b2261a914c71f24512cde3768b369d1b12845074bbb93ca1b744ea479b801e3a34382400f801e427c5dd8ed8801f003c3cd89bb137e3af4a2f52f592e6149c4c052f3982e263296ec94b2533305c4df51f7893625126bcccc31af1141e2838b14a1f30014057831f21f1426e75e8954a133149c4df503192a211344aa4adf95be168a795d611142535162278d4513d53ac64d3844f13512e6650d844f14510eee4078ad10fea202c5b791db25ba0eec691400f9d622eec4dd8eb1177626fc7588bbb001e17ec4e38eb11776267c00786070bf63cac97f8eb117762e641d591db12d12e665cc8ad124921f7a758ceb128f53cae00785fb0f364fa41034bf197e2140ca1791609d63427c76c4e999d6226926a2c97312aa26a460b8a2097771e6c38f91f717e1003e3cd92f1001d2e6622789c0801f1e6c0078700916b015c02a867287a340c484c8fe1173107ce4ba8b8112e106de4b485e9137506764b6934512e1003e0f981b70f362eec3a58d452136185c0ce86bf08e21bac37486e728021b440078da719861f7c42e885703ba0f420f9c1b70f362eec84d88b50dce5004001874b1a8a3cac37486d1001e369c3f088ad171a0bcc8128e99255e07ca74cc1b70f362eec84d88b50dce500491f80030e96351479586e90da2003c6d386b9100e0b2c74c4f2b8d7e11c203ec07d00a112ee79584baa13342648948d169d33267c74c89bc83e707cc4e750198d820b1a67cc77d027633e25f1c32506e522264448a0a977706dc3198d83033a2f8c76c41f38dce3a9c37486d10eba194c4ee8f35145a019451041b78f361d1c0db85070a163b620dbc8b50dd61ba437386d10f361d1c3a481170596067401f8c3b162a48b40db90250d5219145dd850309e6369c3858bbf1d521f84456875d1ac63e1c661885d03e626ea7c3ca130a4e28826b1cf87143d2eee3cd86a90c8a1bac37390250da22eec753870b04b22efc754875d115a200c63d822f0412260a5ddc79b27d23b6245ac79b0e010d6e63d9019133d06763cd86010c5622d45dd86bd0d861c0c3a38749022e06dc1ad803f07fa0fe46b1819d2e212eee31586010f3616545dd8c97992e1d1a5ddc6bb253122d63cd8601116a18ac3cd86010d622fac5dd92f18d761c020e1c1cb03861aa2641c7230dce1e4c6414ed1871a3b428d1d1fb007604448d152e982b21eb41bb52db80aa5b42958cfe125614b660f2832306e94b563898b2f108e))) (q (q (ReplayFast.packedGroup 6 0x355c12c82a11a35355e6908d498dd21c1269cc6e921e134863c895bc9a374b044cb4cdf89b64b0266dc0491445318e79282cf19b501969448064981704ec78447418e8229325e5c4db0d671acc96247418dba2852170c48b142901b610387070b92114402480190426430430082e108da135c0368a53148e27e451a8a4d0c3610dc605406d840e114438382e108e6012400c8705218218043da874126de1144392831516a201b49654741840e1144170846d09ae18042e4804904261d045178a2d14663a1c30d8d208e83081c22882e108da1804a7084d70092084c3a086010b9229145208edd0c3638fa3a0c019279618042e4804904262f2c5688c75115e21d43a09607264227a46be9324979700649e594e10b451f26204860a8f83081c86084590f4e182a2e2c09520350d66429930e811f012400c859f0812217c109808f05520a7c14995c32a8a194c7428c62811f0124204885f0c0e1c1c99083590ca6167c10386d3003254ec20486070e0e552437586d10d761b042288963136e27943e08cc11852135c165846d08e24b4caba808f1a7217123e0c2650f910d6600c80490b3e102442f86eb2642084caa287c1126e194c1ac8bcb136d1f06375859f0812217c00c95452a76012499082130f82187c631c4f313c91f466318a2c88b3102430387a70e161164204860705520a7c3e84c638ca628d23e8cf67254a13bc3d38f2726b61c023e0c4090c0e013c22c8049003250a432989310f8228b47b387a710be01fc001870b262a27744d7829f097e513a3e0c04f0ca6284c0278019090e24da369c29f08a2104c04a90c50d824e9c86d822488f7283ca0295908813013c22c80490c7210242e480110032012495294710da6311410fd3a3043e53848f380311b9a2902204c04908b24e8c02780190426102412c82a9053e0a94149919927961f047b392a509de01fc793838d188a4b4c23d87251eb91f06024804f003210241498cef053e4664154869f054a11649d1845d042651c43da95c3188a02943e091fb2c95102622c804f08121f42037c06f00a11f4600c8049188a4c54a3893a308a2084c990821f29c214843a091e72c0622b426b846d071a51243e88a39287e29023e8d0d50bc228da10fc21f14991f061678c350f81102620484591ece4a94277870b0e0e1b0435d86eb2b9a4b4c03787d12aea34e497347d188b24a942778049009e006467787ab188a4c541c693a308a2084c8cc847b1e8a132c28d87d1149a291c51f89f90c8e50fa3e8ccdf0fa20e9223dd3a308f5102600c8049009e116420492a5188a4c541c693a30426318c23dca53147a292ca148a450b9604fc6a4847b1f5d318e024863908b2102495280111ece01fc27782cb2746013c00c821318c61aecae692d300de346c8588d39872e014268dc4590812012431c92a500223d9c27782130032013c9d182cb00fe318c35d92d322a61bac67791990e6222843eb8c7504b64dea631cb110e0e466412c87d688130b2c00c804f00924e8c22c845d094e084ca3886d30e62226c5848408962f0a943da47c18e62228c4368cf31142215400c84a7149a291c7418a3f0c8e172c6be8d390f82368a204d3a3262a31142048741147d102639888a11146226c42a8c7519e621b45848741149a291c7418d351a7210241f047418a42388a369c04926410bf651f8a5310120bf22c7c6cb1a361012260c5e11b2d12ee32f85c082df17fc0b744b78c3e4c2a19ed0591292260c13889a0835f261c184899c82e726ac88389a681db3d9c95284ef2951013e076864508b217fc37487010ff60a4c1528259181e4774024801904260cf4ae187b50cba197c00c8d9308a2013c28d8135035e05cc26b846d25a61c9481283592d9a267a1acc9e5133a3a1454741af9b26226c58491e3275505ce39787331d0a46349ea404f803206bc26b804f020a1c940b99578820b114408284d506b24aca027c0ef0982013a0d7c45108e23c9c0d7435b8e4a3ed219ec0ed08b217fc37487010ff60a4c1528259181e4774228801904263d9c95284ef0f4e01fc793956309a61334392851b139e3c0c4568803281d05ce8128d9306b62282076c5ff02e611642ff86e90e021fec14982a504b2012460791dd08a2006410984b72b861ed42c786c30d9615c420280ed067a12ec7a283a109ee2c5a25dc47300fe3c9c16489c5130a187c7ae40ed880a1b2c361804900321fec152829323ba570c6078451042603b4082851b027612ec16495cd08da135c30489ce8b1f096422885bf0b7a065c2c78057076650b4898458f8032114400292e5076201446c392730c2e30f4239807f1eba261225bc6e91ece4a942778f271e8a4b4c26686c30d6a06c429b8c6a82e701640b984b723b1013e7858105080a355c02744598b1e0aa43fd820682df0a4c4618bed036a05ba082c4590012015c08244f3951e0b3c3698cb4833f27a40cf8a108093012427990ee833f283c6318a148093003c0cf82070dd20064024871d0e8243bc3ce8afd0e0a2edc15395aca1df067c76c4ef1949a202477850a9938627244dc8969137619246898cb120f53bc651f833725c1303e37490a88e83067c2c7c019009246022a1c6df1d3110162b88050833f067ca1d421f93f2444c5234201822606ec10f82f8833f067c2028ef0833f50ec27c8cd9033e) (ReplayFast.packedGroup 6 0x43544df40e781ce0142045c08b04451156200837106de04440dc803e83f7151c28e8455264904ae17780910e91008635e86cb216d00068fa84691362346c52086e30256265c00089df0042288c00c95f9149a096c49a81fb092a292a0fdccdb004304ac4cb8469136200044ef825b1a36290437181fb1d7628bc6708a4d0e2e00820fdc00113be002c1c6812b132e17240fd8a4d0dce169c302901314721e1c5638a4a8b4f25ec23489b113e6346c5208a15047b0eac22786e3236e597a108c5650ad614e422141fb800204ac2348d1b0e2e277c4d88751132e096c52086e3004328542938c7e800300040108d3b1da64c944f98d1b148228541d58a4d08d226c437197151c450086000800b1a3600846e78a22804328540008d3b149a346c227802083470a9c11e40218b9227cc5208a1514ee538499e40019a762934153800b13e6346c520879f00021c2c50a821329c2288c2e48f92801727cc0058a4b00420a9c58986bf142a355c23640218016292ca1d8a230256265c23489b1034625ec12e80251192346c0109079012607ec38587050c161af435d88dd213a166c100874883f729044d886e30f3a1e1c5178a4d0e2e147c63f40218016292c0d1897b0256265c23489b113e6346c5208021101e2b442d291da8043277c4d8897b04ba290437189c91ede012c38f91ff00421e1c84e8b70801723240fd807f001507ee0fd812b132e11a44d881a312f6097468d8a4122421b8c10886e71a76277c167820b100a1ffc5688aa313923dbc39183050efa19142d385a5a636285211ec159047a428488f421183f611a44d88d1b14821b8c0958997126a293425f89df1d721afc23684d70d760a9c80781a30e5229dc4bd825d004a44844e49343042208f48e3911e83f7068c0fd812b132e009468d8a412242232423489b10dc624d42d286ff0df22e74526907900fe2dac25f8f7b13bd2dae5268a2f00da2daa5cec5a50dfe1ca453b812b132e068c012846913622bbc69d90171dfa277c03f87448b4b27cc2d295012b7516960d1872914ee25ec68d8a41224204ac4cb8469136224d4526930513be1eac9a141fb8e5229dc095899708d226c468d8a4112f6448437189f31472182c0fd85a513be0eec7858f6f202e47fa0fdc25d0e021afc50a83ab1919068e4f981a308da396423984d700fe2e746e881fb1495374650a8d578a0643c20fdc72914ee07ea5cec6052e461af42af92910b2929de525871323be115600c8a2283f704ac4cb8469136216943a289de83470aa423489b10256265c68d8a410dc624d422486bf08a21c145588a15144607ec52587130346169480b89df2c1e29320fdc79f0f0e37420d1c12b132e11a438985a51aae5c0c4ef412b88d2025405c812b001611a405c812b012a0a844f98d1b14820e340fd86cd0d82403c8628b1107fa068c11482cb0e86292cad98ab11471068e0b081a315ca00fa0fdc2a121ce3f6c0b0805106fa0e5c8fc803e825700240fd84551192432c862816507fa29da05cc095054200945728ca723e604ac5ce80b920ce07ec1ce8fdb2b5e08925ced1f30542329c09588c90171002e2398453001511a650a90ef149a27cc68d8a4107561b8423486eb052a1c1c2e48ebd173a4a94511852728ca484c5268d1b1ca943be14a910713e511a614a89f3142a441c50a8ebd13e611a43d590f08eef02543bb44699d7a11a43da8d1b0dd60a5438390ef205a288c50a8a4d0a4e290437085c913e639544568c7529c22a2a234c6eb052a1c1c87785830b2216344e481fd08d2491a877ca15045627cc8778487261143be14a8a1513e643bc883caef21e3121c51750ef9472346c50a838d13e6290452693a329c250fa2d2d0ef0b4a43bc5258d3b1a36290451c89f30b9e3b4c517821f142943be69d8a4d1a36290451c89f30b9e1e7c6aa8a1529c23e4c51145a5949634ec52687411a36290451c89f30b9e28543e48a23089e330c42e85a49dc709742e88ee283b317443f8880b10ba22ac0c28cf71106076286dc25d0ba206226e8cdd1149941661679148a02f00643c88a2309b628ba7dac2cf089e2cfa785c26325813c2604a88f8892b12547b74dad84c6318a6cbc72322220cac3c883a31bb614ec29c913c98ff29344d895f918fe0daa6a4c717202d346e50a8d1b00a6292c3ce8b9c880b024c23b4053a3ea47740128053132e0a8493f80951b5a419a029cd1b00a61ca478487b5149a1c3c4ef8a15040a35244e48a39080a17dc51196150a4e365a784cd1b142a1eac5cecb9d145d3a0e5fe8a389a93277c68d8053149a08144e48a150e521c3c16787b5080a288c2938d491b2f26c4a138ba89a9315d4b0a85c91cea1c82202c053149a1d0449a84511ece1c9403f8089097e1014a7589b09a373af40298d1b1a92096415089350e8229344d891ff13be265c6318a4b142a27241a690cd1445348612d8c629a371ba475c40539a36292c02996c91391014e1098d211a36292c4ef871b142a0064511844f1b2e185c3a482cb1d0634344d88b3f132e014c4e44e839a423af26cbcd211d7a34843848afd179a28e450a80191446113c6868c4e9a37006451187130e52348450a844f0dd2346c5db8afd2746265c51c906913be2a3c45088551aae0a548e7870a9aaf34343f04d1b9a3634ec4ef4d1b945e006451184db0e26)) (q (ReplayFast.packedGroup 6 0x271a0e7c2430c0230dc1718985138e23044b4899f137e26ec05c81ce85c7003c4e682430c02271c4608969133e1b8c5a489bf1b660b8a5a4c9cf133e24445e848c1937e2d24460829f130a0aa44a582a51372271c4cf86e30486181473d89c90916270c88f9501139e409432692389cf7252c4dc8911001e273429a921f210d23064dd8f8d137e23043d3936c918326fc7c689bb138e2d244cf86e3139223044e1911f0f221eac4e7864d18be39ec4564f8d911e090a5e8c9b9204a34825a4d68504852c3e2b786b6878341ac4e14243961e26ec1e082432b6d0f061e08d3b28c52c3e1e086e728f627144e389690ba22f444e18b0f12962cfc4e68b4913723de48138f8c96932714a3d83c117a2270c5878b3f139a252c577911f138e25a42e8861f1fee26144dd82892532267a59fc7910dce1c6c3cd4b0fa8f60f045e889c30f22447c4e389c512d2174469d8b491d7a26e44c2899f0dc62c3c46f89cc961f52cc7858b3f161e135c2248f8e97a325a41e0801913821b9c7dc89b917a2003c3c789cd27e2136c8418ebd176e267c785898497a327247dc8bd1138d3ee61e08d3b21053e364cf89850c3e1b8c05f8e2c9cef217c75c8025034511a635f8ee2878339dc4cf89bf08d2003c4e689cf1222543c4e187a70782181c42f88f10e1626e44a5829f0a6a26121e0c9c7138a25a42e8947b1cee267c4df89bb0756123c8ed894b10ba218c05c8b6f0fee261486d83c10af939de23486eb1cee3de43d48eb9210d39de4df84691cee1e9c46089c29cef003c4dc86eb27e227344e28b770e0226142e4861f1fed2ca614982c4924700744914469938e4fcc4e68469138e4fcc4e689cf139219344e285cb0db6129c73b89c30a3e522c5944e77a8f6140c3ce8e770d7e1aec8b0846d0e961d1c08981bf211939de4e3947b1cee1e7438289c9138e2f4415494629cef1e744e28e77130a3aa47bd8b130f36096415286c51f1a25a2754c79d0a061afc35d846d0e9643443a34e778f3a409c14d924297a3191cad346098dce1e445e8446980922702121d36f08d227044e3911f11e2272473b89cf0db6193430489cd24264abc62f8605115a31d412146098e52182273bc2a915dd182647889cd13720aa44888aef139e4fccb429723133e49044df8985089e40da234c2a9138e244400c82070b1a273c228898508d226e402489cd0c1223c47b393f300fe5a1425f899e8c1326144e689cf137224444e182c50dd6267c4df84bf0a4201fc73b860888d30064024885f139a27249f986051da611a22c6c6d3040d110e375834100923aa44e1879d0a063af438287010f361b1423691610b1a0e743a781132b8e110c02b841d29053aa64e089c7139225a42eb864d1d5222bc67996f49d533aa428f86db29193cf68ee90869d3b0564146837491bf1c6c08788e9138a3a7481789c7137e1b8400c89c1089e237c4e485cb0c32447c6274e9d821e44a474e89cb137e12444a581590f161594281946c9d3b1c6c3c590690dce3cf246fc00f2292272a087c9bb021e56544e5410f8f161c6c00788df138a3a7445e874b11ba18d408782109d3b1e2c46f89c5003227044df844f0dce140c4de8e9d001e272488f92132c7e2bf44cf9057138d3cf63cd918091bf003c2ba878b0e36473c6c588df2b5a1d2c61d8b4907f63ee246fc503001e272430c8575223e237c28189bd0f163cf28e7c78b0e361d1c28189bd239e267c79ecebd1e79473e38d878b0e8e140c00789c90c3215d488f822b11bf364446f89baa38f4a3411351c3971e18ac58a8ef70e9e058c6c0515f87b244b28a4c24d28d90f4638d86ef07a1450632b8754a24339b4251511fa4920064a005107a2521dfa878c9ad0bbe26c2877c0b101be01f2875c28b17a9432e2278eb316d942de23890a781ca0222386c9cb14921c94512872314a2285c5b693fb115a113c38687e0a143186c3249028a1273a04255872ea0df1e1c38d906ea0f316b4833c3d90d9d2d3e36d8b4e8b6309742d846099cda182281bc6e32c1d13ce10284f28d071c3c3414075803201d280bc715214d02fe13480bea01f1d44b864b3ba7e22cea7b0c751206d3c5e3a891e286d71d441b54efd8e824c7272ad6f11ca92e763a08b9c9dbb003c9284e238ea2388a441c6db110512fe36f84be84f3030c13c41e38186078a3add3810eb53b2e9c097009d771b7cb6643bb8bd20eea750c3d91d41235e09a88d6969b175c5a64e618db6475a407c3d9101d1f263e480ca96db1b74849486181d6218222bcbbd29810bfe36e8b6c83ff115c17f40e588a63c5a028c0e500a1037e06f805081d703ac028408981120142043c08700a103c6078805080e301c4028407b80f60142039c07300a103d60ff805080ef01dc0284009801203d205ac009016939564bc895b13e2290487589dc9ba325cc6e7c4dd12dd355e7f489d69a3700048af4bc1a69e413c5e04ce1944628a451089eb21aa283266dc00112b932360ab8f60874f0e9c5294c7f835e260a5cec93514962934000899712ba26c48ff89df2b72281245cc99513ba3b7445c8b931d952dc650985d712e12dae5c98c2a962f1e4c78c4ac7985a31744e84a7793da2326245894e901f141475048059cc225344b5826913411be629389a7061227522d3c5d71a7d12563fd8b1715f911a64e789bb1386) (q (ReplayFast.packedGroup 6 0x25fc4b0827504f60a044cd89e3032238c63d48b769b2336444bf826912c1364693482691a0b187c4ac4cff83d600fa5f3d1290f012f8e3cb865b063638c25e8c2d917ce0a0c18a8b51057e2bdea6e813100112af635f846c92d305445f14923a35e57a489448d98bb23a1a065c5f901951d7e1308cf68af714ac1858758878305643d68b54871f0b3c83e4365a1ea1bda0e7c28f2c3d035e4dd80d7288d06de1508706821f003c4e681cf021e076c4c2410f871e043c4a581b71372003c9f889cd067241620dbc1cf0bf61ba487d899e821f073c7f589c301ae125c4de40d7821e073c06b8feb210d035e1e08969036e26e44e481cf0dd20d942fb875f138641fc087894b01ae26144e683392a02273c81d8f3d11450f060e783650bee043c4a586e9078215ec4e1875f821e420a2bdc0d7130a27340e783650bee06dc4dc810f1296244446c4365836e26e4087894b01ae26140e7891106ca17fc2bd89cd0ebe2366a808a97139e267c29a89be8ebf2bdc1b2457b839e0d942ff810f12961ba41e0c9bf20fe122c4e1436592d227141e08859114a0d9400787e313910d960db89b901ae261419c81cf139a0d9481d89c90ebe273a1e0c0d7130a043c4a581b7137209c440383c1139a52cc10443c18fee043c4a581b71372003c4e490ed137506de087894b01ae26140e781b7001e1e7c4e48e4513762af44b4801d04ea2f44087894b039e1ba42fb8b2d0781110e1528ab0836f073c37481b70bee2cb49b7438f9a5a073a0dbc10f1296073c37489c5071e27242fd87a91b761c0c1aa89bb036e25a412c899f1b22248a1c7c1cf071e0f9615287fa871f27144b485e3139a18949f8833919fd043e06b81cf23ba043c14a8ebd1e96374c4df89bb071e3de49b6438f930a27144e4896913720d943c388d886cb27349f88e78821f26ec0e791dd12d2035c4c2899f04ba0ce43748911021e34ec75c82a71ef6273c3d4879f1ba6270c4e48abd139a4fc44e29165086e38fc8908cb70ca2228444d82d310aa31ec584857b19ee0e3a087c1cf23ba25a406b8985133e097419c810f139a4fc4221410f821e270c4dc89bb039e47744b4800f13920d944e7878715fa33f44e24365801e043c4dc899f039e477436f83092151043e4dc899f039e47744b480d7130a3fac4e48365139a1e7457e89c5021e273c81286df00d50d9688f83391e15035e0e780d706ca477405c436587ca073c8438feb13920d9414d89b9053e25a459f879d139e2bf4a0d89c487cb073c8438feb13920d9414d89b9053e25a412c80d7133e27341f285f70ada540455e89cf204a1b7c25186170c92344c577ccb118b9128e2cb85b702ce203a1f2c969137227240e9911f1296267c19c8911138a45942f184a31146229467987c71a0a34fc0a1840d060e2abc19c83e518390c1e183814106910d9684381cf13763d2c4e4894b01ae267c19c86e912222bbc8138c0f1ba61c144e79025137220144b4879d0dbe074c4e691651762448432888a3114a33cc3e38b59069203ec21a929481af073c1448dd316ee3d2c607896901ae252c84389bb13920ce47bc8aef0f3a26e44e690ed0fe22cbc89040d7851207dc8ee8ebd012a1ddc7f2802501ae06ec5728ca7015e00fc1b2815f0f3a4f6259dc1f70dd21b3c470c5710d6d0ce626b9479137a0ce41d0c3d908d90ce659d81cf28f226f49b78feb13920ce44708b770f3a273448985f7138a18944dd85c903ee2a5c4b48f7913720e341d093d91fca252c8768b7f0af52cee9b79479137a0ce44708b77039e244c2fb89c51fd627243c889cf152e25a47bc89b909ae114c768846c91c3073c19c8a9712d22cec4c288e1039e51e44de936f06722a5c7bc8feb13922cfc3ce89cf15fa516259dd36f06723de44e681cf1fd626144dc89c9223e060473c89c50bee54044e78abd0c922cea79ece53137523869b783391ef226e40e78feb1392447c8ee9615242625a42fb89cd1cf2271219cd36f28f226f4488899f06721e743c887ab139a273c81289b911c2261425f807f1ece27044df8e7ba11635c2470c9bf039e51e44de8c0f137602e4a2f4339839e51e44de86e90e0226ec2ff8339017256da19ccd91137e51e44de936f039e2bf44e289850dd21c042ff8969133e3fac4e4911f11c2273419c917d138123860e7936f0dd21c042ff89690e0a096457e89c50b9226ec7f589c9223e39e44dc88e11cf5248ea7289229cf75394491894a97f311b41c6857e97a32fe44e24b598bde34fa5a4c61b24c92bde79e81ce921714b45ac48c1abb622b2221d4b3196d090e8d688aa839f26ec4df81cf090226f20e7c1cf293e271c12181cf0dd64dbc17189c908861e444e7864d0db61e744e689b9118225a40e985d719ba242c43a4443938e23044b48243039e1bac9b782e31392175c75e8b770886273c59f86471675110e9b78243039e1bac5bb89c7118225a417189c90bae26e4326844316750b8e3008af6839f073c4e488c112d22d244dc899f04c60b8c4e385d7137602e44a5801d174e5a9c3f74b499692518a171c9c7118225a44cf81cf1392261417189cf2db626e45a4894b253226ea5a4c8c12a1e270c01281a31ef50b8e37388c112d2267c4c2825d138e073c4e485d713760b8c69d89bf0756191c3e18b3b060a237c76e42e3937623044b4899f25ba) (ReplayFast.packedGroup 6 0x451c02c805518d6392c73ac3791dc138be3c88e2e9c67035c6adc7910e464d9c6ad4e2fa476356e89483a29aa7035c11fc7910e46118c11f91289a0b43344c74d038bfe2e0a658cc5d192732c417f4c91914222b471787da96ab136c6ca43678d2e1bac25b8f7906aa36ec2e485fb06ce2f0c5aa897512f225b44b88fd113012f0e51b953b13de3b4451f4b55896e1a5c7bc83550dd636ec5aa83678bf61ea414792db0dd60c846498bc30d8e0d9a5e1d50d178610ac6b04b558d2e0d542fd84b71ef21bac6dd87a9051e4b6c5aa8a4713f2286c98a85c90756340a5aad3150b92084c938895b13e24c9c00e8b5510a622ac3ac830519212d564ca8bfd04ea354a47ec8fd12912d4e6a98bfc956b121c4d347e98cc21fa41d148fd891e269a44fc7a70e151a5e25b944c8c1b22ac92e44b788d226b405d8213011e268c25b82a705520a844d0896716a616262f48ff6896f11a44d189ad1e9626bc2e785890f1e1e9c25b458988d226b44d18f4b135e173c2c489a10426023cb2980b91fee260a2c4c7a91a7639dc25bc9b713563f444d344698426023c37582951d7a4ebc7a587070f1e1e9c2e48607004a36441a384b708d227744ec89e50ca600c44ea44b78dd60a5438385c92a8a26444ca899d00622632234c6eb052a1c1c2e48213011e2a3c4508c7508d24d1c51f446984261bac14a87070b923fda1a3c9ef13a23fdc4c4430b8e4a4b4a047c08f1f1d0a061858346811f1ca4047828103210c961438fda811f023c834410f8b121cca047c16b2bde0c947dc8729075611a474d860d201a00647428f7d096e22b463a91db24d2116444f8ab5011e3414b19810e896f05acaf7872900323a147dc820708a20c9437082130c2e44243ac889f0a3612dc95284ef00223d1497884ca8c1b1ca42348e9b064a0eac3708213089e183400a92688c1b121c44f8e7511e21a5a25bce750e521e3c3d384b71d0911a673a8487091e227c68287a71d7905ae834872902d606443068e750f523c6474d885f24d23e3c47e9705064a3ee41d58c1723b6341442e8eb908d2043a47ecf8f1cea1ca40b581910c1a41a43398697891e3412339c7a91d7a36cc30380b88c1b1ca40b5819122b223f444f41d98db6076466184491dc505ae0b5906a8b47138471943259f723e320b5cd5b1cea1eb47dc872902b2473c82b85a323023dc48d78f8f007a07ac26b84ef087a1a5c573832502d62d549c8900705960bb474d8673166505ae7dc8f8f0d2e1bd473a86170e5205ac3068b330d523fcc16581cd06e50c9639491cf20ae39d43d685a31ee213bc5738fb91f1e1a5c8d7843d09ae46040f5815902520014192896916aa0b2c0b58b328b47056473a87ad0dea3ee430b85a3225207941918b5522f9168e30b8e751f721eb40ac85a30a36473c82b86f50e523a1438891d702d6557c32291d90ad63e048f451d98f5a10fc21e860d004a1aa40f581e5007e001409c9172a3af1c443948e850c2e39d47dc87ad02b2168c28d80c303da2d544839391060a401c09d87591d360014456891716ca10fc71c82ed0ce70984b8245a38b9248742d18b55217e107c0e687790ce5473e2419068a30347a47b8517d8cc618343544c15887a305247ec61f11f94596078807ca2b341a423f9056a2931e3c374872308c6107490351218f2a1c8c6b491290ef5436e0a887ad0d2610fc8e04fb9a0d21ca47c790db1f71108621384210995436e73a8f8f20d2121c7f5889ea1a317f40ba85c0a1530b3c343508d8cbe2dec2e0508781d60afa841c09d0e4a11448ac506ba0d2122444f4d5b9a0a124483446978d2e356a60ac79718293fce3548dd90ce53e3630f8a369e7b0a247a54ec180b2106c82248fd9cea23f42fd8ec091fb1ca40878e7510be49a47bc8e9b1a0a28dc8348c171f1d168e2e48ff32439043e37a8729032202ec08788011e7a0a9c47e82a113b64194b82410f946e02ec39481911e7a23f4371885d101628dc05d8e75054e0aa447e82a113b607742d197050c8a54ec0878f6f0f1e493279ec729032239d43948f4b1e7a1bac3738e851f1a1e9c73b870b0b924e6a7c6cf3d20d239d47a586e72a761ca47428a37113e30cc4568c752ce23e3a79ece751e9628dc39487050e0e1e3c3d385c91e7a3e3a718c09d01ad00ce3d6865f006638c2760c6e9165938c632f800503ca1aa2220c3f90881227e30f8a2a8eef187cb8d4281891a41a20b5c89f20d209641408f8d113e3b04718819124d209ac74d81f70906415c3bb8fdb05d605aa834c61f142138c67608f8d05024e8c3d480251c6202e476c81a3176d3b0644f8f8d274649a4b82827703221ea412c825d1d823a6a82bc61f14013e3e30f89ee913f3e3412c93a312fe227c4cd825d04ee3a6c0c886eb0f521c1244fc97f050209649d18f8f1d3609ac0c880b91e96077450492ff113d401e18e831f00093e3e1408f8d27463e3c50c89f71f7312340c8489f948a28f48039509113e21727c7c7a91d793e36140825927463e344bf89e304fa098c13781911d36266c01289f71b2224ba7c6c259274649a430f89db04fa098c0c88e9b0dd63d2c0ee89ef0e0a28dc9d1878f0f4e3cf6742953b1da328ac0188a109b23025475e8ae50f4e406a140ced124d2341413d95ef1da249a4682828103224e8c6c893af1d353b466c88e9b2746))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac18290791069282642a83bf0aed22e60128213117225fc4b689771f4a25bc2e284a1128922e69d18025042622e44fb89e3092610dc5ac8a0910ea17143f990ed12c1249e25089549173009445c89d10926274c2e284a1129922e645c8927094227ac6c789ee924f25644aa894f124e10dc5c98b589173074c01285c522722284451885519e630ac5fe89ee8b8b0a8457285c4903f538460691b7239e207c30280251122006403486e723a22ae43238a210c36136c25088b92882256c1508b0b0b8947468db94e10c8a191c74b8a46903f46dc60694e10f92191c8e78213148e28dc5108069103e2ae28e7c64713e146de66d89f329c2293403484a1145d468e3919318a2b3191474bcc8301ad3036522864714951a6619580d685fb0bf45268647148e17dc78089f914a6084ca0886991d2e34ca17eca4d0c8e291c2fb85ff0b92084c6068ebd0f5618248c181f729220c9416582fc8f9713743e54c0d92c627e44c0801d1e0229345298f7913ca074c13d88530fe2062a34ccc0d009218e40088698a2ab3034024863900221a647184c0d80323c0426b8019149a27e40248a53042634ca540ca811a852cee59d8c0c9bd303c41644dad9bd22912498c9dd12624e044d795f51b59327e4d89381193e26ba762c5f71d89453638a86492175446e4468b2f27ed445e37687991b82441a7c4c57b0fb2343c7c4510f8f3a1e6c38f80d6a1b32f3410f50b9858e035a69bc22902ce2d14239822307364a32114c2251a6e08a27d7c51d0a4242e27d5c725013a1ba422886ce9f1f1c5c32885292abd3e36245894c9ed71adc2384ee99b36204a46ac1f711a934de365911725190bd66c182f50a1a360c46e81671a6e089c365928d1c5f0e6c2cd4d379b06059c28688dd08d62c3c2cd4b1792ce268c83d89a095a700f431a910e921f44a4b3d8004904326343c8c947091e262239ac71702b518465698e4282b71d440ad460994a6279451f8a4d1cf22602261c4c31342259c4d7951b21b22082261c4c32bea0c2469b965a898753841aec61b17610d461848d12838f294c4da83a70dbe130a0adc987132a260cb6f930680d3035c1a8815b0f22071c75e86e70e0a0a9ca8086050aea00640348ee913a2275c4b5823d134101a637387911b2e19140ad933504260b8c0e38001176e540430285c915fa0d744bc8a4500d226521aec15b266a0d4437382e3038e00043c88bb72a0218142e4835d131225941fb899a86bb056c1a88791038e3af457e92ff04261b9c17180012a0218142e4801906ba25b44b983ab089e45521aec6e702b60b8c3c88d970c8a4cd40e38ebd000254042e481d3047e243c4da435182b61e440e386e7176e2634a80860512e22bf45098705054e27541718001047e18420e3cf8d038d0cb643484ad1d01071e30487910dce1c1400c8ed706a244a406b832d038e055c1ae82c122fa0afa0e3c60906a244a406b8c83038e1914196815b162e1e4457e86e705c65404302951324a64f1410985c900320dcc16587350f2218241a8912901ae320c0e3832d06e60b6c0ad9253278a006426b8e2f288a1374719ca0d1ed627aa717cea102b50d463c886e702b61c1457e82e30ef60e8c8a6835115291cd697f861b0e6a228463a87e11a8a53b2304c79102b62bf43048d53942627c45abc48f12b51826b0c815b2a0218143048b4d92e22cfe4b68aad891e2512304c15b2a0217243c88afd0dce0b8c3048a1525fa074c556823f131a33745bb966110e92ab60ad8611905e2862304c15b2a0217243c886e705c618244f9861113ee20be99a80d68c23191c0e9823f131233745bb8875105e268a304c15b2a02172437382e301ae4cd49e2951307ef3eac69a423f8c362d320adcd5302b5068601f91e90ac20fdc236415b82b61e443738705053e54047c7860b0cc619843479129000a15a40968e3282b73e347c7879102b6196c33386651c5e44a40d0800484233c1c3f041a180ae468a0adcf8f0f2254040d083a3039a056c330868f155a00120adc7910dce1c14a808f8f0c12182c152815b00ae446a0d0c7910dce1c14a808f8f0a7644a433186090c160a940d082110f221b9c38295010c160a4c30482130b9208fc59f944501ae18448ac8b568c230e44308848513d12cfe3c886e70e0a540430582930c12084c2e4823f167e4e8c5ab8f39871a0e825abd2ff1f5d084600c84491b4e11c423691d125ae08420d0cf8f2252198c304853b0f221b9c38295010c160a4c97f81a10426071c3bc82590b9208fc26b8b57274618e49e291b723d207041658735114221544018c750aee532c1c687e11e72082a8dbd44523ea31cc5fa4b57803214246c080d705ce2d5c160917d8012366a8acc6171bc24e8a835c9a909ba2692834c2cb0582035a82bd6c901ad30e603d8c389f73275484b89709f1f1b9c3c88d9701ad39064c18989128e4bcc4b24d978e4630c43bd832d2251356e3bd8e4122512ee60a880048f6f439406b423f847e035c3c887230656365c73582950a7614e4768423f8dce08fc06b8d5b22421984b3640cfa45a11dc0678bb8847f3e3c51c89ad0032287c06b823f146e1b8c8db885d13de1edc5084f8f8032287c2278a109f1b1c8c06b4f7d8c36208278ccd3514712f6650189e70baa2f62768c72303fa5acc9024e85ab46251c13489829c97) (ReplayFast.packedGroup 6 0xb3c1ac4495949a17bc3e54359a23a26da183c211036e228c6798a4d14a6186c4fc8359101217bc4c08a351afa1254523421d836e228442a8a4d060e260410e8a3f0bc618245fe8a52843b51d410e4359912e293210eca4d060e26044fc85ef06b206dc4518cf304220874529861b0f96409c44bcc2d14691f2e5268c5d13c90876505889706b247bc1ec88dd0f3a140c8b0821d0e091d4e50d8d35148d0c1e0db8a4d114231d4607830686b306dc4508c75149a1ba4183ca47143634d44fc41b7949a08443e58a3f1412294c0db86e90dd6291c4db85cb06b106de0db87cb1412294c51f91ef0422409c1838c0f13f220244298a471436217454543079412294c4f28a4d0f9628fc30c821113021d4c2f196b8836f1f2c504863914a628fc5268619036e282c8f78213133a4efc4f28f790f56592c2e490d7060d28263e581b7141647bc8f586998d322226281879d0d763aa455e820f2b59213e281879d0d762af4815884f07fe30ea3e5d1ef141206dc50591ef149a084c52987cb133a4efc4f28f790f56592c57e90c10c0a291c5cc937e8f972934529861b23de08444fc87cb204e27944488981111217bc62e8dd324fe21d412c89630fe631a2448c29f156122268f789f9149a291c2ea8a530f96409c4f2898107ee286a3e5c1b71416225c8f786bf0d821ba4375924116365a6417581671ae906de9f7845d0f9606dc52988891122282699a89ce9123117410989f90936258c9098d931de11f2e526861b08ba084c3e5872e842322e401780690426016c5b5889111f628245ac89e504222674374870705424c8a3ebd2a51ece3eac1bf86b6842301a450d86e50c361ca49df82cf04b622843eb807f04223d9c7904b59805e2244374805b1659282601780691172016c4db81cf005e01a445c89b711f622445b5805b1412244c4ce4a0980d227944db93bf114601a44f286e913f243ec54b89811ca6258a47dc8b9005e01a402d88910dd241fc52941b780320124529402f9972016c4488c23005e307400c88fb13d2283c4d38a09131a06dca294a0993aa412c50c821320b106de37481b691f7016c4488c23183a282447d8a3294132dac699861b13da224465c802f00b6340c50486e91db21c1c8ee80b904b225d44c885ef277e228445187f319e62e9c1e18b589a672dac611802f0032084c24389a313d6186c3728b549a07306c4ec4a0994ee121c5044cf9890e27aa60ec6e9222900be0178ed88673186c19c402f91221ba402d90fb005e30364f68037929e122c4f4402f9972191402d8891184600bc37490fb004600dc5b5821319f228cc4ec895712ea30342b68e5311464efc1ec89912346035a606c975145639e44c8828903ee30741ec8c0c99f3016c44886e921f62fb6250848712a500be374802f20de1e1c198813b0e06001411d84270b81230e30d8dec806f1ba44618d0302ea0a4c5f686cb049e06d401b4c23917227e46118ceb890e286a65cc05b11221ba461588b922b227e49d48c2298570a9c3834c1d8d9615c435b88f8981b410406b4ab99c02256a448cb6b239e22e45b5889100d22ae424392fc96d722e45b58a4c976746b45024b93853658725b5c0691a352c2e89b84b2903f0b8466d479b84be32e217ec0bd255106a639280d682830c5439d405b8352050402d94e10dd20bf434cc0cf01ad0bf602d864919b61d4461184a12071033e3ce87050a061c7c7ad902b019e1e6a0d4c05b1c161924000893e80b70504024864500b601a438d87870dce00bc8378cf9060a1a6440f854125fe2c2c5208a21142626bc2278b6b1766116c8ae8b93101619ac4ad82fd1482084c84e9013035231344bc4b93903e1a64585814114260124510844f25fe084c6614b6b8282415c02d4b0b80b601a43238d1a903f17dc34c814100b601a402485c904262b9440f8d1a95cb27cc4f589ef13d222a457289a2903f17240a0805b0d3217fc2fb8069103e084c024848714512b963728a8d889e313a514ca1d145626ac22786190dca313a504c48f12ad207e03489e928aa01a45078a1112e234ec67e89d48d33191402d81410d3241ba17ec0691572191c509847f140506a651b86471471016e0a08a4d11221ba417e805b242606a4909910e80b70bf452688910bee3c044fc85ff13020504611805b19fa2792304c45b01ad0bf652688910bee3c0430c8141009217243044141903e17dc0a088b922a9050632281411d2e0bf445cc6490b890bf640f85f72746172417e8f010c13084c183cb991b26313a0a0c14100d257ec1838eff13c90c1e18385c593e6336c2478a14860f207c2fb814100d23c042e485ff2746084c32489810c1228a48c189cf03f2171403489f911420c1c45145c580d227e46608c2909ba0b2c5058fe51fad11162478a1a8283207c2fb93a30bfe17241098d1b0282111451989751456276473c8990888b11142e28a0911720d1c26d8cfd143d28264eb84db13c517162e289db13c634cc4e845c583a6171445cca3d19fa27da2e2c34706732dac55f41fb83f628520a0c81f0bee4e8c2ff80250b92084c3258649117228cc51a897513da28ac4ec814112ae171426c8a8d183905062ff897503a617dc5158a1d125217248c5915b09c2137c19c872303f21eec5428141104e20a4183ca0919d505060a085ff12ea09ec37483070692)) (q (ReplayFast.packedGroup 6 0x3afcb8d893504221864617418784ee09ac48481f7121903160c380c5030205b46ef893d030e063449c80290082010c013971b0bce2c14135827d121a24548ad94129bbf00a40208043004e061cb8d818d1272179c030805d239e2ff20c6c0290082010c01381872e36377c0c685e9123119f648a82cf121106360308063031a1fc43f98b6f10ea2ff449e800f126a084430c867c9bbf010c01480270082061cb8d806100c6377c2e485fb126a084430c8e110cf9377e12c8dde830f018402e89191e1e24e47968935042217bc0c34f2d9e1e24e47f58f0f12723eec7968e57121215b47b981829f77395c484825904de34e43d489148307018402e81829ee724a44a0800f127a1fc459789111f5634b4492891509b640ea796c5f7186d3c3e7878918991f54bc0b44a8980d22a244904187830e2dfeaec8b3c951311fc494488588fe247243dc2770bce22145bf818c818b21ec49c91d910f624e4062890904ee2a2443d8939018a242413b806100ba323a787c48d124137367b98935190f09dc0218029004e0104796971b0bce2c12617c0430052009c020806100c617242fb867d1b9a5c6a43dc87b127a003c49a8049124a1ba4787887510e2215458487e3125a17dc4908b6d222a250243dc0c5044b24246178929044a248443d85fb190e246243dc2131212089443d8915185e24a449086e91856122c4804dcd9f761f8a643c93504222d242f79029221930be112821310f62454374806100c63fac49a82110cfe21d442a87e3125a17dc596405b842621ec48a825904ba09d448689011242016c49487ab1d79016e3748c2b1a763d2c2e4805b128224646e6893490f70b3c1378777a11e58b2112c043008200a401386170eee15b42fb8596818b475c49c80c5044a089c12c829b05962454b1691df105224f467981db1e1e24d2062d1d712721ba403f8c871202477c06290270fd746dc48c40c5927a076c49a8f0f10f61f1c43a87eb00ba017c48a827b018a58b41658c2f121a029449051dfa3ae24e422d89109aeb0bbc6ba4f0f8cea084403080630cfe2cf430b86190b923c3c4964c87a3ae24e40308063054202547a58919123a24d410885ef0d0221d442a8c25125a17dc64351db8c36368a8ebd1d704b2456c11251d7a3ae456e8ad8920a3a3474449a51d7a3ae47662f88918a3af475c49e822705960bbc48a962d2412209a8ebc7110dee22345978227059630a43988e21125a185c77b8934891312244904b05960a1bda7b9c06100ba09dc2f68f731e9939267248af6a3a317b47a68b05960a06328e7c8590fee061a8dbc9292317121c490515b8922120c48e80951201456673a91ec9fb70a649744bbf83ce00fa222c79d0e0506de22281b6901f16542cb839d02c6203c01f4445a3de11143d386070e022efc3854d9da3de11146ce8a3f0c0a06dc1718bbf113d36768f784450aea1162369c2a9012a3f6c86286d308e647e46ce51558e521ba41018ec50c2e4e0c27951378c7618bcad2509187b249da6fdc15925d210f46ec86af1bf600b4848511d8f5a3a7285fca2320fa281282ac6ed0f32445c19186652a053f9e50084dd143d1a3e3ca866322523f9c33080050d1e165a191c77d0ef60c8c8944d5b8dde356a7f3c6bd0d861dfa347c79502a21a3c2b44c278c0642fa094c28d0dde0c8409490f30f021b1c3308fe6981706c460541f186e607c482a805900aa309a742c2051d0a259c12f89449f43275c7d089a8a21f17f485f50a989c22cca83cc03d0072145a838d20b0e5d2efe222829f177d416653d81751b0a413e127825705920a4484a5041a48222427facbbd0e4a115c77a84d29faf15bc07882c69f4b1fb42a084ca9eb716542af863e9e4315bc0434eff812e2372778c6f12baa52ec1284bf38e4a13bc077853717e53a5e04484729ce706ec089803e950303d49ac46f98eaa1be43ab462992b2121450843938c522a041c94e6d84c6005a71bcc451ac63e1c2938d8f8772289a066d471019a363c28f904f07722882700d1e1013a4e126f6ca051d6e38526c7ca230a3e28ba6bec485134d34ce5d791c89a07149c85446f98df2400a675ce3713f5308e7188ea6946b023423847538ea639b2222c9f9088a33ac51a4a5f812a34da4b1cee310b911164c089f91a0629343d394911fd6291c2228b770172297c4b1444593f226046818a4d1fd6291c2ee800f14a61e9c012899d14360eac22289631d7a26dc6118e7313ca41c442e4d038cea06da649c39b0d6d31a60448470984726dc4fc81a31845297e52f89b698473ae460b8962983b05448e04bd383fa3eaa5ccc5270d0d2dc651389d712e6189484b4b6b99261a025accd55040d28261608329064e001244bc545082a035a404c03d08025c423e5c8c11ae11d4e04e91e08d331b7c7fa44958dbe0c249df8baf1a210c1e76d89e8843b2dc4a7641b793f206dc4508c7510aa293410e89810fc628fc18386990bee125234cca4d036e228463a8752860f1ba43a9421d8f960c1c10e94910d3247ba3e5c1b7114231d45268605143634d452386e9092b47bc83f830686b31eac59c430793f20c1c50d821d133a06dc4508c75149a34d452386e906b21eac7bd8f7915fa39144db8bd3147d0d6650d8a4d036e228463a8d35148e0874529861b114633cc401821113ca12544c08a97133a) (q (ReplayFast.packedGroup 6 0x1bac49e89b11272180434b49418c0218ec2db493d92721bac37381b7134e3cd439486752ade268c86a89ab0c9a1c3c37486d10d761afc4a089a9126a3d9c072893d0eaa146c03784ce927b1bac79a86e7036e19d44d389a30dd217541d5893c92831bac37381b7134e3cd433a89a30baa0eac3748e61127b22b463a8c9e92733cd437586d10dce06dc37482071352369c38789a71d66149c67248098bba2a2a2b4ca950a8a15922aec7a70c0224e4034855d152a15142b4455d8d7a157408888092bc200fa2b4c7a70c02003c35e85690d12165c49e907902d124f603486bb0d8247a40dd88d101ad24e603488b4926b13bc1034931804e26344b889d514324c144d3492d804e26244fb896d13a24c144d14929804e264c4d689db12ee16c451e4925932a25e44988a449243261c57a896a82ff05fc7728976923b1ab448b81ee923304d492749158f2e4b62488d25b007d243e16c81f90636339a486ca2309ba2812484c9710bda2852482c90512e23d3450a490589061bdc4b785ed140924063879102910b1374387862519591a1e1bb81b9246919f609d854481174a3404540df811a037c08c42f98f1645c428190e3225a11b48fc8ef305f116be0f685fd2385061e1cd80f482db396458d40638f3a2d62030c56f1d2d017e757899080bb015402b8a0923c9016e511800f1449013661f8a188087010c4558b2f1c6201346ab8a911fcd01362d78d4280871be404e8c5e8083479c0db4029955e009e48c8027091e2482013c063127a010402180270052013477389210dc23c3c49c805b120a2404154805d123a081c49284dd00be2504293816d125223c449a83b90c9a018449686870b922ac49208ed30cf905b6490890100ba221202fc90100ba24747878a89127101764908f0f127201744a080691252121c48c405d80ba3c3c49c805b120a0aa4031818702da24d4303885f0f4e1c1c48a86bf0d821bac369890d00be24220b6c0410086009c014804d02da3b9a0c3c05d1e1e24e402d890505521c2cb2985c900c224d202ecf0f1272016c48282a900c624f40208043004e00a40268ee7221a017438596530c0a243a02ed10d1e1e24e402d890500c624f449080410086009c014804d1dce017442f87ab126a24a486a891880bb0134787893900b62414492858d1212114400c910d00c6248448a805f121a1bac59496150f4e172448c805d1269017e031893d059e1c3c02f825b0612061c748810e830f018c49e82cf04b658b45ba8c0280c73c3c49c818700c6244448040639e1e24e400789350082010c0138029009a3b9c031894102db01842ea891880c73c3c49c805b120a1b9c3c3901280c324840208043004e00a40268ee700c2018c0b649119242123c48c490fae360ee449a487b84b62d9a026cf0f1272013402d87fb1209013643d805b120a3c3c49c806100be096414f82a50526242448a890d06121b7c026834890f72504787893900d224a402d890523ba24042458920904f1bb41aa47778f5a0dcc35781510eed1fae3158b15233d013602688268eef10f400245e78a023e0a1c1c6c90705138e17a8475073a0e6c61d91c68913177c30c8b0686ab1c8c3ca91211ad21984487427785be1aec3608c9d20121d22135c6bf24ee08960498b1a8387030c3268b0d14f9060e1ec81828317180c5c741718f320c840b88be683070254873816124ed016e02d8f0f127103160fe922480b7031449e818312521e7402d8b59124a0104021802700523b9c007893500d2250432685d700c2018c5b58920830f01244924183a3162462062c921018a24d40208043004e00a402d8ee70bae24643f5805d8082010c01380291dce0eac030805d00c601a44a0864d167a2dac43a8925106e081c952838d078905b63268b6a818b031448a93af1232248448687a90082010c013802900b63b9c60b8487120239dc49440c583020d040b68909018a096413d82631202243448c80251b22060c48e40c582da242402d8181018a58b499982cb060a24440fc8107121a0c244a086e700d21e3c391877f0efa1054927410783f2235441a8b4302f63454ab9805914120afc39281070011060e240892082db0b3c137962d018b209c3f9818280b7016c0c38909031624540b68939018a003c11240c582da24e41088935031624540c380c50d8e1b3436581811f7a24b42fb8911218e45646cd416d80b647440c389090316245402d816d0386373477b893d0c2e1c4416787768387061c484818b122a016c0e18225927a0b3c802962c8387061c0c080c502da17d43658ee10b261b1c64b87a1091224a20b6c1871212010c014802700820604b8d887b127a05b4643418b831624e48ec818b1272016c582418b80b6070c69689350422062a0e1c5c904d61ea41aa89190bd224b4007893d030e031436086cb0302170c1128ee102f2164c0e1426b926a17bc48c418b80c201745bf818a831b1ea475f4187818a07e4488405b818a016c48481f7121a061c1348900830f031402d890903ee24341318915030e24e412c8f4b126a084c36080430052009c0208181123202e448e85ef204e24a40c68d392e36248430c83910dca55a20c6c0610f3e24f4271833880b703140c3893904de24540c6879f0f5224f449a861b00b5063606281871272096436080430052009c02087031a72) (ReplayFast.packedGroup 6 0x1bf469782cf017a043a118c56904be003c373800b23c219d40db834110be07644b840bf877a003c373800b23c21e9c2b481b70dd61ba436886bf08da11c41c6807f093a08c45098a1113aa263473b885f12a625c42e880bf1a4508c636886e90dd61b9c0db856900160ef400791e10d7e11c403f849d0f4e08c44788e7713ba077449089d084631b4437586e7036e15a400583bd001e478435f847100fe1274444844f1e4e229c4c3833d129a029411848a78d7e11c436886e7036e15a400583bd001e478403f849d1112113c42f88a7128e2594052826914bb404435c48a7889e1bac74286e70016003c8f086d11f0908c635c85690da21aec36088071a32082c11882cb060a0b0c06b4889877a1e9c00585690dd61ba436886bf143e28844eb898f1cee217c742900b178625ca24ec00f0dfa12740268527097e263a37eca19097e263237dca271336113c7ef96dc893b0c240078759115a10cc25f8d0488673f1c51343bd801615a437381b70dd61ba436886bf114e10cc24e8c450de647ec1de830911562cbc44491990dfa096c26b847100fe2c3437d4889914e1b9c24e86e9036e1bac368800b08661bcc1de88ad18f647ec622856911122b0c34f48898dd61b04427c18301711bf6184919920761bee8668a26897b1afc8f4951d007d1276219884f111110ce35d86bf093a45843ce8503251610cc3a3449d914e002c37381b70dd61ba436886c10d7a478424e86052d26203c30b821118321be224ec8a70dce002c8f08569036e1ba424e8a13142a27547368970893b1ba4b7888a70dce002c8f08569036e1bac36886fb093a056c25e8a5d0dfa000432685190df11bf637496f10dce002c8f081b71812300a24ec6c10d7e1af42888d371636324c24e46fb8dd25bc445386e7001647840db86d10df61bf45c296170422354c6048c66970b1bf437d82590dd25bc4373800b23c215a40db86eb0da2056cb2884bd0002297432686f9115a31d46178309170a2742617c64d1d752976afa89dd1cf62882453c6e91d52229c12c829b054a0a9c6a986e7036e2d342b48a5d0c9a285466d8c1713e52a9e50c8cab13ed297637486e7036e002c5a685692de2478436886bb0d82319c60489e912a6263400e8ebb060a06248348aa70fe1229e37486e7036e002c7548c2f0de608443d5870b0b9247842b486d12c0e22b442a8c75114e207452e4c3f92f20ee44bb4c2f8f561c2c37586e90c0a00940d18d53169a1b9c0058ea90f561c2c30286eb004a068c8f0870b0b92002c2b486e7036e1b446018c09142a27a44a9864d04d2007456f4c098a4e27ac247895498071b9c0db86d117f3319c32695128de731142938e37144512e68f08a45009a36b43798d0109712f0e7718dea846b0294134823492430eac4904027804e41da5d1c0271f112dfe013962a96eb009c6484b6b804e2e8a5b3c0271a412d660138c62967b009c98244bf804e12fa586c027181116c601385b081ff009c07f4535804e14d2582c0271bfd2af6013960e9577009c81b4aaf804e4d72298c0270a612a260138ddc950b009c7924819804e343a16ac02705a91f6e01388188fb3009c7d444ed804e13b2054c02701511f4e0138a848f9f009c3ec47bd804e1ef2023c027008d1eee01387d28057009c01546b5804e1eea1aec0270f9d018e01387da80171ba410386e70dd61aec36086bf001624d47b392a525a65734031861719e206fc160835d04264a941c681b708b203c422b86b50a36077418b94511d95018e37482070d76002c952893525a6084c1c68f6700c61b9c0db86eb0d7e435c8a9835d08b23d140ee84cb0a363b2ca1888a69273122c4a3458d93b23ebc4ea40e79f9e11c2005c6e9040e163402480e70016185c31781bf26421aec36090b901ae1aec36082c1060a1b9c0db86d1005e2ec426b86bf08e20d76072806e8017039c024858d0dd2081c37381b70da21aec36086bf0d7a42b40b381bb1512135c49c85950c0222e49b7932108e60b1c1608f27060a0d74005493981ce163435e90ad03761aec36090b90dd2081c49c858c9513163437482070d762af49698939873603c406b40e78b1a1ba410392150d7624e4969839d0736039c01f49398dd2081c90a8abc8b5331dcb19458d80921ba437386d10b5216345198a2d13da28ac3e885cf08f516a602486e90dce1bac35d86bf1426284450c89e92a92173c2d4851b11ca2174a7645a98dd2284c50889e90b9e1b9c79581b68b1b012437381b70dd214842c68a45147a27dc2e796108b1b1b9c0db85210dd2084c2d482070dd61afc047893903ba217c76588ad11562154597893d0b1a1cbc70384d717f24f5249ec487119124e637386e91786035c04786e7036e148410986d10d761b0449c8759060a33ec4508df51c0d24e60478c508b53012437386e9188a51c420490d9264115a63758569136a269c79a86e7036e01244d48eb10a4e34722b4c6eb0ad226ac4d389a31e6a0eac37381b70da2194c92e85a9115915a6375893d136224e44d386bf0ad22abc89b93a48ad32a24375893d13621e9c49c89a70d7a268c557859701ae15a435481b504d62aea2b4c6bd0b2e1e9c37386e90d821afc45a88d123d22c6c23892eb021a15a2468c6e70dd61ba435d86c1037606d446882c1062e3fca557c6eb127a26c434b89389513)))) (q (q (ReplayFast.packedGroup 6 0x84c00787ab001602f46d386d10d8202fc26b8d8105e21d2430b81bd037247d46ba95ab11021f7c3e28ad117b20454314810d18e6020c23341158f560a9c0ac93910d0d043698086290bc2253a05fc015014a336406b40a5846204540868181017e00940d188211896177436886eb0dce15a40058115021a060401281a3017a478405f8da706c202944a94361890a2d044f44243a3c2090c0db426998124f5a121c1812de22fe205fc10d030202fa086c015017a090c086896e848700543d586e70dd2090c4b882a5111e217c6224243802a1b9c0db86e9090225b4242894f1da623c430291e6822b02f43748114846308c4121802503464f241b086e7048600940d18231001647843748a0d142627a44a98a1912e255242ee84dd002a002c05e8da70ad21b9c0db86d10d7609a442488ad09661d7406e83051526035a1b0c6e7048600940d18231001647840db86e91f0e013460489e912e2177437381b700161ba47c38025034625c44f4895300162834373954909ba005405e85690dce06dc36886bb0d8209a445088ad0e661d5c165830501ae547c6298a9284d300741348eec85d7284c6d78a148347005437581a284871af4360969304621b9c00a81b70dd2217c622848123cd08c605e8015017e04360cc80d6817f02f400a86eb004a068ca224015802a02f405f93c9286902fe00a80bd2349005600580bd0ad21b9c0db86d1002a23c400080bf0c9a043450689fb13aa27a438b83090eae22b442a8b690dce06dc2b4810d13aa005405f800b017a369c36086bd0c0a5a4c957898d1576190a086c01511e2000437381b7017e02f42b4810d13a6542c4f3410d8dce06dc00580bd1b4e15a4368848113a227ac2938d4913d502fe00a88f10002002c05e86e7036e1bac37486c10d7a284c51089f114062774afa8d71115a215405f8a370c0a5a4c95789951096291205fcc251405005605e800b0ad21b9c0db86eb0dd21b4405f82a1035e003c3d3870b0c8600545098a21140657d41218d70802b15a437381b7002a0c240c44015801e190c0c485690dce06dc00586010b92003c8f08da70da208c432c8015141a27ec4f48a1109ba0e4c0868d650af504363e986b50fc2228488040158ad21b9c0db800b021a098c368800f23c2369c3e589eb07560052118c757115a31ec11888f7046b098c721423192e2240c50841af80025bc408a8189061204b20c4c9d513a212044e9412d825a28344b887171cd904b647b864d04c61f0c91088c12c6104565098ffd13e102fe05e800b0ad21b9c0db86eb0dd202fc00096f1025a04545108f8713ba25e438b912e825b1cd44c741158c9a04544ea89d713a21c5c7c94115adb6043647b8970817f002c05e8da70ad21b9c0db86eb0dd21b4400791e1017e07743218925021a24a408a89d1157a262208acda7198621f445588510eb22bc4675410d861227544b58fe313a102fe01280bd0d7a180405f8ad915ba165c06b8155017a002c37386eb0d761b0408680d3022a379434d88b70cf9043637586bb0d8236a45f240bf821a4a8405f410d8c5e05a205fc7a70c021aa40b488d101ad02f600586eb0dd21afc35e83bd0f4e02f430080bf025a0434478913704d616542cb839b036a0224354855d08e1043609680bf077a02f430087a700161b9c35d86c10d7e1af4b28880f0c7614142388113021a15ac34d843d112d04b637486e7036e002c09686eb077a1e9c73b885f001e4784368818910c606bc4f48d450d7106be0d0970b12e1062668c87f7077a1bac3d38e77017a180444f82590ad21b440c489e9183e253a0c4c3bd10be1b9c37587a71cee04b405e8601113e0964005800f23c21ba436881a112a625c400e85dd031106866a283ab198e2ab2096c3bd017a180444f82590dce002c00791e10f4e15a40db86eb0dd2284c7c389f1025a39dc5ab412d9902277205fc0bd077a1afc35e8511128102f637483bd017a02fc3d38d5d1aa502fe1de80bd035e1e9c6ae800b0ad21aec36080bf1b7e0a6c2e482310342547c175894f04d208d40c281d106de0ddc0968fd9217108d64f485690da21aec36087ef1546035c600823485d70ef405e81af017e15a41188dbf0b921e9c6ae800f093a284450c8953003a09a45a941a18d7e14441de87a700161b9c17682eb0bce068425e815106c2241c2a2449d8dce002c8f086eb0dd21b446a28fe284630ef405e81af0f4e35745a641af8c0e0a7c44f40bf877a1e9c05e8d5d169a0ef43d380bd1aba15a405f8a11093a256205fc569077a1e9c05e8d5d0dce002c0db8231035e274405f89ea84631ba437586e722f606da0d7c48f129a255405fc309219902f6373800b077a003c3d38569036e1bac37486d1017a23c473b8929126224b449280bf131e06bc86640bf8756002c2b486e7036e1b4405f896b12e64bd42278d48817f1afc771965e817b1ba46a980bf09ae0ef400786e7001647842b486eb0da202f4118834110be22242278791014b3a14052894f1fc62512052c0a514b9127660b89ee84630ef405f84d7017a1bac19e80bf09ae0ef400786e7001647842b481b70da21aec360823111122534293844f1f861f84182902510922c2a118c00f10420c2411890cd201508c61848d2f0df502f600786e7001647842b481b70da2284450c898d12a6097c11889d50612) (ReplayFast.packedGroup 6 0x2c5495b47cb9d864a1a3e2c2930bfe2f523e1c28902ce42c411047918f4e2dda3b6c99522ba5b6466e4765802a46aa39ac98719622632385d2c90ed61db421646fd85421a1a308c61121851beeac88a0e8dd72c5c4d846b9812a360c3a186b8802f099400b46e987fe0e82373c64d19611b5602c866125251b4e01e90ce864b07dc19246b9853a450a350c3bd19611a1e1ec8a5e8cfb0f6459d467380b20154635465980b23f4a319c02302dd188600a8541000a51841d145e38c42178c47f462192f61744520460992e2178c50a4229812a0a740b2822886170e741854569802a0b8a1b1c0152e46008c59c8c0f06c6598a2aec9e90bde28522a6c2e10bde3032170c2e112b9152e245895a897b12f44f6451193d2177450944c993da25d42f78a2e897b1774516424181ea090403e443980723dfc0da8adc881f176c4b643af95fe1d242858b148233024c08c424b8ba6102c32686db075e092c62b84bd10d621a463a887320bd092e2e988ad049622ba205c7150c9a1b6c2058755115a22ac63a88690b42103c74043af8e2a174c32686db075e10e462b84bd10da21a445188730e5e152c33c44bd8ba612f409387d30e2a3a0483a8e070e5e040c1f186b48873174c45588af165e21a4679872f1d0219e41f1854d08710ebe2e9883d075e584225ec5d30e2a193436d892b0ead0ebe41987cf024e14bc1d794c4893b03c47fa43bd84221b521c4c6f11e7d0d8602c828b200e2e6a185c62d0b390bc64ad8491142504be4ac84911421032e5ff86f6806b040c276400b8e4a03bc00581f9059204ec2d5841680170bc407784510e4a002c39484f900921fb47948ff507a658d401a830b245a18cc3a6400b86c2032c5f980ef00aa11443928019077a0e2428d813b025e04e4b1a82c90d96002c4558b2f08663fd42364433a706135c1ad95c307c211ac06980d505520092005c0191b2606dc00593831d96013c4218f1702f217ec58c43898e4a03bc1de801906c22fcc06582f100ae114479484d5105a135c6a5838929d60f8400c938306b6226c584808f1b2606dc228847300fe10cc0b9858d0dfa2eac4758990886700640db800b1d96210c02785fb224d0f866c981b72656266c1d389e3136a471412d88ad08e6200c56543bd97e64da21b0c31905e203bc228872506c21d943f643618e4a0c6407784f7068503fe31080fe86b7023c39742f19b3603bc02b845106b604ec6de4105949e30a451d40cb8e4a0bc40828861073615bc178810501de1c9416481f901960c2c20b40cb8e4a157c06583608617114439292150fda11d481983d3245a044c918830285e303bc228872505e2485420b87ed02760c2c23a886107a600fc089903285e303bc228872505e20e6c6cd94d705910bc639280ef05e20b2436581f90abe18141b0cbdf0b3606fc15f42f1803206dc0058bf301de015c2288725060a04ec19483191e520d846c984d709f217dc300860504260d6cb9784c91b1a15bc456889b263231d49b5903b26f50416228810508e61c9422894d6820b03bc194831902763ca4392841705e211442358361020a032c01282ad0d41041639280ef02090d8602b855f0ade0d6a178c7250b5509de3928fd68463188c1ae410d9462285c989851d0032289205fceab12fa549c4d940a58f1a0c6c13b4015814a02fc00a8a330462002c37381b7021a47842b489e3175622b43688432817f08c40868015001615a437381b70dd202fc50e8a2d13b2113c1b082f1157626421b0c6e70016005475380a523c204340db8569017e27645d488ab108e2cbc1188a1d089e1aec36084d913861ccc1b084b2817f043405f8c1b046102fe11886e70ad206dc184910911562cbc05f90cd05e21b9c052800b23c215a40db86bf131e2fdc74884be85e30bc405280150dd61b0435f86d3017102fe2b486e7036e08c4884800b017e005437380a5001647844558b2f09b21ccc16580d71b4e211c75386bb0d8232921b5c48b145508c611880a514321b9c00591e1021a275400a904b1d4e06dc2b48ba911562cbc5fb898d0d821afc1b58fe5012a42f21b5c0a514321b9c00591e1021a275400a904b1d4e06dc2b48ba911562cbc4238a0d0d761b046d387330966035c1b0c2cb1931043600580a5002a04348258a1905e202ec1b08b2f06d62afc66d436b86c20bc4052810d1432002c50686d1077a19cc1b5898c877b46b44fd436b86c20bc4374810d142615a435f8db310be18044b88ee314210d8637381b70016043400a86e914263a9cb6142f1821a08c600a945683473b8c405410d821a068a0decd1d036d068e00a86e9017a28b2086c6e7036e002c00a810d089e3a9c68e410d8016005467c8a1c817f11fc4fe40bd890e27c2052c2130c121bac00786d1014a1b9c00580151d4e06dc374836b115a15a43f0836b115a31ec0d180bd089e3c7c4eb40bd9e3e2752052c00f0dce002c00a8ea70ad206dc37486d10f3e02fc05e8da7014a08443ae88ad1156215463a88691a3604345098bdd1039043668d8211191204342278a1d1442121c2e586190aee42ec9a683e083472634227898e821b28dc78c89ee817b02fc0078015005e02f205fc79f060a09dc06b40bd8dce002c00a8ea7036e1b448c740a5814a1aec2858d83162a18dc3a440a58d76448c3a340158dd2005435d80a511d2)) (q (ReplayFast.packedGroup 6 0x2b0c1d58b4e84f700545e7415b99f228320a1c75306b5005e00b814313ae1eac50e87a90f3e1e4c513815b0bee33820adc0170286275c3cf87a90f261eac4f58a1d1446289c0db8a0d04f60d8c0ad427b802e050c4eb87ab143a1ea43cf8793144e33840db8a0d0dba005461589551446263c13d80d705ae26a4805825f1976378a13dc0170286275c3cf87ab143a1ea43c98a27036e28344f58a2302b72d244b9414393d6050c0db8069143a056c4c7827b0dfa249a13dc017028606dc3c78a230f0e056c4c7904112e6074c513806909b228742f7833882b7084c0ad426589b232da0adc143036e005c3c38a2702b626a4167878f14462b549df415b941a056c4fe827b0736125c132466d965e4efa24bc143036e15b41ec8835150109ee00b8143036e1e3c5118069143a1e1c51382650bee3b14b0a861712aa2a3c1388147114a1f1c47992a901ae2f6c4b94265802e050c0db878f144208444f58017028606dc3c78a230baa005c0a181b70f1e288c0348a1d086e1e1c51382cf23b5056e0a18779036d050e1a0815b144e050c1328a230c0209ec24b8e57131e1a64b0a89a8892f28843368265144618040a1815b144e005437e90fb092e263a336c01704ca288c3d3880f143909eeb0a900284cb09944b9876f0cda28842eb827a8edf19d410846998dbe2d9a13dc27b18ea19b451086db13d62e7c506466d8286056c513875123c20d042fb927f2c2a263c4d490030d3109ee0ad826512e6074c513887519b9050e132897302b6289c3a891e1002e255413d866d0f4e288c0e9876f14421b6c2eb864d0fd21d5c3aa88230fea1fcc41488750286144c34086270d6a233a411c95504ca25cc00b866d13d61e9c8768a228fd3005c13289730cda1e9c511876f144219342eb86db18f11dbe71985f70ada005c33687a7144609940ad8a270682374c3f484a30556186c3b747e98cda09944b980170f4e288c0e9815b144e0d0430b876f1352400c36f89eb0bde288c10888b31a251dbe3368dd304ca25cc00b87a71446074c0ad8a270512263c70d88a319e6288c4f582110bde3372381c56d07b22a043938e571dee05a40dd81b50e060ca484347038c02361c800466d9092255224bc6db068226a48018b6684cb5a1400a97230046056c5138265131e303cb31426592aa1dbc4d441a78dbe2d620adc00f0422283400a815b2e46005c3ce8a1d091625520adca0d0dba1d4400b879d1d4e287437a805b12e6084c3aa88af19e641ec4f5412d98ea593a00bc0150dea125c4eb8265036e19b411586df061204b457e8a21002e016c0d3815b0c9a311c3ab900b14e6263a00bcafd144204b44aa866d04ca06dc24b89d7002a289c00b8a230c021c0c3f4898f053e20ca3f4c9550edf14d4506401784ca06dc24b89d723c22bf4510866d025a005c4aa412d825a2bf4510412d802a27acb1f8973092e275c13281b70cda0c2436f822b0bba056c5138b67131e2ed405c8601025a288a0adc59f13ae25cc11586f500b6003c0d396db01ae116c0ad466d935227ac506848f213509963b7826507471d4400a80d71ae64d9c3f4877a84cb20d40348a1d092e275c42f888112aa051c3b780150ef60e8c0e6866d14420c145118a0d0dc222244d488c5201609944b98c47131e21ec23f8a27213a27f2132c2651e92407c41148898ede39ac06b4881944208445118069143a125c4eb80152c7e25cc4f5907b10ea31d469a8a0c90bf1dbc23180d68edf2bf43b748358ea235ca3b7c7511ae61dbcb4589a9144201a450e849713ae288c1089311002a1814380476f9442125c4eb80151b7225cc06b832b1bb610ac3a58a2300ea1dcc513913d047e20d44c7474b8656376c21592cd1d3d125e3b78a2113d61d2c0348a1d0682217c4d48fa1092e288c513861b2226283242fc85f0edf1d2c00a87b70bee2e4c2b68015167222043b78ec91cea58ba440c5f7230a2e4c2b68015167237048a3485f90be2b9c51086e3045627ac00a8b391d720684506485f8e9618de37a86368ef301a423f8a1c8e9700543a58a230c021c0c153895506823e843bc8a21167220ce41989729093287441ec48b14191d2e3a580151d72005459c897312aa1de45108f79135220ce4f58c1714191d2e37a8675143a1d2c5138ce10ef31bd43bc482d802a3ae2407d0af13f91de657e8a248e9707c44e04637a0ae289224bc71b00d2003c190876486d317bc30c8d4c83e3289402d845b2d92263c0db873b060a0c544d486df1a2622b463d8a25002a47c44aa866b1419069e1098a2482bb016402a854082231c6c3c687490e9605748179055142e0da40d388dd0c6e14340888a07092e203c3bc845503e20a8cac7480f8dda497c2a0842724dd125e1908455051607c20d3c71b0f1a05741b490550dda1d2c3a484010c7a06e477d924f034e1df21b4c6ed16fa540c3bf415d8f1a1c6c3a5874902ba069e18d89ca82bb10040ae85090686237a0aeca310f1a115400c8a250e32100438d8a4902ba28ec46e86370a1a04445038373089a069c377828b22ed069e52189b31f7e125a0aeca491486191c30b85750b96362c31e81b9034e0da44d9880f02ba0a8c6bd897c901f1dcc77d878086871c6c00c80a506860b0446b917c892f125c4be82a312bd034e4af8b911ab102ae0a780ab01a51fbe1ce8ad28fdb) (q (ReplayFast.packedGroup 6 0x499cb5941fb83f60ee499386250ea23a9c28d804f0942035c392809d08a21f8c428885714ea228c8a693611a8509561eb82551d4e1e3c13b81fb83f628ba13bc2550146105c26d84ab07ae0954753878f04ee132413b84a10b1a0954051861b07ae3a9c3c782110e2631746948872882f163413b84a103a60f5c12a8ea70f1e084455f88a319e6337420b84630ab9105e13b825507ae3a9c3c784c884ef0954051871307ae3a9c3c782770a42105c28e844f0dc228bc3f084258c361c4c43588a1212510660848af6882f09540518a0f07ae3a9c3c78a1504ee148415bc61b1bde228c6798af884ef303c1eb82551d4e2a5c0b9878f0b1a346c763805e84ab035c00c81b707ae1ca43da80150a361c9404e800b08a216c40fe94eb04aa1a3432f90fb04ee0adc149855904a2109418284d50996363407884d7113615bc660930a856f146c00a858d07ae1ca400c87b5013a09542d8868d21f609dc005865f08a21c94a7582b7004109de04e845100161c9484a91d509aa10948414255813a114439285b129d60f5c39480190f6a002c12a82770dfe1a5400885fb0c0211cc010846929dd09de1eb872900321ed400a858d013a16c412a84510e4a53ac87d8277056f0964144805f059e128400c81b70e1e4e1c2c4856d10561dec231814712a509de00a870684ab0274228872529d607f40058019036e005428d8607052609ec2ac802304aa425492c8251060a0adc0788d8d04ee325444d940b2615095622884d5082e106412a45b18b1a0f5c39480190f6a06dc04e84510e4a05cc6c98835264e17ec0ed805f0b6209ec8aa804e8b63017c0db858d0b62128241ac019036e16340b98309002a0274228800b0e4a146c3298a9b1156239498588350dfa07e498c80b70ade2c3c8b2483582e61634845805e88f7005423d482b88a20054993882b01ae0c1439281fd0d9e20ce2b78de88ef700646ce938708a2128400a8a0f01ae1c940fe86cf0ada15bc99384bd01e20eac92594c48b134c2c04785888c431c8c7354521945a118c50944a192ea118c4b843d787ae005438044638a4214740db801901450f5e1eb84630c4207ec30d80d71d4e02740fd81b70a4222e425084092ac112860fd81b70e1e14842e4860513d23ee475784a10dfa254a310c463036e0f5c29085fb0c0e180450989712d8a2842231c3d701ae0064051851d002a146c391877f0ef60cbc32286210cc207ec30d89e90b9240a21ebc5c90b1a005428d80d707ae17ec300846308f71c8c3bf877b065e19843104463945a28ac50786e10fa211ea1ebca0f0b921ca45178463145a0f5ca38860513da0fdc4ba43d7941e28bc2318a2d0dc2006405189ed07560f5c2558bac905328b45178975195e5212231cfad0a3617fc2fb8975145639e44c888291d4e1c8c231482983f202747d584511baa23842394823958e30b44b6480f93be099c4d8409993da026451646e98a06044c0df86e9007d201e51f8fdd149904be0978fdd1789018636480608fe73d4c59a47e99ff22a3a3bcc6c908e1094e93382528ea70f648624637a1ea3e72203c2731fb90e8e7d385408147101c1d18a23002e287c05189730c6e275c47d8fbc8c6f016c2038637144d101e1d18a23002e287c3128407014625cc10887532d76275a3a9c05b0ea62dcc4c7476f8f2601a400a8b2521ca24646414753874608441098a23002e287c312805b00d21ca42038a1d0ea2028c4b98015040a1f8c5b888570f26228c4778e2122720d6c6b9831b059641a475c84d7057e1b34a5543a3880e005c50f800f144e1d4c4c783a313ae084c8068ff687471dbc00b8a1f001e289c02d878f080e2ff44288af301ae0e8c5f18c830e962884322881d13511dbe41a805a8ea7035c4f587531442016c3c780a312e6005439183a30e9628344d48c17176e25523a9c00f2255101e00b80a312e61dbc50f405b80b6035a1b1d37d087a10fc60e8004837300541478b51062a39246e4405b82b6287400a8115131e016c81389d680b7005c50f805b201a289c0ad8a1d036e028c4b9875314423fac511821122d25aea08ac017143e016c513815b143a045451181b917fa214457981b71fd63a1c51041b9814625cc00b8a1f0ba23fac5104115802e287c02d8a27036e028c4b991690c921f8c428885716de29d44518873229a2afc7108f7507c60b4c203883906b9016e0ad8a1d014625cc00b8a1f002a1bd402d800f0f3a116c0678de1131e27f43f18859100e0d8c4eb8cd905be1cec6c08315037226a408a955d12a9056e109815a83e31394273802882b707c4511801502b61ea475c883d12a9056e37a81f100b6289c00b8a1f014625cc4eb815b131e40347fb876f8bd227aa0adc1b70dea07c402d8a271446076c0ad4753814625cc00b96c5143d07c60db8017143e07c451380a322d2283498b8bfc892f19443e941f1892e07c406b449793ae0d8e33a80a312e6005c50f833984223ef20f8c6f503e1056e0518973002e287cb628a208147005c50f80150146255480991dd04f628843038a2302b62874034879d1b1e06da051c83d004f02ec00b8a1f143a01a40db83390f4e1e743d58a23144e47844eb8625077228846078a97131e26a480182cf1cba1b7c61a8ae90146009a19cc069036e0054382870113d60a9414985c90bfe275c4d48a21141a) (ReplayFast.packedGroup 6 0x9a4047872908ba01a470081b70f4e3facb29820727963d840ee89291f62028a136c72908ba12c40348e01036e09b41a642eb802a1e9c8234269896200541718269071e0f5c051872908ba12c40348e01036e005438087070f5609b41548931090224b2134c38f07ae12c403481b7002a1ca42e485f70c0a09a424093c91ef624b2134c72908ba12c40348e01036e005449887ab1d72364c13482ea871f45e425880690d1a17dc98a86050c0217241eb80a3036e1a5466d8f790d320e3c44d8b090dc227a47308ed48dc30e3c4518cf3114231d424089711426074c326905d0d011a664e8848113a91a5605d94028d1b5854a0143598ada17dc00a8e4a839f15b42fb81cf06b109b6136868d12a625344a4830910951a3626e80830d1a1d146be468d890a2752321c7ab105918a698a84a08b6312c403481b708ba027405184dd0e5238042c485270dba12822c4c98d0b0b28444b88e7913a915de29384a08ab302f450944b188ba3b6220bc61b205110463c7841682432c2442287590eaa12c4259812108222daa183c493060d09de13b88a0897322841ad44a18422328c1ad4445935628b43718a2f12ea175c108861b10510f5e22e8e308797320c3c98015051e18840628b510856453a1c8c3090d310d3671880a280b7016c06b413fa3ee25b202dc3d70682013409f8069036e1e74007801508b638a41a69335019e084c108861700b60e4474c833d0dbe0c241f083cb19b627cc24d8a0487970c2436f87570dbe0c244568c7b1156418c4a88d2715d2385c1e583c9059a00a21f0c933171234421c8c04d0f3a4cd41eb83e107221e740078211002a033c99a8341140a50dc43b43e1801e084400a89f313de3ef4a1b896c8723013499a83e1002a033c09f923700d21e741a6805b1c52185c0db800f0722126c4ae857710a22c245b6895287c3003c00a85c9179a0a4c22243d7809a04fc3ce801501ae033c1eb81b913a2253424d89d283731c7c1a682df03710f5e00a80cf027e3a643ce834d002a033c6d39335002a033c10983d700d206dc36f879d069a016c7148617001e12841f089f313a2313470c896c87c3003c00a83e10b922f342f08445054a277a250d335027e18a21f0c2131f610f5e50083d713a50d6600a83590bee392a1ebc3d7001e28143ce8c4d198625bc42e8e4517b10f5e0348eb6827f0124007800100d206dc41783d70f3a005438282a72426364c83f85c92026016c10980d7019e084457288772ac20e44293813e87af1e7400a8705054e484c034800f1b2641fc2e4901300022a0c06b8069036e1e74714834d0c2e358c6f843bb94ea21f4257914c84ef11343f041a38af61f4a026c9f7125e01349e240a192c62072026d32104ee01348ee934f002a404c13d86070b92294c3e084b8809b068c0508ebd002a43ec0268a1913ee182c3d3931e838f47a423b41a38346028400a90fb0bf601341eb41a381423de499040a192fe013451e827714a600544da80a1148a068c7bd8eb914661ea4525885b10ba2b444578bc108a2104c771899a8347028405c89e312fe26d4522827714a61b7c0268a3d13363c7c1dd89f6814300540508f7b2641028605085fb009a09dc0e340a1943226d400a87070542266c026825904ee30ac1d3897f147a294c8668a2708a2028452281a31c85028600a8707054209dc52989b50e0230ac2508a4b0f4e27344f183a71336433451384512656084c1f08f510e7a02846cd808922c9128602682770cea071a026c015094217dc2b68643009a49fcb0a97230a3b170c770839b0ce605e2026c4a1264201342b48a4b0ada278c50c89f704ee294c4b0851d12fe394c4578559139a2f4c02d821105fd15669908569149628644fb8961009a278c28e897f1ca622bc13b8a530dba0e9c689451d943212849908dd3009a15a4525827714a61b741498c0f074e2044a9044a1939a29149908a1904ee294c00a84a100b60b8c5258cbd1cc1128610392a5126a118e1cd849c848719cc8a3404da6421284522827714a6118c0268a190dba00541ac897f0a3a18047bd82428a3b00541ac897f0f5612845228ed316062a9c4da44a1802a17dc596932088f717dcb094463a28a4c8400a90c11659001e37185cb000d105e03487230e9611ea1ebc2111bad0cbe1d88fee84ef01a499041fb9eee0dc20d4ca6d120903ce391832f0591017e02f8c2304aa005428d81a880bf095400a805f053603cc3d48d6d031a442c0ee852103f62dcc0db41fba4e24c2a079c05f04aa146c0fd8ea7036e3cec1eb829b002a1c1c00a85f701e61c946fb8585263107ee02f8b7304a9017e12a80150a36017c75381a98f261eda02fc1a904aa017c15280151b761024302972300461cdc90a84510a3637cc66780d680bf00640db84510426095400a851b0942035c392805f02e64c2c0fd87a91d724e1c2f48bfd10ae228c1ad84d708ae03220b9c0150ada17dc62d405f8942017c00c80d7082e05cc12e825508a21c9413b81b70426005428d93270ca63aec1828463261614748338d9b0736156415391308ab300640db851b08a2128406b872504aa09dc993865308c64c2c00a806c8a3b1c94365883288c723942e88fcc882f1c9412a851b062a07f416482c101e20b6c90a93b087af07ec9854277802a4c546c9828f062a431c5a881fd0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11613e81d31e9a22543e3889319e617b415e804519b90af61688a60808b17b413e8f4d112633cc24d81d3112a1f1c4468b2f1c1a0af4022811d06961cb43958d3f107e0f0c13e8f4d11261fd42f68ba68937189c8d442bd8c9600a207dc27d1e9a224c67985ed112a1f1c0e983450e5a317469f83e7069203ec4458aa301860af4206c40d0051119e790927c88c7023c5474027804e016a22cc069084b156451643e18086280c00a8705202612dc15089791e1626521ebc31b138d0e3e0f591c08703011c3fe434d85463942196d4071b010bf60f6939084ef056428185e724aa3fb43f9420786da1a741b8415b8e1e1d643aa834110de3b2c0fe9607060a2ea410280270fa209dc26b84db02b6081c228872505fa53ac7e5847506fe127217ec207002a12dc14a806c84ef06dc821903a82173f2c238847307fa14540858ac883bb139440a413f8006319200bc48713a9000e3948069036e04fc01389dd0006277c8fd80d7034a005c9bd81d98db61ca45688c75115e1094711400383b2009c4ee85690f4e000c0ee8069036e0bf4329827685fb15a404742778f4e000c4b5856913b601a40db86db164238b20ecc069036e009c4ee813f0e1e268417e896b04ba09dc33a856903b2276a13bc027134201a40db813f0e5247ec06b81a504ee005a17ec027134204fc03481b70e1e081400a8729035e277c8fd9723067a186c13b80171ece069403f8f5c84ef3c144ef89dd04ee149c4ea42778c361b6c38796071a3a467419688aa835f005417e4027804e01a40db80150e52023c70d889b161206bc36d827705d60bf63d38cd085d7116403481b70de6388a13bc1af00d206dc013808f1c36228463a885503ba4d1c716819c835f01a40db8027011e386c4508a37035e077467d41af804e08140d787a711e2000c17541af88b2028c03481b7011e386c44d8b090e5222e417f8c44804f01a40db8569035e5a1445c8027148212544d7402780d206bcb4293cb002a5c8c2b482cf036e1c3c013895d136257e413b402780d206dc387813f0ad206bc00a97232d0a4f2c45c85470c364efc24a88a31136252406b886d16120694740875b004e12bc255916c84ef2ba4b9741af827e15a403481b7035e035c0d28017117209dc9df823f11362c2417f897084ef15a42e2426d859e1c3c45088ad20761cc40b784e1046106be03481b70ad225e4520870f1172186cb789096834b13bc23192a4827f010c1038a03027e010c4e981af0086274c00a81a5008608fc4b741af808601a40db81af2d0a26920d7cda7157504fe09f8069036e010c50186db040e27f44e982cf0e1e1ca480a81af11e2254413489a5157a0c24254910484d31e9c00141af808601a410389fd027e137c27081b71406274c167870f12de09bc1ae908902df1b6c2bd8f970f9d04fe03481b70086280c10389d3059e1c3c394813f0aea40543d3816f000623d44b7416f80d206dc81d88a50f8e228463d86db00861c3c4d29675157634bc3a2830904b623c417e9030827f010c500813f002a0b8c30d8a04827f01a40db903b11362c24021820713fa280c00a813f140205bc0d2c2e3140905be0218069036e39844fd413f91422154034804314061ca42ba8e2d202a25bc4788fa312a1041e25a8380810f15c404388f88087010c2588015204e041c09f84b100d206dc0b78a15142227a41eb86250bc2028c81a91c882df041c09f872908ba12c40348e01036e1b740b783d7014624342bb416f820e11740b780a3013a51da0b7c4b100d206dc36e8527090222144f741439a6635c2083c1070086050c93f94028287010c22e813f208212c403481b7040e050c0d789a30902269a083c7290086117409f84b100d238040db816f24fe000410393150146041c2938d0b1156581a083c4b100d206dc021816f24fe04fc000845d040e028c34c84dd1b4e4c5439490412de2380450989e912e219340e980d7034a2104597907d05962354083807f060a119c3ab83bf19e906962588069036e1a64509864d12e2074c09f96f110e633720b7c0430512374c09f893f08ba081c05184dd0f7e010c09f90412de212c403481b70fe221747438e54828704fc49f84b100d24f2c22e820701461374021813f2082130c0db413f896200541718043002a34ac02184b10f4e00546b68feb03ba01a40db8b77027e2154047939b180a3d8209fc4b11fd601a422e8207014613743948e01097103660a780af01b1010e22e826904da48dc1eb816f008612c43d3800304da09a422e81431142215409f8eeb129e12148d2414381461374394845d028612c20b7c45d1c6209a40b78bcd00861ca422e84b100d238040d289f313de18947bc8346834b028c26e816f04da09a42588069036e117491b849b128a2bec66d416f84da008c0218269096201a40db872902de069424d91e684db010c1348729096201a40db8ebd0f4e09b454b91e709023f22136c4b100863af43d380011ef209a42d880d6808712c400a80430f563ae41eb80a308ba12c403481b70a861ca4700827704d212c41eb80a309ba1ca422e814380d2050a021c269096201a40db826d0086264c4c1898718fe1b7c1a687a71fd6594c4ca9545120625921a6c4b100d206dc22e88b907c1010e134872908ba12c40348e01036e0d345ce88b91b26010a1a6c4b104da) (ReplayFast.packedGroup 6 0x1a419584d90d1a1044502468d80d2017c04e8da7008627fc39180a30e26230c44d8845161509a604e82690d121a3402680431d6e27ec0db8ceb12de028c00a86970d32262c5e886951fd228140e989e70c3617bc6f84699813a028c1348689009a06dc0218ceb0d1a1a5c4fd896f0e26081434c8a050c362db445688ab10aa31d459787e3151e3f9c7f481cf17b11a66344804d00861a5234bc04313f606dc6f686958f4e3af4a1a468d809a010c40646898e52114e02d8ed8825b04b445642c58f0e1882134c09d04d22a5c34b845284d3013402181990d1209a4149801508220b12344d685009a010c76c8069152e4052229c0a3036e1ca402d8ea7262a369c38b800f22764e5a183ca2f13b228ac7de8974833f010c026800f11f6016c22e80a30e2e067c36e82ff115a21541838b5a858f010c02d9132841f0054229906703730dfc236405d80921a5c0dc879f03fa1c7c00a87430a1a01720dcc697009207f438f80150372083c6c1850d05ce01768338573058e0174004420f80921ca402d86971d4e4c5400782130dea164c0dc96070d163af410881fd08b61c7c3a3820f0c2e362c34a86890d191a5e38f800f002a1e1c03a4695801e1ca402d8d1a8d1318cc34484768d1b22bc67988ad10aa2fa2345c015156d1a2600a893b0ae6419a343c54724521a1c2c9851f0146012408646878c621e1c4f0467781ae272a2c9c1b714a107a60f481c089c711d4271839d0b264cba333cb0f0b1657b2325c56f1c5d105618a81fd1b9502963d182df0e3e0c6c0528d170efa493c20a8efb0d163eca1a1c71f166a0b7c3c6831b193a142c28683428c631c6c3c692be8c17371c53e45c790321d52079c13501e516c6a6e82c884a71bb42d8825280371c6c190878d003604e424d45b18dda15c495d83b10b8d11be23786f6895f12bc39845a787b2204a25cc2870d0d0ace04486b70565028e05184b91449155635485550d5515ee0fe8a09083310641644509851a07f4778407187b200ec1ce847512763c9c03882c282771a2434587ad0c622e3458a850902ae0dcc2b381cd027610ac00245778f5a38ec3f6418b83da062a2acc7a5162a46d41b78157177d031e18b80c686471bb43cc91571dae0c8c33280048a8729e44468b6f117514561ec8a9902e50bb60ac85e7194e0bb49cc8024897312e450644c383da4ba225cc48d13d512d689487b8895f469c01a44a98e3e1e2c3778d9700ea1dfc333912886d31c8c19cd635249d0c4e523801914410a8632f8f1082e70f647b54145811202aa023c0470625047691d912880a7268c02988fc822b47a47504053802a014c0b986ff028a260c08e89a1162634ec3d481150c0a1fec677411582e604542fb89ad028a260c08e89a11346259c00a8f7b1356014c3d489b104220da208ac0d700a605cc37f8015028a260c08e89a11a761ea45898cef13463dec4d589b1136e26d42e4806d214204520a2c2a101720a8437e89ad012a014c0b985c90c0e26c41ec90c508e6135c35c838d136a24045fa411d8682014c0b986ff023a1fec4d18027156a26aa08ec34100a605cc37f82a1067218046e989b1135e009c4d5811d0f0e26dc3268b1710e22c2486f80a3205a50ea08ec9b1134626ac21b916b12ce0d044da87b512020b3c00c89a909b62fdc45188a519e61f1c37585a71892047431381450d690ce60b985c9135a0ce44da89011d363fda0b9c2a1002a05cc383433992ce003c19c405380a6268a19cc9ad067226c2029c4a913560a8400a8eb92026259c4d0870100a626d40078d55136226a425785f719fa26b2257c00f1362182c1088b1710e22c2486f871b213a267a029c015176e260c80989671d7226843808053135e12bc300823f136112be02982a1002a1c0480984b70c15014e4808015176e260c80989671d7226840298700895300545db89832026259c75c89a10e02016c013890100a717ec02985f71cf226b2150c9a5008626d425c89a282e70aa44b382a713420a844c180150e0214544da84af003212d43da84c309ae05cc25489ac82e70a9c4d082a113060b3c480873311362c2400c89b708a20aa406b872502e6017c76544b592021e9c4d88e79135a069406b44af8552259c1508983054e268428a89b5120212bc4d88e79135a0b3c4d484b5004e15b42a180e5002a090a2a1d501136e240437a84d70e66226c58483bd1cc512d615482a113060a9c4d08515136a240425789a9059e26ac26d8733114633cc25a4515802a41fc02485150dea0a9c4d082a912ce00540079115136e26b44d883bd1f7914561ec89a9002a44544db87171e2a12bc4d88701054e26ac15482a10dea42dc39c83bd162e21c45848ecb02e63c0a261c0150e020a9c00c845108e201244da87b5214e12da25cc72900b6124c4d544b584221baa258c717258112be00789b51352240400a8db30e0e1c044d0825905421e9c4c18cdf135512a600789b5008626942ba869684f7181c13d449b8dde35dc879440d920e2a1a1e1cd070cb62cdc868842725910d2e3c18a06869325cc00c8980857b137c35a411f965e367a08ec67716fe0d1408e834a81f7425415f404584fa030c2f68f4d03a6224c445889519e62c243e3849b057a01141a2834901f60b2c396872b20d6317469f840d023e46f41e18ce913790f0e26e84831419)) (q (ReplayFast.packedGroup 6 0x6942b6856f01e2023418283271b1a00149b5889b1f4e41cc09f408d8ade03c46de402184d2009c0fe8725002a1144367808d004215b4036408d802a2aa49524021804e0124026805f0102084c0fe872504d2005422886cf003206dc00580210ae22cec0788ccb060a0c9c18a80051f4e135c1ad889b161207cc3ac86dd17761acc4c640218102009c024804d03fa1c94134801508a21b3c00580210ae6475487d84690f910206013801505261c1c30286070bfe1f2202ecaf7005f04246744027804e0cac391826903fa00bc02e906f058a360c21580f305ce4144002405d805e009c19583cb00d207f43698ce9022e01745a18af72585017608b8302805f009c391832b04d207f400a9067005e0f6496181b929b900be013872304d200540fe83d9005e0cac0348b4304a20a54085402f865601a4391906f06720b12013c26903fa0054013804d08b61c7c833802f00ba15c404c808d010203161ec8c6881334774319408d804e0134134850d09ae016c753800f005e017447d871f002a07f483385710282028c0db87171b6e113c17f88ab108e12cc06e971f02be020414a926701120352040c027009a003c22d8141005e017447d86330102016c183848b1b6d02064a6894519b63ef44ac405d805e009c026871f04d200540fe90670ae60174107402f802a5a0c013804d0e3e09a400a81fd20ce15b400796f111f6050402d80a3036e1c5c7539315272e22b44578c7519e61bec98a96f11ec63bf2013c081051e09a4046802f004e00545a880c5019a026436286c3062a1ca40bd805900aa056c93383b7073603941c583f31cb5056e84a91d5057e55cc16d8b44819b00545584099802a0a3c5a8831504d207f4833856f0b610236040826904560d9c01780270e52028c0db80cd28e2136c0db87170c510206013802f01021ca404c87b51d7a023204cc081004e00bc134822b096e023604780a3011a22b44558c75165e37bc3e88098811b095498a81b701461c5c3aa87d117da24da040c729004e06dc01780a301021ed46dc96f1011a056c52090a113e1056e39487b51d7a1ca40db80a32de2023428f86db1c4622b463a8669115e33cc5a6937b1efa1692046ca2f13b228b44ba861b0dce283a040c027005e028c30080810fa228b40db86db13b21ca400a8b97165226444ba84bd1b3209b2040c0152d061804489802f262a06dc051851f09b6005430090fb0e2e3be4040813f197e056a040c0150c0243ec410402f804e1ca413481fd002a02042fb856d07b22e5423d802f1e7a170c770839b0e0618ec046805104823d2a017c729036e028c3da802f227e346c26084db209613244ba89d90c3632c2040c027014606dc047808105ae0a3c0c68cb9024228bc638885116120bfc5074121979a06dc38b84db0a3e37bc25088a111461d0442a8cf3205219c43f1896c8103028c0db8717004e023c208858911362c244508803002a16142fd90fb0c663be411582550c1204844c889d912ae283c36e86570962020415e81a282433be438b84db0cfa27545dd844f024119f644384db0961182638b82ff0eaa283c4ea898d179625c22c4cdef0e62264416789d88b0b1ca401381b70822023c05187170f6a3af43458633068e00bc18384db0a3e40a43a084a08823009c394801505123cf45e887b50e09009e0db80a304561bd47bc802708222a5c7f5858913b6023c4bb8a390b0a0a2479b86a11421161654b89db011e028c38b8993151e226c5848a390e2e2db42c2458984d23de43948feb152e06dc00a85f70ada374c87d891307b208442e1823b1dc20e6c33e847109ae13044ef8741132e340c50a44c18c1213042c4855c8cfb3c9c33e808d0492165a33ec17d057d092612482be8983182426089d51776149c70a44c18c361302304c9710b13149c36e8e1489831c5c84b873488233de40db80a3002a000c208968505c65bc42608f13132e25948e68734898309a408a81fd007a1f0a208c2691ef2000c0138729036e028c0fe80151326276c51b8791172e28e42e4841112ee023c3738c448823264c3c881b70082060c4ac848f1f91009e1348729014600542ba8027011e10442608293035e1c1c98a85c918a20baa260c575004e09a405184111ef2000c11584c10f2212dc41044c184d2104436285750e5206dc2f18589188910462ba808f0d8a3de40db87c51fd608442088589098227522c4c2110aea023c38b85270dba0bfc25088ad09ae21547e044c1842215d40478a152d7625c2208c575036e1c5c2e48d471226182417f8447115634944cb40278aea09a439480a3036e1c5c37a8411098216240138feb142a19f44cb808f151e226c58483bd05fd009e39484110aea3de4013868923321e9c75e88208d134c5439484c10b1206dc2ba87910bc61bcc9e38e228b1315d40db8a97035e27cc7e4848f19b513060db83b90c4a162454b89f11f0e4c5426045898c4a06dc1dc8675082215d405186f50b12284c61f85e30d411626312857504d23de433e867501461c5c37a8589077a111e17f88ab115e2cbc6798e1b271110467bc81b701461a243d389df088e2a5c75182691ef206dc20889d48d1315d41348f79014606dc38b80150e0a2ddc3808293130e17240018feb13be1624208cbbb0a4e0f6431290c715563d5a134c689009a010c04e81fd04d2) (q (ReplayFast.packedGroup 6 0x1f1c45688550596005408580010e0e019412c8309068a186454140378022185c01380170ada17dc77785968023004404085f70ada009c00b8021002a1472008c02100a6004406481b70dbe023405180210102005c0138011006e0304005845100a603240db86df001e01342fd80151bfa031439e8be500be11b426b84331252466c49688a112d617a48c340c58042005c0608081001600542fd80c9018a001407893f52105031639280590cb21b2c2b880f107510306040800b0cbe17ec00b80210f5203043578ec11add0306040800b08a21c942fd8017004207940f58179000a485421084ba811b084c008800f009a023439788a110aa03240db8037002e030406240c997c60352062c00f009a25d45158bfd0bd227b2060c0111a5a00840138011001e013400b821316aa24c2046c011001e01342fd8037004e005c0108053002a136c4c8897504ba02346158c3713b206dc18481a6811b00dc008800f009a009c26d89910042084c2798d2d13b1004601b801704260084108801100920234b6483071b6e2f342438ae4811b00440248211006e005c1098021036e364c7538755115e33cc04640999a920192046c0a3179a2b940468c2d013100460268211006e005c1098021179a004400c80a301822b92008c017179a00dc026805f0c7208441098021036e364c250875509ae22b4457885519e6031400880a3011a048404c4011804e005c0408021002a1c94228800b019a004423a80c91e4e0e8a008c725093a3d1400885710cb23e92066c451002a2c8c61540c5860e2f344118e82818302348148098811b285468680dc806f00dc2b6808c806f00dc051802100d206dc0408feb0422016c0138017011a17dc0e78dd3055600042608ee109ae0e6c062408d806e3fac1088069036e016c00b82130042014c06085c915ca023400b802700d2016c00a8feb036e00dc05180c10b9208447bd8001019a111c6db40dd951a28e2046c0a30dbe03743aa82ff1ac625c450a808d0fc5037645588532819033601b802100a601a40db86df1fd6084402d82130df24f1c4ed40c1806e028c010805300d206dc36f8feb0422016c0138017042600543838b2d05561be46db8001115a111c42a8065995225aa01bc0811fd60054067806909de4a940d28457093a18e4299857106f2004463e40278102116c0fc804d006e019401387d70145019630b808f0ada17dc25140278042014c01b8069036e1b7c00b80810172005481388051fd6084c0328026813f03940b94065894e00dc03481b70a4e01944578cf3002a00dc8138feb0422005c4ea8971142a157462e40658042014c01b8069036e1b7c00a90271fd6084410986f8806f116c0268021002e020405c81f90426014c01b8b010ede0b6414d81b7031a163c36f82111f56028c0328fc500e3147c93a8ece80cb185c0b585f70b6d00de22d804d0042005c04080b903f2084c0298037036e076c108807100ca028c228800b1f5623842b880b722c901c636f8a2f13b225d4264861b0612368462e40658102116c026802103b6005c05c804e806f005c01080810172116c02680190146035401b804f84220b8430d82e124ea21cc025854d1045012e4a2848b12e100de0108017010202e47e24017981e0f942ff8015002e1c02013c04b1085005e010801700d206dc7f582111b26084c01b86f9115a31ec8ee833d004e014a01bc081034a013a00bc0cd0bfe020400a801700321c94228800b009e1ed4101856d207e3eac0ff8d9a802f005c8ee80cd04260084029804d0146023c2c488a110060cf446380370dca41944ea403798f608cc01b9583141d00de04780a309b63f1c4ea8953018223aa00bc0a301024774010805307b201c43c781b71f8a0cf401b8065002d01c62b680cd0bfe02048ee80150f6a1c8c7748203013e3b147ad91d3080205f403840cda3ba008419e821300a6003c0248211019a1e1c0db8d9301b9042e0108053067a1e1c0db800f042201246c9821301bb012c37c40cd802a17fc38040818102010c22940999452283a040c453010202740518099019a01a44ff80d50422281430d902913cd035639180150bf6196c3b1878f26ce481c8a4928703ea1abc21381970b8103360db90490042014c04089d306121b7c04c8211140a344430d8495115e262c6798c0f18ba25ba04cc08113a602740108053019a262c04c81b70dbe369c55e409981aa02644b780690f1e27fc38482ba81ab008402980cd131602044e98ec71409033604c8c0f12dd026604c898b03b628142f789e6813302044e982cf0042014c1318729013a084c37a8b3d0b2601a4132408d87762142040c9fb033225bc00a89e70102116c3b79049009a06dc5028b49204e27fa040c9e70042014c4fd86e5013a369c0cc896f04260d6450085e9189a313c502816b001e0132025c8ad18f6009e02582331c4a2752010c0270e4a07f404082c9004e07f43928269002a11443678021052a0a240408fcb01e20dfc239408180420a24013808d052a02040fe872504d2005422886cf00160c14193800501323c9c066820f01e1033622884f721a611ca04cc049009a023c1098019036e3e9c26b84ef00be0d6c450889b16121d640f986dd1d6a27a42f48cfa811b00841478289004e0124026821303fa1c94134801508a21b3c00c81b70016) (ReplayFast.packedGroup 6 0x1c6324017800e000400b89df130e116c1f7804c802f005400b845b131a26448f88938802f002c9b58df7006e059400b8409014500de02682130002017c00581b7272e22ac59780370023010c109809d002227f201bc04d00be002c0db9341042200041098021004f4bfc6a996f118cd002e00087230f260c6c3b240078016001c00082c68017001c021804d001e00dc04e805b1a36369c000800b00424bfc1099150800f00dc04e8da700160004109802100a6280c013800f000d009e01b8001140602746d3800b0042084c0298027000f08440038a04804f002c2ba804d011e00dc0008027013a008497f8041036e380c675918d035e1362020c04d013a369c000802125fe084c03484d922d9009e01b809d001615d41a080010042009c0db819f267d009e0138037801615d41098021006e0104007804d011e012c0278a0f00ca25c42e88ff7131a27a405c945280cb013c4f4804f008209ec4a9804b1d19013e0058041006e0084029806500ce173c1d5804f0c0e30da033c04100ca09ec0258a7680cb0104025800b006e0d04032800f009a15d4047821300422f244f68347017224f2032c041001e013400580370002008497f85cf0756019400c80a3089e43da032c0370756002c2e7802100a6013eb7281b68097010401b800b0aea0d04000802100a601a40d781b717923d84184946722f5010601b800b0aea000401092ff002a0844025804f00d2033c1758c450b520102027c04f0016084401b8d1b0b96019450789e9185a21c4010800b006e346c2e5821100024bfc54f4065801615d402584090146113c68d8211006e084c010800700a5013e00585750c2e4e8c7148d1b0c32002a025c211006e000400585750682008497f821300a6178c027804b274601240518db7089e2c7a027c06900b61a140db404b8002002c2f1821100424bfc414881f006e002c010821300a6595c4b8804f009a0ee40258348809f002c01b802100a6595c4b882130092028c025c44f000d00de01b8001084900de0058001006e290430c85750682008497f8053002a01a402d80cf000606dc341919906122c2403589791916172458840378002284c00585750682008400a800f009a00dc03480030f4e06bc0db8995176e2d5c80740378002002c007804d0c3e284c01092ff00a600542908a2d006e06dc1848067074a122c05182cf12b6104c4ca4037801e01340008a13001615d4109801901461e3c2a584db07c1002e00086f50016164c22c86f50016164c03492ef006e1bd4005968b0b2500de01b86f50016164c03480190146012c026804f141e0adc50a404f8dea002c2c98019014601a401b804b009a019400082130042005402797231a36113c97f94cf14ed013e37a800b0b260064051834100d200dc025804d00020084222848b19b6121c4b6804f03a6175c01080530dea002c2c9803700960134034806500021bf411f876c80cb0844508808f145628e46d889ee809701a439180010042014c00a845b1dba1e1c182909d1a3628444c9825b0c2225dc809836b12b100de37a800b0b26009e0348ed880170004109800b00b600840298309009a003c9c788ad18f64bfc7b7845b26d5002e010805306120d0400092ff013222b463d800b004e3dbc047802100a60c240008015132a47342b4809e804f0d04010805306120264456800b004e023c37e8c750002008cb318805006e0844b78806529d900de010800b011e000401386fd0046598c2b48c0d068200840298309013222b463a80010016009c04785692e1e1bf455c8c75000215a4b8786fd0ea200dc2439549011900de63a85dd00965c3a013c08f0086005430d8a0505c62032005c02100a60c2402180370682008402983090132009c000939b068200840298309013222ac1098b2f151e009c4568c750002002c2b494cb18ea31ec01080530612000400a86fd1122354c11a819c80170d040108053061202644558213165e2a3c0058027115a31d40468c7b0042014c1848001002a265404fc991046a221cb918964811b000401092ff0dfa53b437d848b11922a2c4ad400b80861d440008021002a1bd41de8e032a76513c2b4808d03f21bf43e8927501461c94228800b0d9e02dc2b7916481331d44000802125fe084cb9787571d9654ec2b4805e804f010c01080530612009c01bc09d13fa43344fd402791562cbc7038d430596135c1098a8f115a31d41a08027006d023604b8b0f12810206288897080cb31ec1848ac31c86256a013c5c9002a1c040138706806f00044ca898d2ce22622013c1f9053e3f9404f87510002008450896a512b21e9c1b54017842201340478001042600840db93cb00e251c2008ca05118627fa000c017004e004430b8001010217dc00a80211d8a0e6c2b68242800300dc0088617004e005c109802100a6023c026805b001e012438f8e0f0e9208440518787060e06dc28f86df0eaa22b442a8db70216113c04c8000806f005c0468025002200dc047804d0e3e185c040922d0a161d1c37f802100a61e1c0db86df0426003c10880490146016c0138e0f060e147c3aa88ad10062154a1082e90596042c000901b00ca01fcb6f820a811b004401b808f009a1c7c30b8081245a142c3a3802100a61e1c0db86df0426003c10880490146016c00b80271c1e0c1c28f87551162)))) (q (q (ReplayFast.packedGroup 6 0x236000897c810f0004518407b80022782037c001055901b600082ae80d300044d940678002292202fc0010f5d017600087b280b70004527405380021ee2027c00113e901360008a1680930004503404780022662022c00112bd010e0008a42806f000451d402f8002296a010c1070b7900762e680ca8033000400489ca802f000463a8b650dee2a92004c017065607f439186ef0032007402a802104ae05dc16082c9187204240044021808600760fe801906560074391804e803b005c19581fd0e461bbc00c8257003a05d4164802111ae30e4017800880431c8c0fe832b002e1bbc128828523fa095c348819703360d54010963506d200dc2a0402180021bbc8fe835503fa0cac1288291050a095c0ba8259002e08ac00c80a3004e49ac330800502360084047858911422d940238be10089011e37b8a571cbd008651e802114890116000801901461d440138a4f0322290c4f08a311d4a257c39881471146043c4368655008d00763778017003a18e41aa8de703fa0cac12882570e4605ec5f182c11f6e5b4a00ec0010dde07f419582570e460114367817b0b5a15c42dc886124d64864894841d009200749318c6e80931c8c5f18ba50d55011637781fd0656095c0bd80010dde07f419582510e46006416483d900f601141608109001203cc310835f25da0c0a022c00106561bbc0fe825104b2005c3918019014600e400480f324d6191432d95eb008a445c52a4045a746009c6eb800115665b8c02684dd20e1005e00b8ce8806f107435540178dde07f4195803704a2095c391805300be06fc31f83ff008a05d400b805d17ad011600080190e4607f419586ef00a60b2446b8109001201bc03d805f037e18fc1ff97190c2e0b2c01b825104b2012401386cf08ea016cb698731050a228c0228cf31492290c4be8f7d13c1016e377872303fa017c00c832b05920424004807b00ce00dc128825721560d7c931805b1da1019e2c086ce80bf014c01b805f00ce005e37781fd0656094412b87230b6605dc00b835f0039019e000803700a607f419586ef00be066c307405f800207f419586ef006e094402f8291170d0196000876680bf000402981fd06561c8c164810905961bbc01b825104b2095c0248019004e016c02f88d7001244f4902805d00de49ac1af85410aa2165c3bc8045149225f44f08a430c36074c2eb96b480bf07f419586ef006e1c8c128856d00ba165a02dc6ef00b205ec332856d036249aa029c03700a6016a02ec21b1a79016e377835503fa0cac12b805b03960574935405b8e461bbc0bd865b1ed217d493584272c6a4862029c0010dde0d540fe832b04a20a44637404f88320b02022c027120a22345978733217e37440228d56809b000494e404b8ade0df42cd404980024eec5274037865607f4391803680870cac391801900b215ea01bc2c900320172013cae700324e0a010c0010c8a293c377825104b22a8200ec001186212d43c240178dde39c200ac0011f2100460fd8374801f1c6c1d740018002035a005c8a913e5001e00c80a280071b2c0434001802a1bd4010805300024bfc00b8003004e001c007804d00be002c3d48011142625c475c851104ba27a44a9801d1e56164c641864515bd0046003800b0f52009c00a80111d722cfa008c011000200dc05e4041915a2dd461940378022001c00587a9001e0134013802100024bfc10980151d7200dc4a785dd034200647e88d9c806f122c008c00700161ea401380030042014c0008015141e28b44ba8eb913da305c4ab400b8006003c026805f000e009c000802125fe084c108800b036e4e5c4568c750b8a08740088a2d2c465212008c003001e0134003800b042600040db805f272e005c4578cf3115a008497f8053002a00dc26b84db014600443cd8e8b054e01b2008c00f009a084c0008003000e002c0db805f272e22ac5978017002222b463d80270042014c97f8639187e033412e8c1f0d3d00de001800f009a0004003800b036e017c01092ff1c29003e00380270006008400092ff0426003c02496c90e76084405181b71d4e0c1468d875d115a31d410e844f231d001e01380030042014c00b8007000200544ea89dd027e27644b5804d04ba003c4ef965b0c222b4418288af1dba378c0db40278006001c013804d006e27544ec804105523e32020c0490146001c01b89d5089e00044ee80030b1a00543828787037900de00a82a51625009e0018017000e000400a8729027e0a942218dbb1a621c1ca388c450b92087a001c0170002005402d80030f56386401b8017040a0104013872501d9009e00a800100b6005c0018b2d0b92008497f82130146010c509844f004e023c6278a36804f01a40db800100863e1c00a805b002e000c5968037042600843008211004d010e05180150002016c00b800300822cb42e48069036e008402980430892113c4b8954901423a1c508860103b22852021c0150002016c00b8003165a172403481b700424bfc1098d78808300dc02d8043288900de00b805b0002190c0014017800e008400b805b008600dc4c389d303f2213c0039619006f005c02d804300d206dc00080150c8600dc4c6899513162cb42e496110a36149c0518f671e4e3a3a01bc015204d005e00b80010042005401b8dbb0f5201044ca8eb91c81010600a8d2a806f) (ReplayFast.packedGroup 6 0x22e0e881eb030a00fc12c808b017d02ae1ce839b0f5a15b42fa803302a20eec28291e908d60a242db81eb004a0ddc055806c877700cc0a880550f5a15942b58efb0d2607b493d904487730ecc1ce83b7a46219da1d9c0c1024201e41d7d09f0ced05f697f817d261d0ea608883a385be19da03ac0750ced088e043804d090e013a04ec223044e059404e43878c060af43588ff30d52073415f82c101d21b2c5f5828886af3e2c2fa8383070e48c41d18319062e197c0bc84bb24f6361c1ab86a6874717d41c18d9b0ada165477b83a3285a0e0c6cd856d224e1aec69e82c300a216da1d1c0590cba05e470285be870f48c42fa856d062a1bc415f80eb00a2197c635803f1ed2106c21c43838ade0e6c2ca435f8ada17e4b6b40bd817a19da199c2c7218d0cc65448a9a865f05945d086670b39091e162824686570f1c1a442f788960132155c7a305be0aac930874f0cba110217ac2c50e921d1c17a8b1485571e8c887426d84ea0112129cb35049f1c7c33b4247869254c4051423b81e2028a11cc5710111080602180010b52497209bc3970111043e0fe8087009a497402190c70ae203c416440dd80860004b19804e80ef113c0264053808e096406e80b7026e0232025c04b0e461c6c361838500a601dc100810e8293052450a4201828e05de25c9496823b39944bd85f113e5027ea16859480ef185c377805b02420e2c32d8f690bea16541bc83b3084e106c94f823880a7012c38d86170dde0e1419092c90ec21dc4029805b02420e2c0ca807680a74b2402583210e461c6c1c2810f2b6a1c8c361838300a501de7b485f5065d014e30b89c9138610f411c404b870a012c02980770dde4b24332905314c901de30b832125920cc4195809f00ee019a04fc26d0f120aac46581ee80ef1bbc964866520a6021c30c80371a120f6402784930091014e025805300e601dc532807980ce186401b40778f160472039c789166d014e1c2804b1a120bdc1ec8ed880971bbc1c2804b00a604743bf877d249e01e404f40538c2e1bbc19092c9066619945be8d5b02ee06542b69433028e009411d82471e65012e0048617070a01dc0a3810f050e1dac96483210dde07dc684819504a6091c9368073070e0ec4025870b1ed2059c10080530876244211cc1950bea5a7c36a4177811e00244e640038ae207dc143926724b2000a03bc00900ee15b40874077870a01dc3ca80c0821f023c4e64077849e05dc30b81f7000e4e8c68483d9074644a43b48053021e0d7c5c580771ac23e6c11c804b083a3e7c96743a3849e4e8c68483d90dde1e14332913d00f20192127c6ef03ee419c0fb86ef049e0a1c032438b8c36019a087c053021e40845c5411d8dda04743bf41e982c607a21c2d1b3008d0e0e2a38a6486ff0a2c0f6919717720dd2131c4ff00d2098c04642a196f60a82001c56d00050a6616282c705310ace159923c80eb1bbc03a40ad862a02b20f9c1f327f109ee1ec827a84db1e24136424b8c36092a007c78d001d096e195825a86d7129c2a24369894e1c9a1b3c4a70a2d0d7e253850e86b3129c1ed434b894e0f72051c4d301450d2626580a2868f133c0514345a342028a078c0f101450cf61ea80a2867313dc051433589f6028a071c0e3014503a607480a281df03bc051432789f2028a183c3d301450bd627e80a285db14dc05142eb8a66028a174c4f501450b9e27880a285c713bc05142e1977a028a163c45101450b1638e80a2857b1c9405141f18baa186c2a387290c8e009c21b8679082e001c8f7859f262a21c458487550a4a43f40f88e3e85771ca40138a90856f1ca40138e3480831c4402042b38dd2438a158c71517450abe3878b7480eb1c8c03a40ad851a02b2156c0ed108501c6389807085571e24206416f8e2e05ba154c32109350a9e3d68dfa854b17741fb429f8076323214dc28d21f10a663d08bf0852b03b462f427984f2016a0e4c1c900b50a4e07695a8851f2b6c2c942898c06399a13dc2f509c509b638d83c284d31b74485426581ea43ba059c2730165029684f80a484bb401c284425ba13e12a212ac29905d904a63cb812884871afc1c1424183fa282211fc79912d108d6016845484671bc48c8421f8f2e4ac210ec5f914e1084e407806684232424026420fa1e201a20ffc78907a107ee8a58048832b15b40ca41f59ebe01320f9c4c700b5076e919804e83b354d401b41cfa41a01220ded44b0b2506e699c8042836f567c2c941b1a14a016a0d7ce950b25069e5318068834b29a402441a394de011a0d0ce1f0119067e32f813683371334051419989aa028a0cbc997239a092a09bc5fd02ea1bc486886d717060e1436581368323266c02d827313c500060008f1c831b0004159417d80020d2a0bdc00111cd02fe00080be821b0004086411180020442082c0010209034e00080d282d70004386415f8002464a0aec0011e5d056e0009524828f00045c3414180020cd209fc0010a79048600081908237000499b4117800253e2087c0011825042e0009502820f000467640f380022f82076c001265903760008a6681af000457640d580024fea067c0012781033600094428197000497c40c980024d4a062c001184103060009368817b000498640b98002449205bc0011e9d02860008f1a813f0004637409d80020ac204cc0010f61)) (q (ReplayFast.packedGroup 6 0xee409081bb0ada17d430b80c100c207bc0258057285a3282025c6170182018400683b9024217d40dd856d03de012c02b832d0c2e0304030800d03ca0ee409085f5037615b40f780df00725a7c0b186f11ed2196c03d805b00ae32846a580b10b26009c09986768163015c2b686f1070603d405886cf01c2038c03e819b031a0da408d825081c70d14075836881c30bb409a8c0b04920da206fc1bb0c2e0304030800d077204842b685f503de012c0f280e11f1600fc0a580de81c3185c1dc81210182018400681bb0436196c2c980e30092185c0608061001a0ee4090856d0bea06ec0f7805700b6038417040e38c2e0304030800d077204842b685f5037607bc02b807b00b6012c10d865b1942352c2c9802703ca04c453d81691a1204cc1b482ed0336038c95183448267012402b82bd09ba0eec026413180ae352c37885bb06f203d43678133065204c415f413386d20bb40cd80e322c604cc12b40df8706037a10dc56d0bea07bc02b831c83df197c8408233000a10f494d86aa83770ee409086171ded04c6098825681c30d3c026404b8772048430b8ef707720484030800d0c2e06ec02582651941012e30b80c100c200341dc812103ca086c02681bb03de012402d805701c20814684804b05c2164c1a7c4dd07a1038602b82fb060607f408d80e0843732840dd826500ae352c10d839906f20c7401f8a7b0cb604240b490b106d20bb40cd421b8376328413281ef00ae1b1c378839f01624f64560811b04360942132c5f50ada1bc432f90811ed208cca1683b124f107be2fa856d0de23e2c1c183d91dee06ec739803f1d9a19cc132817503de001432f843d0d55079606081e50a0606b20f2c0c103ca10f400680610c2e04841a780590cba15b42fa83890d5610e40f7434f81820184006834f0242164c000805b0b260d640d64331914222b4198435989ae01ec171804d05fe22ac597903b028e12e4023434f8182079421e8059001a018430b80070f2a07fc894866102422f9c35686a70bea180c48e803d06ce06d432583b506b210b20f2c0c10c2e07942a8854f035a0b8c28191e90242013c1ea83d3069e44a21e9c04d0a360f4c1b543d58bea577477b43d38b26010c00088b519ca1a9c45685c922690f4638c8049001a01ec03083bb00b50f2e03080c103fe00621b3c03d00720d9a0f2c1e5035904e609c804887771b7422585270cee046c1dd82d104620ac496a88aa8777149c19783bb19990f0e29382cf20760cbc1ddc61311350ee61d780c087573c8c33b434b8ab61aa2196c2410ced079626b800d00c2030430b82e30a06048402d804d065a051c25c80f3065e07942c9432f8dba2e620f2c79503c90cb6322831d0002164c96482c2863b1bc4650942d1ed10b0e3ca8780801b03040c28049001a47a40f58061058644740a342c385860182006c00d01821eb47b880ce85870c5433b429b85ce0ba401f41e58c4219da09cc481009d003606080610c2e003409083a30f5a1d3c6c085530a9e0cb40f5842b200e0dca019c481009100360068603004a00cc0608061063a0792019c04f01821eb40308617009a12040248033000a10f42158f8123d236ac0a34033828e0a3406c400d80c2185c06087ad0272401c0068033000a07960f2911d019d04e621e842b0d4d00ce3d6805700aa14ec45a8c270536051a006c7ad0ada00cc3788c0b02a204e458e800d191e165a006c1750019062e3d6818a84ab0b9c1748cff04a9098e063837084ab1eb46ec86b1018e45fa11fc43d05d6159a0e5c2bd01de0bb416186cd068d071e293804c838345d4002406180c206b60248185809e120402641238c061eb40f68151171e4702069c305078101b612f804480c3030430b83b300da048c030856d0bea0e0cb4f86b721210186091861701820ecc030806d0cee010c03d804f02e6023413185dd030a0d5435f80d3218a0254135850122cd061602180690b26041c0008d6a82e7180c19741238182018403683af00b6009c03d80470246164c0038069009a032c7da4123872201a2036c3b301820e2c02d850301ca05cc30b80610716016c060923d0b26019c6c981071a2622b4034807b18f659dc02340618766030430b80610716016c28188e90fda1b1494240618766030430b87ad00da018401d803d087e140458d85610806039416384230695018630b83b300da3284021804f00d2030409181850b3616740308603008a023460b804c830b06ec73981c68247328402187ad009e01a4091804500c2095417e8595008e02342e4804d075608f457a82c71991048e02680ed891e013a045c0c70ced01b61d9839d01821eb430b83b900da164c0558c15047e022c00285910cc61aa2055c7ad03d607948f4803f2252055c2b2408b8f5a305411f810b000a1a3c1b987810aae57a2036c39d0fd602ac02180270f5a013c3a880ed000201b4045808d0bba3a1c56888af030a160c091947f02ae14141b98565060a3042091c7ad03d61a948f481231c8d06161ce839b0b2e1b240c281eb23d228d401f41858f5a1aa47f981cd06e607049d9408b8f5a0bf430181ed184e008c7f981cb035901b63a8839d0f5a16442c5806d03da309c1448ff3039a3822036c58b0b221d44021839d07361eb404685dd1d0e218c3fb808b0d523fcc0e6837306de055c0ac85b700d9) (q (ReplayFast.packedGroup 6 0x1646c981bd026a011c12f80450076185c05f817b04b2019c08581cb00be098c0a6800503c20afc44d8b09049d0afe02d80270e6219dc16580c706dd098e08580590396017c02d80270076185c0bd8259057e22ac59787310cee0b2c13142bf80b2072c0338d93037a093e0868c568397042c02d8059004e019c6c981bd026a011c12f80450076185c05f817b04b205640e5800503c20afc455824f1b860db2127c67700b2042c0de861700b600b412c817b008e009c09a825f008a056401d81cb000a02fc0f082bf1156019c6c9824f24610afe59787310cee0b2c18b836c8397016408581bd0c2e016c0e582cb1c0e226c58481bf005a04d4023825f008a05ec0ac80671b2618fc127cc5707f639320e5c17b017e04d401d804704be011402c81bd00ce042c02d808b02b2185c12c82b5049e00fcb8c83ff057e22ac5978677039647241d08048857f19dc0e5825196da0132127d6a1021700ec085808b02f5042e02c81bd02f604d4023825f008a23740a983bd05e618d40338d93017e09642ac836d010e07440858437009d0926836804c84471c543aa86870ced042e38a86170cfe0afc6d0405982f6042c3158058821705ec01d810b026a011c12f80450c2e02fc12c8223010e016c00384db004e08d602680cb1b29088e0ac879906ea08d40f08005225258da01dc135017e05ec127803b070a098412f804500b203dc29c81590f32064c11182490f01088e29c841f2e32159a0c9c1e7037e4e4207bc135070a0984111405991ba0bcc088403b832600ec02740579db6378a01dc03b049e064c0338437026a011c12f8d93037a185c05f818102f60d0412c83bd00ae016c07b8e1509ce016207bc03b0326151c086405998ae385445784e519e62c1433f40578e2a019c21b80451b26016402b86170302237431a82f302a60afc3ab88ad115e33cc33f816b03a20ddc1b6873f067e03dc38a834104a20f1c3f08449160a0f2409042bf91ba0bcc31a861706820c1413283710cee074439f867f0d0e4912128c7151cd21854132886903a221cc33f41938076052e24f81da807704d401d82612362076a068cb0519b900ee6c981bd049e04d405f817b04b2019c023808704be01140ac803b11ba016c1de80d10086064c0e782db029600fcb8c843b0ac5052e6c9805900ae185c01e81e7037e09941b68bb1237639a419f84d709ba11241e3814a8327010c46e805b004e019c30b804f0baa0f6458d804302b200f40f382652dce0942068c1bd049e0ef446e805b004e05ec09a804704be01140ac8d930c2e02fc12c80d1007a079c1328757176222b426b8c7b046e064c116c3d9216d064e09a8d93037a073c116804c81a302fc46e805b049e05ec09a804704be01140ac80671b2606f402c8259007e5c641fa83ff0742073c16d856d0bf2019c6c9804d057e066c9718dc501a20b841a486bb0b32064c337422d889608b497b42bf8a4e0afa16dc51b05d60afe26e8e148077021c0bd824f017e096401d80390c7e016402b88e911da156212bc2f3069909460ac8043009e1754326875728de2ec2127c617026a02fc0bd825903da180c315863b0c5a093c1288257008e021c12f82a70089095e05f817b03da04d412c88db04c20a9c4c842519b2606f401380bf02f607b409a825111b609844cd817b02a606f402c805704b2263412b88ab165e350c398891f09ae0b2c0e7811906da0cfc93a80e884af2e04182898524620db2128c02704b2011c02d825f008a054c128825704cb0c141db836c84af151c086804d0eb20e9445582cb165e11fc33b8d43009203a426b811884a32d54026424f84b20e143cb82610602092618d867684370bac1a441e587b2071616d82dd163506ee3d68b1505e60b7c5c68507087e536448b92030aed058e38d8322826b076c034848d03e904b63d28d810ad5048607480a281f312340ed409f821a584203cc6ef25710186033805b021a3852025c6170182018402580790716016c0c280490a0648f42c9824f0e9a027c02183bd0e2a140c033804d07b2013c2ea8a8b15a222bc9cb82ff0cee146c9168349068e0c1c07840eb825a0bfa04fc5030ada1bc42cf80eb011a02e42fc8311013d03ae3a6818107b215b407c8d091dde192a04fc56d14f617e404f40b18f4a0eaa025c617018201840f2804b016203ac1d7813502c6012409080190b2504860268043009e146c0008ce5115a31d40908a8a82c70f2c2c9804d0896012c09a851b1a3a010a09ac04b018200340f280b101d60ebc03d81350f2a06340b18048831b42dc0a341699012013a0b1c02700b6164c02686230086058c1d681170661058e021802700b6188c026859311c62b4463a88af20b60cc20a5c2bd069104d60258617018201840f280b101d619dc02683af008600242c98001009e04d417f88ad18ea12045458121009104d615e8349027211b42b0843d1a9504ce15e82c08263046c183837b2c7200fa090c5c9070631a40a3411b857a03c41a340eb81820ebc09040e3809a0bfc63b88088163185c0608061001a079402580e100b61b14058859300021c54224807b07b20b8402484dd009a0f0c33b832f0a4e0bfc02382cb1989038636288cc81bf07140e6855481631b1435f8795180e3f8496491068097185c1dc812101be00f402583d919420df41cf404b801a) (ReplayFast.packedGroup 6 0x140c0dd800b03fe438c12d9171117a35fc01f863d02260f6423a839b0b0e03d403c400b8016140c0a380e10016427c33b83d90016051c8b08093171a467c165807f213e064c4c281cf01ce28444f485e515ad039e005909f27c1028ea1c827f28b9002e1ec8193001606ec33b8503031a1c7c02680670b26013c28180370146458423681cb071a010c326804b287d028e02680670b26035405187172195028e38f85030146039a005c3d9001504de08e94868017002c281818c818b15b4863400b87b2140c0c9916108da0e347a2800b048e031445681d9036e201a062c15d10aa2d9406286f7091a1a8a005c5031c4e11b41c691610376064c38f813703960334a7081c7115a2154062848d0015071e0e382ff13aa28542038a10839708e486341378a06389c23681bb0e3e45840e582eb03b604dc91641db8e3e09020e7c2732871071e4c6899d16da265a073c1fd01cd06ee0dd814707b20be20ddc1c7213e19dc0e3909f204a051c4e785030376038631580e1216d06ee0c982990a06073c0ed847108ee06ec07041dba13e447c0c987a1003e01fc0498b8d233e0b2c6af8ad7041617243ff86a91612191414a41cfa19a26320e3c193003e071c03481070b260ef443c41cb858e3d1c1a441c7828e140c1168d930326007c281815d0dee222c58481cf038e0b140e541cf9e720a3a0e5cd930a06071c163846d1e8a0d2428d81ce837b10d45834109858e044c084813580be11d2051c2c7058a140c916813515c63bcc7a180a2832706f40c98c3a838f072c0e389d4837b06f428180c083b326fc5b689c883a30cf410d41bd837a1b148628146837b03043a681bd028e025489681bb08ed073e38a82ac83971c5c29382ac838f269c1a88a14837b3bfc13d41bb86fa30f20c9c50b0a2906164f2827d1301054e00096330085052e0ac85e6826b0b1c09a8f2701460d1c1f892b4826b0b1c238400b93e227bc00592168263173c57540f98b3642d411340f7868619da068c0670bc2019c63080bf8752164a05ecc9310fd01b626e90dc803f03e433b817b017e01b400f8259009a013c060848102b2130c02485e72461022e0dd83c080772a541b1401f81f200ec03680bf02f6007c05e80870746022a05ec0d101f2151c00f803b017a007c07c81310092019c02780d1037a03dc6c9803b017e360c193835f0a3e076409f8c60826303e4249804e81ef03440de801f01f2013c033817b008603dc3d2808701f204d432685d50096234c61640f781f2007c0bd83a301ed046e96b8b4681ef03e433b803b2232007a068c01f007605ec90d80d081cb1c8c19180431a6a013200fc01f000e03e4013804f00ce039402185d50c8e3e4c02640e5803e0344391817b06460302068c0f90ced007e07c81bd077a03dc07c804f00ce04c426b801f0baa057402180bf00da00ec06881cf01f20612068c3d908e20d7c112401f826203dc07c804f00ce064c6c981bd01f2007c4578cf3029603e402d8047037a364c00f88af19e605ec0138135017e10c421a80e501f2016c05f818102f60d0406840e583020d04169804b02a5007e26b806d02f6056407c805b004e011c09a80bf0eaa1d5c28d830d0cee007c2178562803f146c0728547017606041a081c7003d039626b84e909be012407282c70235071e169804b1b45007e58287d90d6a1a043e687d310ea007c2948837078a1194276419382f6364c0de80f900b6019c09a8047017e06041a081d90c4a384c02d8625004e013c218843502a60b4c35a8c5102d71d54467875682a71cc46d2889b16121d5c0ea830d070104c607c804f026203e403381bd1b26016c70a80f900ce06f46c9815301f2071a0a9c435086203e409a805b004e012c55f8bb111460c3443687bd10760f3430a413181f2016c0de867700da05ec07b81591b26009c033803b04b2054c2e4816b02ba012c55f8e151762228c28d830519e619fc0e8836d04ca0b740e382e705c204c41a44153809638fa0a5c04b0cf103e607c81f481171e949c8874f03ce360202fc3471dea028a01dc06d026a02fc0bd803b00be029c0a981db04c2052c4c887ad0326072c045414b8296054e0bd80bf00da017c053803b03b2185c02d815303c2021c1038007232a37ba103c17b017e01b402f80a703c2364c0de808702a6016c01d8047004e076430b81350afe214442b88551612228c15787550a92350a0f0c17b017e01b402f8259007607b4974802d0f5a064c0ac80a71f0619020e5c1590bce19020a9c259017e01b401d805f02f607b41c6814101821eb40ac92e90326179c0168405007d029e0f68b8d0f46095a036c13511b601b4023405f80be072c0de81350076364c026871502ba013c033861703c2054c1868d89014e22b463d823683c310c43288cb304d1054e0bd805f068202fc0c0803b03b218e40ae80670c2e1f3c3fc81530af22dbc4398f4082a705ec02f804f00ce02fc21b8153010d072e01d863900be0ea40bd410b82b2042c31c412d805620c41ca857e82171e940c9863d07f604b202fc13504c2076c02f810b017e05ec0a9c1590f4a064c6c087a5025a0a7c1fd803e821700ec31c408b8932073a01dc135007609841c2405f893e264202cc63b02a60b74103403b80b2011c01d817b017e04d412f863b04b20114045815303da0db416e867680b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c4458b0913c60604061811b059a03f40eb82b10ff104be0058a4b0c2e536c00581ed0bfa1eb48dc86b10cbe436c4e6408381062d7a095c00b011e28f2041c083035e002c52986371301020e041817f06c9020e00581c9011e002c04180bf0362278c37b888d16de0fac37b888b1612223440081e10237030c0e54083817e020c005808f0361020e04786f7111a0d0404140bf932602fc2f28988817f1bdc4468b6f132602fc2bc41118f5a0a340ac92c7047e0364002410b86461c8c33b4101801e21f207fc00f049103e6007828081ef19dc16b808c818f0b2c0084023801600244e4401b8516006a00cc00b0031006e00d802302ea067c18f9226817f002cb82899a81630d5433b40af89d20e4a053c00f05a62ccc0808ad6814b209c33b409f801e330a045c00b139901d616e80c680e7002c00789db08c628f202bc7ad03da0a2c0b0819e804f0af407782c8803707b42fe8bee802307f418a8132801f009c005c00f018601cc00581411b2607dc10586768017003c06a800b00e6003c02b80ca801701d400780c301160114039801b0016027c38d878d02c640bc065828d06420aa40a68010813f0354007408b801e030c02380370036023413a80d50036003c061808d00e6019c0058111059635443f14073801e01d403980d480eb03240074073801e002c065871b064201ca007c0750016022c3d2809f001e0eaa04fc00b013e0bbc045807511d21b1c361862b257a36040f581671fb603e204fc00b011601d43d28f23014a029c3f5809e814f022c03a80a5001623a4361801b0fdd029603a808b00161e94791947a80eb002c04587a500ea140c64e867700ea003c005808b04ee1e942818c9d129612444df4075814a003c01b804900362f34005808b0f4a029c2c9816300ea05f2053c00f00ce1c5417b801b189a0232052d497075e022a04fc00f0ced0246628820681172994045809f0ced022e0488a650b263b64043801b011a002c1a0804b0116019c1de80a518ae088c28f8326814b22bc6798899009d0246532801b006e164c76c8087009602440338bcd18a207d2045c08b0ced027e00582df014a0442045c00b0f4618ac44e800a8107200407f4057801618c40078111162a0ff400d811b0ada2b4a00dc00b00ae032c06a80c90e360c8c00d40578016015c041808b24a604ea045c00b00ae020c31586031ff607b40e6408380ae002c041808b009a286c12694968117015c005808b0106027c053824d02c6525c01b800d009e01240988042814f164c24689f8813f015c0458083000e427c4e7408b94ca015c041800b0b26029433b40838116525c041408b8016015c0458277028d022e53280838ea2002c02b87a3009a00dc04f8049017e020c242804502b2022c17e40838162010c02b800b0f4619dc38f80af0106029c15540b1809a012402b80b1001502fe04f804900ae002c01b81ed0f46060414580bf008602e42fe81ab21d604ac0cf831f241e0dba05fc00b009a015c058c00d0ca6042a04fc0570123094c00540578016003c05f8091001e002c04f80b10e2a003c026804900ce015c043409f8122003c026804f001e121c09780868123003c0058225001e0244017800b013e164c07b817d801e01a400380670086191c0be4141801e002c1778110813f003c0488043005e050404f800f00161e9411b4141801e0134025803700ce024402186470092042e6a7804e8107011c00f808281a30b5c33b4091801e02440868087006e002c068804e8123003c00582250122003c00581630b2601340ae804b0e2a042c01b8049028255a2048c00f0122007c00581630b26011c3d2823701071c5402680450092020c2258f84839b002c3d1862b1bb2588476f83f90d86589a09dc00b0f46180c3158c270b5e002c0f687a302763fcc7fd81cd087e2c548bf87ec82c3054418f8374818f031c1b9409180161e9414b82ef012204ac95e86c702c108de2818c9d0ced089620a86768237002c929878d0e361bbc190877d0ee6493c5e3401b80160a2c5e381750035003ea4b811b00161e3438d800f14ca40ac2818b1507fe0acc23b420ba03a002a073c0e71985081e689830520c1046e532811b2402046c00587a50a0632744e7411b8236525c097c00b11d21b143d2850308da0a7c1ce820a8237089408d800b082a51b208dc22500161e942818207025e046c0ac828d1ee215ac20e900706d60154008411b846e140c1038239179a2f14324811a847346fc0d0412f8216051a08dc717025e557c1c685271cdd042e281800b0f4a0564085811b0fd908de00582ef064a051a112c00b0f4a525c2818207193a08948af8146844b007c11288ad16ca089e0ae86f6844b4264149422198ae453428d832a8437113471e420b91ba1fb2103c00b0f4a140c64e82c5058e0bd4474902b037e134458a8247239507feb4b8042831f07dc142818e815f48fc17280af16f22e320facde30099079e6c981071a2102be38f82e50e91028e12c80a31d5a4964057819e83c30b3410441db8e2a3b2a0ecc0ef05da0d1a0e5c2b106b9058611081611b01071ea0d808c83770bb400241b7a50602320c9c2e10189002e0058113a92e06b207aca0516da27ea073c44f14290386565847080ff0e1412c801f04de02e4888407981863cc202fc0e900be11b2005c0c10326) (ReplayFast.packedGroup 6 0x39c0f685fd0036011470e80690cd648c4182904d0eed04b60268077889e1f7409d400b803a002c03b81058032032a03bc01d0016001c043805b09b6012c8b78077000d002e00e800b00b60216079807b008e012c65a801280c707f437885c9170605d4361904e8083012c0ec400b803a164c0438047006e016c089845d01aa0134082806300ce035c5e686250bc219dc16b80690016010427284e710aa04b2031c01d009a164c0438047006e016c089845d00c622b44558803165e4f4c15b87bb0fce02141064063803a044c02d80870b26043406a804d008e04140b5845d21c2195c03188a1100608dc03481310f9e1f94106820905a602162458084846f00dc00d810f811a17a4027406381aa164c08690e10226016c043804d0cee011c02591c5060a37bc03182c7057a04c4087806882d7013406a810d0b26021c01b805b08ba010c2e7804b000249748c688ad11561394273885510d22a7401588312d81041600e80d5021a164c043803700b619dc036d189006e016c9e3805b006e4f4c023804b056e0d746f782bd020a0b2c8e2806d060a326c034406d8676018c87085230f9d003e007816a80c3003c036400b8016018211ac00f046908be00785a2844f002c1b44149801605220c8c00b032100260058008844b003c134410580160412111c00f06b5082e00790708387003c0e1420780163d6a0fac00f0ebd07ce007883e83c3003c5aa41d9801e3fda0ebc00b074d057e005815e839b003c44141cb801e2cca0e4c00f1f2506ee00594fc8367003c6fc41b180165a820d7c00f2679045e00781168357003c566419f801e43fa06bc00b01ad05f600594a082cf002c96f4163801e2fea0b0c00f1b6905360078cf68283003c81e413f801e416a09dc00f0fbd04ce00787e08263003c6c440998016026202ec00b00b9016e005805a824b002c525411b80162912088c00b14a503f600582fa8153002c181402f801e185200ecb5f14ca01cc0548385005e02fc047801c817f002c9dd402f80162914017800b001e291404780fd13ba2a3c4508b65017d03f61eb80fd07820bc207ec00b001e29140478007018648745468a12805f00bc1b240e78f5a0bf40a59230815302a403980fd01ce223207ec073017d039e6b38852817f359c37b40a9801601cc52285cd001629146a08a528107003c71c888b161205bc1ae82d1215101ce53280a901060e1405f8073111a089a039c9c5165e1c8c1918072817f209c4e240a9817e02a205dc00b274502a653280a901060e1400380c30176023c50a844f001e272439183230fd2277a05dc08301520d942f28827137502a6005808314964c8400588271399020e04180a9147e002c2a18a528153020c05480bf14b102a6089845d010602ec0548547017e19d4780813f0016003c33a93a30dee41c4583888d07ce2cbc01a93f6817f002c33a81b2817702a40418543010619d40ae80a9017e1bdc05d89ee81a7003c31384df20e102ee005800f11162c244498cf3111a2cbc33a80c327463c049fb80fd18ae344c30e852b0fb502a600580830cea057437b89f7001628f44468b6f0cea07cc32483bf0911020e0058083147e039c529408396be020c005800f149602fc06989df059e057488d86f68107044406980830236299408980bf026204bc047800f034e051c05d9439151e30d4450889b18f62c24007830901862ea45b0812508f202a2097c2c705c604ac32f812e826352cc007808f0e6222845b286f70bca26ea08dc11b00164c8208dc00b017e020c06981110116044c16382e30256197c4fb85e50dee22344458b091546002c00789e30186286408d812f857a420486885711eca08ea095c2bd03b10446005800f01a602fc0888a3d13b604ac54788a116ca05fc37b4111810629942a3811308ba0444047817f001e1bdc838888d16de2cbc2574111817e044c1718110823726d41d38ba927c651a2088c00b03621bdc4468b6f1002044c2be838d159611da069cb5f01060444532800f0236034c089854708ba089c4468b6f165e023c6a18731006a0fa42bf411b81a6044c047800f05c61eb4061814702360f047b8889b060a2d8a069c00b1496006c4fb85e50dee222c55180c3001626d413c80d3045d04460898083022228e4532800b001e25dc51e82e30f5a27bc7ca888d138a2cbc0478731059612944ac81591ee208fc8ba81ba8223299404180bf0222002c5e6836514950446089817f06ca002c01293c500161eb4171815902223dc411f89b505da1b6400282cb22ea2732041c08316bd03f6005800f147a030c446888b165e2c2455185a30e5e1d7c26f971b0a524502041c0830199039e4fc85e506c9020e09780e70dee179407e8083017e030c4f489d1028e149c167808f074a26ec1828309034e0a44621412f81ce03f40418a650dee17940ae808f0236226c58489e9028e034c6b8411b801e1eb439882cb05fa051a073c0fd017e2234073800b165e214c2f289d1059e4a02073c0fd017e020c4468b2f11162a8c58490f50bca046c007888d0186039a08dc00f0b46030c00d808f0e5e137c4d186b506ba1d7c3e985290b8d03f600580fd02361bda07ec00b023622345b78579010602fc097800b01fa046e2f289f681fb002c06186f701fa046c50c40fd87da03f208dc44f0a4e405a07ec00b112a)) (q (ReplayFast.packedGroup 6 0xf401c8289287206e416780c501663a440e540a987b244dc85b81e923d1029626b8ce280b3003400580590152013403480b1014a02ac07680448157010c003804f047a023430180aa8163001c02d808709b6012c11a40a98152525a055c1ed07820a8c1538c588153051c532800b001a0f6489b8923029602ac60a81590f2e31641b991f9007e54bc34782c30a9e42da02cc00d001219dc0068059001229949c6808982520a340ac89152251016600680090cee0034532814706421e5c0a580ab1d39003606a800c80ab04bc096400d801a044a01dc56d170629ec1488d85188500860128054801b00ec010800b00b20034044802500de051c02ac0551f1617d42b6865f2192055431d8add007e06d421c83d9069642da044c00b00b23e2c2b6800d07b20a24282818c8077002c02c800d0042051c013c5f507b215b489b83831dee499c0f78089029e4a9a010c00b001a008402c8027028e1eb47c5856d0076089c054805507b20bf48fc828880ab01542fa802502f2090c89b8383028902a62fa80570151009e006800b00b200840138146815315b437883d90d9e061c77040278cbe1eb42fa80270d7e09ac89b8b30804f197c2fa856d0b7a009c213836a804f05643d691af2302009c21e82a12a5d009e2fa856d1dee009c34d40598042016402d80470b2602a403d80f3005f010c02d804b0002004c451889b10da2c240178ce50956219a054c059009a04e40ad800d0016051c01dc0e70076009405440598042002c02c80bf2366525c9d681b9028e50e416780b11c7217644f4822d09ae24dc19740b1911a222c5978b09045e004c0b78230810304cc456407d8266228202cd3ad02b60034040800b0246016403e40a982a21eb406e814b071e0462040d49702b60034005803b028d01664498ad101024ce201dc7ad01ba039c0ac814b004a48c408c91750c5e07ac01d8004804f141456e4021801a002c02c816b00b6011c2c9813b004e02d4010804d00f6011429a80b100d100862fa865f05c2008417182e9053618ec0ab819b0009008632f8027057a17d42b680ef000a037c09580a901d204840849019004104ae15e8347069203a474440ef857a17d42b6843d05d604f41a38f8b01d210e401f40b5857a17d42b6805f033a0bb407782e10256066417480b4833b017c2fa865f02ae001417080df05d20a6c31d819b83be1aa42ad86aa81bf197c2b685f5000a009c15e813d015203a409080211eca1b0484682c8815317d42b6863b0aaa037c57081df0d8202a416041578bea15b421e82eb05c204f421c829a827b0af42b68347069203a405ad48f1099009e0cd815702a20bb418c80ef004e04f46cd81fd0169055e3d685f50cbe06740ab81ae83371eb42fa856d02b206740cd82e7071e0a6a0cdc0ef05da04acafb819b0d7e436c010419d8f5a17d432f819d035f18ec35386a9087e33fa0cec7ad05d20b7411f81c083170b8c85b405f85c60b1c85b405980be05ac02d80470092016403d804b0026060608b88a080b3017c0b580490086164c09d800d0016000402c808d009a112c02785dd035d05c6597886919a600bc26b832a82d7017ca4b4169872226ba0afc8d913a1020648d8081033901660c5860300b248c4174863b04a904ee33b805f28d904c605384ec80bb0b8c02e40c58bb602062ec896c80fb1bdc03ac08103721234207405f801a0b8c005805d858e063202cc1ed03161eb491883870c76055c11f8074801b035476c8a65010e164c02f851f00b6136c023800b00b217d42b68f8b001a01ec079805d02be19141c8813100d10036043805b001a0784026405f9db229942c9804700b6002c02c82c700be01ec33b82bd018a041c5ac405f8016299402c807d00be19da03ec2c700163e2c2b68289066a01f433b41318de20e2411987cb1ed104be0fa88190f9e14a4870412d84620d7426f8cd281630af4077971e80bf0b1c15e83570c760cd402f407d857a017a02cca650016011c02c808d0086021c2c9804d000249744568c7502d1018e025813b24b901660c08043010e164c02d85750cea0134086925d115a22ac63a8b2f056e077435a88650be65842028c1fd062a0a2c301805907060f649338089215601f42ca8051073a0a22005c00b003a018c36880b101aa018e00e800b00c6029400e8037008604bc00e80630766001c087c12d006d01de3ca821f06421b1c1bf866102e1018e0988041003a164c023803700b605ac079807700c6043a03bc05b0b2601ec0348107150a012c0998c35074a11f40264063803a016c023816b00f603cc33b800b00ee012c02680130a4e226c1d28b09060a4384322806282d7002c00e80370226043c33b80e7028d04ee5d78012826300740208037008604be2e7804e80ef04bc0894041803a016c01b804700ee010403d4119a3d205640a59231007e45cc971811881bb0c540ac814b051a2c9a03bc341003a164c005803700b6044c026804b10a621cc455807700ce0ef45b68c57044a19ec16382e30a5e1f3c3fc81d50fc619dc42882bd14ea088203bc01d006e012c03b800b0cea044c22e801d0a8e00dc02d88531156217440587f100960d0416382e301ba19dc15e812b0cbe04ec0468bfd0e42214442b82cb14ea228c660803507c600bc32b8d1f00d204c4b65413b80161eb400e80470226) (q (ReplayFast.packedGroup 6 0x4940dd8162801b001400680210456002c03b803d0dee38ac0d2403da62a010403b802f0a8e13144468b2f11162c244498ad116ca174c01e8cd700260fb402f81cd155d00f601e81c28083002c00281a3132a261c4cb898b0dee070c446889311162cbc5688b090366073454440218016001401081910236049453e889315a205f2010c00b0082008202fc5d300bd010600281cf003a002c62086f7111a2cbc0208cd709ae08b40a3405f810604c2020c00b000a310437b889315a2057c4ee402fa3de2994017401b800a002c0eb801a804f0014005899518fe070c4cb4005800a017c020801f004e044c0058041003e017c37880c104b200140ac80630cee02b412e8b512462499c1cb83cf07b215c47ac4063800a017c02080d1003d017e020801f000a0064002804f009a0304031803280ab006406b4027804e03da020c0050082015408580c080ab015497f80050032010202ac0050082001c005806700b60154026844f00be421442e80e5009d01560208007000a016c04384db00160134227838b22dd010606a8041000a164c0268055089e020417f405d80c20122020c005009a0304020805d02710106005815d008100a6296802880db146c0b84063800a013400580d700ce013c031848f0089018e02185d5009a164c32683d90392062a02fc0050ced015600583bc805f002c0338043010e016c02690d5009d0016029800514ca0c8c3919596801f002c4e44005817e46cc002801f00a6393c16b93e1255a014a002c147000a002c007802f132e26744c689650a4e17b48c1853e805f00bc0058a4d000a26047a6888d001e01e450d402f801e001402a802f00160474031402f801600140078a6502b200bc482888d11162cbc5849597015a0b2c83e80f4805f29940ac805300e6002c017959680ab003c5328159000a014c039800b142a272402f89b1023a015437b405f8de20a345a8825d015a48c42419267140a0ec45ae400fa3662994002800b001e29344c08f4d111a200490082c705c60382007c005001601b4044811d0dee2234449888b165e33cc5848aa3034e07d40078a6500a6017c039400f801e08943e9805112de17b405386b50c4e082c1f38e0b0cf1003e005890511162c240618aa303ea224c679888d165e08444fd8051092e003c0a4867881132994029807300be01de00585b480db002c002805314ca565c14686f102b22d4412e80ad057a48c4173926705c20742002c14723664eb4029807314ca0564002802d00ee01b4a4b805300e6299415181590186002c1ec81c5045a135c8f4835f056a185c182820b176217ac81c406380c6069a036c9bb0bd601b203bc05300e6299402f9496800b17e42b6800b0de20b5c0ba821d14f6489c766831106f20014103816706c101be37b8f8f111a222c5978b09154601440fa87d280db267c031c6f7014e222c02b8b091546053202ac88d11162cbc5848aa3045e030c02a4059857a15b419940579f1e034c0144053817e06e4029801f02b6015c00480cc80a70e140298059005a0854509844f02810166016805300de0c4c509800b00c60164297852d00da3b9a037c215014d01b60058627188206f44f84063a9c20c4a02cc2150a7d015e125802c807b222c584864d21c2049c4468b2f007a01444fd813f16d500f6326803d21c100c60e185d30c9a14fc0938a7d11162c244498ad10061014e305802c80a306cc0cf86b4807b049c40d830e80630734298402f83ca02b2016c00b004b3f544f940238016008a010c1971329006e08d81c30249002e005801f0042167c00d8025008e01ec02980b704e2197c04680b9008a489c1948676804b002c00d801f0042073c95580a28037006c010800b003e015c0d08025004f46fc1368046804b002c00f80210036015c3d6825902b2044c963814b004a036c06c80930cbe001401f843d03d63e042b5802d25d1006e010859f0016007c00d8a65032201ec0798053008e09bc138865b0cbe023405c80450096164c913830501aa04341d2401b8016007c532801914ca002c010801f003606840238275008a1bc4013867704ba498c32e926707623da2013ca650b26002c010801f003606840238275008a021c02d86f1006e028406a867704ba498c32e92670ae20ec42de85c900d90086005801f00420e140048027039e19da013c02700420e14005801f00ee02240d08e4f04d9009e005801f004200249b74021828e009c2c9804700b6008498a803100f603cc01e802f0092012c0c08e1a805f00bc02f403d804e00e602680430b26016c01b804f0b9e50140a9403180421eb4013800b003e044c06e8676804f46cc010800b1c9e073c71387ad03da002c00f83c105fa0564803843d152a15ac016937c8043002c00f8a65008e0084022827100f6021c021805b004e2cbc33b804b1b3e49d40634027809a021c30685928043299402680870086164c023805b0042018c03d40218042299402680870086164c02d800b003e013c01381a10bba00040184027810e11fc02480510ced0086532804d010e164c01b8201009d00360e791b28017003400580c30209002e005805b00b203cc0068385000e013422781011285002e02c8a650072051ca4b800d104e03f40058027015201bc0104039817e525c0a38a650016003402c83852b2e0d5435e86bf04d6) (ReplayFast.packedGroup 6 0x7ec01d84dd19aa007a01ec00f003a00340ae80b5023900c60078a65001a056c03780a70239003e0108041001e014c24189d30062269410d82670281003e018803d14ca01040ad806f014e29b40074053806200f4010804113aa269c4fd826709ba082a018c031292d00f630d8021003a2994020800d02b601bc4ef8a150172029c01e86f711162c2401889b12046293437680bb0ada0f64051403194ca056c03780a7015a015a00eca650a8e010400680bd004a014c00e80b90186274c01889fb12de280c482888d11262cbc6798353091a193c0f940c38042014c05e80250082137424192230415007602980bd004a010400e80ad14da082c26b822c803b01d402980bd004a01040068057003a29b426b8b2b08ee224c1c687f5158a321451c40bd801a310205cc00d0b69009630d800d00490076020800d14da007205bc0a5000602141ec82b9218d024603782bd058e1b3a002c091000902d60c78004816705cc002400380060012058c515000902b625c8004815708a400240a991c20012053c1830009029619280048147468c00240a18432001204ed38b000902662d58004812f09140024095a77a0012049d3410009022e8628004811352740024085a52e0012041d0b100090206851800480ff42cc00240798506001203bc097000901d604a800480e707dc002406f83f20012032c2d90009018e0b2800480a30a140024027853a0012006c00d02b62994a4b8013800a0d5435f87950e4607e404a90c524ee29fcaf5954d23a61dd45a5400d800a056c0fc800d002601040288027130206144fc86f700c6126450584b9136e286c7b68059148d018ea538051800a056c0fc800d00260144031807480a30034028806394ca525c02cc0050ada17d4b4f809521210146002802102b607e400680130082014453686f71126222c5688b0903b6149c8744051800a05dc006402194ca017ca4b4013800a0a740b284670025003605f8053008205fc02c8a6d0dee22345b7800d00420034029805902fe010453686f7111a2cbc111817f008229b437b888b15462c244468b2f16de030c0478d9f02060144274806313b626b40d5830903c60d74786881880c705fc0208a6d06c90036002804100a605fc02c8a6d0dee2234597800d0ea5017e00282e3058e431202cc053292e015e002828702b607e4784405394ca00140ad81f90306525a028c5791401004600282d90021011e4878004808300140ad9341292d00f64ef827d12f500ee109820f0bbe3a4a018c18904fa25ba016c005032a085c002818f032a21fc11481b107fe0e6c01f928d017a06fc04e4027930217c44fc4023800a1bc46364021866e39f200fc6f70b6a07ec53c9256803b2f34105401b81862eca00bc4e10015004e9478004801f00141ec90c509ae082a005c00b05a9003626b822280170814002c00b000a00342cf800f00b6011c03d80670036096400f80b7011a005c03f8c430b2603541828013006e0aec44d8b09077a344200dc00f00b600140424017801e19da009c00f001a17e433b803b028d003e1c280bf0186002c00982cf001e005c78385b500fa3882007c013059e003400281cf003a565c00786ed0e46006c2e483d904060294236401b803600b2007c02d002e003c00982cf13f226dc2f586d8802f00140e7800f0026030c00b80210bd6268c1848b588043005c00dc013000a073c2374017801e004c00583911361003ea4b800f002e00249d64017802e003c00281cf003a003400589bf003622342468137028e2b3c4fc401b8cda004a00bc01b001f00140e7801d001a003c2b6800b005a005c2e4811d071229ec214942d14ca157c08a401b8016008c526401780260b3c00281cf01861bdc0e5888b112a138458487c701f2015a007c017001e006c03b85ed25a20082007c00f057a07f400686f1000a073c00e90590711008600d801700ee17b400785c9000a073c00e800d12de00ec032400f8036003c2f589ba8037005c00281cf0dee22345978013277e01da00bc00d000a073c00e856d00160b1c00b811d0b920e2453d8429285a157c0b680c0802f003400281cf003a016400982cf00161bdc44693cd023d004e0029438801b014c021800b00ce009c1c2800d00a6002c02d800500f64bfc0bd838b0026005c450400d80360064006401b801a0024045800d0012271c01083850faa006a010c0230019006e0068005001226e2006c00d003601240068181001a016c002807b0086002c0338593009a19340238051004200be08b88ac804322fc11287d2803700342c9800b00ce010c326802f000a026498a804d0cee008400d88aa804f175402740218016438417f851b058e0b8c15e95670691006e002807b008e016c0058b2f0716004a006c00b000a003400d8111133a291c52689e5136e174c535401b800a00340bd802f0a8e009c00d8021008200f44e98483006100f6020800d000a05ec00d8027005e151c98a8169059e00140bd864d0ba648440e1803d0a7e072c44984e909d62b443ec85a0806300140bd89dd1342274c2e9806f00610106010800d000a05ec00d8027001629044ef8a0513622aec22f84be807b0b3c002817b0ba648440e5888d165e017c3138012801b002c002800d022226745238a4d13ca48444468b2f1eaa004a006c00b000a008400681910236)))) (q (q (ReplayFast.packedGroup 5 0x76006801d0042023405580ce80430094000800d00060e2c00c8069003607fc03d401d80020034012800300324bfc01b80d70c4a001c02e800d000600940ad806f006e189400c8069003601ec02186472cae023406080a7019d006600c8003000200340128043009e175400e801b00f6164c011804902b60e2c2058021011a0144031807f07be20941984021804a000400680030716008c02480430b26193498a804f0baa006c03d851310e621c45978b090041008e0128003001a010c027801b00f6008c04682a50099008e0128003001a0074021804f0cee07c40438051013a02541ec8077163500860128003001a006c021864d1a2206cc03d840b15110076000800d00a9006e00d801c8033003400c401d801a000c00e804f0086164c32680eb009900760068001004a000c021804f0baa164c3269315071607c4008806900623a1c42e8ad118ea2cbc45788752d5a187433c8abf1c42233c01e8034802300340088676802b0004012800d0715000e000800d00cd000600681ad001a000c00080c1009e005402c80448007000c0a340138de20af4048801d0ae20ce419a80f1013200fa001c00d004a000c003804b02b6004c004808709b608d2001c00d004201ec01b8593004e0234001805f02b6008c034804d1f32408a011c00d004a01d4052804f0596020c2f4850108ee012c1c68c548007003401280870006136c013808d006e013c11185e92311000e006802502b600840438027011a164c03d803700020b1c15e808f009e01342f4800300d231447f840038006008a013c00d004a0f64013805f014e022c025807309ae08d2013c025001a009c01085930002056c05b80811b26041c165810d07660e92010c00d012619da000c00d000201340648021004a0034003804909ba113c025807d19a60092010c147001a000401080130ced0086012800d0002012c003808709b608d400680190001006e023815a80030034012801b0002012498a804b00c10006006815b003600e42c980430042023400080e3009d006e006804d02720034012815b057a013401c859300860b1c010808d0082012c027880910ba2b44457801a808300340008592807b009427484eb0d6900e60068038807722b42568132806314648704025801a016a010c0630c0602cc185863b00ee022200fc06f01421404058400f80de003c050401d858e0af401180a90ae203c409a401789be005a00dc06d19c9002e081800a801b00340a3400f867202c2006c0bf008200340ad806f003a008400785c90062009401e801f0ada025c0d4888d165e006c66985ed1b9d007e01e80250062003c0108041001a) (ReplayFast.packedGroup 4 0x16000800d0016164c1de801103ce22ac6c9800501fe0122002c0190002003400a80030022164c1de800b03ce22bc679807b000a013c01681b680170004006815b00de0af403280111b26164c1de800b11362c2440b400b801a0094001800f00920d047108abf0366002a007c15b0126051a002c00d0002009400a80030022364c2c983bd006e001403d810703ce2ec473f88ad11560f8c42a8b2f1ffe0b440158831013e31442bf85e108c20e52002c00d009a04e40008003001a005433b82bd006e00446c98593001e2f3400240118032003400080150006004403d801b002602d40468593077a013c2f78cb10099006e00c801302b60af40c94013802a009400c800d0b26004403d801300360214182801d0092050c026401d80320034008807b0036056c05b8146803700340018037038e164a009c019001a00040018025002201ec01b815b0b260ef40098049009a035400d808d179a074c03580af02c2026c09382d10051006e0018019001a056c06a85930026012401b8085060a344c4568855184a013a008c015004a000c006815b0b26004400d80492392226c584825080370064378807916a20c54032809301f50066000800d004a0074024801925fe0e2c00d8061000d006e001800d0086191c00e80490032006c2c9802f03cd)) (q (ReplayFast.packedGroup 2 0x79a007c01311562cbc0074013800600342c982510009003e0128003000a0d047108017157d002e000800d002a000c01280050022364c2c983bd006e002c08381e7176200ec73f400b801a000401280150cee00dc0088d930b260ef40028071010e007c5e69189000200940068005068200dc66080171ffd) (q (ReplayFast.packedGroup 1 0x540ad8009019605740874005800e000e0068015004a00140088d9300ba0064000800d002a000c0088593077a002c027802d011a17bc007807b15de) (ReplayFast.packedGroup 0 0x6804f009a00cc00c80030002056c03785a680030004001800d000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477805 : (runProg 6 (evenMask 217) (s2477805,get4 s2477805 0) p2477805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h64 h100 h107 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477805 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1261 121),Z4116,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2684⟩,⟨⟨Z433,Z3837,Z433,Z433⟩,Z1395,(R u44 Z2225 44),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3979,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1532,Z2366,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z951,Z4047,Z951,Z951⟩,(R u65 Z1679 65),Z2568,Z3261⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3613,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),(R u53 Z2759 53)⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1417,(R u44 Z2241 44),Z2902⟩,⟨⟨(R u7 Z700 7),(R Z3995 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1567,Z2388,(R u121 Z3143 121)⟩,⟨⟨Z992,Z4064,Z992,Z992⟩,(R Z1742 u100 100),(R Z2615 u49 49),Z3304⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3708,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1356,Z4154,Z1356,Z1356⟩,(R Z2059 u100 100),(R Z2804 u117 117)⟩,⟨⟨(R u44 Z531 44),(R Z3912 u29 29),(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1476 u85 85),Z2312,(R u121 Z2938 121)⟩,⟨⟨Z745,Z4013,Z745,Z745⟩,Z1587,(R Z2430 u107 107),Z3199⟩,⟨⟨(R Z1105 u85 85),(R Z4081 u29 29),(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u44 Z1814 44),Z2643,Z3333⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3789,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1379,Z2122,Z2840⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1512,Z2339,(R u57 Z3013 57)⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,Z1627,(R Z2482 u108 108),Z3241⟩,⟨⟨Z1194,Z4099,Z1194,Z1194⟩,(R u6 Z1912 6),Z2659,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4121,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,(R u7 Z1965 7),(R Z2694 u100 100)⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1405,(R u44 Z2229 44),Z2888⟩,⟨⟨(R u70 Z667 70),Z3983,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1541,Z2371,(R Z3103 u108 108)⟩,⟨⟨(R (R Z975 u18 18) u19 19),(R Z4051 u100 100),(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u65 Z1685 65),Z2574,Z3292⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3617,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1321 u122 122),Z4139,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z3881,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1421,Z2277,Z2907⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,Z2396,Z3158⟩,⟨⟨Z998,Z4068,Z998,Z998⟩,Z1746,(R (R Z2620 u19 19) u49 49),Z3308⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3737,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1367,Z4162,Z1367,Z1367⟩,Z2064,(R u53 Z2808 53)⟩,⟨⟨Z556,(R Z3920 u107 107),Z556,Z556⟩,(R Z1480 u85 85),Z2320,(R u121 Z2942 121)⟩,⟨⟨Z761,Z4017,Z761,Z761⟩,(R Z1612 u64 64),(R u44 Z2436 44),(R Z3206 u122 122)⟩,⟨⟨(R u71 Z1153 71),(R Z4086 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1860 53),Z2647,Z3341⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3803,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1383,Z2148,(R Z2853 u117 117)⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,Z1517,Z2346,(R u121 Z3027 121)⟩,⟨⟨(R Z892 u81 81),(R Z4034 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1632,(R Z2486 u108 108),Z3245⟩,⟨⟨Z1202,(R (R Z4103 u100 100) u107 107),Z1202,Z1202⟩,(R u6 Z1923 6),Z2663,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3579,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1295 u18 18) u58 58),(R Z4125 u107 107),(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,(R u7 Z1974 7),(R Z2699 u100 100)⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,Z1409,(R u44 Z2233 44),Z2892⟩,⟨⟨(R u70 Z674 70),(R Z3987 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1558 u23 23) u29 29),Z2377,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z979,Z4055,Z979,Z979⟩,Z1707,Z2583,Z3296⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1345 u25 25),Z4144,(R Z1345 u25 25),(R Z1345 u25 25)⟩,Z2017,Z2793⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,Z1426,Z2297,Z2911⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1578,Z2404,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z1002,Z4073,Z1002,Z1002⟩,Z1784,Z2626,Z3312⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3775,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1371,Z4166,Z1371,Z1371⟩,(R u121 Z2096 121),Z2814⟩,⟨⟨Z574,Z3928,Z574,Z574⟩,Z1497,Z2326,Z2999⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1619,Z2464,Z3211⟩,⟨⟨Z1163,(R Z4090 u100 100),Z1163,Z1163⟩,Z1880,Z2651,Z3373⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3826,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1387,(R (R Z2166 u108 108) u122 122),Z2857⟩,⟨⟨Z625,Z3962,Z625,Z625⟩,Z1522,Z2357,(R u121 Z3040 121)⟩,⟨⟨Z929,(R Z4038 u107 107),Z929,Z929⟩,Z1636,(R u121 Z2528 121),Z3252⟩,⟨⟨Z1212,(R Z4107 u100 100),Z1212,Z1212⟩,(R u70 Z1938 70),Z2667,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1303,(R Z4130 u107 107),Z1303,Z1303⟩,(R u71 Z1988 71),(R u53 Z2754 53)⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,Z1413,(R u44 Z2237 44),Z2898⟩,⟨⟨Z682,(R Z3991 u100 100),Z682,Z682⟩,Z1563,Z2381,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z984,Z4060,Z984,Z984⟩,Z1725,(R Z2591 u122 122),Z3300⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1350,Z4149,Z1350,Z1350⟩,Z2033,(R Z2800 u117 117)⟩,⟨⟨(R Z526 u107 107),Z3904,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1458,Z2305,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1583,Z2416,Z3187⟩,⟨⟨(R u70 Z1099 70),(R Z4077 u29 29),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,Z2633,Z3316⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,(R u121 Z2109 121),Z2823⟩,⟨⟨(R Z578 u108 108),Z3938,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1508,Z2330,(R u57 Z3003 57)⟩,⟨⟨Z784,Z4025,Z784,Z784⟩,Z1623,Z2471,(R Z3234 u64 64)⟩,⟨⟨(R (R Z1187 u22 22) u23 23),Z4094,(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,(R (R Z1902 u69 69) u117 117),Z2655,Z3382⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3830,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1391,(R u44 Z2177 44),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3972,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1528,Z2361,Z3083⟩,⟨⟨(R Z945 u81 81),Z4042,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u65 Z1670 65),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3257⟩,⟨⟨(R u121 Z1249 121),(R Z4112 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),Z2677,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1263 u81 81),Z4117,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1952,Z2686⟩,⟨⟨Z437,Z3839,Z437,Z437⟩,Z1402,(R u44 Z2226 44),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3980,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1533,Z2367,(R Z3100 u122 122)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4048,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,(R u65 Z1681 65),Z2570,Z3262⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3614,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1318 u122 122),Z4136,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),(R u53 Z2761 53)⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,Z1418,(R u44 Z2242 44),Z2903⟩,⟨⟨(R u7 Z703 7),(R Z3996 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1569,Z2390,(R u121 Z3144 121)⟩,⟨⟨Z993,(R Z4065 u100 100),Z993,Z993⟩,(R Z1743 u100 100),(R (R Z2616 u19 19) u49 49),Z3305⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3713,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1357,Z4155,Z1357,Z1357⟩,(R Z2060 u100 100),Z2805⟩,⟨⟨(R u44 Z540 44),Z3914,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1477,Z2313,(R u121 Z2939 121)⟩,⟨⟨Z751,Z4014,Z751,Z751⟩,Z1589,(R Z2433 u107 107),Z3200⟩,⟨⟨(R u71 Z1142 71),(R Z4082 u29 29),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1817 44),Z2644,Z3335⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3792,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1380,Z2126,Z2841⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,Z1513,Z2341,(R u57 Z3014 57)⟩,⟨⟨Z884,Z4031,Z884,Z884⟩,Z1628,(R Z2483 u108 108),Z3242⟩,⟨⟨Z1196,Z4100,Z1196,Z1196⟩,(R u6 Z1914 6),Z2660,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3574,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4122,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1967 7),(R Z2696 u100 100)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1406,(R u44 Z2230 44),Z2889⟩,⟨⟨(R u70 Z668 70),Z3984,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1544,Z2372,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z976 u19 19),Z4052,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1687,Z2577,Z3293⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3619,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,(R u71 Z2004 71),Z2790⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,Z1422,Z2278,Z2908⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,Z2398,Z3168⟩,⟨⟨Z999,Z4069,Z999,Z999⟩,Z1754,Z2621,Z3309⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3746,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1368,Z4163,Z1368,Z1368⟩,(R u57 Z2067 57),(R u53 Z2809 53)⟩,⟨⟨Z558,Z3922,Z558,Z558⟩,Z1481,Z2323,(R u121 Z2943 121)⟩,⟨⟨Z769,(R Z4018 u29 29),Z769,Z769⟩,(R Z1613 u64 64),Z2437,(R Z3207 u122 122)⟩,⟨⟨(R u71 Z1155 71),(R Z4087 u29 29),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1866 53),Z2648,Z3351⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3805,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1384,Z2161,(R Z2854 u117 117)⟩,⟨⟨Z618,(R Z3956 u100 100),Z618,Z618⟩,Z1518,Z2348,(R u121 Z3029 121)⟩,⟨⟨(R Z894 u81 81),Z4035,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1633,(R Z2487 u108 108),Z3246⟩,⟨⟨Z1204,(R Z4104 u100 100),Z1204,Z1204⟩,(R u6 Z1924 6),Z2664,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3598,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1297,(R Z4126 u107 107),Z1297,Z1297⟩,(R u7 Z1976 7),(R u53 Z2703 53)⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,Z1410,(R u44 Z2234 44),Z2895⟩,⟨⟨(R u70 Z676 70),(R Z3988 u29 29),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1560 u23 23) u29 29),Z2378,(R u57 Z3111 57)⟩,⟨⟨Z980,Z4056,Z980,Z980⟩,Z1710,Z2586,Z3297⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3642,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1346 u19 19) u25 25),Z4145,(R (R Z1346 u19 19) u25 25),(R (R Z1346 u19 19) u25 25)⟩,Z2019,Z2794⟩,⟨⟨(R Z522 u107 107),Z3898,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1427,Z2299,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1579,Z2410,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z1003,Z4074,Z1003,Z1003⟩,(R (R Z1794 u100 100) u107 107),Z2627,Z3313⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3776,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1372,Z4167,Z1372,Z1372⟩,(R u121 Z2098 121),(R u53 Z2817 53)⟩,⟨⟨(R Z575 u108 108),Z3932,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1500,Z2327,(R u57 Z3000 57)⟩,⟨⟨Z777,(R Z4022 u107 107),Z777,Z777⟩,Z1620,Z2465,Z3231⟩,⟨⟨Z1181,Z4091,Z1181,Z1181⟩,Z1883,Z2652,Z3376⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3827,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1388,(R (R Z2167 u108 108) u122 122),(R Z2858 u117 117)⟩,⟨⟨(R Z627 u69 69),Z3964,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1523,Z2358,(R Z3050 u107 107)⟩,⟨⟨Z931,Z4039,Z931,Z931⟩,Z1637,(R (R Z2537 u81 81) u117 117),Z3254⟩,⟨⟨Z1213,(R Z4109 u100 100),Z1213,Z1213⟩,(R u70 Z1940 70),Z2673,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3608,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1306,(R Z4131 u107 107),Z1306,Z1306⟩,(R u71 Z1991 71),(R u53 Z2755 53)⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,Z1414,(R u44 Z2238 44),Z2899⟩,⟨⟨Z686,(R Z3992 u100 100),Z686,Z686⟩,Z1564,Z2382,(R u121 Z3132 121)⟩,⟨⟨Z986,Z4061,Z986,Z986⟩,Z1727,(R Z2592 u122 122),Z3301⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3670,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1353,Z4150,Z1353,Z1353⟩,Z2039,(R Z2801 u117 117)⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,Z1460,Z2306,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1584,Z2418,Z3192⟩,⟨⟨(R u70 Z1100 70),(R (R Z4078 u29 29) u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1803,Z2639,Z3320⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1376,(R Z2112 u107 107),Z2837⟩,⟨⟨(R Z579 u108 108),Z3941,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1509,Z2332,(R u57 Z3010 57)⟩,⟨⟨Z786,Z4026,Z786,Z786⟩,Z1624,Z2475,(R Z3236 u64 64)⟩,⟨⟨Z1190,Z4095,Z1190,Z1190⟩,(R (R Z1903 u69 69) u117 117),Z2656,Z3384⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3832,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1392,Z2181,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3974,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1529,Z2362,Z3085⟩,⟨⟨(R Z947 u81 81),Z4044,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u65 Z1673 65),(R (R Z2564 u18 18) u49 49),Z3258⟩,⟨⟨(R u121 Z1252 121),(R Z4113 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),Z2678,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z1958,Z2688⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3840,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1403,(R u44 Z2227 44),Z2886⟩,⟨⟨(R u70 Z661 70),Z3981,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2368,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R (R Z973 u18 18) u19 19),(R Z4049 u29 29),(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R u65 Z1682 65),Z2571,Z3263⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3615,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1319 u122 122),Z4137,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),Z2764⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1419,(R u44 Z2243 44),Z2904⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1570,Z2392,(R u121 Z3150 121)⟩,⟨⟨Z995,Z4066,Z995,Z995⟩,Z1744,(R (R Z2618 u19 19) u49 49),Z3306⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3733,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1359,Z4156,Z1359,Z1359⟩,(R Z2062 u100 100),Z2806⟩,⟨⟨Z548,(R Z3916 u100 100),Z548,Z548⟩,(R Z1478 u85 85),Z2315,(R u121 Z2940 121)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,(R Z1609 u64 64),(R Z2434 u107 107),Z3204⟩,⟨⟨(R u71 Z1144 71),(R Z4083 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,Z2645,Z3337⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3794,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1381,(R u44 Z2128 44),Z2849⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1514,Z2343,(R u57 Z3015 57)⟩,⟨⟨Z886,Z4032,Z886,Z886⟩,Z1629,(R Z2484 u108 108),Z3243⟩,⟨⟨Z1198,Z4101,Z1198,Z1198⟩,(R u6 Z1918 6),Z2661,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3575,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R Z4123 u107 107),(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R u7 Z1968 7),(R Z2697 u100 100)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,Z1407,(R u44 Z2231 44),Z2890⟩,⟨⟨(R u70 Z670 70),Z3985,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,Z2374,Z3105⟩,⟨⟨(R Z977 u18 18),(R Z4053 u107 107),(R Z977 u18 18),(R Z977 u18 18)⟩,Z1693,Z2579,Z3294⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3620,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1328,Z4141,Z1328,Z1328⟩,Z2005,Z2791⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,Z1423,Z2281,Z2909⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,Z2399,Z3178⟩,⟨⟨Z1000,Z4070,Z1000,Z1000⟩,Z1763,Z2624,Z3310⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3756,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1369,Z4164,Z1369,Z1369⟩,(R u57 Z2070 57),Z2811⟩,⟨⟨Z564,Z3924,Z564,Z564⟩,Z1493,Z2324,(R u121 Z2944 121)⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1617,(R u44 Z2446 44),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z1156 71),(R Z4088 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1874 u5 5) u33 33),Z2649,Z3352⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1385,(R (R Z2164 u108 108) u122 122),(R Z2855 u117 117)⟩,⟨⟨Z619,Z3958,Z619,Z619⟩,Z1519,Z2351,(R u121 Z3036 121)⟩,⟨⟨(R Z895 u81 81),(R Z4036 u100 100),(R Z895 u81 81),(R Z895 u81 81)⟩,Z1634,(R u121 Z2516 121),Z3247⟩,⟨⟨Z1207,(R Z4105 u100 100),Z1207,Z1207⟩,(R u6 Z1925 6),Z2665,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1298,(R Z4128 u107 107),Z1298,Z1298⟩,(R u7 Z1977 7),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,Z1411,(R u44 Z2235 44),Z2896⟩,⟨⟨(R u70 Z677 70),Z3989,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1561,Z2379,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z981,Z4057,Z981,Z981⟩,(R (R Z1715 u2 2) u33 33),(R Z2588 u122 122),Z3298⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3651,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1347 u19 19),Z4146,(R Z1347 u19 19),(R Z1347 u19 19)⟩,Z2023,Z2796⟩,⟨⟨(R Z524 u107 107),Z3901,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1455,Z2303,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z727 71),Z4007,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1581,Z2411,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1796 u100 100) u107 107),Z2629,Z3314⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3778,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1373,(R u121 Z2100 121),(R u53 Z2818 53)⟩,⟨⟨(R Z576 u108 108),Z3934,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1502 u22 22) u29 29),Z2328,(R u57 Z3001 57)⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,Z1621,Z2469,(R Z3232 u64 64)⟩,⟨⟨(R (R Z1184 u22 22) u23 23),(R Z4092 u107 107),(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,Z1889,Z2653,Z3378⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3828,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,(R Z2168 u122 122),Z2859⟩,⟨⟨(R Z628 u69 69),Z3966,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1525,Z2359,Z3052⟩,⟨⟨Z933,Z4040,Z933,Z933⟩,Z1638,Z2541,Z3255⟩,⟨⟨Z1214,(R Z4110 u100 100),Z1214,Z1214⟩,(R u70 Z1941 70),Z2674,Z3512⟩⟩⟩,⟨⟨⟨⟨Z161,Z3610,Z161,Z161⟩,⟨Z1307,Z4132,Z1307,Z1307⟩,(R u71 Z1993 71),(R u53 Z2756 53)⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,Z1415,(R u44 Z2239 44),Z2900⟩,⟨⟨(R u7 Z694 7),Z3993,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1565,Z2383,(R u121 Z3137 121)⟩,⟨⟨Z988,Z4062,Z988,Z988⟩,Z1736,(R Z2593 u122 122),Z3302⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1354,Z4151,Z1354,Z1354⟩,Z2045,(R Z2802 u117 117)⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,Z1466,Z2309,(R u121 Z2936 121)⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,Z1585,Z2422,Z3193⟩,⟨⟨(R u70 Z1102 70),(R Z4079 u29 29),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1804 44),Z2641,Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3786,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1377,Z2117,Z2838⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,Z1510,Z2335,(R u57 Z3011 57)⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,Z1625,Z2476,Z3237⟩,⟨⟨Z1191,Z4096,Z1191,Z1191⟩,(R (R Z1904 u69 69) u117 117),Z2657,Z3385⟩⟩,⟨⟨⟨Z417,Z3833,Z417,Z417⟩,Z1393,Z2183,Z2882⟩,⟨⟨(R u6 Z648 6),Z3976,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1530,Z2363,Z3087⟩,⟨⟨(R Z948 u81 81),Z4045,(R Z948 u81 81),(R Z948 u81 81)⟩,(R u65 Z1675 65),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3259⟩,⟨⟨(R u121 Z1255 121),Z4114,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1949 70),Z2680,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1290 u18 18) u25 25),Z4120,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u7 Z1962 7),Z2691⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,Z1404,(R u44 Z2228 44),Z2887⟩,⟨⟨(R u70 Z664 70),Z3982,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1540,Z2369,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4050,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,(R u65 Z1684 65),Z2573,Z3291⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3616,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1320 u122 122),Z4138,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),Z2767⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,Z1420,Z2276,Z2906⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1571,Z2394,(R Z3155 u117 117)⟩,⟨⟨Z996,(R Z4067 u107 107),Z996,Z996⟩,(R Z1745 u100 100),(R Z2619 u19 19),Z3307⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3735,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨Z1365,Z4157,Z1365,Z1365⟩,(R Z2063 u100 100),(R u53 Z2807 53)⟩,⟨⟨Z554,Z3918,Z554,Z554⟩,(R Z1479 u85 85),Z2317,(R u121 Z2941 121)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,(R Z1610 u64 64),Z2435,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z1146 71),(R Z4084 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2646,Z3339⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3801,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1382,(R Z2142 u58 58),Z2850⟩,⟨⟨Z613,(R Z3952 u29 29),Z613,Z613⟩,Z1516,Z2345,(R u121 Z3026 121)⟩,⟨⟨Z889,Z4033,Z889,Z889⟩,Z1630,Z2485,Z3244⟩,⟨⟨Z1200,(R Z4102 u100 100),Z1200,Z1200⟩,(R u6 Z1920 6),Z2662,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3577,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R Z4124 u107 107),(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R (R Z1294 u18 18) u25 25) u58 58)⟩,(R u7 Z1971 7),(R Z2698 u100 100)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,Z1408,(R u44 Z2232 44),Z2891⟩,⟨⟨(R u70 Z673 70),Z3986,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1555 u23 23) u29 29),Z2376,(R u57 Z3106 57)⟩,⟨⟨Z978,Z4054,Z978,Z978⟩,Z1705,Z2580,Z3295⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3632,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1344 u19 19) u25 25),Z4143,(R (R Z1344 u19 19) u25 25),(R (R Z1344 u19 19) u25 25)⟩,Z2011,Z2792⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,Z1425,Z2287,Z2910⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2401,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z1001,Z4071,Z1001,Z1001⟩,(R (R Z1768 u3 3) u33 33),Z2625,Z3311⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3757,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1370,Z4165,Z1370,Z1370⟩,(R u57 Z2076 57),Z2812⟩,⟨⟨Z565,Z3926,Z565,Z565⟩,Z1494,Z2325,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z772,(R Z4020 u100 100),Z772,Z772⟩,Z1618,Z2463,(R Z3210 u122 122)⟩,⟨⟨(R Z1158 u85 85),(R Z4089 u29 29),(R Z1158 u85 85),(R Z1158 u85 85)⟩,Z1879,Z2650,Z3372⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1386,(R Z2165 u108 108),(R Z2856 u117 117)⟩,⟨⟨Z622,(R Z3960 u107 107),Z622,Z622⟩,Z1520,Z2356,(R u121 Z3038 121)⟩,⟨⟨(R Z896 u81 81),Z4037,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1635,(R u121 Z2522 121),Z3251⟩,⟨⟨Z1210,(R Z4106 u100 100),Z1210,Z1210⟩,(R u70 Z1935 70),Z2666,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3603,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1301,(R Z4129 u107 107),Z1301,Z1301⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,Z1412,(R u44 Z2236 44),Z2897⟩,⟨⟨(R u70 Z679 70),Z3990,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1562,Z2380,(R u57 Z3117 57)⟩,⟨⟨Z982,Z4059,Z982,Z982⟩,Z1724,(R Z2589 u122 122),Z3299⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3654,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1348 u19 19) u25 25),Z4147,(R (R Z1348 u19 19) u25 25),(R (R Z1348 u19 19) u25 25)⟩,Z2028,Z2797⟩,⟨⟨(R Z525 u107 107),Z3902,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1457,Z2304,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z729 71),Z4008,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1582,Z2412,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z1097 70),Z4076,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1797 u100 100) u107 107),Z2630,Z3315⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3780,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1374,(R u121 Z2107 121),(R u53 Z2820 53)⟩,⟨⟨(R Z577 u108 108),Z3936,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1505 u22 22) u29 29),Z2329,(R u57 Z3002 57)⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1622,Z2470,(R Z3233 u64 64)⟩,⟨⟨(R (R Z1186 u22 22) u23 23),Z4093,(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,(R (R Z1901 u69 69) u117 117),Z2654,Z3380⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3829,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1390,(R (R Z2169 u108 108) u122 122),Z2863⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1526,Z2360,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z942,Z4041,Z942,Z942⟩,Z1639,(R (R Z2562 u49 49) u58 58),Z3256⟩,⟨⟨(R u121 Z1246 121),(R Z4111 u100 100),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1944 70),Z2675,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3611,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,(R u71 Z1994 71),(R u53 Z2758 53)⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,Z1416,(R u44 Z2240 44),Z2901⟩,⟨⟨(R u7 Z695 7),Z3994,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1566,Z2385,(R u121 Z3138 121)⟩,⟨⟨Z990,(R Z4063 u29 29),Z990,Z990⟩,(R Z1741 u100 100),Z2594,Z3303⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1355,Z4152,Z1355,Z1355⟩,Z2051,(R Z2803 u117 117)⟩,⟨⟨Z529,Z3910,Z529,Z529⟩,(R Z1475 u85 85),Z2311,(R u121 Z2937 121)⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1586,Z2424,Z3198⟩,⟨⟨(R u70 Z1103 70),(R (R Z4080 u29 29) u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1810 44),Z2642,Z3331⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3787,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1378,(R u44 Z2121 44),Z2839⟩,⟨⟨Z607,Z3944,Z607,Z607⟩,Z1511,Z2337,(R u57 Z3012 57)⟩,⟨⟨Z789,Z4029,Z789,Z789⟩,Z1626,Z2477,Z3240⟩,⟨⟨Z1193,Z4098,Z1193,Z1193⟩,Z1905,Z2658,Z3386⟩⟩,⟨⟨⟨Z421,Z3835,Z421,Z421⟩,Z1394,(R u44 Z2224 44),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3978,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1531,Z2365,Z3096⟩,⟨⟨(R Z950 u81 81),Z4046,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u65 Z1676 65),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3260⟩,⟨⟨(R u121 Z1258 121),Z4115,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1950 70),Z2682,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477805 ok2477805)
