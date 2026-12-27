import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 130857723322570) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 12885426181) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 1744981)) (node (node (lf 1695919) (lf 8855513644349823500462) (lf 1695919) (lf 1695919)) (node (lf 101716705222823) (lf 12886089792) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728441) (lf 1008925627905638552)) (node (node (lf 118209782210711) (lf 140203773386943) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 12080611380) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558581) (lf 139652339056726) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 1062977070777794724))) (node (node (node (lf 172037) (lf 68727060930605) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 14295802005)) (node (node (lf 10134659219) (lf 141303419363537) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 15704662122) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40686628405315) (lf 1810525)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (lf 48933703852103) (lf 9371954918371161194702)) (node (node (lf 4228112407) (lf 3162439) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 131956697071716) (lf 3825541145) (lf 3825541145)) (lf 15906513101) (lf 1071984270166769830))) (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117051) (lf 122060220711062)) (node (node (lf 86321931657363) (lf 9445818464107209818288) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 105181121531399715726917660)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 123710025212121)) (node (node (lf 53328528793625) (lf 3277151) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 16040730831) (lf 62129454227529))) (node (node (node (lf 1417349) (lf 132507192090855) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 15704580202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 5973385241)) (node (node (lf 47832447000599) (lf 745531) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3195163) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 123708011454617) (lf 1105925) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 101553310987325458780586000) (lf 128108474212521)))) (node (node (node (node (lf 1204357) (lf 130857655943338) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 50583441154068)) (node (node (lf 270353) (lf 62129856946257) (lf 270353) (lf 270353)) (node (lf 128104447402121) (lf 14228267092) (lf 128104447402121) (lf 128104447402121)) (lf 141300197695665) (lf 1794139)) (node (node (lf 7896026205551489900678) (lf 1153061708313116862) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558553) (lf 128657491050586) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 61029808136231))) (node (node (node (lf 1220741) (lf 110016824881924623630434348) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1015813) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 51682952798278)) (node (node (lf 1220629) (lf 132507057856721) (lf 1220629) (lf 1220629)) (node (lf 58826892337187) (lf 17046683665) (lf 58826892337187) (lf 58826892337187)) (lf 111063963566275) (lf 53332555816989)) (node (node (lf 88520954929289) (lf 3260675) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 123157785346106) (lf 97318524526761) (lf 97318524526761)) (lf 3837319124235667931144) (lf 9371954918370892693662)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 131956831289446) (lf 106115288719529) (lf 106115288719529)) (lf 8707854109071898132676) (lf 1908841))) (node (node (node (lf 79791760605864921497911300) (lf 62129856897103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 5973401685)) (node (node (lf 117108525670547) (lf 1876149) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 139648178307096) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 123709890977949)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 12885917760) (lf 33538661720085) (lf 33538661720085)) (lf 128106595131529) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3195245) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205571098) (lf 14966972615) (lf 57731139051561))) (node (node (node (lf 1679533) (lf 140203907735783) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 17046683655) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533936) (lf 5973286937)) (node (node (lf 47832447049751) (lf 8389369917) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3244321) (lf 120409073868947) (lf 120409073868947)) (node (lf 30790016876566) (lf 126458065109076) (lf 30790016876566) (lf 30790016876566)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 8265006124671624741008) (lf 1089553) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860085) (lf 123709085573321) (lf 1049465172316979368)))) (node (node (node (node (lf 1335431) (lf 62129722712141) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864795044787683484) (lf 121510599237829)) (node (node (lf 1319057) (lf 508967238281003056) (lf 1319057) (lf 1319057)) (node (lf 128104447385737) (lf 14630920282) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545776) (lf 122610379350171)) (node (node (lf 13745439023113) (lf 141304358904001) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 140202833862815)) (node (node (lf 14832345237) (lf 3244351) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 125359358771296) (lf 35737953542185) (lf 35737953542185)) (lf 7315497029) (lf 495453140528185382))) (node (node (node (lf 73735) (lf 130307900350669) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 122610110881943)) (node (node (lf 46731190509587) (lf 132507057660081) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361732267) (lf 100065759117336) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 53332555767885)) (node (node (lf 119307280507017) (lf 3211529) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 53332689952801)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 15704490090) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 57731273498665))) (node (node (node (lf 7379454313395251101828) (lf 69826438324327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 53332287348761)) (node (node (lf 6641530511650192507012) (lf 1024107) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315267629) (lf 105564391079976) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 10404224882845128286226) (lf 3178773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 32988905898004) (lf 119860189937736) (lf 32988905898004) (lf 32988905898004)) (lf 8560262142083443769540) (lf 141302345474257)) (node (node (lf 88521357631641) (lf 3211631) (lf 88521357631641) (lf 88521357631641)) (lf 105015911211163) (lf 1712209) (lf 132506789404901))) (node (node (node (lf 1302673) (lf 140203907735727) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 11275477032) (lf 26940786647049) (lf 26940786647049)) (lf 292766964886405152) (lf 123709622509769)) (node (node (lf 100615582834835) (lf 8523735135) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 52232909938767)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 139652204838996) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 486445941139210276)) (node (node (lf 23092294615075) (lf 11274616837) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311917) (lf 132505178579145) (lf 7449976939)))) (node (node (node (node (lf 1597603) (lf 68727060930661) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 14564368533)) (node (node (lf 1543675923) (lf 132507192107217) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 122060556427418)) (node (node (lf 3246879176145877778452) (lf 141304291786944) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62125695688745) (lf 131953610063926) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 140202699612367)) (node (node (lf 2214846487) (lf 3178821) (lf 2214846487) (lf 2214846487)) (node (lf 3825639449) (lf 15033401440) (lf 3825639449) (lf 3825639449)) (lf 14832738507) (lf 128108608413863))) (node (node (node (lf 1122439) (lf 1080994218402152652) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 11275395112) (lf 56628003282983) (lf 56628003282983)) (lf 96114251522628260181950494) (lf 999917878962077846)) (node (node (lf 46732801155093) (lf 141303419117745) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 3178765) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614601) (lf 436900847076180000)) (node (node (lf 14966841503) (lf 3277149) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495992472) (lf 17046683772) (lf 864792845495992472) (lf 864792845495992472)) (lf 4058707078566841499718) (lf 7047274569))) (node (node (node (lf 1286289) (lf 69826438291503) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 15301927012) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 53332287332425)) (node (node (lf 30238247673875) (lf 1040475) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 995415378645057692)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058213) (lf 128656283091016) (lf 12685058213) (lf 12685058213)) (lf 8560262142083443769480) (lf 141302345441441)) (node (node (lf 123708011454623) (lf 3252619) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 53331750395977) (lf 132506789404841))) (node (node (node (lf 1433735) (lf 140203773485263) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750308872) (lf 12215001142) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 123709622493337)) (node (node (lf 118209782161559) (lf 69826371108926) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 125356405981236) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 6241394717) (lf 3211559) (lf 6241394717) (lf 6241394717)) (node (lf 101167352037526) (lf 126458199326806) (lf 101167352037526) (lf 101167352037526)) (lf 129207314768067) (lf 15638241445)) (node (node (lf 93469629776035) (lf 12214255621) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 8855378520966094717072) (lf 131407546245323))))) (node (node (node (node (node (lf 548883) (lf 130857723322538) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 12885991488) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 48933972254741)) (node (node (lf 927837191354318982) (lf 9372026984762365821102) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824393) (lf 13422362641) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 977398781112287384)) (node (node (lf 6715326495144419672198) (lf 140754603065566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 123159932829786) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 1892455))) (node (node (node (lf 303109) (lf 68726792429645) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 990910679573102740)) (node (node (lf 10403094675) (lf 141303419363505) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 16107315312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 8265145767599913156766)) (node (node (lf 6375596055) (lf 3211591) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 15301836900) (lf 106115288719541) (lf 106115288719541)) (lf 14832738501) (lf 127558852591782))) (node (node (node (lf 40134926082057) (lf 62129856929895) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 1777753)) (node (node (lf 99516071190675) (lf 9445818464106941382832) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 126456722931776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (lf 4228358203) (lf 13893198023) (lf 62129454227497))) (node (node (node (lf 1679493) (lf 140203907735787) (lf 1679493) (lf 1679493)) (node (lf 8486322024707362447494) (lf 16107233392) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 6510288969)) (node (node (lf 30238650327059) (lf 13946306041454304903226) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685025453) (lf 131952670539816) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 119860995244116) (lf 34638307581975) (lf 34638307581975)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 7084274890716363292816) (lf 1089543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311931) (lf 101553901283135817486237712) (lf 132506789159081)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 48384216432660)) (node (node (lf 401425) (lf 62129856946225) (lf 401425) (lf 401425)) (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 141300197695649) (lf 6376104027)) (node (node (lf 7896026205551422750854) (lf 1153061708313116862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 12684894365) (lf 3326257) (lf 12684894365) (lf 12684894365)) (node (lf 4362543159) (lf 131956025983066) (lf 4362543159) (lf 4362543159)) (lf 6241787981) (lf 60480119693382))) (node (node (node (lf 1351813) (lf 132507057873125) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1089660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956063) (lf 51682952798230)) (node (node (lf 29138736029715) (lf 132507057856689) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 17046839422) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 51133398294605)) (node (node (lf 101715631349911) (lf 3326211) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159971336) (lf 1843297)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 15436054630) (lf 106115288719513) (lf 106115288719513)) (lf 1695823) (lf 62129454243941))) (node (node (node (lf 110512261243017) (lf 62129856897071) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 14228185172) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 48934106603545)) (node (node (lf 99516339658901) (lf 1745077) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 121510733455565)) (node (node (lf 32437539397651) (lf 3260687) (lf 32437539397651) (lf 32437539397651)) (node (lf 32989107363876) (lf 139650862661696) (lf 32989107363876) (lf 32989107363876)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3309933) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559979) (lf 16040714439) (lf 7584161865))) (node (node (node (lf 918828892453732484) (lf 132507192058063) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 22542605918217) (lf 17046757502) (lf 22542605918217) (lf 22542605918217)) (lf 292768064666533920) (lf 123709622509781)) (node (node (lf 84022336846697872777953286) (lf 68726792364093) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 279253966913847318) (lf 128657088397396) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206509478091) (lf 59380608049220)) (node (node (lf 8265006124671490523280) (lf 1187973) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738221977645) (lf 132505178595529) (lf 1080992019110232232)))) (node (node (node (node (lf 1597575) (lf 68726792478821) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864795044787617948) (lf 14832836821)) (node (node (lf 1450129) (lf 508967238012370992) (lf 1450129) (lf 1450129)) (node (lf 128105521225897) (lf 15033171985) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 121510733373595)) (node (node (lf 18143619768329) (lf 141304358772929) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 122610245099727)) (node (node (lf 14832607389) (lf 3277119) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 126458870415456) (lf 35737953542169) (lf 35737953542169)) (lf 7315628109) (lf 60480052314150))) (node (node (node (lf 188423) (lf 130307900350637) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 1105937) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 119311441649815)) (node (node (lf 46732801122323) (lf 141303419314385) (lf 46732801122323) (lf 46732801122323)) (node (lf 102815948431523) (lf 102264782405656) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 68725987057749)) (node (node (lf 119309428007063) (lf 3227913) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607919) (lf 12483264570) (lf 132504104607919) (lf 132504104607919)) (lf 110514274869385) (lf 53332555800657)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 139653681234026) (lf 101716973658265) (lf 101716973658265)) (lf 6375989319) (lf 7584161895))) (node (node (node (lf 368669) (lf 61030076833871) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 14630838362) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 5973401673)) (node (node (lf 7822122132367603810436) (lf 1024091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 1008927827197329612)) (node (node (lf 10404368998033204142098) (lf 3195157) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 270246767524872212) (lf 123158724870216) (lf 270246767524872212) (lf 270246767524872212)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637226) (lf 53331750412361) (lf 128108608659657))) (node (node (node (lf 1433745) (lf 140203773485287) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750325284) (lf 12080021521) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 123709622509721)) (node (node (lf 118207768879251) (lf 8523735103) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 69825364451415)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 119861129461846) (lf 105015642742935) (lf 105015642742935)) (lf 120410416439491) (lf 15906709733)) (node (node (lf 11208532131) (lf 11275378728) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 132506252353741) (lf 61030211084363)))) (node (node (node (node (lf 873787397950718084) (lf 62129722662989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 14832804037)) (node (node (lf 1812111379) (lf 141303419363561) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 15435874321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 3246879172297385738248) (lf 141304291655872) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446959) (lf 12214829110) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 4228128799) (lf 3195205) (lf 4228128799) (lf 4228128799)) (node (lf 35737953443865) (lf 139653010145376) (lf 35737953443865) (lf 35737953443865)) (lf 15906480331) (lf 131407143297191))) (node (node (node (lf 1237127) (lf 1080994218402152620) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 12080021511) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 122060287959190)) (node (node (lf 46732801187861) (lf 9445818464107210014928) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 119856968712216) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 68725718556749)) (node (node (lf 101715094446217) (lf 3195149) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 436900847076114464)) (node (node (lf 8191210140627843104918) (lf 3342685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 14027448523) (lf 7047274537))) (node (node (node (lf 1417361) (lf 110621361578709332567834670) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 15435874311) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 6510288981)) (node (node (lf 47830433718291) (lf 1040443) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 1008927826794610844)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058197) (lf 131954818023496) (lf 12685058197) (lf 12685058197)) (lf 8560262142083443753096) (lf 9445746397716005191888)) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 62127843418185) (lf 128108608430249))) (node (node (node (lf 1695879) (lf 140203773485231) (lf 1695879) (lf 1695879)) (node (lf 97318121824421) (lf 12482723857) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 119311307448473)) (node (node (lf 100615985488019) (lf 141304358887647) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 105785658228184424664121374)) (node (node (lf 4093878293) (lf 3227943) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 128657222615126) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 1351717) (lf 12214902838) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 8855446076609906966672) (lf 131407546245291))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 13422362629) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 51132995510293)) (node (node (lf 1187857) (lf 9372026984762097385646) (lf 1187857) (lf 1187857)) (node (lf 128104984289447) (lf 13422960712) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 1008925627905540248)) (node (node (lf 7895918115861830975622) (lf 140754603065534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 102266795671606) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 12684861595) (lf 3178801) (lf 12684861595) (lf 12684861595)) (node (lf 3825655861) (lf 125358956118106) (lf 3825655861) (lf 3825655861)) (lf 5167996997) (lf 61029942616103))) (node (node (node (lf 565253) (lf 68726792429613) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 16107044869) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 1761367)) (node (node (lf 10403111059) (lf 132507191877809) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 1015825) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 117660227125306) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3837319128084159971396) (lf 9371954918371161194654)) (node (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 139653278580836) (lf 101717107974313) (lf 101717107974313)) (lf 15906480325) (lf 1071984270166769830))) (node (node (node (lf 79790579942186610048679940) (lf 62129856929871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 12886007872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372703) (lf 53332287348821)) (node (node (lf 117108257235091) (lf 9445818463007429755056) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064422562) (lf 131951596797976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 141302345490649)) (node (node (lf 35736342732825) (lf 3342687) (lf 35736342732825) (lf 35736342732825)) (lf 4094124075) (lf 14966972619) (lf 7047258185))) (node (node (node (lf 1417373) (lf 132507192090831) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 1015815) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260913) (lf 53332287234073)) (node (node (lf 47830836371475) (lf 8389501021) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 11275305000) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3178785) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088619008038) (lf 123159530176596) (lf 34088619008038) (lf 34088619008038)) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 8264866511433774596240) (lf 1106053) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 101553901350691461298487312) (lf 1080992019110461640)))) (node (node (node (node (lf 1597573) (lf 62129722712165) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 50583239688212)) (node (node (lf 663569) (lf 62129856716849) (lf 663569) (lf 663569)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 423388948615217178)) (node (node (lf 1253401) (lf 140203706269886) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 14832378013) (lf 3277117) (lf 14832378013) (lf 14832378013)) (node (lf 3825655849) (lf 14630748250) (lf 3825655849) (lf 3825655849)) (lf 7315529805) (lf 60480119693350))) (node (node (node (lf 1613957) (lf 132507057873101) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 17046683653) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148527) (lf 48384350666774)) (node (node (lf 46730922074131) (lf 141303419347153) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736881380318609451) (lf 92369177608216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734143692867) (lf 68725718605909)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (lf 3837319128084159954952) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 139653412798566) (lf 101717107875993) (lf 101717107875993)) (lf 5436465223) (lf 7047274597))) (node (node (node (lf 6198790635083801870468) (lf 69826572574799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 53332287348809)) (node (node (lf 117108525703317) (lf 15302557876) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 121510733455517)) (node (node (lf 50029725442067) (lf 3293455) (lf 50029725442067) (lf 50029725442067)) (node (lf 32989107363860) (lf 116561655005256) (lf 32989107363860) (lf 32989107363860)) (lf 119311039013001) (lf 141302345490593)) (node (node (lf 87045020344130017658339344) (lf 3342701) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559963) (lf 16040845519) (lf 7584161833))) (node (node (node (lf 647215) (lf 132507192058031) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 10200743953) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666468384) (lf 119311441764553)) (node (node (lf 84023517438318590189256710) (lf 68726725247036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (lf 120410282221763) (lf 59380608049188)) (node (node (lf 1335331) (lf 10200743941) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 132506252353743) (lf 1080992018976014504)))) (node (node (node (node (lf 1335443) (lf 59930565189709) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 15033171973) (lf 95119098552483) (lf 95119098552483)) (lf 851282596235411612) (lf 121510599237781)) (node (node (lf 1712273) (lf 508966138500743216) (lf 1712273) (lf 1712273)) (node (lf 128104984289417) (lf 15033573472) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595480224) (lf 122610245001371)) (node (node (lf 48930482233367) (lf 141303419248833) (lf 48930482233367) (lf 48930482233367)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 140202699612375)) (node (node (lf 8117414157133615939732) (lf 3309887) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543157) (lf 128657893703776) (lf 4362543157) (lf 4362543157)) (lf 14027432139) (lf 131407277777095))) (node (node (node (lf 319495) (lf 132507057823949) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 1187975) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 122609976533143)) (node (node (lf 29139004497941) (lf 141303419314353) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204227498147) (lf 105563317338136) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 53332555767837)) (node (node (lf 88520954912905) (lf 3260681) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 139650460008506) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 53332555735073)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 16107143280) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 62129454243913))) (node (node (node (lf 630829) (lf 61030076833839) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 15033491552) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 48934106505241)) (node (node (lf 7822230220957683957892) (lf 1024059) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 1008927827197329564)) (node (node (lf 10404369013426501156891) (lf 3227925) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12685090997) (lf 125357748158536) (lf 12685090997) (lf 12685090997)) (lf 8560226109437932765320) (lf 141302345474209)) (node (node (lf 106113677910169) (lf 3309935) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 62127843434569) (lf 128108608659625))) (node (node (node (lf 1695889) (lf 131407411994831) (lf 1695889) (lf 1695889)) (node (lf 3837174991453258285064) (lf 12080783412) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 119311441666201)) (node (node (lf 100615985504407) (lf 8523604031) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 52232909938719)) (node (node (lf 2214830101) (lf 3326245) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 123159664394326) (lf 104465954168998) (lf 104465954168998)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 132506252353737) (lf 7449960491)))) (node (node (node (node (lf 1089541) (lf 62129722662957) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 121510330671253)) (node (node (lf 1812127763) (lf 132507192074449) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 15436226662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 120960977551514)) (node (node (lf 3246879176145877778440) (lf 141303352131776) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (lf 48933166964805) (lf 140202699579599)) (node (node (lf 6375612447) (lf 3227973) (lf 6375612447) (lf 6375612447)) (node (lf 4362543145) (lf 126459138850916) (lf 4362543145) (lf 4362543145)) (lf 14027432133) (lf 130857454854342))) (node (node (node (lf 1368199) (lf 1067481769849749676) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405487) (lf 118761685827734)) (node (node (lf 83417800140907063963435012) (lf 9445818464107210014896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129205167055019) (lf 123155503644696) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 119859653066816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 436900846807679008)) (node (node (lf 1318945) (lf 3162463) (lf 1318945) (lf 1318945)) (lf 864792845495894168) (lf 14027448519) (lf 57731273269289))) (node (node (node (lf 1679505) (lf 110621361578709332567638062) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 15436144742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751483038) (lf 53332287332377)) (node (node (lf 30238650343447) (lf 876635) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148056213) (lf 13422788680) (lf 12148056213) (lf 12148056213)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 62128917192781) (lf 132506789388489))) (node (node (node (lf 1433759) (lf 140203773452495) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 12483436602) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 123709622395033)) (node (node (lf 118208171532435) (lf 141304358887615) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 128654940913716) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 105785658228184424395685918)) (node (node (lf 6241361941) (lf 3309863) (lf 6241361941) (lf 6241361941)) (node (lf 104465886920854) (lf 131955757547606) (lf 104465886920854) (lf 104465886920854)) (lf 1053955576194228418) (lf 15906676901)) (node (node (lf 24741763391523) (lf 12482723845) (lf 24741763391523) (lf 24741763391523)) (lf 95509714816837451367415836) (lf 8855446076609906933904) (lf 130307900137643))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 129758144315562) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 50583441154116)) (node (node (lf 139273) (lf 1974385) (lf 139273) (lf 139273)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 1008925627771322520)) (node (node (lf 7896026202252887867526) (lf 140754602934462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3211569) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558569) (lf 126458467762266) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 57731273252903))) (node (node (node (lf 1122437) (lf 110016382146554406048989228) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 16107217008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 52232641372183)) (node (node (lf 84672462880915) (lf 141303419347177) (lf 84672462880915) (lf 84672462880915)) (node (lf 25841543503907) (lf 1187964) (lf 25841543503907) (lf 25841543503907)) (lf 13624729795) (lf 68725987057755)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494582086001678942224) (lf 119859250413626) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3246987285079943315464) (lf 9371954918371161129118)) (node (node (lf 10805829787) (lf 3260743) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 128658296356966) (lf 101717107974297) (lf 101717107974297)) (lf 15906611405) (lf 130857387475110))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574823) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 13422878792) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200686117047) (lf 48934106603593)) (node (node (lf 99516339626131) (lf 1876181) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417261) (lf 10201563160) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286629) (lf 131954281152576) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906181) (lf 123710025179297)) (node (node (lf 53328528777241) (lf 3178861) (lf 53328528777241) (lf 53328528777241)) (lf 4228341803) (lf 16040714443) (lf 7047258153))) (node (node (node (lf 1679517) (lf 132507192090799) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 1106044) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 6510288921)) (node (node (lf 47832446984211) (lf 8389500989) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3211553) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088619008022) (lf 125358553464916) (lf 34088619008022) (lf 34088619008022)) (lf 113813212455107) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 1187845) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 114912858317001) (lf 1080992019110461608)))) (node (node (node (node (lf 1204359) (lf 68727060930667) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 864795044787683500) (lf 414379549934518292)) (node (node (lf 1187977) (lf 508967238281003088) (lf 1187977) (lf 1187977)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 122610379350219)) (node (node (lf 18143619768341) (lf 141304358904033) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 140202833862863)) (node (node (lf 12684861589) (lf 3211583) (lf 12684861589) (lf 12684861589)) (node (lf 3825655833) (lf 139652607492186) (lf 3825655833) (lf 3825655833)) (lf 6241755205) (lf 57181517430822))) (node (node (node (lf 1105927) (lf 132507057873069) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 423386749323493398)) (node (node (lf 29139004465171) (lf 141303419347121) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082665643) (lf 98966247473176) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 68725718605901)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 128655343566906) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 131957099724906) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 57731273498697))) (node (node (node (lf 7379382255801213173892) (lf 69826572574767) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 14362402902) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 6510288983)) (node (node (lf 117110136316053) (lf 1040509) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 32437673615379) (lf 3326223) (lf 32437673615379) (lf 32437673615379)) (node (lf 30789882642452) (lf 117661166649416) (lf 30789882642452) (lf 30789882642452)) (lf 128107132035209) (lf 141302345474265)) (node (node (lf 87046200935750735069642768) (lf 3162479) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399583387) (lf 8781650092566125297862) (lf 7047028777))) (node (node (node (lf 9961593105864873607174) (lf 140203907735759) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128487) (lf 10201735192) (lf 57727649128487) (lf 57727649128487)) (lf 292768064398032928) (lf 119311441764505)) (node (node (lf 87421443301523) (lf 2089087) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 69825498701855)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091735) (lf 14228095060) (lf 105015777091735) (lf 105015777091735)) (lf 129206375243971) (lf 57181383196708)) (node (node (lf 2617548835) (lf 10201636888) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 123709085556937) (lf 1925227)))) (node (node (node (node (lf 1597587) (lf 59930565189677) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15033475168) (lf 99517145063587) (lf 99517145063587)) (lf 864795044384964764) (lf 14564368581)) (node (node (lf 1204243) (lf 132507192107241) (lf 1204243) (lf 1204243)) (node (lf 128105521160329) (lf 15301640209) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933327044768) (lf 122060556427466)) (node (node (lf 48930482233365) (lf 141304291786976) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737416622121) (lf 128655075131446) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 131956428636256) (lf 3825639465) (lf 3825639465)) (lf 13758980293) (lf 131407277777063))) (node (node (node (lf 581639) (lf 132507057823917) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 96114251527134608856825886) (lf 122060287959238)) (node (node (lf 46731190542357) (lf 132506789224625) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 3326217) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833321) (lf 109964048269376) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 436900847076180048)) (node (node (lf 14966579351) (lf 3195229) (lf 14966579351) (lf 14966579351)) (node (lf 864792845495992488) (lf 139654083887216) (lf 864792845495992488) (lf 864792845495992488)) (lf 7449862223) (lf 62129454243881))) (node (node (node (lf 9887797121271134814212) (lf 69826438291535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 15301640199) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 5973401625)) (node (node (lf 1237015) (lf 1040491) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 1008927827197264028)) (node (node (lf 87421711769747) (lf 3277077) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 141302345441489)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 62128917192783) (lf 132506789404873))) (node (node (node (lf 1302663) (lf 131407411994799) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750325256) (lf 12214255633) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 123709622493385)) (node (node (lf 118208171548823) (lf 69826438225983) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 4093911069) (lf 3162407) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168982) (lf 125358687682646) (lf 104465954168982) (lf 104465954168982)) (lf 129207314800843) (lf 15638241477)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 8265082710607389065360) (lf 495455339819909162)))) (node (node (node (node (lf 73733) (lf 68727060930637) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 14832803989)) (node (node (lf 14295127719955) (lf 132507192074417) (lf 14295127719955) (lf 14295127719955)) (node (lf 8560118005452542083208) (lf 15704342545) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 122060489179290)) (node (node (lf 3246879176145877762056) (lf 3162371) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62125695672361) (lf 105565599039546) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 140202699579551)) (node (node (lf 2080595991) (lf 3342661) (lf 2080595991) (lf 2080595991)) (node (lf 4362543129) (lf 128658162139236) (lf 4362543129) (lf 4362543129)) (lf 14832771277) (lf 130857454854310))) (node (node (node (lf 1630343) (lf 1080994217999302828) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405471) (lf 999917878962077846)) (node (node (lf 83418980732527781374738436) (lf 8892402629997261095088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 97926090784102505085681668) (lf 105180088500219139439820828)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 123158187999296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 436899747296051232)) (node (node (lf 35736342749209) (lf 3211615) (lf 35736342749209) (lf 35736342749209)) (lf 864792845361676440) (lf 14966989007) (lf 7584161893))) (node (node (node (lf 1286277) (lf 110621361574202983892762670) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 15704342535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 5973385289)) (node (node (lf 47830836387863) (lf 876603) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3162395) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 139651399532616) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829040083011) (lf 9445746397716005191840)) (node (node (lf 123708011454621) (lf 3342715) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 62128917192777) (lf 132506789388457))) (node (node (node (lf 1695903) (lf 140203773452463) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 12885426193) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 1008925627905638600)) (node (node (lf 118209782145171) (lf 141304358756543) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 131953475846196) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 105785658223678075989245982)) (node (node (lf 6241624093) (lf 3326247) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 14362312790) (lf 1515577) (lf 1515577)) (lf 1053962173398221003) (lf 15369543845)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 8855446076609772716176) (lf 131407411765419))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x232c4fa8395070a28044fc8cc713fa31fc5028d0999de28741298c8386f6111c6414c7f98ea232c63f89f49a0f322406b8ca313da19bc31e84e10e9a009400f8d07140a14a43e288c71431341e63a8c7f870a27e41ca8a0106fe328c4f680d70096051423f83768e9b31d406b89e713c2190c3a68a090cb6192432f8a15141a281463f89f1071a0e5c1ce89f913ea280464d84450886020c682c7091a07140431f4c7f8e9a282432f8a050c92283432d8a150c8631d41bf8ca313da035c0258c7e8e9b190c63a8ca313da1d34506864f0ca628545028d01009633fa680c37f194627b406b8145028607840678a01072a27d23a6cc750e9a33fe4f883971913232c4fa474d81ae190c31e863b0b9231d41bf8ca313da279c4f08c890e9a1c340a08083019e27d41ca8385140233f64fc8cfb88862f4c1bd4c8981ae190c31e863b0b9231d41bf8ca313da279c4f0801d142a198c50284fd009605140a18189035a033c06281e7010627d400d847f04920e141bd89f898eb008c0108c75191133e6435879c99d71ea43d6855b09a6286263fc1450e9a18ea63ac025004231d43218c7e98eb00940108c7518ff182c6714c75994627b406b8c7f141a192432786531412285450280cf18ea289467c81430282012c0f08cea99f3328c4f683b1076633ae5008ceb13e131d64878c7498ff035c4658a090cb631fc50a4cf78c92327a63dc7e118f533d636f873899e713843d34cf184620d92677c025003e1ee462d4ceb8046007c3e68cea99db08c41bc4ceb864609e2674c94b13a6264a673c5d10ec1339664f8a0899ab1ecc5f84ca381ae33541bf8399071e0e7c4fa89f91402331c64d89fd1946320a66accd5004a008c010834f0c1627d4671c8cb141131c63dd87cf18e132ae1d78caa99230ebc64849bd93b626f2638cc711439336e012802119b533861d7833b091d253e4e2892d80de24b44a74cdf911a1cf266ec1690d3d336e359860e99b313843204cd78dba1cf266ac65701ae28343308667190328246408a1499a705a41ed4cd1906a01aa667c6ed11f133362238c9a9997211c3c54cc989d61e3a663c43b06ed3316129879e998711441ea4cc18e3a32fe43e8902997b14143ce4cbb861a020a65cc4e10f1532de380863a996b26144afc9db12bd32ce38a869899631c74041496193ba2582657c8db13f932b61bb848107a932ae19d849699531ecc3c64ca78e2632962bb869e994711044fe88d5145132864348904993f0094010860a993b11045f54c9b87460dda64cc66b0e1618ea64bcc8713e9325638b864099271eb463c4c9186761262647c5790d3d3236362869899171c340414c89869e27d2643c02300420d3a642c3a506f1320e46d8a2c990319ac63fc63b0e161c0463eca2d11b2284263dca1918f30094011876e98ef1c543204c75945a233c514497b93b225ea639c06f0b56020a638ca0518df141462c4c6d89a6156a635c025004231a62828c5918cf182c5044c6589e618a42db878a98c713843144c618a0a1e8a62fc023003e09e262ec949134b27644d24c5b89d614a2378c6f109e618a262cc66d0c79315e1f4834a98ab12ec3b742f1903e208402b42ab85e20aaa626c5cb1899314e43f85cb0105314615f8808989f21844044c4d8622020a625c579057e006a60dcc1b18932e54623c8d1173131162cd869c988711542298082988303a40738be0987f2034421888e987b02a43044c3783f60d2a60dcc1b173130a622a871f1219306e6148c1b057a0afc15b8a9514aa285c46788d317362e0c2bc85770ae2006c041806b186e05a422a819307a930ee1ea8c3983721a6261bcc2918360af415f8a9514aa285c46788d317362e0c2bc8c27003630d60b48698986710fc1ea4c318f821daa617c0e106cd30b611d8364985330646148c1b057a0adc54a8a55142e2e644698b8302ce05846138c1100d61a5c615c5a7100130a6614869f182d30a660d82bd182e2a5452a8c19184f1c6c38c8082984b218c4824c21816618225ffc007041e2ffa60dca55152a304c5cd8c211822202460d8b9911a62e0c2bb80831847114c1ed4c2198262e6c60d845507b5306e54a8a55142e306c0c28c1702ce30746088c18983b200c40482eb0b3601aa60dca9514aa305c0b383d3183620242bb8b990106233c60e4c1f861a07e260ec4531735306e0d88a9514aa0c4404188791833304c5cd4c179706234c5cc4c15846207ec0fc4c13919e2e62608c87b10f2020a607c057039e24ec4ee8966981b251c605c057124b249449d4c0990861e32603c9210166247e48f8006980b15e44034c03817630060038bff80ae247c5fec9db12712fee3df876c97e72fcc4a24bf985be0f4a5fbc62917eb13842544bf393b626c25f8c4eb0f152fbe2bb8bed8e321a5a5f5c3ff07a92fa6282863697cf13ec5f2c57309512f8e1e8869897c308fc1208bdf800e01bc49189dd128d2f764a3806e97b7035c5ecc0a9014d2f5e252880097ab15642ab859d0bf52f4e1278083011e02445378bd1875a05125e7cafb0f662bfa5e6c395160d2f2e5b487b316d92f265e48b750cc62d3a5e4c64f0ca62d4a5e3cbc5160e0e545744bc5870a0e2c5764bc397862e743d98ba097871eb43df8ba897832ddc3278b90977f2ef45b0864f16c92ef632d864916e92eee0b5800900d5) (ReplayFast.packedGroup 6 0x35ee2be869e9af31acc3044d778bbe223a6bac5df112935ce049808f04a60a626b8c8510f1935be1d184989adb21043c64d6b8f1a2a726b4c26908d1359e25c876a9acb12bc27185289ac703846ad4d618d6a18226afc23b0f1d3576054860a9ab7106c1b34d59902a12f43b54d578976182a6aaca3113ce021405680b71801354e4068d518f7e1daa6a7c1c5016a04626a6c00712f2248e4ee89229a9714142aa4d4983923036606806e9a8f1b7439c4d45871e0da25fec05717fa25da6a1c0e10c59350604a809300ba016c434883d117d34fe16982cd08e134f607083689a77109469cc0e906cd34de0e1842508dd34d6694829899c7024c0488395070a338c5404d33816a0d32698c0b90c1534be0e5873c9a5b0f7c2354d2b908234a6118878c9a4f0e54692c3df0695348e0fd880b0ed934863158a8c9a3f20346804d1d8dd218a249cc93900ad345e1068c549a2b34045424d138e2a2a32688caa111a22a9a686c44109293426150825314f1341e3ed83a114e134063e28c8a924312ac2aa491f9242247a67dc4eb0c5133e61698c0099c7338c53c4ceb81721822672c8d11541338e2238496995f02e41a64c8b89761daa4d5c9db13551046252859709b9103e2088065081d32261d482530541321e12b87a2990321b463fc2570f3d31c61d4837498db143467c4c6b8b46135a634c50b18d21e74320886d10d604040414c698032142c3ce87a310da0972633c5a309b92b4e02d805d012a20f446247c995a62d5c3e48ade95a71ebc3d88ad297a718ec29a8640944b06a40da8494942b171c2dd88c294031124485c871121527e643785eb118527c622389068f9f0ed40f081448e9b035c3e78a0117a627c43a6839713ea0e344fc8ccd145a0dfc6638cae940b140c3ce474d992e31ac3e78a01194627b41d8874d141a035c324864f141228540f08cea8e9b2814504874d193d28165e989f1119627d41cb8c868e9b035c3a68a050cbe198c640474d8c861f3c5008bd313e2035c4f389e10e9a0e341cb89f913ea326c22284430106140462c863f14121c2432d8a148e9b190c3e78a010e9a328c4f680d7004a00845128a090cb6285465b81e114221834350875f0e163472512ca25194627b406b8c6f143a31b464389f913ea0e9c63847cf97a627c43e78a0d19ee282463f8c888f9f322c5e989f118d228143e78ca313da035c0128021003e14a42708c670cde18f2645cbd318d228144f8839d0cbe28246438c8898d331a44fa8bd313e231fe1ce8c8698d331a4635cc9f19c531a66348a0d0c92338a634cc6b17a627c41ce80d7004a008463f8c7118d22872638cbd313e21eec6384c7f98d6328c4f6867517a627c41ce80d7144a31c463f4c7b8fae1e7a638cbd313e2035c011801f18da27e4672837898d731ec65189ed074e27e45e989f1073a035c6458c7118da31ac50e4ce5846209d2638cbd313e2035c6388ce49917328c4f68675074e27e45e989f1073a035c5128c6d18ff287463ec5050c7931b65e989f10046007c11d8274944b328c4f6867517a627c406b89e713c21ea463887cd0f7628245128a1d0cb6141450a879d0c7e21b44358c8a97a7035c63f837f18fa27d41ca8a01070a27e466389fd17a628146368a0d0ca63422675c0cf0cf2050263dca0d19ee338a636cca313da31b4321866f19c931b665180d713ce278463d8c7d13ea31b463f8395070a28044fc863d0c7617243868cfb010531fe64b8c7d97a628144658a090cbe327a63dcbd3140a035c50a866318da31ec4fa8c7d070a27e463f863c98fb325c63dca15119628245e98a050cc6327a636cca313da0dfc1d98c9697a7328c4f68d1118fa28346878ca313da012c68389f5004600845e98d01069d2f4e5e98c7b01ae341c4fa8d13194627b40258143018a321c1c289f919d61314636855699d7278400e8cea98db341c4fa8c7d141a1d346898bd3142a193c65189ed0096035c0a28d17140206f46868c790e7a28642e88c6c97a7328c4f680d70096341c4fa8d13028603144f0801d0f52347c1c289f917a6155c2628ceb9906006a5e9cd0713ea347c1c289f9194627b402580d71a26051468b8a0103aa1ea44f08d15143a1ecc6758a250b7a0cec5e982a09a3f341c64b4d1593ce2784281808319fb094415083050f3d31f668389f5194627b402580d713ce278433a8d15028a18f431d8501035a020c63e8a011a3233f263ec9e701ae328c4f68675009634540a28143031218ec0d6846303ce32dc3858c7c9a3b23645164d1b861e0a8268cc385190d345e1ca8c869a2b341c4fa8d13804600841bf834e9a0f328c4f68d071a23190c33d8ce49a0f341c5068ca313da0ecc02580d70286033c687ccf71411343636e89e713c207540f08a150dd228b44818c4d120d342e32d860a9a0f328c4f680d700960ecc33a8143019e28246838a150cb6327a683cca313da035c02583b30cea050c061814503ae341c3d48c7a9a0f341c2ac874b0c7d341e4f389e1003a140427e8083003633fe10b8cef84920a7a641c24b06f131fe2708c7f143a31d612983788e9b31d4504874d193d31fe3dc8d0a98eb31d467f874d18ea0dfc65189ed01ae341c5068c7f0cf6281446589f5072a0e146778a0113f228746638253190627f2685c025003e14a263fcd07141a1d3463a837f01ae)) (q (ReplayFast.packedGroup 6 0x393622c8e4b8e3e241a724c1b50c81391e4ed89449c4712942be4de590d22a8a625ca9d1b522aac7028aa71aaa1b5c02d89eb146a01743508e23107e391c3628a890c9223544688a7d154221cc30488031002243405483d1189610642208451014e37945404e47954e234455088d510e629f4722c90d1206110448e4e23953a36a45558aa70dae0244047805900ba21a448689030832243c48886db1502235453e845114f2232c30f8613071629d41f7834d08d60d9c0878e22939f276c4e74e4384120fac1a54e4180de03ac4a589d312b938fe20c890c854f0a9c0f84e3d88a20df271dc2310f1d38e619188949bfb025404784e109d637f271bc7ab0ed538d63d88dc29aab35545464e338cda2fa26aacd551b5537fe1c28366924324843034de581ae29e46efc38b06cd372606b86409aab2a9c6e48d5515461b5c4878de5120537265538d551546379436b8d5515462a9c02c805d0db62434481841912222a0446a8dc914fa11443098dff14f135566ef86131aa938c625d85249bbf2a246aa805900ba2a9c36d86710ce62a146ef8a6e9be321cc4814ddf8f96355432186a11b5e2a646758dbf919229d26d7c8191915355670286d70d4236fc5538ddf0c7618dc07c84e114de36bc54e8df114ea232c544866111922a6440c878f0ed61db447684bd096a07bc1698d550c1137c631d80f914de18dc27080ff154e36fc443805b13d628d402e88d111aa2a8453e8df1189636c454488c7107e361c4004df19be2231c6d88a889c5b202c42088029be3016c02e883f1b0e200a6d7cddf0dae381431d80f914de03fc06b8637154e36fc443805b13d628d402e86a10a0a142c542801b0cd209646d788d1154237c446a8a7d057e07e471688c70d8a2a6441f8a951032200c2ef8841111d38b653a8a89119a02e410c811b008629c26f8c8c911962a646c48a889b5f0dfc6d783a114ea29c410b8d729bbf2a9c36b86a11c5a38c454e86370a0a2a1453c8091011e37c41bf8ddf071e0e145448a6f14ea197c0a388c901522a6425d860e9be3234455080d714f237744398df09c6329e471680d7154e36fc36b8637119e2aac7188cb9108237c66f8890c9c631b5c04a809100b201746ef838b0db62a0448987629c5f0ed42474e2d8dae18ea715c4bb153138a60388a350206389e05283d49b7f1f2c6df8a849c4b08341a74db78c9a36da711c0d7027e29ba710c0950126202c40988bf10c22a8270fcddf1b5e29e270ec0430a5136fe04a808f0f521ecc6df85589c371b7c32786289c33193470bc4eb0bbe149270ac65f0c0d384e3218d889c2321cc6884e0f86ce31041b24949929201ba706c4eb0c59382e4208869153a38263dc8bf09c0f035c09e4e059bf62a42684c3a11a1229c2701c6df0c5538062ef873e9bff37d431d4d7b802e05a46bd4dfd8aa62a126fdc8d3154d37e640588ec9bef12ac3034df581ae0d9a6edccb90951376640c876a9b4f1ffc2be474381ae18ba3a0c1fb0ed91b5e5538dab0dae01c451a8df515021d0c3a08da714f2333408280a51bb5369e6d386d7151a37d454087431bb21d045378de98dba36326edc44717d637ba3a0c7431bea2a046f48aa31b4e1b743508091011e033c1d881470e8219ec6ed4dd98122023c321865714de033c1d881468e871b5c5468dd9152a193c3a14dd9954e369c36288d315211d0e6fa8a811b561a843a186d7151a37a455186dd00ea01c454a87231ba61ce43488a851bee29e436b8a8d1b4e1b7404a8091011e18ac3148d8d01ae1384537867b1bb204fa6fbcaa714ea235453e8df7075629bc66183dd0c56043c1a64df7888e024c048805b00b2125c6fb848e8e8729d46fa8a810dae2a346d586dd0126024403a807100b601641bf838519c629e43a188ff152a1c8c247864f0d2237de20a8d8f195937d63508aa71bd22a8c6d38df71bea23b26fbc8191bdb231c54c4de99b561b5c6d3807500e237a43a188ff12221c8c3488aa700b60164465841707aa37ba6f4c6a11b4e36ac6f68a81154e37a46fac3ef1be7232c53a4df188320d9a6f6caa71bda11046f7c8d514f937b65538093012212541ee8de89bd708ec1b44de9812a024c47688d11016379e5508863118137964318ce49bb7376c54a4de3910a20026f0c41907ba123a6efc091011e0dfc1c2838f14ea29bc33780cf028d1b5e36b8daa9bbb233c5554ddb9ba62a126ecc61d0aa51b5e385805900ba1c5436b4dd790861e2a6eac41906c9374e2ef86630e6d37366e6846e9ba313846c34dcf9b9622426e6c4191b9721044824dc98122023c1bf838b073e29e453780f90cde05126cfc6671b3d371e1db80cf07793716106876c9b8708343b74dc190161daa6dfc5051539317662e806e9b7b02e41a74dbb84761e326dcc6591b6f177c39b4db5841a0d2a6d9c0f9075605126d8c66119d536be048808f06fe0e645378dad81f205126d3cda71b572aac6d4c8cf154d369e02e80590db61c1436c4da582ea1ce26d1c23f0f19368653e88d5154d367e0e587389b3b0fbc10683529b370c8c13b4d9989c2154a6cbc6dd1b2136563258cea9b27035c6c8c6490c55363e06b862a9b1b03843154d8b864622426c4c4bb0c0d361e420878a9b0b13842aa4d83901a1db26c0c7c518a935fe0e0873c9a13024c047837f071e34226bec6a10c11) (ReplayFast.packedGroup 6 0x243268dc76d03f6035c14c82311d252f567458b0b14962a245b08bd516d214143ed8eb911921e8c578823104a20e147698d1b16e20da406b8ede9da7292c544836901ae3be275ccb611d722a245258bd516d21f6c7774eb994962d845ea8b690a0a2a2475c832f1da63be63208ef91db62dc277cc8fb1dc13b4e75c8485065e2d845ea8b690fb614147458a4b1da63b2276bc23106d13b4e5258a890cea012c07b8559010616fc31b4eb99d7e2d845ea8b6914962a2476b87db0a0a19d402582a104a23b8447d863697ab2d845258a8917aa3ae43f08ed31ddf346c75f4ee390161e0268dc905120e3bac38e804b18860cbc68d4ed39da63afc19d8b6d091a0cbc3f08a4b1512282c7718b6f1016203c5b58ee111f63044320863b0376058c27e852f003608643c04ed38fc223245788e8b16160e147778ed31d7d3bde46b8b6a9da72adc3f08e8b16162324578838508c60f045438a49151223bc488891316da3b4c761823106d20d9406e8ef58f1a3bce424884b1de301bc67484369ddf19d40258143028a02a4246834f03f60a8a776cea707a93bae48289070b9a1c7c3858c43065e124424b840303c93ba62f18bf397e601ba773c76d1dcb20645b74ee3862a0cbc44888411dc330a4658890c9dbf190476dca4b15123b6c46c80830e2e2d8a76ec2bf07a53b6e38988d916c53b662e680829daf244c5448ed31dab0ffc4664ed387aa3a9c2474ed181460f525eacb611d722f5475f4ecf86762db2766c93b12de0bc410980b5069d3b2e1ee8c3697ab1f845258a8917aa2414483871f0e161c74621832f061e124424b82a1080604a40f24bd59d162c2c4648af10fc2035c525891312222dbc1c2836904622f547618ec99c4e040c763c1af07a93b0e1ee84851d852f565b68a4b151203dc33a804b17aa0a844868315108230444488ec5901e2daa5eac71d0c6a2f5275ccb671d723afa761c34b1d8307ec14d4ebf9d122dc275ec55709561dba75ccb6114962a2475c8ebb920a241c38f871518222d8c46e8b6a9d733a2c5858b610a32118c4888b6d16de20643b681fb1d6e2104448878d062a0bcc1188e7905353ade5b78c291d693ac63b688910f1a07ec7584eb594962a2446888d316d62d8c6088eb38e2a2432758c3151d5f08c414c4ead91a62d8a755c4e11d193aa62fa81df1d213a9e0d3818103c93a9602581e10cfa0512751cb610c862efc32b8ab700961f3a750cb6b11a22dba74fc8d116d53a763b5888f1d3712ac746c5d10aa53a2e1d483750496093c6638a4b1512282c74586431d1a2d845df86530cae2d3455b80f10096396c0f0801b028e020c27d85e90ab20a142478e9987fe100c06a4e8d8c86292c5448a0b01f2040407f8ab70106006c333850716ca1c2431b4e8b9d162d841d4837504a62da41188e9d169a1ee46b683a906ea08c41298b69198e04045258a89049e020c74c8b710f1a292c50583a906ea092c66380ff00362a2412781010106094c5b4884710a22db45b5833b0aea3a3474d88009d3b3a2c5b08a4b15120ea41ba824f198e04040418a0b049603fc00d850704a62da474e87a917961eb419d8b67098e12a450a857312222d8c46c8b709d3b0ea41ba825316d2292c7458b611512093c6638101010608c474c8b710f1a21045258a8907520dd41278cc70202020c505824b04a62da4423885116da2dac19d87e30bd63a3445f8e9b9056233274cc71d1d293a5e48289070b9a06dc0414e8b9d162dc41d4837504a62da41188cc701ae3a5c5a687b909d639b436e890d10821e4274bce8b16e20ea41ba8253049e331c5258a891d2e1ea45e589110676125c4fc81a901053a5e7458b7107520dd41298b690462331c06b8e939d263a566b6890c9d271b743154e8b87520dd41298b691d261ee47458b4c9d270ea41ba825316d208c47458cc916993a2e1d48cc706ea3a2c420825316d2211c5b6833b01ae1f8c7498e8f16c93a4e48a85f511853a3e374862a9d1b0ffc5f5848f07a606bc0c082b701063a34035882d10013a2e1d4837504a62da466380d71d1e1ea45e587ad0f720cec5b38b4d0c562a2450586e91d162d940ef89150bea3a4641d88c49d1f34a41ba4e8d8ad615d4035801b080605741ea4e8b9512282c36e86e90de62d945b189150926100c200806b0be61b1c3b04e89919e2dba743c3db07a6061460e4e8586fe0e145788e8387fe123a668cad504a22da41188cd11ce62dc2668cad504a22da41188cd119922d82668c30f061a24343858b650e2a2d8c36e8dd30d4e2dba41dc83719a120e641c806910753a065258a8911da234c46a88d10d422d8c5918b6b0d32059c6084e7f864a39f60378e47130939e659c8b6f12222db44208b4d150e29243d48e7915aa1f6c3f08b6916ce20643b6876b0f16223c448849d0b5a0b341928e7b89ea26144d0c9db134139e63d4884104762da43e98b67103239de4488e7584d21db2739c8470f1939c612983749cdf1f0c6c54e6d89d618ba735c0e10c5d195607086550c5939a628785bd0b9622fa733c6e70e7a39962d686289cc7120423b83749cc3177c42187b5101e223a72fc6450c0d39763d6878e9cb7111472cc0f506ed395e2d085f69cab106c1b24cbb807a32ea729c8711ca3114c4824e4f866221c446146598cb23622725c459120d310e0418c431c95))) (q (q (ReplayFast.packedGroup 6 0x3841b4836705f23a8c75f8463150e282448889131d3a2db45b78b6511f62064740c891111e3a042ee83f707ea3abe192892580ae24944c34ea3846203844208e9d16e223dc31784e10f123b0a74ecde9121939e673c8e9996da3a4e4888ebe9cf7015c25f893d133b27644ce4e7996c20a2c5ea8ebe9b9f21044238d1d997a2da25eac37f1d162c2c1d78af108c6099c5438a0912262dbc5b288191d6e210447d8e811122223c1fb83f50bba10d602b893b13ba261c192829785ea0bcc1b2429585160dfc7458b0b076a2adc1e087db0fc60a5c5b48b6d052a195c070836906ce10d45b888f50c5510d655b86570c4a118c5438a4911de244c77e8b6f0d021e2c40c84e11d390a563f18b6d0fb62da41458e8b16160ebc5788481076a1464231826714962a1c5248b61052a2d9421a8b711ce6332c423824109c22f5468e8edb1d92190268ec80d16d631ce15e83d297ab1db43b58891111e083c24e83250bae39ea21acb610fb62da47458b0b0a32118c5258a89086a3b84420878d048239e221acb6f16c201f475a429592263afa145cea306762db419a83151d162c2c7578d1d156e1f8414a8bd51512282c21a828b1d3206f4249840300d61344744878116e2202c6e749459082224221ac51904ce2a1c5248a091a3a2adc5ea8eaf052a195c7458b0b11922bc41c180e10fc20da4118829f03f60d2c1ee8493037a0474024892f13b625141b382f91d460cec5b68335065e0c542318a4b15123b7c5b88e93086a07646394edf956e195c31289071df21d1c3404ea39d162c2c75788c915e2347455b838317aa1f8414a8491092e0f740de8eef1d33195c76f4e9787ba0f4a68eca0b052a3a645b2804b1d162c2c75788c915e21f845ea862514962a2475183851dea0cbc19a8e971e06076c0ea806b010613442f3855509c2172c4828d1d16e13c0e2498d431e030f7477fc0a906993bd62488ee79d960a8a76cc9b3133727744cd4ea589561daa74cc04b1d323a92751c04b14162efc74c8ea29d5f2d9c14a8bd51dce3abc18a833b065e2db476c8b691e023afa76ccab70cae3a2c5858a4b15123bfc7448b71120a241c3888ed89d5f3a2c5858bd51dce2adc07082950922125c1ee83ff037a2bc41c1865706960da476f81fb1d5d3b9e5b382951d162c2c5ea86251dea0c5419d832f16da3a5c7528ea31dfe2da43ed8f0116e23b9c76a84929e0324144208873112220345b54eff96ca2a1c5048a491dfe2dc47398ccb09e613c46208e929dff2a1c5048a49120a241c42086dd11261e343c585d709e231043154e97852a012c5ea8a4b1512282c06b8e9716e23a4c74cc67d03c2051c74c84929deb012c14a8e8b16162f5423183c1150e292424883dd07fe2bc41c2834b03f60a8c14c87db0fc608c45b48b6d06d239cc1b280e91de93b96051818301a93b460fa822c9a87012c09e42959d7e3a2c5858bd5052a350c7728b67065e0cd424286251d462324578838506762db4246831508c60f045438a09149223bc4898b6f16ca3b4455b868101c20da41b382f91df23b7c0e381c1086e263c4ca89dd138624ec4a682f100de22442d888949df308c447787e107822a1c524829f04323bfc5b4879f10e63be277fcefd11261e2c2e884e10ab13bf67798789034a18ba768caf10fc2292c5448a0b009604f4054834f03f60a7c77d82651da2005c26384ff01aa15543ce80670b8217ea77dc1f707a53be616183d29dcb350c19d8b6d065e0c547728ebe9da33b4400d4ee594962a245b78819112221044868e85984e3ab26a1ce8b16162f546a187e111922bc477283dd090e3a12777cc3705453b967458b0b1a86232457887e1052a2f543128a8714122a24505848f037a3a8c1c28edf05460a840fd822304620d2c1a7836902f603840738ab7017e076c4aa806b13b2160449e805707ea2dba761c7a516d1350e7458b0b17aa2d9c6a18ee507ba0ffc2438af11d0b3a141a58ec303f608c415183690096038455b4ee596ce350c14a8e8b16162f54312848f037a3a8c76f82a303f63b9475f4d4581c23512773ca4b15120754041850311ae2dac43a879c9dcb24447738b6c9d6320643b64d43852a3a2c5858bd50c4a14645438a091512282c3ed87e316d23a8c5b68eb107ba0ffc201848708022bc45b78e8500d620641a6834b0b021dac476820f02fa015c49f893d13a627644ab899d097e000c2788d43017d3ac67458b0b17aa189414a8ea30fc62db43ed8b69091e06f476f8eb11dca2dc2758c48f037a244c5b78eb116c93b7e020804b156e03841c7811c9d6320643b681fb14962a2414c8eb11082243436e87390d4e2d8c613830707a53b1e025855a852b3a2c5ea862514960a542428ec6852b3a2c585829511922bc43f080d717aa1894525838506d208c41508ec30096123c0d48108852b0a542428bd50c4a292c7458ec79c4e3b1c0854295852a3afa74cc0a11d310a565b3829501ae3a2c585891116da2dbc40c876d03f60a6c15182310096351455b4d1b90e6243214acbd50c4a1f6c3f18b6916da346c24282951dca3b7c5b84ee5908e3b947584edf9d16292c7138b6f021620640db8eb11d7321044864d1b9d12346c5b84e938c4a2d945df8e8e9a371f8c5b687db16d23a2c5ea86251496244c5b78bbf1032346c02581070212389c0db83dd1d02) (ReplayFast.packedGroup 6 0x13e227bc03709ed130601284c0897f009425f45e1811a1782023c01f008d011600f80448bcb02342f245e3811a178a024c01f009102f601080bc9da30b6c7684e57812a395a635c02d18d5319e0168c668bfb02542fe4517807e145a287c03f0a1d144e01f85128a2b00fc28a4511807e144226dc02d09b5014601c80508bff02542ff45f7812a17da2fdc0950bf517e604a85f881a300a406840d38052034a06ac02901a90cfe049833e867b024c19e434381260d0a0f1c09103c507a604881e8809b00e402641eb812207aa027c039009d0aae16482aa83cb02440f24c4d807e3132081c03b0205041601d8104821300ec08441078076041a131c03d04c5097601e825c821700ec08544d7805a135a1a0c093068108be015822e83cf02440f34261807a0982132c03d04c9097e01e825e89bb00b426e44d9805a136226fc02d09bd08b6015822c845300ac114422b805608aa113c02b044d3a9e0488ea69dcb00a47724e238b2e388a208c02d08213b8610b822105853b7e32b8d8c9db7072c1c9846a9da7064c36d8ecf80d2105a766c04b02893b262bb86969d6f15dc4034ea98bce154a751c50d0f4d3a7e3b0875b03c21a0a749c57710013a4645e85c111890a2e1458b6e9d1733c43cf4e858aee21d44004dcf80961562621c5770b9d2f56280863685170a2c2208ec28517373c5a68c4316d22f5414587cb1d0a2db26e7cdcf1d7d3a1643488611dee2dc26e7cdcf17aa21cc7504e478096051a6e7c28b0f522a245058b691c8e373c201840100d62f2c3d6833b0be23a445b34dcf9c8e2da414587a91512282c5e587ad06762d9c24a8ea909220ed46e74e4785163a4c5e54c438f720a2a5eacb6f17aa310a66bc7fd0d392f5675f891116da2f545b74cd18302124a621c9051d853046157831297ab221c14587a914962a245e5890d0f3e0944742497383660f524a3c82d105e01aa49dce4700dd0a2e744828a85e315ac400428b96e22f547458b0b05162d344b983b5156e19a41788b651962251c5b042f185162d345b88973076a2adc1d78af11d162c2c1bf8bd51b96292c5448a0b009e099c39582f116da0cec49d8b6101c20da41188dcf07ba0d2c0fd829d0fb2334249dc9071ca61c7462142f1956e118c5438a090bbe223c44982d1052e0c944c389dd12762dbc61382f092e72f547458b0b05163a7c578838512e62d946588b6119ae0c547678dcb11222dbc5258a89101e2dac4828c111a3b1c444834cd794962a245058491092e0f740f0834b156e013c0fd80e11dae0a62658c70b120d25ce5ea828b169a292c544866316de335c405897316da0cec24b81bd19622d8468e884110d2334268ec90911821b742e8873c99630cec24b8eeb03aa241c7298cb092e70a2c5a68bd516de1cac4b98b611a3a241266bc28b169a198c5ea8cd716da23446128b6a99af177c6ba888f062a210424b8909037a335a74fcbd505162d345258a8907fe2fac2488493034e0c5419d832f037a2db40418e9f16ca1c3c4834e9f8cc6177c449873d1d33210436e890897ab2f5474c4e7985fa0bec1b24bd59d122f52613c0b507ee0d325eac28b169a309c1da8ab70cd23a2c585837f08c60f045438a4916e2244c5b285df17aa2d84070836706d20be473c86eb0dce3bc273cc73d0c5e07042738ef097ab0a2c5a6891316ca177c61383b50d0e2dbc55b8e8b16160ebc578837f08c6099c5438a0917aa39e475b8893111e2434168880f16d621cc5b48e9f1b4609047514ec5986e1e02613cb6f184e3b0e4678b709283015c4e18940984f0a2c5a6891316de2d944b98b61184e34762ef8841111e203c5b5887319a32fc45b44c2785162d341338a4b1512243436e8dd30d4e2d8c613832f19a234724b9ce8b16160a2c5a68b650cc6177c1338a4b150e28245448eb7121a21044478893101e2064410881f062a2dac5b38873182223245b48af11b460e1476183dd06960d3410989731386250402b86b902ea1cfa761c48f03aa06a475dc6870c753ade36e87151ba63ad63538b629d3b22f42d088c29d0303841c183689bd308c4428c0d706d10a56380863685173a2c585828b076a2adc14a8ebf10a2195c4a34ce999d201ba491c923000d373e7768494928f37a4483485194962a2475d8b60852b3afc145837f1d162c2c1d78af1076a2adc42880e106ce0da432b829516ce118c1e0891112262db45b78b65128e03841b3836905f208c45b387e104ce373c5b4879f11f621cc7628e809b9f03841b3836905f2195c1338da31b1a23bc5438a090dba1bac48684371d02263c4ee8e9c928f24445b688ef04621f842318a871492210477e879f16d1214614583b5156e3a2c58583af15e21224240837f052a2d9c3f08b6110a2099c6e78b69128e3afa751ce9d064a27744c34e9f86d21e4406b84e10c7d251e231891112262db45b7894716c9373e3f085050f4608c41288ed2928f292c5438a0914922a246d1878d046209046e788fb1d0220844078b6b1822065c74e89dd128e261c03783250bae224a74ec8211d993a065438a091d01373e5258a891dc2347618982bd1d3d21464208e7916e2373c5b68d1d1082292c5448a0b10a22dac4158803056e22fc15e85f10bd601ac041815907a939e64208eb6852b0a2c1bf8e8b16160ebc57883b5156e099c14a8e790cae)) (q (ReplayFast.packedGroup 6 0x3e0635b8f809fe7250c0754ff1813218aa7f7c5d30e79328e010801f1946046a7f6c0f902853fae1a58f7b1fd307fc6004fe783361ce27f2c1cd1ccd3f8e2da86289faf24ec7eb8bdc9fc312f46064fdf8cb624ec5ee8f9b0c12181c25e84b5127202c44914fdd897614a27edc7d719793f6632d893b17ba3e6c30480b7015a3f5e49c84b112453f5646d8bb89fa73e6c7c84fd192762f744a4892712723e6c2584fcf83ee0b027e6c0e7123d3f2e05d80b3127224f448f8933046a3f2601882749f8f1a846fb4fc587be3b6a7e1cb4b08362c7263ec67518f93f06043808b04f13efe17b82fb04e53ef632d893b12922f7449c8f9b0962308449344b18962181a7ddc4bb0ee10c66448888f06323d127dcc2b510053ede1ef8fb5838611aa7d9c3e71f6302ec1a64faf8026003c01e4fad808609da7d5c0430a593ea640d8fa78bba223a7d2c20d0ee13e8e05f895512913e862e28e229f3f21843ce4f9d894619027cdc6b50d62302a7ccc3971ef53e5e3518f909f2b1ac47c04f9381f205027c8c65d19d53e3e41480571399147628e851b0e6d3e363378f8b81f218ea7c4c239046a2f7a7c3c3df06993e1649d89989f071a947c0c5d90e6d3dfe19184689efb03e41bb4f7b87ca08241a54f79934226627bbcbaf0bbe2d627bac5d10e6d3dce2e98c0c9ee30c8c1c884689edf254405f4f6d8f9a0c8c6ba4f6b899a12a27b4c92912ad3d9e3d4876c9ecb255449e4f638b2624e27b0c08d01121cf2548ca910026003c00889c29ebf1304003899e82e7066404e817302a13d760e68f5b925625aa7acc6b11eaf12f43034f5596c61b7c5b04f539ea60e741ca8aca9ea72b441cb8aec9ea33d441c6839715d13d465658385159929661ef8a588de73d447a98b830de62dd27a9c6e30dd22dca7a8cb9b17021b7c5c74f4f856220127a6c71d0e3e004a7a5c5bf0b9215627a4c41b07c611a27a3c2bf1d0d3d162ee85d718193d0e4688b7a8a8315042a388be9e8323444f24aad955a2b341d08ab0955b0e3c1c68aac9e7f2c5c4098b129e7b06cc0b64f3b8742010c13c4f39974a1f1c57341e5835a079279bc30b061e07e279ac2570f4d3cce15f894710053cc64a388009e5f02042e2880914a60b02796c7d70f393cae46a88d1165d3ca62e485c509513c9e01f803b0c793c960db81088bfb16fc2fe4f238b92145a790c8d31e3f23445c44431884210c45834f199e323c765d9881317493c6e0d9816a9e331dac5d24f1790261daa78ac76b13b13c1e7838baf10262e82392cae7175a357c58e47218e4a01fc3904f1380f601dc3944f119136229c4004f0f91aa233c59a4f0d836e0412785c4cf0aa53c260db810a809f023c0274f07901e20645cf4f05802a0c1c160805b001d3c0e5898a6315d13bf655d80e1161d2ae655c8b750cae2af2530c6d70d96298277cc8d31def23545934ab98c9e199c55c4ef59466193c51e4ef393861a9c5194ef18f3e1e9c29d87ec9da32bdc3278af29997019c0b54a6b807e00f43d34a679002294c41f4a4b83ea292a531c20d18ad298634786cd14a601aa52ec939033224ea52cc3911b6929562bc84a894a7200416f8808949f072c1cd847094970b6c1134a47883629161c38c2c9487082c3b646478c8e33ea51fc7ab1995006e513801a947b283c5224a399416290a51bca03147d28d64fd8a3c945728ac51c4a33942e28da509ca2f146927965118a3293c3281c4f049df93ee277a4eec9ef13b9276e50f89da93b3286c4ec49d393e6274a4e4c9ff1391270e50989c2810727ac04149b793d626da4d6c9e9135900e60138038805f278c0174997803a265a028c02b1da1013e0138050809b009c0264049804e013a018c087006101160438044808f021c02440318062011a022c0310089012601880488107279404140138026020a008c0110105003e00780828037298c00d4a45949e006a521ca4b003528fe522801a947b28fc00d4a3994ce006a51bca55003528d6535801a9467298400d49e1948e006a4efca3d0035277651b801a93b7297400d49d994b2006a4e9ca3900352726521801a9387294c00d49b7946a006a4d6ca33003501e603c801a80ef01dc00d403f807e006a01ec03d003500e601c801a805f00bc00d499793c2006a03dc07b003500ee01d801a80af265c02b4007932e001a4c5c997131525d64cb897492ff265c4bf4937932e24da037c9c300dd24fe4e9893e9257274c495492993a624a24d3c9d3134d24d64e98934924f2764493497193b225c24aac9d912a924ce4ec8932930327744e4497793ba26da4b7c9dd135925664ee898092a727744b7494d93ba254a4a5c9db12ed250e4ed895891c7277c471406f929a01ba49fc94b00dd015e4a18056927b24f402b492b927e015a003c92b000d24a64948006924f249c0034eef871e30ba776c8471de539b63298e6c99171ebc6454c69802631a2620c03318812f8601a8be09cd300fc7344daf8f6a36ba6a7c3931a9d2b4e0498ad299ab210c66a4cad88a232b2739c7ab1ce5396e1d58e5a9dd71ec46e24a0192222802671c37f19c5314e01f8c5281db00cc076432781160c9a0e6c0890399073e04481ce817f008405f432581160c92108c0230421084e011821281d700cc0754245806a0912121c0350485091e01a824689eb00dc27a44f9806e) (ReplayFast.packedGroup 6 0x456e2d59150a2b312e42c58524a2af0ed46a55155805a009c2fa86710ab5454e006800b001228aa1fdc3fb226f24ac4c651019b62282a83bcc410c55352e014802720ed3476006800b001228ac89b80090016003451591011a3a441c38d87190106352c46889e5057a0f6c2b0c6951011127e24f85609a970024005800d1a95454615e808288e700a4013847508e604f2880cd1d2201453e35690d6a29b30bc507514b89e61e2a7f3c6eb1fcd44ee074862a9bf30f4c40183dd1bf144de2209108a203002c004800d121a11046a5d11513fd347689b844b2276352c4898d1c9a9727dc006800b0012112c50b8d4b1dea452c483871b0366270c5f59100a29727dc23189e9001a002c00e8009122228ac00d88cb1192282c50d86b30f7e452a6a5ca1713ee112c03f846313d20034005801d00c6002438f8907122228ac00d85fb1a96232c4648a0b1436196c359914b8c0e12f440c876d0c1223b4169817b11aa4526495898d07f144ee006800b001244dc225913b147a1c7c515914722060034005800911aa272489ec167227a1a7a8a3c8d11445352e0168027001a002c00487a90f661f2c50f8d4b13c144ee4fd913b226d451638d8696a287003403187f90af945060b38698a27f059c34d913d8ffe0f6a89dc00d00160024225913b13de44f4483871b14560024006800b220544f60ea8625089623bc006800b0012244c47d8a171dea28ac89e862b01ae06ec46a89c902ce440a89ec1d5070a065c231800d0016002436f86e7138644f406b81bb02ce442289ec9e913c6421489e8366a27700340058009070a112c0cb88ef08c627a44f1865701c242141b3913b120e244c50b8a2b1b1a1b9c89ec93f1326235421b513b8dba3b7a3e1c7c320bd44e62428298a26f44e443d9136a273020c43c913794460034005800911a228aa89ac66f020544ce182833ea2631b744864fb7883e3eda86dc0d701f2436a897c399195d333e4268ccea25b1924304512b88de05dc23451298b12162c3035127a24a11ac0bc81750c1144960bf912382f61822890c6750c75447e7cd80bb0c11447618d8e791121446e1978312a23321fc0415117849e110c1bd511591aa28aa889c6c5220944464698a2aa21f106c4ff510d919e28ba885c2bd1005442646a89fea20f0024005800d220b28ac881c8d31385440647089fea1ff274c61689da822b06f406b8029004e190c08a90fd827e27ba87dc42706c943c6006800b001243c287cc55513c143de302834ea1eb21847ed50f3869e1da430750f18e3623744e14e2d9c5a2792877c8cf14554376013802b21b943b62828a1ea1d73f6c50f50e9837206cc1eb50e7920a241c438886f21cb1c4404150e381ae43860de813ca18f431c51750df837a11aa86ec33b0545436e6c88a0ea1b321c44378082a1af1a644e150d58f3e0c0419e50d380c2009c015829f05460c041a050d1847609ca867c029004e3fb2866c6b3142d432e2758dd6a193192c6c650c791b627fa816c02d004e018c2ab902d0ab5431640c801aa187308410782070176430625e84b5180142fe3228d8ca17b06bc34c50bb8b8a1a7285cc029004e075407a813ca16f06c422d50b583d6078c3a381ab120d42ce0d681e6a16320941f888eca15f083c3b650ad906620c403550ab89d642a63de878ea14f13c42798bdea14b128c28b50a381c22b22850c3db05ba105a84fc3d505ba0f6a84ec3230f9a224a84dc3f3038a11c284cc367210a109449d509788a20f4a84ac8d518362ca2849ca950022003c51950918d321a7c0c9859900d52ffe1038bfea11f0fa41a6508d8e3a21f4486508b922632c2844c667015a35e2843c1af020542161b382f906d1420e271862ca10302ac1a6507f895e300283ec7e120f7012c2ab50798022004c01d507783c2051a83ac8610f3d41ce1cb8db4a0e308343e3876ca0df0ce4460506d81720462835c0b3124d41a640c888ea0cf19243144f9387563e4a832c393195d418e29884a309b1355e05c8d56a0c31d7c3b285bf0bf1417e1068d82a0bb1c343848fae9abb12ac6ae505b811a022c4495059812202546aa87609f833f041068a96a0ab07841d584928daf415404880950dae1d9282bc1e10ce636ca82ac091012a1d8a829c037006618b2828c5e1209f015c4da4c07869e301c49c504d896e1aac3034be98ce22fa2825c2f705f609da1cdc39b039611ba824c6751f15411e11a878ca08b12942cb84d8a087290c605504191aa3f5281fc933127940f639b819d0e7d40ee2ee8591111d40e60e4817d0e7140de2718628a06b035c31d501da03a073a819c31f10422242818c08d1e8940be4128c0a9ee30f7c7b8502d8b7a17ea815c367163540868108696a053255405f4f5b8e721cdc0cc81cd0bba3d6a813c64d0bbe36dc0bc873ca04b176c408888ea04708c4679502183661a7280fc1cd203b24fc4b5501b8e7a162c39c501984b61e9a80bc1830146034280ac8c71745404e3e98cbc9a670f9c6995011925e0114295500f811a022439f500d8ba6139c295500b904a290a804c0c90329401e2c68c0ca00b16542fb500387c6072c2355001896e14b27ffca75001e004c00889de9d6b193c5c0419f8d663ad204ec19f013a054a7fec1a1033604727fdc1a50dce2f727fcc7b10edd3fde35f89b9925626e27fac01113a5)))) (q (q (q (ReplayFast.packedGroup 6 0x34005801d001200ac33f8469062a0b3414b82691f7a27cc373829d0c521f6c27989da81db347450189fb01da27fc20d83df1a5a06f48c240ed93f6003400580091de627bc68e8a0309c6285c6fa80f72316282c03e834500c2017c8b981b10366069c0b389c30d4603b42138a2f120e243420b806100160f4c161918990c62472076cef313de462468e84e31bea03dc8c58a0b0c8627ec5018381142e30841a28029004e04f41db82671f6219d450381970c4a0d9c0768364a2e7347450189fb07023bcc4f784e31bea03dc8c58a0b001a002c00491890c86285c7d88675140e065c31283450052009c8c88419037211540d5836706ca28bc09e83b711b2099c4e186990d423084076d17307d603b28c8c3451a3a018402f918f882e0f528c4cd1d1de627bc2718df501ee017c0148027231146365e1878aa21f347450189fb07020034005800908d634b41ee910ea317017c01480270cde462609f90b30c75461e8778a2e9beb37d48af4f958fb21e7a6facdf50012003400587152209269e1c08d5a92bb0af41ed495ba07e0112293c93d09f325c410940ed93d2278c00e80ed12b625747cd8c0b126a269c2ec8f95096e12c402289230a4e08fc2d984f8a30b18942718a171de627bc4fd8d1d14060e044f48029004e00741b380d7027e19bc505834b069a11ac2349173059a02640e18f9b12b603b28b9c4e3142e347450189fb070211ac0e184690c4a3bcc4f783450052009c06b8115027e04f433a866f076e281c5058267184203b44ad834b06ca254c16681ef1b12084a6facd1d09c6017c0f38625142e3bcc4f789fb14060e041a289e900c20034005801d001228ac20b83ef22e637d432186750cde281c50586b3184223b41a58fb106ce11ac16a81c30c0e03b425b8c0b12b537d668e8a031de627bc4fd83810052009c6fa813e89c7018402f83451a3a105c8c38a2f0012003400584e3147a1c2c77989ef231245cc8c2511990fa44628b9cd1d140627ec030800d0016002420c841b13920f4c8b9890ca31319cc014802703ae03dc09f518593f6347450183810012002c0068a2b1de627bc2718a3d1bea0fbc3398029004e46128c3cd1d14060024005800d14560fbc77989ef09c628f433989fb070200a4013842706ce035c8c2d0df027d460e1838802a30325ec122517d870237d28b6c31108bd45a668e8a0313f6017c006800b0012106420d8907120a272438787110e0a45a28b1c05f001a002c004870f0e221c1479e80831386237447089e51392308e15e8c229fd3347450189fb00be003400580090832106c4e4890707aa1d563828f3c89c745b450589fb0c4a1cac77989ef1a3a280c1c087550cfa281c8ae8a2f22c63ec469d8fe908460a5c23781cf12ce25a449984e29a770e0469d4fe99a3a280c4fd838122da282c006800b001219243128ef313de1d5433e915d145e458c7d88a0713d2278c8be893117ba139c314862d0b5e039c292852b096e12b40228fe922ff45ec1a54fe993d2278c00e820984123fa28becd1d140627ec1c0916d141619243128ef313de1d5433e915d145e458c7d88a0713d2278c00e84e3125e24cc49d84e70c5218b42d780e70a4a12dc256893d12460fac101834a9f630fb47d844e3801a002c00484e322f70fbc5155163940e00343d487b90f96287c51388690f3a143c3879001921e240a271c649069a0d2c05989e913c60074271892303fe080c022900089c727a400e84ad09c6181c29285290b16458c022426f862a08c4013802b0f5209bc14e89f2a2f31bdc8bbc4e70c5140066059129200145d62359171037a04fa696c381083634b28b9c30b010621e4161517193f6189468e8a0307020034005800901ae042c0d78367036a106c887c3d513911d56006800b001227ec3128ef313de34745018381068a018402f8029004e28ac20b83ef0eaa04fc06b810b035e0d9c0da83d5221d1d5677989ef1a3a280c4fd838100c2017c006800b001206f40eb846b0832106c21389c9145e0f541e9816d0e0a2434483830b0eaa0b0c7648082a2df13ac67d85250dba17443ad516d9de627bc006800b001219e4515910122b31b148815101805a00a43114ef393f634745018381001a002c0048ef3142e44043508a2b22d628e48888a0f0cae27ec7798a1722021a84004800d001634745018381145645ac51c9111141e03841f790810696309c1b3908506d210940f786a12222283c4f489e3005a00a400e8623118e19dc50d8a07041e1f148418923124e2f7449e84e722b1444601680290cd6188a7eec701196e190433884e11fba281a880d1011de6285c006800b001227ec68e8a03070227a44f1802d0052007488889c30d8a28ac31183ef0c8619dc33588c7140e283c50d80e111da42c41a59081184e0da4841882322b707bc6005111801a002c00491109de7003400580091de628aa803c6df1dbd3bce006800b001227ec68e8a0303961cac1c0834513d2278c030805f003a0fbc613841706963b6c69f84190836108c21289c907a60f5480386b71de6302c0b38bdd22b63d02803c1cb0cce27a44f1801d1b3e23b439f85af200d45ae1f78cae9fdf1b9c7f751699e7a020c18583daa2cf2064476516594360034005800914463c564098f14a2c7082460551618b861e9a68ecd1d22bf28bc8aec8cf22a5) (ReplayFast.packedGroup 6 0x2c00480ed13ee353450b88cb141628ac3598d1d140627ec08a8427145e017c01480270dba42cc6cf89ef11a604fc4e187151e1139f6482890710c643648788a229a8f0024005800d1456285c20c8a03003624748b3890708ce351a6a6cd1d140627ec08a8427145e0024006800b0836272420c80ed13ee35344878a2b0036232c4648a0b143620643df875511a237d44f247558012003400589fb1a3a280c20d89c9084e28bc20c805f07ba11941ea889110821d544864df5801a002c004916322ce243435086ad10f221ec4e191410105353608a89fb1a3a280c2139169145d24d638790e4822b0454306cd1d14060e2c4fd411793d2278c00e878f0f1a16d45ee8c0b097a1dac2c98607022e183208ac9fb06ce035c07689f71a3a280c02f8029004e00340058009119623245158a0b1436045450b86b30cb642c444c8a3d0c761b748598d9f21f922660768d1d140627ec4f4801d01c2039c8938e5f0c12138e25e8f650179045607689f71192286c4658a0b0012002c0068a2b13f60d9c06b83651a3a280c4f489e300520074015811508d611bc1ee83f307e209bc1af88d3138632dc50780e101ce27bc1d989d3046609a4860876e822b035c0148027001a002c00481bd022a04fc4ee80e1021e28f42068cb713851036356860881db03b44fd8d1d140610345178427113103b60768e7d1a3a280c4fd840d145e109c2718ef313de0e0402f8029004e0d9c06b813d037a37d40f340ed8c8603b450784e3142e103451786e91a3a280c4fd842707020d1488783b711f20d944208629126a13843c48d4d143e0a4c3d0510f881a28bc68e8a0313f6109c871c38119e139f668e8a0313f610345178427070233c487181ab1de627bc0138029036a04fc321813d00fa347450184e301da283c4fd840d145e109c50b86e90702018473e833d052623e41b2862910821e2427087a1143d39f687181ab1de627bc0138029036a04fc73e813ca1c7347427180ed081a3bcc4f7805f0052009c00481e70216117c09f813d06060c3473ecd4d126b281c68e8a0313f61034517842701da138c49a4d4d8c8603b450784e3142e103451786e91a3a280c4fd842707020d14013800d0016002401583b7053a1f6c4ed88f906ca1e243144935926a19fa3c9c5df11251036004800d001610344e484e31de627bc68e834500c2017c01480270f26226420c8d4d230a04fa6a6cd1d01da283c1a2806100be105c8b8489993f6138c77989ef1a3a280c1c0805f0052009c1b380d7221e04fa3c9c9fb01da283c2718a171a3a280c1c08ef313de0d1473e8a0b1132099c1db8d4d0f26108c11b83648f27347450189fb070203b450784e3142e193c7218fb11a760024006800b081a27244f489e3003a2f747de8f9b181608cc894836506d21e4c39b4d4d8c9e00a401386e71cce438c6c8489993f6003400580091a3a280c1c0889908460a5c8bd8468913327cc68e8a0313f60e040768a0f09c6285c006800b001239f45058fb11a7622641b3836501ce45d46a681ef22fd353632789e913c600747de86e70c52429c2768d4d048945d61f5834b13030b34234489981da138c73e867f0a32347450189fb0702283c50b800d001600243278a0b1a7610344e489e913c6007420c917501ce0d8c3c9862909c246044ed90a709e62f744c09191120a00b4013802b1082368c3d487b30f5a15545138a1b11321e028c8ca17001a002c004864f140628ac48e83ef0d662344443834b11da181c10382030b22209a8c0ca17005a009c006800b00121f6c2aa85d10e6e45de3598a2a8f4b09443d2479388320184006800b00121b7436f862713861e4c50f890d223221fc439816705860f6a3c9ceb90f2545d668e8a0313f60e040768a0f09c6285c3278fb11a7627a44f1801d06d218ac31686df1ff61b9c4b0894902aa26947f791750c0e12745f084f6a2eb27a400e872f1f360fac69f834a9fdf02cc04f4e7d93f6347450180ed141e138c50b864f070234ec77989ef13d2278c33d8a07126a108c8ba8e7d0002039c1b4862b0c5a1b9c2759181129139f632789e913c639f47fd917717b939f630089e913c625348c98fef1cfa46428c9c1c908ce02fc1a65191929a1804006800b0012380405f918fa2f60d32700c05307da0d34238817d1c020c9a8bac3451a3a099c1db8009001a002c20689c9126a10642718ef313de018402f8029004e45d406b813d230b079c0d3918ea2eb24d420c89fb01da283c2718a170c9e3474501838106d208ec50f862b0dba241c4868869123945ce1ee83d4926b27ec2718a171a3a280c1c08ef313de0d1402f8029004e0d9c06b8d2d126a099c1db813d221f06f40f381ab1beb069c8874d2d87da072423549359a3a280c300800d001600248bd80ed141e27ec68e8a030702138c50b864f06ce039c1b28d3b1de627a44f1834d126a11a2206c9fb01da283c2718a171de627bc68e8a03070227a44f1800d0016002420d83df1a5a28e420686430cf6281c23581c903860d2c1a6836506ce11a404c8269126b09bc14b80bf12a2255c49d8935008a4032696cd2d081b34741a2806100be0f042068a0307be27ec20d80ed141e3bcc4f783810052009c8ba4d2d9a3a280c4fd838107be0d2c0768a0f08360d940f782311a763ec42718a170c8a18044f489e3004e)) (q (ReplayFast.packedGroup 6 0x3b41be80d7001a002c0048a2b118e282c8ca8a0f0c9218b427087a710e6451a8cad15b01da0df408091190f4e18d4486515b8832003400580091456045400d88c913be456c8c28a03072a0fbc8ca8f7f13a54656030917101da009c01590d306da0a728b8c3030681456e20c800d00160024076915b218e28da8adc00d0016002451581150036231c50588c913be0e541f7846908d60c8c0de89f30faa1f844ed8a0722b628f48b8916b13b945c60768029004e03e48b8515b801a002c00488c71416197c08a801b145623244ef83ef072a11a419189f308d606f40768029004e13ac31680d722b627bc8b8c3ad0279456e4638a0b001a002c00488c913be0e548b58a2a822b45c4507800d001600244638a0b0c92456c4ed802b005a04543c087dd140e33ec36e8a2b01da233c46a8a2f1392464e2289191921a226c483518581da431e223843b218d46061d5917f81f2331a8bdc0f90ce632da8b8c0090016003451580ed11a6234446a88cf138627944e48a2f0e2a218c8b4c45112190456004800b001a04528adc00d00160024515802d00561f443c0882b228d453622b84590105443e1be83ab020941b60e5906ca1fb0c3c12f50f190e628ba7ddc62d141d3d8e118837c9ceb097c1be4d69868a280c006800b0012274c07682311cea10646b44e7581da0dd41be80f9077d35a622889ff07be35a46934bfd92222ff2709ce3b0531381e1bb8cc7088e431a6a6ca070052009c50786830cfe13ac0f08d1d9c0e18b25fec447120927ee2238a2e9133190c006800b0012283c77a865722ae27ba3aac979048509be17c826e8c1b07bc1a5446797fa090a137c2f308d10456415826e81db03b44fb811521e109be8a38a2a822b003400580090eaa289c23389fb0c1a03b44fb8d1d1406009c015889908d211ac18a8e1313c2453450781150fc63eec15182310766353208acd1d14061834233800d0016002408a8643113211ac70989e1229a283c887846904de0b444f489e3003a274c87e8317141639d47b189ef0cfa285c0e1915b129224f4373858d0b261cda8adc00d001600244fd81150c86183468e8a0308ce2264235826f08d20b4470989e1221e453450789d3062e43f45058e751ec61f1c07689e3003a24cc4aa8031017a182c3b484b504ea08cc4934f6388ce27ec08a86430c1a347450189e913c6007407081bf1dbe0dac31685b3046624ec7b18fd6a29b045468e8a03001a002c00486750ce227740e58a16a21f119c4fd800d0016002408a860d06ce036407389ef0cea28f273ac1150c8618342338d1d224e280a137c00d0012002c70989e10c1a34745018467113211a418a8755144e443c118826f1f7639d44e94fbb804e00ac3f1829c9c271f148a68fbb1ace384a7ddc899229a1f143068d1d1406119c23482cd0ed9384e3068d1d1406119c44c8469229a443c17987c508d61d544f4801d1c2605e4605898721fa0c9c50582691f754536306846713f60d944f48e130b2600743068d1d1406119c08a8643113211a4168846b02f2302c4d989870f8a1d5417990fd064e282c13684bb0a5a14a439a913f8b5a1792709c00d0016002470990fd1471443e4fd860d08ce0d9287ec0ed21d7232c4fb4e139c26045244cc0090016003451588e7113143360e58d9f1b0b1cfc2d785e29133347450180090016003407689f707ba28ac1f883f31196282c4fd81150c8618343aa8a2708ce27a44f1801d219a233c4688d010c12181c1b38365145e27944f084b5097a02644318d85127a285c4938899047e43ac51e50cd8012002c00680ed13ee0f7451588cb14161acc50b8d851a02281a6c2c0ed13ee00a40158009001600341af8755144e27ec08a86431a3a00b401386710cfa17d450789dd077a03843f18d850c591d5623389fb001a002c00481150c1a1d5450b90fd13c219c433e90cca1fb03b44fb90f1001a002c00489fb022a1d5450b84670c1a3fa451c86790cd643368a689dc9fd30024005800d1ecb28ac7a2c8191a011d56006800b001228ac68e8a0313f6045432184670c1a03b44fb89e913c6007446588c91416286c35987bf1032459c85883f30eda1dac304836706ca12d425e809922b5119e006800b001203b44fb8d1d140627ec4f489e3003a108c2128a2b1eca0fcc1f884651192286c233801b0f7e20643aa88951e8a285a233c0ed13ee3d941ee88cb14160024006800b13f63474501841b1392109c517841907a6119c08a8643145601847f48a170d661ce436e890d10e2218c1614fe99eca0f7468e8a0313f6109c517890f1fd13d96006800b001228ac7a08f65144e347450189fb084e28bc20c80ed13ee218c482890d121e4334878c8c914354336004800d001603b44fb90cd21cb232c51c50cd942e347450189fb084e28bc7b28a2710c6003400580090836272451584190d6623b46a388d310160f544e1869510013d96006800b0012347450189fb01da27dc20d89c91456109c5178419119623245058a1b1e8237d66fa90cd22cd3bce43c887b227e020a6a6c9dd01c20daa6a3c3dd001a002c00488ed22ce2344469880b144e27944e18863121a1c6c38c808318460af434a8804822b353450b8009001a002c4fd8d1d140604542138a2f083203b44fb88cb119228ac5058a1b0d66196c6a38ef3121a218c7a04ef3801a) (ReplayFast.packedGroup 6 0x431c0068009001634745159119221a03b42289108a23300340058009022a23444f280ed119e28bc1bb83751e1a08c4483890d121e21044398bc30f1a276a863c00d0012002c68e89dd1196277c5018a170396431c515847301da0fbc235841906ed431e50b800d0012002c68e89dd1196277c50190c7083228ac87ec3ef1db5435e22889c8a18f03b4004800d0016232c68e8e13147a04045158e8d80160024006806100be105c86b4e1380160024006806100be189408281b5035e28ac20b83d52211347608a8a1b0016002400688cb13be280c23980ed0052009c68e8a1f1c2619e471d813d14560fbc8638e711d19431e08a8a1b08e603b4013800d00160024015841906e611a418a82991d1b36d44e94e3b81da017c09681e703560dda709c00b0012003402f8029004e384a68ec00b0012003402f8029004e3474709c147028644040d4911303cd347608a8a1b0052009c33c867b0cde281c50784eb1cba08c468e80ed00be04b40f381ab06f511ce006800b001211cc51c88cb13be384c1ca8a029c270034005800908e628e41bf88cb13be0e644f7839713e6045450d80270056431c4ed87ad1c2638ec14c82310f1e3a3433d866f140e13ac5074e8d822a286c006800b001211cc51c90c713b61eb41bf88cb13be0e5c4f9802700560e644f78e131c760a64118878f09c243f450b80ed005a00a40a390cf220206f450786a109d61cfc74689e09c7700a4013833b091a38ec0a350c786fe0034005800908e628e446589df072e27cc07690c71ce1384e006800b001211cc51c837f1196277c1cc89ef072e27cc08a8a1b004e00ac3d691190cf619bc71d8a07141e0cec2758e12a2330024006800b08e628e41bf88cb13be0e5c4f9839913de43f450b80ed0052009c0a390cf220206f450786a10e721b7437489f1145d38ee08a8a1b0f5a1e0c013802b0cf619bc50387e5141e13ac71d829ea1fb19e48ab50f981da0ddc06b80f91c1a283a873c00b223243f24fdc6b30c0d24de43288008bcb009c015829f0462045450d80ed001a002c004801b21a639cc4fd4473822a286c1bf80ed00c2017c014800d001600240158473142e1794501839513ee0d7c51584130d66233c51784511a8d17962398a170bca27bc1bf80ed126e431c07690b9001a002c0048a2b21af234446988d5119e27944e189c9145e0f4c779cbbb22a138b61bb80ec926f00340058009145624dc1ee8115143603b4030805f0d661054476843b119e20645178a27122239f249bc00d0016002477945e586fe00a4006800b001200ac1cf839920ae28da239c60106fe045450d80ed00c200a4013800d0016002401590d7144e11cc4ed87ad0bca28dc6a689dd07420e644f989f7067643741af82990fc628ac1ff8231049e281c46882c10f1a38b468045e5822a286c3d68a270e560dfc014800d001600240158395073a0e7c4fb89f313de0d7c51583dd21ce1f8c5038d010976208c87c878b0a4a14a42d885e5008a24dc4da50f981da0034005800909c213ac51e80f90ce618f2873c0ed005a009c006800b001200ac151829f062a0cc4118878f09c243841bb80f901ea283c04184eb0bda43e2870c0ed0052009c20c837321c211b2239c37f01da009c015847314060e744f987d904a60a7a239c37f01da439c2218445010621ac23989f30fb24372239c0ed08861114041837f005200ac1cb83a113ee27bc7dd835f06e611ca873c91501da0dfc014800d001600240158e7113a60e5c87389f706be28ac1ff8f0ea1af0dfc0768029001a002c004802b110e435c50f9143228e39c44e9839720ad451e443918522853eee07683790f4e035c270850d1f75450e1bf80ed00c2009c0158a03073a27cc881c2531ce245c414c50d7822a286c1bf80ed00c2017c014800d0016002401590d714060e544fb835f14560f7420988d1119e279451784511be9435e300837f005200340058009005635344ee839920af27dc1af8ef394560ffc8844d4d81da009c82b8d4b0cfa353208ac00d001600244638a0b01da009c08a86610cb619244f78a17147a415c7798a02822b00340058009145604548864df98d2e27ae2e68800822b002c006800914563bcc51b811522b6231c50588c913be03b44f588d111aa27944e48df921ae020c72d8ceb13b9435e004800d001628ac46889e522b62eec8814df990f60c1c6fc4ef3822a456c006800b001228ac464806100be118c20b915d145e234446a89e51392234c1ea83d31386059c1838083177721e438c890c93d704548ad88c714160024005800d145603b4016806300561a8435986ad142e270c382890d13d61a6434b830f0b8e06bc2be914306ee21cc3c0828704bd0456004800b001a28ac886915b01da0dd41bf837d001a002c0048a2b118e282c46489df022a03e44ee80b90cc210344e18715120e435c489916b140527ae8ad890d13d6018402f800d00c61a6434b8bbb0b8e3bcc2be50d7a2b62434006800b001228ac463805f00c61b6c46a89c911a23bcc4f24115801a002c00481150036456c0768375228e276c1be80d7118e282c0168027141e1924316862b09c213ac36e89e1121a210486b8105075604cc1d68a030aa6274c2e8909ca1af00340058009118e282c3248a2b1192277c07680f5035e277405c8ceb081a1a8486b5147a2b6))) (q (q (ReplayFast.packedGroup 6 0x33b608a8a1b0976002c004800d13be0e6c076806100be105421d8e71126b370c4e9402b8d42017c014800d00160024015835f07fe28ac0b5914e8bcb1d5c50581151436281c25d800d0016002428f87a9126a283c30386a10c160e6c0768061005200ac4ee86830bca02e44fb835f07fe28ac8b28d0110162064513891522de287c12d87970582200a657cf0f145524d650387571416147c3d4800d001600240768caf06ee0dd408080f913ba045450d84bb0736017c014800d001600240158ced13ee0d7c1ff8a2b02d6459449a8d010106202c68ec30f230533b608a8d57143532be8c2839a926b0454006800b0012459465389c30d5a181a3abc51f07361d5c0058009001a04540768a2b11aa272421d837511a6233c4e18a2f0e2a24d2511ccaf01d91d5e1cd80ed0eae035c703475787361d5c6768a1701da42e4006800b0012283c28f915d145e111c1ba8e031446270a676c6791a95288e5038a2301da1b7438c8e6d0106096c50f4a2381da111c08a89348eaf003400580090a3e04541cd80ed0bca1d5c78683731456443449ac907121a24443cb87e48eaf0e6c70380ec8bcb03b4004837506f21114082451f940e0e6c08a8a1b01da009c006800b001200ac3e2851f13e60a7c127825321ba08c44ed801b1ce639742f28a2f09d61e341bb8a3d10820404041871d1219147e1cd8029001a002c004802b20ae281c3ab8473022a286c3e2839b041a24d43b6811514360834006800b0012202c28f8a23102628aa28fc009001a002c08a8a1b140e12ec51c87c501da33b44ed918506ea08c472e851f04e933b650380ed001a21847cf879f046209cc13a8315008639a44f78caf8cde433a49ac1151b86286a3abc11514360034005800900361d5c006800b0012045450d87c5003624d451c88cb1b8a277a49ac1151fd2286a3abc81914550e6e08a8a1b001a002c0048d1d141624d400d839b1eca281a1cdca03001a002c0048caf126a434c4e980ed1c7628bc1cd8a0f0eae13843168ced01ae287c1bb850321c11d5e006800b0012006c191811514361efc016802700c615542ab85d1112a4274405880d1082279471f90e10bf61d5c4824e3f81da018400580810b7e16ec486880508a20b021cdc00d0016002400d8323005a009c0318e7d0aaa155c2e886710cea427450b85fb13ba21041cd85bf1c7d39f608a8a1b01da0034005800909c2140428290e113b60dd41188e5c9c77280c006800b001232bc49a801b21a6274c08a8a1b1cfa138471d8a3f21da28f273ec02d004e15542e8909d1082211c3ce8a1e9c7700340058009126a006c08a8a1b01da138451f862d143e035c281837720da43e26fac5d10aa924d649a89ff1406002c004800d1cfa277c1ef811514363474505847301da3f2c4f08e3b21f20ddc1ba8a59069a27cc05c824f1bea27ba87cc9ff1406002c004800d1cfa277c1ef8caf022a286c23980270056106483989f305460c5423450e1a29a03b273ec06100be00a4015841306bd38ee657800d0016002401680270bd6155427085010a06283c67689da926b32bc0168029004e00340058009005624d41af89df1c7628f47e589e122aa285c73e906d0bd614042aa4e7d9a3a282c501847301da39f41bb506d81da113c22680829f9732bc006800b001234745058a03022a286c076802700561f1425d8d1713e60a7c12982a313b60c5462a860b01720d244f790e121f138ee49a800b00120034015802906be277c65781151436347450580ed004e38ec50387c51a2e27cc14f825313b613ac6764e3b9a3a32bc0768e3b09c218b467680d7143e0ddc1bc825b0a06113c0414e3b8c4a282c076802d0052009c2aa85570bea17ac3408e3b142e04f406b80f521b63a3c04186dd145e21c4226890c99db045450d80ed0c5a397406b8cec9cfb03b4006800b0012035c07c906d13b924d6006800b001228ac49a910c9a8f204c51149358012002c0068a2b022a286c68e8a0b01da114449a8a170d66351a6fac0f5010524d64878934995f00340058009005600a465789f706be0f7408a8a1b145623444f2805f00c2104c68e8a0b01da3f2c4f088d3119e270c517845106ea37d451387e30fae218c73e825f121a3c4434a8c229f97045450d84bb1a023eee4728606995f11cc006800b00121ea408a8a1b1a3a282c50189e3003a32bc5138fbb13e61f8c3ec8a0713b612ec3b58c5505aa081c30580b3017202ec7e5858d0b2612c4296891f125e01127e5c9e913c6007460589391262247c02284e50a513eee3d48115143600340058009041a345c4f087d713b63fe425e8e2d896a045450d820d13d2278c00e834f1c8602e47e54d17822a345c50d4caf88e6003400580090f52045450d8a0301da221c65789d30fce0834191905f14b209cc4f289c904620dd4227844d010621d47dd4caf910e11cc006800b00121ea468e8a0b022a03b488189db0fca32bc71683752287045450d80ed001208c4127878d1ce62104517890d0dba06dc86d80830e3a3c32657c00d0012002c443910313b6045450d8a0301da01840148027005610648b8829904620dcc7398a2f08a227fc1ef8caf08d627bc0de8d42a20703b403080270056440a49ac0ed08a224141ba8907061e24d288cc1c31819431e22889049a3b002c004800d218e347488991109a3b) (ReplayFast.packedGroup 6 0x2c00488cf11a6235451789c31392114466190971776059c8a841118fb23312041c009001a002c08a8a1b01da00ac2398a370752274c106834b001a002c0048a37145600340058009005603b408a8a1b0752274c3e3820d11ce1db2031c009001a002c076802b00c60e944ef808314060eb44ee8111141611cc8b591528f2f13ac138c6df0c510446004800d001644140888a17001a002c00480ed0056018c1d289df075a27740418a0314560fbc76d841904e21e5c5078e13001a0024005802b01da018c1d689dd0106280c0e5811514361eb4016802706fa08c41438e5d0f1a138442085550ba21cf436e86e9121a28ba3cbca030016002400689df142e28ac1f78edb083203b4746866d02021c5c31d42718106280c0058009001a03b40158063074a277c0888a17075a277451583ef1db610643c182711d1a01fc08085878e2e0dbe288864084e3281c0418a030016002400680ed0056018c1d289df0222285c1d689dd022a286c51583ef1db610645078e1309d63d8c72e4111822a286c006800b001203b401580630f5a0e944ef83ad13ba099c0418a0308e60d844f489e3003a04448889101141e19dc50384eb1cba1e2c17d8a2b07de4204306824312f225f4491908318ca33ec0d1806e8223003400580092225018e1b78a0f001a002c00489d30106280c08a8a1b005a009c0318a1704e2180408889dd0d02072c68b89e10b0e18a4755873c8b0f0034004800b022a286c4e9836f141e09c408889dd1a2e278430080630d02285c3c1802d004e1b7437486df145e161c27085530aae1f9c459889d120509c6004800d001628e44e98083140600ac2398115143603b45158271074e277c318c20d062f0fbc1a5427193fe00aa135cce90871018e006800b0012018c882411781be1bd43154111822a286c006800b0012274c3d88083140600ac239811101d9018e08a8a1b001a002c00489d30f62020c501802b08e603b452c8a0b00c604461d389df20e208343cb406386de283c08a8a1b0d121cac006800b0012274c3d88083140611cc4ee8c650b0e09ac3c6811701be0c5c031820104ea09cc08882710c121af45154317908221644258a2f144e09b63829000822f045450d84730106280c006800b0012274c3d8872b0d122774135831d06de283c3c688410b0e319431586dd04da0c5c0e2811710b2212c5179001144d0c7618e820b04e50c5e1b78a0f022a286c006800b0012274c3d88083140611cc4f489e3003a046408e80b7015a09c4237827305fa08048534271822a286c4f489e3003a0c7418b82711fc21dba136c6dd01da00340058009037e1be40d28a2f08d6243431890d684d7161c1b78a0f022a286c006800b0012274c3d88c650106280c2398239046a018c315826b037e069408e826d08dd09ae11c823500c6045450d87b113d2278c00e8bdd214e25dc05686090c16347408c84bd04d60714360902f0ed9018e4f489e3003a018a2c3c36f141e045450d800d001600244e987b118ca27a44f1801d0c5a39743c580df01b608e47c48bdd096a12844b7876b0b0e1fcc2b24d1d822a286c30584b50f6227a44f1801d0236047c06f80db038a3e2413a827704160c5c08b4d178f6213ac25d8e1c94b31b14880867913ff232c1df436f86de457a3cbcff91a2e16447164757801a002c00486b321c9179608a8e2514350dbe883836f01da0034005800913a61e0c22887150bca243442090d90036020c501811514360034005800914562064737436f93fe236c51784730106280c4ff8631001a002c004802b01da274c883879713ee0e9c4ee81151436232c50587b10f06017c38a875714b2285c3388a0700863f741b78101120e05ac3a7869894b30034005800913a6072c527846b0646106451385e521b224323cbc083140627fc08a8a5914351d5e07687150c6e18ec270836f1d721e2a318c00d001600241f18a2a8107045450d802b01da0034005800907460ea44ef89d320e2020c8af45e581da002c03e81011ce90e6e080837c810703b42238115143600340058009145620644098a2713ca2444612406381be036c853402b873603b4015915d145e111c1bb83750bca1d5c0318905120e06dc8734063846203b42238115143600b4013800d0016018c00489111226020c4ed825f1cba02042708630810740b450b80ed005a009c031825b010624343cd887d0c6317ec2aa408381ae00340058009036e18c468e80828eaf0e6c076915d145e111c006800b001217941bb80d706ea04543ab891112261f9c50b825b0f2e24340db8083211a347638c8a0f1c06270a3abc39b01da45745178447001600ac2f283750eae289c3eb825f061e24123abc0ed088e0dd408a88870fce1e5c48245e5822a286c006800900160e6c076915d145e111c73889db00561d5c00d87ab06ea08c41bb8e5d09c217943c647578fc643722f2c841022a286c3d680ed049e01840168027001a002c0318009110e450c421883f1472279448681b7010638fc38e85530cf63c3228fcd1d04bd00ae08a8a1b001a002c0048a070eae282c25d8607005645dc50b402b8eae282c006800b0012147c1cd85e51a9a287c0158a2a99db05ac34c402b8736045450d8a0709761ea430380ed217200a401381e1027a436c36e802b19da442408a80ed087639c482a89150fd9)) (q (ReplayFast.packedGroup 6 0x43c632d8606a0f31b7436f9078a1db05a434e50eb8dba33ea6f3c0950126202c4098de6a1cf218c5504d0d812602446865059951a1c2c82c50e5892e110420a50db9df6097286bc84110e622444078aa09bd318941b090cf1bd2118c1db8aa721b618941b090cf1bd2118c1db8da915560254048807300e201d486b875d21c31c1486ec8d31521436e4658aa7152a016402e8a890db6436632786250122023c039807100ea1acc30480a9027e035c085862b1c06029436e86991521435e3c188c9189537a63128361219e0dfc039807100ea0ecc1da8fff150237a486ac3ef154d37a60498091011e27a41a681fb01520a746f4813ea1a70fbc1a650cf8122023c038909aa187192431650bb89c23e7a85cc093011e094c1d682a0a15b231c544484f8866213c47c509b828e0514050810aa123202c45f50798d2e2a42836c8d9152141762ac90a50ab53a0e04980911d05415e41884cb1002172c2545055887641540c18beaa0ab2324032843b07460d7c1ba83d307aa07dc0c0822904f6123a7e4c33b11793a363ea8e8c84030da407380e106ca06843c684eb1cf2429c49d8201125e3f22817c8f50df540b632f8d88904f23443598607184202ec41388ec9fdb0afc4034fe9880a101c0354fe1925a275a60fc7f905d2307c5114fdd88a621ec4864fcb880605840ca4fbf8e2e059434c4faf8b4e064c0354fab830205b27b2c5f50cee1d6a7a3c7d91e7b09443cf4d679046359a79dc4ff0f453cce22589069e6321fc793c44912093c4e4c483249de729e4008800f002628d2755cb491666395458d4e8d8fb220fa743c56f100d39f62fa89150ec939d601280230ee139a63cf879d09fe096401f49cd872a0fbc3018c2111a20d2c7dd8fb1104f0b542f2859100ae27344134e3fa1761a6271dc6451c39277653780110026003c4ee4e2d87020d9270ec1c90d6a1ce2709c18f01a1381e4218afc9ad330b45bc4d578642303252cc20f14b1353624e8628801300248484d4b801241726a3c00920f1347600490ac9a2f00247d74ce980123cca60ec0091e8d01e6004807897ff00247894a6b80123cc2530c00914c101de00480768077002401d407b801201ea01ec009007928be0048f26807f002401f4a27801229aa41dc0091075288e0048e86928f00244a3406b801201aa50fc0091839286e0c9818707ad285e8618608941f169426c4a0b8cf604fa503c5970af50d06171834094070c5414e49f7872a0d324f9c2db058127be0c4849493d30e141a548998df210ac47c460387de23b22f2c4bd096a2ffa239c009007a00fc3d487ad13b621843d040ed805a00a403080ec822b18b42d9862a80531db4521802881db3e245ee827305a2302a030c2391f7e1e3202fc0df0c56067408c402d841600a61008c00804f0ea421d8e70803b081c1a7400d87520dea005c0e102310026076800d0016002400e802d13ee009c1d389dd0cc24392013c02d13ee007432180ed0052009c006800b0012232c50586610c9227bc7f68a3c805b0074016837f0c8603b40148027001a002c0048395072e0e6451b89f313de3fb444c402d803a190c076802d0052009c006800b0012017c32f86610cb619244f089ef142e28f407c813f00c2287c282863f00c71d2c2a94061822a286c006800b0012007402f866113de03b43218649147a433c1d689d3041a17943018ff880bf0024005800d003a28e4515864322024564076800d0016002450b8ef50cce27bc51180f90756462a015c87722150076004800d0016461c004800d0016045450d80ed005600744f783a713be0eb44e9820d0756280c3e38d271392018c50f806100be11442398a2710d224345158417212e330c79e81b313d2351c3b649e981da11447794473801200340058115143603b4015801d13de0e9c4ef83ad13a608341d58a0308e61f1c69389c908a2018c50f832320be09cc4f282311ad221cc3d3837d141e243427080d70dba18ba4f1c4190eaf21cc48240838b62178200ec00d00160024515875711d2352c04189f70eae232c505800900160034515802b01da0e8c50183f319d2045450d83a513a61f1c4f489e3003a1db43b58609040212f425a80ad18011d5e004800b001a28ac6748473005603b404189f7022a286c1d289d30f8e0e8c5018063143e27a400e88d113ca345c517909b149e1d5c40c88230ed234746058a071366010c7d5913f0a511d5e3ab88cf21e134760318a1f01da00ac04189f7074a0e8c08a8a1b00c2202c40c8a2710c21f5c86a8d1c945f00340058009145600ac076808313ee0e8c50183a513a623444f28063143e0c8c51388611a961d5e076800d0016002447688cf11aa1d5c51789c9142e11448b1890c9a97003400580091456045450d8d170ed23eec51c808321d5345e0318a1f001a002c0048a2b005603b404189f708e6045450d83a513a61f1c46889e50eda202c40c8a2710c2345c18a876f1a3a281c25d90e49a3b00ac076808313ee0e8c5018063143e1f5c45f85d10bea285c0e587570e7d345e08a8a1b0f8e003400580091e7609cc4f0823118f533a6006800b001200ac076808313ee045450d83a513a61f1c1058a2b104a1db252cc3f5069527fe43088008fe706bc082408380120034005808314560034005800911a22794030805f068a118c20b80ed001a) (ReplayFast.packedGroup 6 0x1b743718a9121f343e434c515d8b26163439f51599b8629c20bfc17f18154536169876ca20f1ea43e3914ca0b3416411650f98af240ba871c5791a213a3e3228e8ea1c307cc11450dd903a24e286bc91b1181433e1ee83e31dba29f282cc093011e0a8c0f982a0a05f01c402c902f002a0afc0b5502f80e6016c4db81690581382e25385109c0b34a40fc4d09848a341e0f7876c8e8b19bc31d46d79a0e3422236cdab154e024436b809508da2a243a28a850cee441c3ae4dfd82f211aa492c0a9069a033c53a48eb924a0c9a3a2c8eb0e8a2a9c4878ddc9b0f273c49c48eb95462a9c3e588eb08da2a24395808500e601c44f380751196231c7ff8a99072a0fbc8b38a5911a6359c1a6817d1fed23ae3a29159154d1d1636b8aa7012a02443b08e050e0a377236bc46d15121b14702446d954e11b46ee46838d7612dc303464b8122023c02c8147028a028406a446d8c960434553809501221a0c487891315462a046fe8d870dae1a8435e86ad0d7643e43ae867d150a1f2c3a28a9d11d63644316811509c2382c0d2819d08da0c8c53890110462094c53c838b06d511b686b846d08de433c4864e0b91de2a9c3958e2b0df6435c4de890d083240ba475c745153a1a0c6fe8aa70c96361c4878aa301221b5c350809521f21d7433e8a850d5a1aec35e8913150223bc086872b010a279c47588411bf6243420c8e0b1c5640bc4de86fb0c5213843ce9059125625ac0e7846d08de433e1f1838b14fa114453c505987e22084680846915320e743ea8a70a05f2a9c395808513ce259449c81cf07e211b2715ca31010a279c6abc31b1aad382e074915d14f123ae3a28a9d0d0637f4553864b1b0e243c55180910dae1a8404a90f90eba19f454287cb0d5a1aec35e8913150223bc086872b010a279c6798939127a24ac4de893312d6382c31484e109ce38ac07481a1033229e4475832314e2094c808ce110f4d23ae44888eb08d938ae553872b146202140e7893b0636435c448890d11d610642364e0b8f96068c31386fb0baa14ac84e804499e7208419088908e8b1a0c6fe8aa70c96361c4878aa301221b5c350809521f21d7433e8a850f961ab4477872b09d633ec31681a30f1628c40428dfb1096414236bc6830c96361c6fe89131502243c5518aa71c1612ac36b874519ca2a723a2c74514f20dc453890b90fb61f547158a8486e31d1453c8091011e1f341918609015204fc0a390d701ae0dc4679862c8e8b1894048808f00e601c41b08de9219e182405488d1027e2a8406b810b10e618b400a84e10f4e0a1c12e46d78c96361c70586831bfa244c540890f15460434553872b010a279c3a2867d150a234425b84bb15422a6430488d50dae29f454e8873121a10642288a790716449c8088a71064611a423783ef07e224f4495895512d602f40e7819d1fe14046039807100ea1f54464879f21c63ffa6c3ca8d0ce6361a705c6071bfb190c3248d868daf192c25586d719ca361e04a8091151a3554385875c99cb024404786491bfa182431680a901ae04fa36bc683121e2a8c3d9864b14620244047808513ce190c339867d151a2a1427584ad0c5218b430480d703460264054813d18ca1e3c7c48be114e20eb453c46838c9604345538a31010a279c36b90590c8619f45428d870d062a8c3e588d11c2a2a84256860919ca2a742758cfb0c5a1b740d1809922be29e468a88410f22368c11d8be1123e17548084d158dba240a672caa700e601c403a887321c2240a341cd870c961b5c33e8a850c861a0c6728a9d0fa2362454c4ce58c961b5c33e8a85154e34546724d87954e025404886a121f21d82672c093012a23044058c8b19ca2a6268ac64b0dae19f4542905909d61a0c3d48d868d07416432586d70cfa2a1404a80931c16230a325caa70d0636a455590dd0dba38148af8a791a2a29bc32586890e560e3c81750dd9b522aac3418d1514de192c5538d8d14f243748afc90722bb11446f750dd9b522aac8838aa6a0a324b44e286fa9fc70ea47384dfb8b6e3f8a341c07100e601d45538dfb0d5a2a4435d86bd0d423454537864b0c4a18043958095012202144f388cf11aa23444728aab14fa2a84487870512262a8c3ae8a810d060e7c28c90dd121a21044398a9d0f663194448888f06424142817ca31010a40ba6fdcd1514de192c553872b14620214039807100ea37ec54888cf11aa23445558a7d1542243c382891315020e7c8b58a750c0e12ac86e915d14f240be0708d8d210a30bc08a81a5129f253c817515d95460254047890d108221cc54e87b30f1a1e2c11884e109d60dd454283a50aaa455e46487e6a1bb10642288c2f14f134568ab8a9921ba35545468aa7012a0244039807100ea234c4678a9115561c04487875d154619c440c8d14a2af29bc553807300e201d48ab90dd119e2aac4898a81119245ac7ff50dd9aaa2a345538095012201cc03880750ec21c0486e4ce5905633928adc3ef225d456654089131bb9455e53783991b7d45562d785b7111d454e2bc8696a2a3011c08f514f864611c28a6ccc514e141b6380906ca28f03740e0811ca287025c4db513f85a211a2889c37d050e0dda888c16907b1443640c8aa2a2130fdc1a5510780e601c403a90e0a20705d4827d04f0bc544064d985e2a1f301cc03880750d661ab454a87051521))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302c44789871897212c1924bdf946202144f3839307de42046138c008e87010c54e87ab08da2a543c68d01111e22442eb82f304e91b5e0218a9d0f5611b454a878b09c21e34544810d012a023c3b68d010ed6223c4488d07150a12ac25a85d7059a09a4108855312da1a044d0862509e909d60218a9d08da2a5433380b9003a28c404289e71dd61db41078fd31fb224c40e0915081b313842368a9500e601c403a8a8d0a2e18a4253907880872a9c2368a9500862a1413a87db14e21f5c55187a901b22a2432e8a31010a279c359881913f612f425a876d2112182405b802c84eb03640218a851b522aac08687671c2209d2332c01909b909d62368095011e01743ce8cbd09fe1a0426e855a81b3010c542807300e201d413a8aa101b21b5c1298a710f8e232c7ff820d1b522aac04a809320be1db4551880b10d21f5c45f40d980862a1406c866484eb010c54280d91b522aac039807100ea21cc4658fff07321d0c2558bdf04ea29e25efc043150a1b5c883825322b11d0e03a807300e2232c7ff839908da2a545538da9155621cc3338043150a036404a808f17be13842828a8d04ea29e436b879904a6156c538861914c61d0c53e872322d11d0e3cf87670f06312c1298e6914e2298c53e8c3502d21b743a180a697bf2a9c6d48aab10e61e7479687a90fb62a8c538881922d61db2332ca79071e09d68b28368838f01cc02d807500ba21cc40188010f3e1e74253824d1f9e143c4db857b02d232ca021c46d152a010c55185df0f8a19946d48aab154e20640e38d110ece146402182750fda2a8c553881908da2a542ef87c51b522aac6428a79111e225417b8bde990b111c7f14bdf8fde010c551881908da2a542ef87c50cca03643c18da9071e2f7c73b836897bf11b454a86650a5616d48a3901084eb010c5518aa710321d9c02d805d107e11b454a85df0f8a14643c18c4b1b522aac03a888f10821e74468901b1541071e4478841150224740e58d150e79010e3e2846d152a36a4555810d0126023c43481c712222a9c0218a710fb23314710876d03f60a8c1dc88cb04662a22123cd3f0ed9010e3e281c71b522aac4888a81073e2a9c06c804304ea083453a817f08da2a54119c6b32059071e6d48aab10d21f1406c80950126230c46087d9101629c41d0804304ea34048b58a8882ff232c54440d99b522aac1188c85150a03643d487c11bca1e7a06ccda91556091c53c838f08da2a546428a850cca08c404a80931b4e1e9c3cf84e102fe1f645388233046e010c29585290ba6176425780d9023a072c0e38a811016244446040d9946202144f380dd01b22f7a0e3c46d152a28c404289e70382071c8218bdc82ff08c46d387a709c21e7c1238a79071e11b454a8c85150a19943c18767010a279c55185df0fda099c29284b902fe2a844068d83111e225468382cd05f609144bc894b12a6302c4c28211038e3804192417f990a08c46d48aab1b4e1e9c3b38783189601d402e817f1016406e4008803094e143c2bd8715205e1a620bfcc85150a11b454a86651546177c1188da70f4e13841238a79071e149425d8a89097212bc3b3879f0fda099c3c18a31010a279c447889505f605fc0e38d07048a25e46058923059e42046f9501194620214735417f9b5211b454a8c85150a19941238a791546177c1188aab1b4e1e9c270838f111e0bec29284b902fe2a043b3879f0fda024c047873d0dba240c48684790e820a6273bc46d152a28c404280dd02261cf48aa8e6b9fc2217a0bfc89515561fbc3c1846d152a02144f381cb06421cf439f86dd22aa243442f841913a205fc2354da79b522aac6428a8508da2a54420886910e62a8c55085df1a9f20344474247848e01d403980711a9e2a041188da91556111c1ba83a31ffe08341338e6b190a2a143e2810d1cee29f46d3848119422a9c886876c9b4f36a4555844706fa1d9c3c18c4b00e2016403a805d1a1a425c1ea8e27122205b408287ed0e2a1a5c3cf90e31b4d39de5318aa69a9f32145428247008636a45558e6b08da2a5433282310396047406b837d083211442358a7d07c62a9a123ca71046236a45558247150226462238c70848f01d4039807114e239dc7ff8da9155639ac6428a850f8a0d842368a950cca08c43c18a31010a279c0e5901106fa035c08e8d4f21aa0be4123897912fa252c4bd89851322406c0d2843900de0f7c69385b70b6616bc2388d3f0a4a0c9c81d8c0aa0371f142368a95010a279c39e901b0a4624f4107876ea1ab11b454a81cb21aa11aa808c46d152a10642288fc514f939de6d48aab1cd611b454a8231074a0dd420c8451088e29f45409003154d39ae1bf83a1073e29c454084471ce132161188e6b14f21b5e36b846d152a36a45558c7b1546199c73b916f01ae0df420c8451088e29f45408fc5039611bc53a8323190a29c273bcda920222aaa735ce6b1b522aac1188c7b1546038454685050f461e9c3d487db108221cc5388aa1101a39da735c38f1cd545be27085050c5a2a32735c2311b522aac2368a9506ce10643338e6b1a2145ae1068df29cd721cc48687a70dba13842828e6b1519360e3df8d8298f721a463d516581ae03846378a8ca2c7024c04883a90876123a6f0c0930122023c0a2814701ae24946f08366a2bf1efc3a046e388da2a54039807100ea) (ReplayFast.packedGroup 6 0x29e2671caa7154611cc3f1817e97b712ec0fd860f14eb02a41af417f954e2a8c2718a8513c623940bf49e384ea2a8c5538473113636a455584e310262a8445388031e222444540807300e2016c02c80751ffe105c1ca83ef11a623541a68a9114fa15e415f902f136e330c53c83d508322f6c1b344e388e60fe42368a9500e601c403a84e30cc6278c5428fff0fc6371453844e39b522aac13a89111502235453e84731136229c021846d152a0214039807113ce01d42718fff072a0fbc52c860311a2234c35986b70d722a841a68a9112563c4440189570af20afc8a180be89c736a4555827512222a041fc88d514fa11cc44d88a7008629bc049808f00e6138c53c8a7507162a743b68d1503f629c41d9829911a209945508ad3857e200a53ac4730fae35e4542817fa05a05fa271cda91556010c5378451074e24341bb86dd01ae03e4690447389c60fe42368a95012a023c23986430cc62a14752855a89c736a455580950126202c40990e7117d11ce1fc8da9155609d44888a81008629bc03988d514fa138c53c845108e629c46e28a75074e35e41bb837511a223b406b80f91542433c546825f124b42ec3164473808629bc3b38093011e016c23983ad20b20a8a271c3f91b522aac13a89111502010c537846d152a28c4049808f010a01cc03889e700ea0e2c27188ed0eda1a8435986b70d7207ec3b58a890956249431188cb0cde19ec7ff8a8d150a41c452c8207095e29c449c829d123e08c4073836889c736a4555827512222a041c5836107f2235453e807307ba0fbc53a847314e2345454e88690f3e08c46ea90da88e70fe40218a6f0126023c1d9874105450fe613a804314de36a4555876708da2a5404289e70f521eb43e287bf0f8e2a745428aa3154e29c471090b91a823e7c4888c7b14f2141427f8a81049a2a342398de90c9e025c33d8a890d6623b485886030c12397c1f984e284eb09d43d487bf07f109d66d48aab154e338c56989e304ea2a024f1c46d152a196c0bf42759b522aac13a8a71073a010c537807300e201d468983a714f2345454e88d111a62a8454889e31ad535e62368a950d6605fa68ac23b1cba138411d878d0b6a36a45558a31010a01cc03889e700ea234c100836915222a3406b8c769a27235453e8da9155609d4538839d14620214039807113ce01d446888d315422a4468a8a7913c635ac54e823b0f1a39741b288410b6a106448482011a2535ae43987a71206138436e87150c522a324f1c23104c6278c1b24d159b522aac2288375120a1d5c11888411ad509d613a804314de0ecc6bc838b14f2235453e87411a2935e646a8a7d008629bc1d9846d152a09d40498091011e1db40fd82990462345453c836901ae051409e86430152033c6bc8a889a2b023c0498299046236a45558d7308a22a7467ccd6d1209338e2368a95154e09d40218a6f1b522aac518808500e601c44f380751ffe338c67c8a8107de3714538876d0c0607ec10786a10d661adc35c893900ae24ac3b5834d1512267c4ab84ab015202fc31180030132190c33784bf151a0454316909909d629e454e83ad1ae533e66d48aab00ea01cc0388fff154e010c5378d15076a33e45384d158126024402d805921ca126267cc2751b8932166c88a8c97bf092c1ba4743876619ec0678e4687f30fe455142759b522aac40c8de71545010e6d48aab04ea2a8c021874317be24446f98a81073e0c5c5534bdf954e36a45558de71ece0fe2569cdef07fe34323a1cd11154e010c13a8aa31b522aac2368a95010a01cc03889e700ea232c7ff8399041a083c61387431046379c6058911130e2a040e583ef08d611c417a83268e870e642368a95154602144f388d514fa1b5c54081cb0c060fbc35b846b08e2302c17a8987064d1b5e43189110cbb1104482404380862a9a1fccda915561d9c04a80931186218c5694043951211b454a86b30cba09d45518da9155602144f38043104a208c6f38911150202dc60589b31b12433205bc0b70c11010e2368a950cba010c54e87ad0d6609d404289e719161db43b588ed097a0b4c46a86091f2202dc605892b1366263486683f884eb11b402c805d04ea1b6c36b427580862a7455388190f561dac758846d152a221c518808500e601c403a88cb1ffe199c3a183991dd6083c48e8463184e321413a903b0bba163c42588490e7e22540e08e7e8daf2a9c0218a9d0f562a245ef8d1108da20643b584bd19161d9c02d888700ba20fc0868da9155601cc03880750d0209d436b88d310822a444018a670e2a43e25efc46d152a2a9c0218a9d0f5620646458a850d661dac25a84bd0cba12ac7588a31012a023c04289e70aa6138430488ed0f1e02b405b8d0719f11d0e0218a9d08da2a5455387ab10321dac758807300e201d47ff839914b2081c3a186030d6e09d42578bde8e8701d403980711ffe2a9c0218a9d0f560e6461388191dd629643b58da915562a0464282750b1e23544768a7d07ba343213acaa700862a743d58399184e296440c876b010a279c02b899f04ea1d0c3c5849d097d09d6553881900862a74775846d152a199c3d58399184e279c0428a59181624c40238057133e24e44a58eb1040e1dac518884b109224ec13a81c1097e047424e80dd1967090c3c74c85903211b454a87ab010a279c6b385df1aea)) (q (ReplayFast.packedGroup 6 0x1c46b58fff00ba016430086db0cb6010c54c81c7150a1f8404a8093011e0dfc1c28399054229e453782530c9619d406c892080b701d403980711ad63ffc2368a95072e0dc455384e31512196c2368a951a42202c2718a890d66099c0218a9900b637dc3c0405b9a42202c2718a891ad6071c542804315320254047805b00ea07ec3bf82271496155400c8d11100626dc5378d4119ca145a4dbc07500e601c46b58dbd1ffd0dc66d58371154d11ce373862886e3010c54c81c7150a1f74551807500e601c46b58fff072e1f4c54e8a81151a0dc453c823b06d20d940d087a91462021446a8d6c86e3010c54c81c7150a1f74551807300e21f4c1338059088e0eac5378aa708e623545508a7d06e2120466183d3057e097c1be8e27020a26dc0b684fd098e29521b8c07500e601c46b58fff1a1a0f748978370951b010c54c81c7150a1f4c1338a811ad6024c048807300b60164546825f155635e46898a789af32a040218a99038e2a143ee8aa300ea01cc0388d6b1ffe0e5c3e98a9d0f5228c40498091010a016c02c823b06d20d9420c81a1091e10541e08d6d9dda36ea555c0431532071c54287dd15461f4c54e87a9155641044238a7d1ada10ec6bc4d6d88da024c0488917092d2a360218a99038e2a143e987a915022a348568a6f00ea01cc0388d6b1ffe11b454a8aa7190b1acc6d84a8d802a2a740388d6b038e2a142368a950122023c02c84e3151203543258c85027a19d406b810b151a3a3c555844706ea08c46b69130990b35ac0e38a850122023c02c860101aa192c09e867501ae32126bccdbb14f135ce3598e5e8017072c0054d5587de35261c0834a8dc708ec71646a783863522239c80f1a41071e5538d2108da2a5433181c709563eec1b8c4e31511071e1b8804315322a9c690880b0f0207ec03a807300e223247ff809501260c5c54081c7154623144888ddc838f010c54c8aa700ea01cc03888c91ffe11b454a88c715121acc1b88d2110161e040fd83171502235453e86a71aaa2a3428c8887101e374c55086dd038e1b8c220890708e60f4c6b98a4a88e7010c54c8d2110161e040fd83dd090244bc4f48a6f14f203e42394317872a0c5a371c07300ea2aac44288030dc620020e3caa71a42203c550880b0d4e35541b885191af2071c6ee4d7980862a6455388c91a42203c550837110161e04525880319cb21cc6ee46a788da18941b8851900862a644638aa70cfe34846d4880b15561e040218a99154e11b454a88c715121acc03a807300e223247ff805d00b21b6c02d8db114de192c46a90d9075629f41d68451082e292c1e943718d4e010c54c8ce50faa1f445388aa308da2a54546864d0a32010c54c807300e201d446388c9154e2a2433f8fff1a42203c3598da9154236dc6d88aab10e61b7453783711206243432584791501344e2238d1319d711441ba4ce58d4e2a3454e846d152a193428c807300e201d46b58fff151a010c54c846d152a231c5538a890cfe1acc6758ce514dd35ae02188c9153133e63268cfa8d4f010c54c86a715461f7c5388cf9072e36fa67cc043153233e46df4d3581f20e9c1bc4cf98d4e11b454a8663146202144f38cf914f2138c5448aa70d6623544e68a7d150210ec69a8f9114dd34d607c83ab06ed33e60218a99215a010c54c8aa30fa22a743d487df14e208ec1b284191a6a2a046d5891119f134d60218a9915461ea43e88a9d0fbe29c411d8365083243ec5558d6d08da2a543008a31010a279c4868715154e067c4e646a79b5611b454a85df0cc635ac69a8a81110e14640218a99154e2474407881f15421a9c6e986b321591a9e3128d550f52010c54c807300e201d436e89031be2210454e88930d4e2a4434b86990af21ffc7058c77014a1de470289b68d4f11b454a86a70dc21b9439f81c91c5534d66b58aa7101e2a842368a95110e14640218a99118e1de454486b31b72235436e8a7d1bba1ea4049808f08822434483884110e62a743f58d73090234d26b9c46d012602448b1848f076a38a475d4d6b9a422a9a6a0c095011e19d42ad4d2180862a642368a95010a01cc038805913ce01d402e84e315121b6c35988c91ffe196c4678aab0c06235446988ed150229f44688a9107ba0fd41fb84411a1a182455083d507a6244405c902f154615e434b86dd0e2a3d6c6904d1581ae3a3a689c415091d338e1ee88ec93c7109c71644ef85a60b3c13944e3808637b2239c07300b60ddc1bc88fd08a23f3c40143f983ea08a213ad13707f905fe277878a808709d40218a6f08da01cc0388075154e05fc4438819123a11cc7ff83f9076a41c453843f980ea01cc03884731ffe09d4236817f110e2474553881907f2010c5378da915561d9c54a809501260244047808513ce3684220848f07ba23b43b686a10d661adc35c81fb041a083c3b58a89125629c4255895705460a6411884e3151a193c4f18a791ae61f9406c867b0aa5278e1c28369069a026405f44e3808629bc7be866f14f2387c6f0447384ea11b40bf8887123a2a9c0218a6f1b522aac1d88def08823a0a0bfc2751b522aac5518911150205fc1ce8ce314e105fe0218a6f13c609d45518aa708e6226c27188131542229c4018f1107f201cc038807519c629c446988d502fe2a4453e87d70af20afc54e902f136e030c05380f11a2a) (ReplayFast.packedGroup 6 0x25ce0dc8972a1cf13a42e9852aa1cb0c3c12e46cf80861b3c368806aa1c71b2c34e50db884e23e286cca2b21ab233c50950cfa1762ee4866c8d3171d42ee46788d9171942e65da88cf176d42b6403880106160b02854c0430022003c00989c8a14f106c844c38b1c1d421e18482c0a0f3236c467843b1665417e11d90a8a0b3170c253857aa0af1b2434c5043803215d4161502f808615c403586c902b61a6280fcc0b124602c40a5809e98c31f6c630501b81fe0df2808c87f121937960d78de49d4b06e4752500d8fa21e7a718c65f0f8a38c2805c6130d313f3e3e9879e9f0705841ec4f69856e200a7b3ca3b1eb72c0c4678b0094fb1f8c53e4f03818a03cc0a04ea583621a6251dc4b71d4a1c6457a8a3b11ba2bf254ecf69017928ee25b8ea50e3a2bcc38c8af50e1e3b4457b85c50b9216ac04089010dba106453989f5147620244008a5310162a7470887a70f5208c40fb822708a21104574825d15da2f143ec87db06d62bfc57780e91aea409c7c183211f112a7625b8ea50e322bd454e8ae908a23c0a54ec4b71d4a1c74579871915ea1c3c76885ab0dba106454e8bc508823c0e4708aea953b2bec53989f514762a743144ee7909627ca752c4b703723ffc2298d399a722baa745cc651c1d36de2eb888e979f02c404f45db91be2baa25bcb011dce3a9457f8b01083229cc4fa8ae91e0612dc57d8bcf0bb634e45758e4508aa114c2208fff15da3f4c74588c715f22064521876b1bfa36dc2c78f47927a25c41b28ebb847608fc1084db7918e36dc46886c517de2bf2745c04315d6391458088cd11a22bf44698af517de15dc3648d1d100134e646a8b008bb72ba45808ebb178912de5808ebb15d23c0c4818ea515fe2c0420c8a7313ea24745768bc50e562354575845508a63ffc2d58f471ece3d6c270850d0b862bcc3298fd3096e176c69c892b064625ac23786531dde073c074862c8bb7449c6fe8af1118e2a2225bc5db1f9e149457c84b7118e2bc269ccacb14e627d451d8d3915f21f547454d39903234e27e9c3f1064211a26fec3f31bfa23b269ccd391f113f3e2ed84b90a493e2649c911d12753d9e57785031eb733c43d34f478f521f2c3ce850315dd3aee2208eba8ec707843b14f0396020c4446a8aeb08aa3ffc43c8f2e9d4b2c0475288631e5d3a965808ea508aa3aea752cb011e063a947ff4f0388a63aea752cb011d4a2be47818f2f91a22bf2781c82b100215dc4698af49d4b2c043b38ea511993b9e2288ebb91aa2baa752c04311a22bf44698af50aee2fbc3668a6a9d0721bc4814e7f8fc6231273bc0fd00ed39a60da80a69c8716ec8024e2b81de01da3a5c0430e96077c4a388c09c53093414f4e2181fa05940534e1f84b61e7a708c1b90f3e1e742e480709c1707cc88d822e9c0f010c0b4816102ce15dc2b885791ffe01ac4ef82bb183e200c1888f3705ce0f4a60fc0430af215c40b0816900d6307c03c4e0584ae07e23d7c4eb0f5e1e2a700c5990af937de5988b2b159e29bc5964df3965608345674acd9e062b326f7c1b508b537b634f8697030e05aa6f4c0650db5379e598881916553796052816a9bc3010c4838a85120537765768ae9155e2bac1c4841b200536de6db8ddd1032234c5c24ddd91a62e2a6dfc043001e351a6dbc8d315ea180c59e4dab96d22bec5a1915b158136a657f8e0715f5369e0cf8b650d5a2e0a299c5330a7216a26d0c2b907a535e66b5869f0d2e061c6b6c59f0db535ae2dd85950bf53506208869f0d2e061c2d186da9a43093c1ba4d1780860af45114d13831e105a688c45715553436225845516920f7c5994ce58e3a32ee43c8902955721ec4824aa78c8a33ea551c31111012a8638e8bd4953b13c47074a9980860044009800f14552a5628b8a8d8aae15642ce84dc9513202c4008f06950b06d46264a8180960a8a53ec04b054129e6187805d80860172538c0430e3e3d34008800f1de600f401d837c904f0d244134a6f90323baa525c383185d290e3d58eb09463205c85746d58086060c03546d38da6019c36a48278042209a3e0cf611eb500b63e08d768047008c01645e580461792502c7bb1b7527ce01b90a693cf00d47c445678ace415a4dbc089203d24861c88e4290a3193480647f38f62290a3bfc5cd1e5d192e3d8900a89c721b47a3446d90e61e9a1b8c3a9222d089e1838fce838f170c70540d983ea27ca04ac0a5210d024e0218011001e004c4ed4091808600440078013146d023e5028074810b02943f940758086003c0098011144d01ce06280a680e3010c65d405d8022345a02dc65b13f501665b78bb91d1e2dfa021c07513ce01c40398085146211b454a80431532071c5428d6b1ffe01644638aa7151234841f786b3072a196c40588d5119e0c5c0fd82d50c1202ec4138607103e12ac605893d0f02263c4ce87a90fc21f4c2608a71153a12741918d5f0f1e11c42348239038610e202cc043153242b4540805b14e22a9c2368a950cb6010c54c81c7150a1f8403a807300e235ac7ff80930122023c69086b31016016402e8a79012a29bc1da82a3054207ec118834f015221446a1409580ea01cc0388d6b1ffe010c54c80b91b7a183c0fd84ab0f01017603a807300e235ac7ff88d514fa010c54c81c7150a1f84049808f07523b9c8b1405988da2a54359807500e6))) (q (q (ReplayFast.packedGroup 6 0x2b82149d2a9256a17147f687a909560a4c56f92aea51b233c94652b585264aa456f87a90d2e15dc25592afa55e3c6678c8bb895bf38fc04080190f52114438c8bed0ad213643eb87e304c62b7a959c90f0eb52b7e22883d1083212ac46584b703f207ec56f876f15ba2c4c7a88c2ca5531ddc95452b197722dc44fd8b9aa55f4a5c94652a98526006425587a909ba104426d80690b3a1f5c3f192a8a54f4a9c58152ad919e2eaa952d2a517714aa67f680810d3a1a5c1e887030e32173495481f903f64a5c955c76f17454aa6131843b21ad2b7e56f8dc317394a9e5738dc31749435e19e90d6a54b2b9c5d28f1d20e22c0a951cba317562b9471a8b00a5432ee45bf86e917314a7e5db8b7d0dd22e5a94ecb59253713ac5bd5299975213ac5ad528ba5162e0294bc8cf252b23445d942938eee0a4a949cb7f16de2c6c8648ac6a5232ee4946c8d717614a2e5cd8d7316e10a4e149928d0aee12ac9455289a51249e2947cae3174241c457f528d852612ac7f6928ba4f21ea49444eb59d6a2e6a944c8cf1e314a1e5da8bb11b062e8a942c6b317214a0e5b38b6b1aa62db2940cb7716fa354c5bd42938eee0a4a93fcbb516fe2d745d58cd517612cde59d8b47166e2d0c66a8b4495df2bec5798aff15fa33545774e6196122c6458b8b151cc22c4293ecf2f16010a4e14983cd1c7d0a4e14987190d2e171c481527ba4f23c1c468876b173d0a4e38c844108a201fc00c8015123a1a5c2b485c30b76104426c8e3f0cee18dc46586210a920f440b0875d021601ac0f18143076e0a4c14782eca4f32ed45d88d53174549de3bb84dca4eb0dfc1c283791de549ce0b0818f07b149c646791f2a4df003c936c8d5139149ae5f08364a4d347cc933c8cf15314996035857114d5498e401882d128e49867f48f82a4bf06d40d783daa4bb06bc052810aa4b72eac3568b86a4b324543b152578f5a1e3212cc23104b2092c5d691990f19495632d864917361c045c05253885a10bc5ee5251844a0ebc1af524f908649363d9878aa497070439c81a30239492611c88550f19491e386870923e700448f94c5d86761f64150420184761e342da820106d20d9473c84f503423172922ce3f1c461a72921c86510ce36fa920c4c30aaa48fe2ca84a89c53085c7145201849a480291ec79d0f4e1f5412e523b81fa190291cc873197948de110835ea46b18dc31d850d01ee36fa4adc1c90396256a919c985064948c64ca8438a45f05d44db522d8faa1e7a7bfc39d1efd48ae186825ca4532354582522788221552911c71f2445489607980a6a4471c7402e52218f8e487e4098dc4a43b1164388890ca037096c1be901b0c6a3cd290dc66d17a94866127837ca42f081c48f521588ae11640095213849e0dea904c3ad241148463ed9186a41f0cbc14c520d8026141c8e2520b88b203ec1be518790fa461a904c45901ea0dea7cac8691f2947ee285803ea0370e6c1be901b239647ec01d439b88b20e6a903c3ef08d548161d6804f027d47d68f891f4a40729e43d152018faa1e8a8ffc7a710d621b400851fd934a24f28fdc50b0f4d47e621d83d4a3ef0c0c46051f58372173418891f3801e004c50951f18b9a06e41888010a3df111403883a3088636fc1bc51ed90ee21d46df51eb90d621b46df51e992e224f28f3c869122224228f2c5792159478e1d28e70a3c3203c6c551df8a161434007803ea3bb062c0f151db8026003c0088a3c98eb0e9463a51d9901e22428ebc91d120d4756438886f1a8d474e43c890ca3a30e9469051cf96ba23445ac51cd91aa2c928e5c87d10fe36fa8e4c91d1205471e027867f028547167a68640a3870d7c09e818b03cd1d660278143027a1d6433f502f8e0e40ba8e0c867066222fa8dfc3b503c205028dec301067d46ee1d58cc6a373112c48251b79ca624144378dbea36b22d445382ec8813102c204806aa3671a6434b81610ae201aa583ca53044d2ad65838ab507162ac2583c39f071e2c1a8d8c8df11ba2c9a8d7c04d0aa50aee15d8010a35b1e9c3cf87d30a1d46ae43f8904a353100c200806aa34f1f4c0474c15982a0d928d2c8d316e5468e21d8374a27f0b5c89f498185a626028d0c905120e0c2c2e6800ea33f0f44843519d90ca219c007519ba3322b743dd8b9ca3331eb43e38ade9f5f2e8c3e38ae48087010c7d74009808600226a5c0431a95351e0218d469a3b010c68e4ce9808633a260ec043183929ae0218a6a8023010c008400f8086003a009c04300253d360218f4c9077010c41d4a238086288a4a3c043128d31a60218c6898a7010c629404d80860132024c043009131360218c4c80d7010c0354a1f8086287a8cbc04307a60f5415b816100d546561a5834f0ede05ec2c8893ca3171eb4107876d05ae0d2a8c3c5030f4146165c6918391b22ee28bbc04300ba003c0098011007e1e828b7c86918f61e742818070a2d71eb43b54dad875a36b28b2c0430d9a1b2c0354e0d8ca638328b1c37502560df28acc2e704590e4e1c99080a2a324846055147920a29e41be5143962208ec5c94fe980863fa289bc64f0c121ce47f88175021e073405e894d12cd413e39b9039209d44c64698ad8a23718dc320867502053fd602180131fe92a1602183790f462a143cf51178b8e443634f8c770d2e441e0c38de4a1f3114c1e9830b1219) (ReplayFast.packedGroup 6 0x4dc65998ae516362d241c6841b26594dbe5b5805b17294da65d18b5d17562dfc9acc4eb1cb94ce620d8b409bbb377457b53218dba1a7a149c77705254c6e184830305d92f5e6d88ac285274c6c9ac8bd72642128c25282930b464da49b786c5098a17fc3f29371255d2f5e252880724aa2f5c1e8869f03724ce2941d283222a4a029b8c45300261c6443e85cea6df4d6414985a309be151c9b484a30d4212ac95787a926b61dec3b58b67222a2dda9b5c4530e32004a9b4d359094a4c6c149936b22ca4db4149936b09564c6c9ac84a5094645942629321255e1ea4229844126d2004c45b88b30b7e32fc34f87e907a20f3417681fb04424aac3b78b41062e2be29b6c2b7100d4dae98d9359094a128c966936926d61a7c1e88c05255d4dae98d9359094a128c966936903724abc92a8bd710ca004a9b4c45308aa004c38c886f0b9d37665d28bb71bb22ee287ecb9b16962ee458190fd15914d9e3ef87e309b14c860dc9320a6cb0adc9575363974e2b846168b16a6b30a4c30d9358a6c31c549ad8c4d12054d7e38c887918854d7600780931fea30b4779535b8e2a18da9acc29326af1ddc6335355a4aa0adc40188070aee22129a9cb8126a3233c5bf534da69a476a9a7c1b51b7d4d3688a8a38a69723445a253499086362a9a3c68f120220029a2c8d516454d0e4ed89d3146a4d061c68c2ca1ab005c2bc90d4a67f1b24035532980fe4ca299ec40924a14c6e3bb931aa67707e403c476392261d8a99cc5cd00254c6e961829326361a3c98b81b90c36319c00c877f00254cde7878d689d6f0ad475b8010a6370a4c30d931aa66b21e4983533396662e645a48b011f8a2b1a998c3e907c62bb2997c8d5160a2cb46168acea65b2c6c5d58c2d15c94cae46a8b2aa3ef0c448fb532981021182993c63f1bca1a7a992ca991e2b004c008800f1e294c8e5cc864f16fd4c8603f81b11c461a7a98fc60716cd4c6e6338411002e435686a869ea5bf2dbc5bf91158c92181a86ac187036205aa149c777052532be61a90d885274c7c88a8ea5195e435498d931525be0a4c99084c521b14c8675290451002173493391f4a63f44547528caf21aa4c6c98a92df052612ac480871917ae20048228a99263e276286acea5195e4b7c1499153186a01e44ec807b1532435414992df195e30d48a9807900f63a9454c91b3056e1ea48a984ab1006218c6ec801aa22b32bc96f8411100e0f4434e4caf8eee32ba7eac00f222a42a2764c8d52151332e764800e995f4c6c14992df1d4a4c846658caf0efe003a665c6970aee3f52657c29325be332c7529321264613146575323a08a1a740b5806521594c8698d92df1d4a2fbc983531f8026003c3d4876f0ed6206400d87e313a6083498ec8cb1ffd4c6e92a92dea6330d345814dc3965623545d14ccb8822370c98b8ccb0efe1a5a665c41119954c5e1888800a5bf1ddc96f52fb986a4bec34b5315801e1714876531380264c467a08a98a61f4a545dc530d977e1c0c009800f23b64c2e3248a389fab47cc46d90a89ad33f545994ca3961a35a456b49ed994627b2407cbb3101e2eda984cf4114554c1e85488d515314c168208b34a6072c04980c3df225d4bfe040845aa5bf4b0c149924502d24bec75284ab25be4aba855c23b21554bf648d88c10fc94b7e3d4845317da004c96f52fb9c46129403d52f99be62baa97bc38506994bd658d8b0125e72dfc5258ac6a5e32c741c28b02a5df14c497552ed91aa2cc2975c4a30a1d4ba60528104a5cf150c2ce85f6a5cb08ac17652e3801e006a970c9e513b2354c00d52df95323c564f28f1513b14b767d88f8e979b2f145e64ccb8d3a004c0078ccb09b94b6e46d88d7165d4b660fd8298a58b028c96252d789561ea493d52cf96b2197c5b552cd8a86167426f44b78a62128c26d429385263a940089255096d4b265a083ef15f112de25b82931d4a4b2225bc2931d4a12dc0084f079e5649fa3bdcf07259e2e8a25bd25506120c3425b84ab0f5207e40fd876f1e56405225bc293003212dc966877b25a24b54008816703721a6c7118571057e135c40187d30fba221296ac30d25a70ae40fc52d188a6115400852cd896e0a4c20892cd0d2d4b3e5d8880d17694b360dc801108a64b2e7f692aea593004422992afa52e4a4225bc777096d4aa6591912f156549561888309100548865738b03072e2b9c5d68c2d163912de00c84dd0822019c25b4f19922a230271fd25516e112de25b8dc3837206c434d44b7802a4aa222ec45908ae0042149c4ab05264abc25b8dc30a8e14c4269845d0aee20048f8869688bb01fc040846108ba00543d48e3f02d64b140c088cb1ece48843898f18a443005431b8f199e32488412583a91c8e04141bc522191b62ccc5678b2b24422cba962c18302d5370e3bb807f0526006400a84d900ce05ac71f44b7a55e0a4c255871917de1a5c2b492c509a6232c25b8dc31e5649e2963c76b1655370e3d487e31e562e8c6e18ae4a58b00643bb84d8a55f1ddc95752c39e562ccc46f8bb0a583210c8f052bf976a2ec45728b1b1756210c5025143a2862b6a95ec44723914aee78792b991b62cca95bc5470a6218da95acb5919f62dea6b8cbb9176235c45d55285a50a2d9a957c29300fe104400a801909ba019c954c16b0d390a4e3bb829295bf1dbc78b8afd041a)) (q (ReplayFast.packedGroup 6 0x1ea4a1893af24f1470e1f1943f21da12aca2693e91fda470c957545380224b4c79b830111814fc6008825525a5470e3bb829307c650fc3d484ab21da513426d945327d23fb42a484b717da4fc49ad801105720f4c34b945703f6470aa2bc76f28a9470e1ff86dd00222efc969825502160d6c1aa91c326de234458d8b7f1b1a2b1aa2acbbf17464a1498f53e9947201e403d80771466196c9f454538eee0f8c25b943f21da12ac3d494511fda4abc9ad9278a8a301e403d8077279d51361f1943f21da5134965d2cb21b11a6e0b387070d35513e969824924d151363828696a8971924305544991a22e9a969d2d30021511e50992d323e54ace38292b2a88b218c93254439fda01eca20c8010ee22212a1fc777082150f6a0b8104a877096c1ba5439959636ec5744de38ee237e46f14df79bee2baaa1bd2c716d14f7e9ef8b7ea86b2ed43598b96a58f4b1c5d543e38eee0f8aa19c8df16d550c69ad87951d6550be46a8b23222a2c92a16d35b1d66172c28853f590824fd2a15c0f51b7d50a646a8acf165a2814582542783422f72a12c375024a0df2a11c17908e127ee5d88b9513f62daa9b7d36f1761508602e8dbf06f5507e3808696a83b029401d4fc39f862cd2a0dcb3316521acc5915417836e505aa0cc1af0c81505e0d7869aa82b236c4678b329bf315dc6fc541386560bb2a08c2bb03f127ae2bb89eaa81f2c0c1ca8b4aa81b2c8c46a8b6ea81715dc3818696a677200c53c933b1109502659888df175d4a6e5d38b591eee4a6c29254078d321a7438c8e2289cb13945f05405a0a61e34632824100dd500e02483b9053150065bd8d8d15854ffe46f8b24a7fb2ca446f8b94a7f7224c168888ea7f32dfc5f88b5ca7ef056c0354e17976a2e645d58b7f1c2e2d729fac8d516422cb49f9cbf116494fc638d829323212c36007815f27592c265848b19162a2c5c66a8b0ca7df218c48453ed97e227828a8d15117b933460c28cd0a7d70edc09e4ca3964a2c3459d841b19454fa60089093153227ec51c53e78c5647324f7c18f13dd4eee40193bb27cb01940af807905814f8e7b08a92a4db49b451553e191aa2ca29efcb750d662d82753c491092a0ed475353dd9c464e8c38c8908a5534aa457553db8ede1dac40e91e9a3d208429b9d37316154f66305817d0c0d4f5e03a93d59e6a289a864cb8116e22c748648ac8a7a3028401d537388362ce2963c6b317251dc6400830b100d0f8e1f192c30ee24dcc9634ab1870a0e645585373a6e61c145f793810d2e1a642a385430ae21d740d3818127774ddc9d6d3bf00d51dc61f18771258d298e15893d100f11dc69dd83e325861dc49d687e50a8614c42a48547052612ac9af935b0e36298c9ea862111964f3c9df871b10f64e7c4008803120a01e41168695044e0bfc48e80a7053231c41da8f24a7ab137420880670d3a200443d9376a7a721ec7a753d1849207e297bcb1325ee2be29e7c00f27954f369cf8078a7972a64049801113b24f2600d93c7903245aa9e2cb6f160234c456353bb87c64eec963c4ab0f524b1c6b453c3842a07e29e0ca0b02860ed40f353bb9a82186c9dd53b1a76223b29dfc87b0562200a9dec16500ed4eee9618771275a0f8c3f285310a864d7c6a084cf05261ea434b8699121a210443d87ff260e056c0b2806b00ee4ee610a93b783f208c43c68bab0f1a4ed646a8b2ca7672e8c92b8baaa58f4b1c9d8c8d51bcd4b1e46a92c6a75b1f6c74293ad208a13649c0880121c6019c43b81b326ed4ebe9d88d1a8ee34b0c1f187ed0fce14c49d6829309561ea49d793b111961dc29d8ce850eae1c6c47d846d10060c1c03a53afa5860f8c3f393ad052612ac3d488cb1a361dc66b490411bce2cac97c8770a75b3a1463384dd082201a44039021057642b29c6d38d25d3093c1ba837d075a4ba29d5c87f04a21e9a9d4cf371e694e9e48693a30d2d49e63bd84ab08221a5c382928324f21dac94253a592321d840d381e2a747171c71153a1963e109c58243e387c64cda9cfc2bb1005458e15a8806a1af40842b8807d272a1a640db8707014e458c86b539582b605948b1806aa7270cb4189425984b22e924e4c9c915314cc634b93930d3927fe82289ff0fd10f8e1f18a638c36319a4e4c00f1fea42a47ff89d9266241ca1f1d2c310c60a4c1f1891112090f8e4e4829325864e549cf85470a624d6c2a193750fc6152443184ab26e220048c884110e361a544658621081e0edc531909b032a3c9493280a71f72277c1f18a3694c70edc0f4814301ae3d445318b2b159e4be47fc8b2c94c72b341b3841b16822b445318aeca2c73ee403b49c985264b0c9ca939f0a8e150c9ba87e317de218c5fe9191120a1c6c788880308221a544658621081e27249328fb90562147c0078d4706f927260328195044e458c0f443e393a627644e483e320e54e7e14992c3272a4e049cec6dd0e0a1c549cdcbc9272e4e6646a909516422c9467c8b2ca72f2dfc5d58cfb16b94e563eb8757208a3c429c9c1b325894e462788628a71f096c1be538d801e351c02e837ca7172d745d5938997e22dfa9c3c5470a861d6a79fcb131e7e1daa9c2c66b196d4e0e0b2800ea703411426c85a30d2d4dfe599842116914df61068b00a6f70ccc46053798e321c6c9925377801e05aa9bac705121e1d6c9b9c6c518cd) (ReplayFast.packedGroup 6 0x151c3d4936d2511151e1f1877713fe4aba26fc77706b6168c9b243e387c61ddc1ad85a320c6136c35082930956350426f9479285e0a4c1ad85a307c61ddc26e84db1a82418c26f94790d9201ac208869f0d4212ac0b3936d25064a6c487890b0025137e1ad85a307c61ddc26d8d410d92104426f854720c61a84255947d264e50baa3ec35b0b460f8c3bb936589b63504364806b08224d92218c4311f854fae02793eaa8f712aca17d42f25bd49ee93d8b7aa8f332c43a7935aa69b00449a65365a6da4aba5a7ca8b149a28345b08b4f15e62cec32f89cca4f744545b5461185c60c4a1f1c35b09b6168c14984ab0f524d9430894790fca13141f1947b24f54a6e43789091166173a308d36506b61b1430884db0b460a4c25587a909a61334a1683e3179251e4a3d8e1711a24a6c60d547b8d8a459415b936d0d264d5c8eb547985264d9426d9190a7db4fb48ed547796b2198c5ca5475807e00ec31f536586b645949b292af094a4db499b536586b60a4c1f19365255e459440394718d26427a9b2d36522c951be16e8806a7ab177c5ae5357a3520f5a93bc3070f4d136e9ea927706b61a8425584db26ae2efc96f88d113f5136e93b84daa7ab49dc9ea92c2a8af367c56353d58526504c1ad5277a4ee0d6c34784ab13d61dc49b793d50026515c5df871b0d424ac446792dea8af49dc1ad868f0ee227ac009871b180a459415b9336a8ab235459a527786b60a4c1f185a324ee504e348909f22c9501e15983daa80342ac51e53d58e261c5c009536f8e061c1c00952cba5962e529b4c3d305fe124225bd1a927aa01aa1adc4b7094a0d6c34b5339877e0dda973cb4d0cc62d92949d33916550d6e25b84a506b6435c9615279860e0c2c3d3502195e2083456a435b896e129486b902109461ea4a0387190e2a004c3bb835b24f213143f28d3da7561fb21adc4b7094a1a740b090d7280e1c5438290210e32004c97387770dba128c14984ab26f621c485993690fae1f6402787a704620c1c12d925d1a7a19fc1e988cd06b604fc9b788d1252534f63eb87d9009e12ac3d484c907a60f747f49465076e188430b81471ea6519c69e53698eee1b7425587a926d22efca2b81fb2802130c9cb94551e2e4b3aa00c06b055e0cb41768fe911994da63bb937b216621c436e84ab0f5213142648bc90fd201ac19482af062608c41438289049e4974310813d26d23cfc4689400a80f12dc25290d7255d4f561579412a6cf093c189533b8cbe2d4a967cb59174e2dec9678cfaa5af0abc13f82eca1af40846fc877100253e961979374896f4b5c7d283e305264cec3bb84b721ae12aca378597280e51b4a349450a1af3e943bb84b705260f8c96b933b280e12ac86b90ed28a1435e14983e328e24cea25bc3e325ae4f5425b93670b2e51ba25bd3d505260f8c96b933b280e1ddc7d284b70fd2150c86b54079fda1a54a1f50d7895651bc2cb947528de1a541ed82b7057a1ffc0358403031e501c86b9314a7ab4b5c1f182931dba4f549b3806700d2165c876902100f228ac03d944524e14f567d2877726764b5c1f184b7052612ac9ea9475a8d2501aa36d46f0d2a50fc1ed82b7057a01ac0c790d928da4c52a39d47128814f569ea94718d2a0f52a37c69d079e201aa36c1b7014d51a638d816918464c5299dd2d71f4a0f8c14984ab0d2e1a648d985970aee0adc3bb946926ce0f4c15b8167186a0b9c99d81671fba4f3aa34c777096e4b5c1f191b3056e1a640b386970aee3e9414984ab07a630d41739407183a3cdc008540793be27644ed8e3513a54de6431890ca56b4ad45d3537584920c4a96bd2d7255d4bee1258375051e07e296bd2fb0eee0f8c149940702ce4b5c9ba87e3208a2fb40088871057209241988312a6eb4b5c1f192fb0eee3e9425b82930f521fa42a385490a62150c9ad946926ea501c0b0816709564de443882b907a60f749bd81e7082e01a419684dd062608c412a925d25465194310813f1e2e3d4c69ecb1316ee34f455f537b90e224449bd546985264e9a96bc77725ad4bee1f192fb1f4243b44f2946907c61ddc97d8fa121da01e425587a926f151ae34b86990b2e0584035546991ae284a970c03b007a0dfc1c2837b14693e961f1829325c23a14015877713fe3e9415f8011275f059c1ed49ff8fae1f644ff4fa5a5c24ebc3bb83e31f4a1f6c82293d49f4b4b849d7877707c600ac25b84ab0f523e9486c816921da4c5420881b70c42029a7d2cc351f494ebe7428293275e21cc2988eb30a1d4f5687690d8a5c31ddc1f192e10fae4e049ea92aea8cf1dbc3b5881326f951965cf8afd15c22c5c10689e8a7ab1f5c82290ed09561ea45f688690e2a4bbc9ea9378a5c31ddc1f18293248a059c0b492e1255d518e2e485cd0f4d4b8625593a70e2a1c6497792e1002221fc9eb5461a5a6095c008545f856607e2a2ec8cf176909fe13f8312a6fb4df4572493593be24d44ec545b895649ea7d2c9df13b228ac00d89d310323e92a2ccba315ca41c45804e9f922a3a7aa26cf4316fd50d6a1a8b6ca7d34fa400d514f975e2d148a78ae0a87f0afc1ed44b7919612da9abc715255d136e38292ae896f4d5c25b85470eee136aa18c9e113b6006c51e93e999aa2792965c6b316d512de1f1943f21da12dc96551c3919e2e8a25bc77709b6470c3eb84b70526)))) (q (q (q (ReplayFast.packedGroup 6 0x535603581df2909534e204843b20aa0f4ca68c2b700d5533e41685710d8e16a2210c08b01121064210847114f60f741e98edd07aa0adc0b4933f22a626b2a60c7a91f8231e436e87ef110e29cc4678b0116de4df41cb906b232a41c4030876f1082215c5a485912982271c37c8b7e9f8300dc01a878e94e729cc1cb8fc0a99b08748e154cb8cfa49624afc5710b5105564af891f02aa3fba11ac9a50469530648a85f50ce253043ad882f267d37063d484ab1b820f8aa64cc0b04ea3ed45ee54c785b60fe2527d13f0fe523de1ce86ef0dda23dc21490471fbe25243f9820b05a20b5c4998279149e00c27efc6ef1fbd08d6002823509ea1e3a96ec4bd10461daa4e5c1c90e7d20a61cb88291396250405d834ea0d708341cb876f096a41c4823918b20d5465610683970ede41c42c88061232a215c4e3842b227e4b724e3c3971276271c8c58828a32b08341cb876f096a41c4823892120d74654835834ea98b069c0c081e2a987015c6a6899f097d3d963628f64a98324542fa86710e0241bca5fd33f0eb552f621d83d2a97719b431b54b989fa00fa8f7d1ef092152de05989f30f1552d65d78b951eee223aa55c37f29562ab2a59c7070d3152c638086398ce218e2a57c69f030e3472a56c0f1007552ae065835ea953190429d863aa94f061c34f54a5864a224a10ec21d260a087495d411d83460472a51c1f70a3d04760ce811c93cf06944f354a1959e0e34582549f8eea0f8a10ec773043952768d491f8a93742e44678bab16362d2442390daa87b0df41ba83ab287952662008bf8a907245c24c53a592321d6c33e93a4a8031acc5cd5363a2ca1a6277dd49916b92f8e22a845108a6003ca3649ff8afa43b23acc7dd0fbe08749b188c70ef223243ac841908a6114422a8263292e510ca00871917c607e23acc2930f52464438c871b0eb227fc00892d31ca60ae477d891107b64d560b0841693ff1c6438a85150e36221ca4189ff1222394c98a931293ff1c1438a87190dba105c0338161031e062c1ed869d058615f4183801726aa0df406b89ff179218aa4ffc9ff16fd4d5636e8f0927d636ae9678dab29364d52a41c3d307aa0b0c0b494538d2a4c2625480788eb31c1438a87190a2a1c6c36e8069213e17dc0b48ee50d2a12a498482b303f2520c9f8945304620edc7848759259e36ac3c7949b91a25102a4ccb4d0d662d4aa4bd3151869500694d80131de6024c7fa8dbf13c200fc63b9400a8e721c41998312a8db1064229845528854a6e94d8beca8873bcc04993411fe94d8e3ef821d118e1de44649443267e51cc4888ed328da10642288f6709b62f344689362a8e74cfc729949328e63b4c22091910d221c6c1ed8011058551cea49946d0832114422a92d128e5524e38c8e82a8e7394c161911107b24d0c3488e83002551b61ea86912321510e0348de90e0a243c8c889031ca610642288455113a21bca298d7b00264d0aa20cb5d09d62dfa9aac8d117562b945ae905fa0be2c6a8bcc44f089a004282bc60916e1286e1ed831302ce004210ec29320ae4abc10e8a1b292a284c8bc89eb26aa49540dc91f2843b3fb415f94930ae215dc401821d00d622140b09255287d286e9579057143627ac9aa92550372499a9aac9eb288215e4347857128da51ca50dd2af20ae0a4c3d490b9119e2eac423878d046252548bc9443145615c42bb82bf03f2087440191b300d6221492a8a1aa2f305a4a458c350d3e4d5492a85710aee01ac8bc800ea92b15e425488010b965102a49cfed057e07e42bb8803061e22123bbc1690eee30d2a48c4fd0951523e34c869702c215b4035548d9762375c5da548b82d230d484f83d50d3e459499f81932913166436d5487a13e5202a42d33f28f9520e2008efb28bd520600483d4a8fb1d842a5875e9b5736ac5d5513d97ce01ea82bc7df0fba4abc49b936520ae47cc5d68b5f227a1b7438387171736488667c8b80a27b232449b936523e6059c910913d0d320f5484f819324c9488620c844f2441415e82b92af0fba1b74a3e87070e2e2f244679396a2f306d48bc50579192415aa3ed365126e499a8bcc191014d415e9579365126e1f743ef87a920ae45e45e4947102ce1a6499f82b728f951c60088013001e476c32989e0a2f3231ca38819702ce1a6434f86a10af2233c5148aa517562b945ae8b0116fe2dbc96f84eb0c12430c61084ad01524e5c8bc80d713ce029c9508791145640bc4208fb8a8e3024c0088013001e476c4f08cfb0dd2424ca38884110060adca3fd33f236551f6401884128e3233c9c54c73a4aa31ca99fc6c7267d415e46387dd0fbe415ca38547b919e2d7282bc93720ae4d9420c88cf153210fc22784daa8e324dc9b2836f02ce1a7c0e38637285f190407b8686a6cb4954993533b838e190282bd32706de059c89e9057213e4992993c8671a2d0dbe0098dbf06dd24de2bb8936a64b405c1ed52e783fe08d40f8529b8ae601ea944c573002537a60348de8969f4b9c32d933a93ff4f7c5a747778d3e16647f486e387aa0f6418482c289bf41bc03544db97562b945a48b1b0dc62c021adc2e7082d0a4e14983e309b6137c68d890d274621f43ca901106b61a843bb89ff221a186ca3d49ff89561ea434f81672649151e00981670d3d137e99b835b0526137c8b2947109be0d6c3bb91650956) (ReplayFast.packedGroup 6 0x1c5c0fd92fd80e24b4a83fc419154a2994514809702d230d47df90ed194e4c542b885f7089a47dc58d880b128e38b48b58d0702e212e483f447797321f8c10e86a122ca1cdc4178337056e3ee42e88a2b11824bf423b9110a9eb15e4a6f81610d9a1a72a79c8cb19150236a3d8c8b21de08d43f18a8b119e02349cb4a8b8d8a1c04335941f038e18da046c6c50c86194c5bf941f038e0a52043c08d010e2a2c275852aa8f708d43f1947aa9e310eca77d1a9232d1bde2f986f699171fbc10e82350fc6221c4678a29154a2e8c5ae8b6f1916197c25d8d8105aa40b49ec85931f1d48960629224a0df20bc83750efa1de4abaa76cc3500d2101411082ed05660abc34c869702ce4a2403d857ca9d7060434c54e3926e538c00854e981e61a1c31b54e783f629d28f2c01923c9539651b809129c7219c9cf54e1922a3242877d0ef2575537e2bc84a91ba229aaa6ec215056a0bb2a6dc57914a55366a3a80f30c75535e46a8b20a977059449b9376a1df1b7410e82350fc643bc405882f138e233c9bfcba319172eac5ae8c8b16dd43be10e90ef2385490e2b88feca2bb15c40c8806aa1df08d43f1915d26fe4ab436e89c7056e490c36e89c720de0cdc15b8069299a43bc0b4948b22221a7c20082e70aee246c2fb88c123ee4674734844f018a0994a01537f8dba53343628c8d281630d40b3919521dd45763d482350fc61b748ae937f297646caa6aca390d6628caa5dc6dd299a52ec15f82bd29aa1b6c2b8869f02d243baa6ac19102c21a7c2bb90ef1cd3522c734800ea9775354a5d86daa9ab05840c983d8a99f52ec93054cd8af224dc9b28546a98301ac7f4819106bd52fe0b0869ea97715c44035261a4c201aa9bfcde922a630d49bf8b5716d24b1c816537f856e43bc7dc8d2b2785457695686dd046a1f8ca3f86dd056e30148ae8c3521de490e10a8fb903f221041189256a32b4d94008515d8d42233c5ae902d16dd452e2f994cea0df101419b82b704420bb2835c1610d31412670e8a4f8e6e302c2d689b3149d3ba60b3909f26c535fe0b4948b194e0f6c38b82bd001d29ce02b8c0b136a29ca42bc857229529ce5ee85e31afd29b66a684be949f2f742f181c30e7508d610e82352385271e8b291b2924315e4a48442195d641c45674235a55a4abc11a88870842118c46d88cf14522a9457288cb16024df41cb90711ff2462c1a7834b0b2205ec1fd44218fde233c5148aa515ca2d244658b0126fa108247bc82d0ae217c426786cb0b5123ce044808b08dd20a636e94bb254108d611a92ac8dd3003c7fa4421a0e20e741a589211ff20fb42c88f8e85a316b43c542758ae217c42d44235843a470c374823504ea227c74482d104ea087495787e90f524aec4678c131692196c6e08f5908420e341cb8b1b160210ec1ff8edd07aa0f4c0b48167057a44f454c442194ca28a43f78519110e20a41ff842100d220b42b885f10b523fb435082290c12181c05484b506be0e8c58d88598402357a414ca2916024df4775918b1051108621094d3083230b458d42d184ea08d410e92af0fd21ea46e0889f1d1221647e08c79073a118c3f78519110e233c60991951602196c70e8f5905a210ac479937f0f1620b42b885f10b521a8439b85ad1dd1227e9f18a870cb62a4a168c8db11f2293c42b94c884eb087495787e90bea1bdc13a839d072e0b443838703138d0b4646785f50dee2d2444f8b0084eb4abc10e87e90bea1bdc3d482750e0e1c0c47b82d1138d137e4a384de884310242108bea938f4aec4678b49153224548d4874b90ce0ccc21e874b092923de4678aa485a3221c74484631f8231e43f792bb119e465454c8b01057a3fa49bf83d3185a113458d4275843a4abc3f4823505a209d474487a91f8231e42fa86f7119e2d2444f906f16022104835442187a60584a6842d18bea1bdc3d4842114e509d674484630f523f0463c85f50dee1fbc44382750c9623dc52742758f52236c23188591f8231e42fa86f70fde221c467919516024dfc47c8c2d10ae2c6c1688b7f23de3644324912704ea302c235819917b923de9bf9195160123c60e5866722ba1cfc2c4916a846b08d495646f7905a0a4ca674235846a1ba64678ae485a317d43388cb70202490c374882f114e52fa11ac6f7299a1b7410e92af0fd208d41c683a1119e4a8458d9049158d09ce2f1873e846b1ea442c8fc118f21fbc28c888711e2233c5528b6f16922e6437686ef0cb608d449d805300aa1fcc10582d1125e1dbc13c8273096a00c4118823b138e03b458d8b01015a0e8c30483790e5e035c08c46e98c6e18ec28084fd01fe4e7ca3a423590b23f0463c86e90dda1bbc7ef8235129123c63d488591f8231e428c88cf154a2dbc5cc86ed11ee23c452790471fbd1bde10e87e90bea533436e92af0f523704a6094cf14da233c42c889f16924dfc1ce86f6913f1ea448a840920de210444f886510ce36ec54c8b1b03b235ba42cc23910b21e329bfc41926fe532e7f491968def3f0463c8a4f29aa2dfc37b94caa9ab1b74338863709c223c43c554cb96de2dfc8f786f90c92449c60651ef96de12f496f8a778b261daa536c5f508420e741d08a7f299629b2210c08b010e1ea413b823b14ee108453f891507461024837889f10ca47ba210c08b01121084237506f8bea2454a6a882f20dd)) (q (ReplayFast.packedGroup 6 0x3ec40fd8c069e331ea410e808d0fca2f6c48c8eea97b71a8499f82c717b64d443249115004a12f425a912d1f82215c85c88cf108e416c7398b491602226461080bb1272247c11e893a91eb23d41b34caf995e4ab2775c6710eb614dc73d4caf995e4aea73dc6710c6d367655988d5158d32be10e91c3011a08743f287e71d121c945ed9351195e30d434b869902c2059c9d285ef0bd201ac66e883929da15f4194928899bb454c5319268995f1a84363933f225a3fa4054835f074a4a347f494cb056e0f640b3869322da299a5edc6710c6e138451f90b88e8f058406947258442085c99f948f195d1bde36385ef0eb508ce75383d4811b2f6c10e808d174a1ea45dc86f70fc61c946e087471e1e2e945d68bb916be2e6c1198b710dba48845dc87130e2e47cc21e929729ea219c6bf8c1d14251d1e0468bb91e1e1ea4046821d174a2f6c36e86f70fc62d7c3928b9b17722eb43a3891b1b823374581940f11a22ecca7a922111a22ecc5af8a591ace29a45168aa90e261c5c8f9833110ce0af46ce880b128e1db48b5817103f6081c2578939123e4c9c04b830d288d36764609005100933765d287e316be232c3a3cb9b0cc62dc425d92b08e4b1bdc0468bdb0fc62d7c5d687011702194c87546f7811a2ee4787821d0fd214640468ae717722f6c36e8ba5175a28b455487a90dee1c945cd87470c02232c58192a5041a0e5c83888f71016208c41291a905261dbca7a8cdd17023ad46a68d81a21239ea66ec7130e2e53ea3a3cbdb0dba08740468ba5175a1ea45b88e3f0d663704468873917661d1c58183971b011d1e1ff89730e8e05840b4894729be538c509474787fe25cc1a284630dba47e41ea8b1d083210f41c6823b23e60dac3898199226e2e02392c6f7011a08743f48bb917b61c0c38389150bea47cc199874715ce2e945d687251dd62c0a3a3c33310163c744338f188e4b1c0c38391f3087a2e943d483ff26d21d1c1d184e10e491bde10e87e90a3202345738bb917b62e945d688870f522d2c1ce8dc10c961bdc5cd8cdd119618c45814cdd8dba28b45548b711c7e4b743598e1d0e6e302c4d985e30b620b4237bcba515ce2d2c1ce8bb919ba1bdc33b8623119602a46ce8b028def1c0c38391f3110e1ea45b88e3f252e1bdc9538fe925294a9e5d28ae7073a29a45168aa916064a9ca8189cca52b1bdc15e83d924c21a540b08f4e99bb1c0c38391f30d1e1b2499f8f4f261d2f6e0468bb91e1e02345dc8cdd17b64a5c61a94ff22a646a45099141905a490a5edc08d177233745ed8b7122ca4a5c200882f056e533494a4bdb8d4202345ed8b031772337410e8ba52282100499f8b9b1b020e5c57387e3205a2d7a8a0c6a1011a2f6c5818bb919ba08745d28bad0f5253e45cd8dc111a22ecc6c092f1087647e476e818702d2537c9704d81974a196c5818d8916be1f8c5739071041a239c1a54bdb811a2ee466e821d174a0ffc5ed8d81175a1ea436691651b8223445d994f5128e450294ad40107b12f6e66e83ff011a2ee45ed8d81a9fe4a525edc08d16e233741ff8bb9043a2e9435094f9173637a432d88d11766534c58e950706fe0e3457387e316be2f6c6c05507811a08745d295070fc608cc5af550799ba087404687a90fd21464a8354d387fe10eca6991f91dba169c0b494cd1425541e5d68ba515ce192c35088d117664b7432d83ff068a118c5348a2d1552541c476805b101612d430480a92a120d7c1d18b1d04021c92a84c22903ea533aa83c3c1145a2aa48a486a1224553e65dc94f9252d54160fd8d4884e724e4605893b1366070c1395503841a43daa80c8530f1616cc82454898566086c8da5141a80253f266ec08d043a2e945d68bb929123c3c5dc83dd11a22ecc66e89c7105e0b9c1718405299a2c0ca079141177223445d989c7105e533403486c512360d341a580a9041a2b9c3f194010d3e15dc2fb88c11082219c92b91f31cd208c4a2f8076a8031a4c0b49163142533765dc83dd11a22ecc5b88cdd2a02202c17588ed28fe5002a80cbb911a22ecc8a99141986a284c8a094e299bb2ee41ee88d117661a840c98947299a54047f485991fda337450955019606503c816834b16be08343f18ae6a91302345dc8f0f011a5224a7f808d261d53fe61a915314260afc76e83d9036205844a394e2a9132ee45a5930f11aa2cd43508bb914d228b4554888729f22e6ca4485a7105e251c4e3818716e2196c4e68b0324c21ff434f5489a9f25334a4494e329f6284c2bb8cdca913059ca44936329fb0adc1ec548982ce0f541ec81b5057e284c053869f03225222a7dd4e323e6284c15e9110a9f31b2499f894729f20adc432886723e6059c1ec54f9856e53347dc9111142553de7c1816129e70c241ea547b855e0f4a3a3c4950e8e07840268dc10aa541ae835806aa1df004c8494f4f928e219c7a7507fa35210f424a4ce9875e088414c4c8b99f6278223bc3df072a11a2046c08d255d08d620c837a811b08748e192bb011a51ec64590ef046a1f8c3d488cf17562e643318dc129ea4e5c23b8d7f14563074a1f889702ce538a23bd47b011a233c5cc866321de1ea411a87e3191653cc5d58dc129ea4e5c580841911f2210423b8ce9145630d47df9315089a10f45e38b491236462c83f4ce9857e314467488030aee019440589c70eda) (ReplayFast.packedGroup 6 0x3b7c8f98b1d087a4742069cc3523660194069411d875e07ec5dc88cb03c219f40258b71028e051432480a90186035c3048d91255e3c3c35086dd07fe454c3ae8a130bd21a6476e92d502ce47ca031c05308522e045dc821d174a2eb40468bb7148607ec6e0872b103229a45168aa90fca14643f382670f522d2c48c88d511962cd45b8864925ba3194957806315920e7c05b811d0c5618a406f80db0a9e33cc1028ee68a9f24e4605893b1366212c2f0888e823b1cac28c86890dba04741638d3f037a521205bc6bd016d047649c8c0b137a24c437d80470239018e1d9867d0096153c36e862b0c52035c27080630289153e33e83b30dee3fa41af80a90186032c304806b0d42502c3af81d719b910a610e8053174a2eb46e08bb9011a2edc52187a91bb21cac40c87e50fce1a24380867108522c0c46a820f166a1bb495789210dde2b243928b710d8a153c6464725a25e23a46d846f9937e2714605898b0b12223c62588948ddf2c0c33883b503c2012c8bd8147028a2c7497880a901ae4f441b3834d057e106474b46ed960628b45548b4b281e0fbc301834d0b1e05f43028ff68853087404687e50ce21c040298bb9174a2eb45db8a4303f637043f386ed11961bbc7878429087e10f45ea91f28ddf0ebc380867103c2012c0a280f7255e3c3c49094d917aa513a376c345043a02343f286710e02014c5d28bad1b822ee45db8a43145a2aa43f382670f522d2c48c88d511961bdc59a8b711fd23bac96e86a1267e459c85883f3255e24f449082b712e218dc888821103da00fa029c21d00a6470a0aac06f20622624a5241379726193c5bc4053843a02343f3813702aa014c85c88cf17562e649508b7f108e39cc327862b001b003447c4053811a055409b821d0fca1f9c37687a900a642e437788d7119e2eac5638b011762211c73983991b8223e411892bb124210646bf8a2b1dba0afc1ee8c3703f11bbe9568847119e2e645638b010732199c51f84e110523a2405c860b1b7a36c43b4872d111d1bb610e808d0fce1f9409b815500a642e43d486ed119e2eac423804b0cea370451f88f909c24a3495d84190aa624846bf85d11ad64364447880b1fd91bb633a86dd1f16233c5148a65154a2eac5cc8b011636211c376838524ae090411f918b147e3f7c270882916dd014e02990b9255a211c4678dc111f24a3495d841912420ffc6bf8edd1455014e37c945d255a0ebc1a286250a32099c3d48847119e28a45328aa517322b1c37686ef1f5228fc73982310e4a2c6c02988cb16dd1c9683c837480a7368c1208fd91292014c4d293db096a13d237cc04b11964ab433a86dd28ba370451f8d791b31055610e81552385153e80b862288530ebc38083ff0e4a0f54a45874706bd05569568137011a08743f287e7119e05545da8847147e39cc47c84e1046210642159351001a18ac6c886430cae2dbc5638429076a0784025870718e2426a006c4190462035c1b1800d163510ae3808e7a82ab02344678bb5026e08743f287e70dba0554214c4290cee1b146e08a3f1ce6188c27082311196323431b81830daa405c19a83b503c2012c14c814500a20b9c92e94bd1bc905e6124920e82ab023474488cf176a211c5528a65145204dc10e87e50a321f9c13387a90d12370451f8e7309c210ac580854f26a247bc32486f90c4e13c442b8ac701720e646ca8119023600740bc804711b6055449748578e560ed40f0867d0096051c0a285530152028406a85d1225a05c49fd86c180ae26ec360454f8dba39ea215c23109c21b745da88471cf64d44313842b158e153c42b442b8cfa10aa42bc3af04622c6c8d192ba8a9f0e3c47a442b875e078402581470aa6032c2e885ef112601ac18a8ce8885319dc36284cf0bde188c3ae88cb191a078480b4235857e07e209bc08d043a1f943f38137046a470c956851904ce1ea44678bb5145229945528b491732211c4658b01072a495c1188dc11f5228fc95c84e1251a462c414949b11f2106421584290a9e4d44327862b10ae035c49d837b125e24e41d680472072072408f8ac68a9f19b44908d7f145e0afc97d4235843a02343f387e5026e233495682350dba470c4678bb51692211c73988f90462153a11ad1c30f523a244678bb516922e644238dc1147e39cc95c82311132016495080d7293623e41d28234913308c45da88471f52196c5528a6514521464312854f11f2333c377928d124222643508c352366436411082b703f122663048607096a13d44d189a9134224b418d823d1122248c40e80b11271153e20c842716360e941ba4137811a246410e87e50fce226409b86dd0e021c0c38388cf15324aec94682bd293611349c683da826f19dc36287a9270e51f437b875b0c4617442f4854f119632340c480a301a2069c36a816b026e4ab48e188cf176a2a64423832924ae223c118880b0ef60a645edc2e718e52266046821d0fce1ea45ed86dd0e021c0c38392ad180e470c744935118f23f0442b90b9119e211c82d8b4923de2c0454c8899072a0bbc8c58fb11819301e8e18e8926a2526c6c883a501ae42e495d88cf1ce62a64118844d06f52f6e956821d23864aec657808d043a1f943d48e8917b630d478c935118f23f0485c928d119e211c82d8a3f1ce6454c5a491ef160213c411890d9072a07b415f81f92316))) (q (q (ReplayFast.packedGroup 6 0x1bde1608293077a1fa413a840900a62444136886309be01ac2e888b70bd614dc2a58fb926b62efc37b8a55122246e45fe890512062ab420c84490dba4cb4007909329aa1cda37bc3b1093212440de81d508922a64009800f29aa1cfc84942c1877a09b402988630dee2914033806523ca200c16087e3169e337493680c727ca49b434c80a70dba1c5406b8e8b8c5637668e68b7e8583014c43188030dee291403291e500ce0ef4149826d0582337402687e900ca32ce8438cb285832914032805310c6200c37b91e500ce0ef413682c119bb538c38d93950d310b06065806505824f9403c86990dba1c540538bbf01ae03c49f393709967014c8c889051d663c8c4598cdc948b1bdc1de8053146b51144318fb9126e20049df857924da52ec00788578e361a6237bc3bd04da014c43187a90dee019c032840702c2532c9308c231986106422a8801057e525c2bb8579145628e451989db005e265c4d68a3713b200ec01f8a3529aa196c63b838b147a4d3425a8e8a8def014ca22906f077a0a4c3f4827500d6014c43180691f720adc2028857232e425c60289db146e274c51a841914890ef6136805310c60ef46f489110dee200c400868f121232cc8434d7f922232441af8493045232ce22594e28def1104484869117d518ce22a92d10c650ef61de8b6f04da014c46a8b231966019c0c38193232e308c49b86f708aa18ce009800f14710ef61368de90d42014c43183bd0fd218cc3438d7f23ca36746598191032624dc40188010a221a3c9ad8dd9042e0d7c1bf919108323a5c88a8ee70976370a773d4d716b93a5e5ba8b7f164a400c59d4dd9a10e46426bfcde91966019c0c38193232e49846118cc308aa0afc49b934706de004c4ee8093001e3bcc8ed80e11c1a27826a3c0911b3e424a319cde9076618cc8f28cb30322064c0c6835f042e0a440a3813d0cfe324e079803a8c670ecc6f48cb300ce061c0c88193031a465ca608c2308aa0a440a3813d126e4d1c33f863329d2351a1dec26d1bd2014c43187e3192637646bf8191032624dc401880107f21a3c1af83bd232211748434dd98fc637a402995091afe019c0c381932982330c1de4d7f9bd251140294cdd8d02154a649c7e304da37a402988631926200c400944507f21a3c0c8819306be46441bf83a708324cbc9b84cd7985a2c12659cde92889324e3f1826d1bd25424029886326ca24dc4018801288a0afc34785790d2606440c9948122d239a420c8455295643fc77949799ec2324c3258c65209d238e47f919f0d3d09b6029886304d9053e3b68207041e45ac4d484bd096a302c02b8979130e268c4718caf064a224444a88492062053c7f780e501c613d46594caf90961e341798890989708f43c64c3d8f8218aa603c84b111240f45ee4ab7856e215c6028a1294eb02cc2f249bb8332073a4d4c76d0bca1daa4c5c38b084a383a497c6670cc22d9247acaeb1f222aca44ccab70cb62af242bc2b722211bde15f8f828a9f05a403d424785ce0b8c14c421d82c2335c7c140d58ad215b428b408d8cfa0ecc06581dd1c8d018e2fd855280a7087404687e50fce1ea40298bad174a2edc5dc881900c62e6c06a8247160610a45b8854f1592199c5fd88d503f62cd46e092af0dda20a45c086f7142605a442b91a90ae2438a42bc16922220f5418482b7087e4594a4b48299242284c0b48d7f194e10fc21e91f28a9f014c3d4821d011a2e945db8bb9175a018c5cd87e70fca03541238b0308522dc45168aa91486370446a81fb166a4abc376854f17023ad463286f71426025c0b480c5014e035c078862b163a1bac97887478c5a13c437ccbe106d11bde2bc84a909c218a43c586dd10821bbe52989c68a9f153c4908a128ddb0afc0fc823104961e3458e92f110820d9420c8a228a9f05a4912442990321acc32d8eb10c120d24476424797362edc5d28bb9075e153c359865b1d623c3c0fd860907fe29d206ac05300c62e6c0468bb7043a2e945dc8819175a29a45168aa90fca14643d48b4b01aa2c0ca0783ef17f6083c6ec8dc10c061a8435986b70d720d345b8893d181602a44ce8623097e190c33d866d093a43f45c086290f1e0be47fd40d580a6018c5cd808d176e08745d28bb9175a1f943f382670f52035456484291702153c0e58819073e091c3338eb103f629a45168aa90d6602dc96e860918ca459c6cf80a907ba1bac1af8f89074a2c72214c1cb10320e7c1238a2d1552146434486250852153e4658b7088530e7c33388190d6602dc96e8d9f127224f48aa89bd12661bfc08ec047249503560298063173608745d28bb9011a2edc3f383b3175a290c0fd88cb16e21acc32d916707ba034e61e835e80c71cac0468053176e08745d28bb910322eb45168aa90fce099c3f287a90d1237645218dc103f610a45c08063160623541078b350dda118c0698ac90732195c613872518ca1be45b886c50cee188c0549017069a017c1ee86fb23f23b7c58e40d3a55e2e045dc83b503c219f40258147028a02840698b710d8a502c06a87071e1247cc21d8d2081ab1a644e3816719b9034e0548b030c0244b477280d511d2019c1a6949d25e1018e029842917022ee410e8ba5175a02345db8a4303f61f943f38063075e04745648657255e3c3c1ff835f119602a45b886090d42502c06986dd0e0e) (ReplayFast.packedGroup 6 0x1bdc48187191e4e4c1a136c3b5092d031e115882f00a609b4063870528fd031e029822b114e09b44a381611846218c522880b018e221c13a8bbf12061c6438d84df28d2004c0488a991ffe0044a6a860289bf1c6c38c86a11da61a3c1ea8c5108a64dac51b42758456251c136816100a6218c4538a45105e202c06387a90d9a271c5f7869d0dba1c6ca34857908423ffc008827513b21f8c6e28ff48843114c60e807884eb424c04991db002233e44f0426d84da08ac0298863114e291440580c717de240c36e871b0e0a4e6c3f183bd11aa09d49b843bd88422caa136c05310c608ac4538a45105e251c40580c70f521b3499f8dd92926240c36e871b04da14643f18f5319160ef413acd11153109b69bf8f191dcd08ae1158e8b00a6218c11589110dee538c45580c71fb209b47848bef12061c1413a87e3064e09fc54c432792223c9a13fc00f21523ffc7fa89d907d241ca13ac0531222218c3f48fdf06762302136c05312223f6443186f729c61b14366916509be3f7c3f185eb04da1a3c9e9930684db1bdc4f889090832112486a826c845722ac029886304fe291411582750fc60c9c78489030dba1c6c382946929c6276a193c8630d8a45943658fdf066e2302115c053018e22ac13f83270c623c2438d94e30e0a1c647ec88630526256c3f189c929c608ac2078f0900f2257c7b4944492bf103c431931b1209256e3f485f711820cc4983463190c62982193c0531f0609fe4558293018e014c431890f116618c42078a330fd20c9c38c871b0e2a23fca71895b1e12257c983807904fe01ac0af80c90c460654342812d014d09fe45a8d47056209fa4adc71b0e32459434793d307f10c9e31888b30526014c431832722a62fbc34c895f14790c9e3d486311466031c029890f0fd2099c20788ab0526218c44386890d9a45941638fb91a4a400c4ad8bab16922ccc5808b9907be0e5469394df03f649b48da8097054a46440cb841908b211a423583c916360a5c0e48153196a0c9a4adc7a900a6031c14988ab121e18c451987e904ce1a8443191651f723494801807f058e3b9c36693e1276a4cac46a866318f2359c51a8aeb163e537c301839524da14443b4919114f61064903923b12b6316c5925003926e0fe251ac8d51469349645591650f5218c40638053081e351c0fd937908ae2f1c8018b49166634945805003a6561db446a88e715d627a45824a3380a6031c318840f121e22ac14988630fc628cc38c871b29c608ac5308f09139223dc03c8d4700d63da60af80c90c46065433d81e89a8f0ac48da4a33915623dc318805310c628cc8a98bef0d3228f69ca94e3277528ce02991911156459402980c70c62103c3f188631f7208ac8da82b121aa49b449b8d47001d18c6029890f1156218c13a87e30c621b7438d871529c63da4a348f0913b7278451989db19f228f27b4cf6922c918c64318f69138d09d645580c700a63d4c13a9165236651a47848bef0e365394a7189df13b2274c3188a2a9fbf3e0c38c85f69fb3019c03494449f07218c4814f1d99f62eaa78cd3e119f24ed2784c57921ad3bae9148b1a946f003c51589ad13be28e451b802f132e2732745c6d700a5351e22c93711917235497c8a3595d60c5c58f48ab818e23321fcc0131fa909d602988631ed109b60079342818f232c063421da056062646a83671609031e029886304da09d445388ab128e20bc5228bbf018e1bdc205821d0fc60ebc6488491031211241af82171206524c36e8359801e004c1ac421d90c61bdc10e90e104520fe44048577002215862249472843b102c37b8bfd120a524ca55841908924d72063c05304da218c13a88a7148a2efc416882f128e22a4405821d0fc619fc51a8d471dce4dfc6bf83dd018e006410b851326be2414481871b00e25042063c0c7148a37644828903210e1b7438d8e8b01ae322c0f485610329322e1d98c8b02853a2e7368d9116d1031e06393310af249b26a3c82f114e218c482890329261c6c34788090576421a659c3b3028e322e148835e946b1f8c43181612996498461182bf10b31154522890329261b749b5800f06b3476c6458092843b1ea4029826d10c609d44538a45105a20bc4a388a910161fa428c821d10b228d400c84dd1d164dc46bf83dd06b201343408cb286b3032c1ac8d469d172414a49845c9aff2ab44764d4786be0dfc1d383bc955b2354a0d435983f60fe4404857706b229145df89051206117436e869526e206540de8aad19bb1ce49f04aad8eda4a1251aca45146a01343408aad09ba32ce2a98bef0a2d28d651a8aad8af22024843890490b3218c42c83f910121a3c4814a458e2a240a51ac0cb24da057c053869901ae03cc36e8bbf1d15216643186a10322064c1af837f077a0e9c68889051206524c6ce921508b21b746a343bda6e24ed49958c7922d623547e08a7b16462b3c58282c1896a216210ec82d105e251c431840702c2532c9308c23057e087422a88870d42240ca4986dd0e2a4dac9868091001e476c54c809321261cdc51c89d913a64d34304858912f109d6136805310c60ef416089110dee538c13a87e30676230451a806717de17da51ac6d714691bde225871b121109d6029826d05820a4c1de87e904ea102437b8a45009a1b5c03291e510c632cc4014a4580ca0ec406581db1afd)) (q (ReplayFast.packedGroup 6 0x137c6a3805323261ea44ad89c90782234454b8a2914ca2a945d58b4916de2e6457291ef16360e7492487f31b76319442089090832449ca644a9791a22dfa4bcc2750fc614642af87a900a60d4c4ad89c9018e221c54b86dd12f12a5e13a87e30a32157c3d4805306a6272426f80c72326400a13ac55f00a60d4c4e480c7147a351c3d480c700a60d4c4e4855f04ea28f242cc451236e451a2afc8cb01db014c1a989c909be031c44387a90abe2f8c36e87190e361c144ad889f10b214643f18a9701da2e7456e8b4117222ddc57c92490c56319456586a11ca64c5465ac01100262762565cb671c3a295c50c931f0e721cdc0cc858922a103b6443870512b61b7454b8f530e361c6407686a11ca64c547ff801100263fd41068a3921ee24d2076c89f196a343c0768a5b15f62da45a18b93012628c46ac82ef209218a2076cf531a1e227c7e08d811ab218ac896911518ca3fc425a8c1b0e721cdc0ba81990bc603b44d98acb1462302a6c0cb3916ca2bc48108ad50e721cdc5188ff903921624a614cb596f22d845ba8a0d149a2cec56b8d591c3a49243f9950104e52a5e44f8a9690b31ea402983530abe2f8c382895b0e361c644e484df146e394c482801110b12f8e26f835317c61f8c02991910832114c22884552926003ca214c5b8976205c9ec86c097c7014c1a989c909be1ea48c88455292628dc4814a3d973e2e9c5ca8b6b16b22dec96784eb097638c4396927a93931c5462d89c88abf014c51e870500a628f438d871906a6137c2af88ab9ca62a622afc7a9018e014c1a9855f0fc622ac3008519147a1b744688d80947b1ea42af87e300a6137c0638cb510de2f8c8c8455f80a60d4c45584df018e1ea42af8705147a2e9c5ac8b7b19172fc442089028abf014c1a988ab018e2f242af86dd1fbd157e3d4805306a622ac5e484df018e157c51ec8d117562e8c5ae8b7f17e221048b48e8a8abf2e7c5d38bb115fa2d145ca8b5916f62fc41ca884114b224248b48419256a1b9c645435389be0f04063888700a61ea4487855f0dba1c541a9834511962efc44f8a3d0a321f8c4bc88d1145229945d58ba316922dbc5cc8b7f23de2b9470e862b073a492463287f31816509ca6447f3902e1fca4bccb9f174e2ec45a28b9516d62b845bd8f1925ba25e43044a3d8f522efc9678275102b28f45aa435380a6157c38a86dd121e031c44387a906a62efc44f88150a321f8c7a98a9711a228a45d58ba316922dbc5cc8b0116fe47bc57294671c4a28c46328605209d2a5e5d88afd14be28845a28b6b1e32273240ad2cf152e3bec9ef88d11e390d4e029855f0e2a1b7448780c70f52180481585190fc6360428c86011a8e3d4c38a86dd11a228a45528b4917322c045bf8ae526fa28c43279071255620546a684bf133e015c1f6903906a536067a98b9f174e2ec457e8a9f14422e545708b7b15be192c6e2820d0c9e35344118d80a0572f247efd2b51ed323449cb485390a6226e620878e8abf014c44d890f09be031c3d491690abe14643f18f6911963f7c8018d4700a61f8c28c889b22d21ea44688a2914ca2a945d58b4916fe2c6c572838b04761e3c278820094ff23cc53f5003973e2e9c54f8a5f14422d145b58ae1162e3c6493d82c187160b027efd16918523acca5484531b7e140488d8015186a37a43bb4f6980a6031c26f889b0abe1f8c3d48cb5a2d232d46a388d117562c0458d8ae51b761fc48384cb597622bf44edcb4507de51922afc05309be226c45388b5121e031c3d487e9196a157c46594ed1ed2276c6a382759fb24f7c46882751731276e78c89da9ed330a475986990d2e114c1e8836f0ad249822afc55f11993c669658bb08abf014c3d484df113645a465a8c35018e1a6434b8167038e3da478c8b9f17622bf45a2839514b2157a7b4c22b0c6e45a489a4cb580a6243c06386a1196a2d3c7b489da9fb323445b78b5d09764b7a7b4cf691a8d2a5e54b8f6917622bf454f8a5f14422d144e68b6a952f286454b8a5717462d9c5a089cd15f13da64688b6f1b122d7265ac8b51136014c48784df018e45941638cb51196157a793cb4917322c6c5bf800b158d3c666a38e8b91a228a45528bab16ba2c6c5bf8d2589d61e3c5f888530fe238343b584af1881157e4878bc911361ea48b49191178e106422984551a4a157c6a3c8d11745157e4688a2914ca2a945d58b4917322d7454c8b1b16022dfc2758d2d0b5634ec71682411c1e24ec25784a10abe24e2692cba716f631946454cb5a2ca014c6148eb322d2106422988cb06de16ac16387e90f522f1c64588d100a62d2458d8b0106ce38b406b8231045618ec320920d0d3e19bc0b49403042a00fa645cb9f174e2ec457e8a9f14be28845a28b9516b22c5c9038d671c5a09043534c5b948a52a4a49919110e24d3a51ecb9d19f62dda51bc84110e2024c51ac011001e004c9f64a33a51215f24edcb9f16d640b45ac49c98e2a2914a49919110e218c41b7495f8bea1c14a3e92b30cfa53ac85a495b8c862efc9ad87151bc218ea460c459153122ae38a8a4529264644438863126c219b41b746318e2a06d40d8822b0d3d137e06392c284eb2eac5b7865b18ca2e8c6ac8aa514ca28a45ae937f272e13ac5f884bb102e1bac3c782fb27b23032115d4a92675031e02988630456229c06386d700a6) (q (ReplayFast.packedGroup 6 0x53c05c90f29467031c0aa8247123a118c3d493b511aa28ca54dc699035e52a2519cb291646506c32d93b1224628ca541c00f002243144ec4a3d875e085c1af4a3390822cac4fe8b3114f62ca45918a431f5210a44e8c2d32291091e063891d0c96014c12389d092bf12d450b838506960f0c7074247818e192c123495b85a615260bd9148850b15c461542478fce014c3d4824682ab0554961424792b624320aac64b018e1f943f3805302aa244c3628c8d0d2e15c4142824717460f8c6e08896850b1b1434b9153191a1fe43ff8293112e40bc0b288cb00ee103c10a81f9050a5372123cc8d048e0f8e0d8890c848f19dc362889711960f8c2a18549121a3d9c41f875d083201c417282e9037a0a641bf88d5240e2c7a0aac6010c96031c3f285190fce099c02987a9123a118c123895f176a2eac59989c902aa1a6434b8571121a210443d878d153208c40cb815b18e201ac58d82c7029505564e48bab0f52091c5998bb508c6180428c826722ca0b1c4e8884110f61e3454c8231032e052c6388b1a82972dfc5cc8ba30f1613c42798fa90f1a2a945328a291b4609046208be102aa24ec0a5896d1332027c25f80af04224aaa4e8c90d139311242258a9892bf014c06387e70fca192c48e87a912b6257c9da4979866a123a4afc2470f522434420887b1d92257c8a98699228a05940ad85710ffe01dc0358d292785257e486887b1d92459436583350bf6257c3218ab9076a012c0ea8147091e187417582dd0aa6301428b495fa2ca0cd416386a1032e210423182670f524ec41ee895f12f2202c46a878d166229ec5928b0504822244a028f1292f31a849d883dd22ca0cd43d4829329ba25e43ff82ed03f64bb4521932a92f3210434f81651bb601da4afc3a9091e06a41bb495b923a1124225847d08f2004c007805d0022276401c801b25b23ac2123c66d29524adc9ad89210a7e22dc759884110f636fc07e81af28ea1a6434f9363056a085435087f9066a0bb41ee8481048e08c49d893b2916f11243188dbe8c97192c961489d8096366244bc6c5191a19dc41ad2c50c45192e063805310f215dc325875914cd1f7e9da8baa8eb3169c34b464b8aee014c43c88008abf2dbc5bf8d951601031e06387df0fba013c029864b112e1b7438c871b0e2a1c145e488c70cfe157c45b8759106a20ec0b0885906b2114c1ea8fe92352062c0c78dab076e051a1acc01106b1157e3ee882b0abe465400991db2126003c0498a39154e278244bc0c70c96014c8c987dd0fbe22744ad88b70eb220d444b8d7b28da24224adc053018e1f7c3ee864b23262274a4988b7914e1d6244ec86310563f74a668803126e0afc44e88ab23b6003c0498ef313c242ac4e948ab88aa522c03b489d98520dba325c0c700a61f749ce80532322014c3258f8325851fce0d190508fd3166434f46ef873a349c7cc8fb71f6607fc7de464b80a6031c3ef88a7121e244432587dd169e4b0c443893724aa232451d86ef11824dc2377caad11aa27f45208a7b163e2734591464b918e031a2afd365128e058461144df8aee09d4a538bee86a715dc37742c1880a522213ac947126d03b6350869c818f031c0768d47173d03b613a805301da24444e480c706a61c1426f84410582192c3f1855e8583244448488410f522e9c5bd82c117e22b843f18b588c971c144888fd90d423a7c44e85f30bda1bdc4848697089228ca1a9c0ed00a6137c22082750f5224444ad89c9018e0d4c54b864b0fd214642af86dd0e321c6c44f88d1145229945d58ae5153221c43148bfd09e22c6c1c682008abf24443d488d11756157c572464b952e110448887a90fc60a2c7ec92c71df633ec74c8bf086a71ea44888887174e2a7c5108b6b16f62ec45ca8f1913f628f496e860909761f8c6328ae10c960b0436e873922061cda160c9f112120d4c58b427581da014c26f8441058209d448887a911a22eac572855f0e321c6c455455f93e2242458d8353908236ea160c27500a603b448889c90f521f8c26f844111a22eac5ae8b7f1b962fc213ac05301da24444e480c70f522e9c5bd82750e0a3d946458b5884eb031c02980ed12222ec44e48b7b173e180444388ef0f522e5432782750fd214644658ba715c2192c5108a9f15fa2b7c1cb820d20e2442403088231816015c4e8899f097e1274632885d0f1509d602980ed1222031c3d489c916f62e543278ba70fc62d645f888412586110448486dd256903b63f98d470fe6014c26f82750e0a464c1a9855f13921ea407687e90a32257c35082c091532dbc3248b7e858323445148a65154a2eac5a48b6f15ca2c6c16092de81db1fcc02982750e0a1cac26f835301da157c4e480c70f521a243f18fd90d4225e432192b3115222dc2f994ed20d525e67ec808711a228a45b78b5d26fe47bc62d40879536021c54147f380a6137c13a870523260d4c2af89c9018e221c47787a9173e2e9c54f8a5f14422d145b58b7b17622c5c324838b25ba31943f98b590fc6257c57086a1047649ec3c784b504011fce32484eb17e212ec680878f05f621749ec88251b0d09d602984df06a6157c4e487a912b609d43f1897915961c6438d88591a8e1b7446893e3152e28a45328bab16922dbc5cc8ae523de2c6c3158e1d24921fcc63280e918192b2e4bc82750fc6157c1a980ed068a) (ReplayFast.packedGroup 6 0x15ce03f80170ae605ac34f4a778bae16cc39b4a3b8b1e29da4afc3a70209052e0a592c2916f01fc03e88808ef3244c4f846318ce6040a0fec74f0d2d052e0fe872b0296031c02987a9118e18c451d87730ef2232445b884110f6257c5da8a29154a2ccc5b78ae515322c040cb83c7177a0e5c1638b49064642741ef8fb1112211c42c6912f181d2f8e4b381ce92bf21ec4208ec9078e2ef41a1840f05da1ffca51869712be1a7c86a81af06fa50a25dec9131e652b2e1f78f7e947721e42bb8155267e1a5a318c14b03fa014c3d487e10ee610bc45b884110f628ec5d58b5d153218c49c44a3b916e014c0a587730f5207f43f0842f10f63b2431893f492bf1a7c8b193bc8c6318c4658895f038e1a7c34b81af0e9e32da4afc64128f242f245bc05302961dcc21788c903fa231c481890d1002244c92a8a3b0ae215e445b8a9914664e541e381b51a1a2f1c7dc834d17b201da45bc053121a3b243189395078e06d434c8fb9268a1a8403b88d5014e2c9444bc0a9225910be43c8e92878f4cfc817869684c721ec983422b8b96445a0fed2c303fa21040a5949f018e014c43c887b04561f8444b87791af2098c2178517116e2b2c5d58a9915ca257c1e34acb90f621e44208ec92852257e22c8e5b23ad22de34091ae84c72484a548dbf035e03f4080803b0d3e098c3ff81f8885f454c123cde9048d0f1e5028b1a845707f4029887b10f221040a587a9118e08ac9c5814b03fa014c43c887b118e08ac3d493f484570f1c1b78de90d2e1a640d7822a878f014c1b78631048e1444a17942c848f15e48a994af23c907f6961814b118e257c02980c7029e2c6c1238ae5071a2eac11d87eb16662e645528a6514521ea45b78acb26e230b45de8b7f08c610bc216836901ce31943c7925313e60f1c45b81f103fa3e6a45bc23b071a0da4073842d085e357c1e389f30c4e4b9c89b424792be014c063814f1636052c3d487e1116e091c4638b5d17562dfc2758b990cc62a945148b6f218603a40738e171e3a12b43738be10f1d257e4af92c2955b14049ad495f80a6052c063814f112e257c3f08acb177e30ac55684632852235484a8be314822cb45988a7b164a3f9c7764c2b818e257c0a587e100a6053c48e890908322f8e46a8b2d159e528466b4acb848e14046bc8c4292bf4b0c0a5949f018e014c45b82470a2a29543b98903121a495448e844b12bd2a9e9cf8b0d00f1257e008926e848f014c4818247123922de2bb87731001225e463814a851f29ec8a442479d6622dc318844929520dba0aac57714a5053e95e890c8297031c02988ef0f521a243f2814f02961cac44b8247145229945528bab16de240c420815511522dfc632878d0f160a3c27888c11636090462092c31b2221ec54c819720a1225e3628c8d270e51f40d388968297053c06387e500a61ea41238bb5145229945528bab17462ccc5cc814b16de240c4208fa90f1a1e2c14788c11636368c120815516fe13cc2788c411b221bac1d78bdc82ab0554483414b848e2ccc0638bb5029e1f9c13387e500a6257c420828f11822c6c3008bab17462e645528a65145214643d48fa90f1a1e2c2708aa716fe13cc27890a7188209040a5842f1bfe232c580414b97462a94532814b127620744cc84bf22d52306483831111812a9e336935a92bf053c48180528e9b15dc53346c188963b22123c053018e1f940a7890712060554188884108321ea41478ec908961164123874d276a1e3446a878b14f62c9458284f30c9713c4620428f90f24b0a0aac3110c6252a462691171b7d053e1478bab1746014c0a78913169205545b780c70c961f9c3f287a912be2dfc45491ef18ca2eac4898b4916662a945328a29176a099c34486c1108223f43c5878d09e208c48538b1b258621ec54c9209158e0dd41d293028d832a945328a290e56243420c8a3316360e2c8449127000a12d488a93db23161b02519d21d08ae2a624afcbab0f5219c49ad863b09c2035c3c58841121a10643188a9908ae377c58d428fa76a4b0c029814f1226055432580c70fca1f9c4af88fd051d104ea1080f522250a3e420872b0a321ea42098a33265621ec42087a90f1a37043c5823109c2295476483752226482c147803b03f21ffc15a933f282d104e3d4867119724d6a16eca1f05ba104a519c8d51f822cac4fe8b3114f62c8c58f8de7164a2c1465792dd22d61924632838b096a4224212892d136a178444a832108ca3e2435e93b092bf014c0a7891302aa192c06387a9121a257c5194a9b835606d40a24a33921a106446a8fc1165627f453d8b23163e379c592916b0c92319425a9089160a487422b90a892bf106406387e500a618c4a5480d71b7e115c123c8d5163e377c582414fa586031c48e81550c961f943f380530f52091c420887b11fa28cc5da8a2914ca2a945d58ba316662dbc5cc8a990f1a3ea40cb878b1b8208c46388b1b029e368c1208a9b16fe13cc2788bdd18820ebe80f881d0eda0b34448414f8462138452a8b9916de196c59986a1029e2dfc96f84f309e244b40548231032e2a945328a2918e22c6c5f0895f012e02b45808077158e0ebc10b8a3d009644e20a7c6a117322dbc32d8aa514ca28a43f784630a32099c477868912424434320923b18e215c407b807716361b6c56381710322064c1c78a3d1602))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc43a8c508fd31fa46bd53a5a6ca01c4626879ea73b4b2c73453918622220a0f5c10703d606ea9c5c03d007e1e8a9c3c6970d32059c9b284a7007d4dfe2848be4a6f3004c00892e8a6d7480c9eb53698f3e095c0fb93af22ed4d963d18a790f394d762e385c30f394d6e3cf85cb0f454d560b381b5290d4d462e18550a36701a436391b29437286c1e983db05c64d5298fd16d263e117a9a6c2df22214d263db8d8aa68f004c00887c9801e3d023dec7c90f7a2d5299dc68318191ef63de8b9ca65f51ec035532d80fa02041858a7907b60f4c14e816106b54c9e16f929507b14c7e18188c2a62b20ac9b2530f856e3474403530da32a059ca45943f00ed465603e807f232949ae3bd926b17414bfe2208906a36f01fc6148455236e22da97dc06700ca20fa97cca2114be2a7c60652e9807e00ec32052e394862e92970cb0116362b1c1c1c3831b7900b65d18bb5005a2d7296fc33125b3093c1504cdd8d6636740e58cdca59753cc1ec52c7845a447a95bc9b50bc54ab631b863b255a140495b52bb860e0c341e952b98ab2155c2ce85fa957b2ca45b28b3f157a4c0457b4b9797222e5c5a98d1f17294ade04a8e018d3e380434c4d21889a348295ac41907030e041b352b184461e02956c6370c76129c955c0950d3d4a9e1888884a54b18dc0e38696a52b0bac20b4c8381f2320a770cee1298d49d675f8c190c8a50dc304526f8aee1a72936d249235e476a935cb9d16822b745cf87b72691494e2288bdea2830afc929926310ca00440b383d922823fa2929c867057a498a924c42100224b448db5247850a01aa622c83f1c623112912c71b11551b8e7f4806b02c21b8a61cd0ed14251ed661c845e8f271ed43c9522188422eec8db80929c7b01746df8e3d1de53d867b087370b623f867f0885c81130fbc42580890c06222c4448821103e11a439b8c0b20a63fea471c8e31011485684f82c2a41f13c43c552098e36481622a89069f4f207c7d351f983861cf24e5c9cb181547d6447884315c147be18d8890a3c32a648e1c455236d3a7e74f91b7196a10862108169184546de0b3943f235d3a7e22992d108aa004c74f51af80fa1c6c8ca88aaa33f114c22a8090a32b15e42a3442190f60af421085791011464e38c8bbb0aee21e45f6869f1bd238c41e888048c67114c319518b8f562fc43c58fa909e212fa8b7cb7b228a476a8b1cba7228a024a8a8cde91c614516229887b1a2d44e62bb94bf04e944de0f3818b29ed44d62bc82bf00ed448e24c83030925447e151829f0602099288bc5ad004144366208c08894312b42505109809a417272bc8c31cae22f2555c449155543fe007801321fd441e4218fdca207003c009801113c143fe0088a38a1ef20ac92a50af8b4217ea601c6a1267e182461082c71805373e33e81d70ebd0e4633e85f51b9d0d4649c893d123e25c4059834d06a20e441094d618176358250bcf590f62447c60547b1903a42ba100c7b1040100860108a1680531ec401440258c920092586c04b1619104e8e88412885f059421750559b7e43da705ce0b0459406e22b901a9983101c82a4a4590e629143ab8cc112061c7c03a8309101249542cd807120b21e9a7c4c36701d2039c9354e759cea3e22827c8f3299130f63228c3c94e73d845394a179ec2413a014ce7500510c6682d8318804b009450b50fd80264f3a734c1691cd12c3633d93c080c700e403144138766104a217c42f161943de02e92749c1701447054caf8f5632ba147c9fd051d43ce21e9368a1d701f4974501b90fe406a60fc7fd183d29c638e8a709507004c54144df8e32137a870c44518e1435e9028140a1ab1efc75850c58e2a443285ec7d722dd42d61ca8d2c9e9f01947a7442190f610825dec711177933a619a8ce8a15751a461a42958cd60a52849d0d522a51e5e0dc936a8c9b19343cb4f038cde3c0a218c3c108612f361a28bcca0f31c2c92350438102410a24fc585093d41ce48091f49f57069c7d54a07894a281a021c2eb008541be605893917ba312c48f4a81876a2a02835cf910e6e1cfc37581cc9f6b24e47de891f0dd64e424d4d03b0981107e20f8fb482ff1ecc8c589a9040e206c7de8939109205fc48f408b81761ad489640898112022c23850498dd640f60e187389897212c625502b909609bc3c6502190922f7280fc4a10c521b9c2b2485590aa400e120878c9feb209c18b4fe7905624da7efc90d06ee21c4437942a9beb13846fa4fdd901a00b27ecca7905413ece2888c769ac7212c4db4ced82be029a615c5590ab642942e58c2b12190e261c48d629633003c0098ded1632019c2cc8cec8f7b1ef456e4a47948e2cc2799c01716321a7a78ec41914953c4e59d91e116f53bee481887911813a7e00789d89d330c341324e93976a211c5dc4e8b8abe2b1a718c5a7107d018e01f807b00c5389600892e29c2f12ec5af4e0f97322dfc3228b5d0976385a65ac00f1969377e0f9803c9b9718ec31b81c71b31371636385690d2d36ae76489c89b331a5c883869e94eb02ec53a497592ea08426c3c0e706cd36061428a669a8f2bf46938b449633171c2be4a4797522d1c58c8a4715c5343e5bd8c2f15853436551890699af2cac6c18b3099732d141c58b1698b72de44218b7c98872ca458f8b05164a002c5594c2b80fe4bfa607c4571219) (ReplayFast.packedGroup 6 0x323414a80a5035e14342858c53007e528c9688eb28f2b4b0c3f685470e2a3dcc3bd86cb0f523914420887d0f2a19046df920908aa059c48e869f26ae157415287f729691fb63f685470e2a1a5c34c9045181a3dcc69e887d0f2a506458c4d3d8e2a1a6475991610362111c96280750c46143433780950c81303638a86990d2e509c61a816725124ba4008887d1c89151e60685470d8a1c146468bef22a6346c0d8850f00e211b22a3c8c7181a21cc2a38d3d1a36240c8498e5109be143c236879d00e20c343ec88a7036211644019363056a0972728ce5126ff21cc4818d1b22ca05547b9891d269b112c03a4e519a3621cc5f786991ee606c403a4d3d981a21cc2a387190e36283c5308d3d24ee138c72892f790e64bdc2bc850f08da01c41838757114e200a97bd4431e220c243ab4d3d8e321c6ca168c0d10e6298450785471a7a143c00b857927761a740338f1a9a7b34f49b252f38f962d52975c69726ba4baa977cbb50f7e2e8a13ec335091e09f417652eb8d3206c49d252d7976a2b946c58b488eeb1dd414942c5802a103c16251618d321a5c48681b108b6094c8b080749ee721fc808890308922472728ce51009e005ca27879d0f3e4cc434e84a304b6188c0b5925d11960edc3428181027917667738f2b27c628a45328b9916fe2d2439c8737209207242ec8f72a4ef244479851b591a251921dec8d5077946464638cb4981b4b0c2a3c54710e6108450783531a36115403a4a0f8e321c6c03a48b39166276e4ed8f2e916728a45528a6517322c6c5bf8b5d17462d245808ae51c5a4df43b790b51a7608dc25c8c0c8f3351944688b1b17462c049be89e88a8f283c4348799284e151c8c884551206243c22088b30d9a079c3e884191dd21f6402788cb0c263d9c1db909b13b64bcc58d4ca1a6fe004a459c6970d3230d40b083cd07a24a2403a8a270b8615a48ff806b1bbe46d23ccc547141e1c6438d942d116645943478799294e304622994128f3321a43cb948919420abc19688a706260a4c3cc84a891671c6c38c942d141e21a445980751ca601e4488816921da4b2c2be88cb1d9d22ce507854710d21e5ca448ca1116a229c4598c110d2a129c93b83da98230a4c254869d0b521e640b08c1100d5283e4638547141e20e41494a0f8a8e1fb4507942725ae1b146468697186a059c94492eb285a093443e9160a5d74a6c98852d7941e509c96b8e4510fa1fa47008167285a4c4296bca0f284e4dfc009911988aa4c4a507c8c70e32151c3f6911925de0a4c50793ab291144662a387ed04ce1c145e4871b0e3250b436e87a925ae522471e8cb5001e43bc88191db003627944d68997005e177c6c18dd3101a232c7ff8a3b112a223c813873d070a083c14b884522323aba96bc5470fda1c6443f825125ae143c3d352d78e0a114c8d588ab0a8e1fb443f85fd2756129c34e8161107224742d491a9065e4b5c03548aba2ca1b2c34882af26ae24722a3c8ab118e4bac284d427270241142848546a5d722ac38c871b15a34bac9b248ab9156509c7748ad110d2240c486891108aa45dc284934d118e4bda9a6d35d0d2d4bde8bb841922ca4bdc3cf88cb1ece08c412689db163638b45a449db91a2276a97bc07b02d21a7c2dd85c30f42097419b88bf05d64d32568c8ab25ee2b42774d42706c245a4228887d1dd238f297bd4270d8a323434b816725124d74a2e4ad191564bdc22088ab1c8a21f43f4942715a24c4e0b394869c5f075471752f79c8a21f43f49427123a4824568d369262522ae38c871b0e0a231ca558869115645dc48888ff11960c069ed830107b60f4c0b092951d9e17dc45f481395a22f1c96494bb168a204c5a44ad1a5ee2d04576907115a14bde5e394bb25932e8c96492f6a97752ec580937d069d52ee8698f2ea84345943658691055e0cb42fb942107ad52be128922ca95752aca5784410e0a17f438d88391ca25224a2793db0b5246a41e954af8882504aa55c7190e364da4382891d115621fca4494a7801e4c42a52cb951ba62d62566cacd1609528e6cc857d1c02019c6f24e518e321c6ca2e48ab9ca245da30ac01702d222ac0848c350c2a029a0f5c45502ce07aa972c457271d0b1616292e4a93f072c55950a5a14a4ae2a4dc08506f9522638c871b0025329665284211ffe489638c887906a546be00780130071329603f91ae93bf108491289df1ffe05a46525485801e004c00d5481964a2c146178ab286530ac41948312980335346004fc59f8a2c02a3ec8d5163d51ce38c8cbe994b1c64652546da7ce4d7434f546990ee3cf2a33c8750e9951762879364a89f4d742539364a88f15e46f6544390ee20222b9c69f0d2e061c2b9540182ce1154a00542f90d245daa16c0190022143c43f8f34a6d30044968887f26d150a643f807909fe1e72a13c45320214e2e9c58509274a4044009450990fa14243ce5421808622fa4ffcecf1da627faa02c30719a5500603e9214a7eb1a542b69356a7db2d242138b1a93c72c044f18b48a7cf17242e6879ca7cb1a542545215a42a0f6a180c30506021e7a9edc30706161e7a9e9c21b24c14f3e57c8a4b96ee2c4c5258abea7832e045818b1d14962b229dec2b7105e200a9ddca270af2299a3f4c1690fd230d29d9c79b117d13b6276891e9d9f019c76753af967e2c447168af69af7)) (q (ReplayFast.packedGroup 6 0x4d842e386410cde4aaa0a7c33704420a8a01ad2c31196142424285d922ca1b2c01a87bd0882522c20086a124fe19540a79097293a43e4420888105661a4c2e5807b1ed627865e1877b13c119562318b09118e2f245e1877b24fe2bbca2488ed1f82306c46883f716f62d645d78b9f1eee383463284eb0caa32bc39f80e9136d021e0b487e91e661a7c2dd88bf05b20b8c8884035979200d450e84511196142444388ef118e021a50ec509090a28725abc36122d2427c438886f02ce38f250ec8c7121a210450e4087943a2d5ca248f03010e4d2c5e38fc111a22dec57e8b171a76319473c8fe096af2eac5148aa516fe2d745d88b1b17463c0c6924a1d943a51244688b7b16b21ebc5cf4a1d97562dfc5ae8f0317e100d62848601123a2d5c20c845308aa11444658b37178e28745848035189249fc57788f328920fbc9038381268e09041a68edb02ea070c04c85ab1f452d5e24289068bb3121428486970d32071c5ab85d9254a190433780a5035e02548ea916925852fe648889068bb317649614a379a520df2459cb7f16ba1ebc80a45d996ae12142ec87bd92224bfa2ecc8c716ae232c24286970bb21a640b3928902c230d42848a3722d22fe420c83d10d0a16ac2b4929b00d60b1c3de821503f208c445994491a1a3c0e3d687b916a934363c788d1253922ce5d58b7f16ba4d6480a47bd8f7a22ca51bc86f146d2fe6242890c96af176428484850d2e071c34c8b57254a190433781af1b7e02542e3814e96af142478385090bb2121434b8699186a059c94494310022171c7224a1d961238b457745d98a12121434b81c70d32020403e85d90892287495286410cde3acc483809514f20c2c9618a5b9cc6425a50ed2c3118e12142ec8a010a122f0c3bd927f1c8a21044f0c8d1296917662ec848525862166438885388a624322ecc081090a142448e8d0d12051456229890689b3021c50e8a5b16ae2e9c5bc8b9317522e742ef880d1ba6409c6a788950e7a28ec42281c31aad12162428509018e1c1438c84d922ca1c5438d85d912220ce442985151cad17662428509018e1c1426c9165058e1a8438a8bc90dba24d417788590bb124d638d87190f912166382871910e2114ca1044d989b24b0a429c87112220ccc72b47c9a9121e5e007868580224c4226cc4850e2a1c6c38c850909b224442208e53120a145604991db2206210470444d98a2a3e8492290ed118e232c0b084850a12031c38a87050e361c6426c836108a221649c68e3d11f61ef434285f70f9201aa342c4ab09923b3c3f6893489b312ac2428509018e1c543828bc90e361c6436e8a3727c6214c34285f700d61364a44832d117e202ca24916b0a8d1a1625584c91d9e1fb44ec89e513c21f1478b4515918e1c1438a88cb090a142406387190a2a1c6c342836110b238f447d87970bee20f403287c9865a2fe23cbc0691d9e3032342c7050e2a232c2428509018e2f2438c85150e361b749f18853146e1e5c31186850f9217dc41e806517f242cc19683371b7e4faa41ec71900d620f40b088bf11761a7447f857d07b60bfca4447c98e361c640348ecf0fda3034a4487c8981b1c6438d87ed08a64b2c0b48fc48f2f142438a87190e36121438288cb146e031c3cb85f71e0601ac6068bf9066e0eda51bc871146e32d43d680929e071c640b0818f0d3a4b2ca44857c981b17dc36e8bc927c6214c0358c0d009e0cdc5fc8871002246ba5fcce57117e23fc94a8bf88f2f142436e87150e0a2f2424293e310a6031c38c85150e36019c0348ecf0fda3c0c60683b9018a3f143cb8f409f8b0f541e9869526120b0a781c049235e0314a2992ca90a72eac5148b7f16ba2ec458d84eb0f7239b45f8903710a5303660685f700d63c0c8cd83371fb23682781cc0d0bee28dc4ed8da1866e0a8c17488be981b01a476787ed258e276a3f6c01105724b441e945fd91aa2eaa242c8c7090a142438a8f06890b142438a870517921b7424286a1183649fc39b88d11eed151e4688b9e890b14242a3848510822f0c38a87050ef652d4468927e8a8f1c6c38c87150f2e114c968809323b6003c9f49102890b14245e18715120a1214255877b25021dac5ce8ba116aa33545cf44858a122f0c38a871b0e321214a44809323b6003c881801109d627946eb801a890b1c1448e88390ef61c5446585090fca17f438c85150a8e1fb496583db07ba1214240830700a233ac14d8a45a8ca20d646894588fdb1a540b485a900f246a46d0454789521a542b691a907a9142646385470a12291441a891109be243c38a8d1b0fda424c20c8873181a1b348b286cb128e17dc4018fb924aa0b649748075117e232c22c81ab0fb20edc7818f531dd3367469e83bd1bba23544738df3069534f65cc8b331f8a2d22606c4df1a36424c43986970d324bac2b881b1114e2a9c03a4835918e14242a387151a361fb484993811ca21b149c28c8d0cd606d441a47ed90e61c54a138353185201d2284c8c7258614242a388690e2a509c7748c2900ea143432086370cde1e5604a900a8a134b0c2a387ed0f2a1c54a138ee90a12303443e87e91a7a45943659161241211540b3891d280e46a49ab91fb05b219043d180d7035208c4247837f06d24da658d88d1162d458643e8ca118a64daa69ec699270e059c9b44c0d8e2a39123f6c715270a) (ReplayFast.packedGroup 6 0x1c5436e869502d214942548c0d00f20f741e793f11f4a2912292c4cf0b5217440338bc30ef6138429b85330a6a188c06885d917823b4409b90710c5e0f4c24085251a4247d4947462f8ef60c1c17f829d251e493c57045d9978617648dd942501ae08c4317878f16f117663bd852507a60c1c17f829d28b218a47a145258902121c84d450988a6247448242f388a61c6c38c8035120a247429285090afa46a41794509923a1dec03484cf1c16518403c816919a64b2c18382ff07ba120473185090bb220d457e45d99ea20c1c7788eff0c45149626284ff0f4e12a418393f48a131f6c14d436f9086302444882cd1d750bce87687ed00f10b8e224887b1211098e32a91c8806b0bcc01a836f04c6218c8004263918e0bcc1b780350d8a2fbc64682630a122a2c8e181b1121a210417193b511aa2c8459587af16490b8e4598baa84c7232c1b786c5006a2fbc17182630a120bcc1b786c50d2e323417192c50a4a19e4024803522a61f942b88bef121a01c42ec8aa7260d1766405883f05ca0ba414e8513877a5162171c5090fca0dbc545803505e61b148a98bef138e10842ec90ab2492277c74f8e3d056e01740499103235e476c54189ad132e006c1c28a6f17f61ba40fd829d21fa1ebc17184af10920f4c20c8f8886df232c28987450a12031c01a886305e61da475990930f2a14441b781b518ed1e564318bef0aee1b348b290c5128e16f41ac436f806a0bcc4318eb3212614246e5866f0a220dbc63b84570f291da601a851310c60bcc3b4890c8fe3454c34b86990ae2056c4a393948ed300d428988630a12031c3a288c70ed201fc17984192126112c0d581b108b206d49b187f1178e20bc7dc804f26860edc77480c502791da601a851309be00d417985130ed21d144318509121a240c7b389111d92106422b9255178e202c46a93e127322c7c301872f240d1da65e4850917562d745bf84eb0ed200d417985130a122eac5ae87b9018e218c3c783e3046201fc01a82f30a122eac431869f26c61fc42bc882f1f722b9403b823b24162c6a3f8c69f26c640144178337117d1da601a82f30a2614245d5874516662e64063901516ba13ac3dc878f04621da426f8a988ed32d743dc8a65154a28a45808a011692349c0fd937d06620a7414d804100920eb46b28851214e2c6a3a2c03505e61be643193bd138d176601a8421244a47822c3ceb31206112c48e45138bb20bcc01a85090df2144c6e5858710f20dbc30985ffa2a61a6428881af18ed161e28985090df20bcc6e585870bb200d4759844b06de184c5f745138df2144c42085ff09d24fe4a6b84e911aa21049f945ff8a121be43ef45138df2144c2c382f30bb24c1c225890c8ae71e3c6208e0c8a270bcc01a850917de15dc2b986cb0a2617fc9af45878df20bcc01a8509123a1d1443c87690fe2241c84981b50b0d1fc637c8ee70a121be43a287df09d221043f888d527e51fc628486f90e8a1f7c274884127111da62ec86f9006a4cd43a2c91d05e6240a37cc0350bb214243a284e90df2210443c91c31b7e004c7d98a348e8b00d428486f910f2470c04946f985e639122ecc2f3006a21ec2ec8655889224322ecc03505e621ec8e4411394ca2e645ae8b7f176a2fc42758e6d204e177c424852b0e7a066408989b6890b1f7c8b58dc285e700d438c87050a121c545e4871b0dba0bcc9cd4359900a0b6445f42f388420d6214ac3a706ed00d62428509006a1b1434b81c7052a00d417984850bb228041c9865510de2c642258bf88cab244c48145d9806a1214179850907263c1a274c7b30f722d6a1c9c91325fd0bce9618485006a0e4c46582f2872732340b386c50d2e243c1c985f30bda15f4944845312150e4e4878c8d0d8a4acc3b0867929890bce24280350d8a323434b8167024a2f1c1798509161213a45d38a21153e2dec5ac8baf15fa2d1432983ef069a02a469d85250cf22b0c70480e10726212484186f88a4b1b1446390450c4513a646882f2824b45a422885c7274629e41ba938d06fa0efc09286790c450bce24280350a122eac5ae8b7f24fe1ee44878c8a806b232c01a85d922ca0b1c35084850a12149432a8dcb0c8619bc7958bab14522a945328b9916ba2ec45808b33158e0e6469982f3176a2444483949313910bce3dc85df1086374c81287931bae302439f8c0b05e613a40ce8bdc8cab149401a84850a1211043de8eb31082195442088c713c119565d58b9916ba2ec45da87b90bbe353c80a4525a586176401a91650d421214284865511461d14463852511a251da292c509018e1214a248f0311a22d645cf8afd168a2c5c4ed8603062e0cdc40587690a4a07ec3f8452590823acc45f84190ba238b43c485248fe31e2c3c684e1046228723a2c4850bb2459428480350caa228c3508bab17322d745d88b4916021ee41ca8b1b0e8a1fc40fd8ba31a92088c26d8ae508ca4342451c45116ad1fc65a48b01072a2d742848bab0f7229945528a290c4a0b1c477868916361d140fd8d490ede1db41f684b9181624e44df87f10f1613a428e909903461bfa3a2cb1b0a122eac5ae87b916022d2406388a30832136c7168dff066e08c406b87452805228e58d850917563acc483884111461e2c3c68dbb09c208c45728a1d8c8218dca0181330535195648e8e45236e241c2288aa3189a))) (q (q (ReplayFast.packedGroup 6 0x3a1ddcbc305210e4e5bf8ac716023a0458d42b180fe15dc6f642918f161f7a084c05f006a489492491c3021108560f1805e82d70ee414d40639196018a092c07d084205aa031c01d0d32017c0f1806302ca332a031c035003a1a6403190170c4619b402f81e3118e1a5c6b5857122a62fbc0928e5102962f0c28b85550bb200e4008815b036201ac4868215056a21049db4263a6564052092c035003a1a6403190170c4619b4321805f03c6231c34b915317de1fbc4e381671c8a38f49248e0722de3a7c1638a9921de277442088731a320e3c017801b0f7e20640928093111e1bac6578c272061018e01a86990d2e35ac02f857122a62fbc33d85330c46018c06692491bca394431d814b0a2e15420f1c87b04c5007600e81e300be02840f2c87b14c1028638d8719260d007646581e30e361c64983803500be1c540f180a1118e0ac438d871910f60a441c98015002e3c8c00e84571a2202d448e85d9121642bc28f401d8e2a3c94676801c816b093c6888991123900760f2809700be21ec38a8ab917861c6c36e8f25014e1a54529877114ce202420a880b0b020c2417f91a1123a123c1bf87df192e4f8c69c8d9d1dd6007405a83bb176a29945d18b7f0f6245ac3b68207180100761a68d9d1dd60d3c169801d0777235476f8b24803b29945d18b3316fe45ac00e83e718010e4e1a18f1b06521a743f3804d1ad626fc2aa434380ce0194533883f0af24f32194cf1b0d3a15e42b8807900d6085412494108523017c43d8715006a078c05088c705621c6c38c8619266215e42b88d6b137e154c2a885d905220a24a0893d100f20344064806b065210647b3844926660b165e688d529010ac633d8623266215e46b5876881a3115c90c40a1919600d402f8873141e0d0c0f1871b0e321c5446382c507261a542b887450c4602a406880c90142079403593bf05620bac17292e51572002c224848f062609441dd400b978e002c621908f1e4d03460688a2700ca31149cf47458c3220d40538f252032096c3d74393a6622024311830727b61f6c77843438af21e52162c67b0a66188c42880cd0af215c4513806b05764e7c1748e0483c71c6c38c87150dba017c21092492912017400791db21de3bd401f801b132e00bc236812580be492409288cb1949049602f84211532024c71e80350a3218044638e9f21fa290c103858f1a9a12fc4cc8fcd0c55002e57b8aaf15d22bcc0058aec80bf00d402f86c50e0a19dc64688c70d2e20e409284cf1c460a4c03f80810bd2170c3ad875d0ab2244c0c081e300d6232c025834326ba4e9c1c982c502d50e4e3bd928f10720f441e682ed22be49aa092d2c3006a017c36287050cee1a5c3118c8d1196405c3a280a902ce0e4c44e8f8d024922765e38a6f21f20f741a6927c8e8b17a42e1875d026a154a317c223053518562e184a71c010f8e45b83e280bf017c96144b7876a3b3202fc8cb00bd10d6229947a80bf231c02f41098026018a042c0350cda19ec00a861480bf042401a808522ca1b2c309861b1c8a02ac317805f08a2522c483891d23520bcc84b8881056644f202fc0350212021436586130c3639148b280ab0c5e2f0c420877b058e1a8428c8601096e017c9568ab9086912de01a8109010a1b2c309861b1c8a4594055862f0e8a12dc440462f90fa17ec57740ab88aa059c84f405f8ef62ec45da8a29154a29945cc8ba316022b1c5d58b1b10862ac43339257111e354c12085d70bba523424e84bf13322684317893b09ea02ac02f443591da3cbc30183f71562306c46889ed153e2ebc5cf8b1711223ea483884348e8b172c2e08744896f00d404286a10d9a1b2c33d8bc3010217ec3bd8839113a3cbc30188d1175e2e7c5a290d503f612da44ec77b28b22eac44e948c810b042401a86970d3230d40b38e450b8e4e8c53c8b19202e188c33680851792220455190f9120e0df41ee891d235249f42b68ab100f230dc79b4bc9a84e2d5e00986849633042434c81671c8a1a5c2e38a79274635ac61a80350cf6188c5778881154643e4483942507ba2474200948f00f23cdc0fd8b0911a22bf44f48b1696132c044f48b1a95df509c6298011235e154a084c8c7021129be9a38a9892033b7c58d400b871e002a3e4c45706f9042638d87190f92232c084890114de504c9614a8b8f162eaa537c109061624045378cd3258529be084887f1786516c961810910fe2f0c185890107a60f741ed81610d2a21fc3bd871b0e3229e4420871524fa29143c584e1095201e479b81fb06b627a43b6943d162529168b188ab91a22eaa084c1090e321c6c455800f146b304496148ab8e361c644558a1da9121a12455c1092586114c4558904937f129c791458f8b1e162439b49358fb63cf2485c03506fa264404285d91ad61a72459c8df1665214699886230f2a20d603c93d704ae1ebe29d879e8f2b13fc254410982124b0a3b4cf230e8b15442a9804b0fcd19565899293149518be9438a651746485c58045d98fce01342aa4109926a232c0844525976a2eac61f8ba282131424229810923520bcea7b932e8213114c482850905e61c6c38a803500d2133c292869d0ada035460683db07ba120415c830700f214cc93e837502122f64558834c8a67031433d86228a4b114c28480691c1600d4267890505e61dec41c871b0e32) (ReplayFast.packedGroup 6 0x4594451808503ce0bcc17283b70565021600e8035010a0c9a159c3b922ca1b34350826116ae17ac1598337117e202c94a82e905be0f4c14d8f6704620f1a159c04d0aaa140c27d803f05661e641ee89db07a6106426d434385ca042434b8699186a059c1a185c716ad0d0e01a801d04c2042417283430cda190c34c816102ce30d434b81e70a3218048b4808f121a2d5c20c8f6707a217ac2b4929b0b862f340358555058e013419b93c3117e08c440583c714964ebc1c989ed0d721adca248e5d22d6127425f899f14fe015a1e3c3930c064d2a0f3c109006a0074130867b064e079c0b38455076e1a7c483861511421542193c7e902d20c9c34f41e78212007401a826105ca19ec1a1916511461b340f343b788aa24320f3c67b03ce2d5c2f5855b0096204c90d83b70152042c0a043438d2e1a6461a816725120c9c008857d007e46bc2f88f0a864f17ac9a842e585ca4b0a179c0350cda4ab210ac1e70cf60852176c67b20f50b9600e810910b10ad6025829c84c31f5c063410991961c6438d8109001e28d413041a788ae069a130c71902121c6c00792c3002e007401a816921da114c1ea857d0be2166c9bd8ece8213232c38d8719003a00d408484ab09a6098454c8f15196a1ea43d6942f0125098601a8109098a01e413091650d224b0c229940684ab115c12a831284c300744388327021200d4262807904c24b0a131c45704aa0df2130d245003a21c401a84d309561c6c38c84530fda058415c83dd06b6286ca308255049246d4951425b8282282c02583b682131c6c38c8a1d118e04249614257875a012c96f4215961a0edc0a0410998220074438832702124b0a0d3c0d12671059614d80510625049663d87d704ae50a2084c01d006a1c6438d81250c46042406387150cf63c34321845310e21b740d392cb213e0f6c1ee8ecf05720144183883d06fa17442a683b9223e51940b28b91157e34bc5a041a78e2a00d409286230cf63c34229871b0e32069c9c69338834f00d400e87190e360494311810908a621c40d380790fda0ae41ee8a1b04921e620d3c0350cf60ee434a801d018e114c4388019095214d429e821504c2069c0b082f300d60f3c9c942159b424b1a084c871106a3cb42538108824b049480b8e132595049622980cd024a42849654125819a1864054871b0e321c5400e80350d2a0424063812500f23c8c3f6855707ba0d6c02593f128ca4b240b2c8d126fa2c22092c695003212a4270871508a61c6c38c8165271a50948cd82310249059627087150d2a033430c871b226e114c00e8871006a05941308dc7213614e40d382f300d60f3c30841a78b52202c4ed945882cb00740638715019a18642298719006a0cc4025905d0be20bcc1ad829d046204ec72e8b9f11a2405209dc8ab174d04963c78a4482131e5463d825700f102d6198936680bf1104a77401d80be007438286c50d2e15c401a88c7191a2fbc33b80b502be42ac05181650c464ddc255887b042a243440582ed090902d6465805f003a1c146468035118e1b145f79153016a19dc08484ab0276470c1e380771d4a069c0d782b51a361d743af8bc30ba215144898621121a282c42093b9077e049209dc05d002200fc23694508213017c00e8705191a00d446386c517de454c05a86770c4602a480b81092386075c5de81b1035e1d7468d890d193217445e1814b1082145c2ab804b027604961bb9371148e41a499541099ffe36fc02e8a990022415401c803f08da155c86987e70f9e024205ac07d10f60d0c092401d9196007402f8109016a186c0f18bef27061a6210ac42f277e4d8a05ac109006a007426784d300be1c5438c871b0bf6003c210887b0c2e18845338695014e035c12d821501e202d43f39108842b134c30b84cf0bf63c941318bc309561f7c6e082150096417212dc2ed091220fc17282df062608c4128825b1ea214c61b48acd1635122614993db10050bb603893a520c61e9a10ad16b0ede08549be820d10322bfa10acae510322b8a084c035003a133c26284d30956017c0848215178614c430d86170c42078c34b86992796470c03b84151d4a069c0d7814b056a2434483863b10821fe448e90a505da4ee402642ed8282396c25b837f0902122417681fb0fbe14cc6fb8c57287114ce5d18ff915c914c691282b0882b4fdc9b14329865245ac5bc8ac115f62c545a18b2d01c2269a194c65515f1085601a84cf098a134c02f937f1a3621cc5f78ea5274a418c9eb4109806a007426284d30956017c38a87190e36018c30d861702120854050887b06860ca43f3804d2149085602f801d095600d426984c500c6042431086170e361c6438a8215214a00e400882bb10f6200c40587df22d6098a10ac4cf098a134c14987e7107e0ba40328a631b7e2c320f2c71b0e3207940084137978245ac09b41098e361c6421092491d3e024c9e48a9880c71c6c38c887327ae283c513853118fd007602f801d00c64dfc3659165006a0854309861f0212005c1f3814b082a21e42fd800f0aa2388428b441580be472448681550896003a084c05f003a018c9bf88c70c26085436580350212052c15885fb0aa2138420a892128ea00441dd8586882b018c309805f003a4dfc36582150212052c01a82b10bf6154427088c722ca145ca6d83bb90820eea1f3d2252386)) (q (ReplayFast.packedGroup 6 0x2c38a80850dba227c0448af113ea36a457d8af3241e1e2c3c684f31b2208c462080d706fa2ba2044c00b0dba1c545df808505de03645b58b9516f62d145d3808b072a2e5452f8a211e322ec439b9049011233cc81840d98e2a2a5c042800b0e2a2efc06c86dd1b22035c3148c9f113e114c38d871911a222ac60484f309e231040f4c91d228e2c6a06cc00b0dba227c229871514122d845b488431812375c279920f046218ac06b8c4106fa2c2a042c16510fe021400587150e361c6406c8fcf00e224748d541e5973e237c59540d981b250220c4c8df1661036636e8bbf113e21fc06c80a10312069e2ed8afc83130bbc0c48a2114be2dec5a28b9f165e351c0458629072a0f7c103820f1eb224e46058fb7069a2f7405984ec83130bbc0c487db04a21e84270862927fd06267a981891432295c5bb8b2b16822b7471d8fb71ef61bbc8188845213906266c188df1be5059643f8508826f1f6c3d240a196ea0284084c7db04a218a427087a081b321fc5b58af116ce1f0c49a8ad481432e545c88af70f862b6a042d2c30e2a1b74005850910fe49fc46892ce80c72d845b68b4d21962da201acb9316ca2d4c3238b74803b2e5c5b2400b806a00740058705121e3d92005c01d010a218c01a826102121b348b2894700162444050400b919604248b2801d010a218c36689471f72536c031800b006a036409b807702ca19b407e863a82cb243420c81ab08b237bc5e38165266608746ce8e9701c248a20b2c67b018a096a039c0ef00e504de0428035003a098400580630212036443191650d9a251c09b8fb907f104de2f5857706b104962208ec8821302145f780630016007443187f115323b24042800b01b31be400e4063806a007404288f700c61b34092406391960214210807d00161a648a9801d10c6303c01a8261010e280404080630956134c5e381090cda3acc31d8419061a035c052807928221f7c0fd818901b22e8a084c03500c6134c255801d00161a64042915310c6303c13080871402108403e808111ee185c0928aa712062434032815f101622b4186807918565044117804b0651021e03e8081274a346a031c085084201f40058699258a00744318c0f140200d410a86230cda0594486400b806a0074130808510c61c5438c871b0016018ca44917723b63c8c04340a1867222f2043c01d00c6218c98e801d17fa3bcc01a826122ee024c48880870956134c65a87ad22d61dbc405820d1f921ba2043c011235e00d42ab867b13ba3c744824063803a2444555400b9196021400e8063001645943478f4e80c7021c050400b803a021c20780350016134c25587150dba098404288f710c6018c08481a7019a2414181830924aa384446188091016174434a8195037a04dc3ef916b0e7a2e420d3c01d010a218c01a88f704c2018c0848d11010e103c00584c509a61c6c0f483b9056601e4a71880b0a26393c19882490a8a0a82084c94700d60cb445e4063803a021c20780350016131438d8719010a23dc4318621024a018c0f482b3032a01e434a82bb1011018e00e8085006a23dc092806510c604240058621010e103c26284d30e361c6438a86dd04c2018ca7188bf154e200c2448079045a17442a2819500e63c140de80d701e20a745e385312286328c327873c80c70074042803511ee049403288630212002c31088ff010e103c26982611016018c00a815f0566029c116869d01ae04a409580f10ffa0a8c5e38313046214c2031c035098a134c00e871b0e32218c031807905764dd412a82e481b31eb43b74087806a002c26284d309561c6c38c87150dba0074130808510c61fbc344842124920f9c74f89df1dea38f48bb90ef1532476c0498091132e00bc4d68bc507de45ac1a689e91046209481c8ff1040e24e44d5891f09e2407a005c71b0e3200d400e8261010a218c043800b0d9a45940f288c70d1e251ca6d8f4f100a017454c91af01b20b6414e827e8017021c38d8719260e002c00e80870e2a021410a8d11184a059620c9333058a3d9a005c0870e361c64983801d006a021447b800b024b251c9d6400b8e36021410a81e9003a218c01a810911fe021c207871504c2231c1598105024a069c1dc8ab9081e002c05481950d2a20243b8830710160594172c3bd26e10ace0af9008842b007401a867b0c4603344a393bf2889042645782ff1005021e38d87190e2a1b7401a801d04c20214210924907ce52248778091235e3bd401f85550aae174433d8d2f13b902164658109010a021c961801d1222280401a84cf09a612ac8d4844123ce24249ee886f0d2e1a7c8b28167067232d454c8f151d4e46620f5c04b1415021e9618035010a1314084801d010e4e8c438886f0d3e1fa40b38684810f00d404284cf09a612ac00e810904c245a40f586cd22ca18741db8087042a0bcc486841908a60acc0478034810f45a400e803505ca114c6df921b24ba042c993808685cb45a4a458eb3021507ae0849169006a021426984ab003a098434b86991c46170c9ae816702c217ac90d925d03d64e9c20c82b3978e4f3c97a94490f5a3cfc78b8d0e83d719ec10a85590152012c951919b15be4b220f3c6150d3d02169618109003a231c3de82e5021200d400e826103ce0d0c366916511460bcc04282b310de07ac5ab42b3806a007413081090686) (ReplayFast.packedGroup 6 0x3d4a172c0971fe201e430584ab14a90b167f88e40856700dc5c98b1109e613c4853404d8d02013454642a996722a1c5048b0b26e60e2c1b28367047e039c07489f30c5109560058715177e095400382a909c2108438a86dd04b50aa643d871b0e321c547cf8f2d25ed09fe005940c84ab001c0058715177e108436e891d0eae0c3413f846c81430e2c1b240078e2a513438a80a100162efc00382ef0dba095443889110666031c5fe88c30ba23a841548b951e321cda154c4631b22414c31488d105272eac5cc8b1b09e61cdc39e8d8d01d21ad44db42558e2a02840058bbf000e112417786dd03120874117c463045e297c5ca8ba71e3218246c886290e72043c2798199245d08be11787b3115508be6c88629113e07a606b8c9f11a22eac6048f6300c72eac0318b1a826f1ad46d2860881431c54a2692c30312002c003887f24ee1c545df844908c61b7431484e11e6a07a40509429280a1e82050c6dd0c52138409b8d91193e118c3e988390ef60a4c117928f28b2234457e80a10d662e7c570808b072e29646d887c0845f3cd45f58169045d07a65df81e904932ebc78c94a483d321fc62388d10c5213848298d9105de2ed45ae90270bbe139c39e8199203224044db418980163a820b2cae5158e095c58d40898d663874824893b07e224e2003d2c30e2a513400580070492146438a8165177e221c36e80891192114c75082ef193e18a46c89053113e0624a2488d1172a2d145cf8f191c3a1eb496e90b1149d062606b82ef17622d245d58b991746387427987ad1ab2062458d80d106ee0df4572837f074e08c418e8a73158d06263d684f301ce03a45ee89f31816205c0c4408980161b7400388870e2a2efc75082490a320bbc3148d9120a6227c60d80890d6635cc39b87390b1e16b42f1819917e502260b28715000e002c36e8887177e3a8464f862920a6227c60d8d9101ae1384124851905de2ec45808b49175638ec27984f104aa2e8c0f48b1b01ce03a4620808883d31c64229826303d20df403c8307098e4f941ed42558f5a35645188057181626d45ee85e323f100d677387df19f200d2124c00b02ca1b7438a8bbf1ed24b3a0b2c00b0e2a2efc003871b0e321b740b287d119024d942708249119250a40f4825a8493059446487190e2a1c6c00381650fa24d94438800b274a13845df86dd0602096a0b2c00702ca09241308c8128520954961427f89c2096e3148dd884ab21c4229816919a60f5417f8fe90be222fc021859b21d90926961871500162efc36e8ea104922ddc5c88b5517461acc303851d0c51092600587151d4209245ac8f19097649ea124c715152e002c38a8719000e114c750871b285a2efc438825515a2092212ac00b0e2a1c6400384531d42394c38d942d177e21c4453829304931b746c8862901ae13841178169014e02a430584bb239d08be03c87a709520c1c34a83da83d3005c005816913fe4b2a0b2c00b119902161918ae4800f021446480068213363407480e717ba25344cd80bd0c16163c260406398ca192c60440078e2a001c0058bbf0dba2f0c44f806316f228345b08b7516f62df462d8b3b16ee4a048838e1d1bae353c7d4880d096a175c44884f5064247f2031c00b0dba001c5e18715177e227c042834505de1c640318109193e18a46c8905309c2035c0b28baf172a2d145d38b9f1c3a31947ac81e5162e115c1bb91d1074e1f9c340804d2571079627880e901ce41bc4f9881d031308143b64165842a001c5e1800b0e2a2efc36e8085068a04246c880d70c52327c44f8165173a31942788c09188208c43e48b1282cb001c5e1800b0e2a2efc36e8085068a04246c880d70c52138464f82ef00c6227c6a984ab096a06240b2845706ee03441d387e70d0201342ab416591be2cb40b28b048313001c5e1871500162efc38d871908a6234406b8bab03d20596632910c82132d945b58b3916da2da45b3880d1b06354c4218c092316362c4488d07133e0c844ba4063913e007459b881509b24b3c63c80630c52364470e8d5918ca4a64278880d108630246c588911a0e31041908466800f02140b2800b0e2a2efc003810916fa1efc4648b7682131b740c4810911922e82084c87f0f8a1f1c5ad810915c506263df88c903c9001e0b28007165e23545d8400782ca06240b2871527fe059400388df163d001e0428165000e002c38a8bbf0dba227c4648d910c5213848298c9f10fe08bc70e88df05de2cac66b880d1a3e354c6ac8b21096a04dc56780231c72082c0729030845f237c594400780161b7438a8bbf113e1a245b28b6116722c8c00388c916cd001e5248a09101a354c46a858f1a9a08bc25f899f0c56001c1248457161509265248a0901ae001c9c78b0a800f0e2c20d80e706ca341c003422f9ba6409c6ba86c3064226e2042c085043b08545d74089834e27cc5ee82a9011108564688bb4834f13cc71d8d3b01ce27cc5ee81f1040602267cd8c0b22521cda042c715011202149ff8b7a810b021404481a70f6608745d341a7811202140058715042a4ff436e8bbf193e18a4829889f034e1b746c882ef045e2d145d38b2f072a0f7c27984f12602107c1a690a701663902117c6dd1b22035c10e8c0909e613c446f823118821f24582421d91be2cb210ad43316450226042808901b31ecc09d408988a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb62298421006a01f40408007289a3acc4838a790616247452d8421043a306c0038453001600d421081e9289a241c48e8eb3060a020403e8a791082522ca1387b304b6196c82d802d02622ec44648b171e5e09263d9800b1e32001c1c28c211442002c3c5878d09c231dc88d80d704922d641b385b3058b069427241318f66522c4688dd7257e13844648c770c6e040c09883b5025a0a6424781fb07ba2c22016c7b30ef61e2c270911b13c200b212dcb0b0516281456a41e9800e509c210813a82cb13f488d40358c4a0b140058bbf000e1a240f48165281a0c9c4388a01181e1f7c01a88d510e22344597882b24aa243201ac62505de2a945148a6517322ccc58d8b490716106c1c48e5506ce0b24893823f01ce27cc12d86e7127624fc01a89631272027604e8054876f0e14172c8c916010aa6861878906d10596162800703d218940058bbf05de23bc34482e5064e221c4388a01181e4b0c3f782a90fbe05941c9c3930f5a4caa1c9d095265651f46b984bd09761acc30490530dd61b9c64f88d5216229ec5828273125a0e2c05889af06e30a4c3a34165954a28a45328b9916662e8c58d8b490dce1bac3d68fe102c90d664ea885c864f001c0f481e325850a3e96e8a4308520b4c46a828e85cb09fc0f4c00708a607a4438890c85af23445a442699ab228c40458c0a845f327c892893905ae453210ac8d1175d07a6162842103d204ec3d9821c83d3002c00382c50842114c17282690ece18945df82ef02760c9c60d81e9175e2d14210800b153e414c64f8767000e114c1778c6510a621049078bf103ca08ba0f4c13b042a31944218cd51bae483c0f44327800e114c23191d683d3414c64f905b03ca07a43154269878218945df82ef0ef62f0c64f813b18360c9c2318269153e27ec78c8bb1175e2e7c25e88ed0eda10a489289d084d3085464f8843181223441348ba2864f114c8eb431da6962d22172c42103110b26375913a858b18940038f73284e4b0c808830d00fa02040438c7b25ed0a4e375862701ce1e3c1498be084d3416c6c1880d1ab207bc4488269059a0c94757898701160ace4a98210852712d480f4263a0a6327c5c98a9316520acc31490c318ca1fca12ac37512be0df20f2c6eb125a2f744cf89a9222a1cb49fd8f9a82cb483c85341379ad6489a089c4f109e641da02ac3e108d20b241e44035927e255c02a86b10c123f5c05e81ef1a4d001e38d8719000e0044a44800f21de1c548ed800b0dba00d454c94d5021e38f4764410f8126002c87f8011001e00fc4d68997005e00e408781090036031c32286470c0e440c2558f750aa9042632287b31ba6181c6a6858f0c1236443148d8d1fe21ce407484f302ea26dc0848c4b1ebd043e04986450022003c01f89ad132e00bc01c86091ae6364432386291fe2387439b9049095635342c7910309e617442aa87a9018e006c0848f5f0982312c7c2410981ce13cc27880e917c21ecc3228f5903ca212c3c64035800e1c6438d80112912003c01f805d08da1e5a014c7db0aa9001e00384210e2a3764003810906c20c9c2108715001600d45df82ef0dba0bcc01486b311aa18243148d9120a6227c39c8b2d1fe213cc0cc810f1c8100a636e800700161c545df8029006a1084193810905e621ec5fe846305de2ed45528bab1452299459986291b22138427984f101ae098c666837105ca2c045728d61072e3e6408986b11fd63ed41e292e6822728a42af87c08213001c21087151bb20c9c00384210e2a002c01a802908c62efc43d82ef0dba0bcc08489110666031c46185d10c52364482987370d660a4a084c46305de022435988d514822cb458286090c5236446c6873909e603a49174089976a2a945d58a2914ca2ccc58d87b3022614643148d9118ca13c462080e701d20a4c4f9893b0bba02241a281370c5213c43d98c651b2207940844089963628a45528b01070a35841b289390786080c5844035800e1c542108dd9000e002c38a8bbf10f61b7401a8c63203100d61938007005249dc00584630e2a2efc43d842105de1c6c38c86dd193e18a46c8905309c211b49b293ab04620c1c3d488031012202c2bc869527ae02241a188d51b22035c5da8b1b15ca36340748ac702ca00d45804165a0a635847cc903106321cf46fd89b68113327c5948b311666506c58294a1159e35fc39b80e9224a13bc81840358186029a014c00708420cb438a80070842376400586dd0e2a0bbc0038421177e095404480c705520d8419387df058a221c12d8035006e138427984f11b2200a43d687bb11aa0d845d1816511924c0a179d095173100a606b82630016227c64f845705ca0d6470e88d501ae1fbc17991d111922b941be8ba3073a08c47ac831d1f1e00a2179c0d706c20bbc58082f326023edc720435988420d0e9f08b98858b2ca4a0d8d9f14f6290412d84f30c12364482482c4864f002c003842128190aa6a068dd9065a221c17782a90fbe096c01b84f309e2327c44f832685532ca45208a7b165a2ccca0d825b09e613ac6b990490e6e24b42c792b681132efc177891d1a221f7c154825b006e376427984f101120cb658f832991aa2d22044cc9f113e0224193d0a70603235458d4089993e2ca45988b33283638746b990490e6e163c8188089104235fa154cb6105522c8a179c37f2426) (ReplayFast.packedGroup 6 0x1b9c16b8e4503c621043d983f885af115454c800b0c6611048cf838b0832449c304800f0022004c4d6802f132e221c7fa8fff05ae232474f431d850a1b6a0b2c007291600a4986800b005a02c45df92211776243448390ff15323bcc009801121de21044318997005e006ca6a89ad123a1ecc88a8463225a40ec9078da302ca1d9c12d88c91ffd059600590ff0f662a641e08e9f15064354214895b11d902c668d887308aa240c03a85771af605544714029a58600a40b280b1000e27c44888447121a22dca45831d0276001c486823110820f9c4688ca9175d0f9e6548bb486df2f0c3c6813a863b111c8878cea82cb059496141a7950207cc1324165a89a002c0038bbf005202c4750844102ca069c5fc8214834f002c5df802901623a840b284631836069c46486b311a2336c896813b1e5e00cc1f0900f162e02ec05987b302120e1416487470c4e1e2c3c7884b047e3f4441083f511d9069e35988870ef64a0c89688d1289223b41f08b17173e05ec1648caf148612f416992f882cb11040038a6517322ec45d5816517f22ed20b2c7b302c902c696181a7000e00a40588e4510fa001c220802d26264d1a165c7bf0851069e0d38028822b24f449c8927022a039c84241a7834e4b0a155c34d069e0f94293425b81163084303891f12ca41ac89485df1ebd069e00380b1005a1104722818990fa4c4c54c40b190d22444481408788b20ef2014d2c300520d84016800722d21144483891d10de096a014d2c3289a4da40058bbf010e00a40c4831d0162087401981a718361acc80788d1193e2734134c8c915f9069e01983c1000e1a245528b9917622eac13481a707ce106420786a1186a4a6c0f682ab04820dba155c38b00662a945cc840f05920f8464f8bdd059625644b78f9b0c16127c89f82ab11921fdc58087851c59103e1c5860905960ff6120836485970e2c89382c907c2327c5ee894d211230bc0018005017a45d47e841a787162e6416483e1154a00cc64f83c1000e1a2442a8bdd12b225bc1f3841907fa44b430586a11f36127c61a929b227e07b415587f7034e0b92155c2ab059611a21fec38b224e0f84164885517ba253464f9089185e000c90781a701790f9e437890c84d300b40039119153102c618e936902761a24019826901621eb42a340b18716327c6328c1b0d6635cc30488d1153e2e7c4e68f59216212ec01080b106e3449c16b40b187161acc8588f59153e182416484231ff64be44b780b106e109a61c58033193e04ec1e0821d000e2a945cc8bb117460f8416487ad1ab221545ee893b04d208bc1f3886f121a10648938469209e0b3440b876c87cf00b40038a9901b350040b380191c0100a6961944d000e00a4434890d0832062406c83fd201a23241188bc707ce23441b28b1687cf0f9c5a443fd805a21a4003890d08aa1ea48bb841907fa23445ca8b17173e3bbc3e387c515862b845ac804b0a0617ac2aa84ab1ae50ff63d4800710d2243420c800b16362e8c7d78eef0f8a2b1c5ae804b0a0617ac6a0855481b3002c5df80290312001c434890d0832021c1938c9f01b22a7c5ca8f1917622d1458b8cb9225a27348938afd05ae23245cf42d79eb242c4495895706ce30bc07380bc81b30b5c0c4800710d2243420c80d9201a23441f3c23116360dbe71682e481b3001c434890d08aa0f040168c1b11a2327c20c8aa516362e8c54c838b059235642d5912701b2181c3b7876b0c160b547cd892b17ba263414b846906920ff206cc4bb217a2d72043c08701b24b0ca26800b177e021c443891d1d4204ec1938c9f06de2a7c5ca8f1917622d1458b8cb907c241241f38419224e3f4c1fc884b25f212c484443f9a41e42221f3c007120d0dbe60d816591a20dbc58d4087910e4b0c014c91d000e240c4208cbf005a48240b2800f0052021a0d3c3e10592327c04582a90fea069c11f836322ea3ef20d3cc9f0f1e189c0d343e189e611ca1e4c24108460d921b7c84320b631949078c0919aa327c164824118822f746c8895303ca20346c18a1706dd0f1e6ab8468878b416c64f8891111e44a46ab43c384a648b21dec0f5052900ce01b80330c5a293208ac93b123e039c08a4165801e004403a938b10821f4c0b24327806e00cc8618a4c84b74c4c71e41e388aa4b44a424087801e021a0b2c01102c900a643e88410122314c0098011196a46bc4f2801b101a354c73787bf111e12ac37485d10051059604890ef0026440ca2e801b0bbe1f5484e86e8810f43bc0098011220632d44f28fdd003500d600b8164805b002c016825b07860c9c0f1887b006a001c6ec8eb321ee240c04383bd0fbd0f0e591865b1651096e19381e310f600d40168dd91d6643dc003802d064e21ec0f180351bb23acc48180870fbe096c1dec8d510f63acc48180870296424c181830d08322804607808116362e8c5a493710f5a0e2c1b380d718ee18ec288853d0a6a0a7469191c084b7001c43d8c0f14023acc20c827f1206021c00587df0296221c4fe8a4114f62ccca0d8b1f160a2cac1c587ad25ba42c44e6825b101637f47a3876c84b72ca4181807d0102538c98b88bf04b640142e88bd30e7e03cca4f4087810e229c92a41e3800e078c193c02d2585096e03e944700f107a65948b1108362cfa098c7bf25e500b601a842108a600b44388eb32899)) (q (ReplayFast.packedGroup 6 0xa40168007013a02248e18155029600dc22c8101120e054c63b863b021e079412d852f06ee0df41d4848b04be06ec0f9815b1a3a1e02087c10118ee138422c8eb310c60eea01bc1550112001c0168029013a002c01b81e502fe001c0148089005a02748e18155006e0794087844b1d66052c13f8247218a32543fc81af0d322324350834311ea235456392e1160207ec05c87810956183a123c029000e00b404e80890016470c0aa8037021e112c1808eb31082079413f84e11192091c147924d0bf9091e594941b11e907968e1800b01ee04c463b85ff048e1442087c089006e0554003802d005202748e1800b02a6106484981b5036231dc34c851111921a84098827f1b3a2af469e8f911bb900de0aa8089000e00b4014809d0016043c225830103ca00dc0bfc92f113100de01480890016001c6a0802d013a470c0aa810f08960c040f2825b12423acc4208bc31af2118c0cb87df281a0a4401b84e12476431464a85d925d215c406b81af0d321a8436d81710326064451e8273051e235482d8a2917322c6c5d192e116020e148428c2102fd0a3e9768bb484e72ca45988b2b16660a3c954425b80161a1c6e541e5a386002c07b813118ee17fc2888de91c624792087c1550112001c0168029013a470c0a981b518ee13843ef810f1082218c8c6410f801600a4003802d013a02240a981b10d321a7c2b886db02e2470c8498155036a31dc2888131156a18ec321827f0fbe146435084e10b0e221c12d8b2b03ca1eb4087425b8052001c016809d0112054c0da863b2386424c0aa8c770a2204c455a800b03621a646ce869f0ae21b6c0c884190a7a052c20f825b065223549b88273042e34f2139c42f039608c4501846e84b7424c71092e883cb27b46ce8b29148229ec58f8b2b166633744788e5d216216dc17d827282ab0224003802d005202748e1800b1a3621cc1318419089606d40d581b10b0e3f6c31d869f0d321a1c2b886a104fe1b6c0c8815511922d3c77381e51b122caa0f2cb4f11aa36245d14155881e4fac1188f94826303dc890410f8f162cb2044c0892585007610e877b02620074a5a888f11a24f5206cc1b50362079c63b409d801e4de2044c029005a001c3f480d926f101362bb8c4f02aa3c44113879e8053001c014810f009a21e45dd857700fe05544049087002a37b203ac00b26890136005810f005200b4003804d00ea098c0448447060224344208dd9177e50340a587df013a4f8435988d52152096c5598d9503c9096e1d58e58813b2e645998a99176a1ecc12d88c90139096e823878d15ca08c4870409d960235843d9819714ca28a45528767013a1ac472d8ac7278a0e6405c912f1b7a12ac15583e503f63b8c18c409d9cb63a2a044c007005a00a41498075821e3764005802d177e00a40878075009a0224360800b177e00a4087804d00ea0224003802d013a50343ef909511aa0c042318b0516623ae435987b3148227f43b38da3241e096c0f2c8c915d50226003802d013a002ca06846313920c0400387df17322ed41f087b3163628a45528767121a21049078089076e3e22044cbb50f66483c5cc83e116362ccc5328a29154a10b470481e50111027668d8873269901d6014804d0016043c5df802d000e1a246ec940d00ea1f7c0a9845b032e027484a88d508321f7c4fe8a4114f62c7c582838b11923d9c20783ef1b0e42d41a58241047e26041f08fd0813b2e645a48b3316360e2c04e40758052043c02680071a360b5c20c82311192103a026c10f0052002c016800700ea098c1c98447060224344208dd90fbe5034231814b045e235402643af81ae3832026cbbf17862a645d18a8b1c1e1e34270823103d2438472d804c845f08bc5944393800e00b401480750527043c0a9909308ba11647ea4153921a462448340758016043c01487ef005a23bc344807502a60a4c2258daa8527043c6ec80750016001c014868911de00b43f7810f02a60c043ef827f08c60bcc11788d500162efc0878bc30fbe0bcc11783e1193e0c9c00380290fde1a245528bb516362e8c1648f5906e202244968bdd135e0a4c86184f11d72368c1d743719096400a117cb33283608bc896430192224fba117cb2b0f5a4ec4598817b051d054e5df8dd90fbe50340a9832d281a08bc04e838b0601027664f830100660f84164841b1caa23cc8938367048208fc5ee80e712c202747e8415396222e443d68152845f2ca44fe8a4114f62ccca0d8b0521522cac0cb87ad0c12445425e90b107c20ff41b8842317ba24ec605822f1c3a459c1c943fd88523fd203ac00b021e00a45df802d000e346c4398075120610642259093123a50346ec83fd0f3e0cb4118840f068a0dc4217c0a10601107e46a8b9886e32ca44fe8a7b1666506c5828b2b07160dc4304440f978e3aac1b2922887fb21cc3eb87d9114e143c401846d07f307dc12e42d79a3621cc84991ac84c7346c439845900e907a68a98fc714a9054e0a98b9283c733c42364153967e07a4131838b07f901561b380e7125204544b1815300a9043e014802d000e002c0b2810f24da21e42bb8bed0d3e37a40b0924682cb0d842288bbb261a38f2087c029000e043c43c84df1c89043e0b28455088210640058007005a00a40588bbf15323bcc0078013002243bc049919f132e00bc4d694d5021e) (ReplayFast.packedGroup 6 0x45a42d5807f1226243c00580d900c61cac1158b6b1442297c54f8baf162e2dec5a28cb9224e3f4c11b86a10c0e091c8d381890d062d62123cbaf0ef62e7c3df84bd06ce447407492f8846f21f40038705121a106489385ab00fe1caca4b929b03da04ac07080e70312207c35d84b10c12180c54e41899fa6302c4b381888457234406c418991e604ac07480e11aae073c237412b8c5a408c1b5410f91a22dac3248b7a815703640319347000e043c055933e821f059c42b40d980c6001c382810f025632c448180d9013a31342e39361045631dc34f867308a20252095d2c300c6043c095920929262a62095c189000e1c1497f812a8313001c3829473120e2a6422a92c2821f018c0038705121e244c0c4812b02760f8c54c92c3000e1c141f18169021e087622891690b8e172ca3c941e821f043c270808882572ec44598bb517622eac42187b300161e341188b4916fe2dbc454878b09e249fc5328a29154a001c382872b0d12087458d845122d233aca458881116e0df42e08255020a2c041d6867d02562b9496b875d208e2044601421d8f1a13c4279885502264224212894e831306249614215800e1c14486841916660f0c0f2cae51ee20b920c4c0630312079409d816702d22a6428680888313001c3828451031245a20f2c06303ca23f443e8a9902ce001c382948683cb002c0038b6f16fe244c5a48b1b071622a44878bb51762299455280630e0a1cac486841908aa449c54c85ab06ce0d9461780e90462079c5729211245a07920f3c323046e407423741e596ba347c5d1417f99620c4448141558f66483c6d18cf30c92223c47691290d7a319484484250229018e9618063000e1c1428a413b800e1c1434c81e70e9e18da031d2c30276115c03180070e0a303c18588412022243c84b83dd02aa0854003890f0016018c09d870508ae404460788410616425c1ee815522f6244c4688b6b168a2e9c561872515fa47444648ae10ef64d220aac00722f61c140058b6f17622ed45638bab0f661e2c27086370ce22d7468f8ba3119244bc580413ba586018c003890f00fa1c14229942729163acc420808909c204ec5d7924d174d04ee003890f12261c14a13807d00c6114ca45808909c2043c759884102762ea43c587a917861eec2748ae311922d1c0058b6d08a63acc1828aff07de44bc562804b265904ee003870500fa018c229948b011213849278007121e1c14a13807d00c6114ca45808909c25124087cbb11756493c5da4089800e1c1463b86310c6d018e96180070e0a018c607830f0616210422b80891226243c03e948b212e33ac1be83db04aa0f741bf80d7029243ac005810f02762df45bc8ad70f663c4a09dc00b02760bbc324862d19ee49f4a24862b1fde234454f8baf229e2b843d9819d208e27ca09dcb6b16d22ce45e58b6d25822b52087cb6f154a2dfc5148bab16922ed44548b0115ca1ecc3c58fef09e613c41f3862b13ce3dfa031d2c3289a4da400580070e56243c48980891d4204ec382884100c623245e38cf705de043ca2488d1153e2ebc5a28afd0f6634ec8698da3296d043e00387050d121cac48789130016022409d88411d42018c32482ef11de2a945148a6517562d245da87b30f1613cc4648b0107ce34ec828811280c72f0c19393690c9233dc3bd806321f20f7447688d10d7a1aec54f8baf173e2d1465c8ba719e6483c632898b1ce9018e3248cf7154a2ec45d58b49176a2e8c2928a8b1a3e31941c58d5900c6043a099c133000d04ee003845302671c14486410f8bc242644d84089800e1c14a1392c2806f1a3c400402d83aa09b2014c71b1c95007613185771d0a1d64a334007800e00dc014801d0456002c0168ca717de0ac40af831c805b4b0c00ec00b006e00a40168007003a05942289169120e423443785c70b96170448e86970d3e31dc31b86a102c203e436d86870b4602244648007005a05940058ea1021e3cbc4688bd6821f2b1c6d88b00811345a442085d906de08c44c8401d806e001c00e808910f23f9c7224089806e00a408784411d6621bc10e801d011200a401b807f000e043c220948b22363acc437800b211a171c34b86a11d4218dc32188c9027613a463b80d70d3e052493e8fef108216ac82d8c1b026639844688248826713a45148b1b16ba52341f38dff058a374a087c029000e00740448c7701ae00dc0878eb3120e21bc48e410f883223247b38dff26d1031e3e8879c811300dc014802d000e002c28085cb0b86143428385bd1d66391434b869f0882031c6f48c6b02c2022441d8781117e086419e401d806e00a4005801d10f215dc6538bbb232631440b0816907a201ec4a38c04803b00dc03f8029000e002c087813308823acca45884110de446c00e41338052001c087863718ee002c6a0803700fe00b44668be501120054081911b0266049c0bf85690d2e167c0aa85ce82ff3fa41af8ee127a50556420886f0039043e087800b006e00a4016800709c214042e585c30a0e16f47598e450d2e1a7c22080c71bd205841e880890db6169c45f833d119a085c0fc823102763c0c3c7410f801600a40038d41006e01fc016908d0a1a21f4a398ca1088231dc31b8e45011200548ff81f302061e744668133024e0b041af83cd001102260168007001601ec61a8de905861ddc7699110806f))) (q (q (ReplayFast.packedGroup 6 0x1c487807501560a3c03180750156001c48980d928fa018c03a80d911aa0072095c5e91d8d007603180750156001c382890f1226036400e814b02aa2bac1ca80630016001c03a80d912260204055807f0e0a2eec22d84190aee2bac1f7834b069a481c7bf8469255207ec05481bd159e0c541d682a30536012c1b981fd21ad007604080ab00fe001c38288791776116c20c801d0786232446a8acf15962baa06cc00712260204055807f1776116c2bb890f16920364095826d0e9e507a095c12b000e244c5a4870510f237144878395160223243a6412b8016001c4878913010202ac03f87051776116c5a480d917562dfc0a58b3316de10640958b0102ab232400387051b8a21e4487874c82571ecc1ef906506963dc423b8ac703f62b9418a83ad05460a6c025823119922d7206cc0ab10f202040038705042a0072055c57710f2001c3828c5128fe1a7ca6d854e80eb001c487806300ea0364055828e820b004c71240ab80c601d4055800701b2244c095832c8157001c3828133020a02ac080809c8257001c382806300ea0364005808711aa002c003870501b2021c099810517562dfc4548a99000e4874420845900162dbc3d98a65154a1c143c6878b025608c4270841d063608e490581e908ee2b945158b01074a2f7a095c007243a210422c81970e5623bc3448c650f1a41441188d9101ae0df2043c133020a0d845918b33164a2cb4854812b243a21040aa8395073e021a0aac7b30c9242a40cb8a7b148227f48938c65078a207c47383c6826721ec607412b8c921ecc53d8a4111de1064486884110f642a40cb8c650f1a0be413541059a36115c13140d9800e1c14210816480eb001c489890f00c600bc03a828f000e243c489802f1dd6001c4878913005e0cb4344800b000e1c144878913005e022405580d70716356c0058007121e244c01786890e0a02240558b2d0716001c3828d990af2035c1b38369083208c411d8eb3159e21ec3ff90a9205e03f49e192e881630e2c6ad8b328157001c3828cb718ee19c43a791530a21022639588ef00aa48a4a3e88d5268a0e2c39588ef13fa290453d8b25165a19243d98c6501120d941b38f89048203a427890510c51022659693450f662c943248a7b1482319439588ef0832109421190511b220d8c74a405596362eac5bf88a916922dbc5528a2914ca2ccc3d9841b0716449c7558367048208fc07480e713e618a48288dfb22aa483c02a85910b26445203ac063000e243c489802f051e018c003890f122600bc03a80892452001c4878913005e0224a3e808911aa002c003870517d202249a2838b1a3610644898b2106ce035c65b86730e9e2acc34c915b216e2bac92a88c9101634045954089800e1c145f48d1b083221cc489800b16362d245b78b3316ba0e2c7558d5b0462035c65b874f0d3242dc92a880b1a022e8c91681e480eb018c003890f1226002c01787051a36424c20c872b011248a400580070e56018c489890f005e1c1468d841921260224a3e8075239a0e2c00387051a36424c20c88730e5619240958365185e03a411888d520a623cc23691ad1bce37f43cf84e10a1e1ea431487db22aa079c567408990e62c6c5bf88a916922dbc5528a6516660e2c1c48eab1ab6449c11880e908da1e7c270850f0c521f6c57281e71bf616bc84e402f800e1c140058421016249248e18a9921fe004c6df800f0126024477989ad132e00bc00d803f0f660e2c63b91db0c9231940448819103e3eec473902b01561064212813317ba21044cd8bf1049102ae7c484691116483a044c7b30c9231941c580070e5644740448419084a04cc49d88411362223c5f891290bc102266fe83651fa60d9c11f80e901ce2f747eb86bb1815018e03192c28053001c382877900520242031c08900c6001c3829209015603646588903013a31349b085c718ee19cc95540d98112001c382822b01b24bfc5a240d9845602240319209031251cc5d38b7b000e1c140558b1701b20e2ca498baf020a20840aa4105974e2ebc3d9800b16d62dec324838b08c616ac10e8105103e239c11b902b084a091c97c4237a24e0d941208236843b2e9c5d7838b0ef6055209dc4ab222902ae22889068113036403180ab04564b0c003890f175e002c5b5813b0e0a05a40b3809d04b608745d38089162e172c2e185011d66507c5ac84190e9e18ec6d780d7173e37fc134426d800e1c145568dca843b001c382821c84b714348468451011102ae05592c28313004c007801113c9021e8548aeb1566021c582410fa2aa399444740ab800e244c48780d900c61c14055810f04562ebc5d387b303120dfc65c8ceb1a5645a20c4c00b16d62dec3248007121e2ebc3d98913168a2a7c51085ab0e0a1cac4778689020a1dec40c8821103e3eec473902b048e08dc49e8939162e26744de916903122104124d20f0981091e5a28fb104d104165bd87b300fe001c3828155162e11448b4948b10821e349a4823115c233ac1be83ad020905560058b6b0c921ecc54f8a5f144216ac03f911d048e1a8435e86bb11d2525c94d823702aa07b47e982a9084a039c1b189f30f1d091e88e8a9f144223b41f983f1046e44a4258889508ca3e2211bca9f14be288449c92f901d242620c4c6471c1a068c37d410f81b2002c08780ab10fa001c382890d0832) (ReplayFast.packedGroup 6 0x14c05280d7076a012c078909b038f06f40f0814b977e0bcc0e38bbf05e6052c0f4d1a516fd052e8618e0309c22e346d38d731d361cfa029c00700a503c606c80ef014a035c1da804b00fe07540db8e470152032c07884e10a6e145c25381e902961d8c0b2cebf21864d4a0a5c14b177e35f20a5cbbf16c20a2c5b2814b02c907a60da81b724ba1d74a0b8bbf05e62fac096940c81e306d409380a901ae03c49e884c30aa617bc2cf8595282e042e5df81e881e306d409381b70fc21f8c06b801902162efc07885531ad6167ca0b81e985e604b40e3cb6102cb380c5b1412d83fa1822078cbbf003206d492e80d709561044633941701e20f54a068bbf0c15042e2f7855318ce1d72078c3dd07fe08aa06cc0ef014a012c06c807f01ee0754464874301e2006454a40f1814a0ed406c81d51c8e03bc07a804b06ba447a06cc0ef014a035c1da804b0216391c0e388c903c2076c06c8dbf0a023d2c27d85cb0b7a05942ad801501e2447c13281fb04420a84035833b091a11ec2678909177e087206cc0a5038e03bc1da804b065e2a041508217049e036407984fd0c6a4ba2085c0ef014a0ed402580cf0186032c090817f27a204b42ab84fb09fa36fc085832f25b105fe00c8217119233bc00881650a022a32096d3d109861024035833503d103be05283b500961f6c12580ef1b7e140c0e38559018617046628cbd021503be3ed83b5009638a405280ef036a075403b8e4709fe032c2ac85570b3a049e204897900d502961da804b02fe1f6c71480a500fe091c1248408814b012c1da817f0fb6092c10a8127025a19d433d867d1b7e140c052840904aa08e41af425588121f6c1258dbf0a062324644810b002e137424c85550bd6245a052c17f0fb6012c05282368497094419782a0849303bc03b84ff2481091e093817f0fb60ed40258e29025a0d7c0f28dbf01de06d403b848f09fe08e613d87a2846f140c112c5e70aa90296093817f119208543ed83b5009638a409686750cf619f4261852f0b4a168c01d809d01e20294112835f03ca36fc9ad879d04f621aca41422588221f6c32183dd07fe0894150825108c2125c48b91eb0a81089606b833b0d3a08aa10ac17f0fb619d433d81270cfa190c06b83b5000e08541af8a8107ba0ffc19d88c9045508560bf87db076a012c714867b0cfa07ec112823907ba0ffc10a832f04f608da10ac0070fb60a841288247089606dc8f38d1b0429091e8e5808e842b0854943423982fe1f6c1da804b1c5204b40f2823704f6126424788fd0896023a11bd1871b7e03bc79d807682ff04b433a8127076a05fc11b835f047211041ea848f1c4e49740d7827b04a908e60bf83b50cfa049c33d8675025a012c11b835f000e08e4247828d1df202265b78b7f17322e3435186df011108e600388c904721b4c1af8221147a23fc47e84490896111c23e8dbf24ba07a40ca854b0a7601ac2e7856b258508e611c835f044207ec51e80070932124c19784410896111c6df925d0da6065403585e7048e3be494342478efe21e42b58de10b9d08e64888c90846f05fc00383b5119204b433a867b0cfa190c06b83dd07fe08dc115833b122227e453e8cab089601c211bc0070fc608ae10a8b7f1732380c5c642159b4e4ec20bfc3b5024e19d433d867d01ae05fc1af83ff18323c3c02c417f81ae190c33e867b0cea05fc0fd8225043905fe09683b500960cec3f18a7d150207cc0f48409042e08940fd86750cf619f432180d7042a00ec261821d00961f8c2f8817f0aa9085611281fb0cea19ec33e864301ae0ed402580f1043a1f8c2f8817f042908769a98ebf183218ac02c8e8f253e4b8c5d64215842e08942aa84ab082216942d18215067622fc150830f04c908569a98ebf18324abc88a8de303fb369c3518b8c83d30794150848f06e609920f2c08100fa0cbc1508071091d071e1da804b1c8e15642ab81db0b3a0626204923700d505fe1da804b02fe03cc28084fd01ee00ec67f8dbe81b30994040807d01b105fe27080d726a6430c4658ebe82cb00ec0858155842e092c14f41258822169485692ae81b3145c00b810a81630ed402587db1c5202c428184ff1426027467e91f281630ed402587db1c521e8c3ce82530162284c04e936510ea4aba058c3b50096005c920840906be088413d806b03b604f4723848f0cea06d408540ab9772290c5db409d81de07546a140898c92397c70d8737095637d2043c8fb11fa06ea03ac007255d018e003929080bf0b245c04055833606641b3402f841e2fea014c08b0bc900760e18cdf1a6d002e5b88e171749001e03180070e0a007465d8063003a002c003870500520b8c017805510c60c0437b812480ab001c382802f05c604148e192ec805f2ed44e483008053018c00e800b005e001c38280291f064bb2017c0070e0a018c00e800b1f062ed2014c0070e0a10840b28f83005d002e031801d0d12002c00387051be2017c03a8055005202240438aab177a3b22014cd110051021e00387051be201d402a8b491392241a03ac0070e0a32c40bf809d036a06c403a405580be015423180070e0a37c4005868901122354043405588c6001c3828df10e56002c47786891df62c6c02a80b1196205fc06b90b700eb32dc63b869f0ce2071a02fc887000e1c142108165005e46cc02f401d80c6)) (q (ReplayFast.packedGroup 6 0x69a0bcc1a702f207965c892850e71069ea1b8739172505e63c6876d10824242044cbab174602243d68d71233a499209cc00d01520ed405280ef0c8619f433d8675038e012c4648d43037a0754093814f01e207ec5e1813917462dbc5cc8089000e1dbc95086050e7104e600680a9024e029409c8007014e05a47874139876a003405488c901de19f405286430cf619d40e38d43037a0754093814f05e6369c09c873902de1b74379844107fe331c87c8907091a052a0a7c05305e6053c6d381390e7205bc36e86f308820ffc1e9835f121a43e400788791dc1049e05283b5001a02a46a181bd01de19ec33a867d0c86049c0298fab05e604e40a7cb6f16fe2e343518cf48273369c39c86f311a6327477b4127814a0ed400680a91a8607540e381890096232407881fb042e049c150833b065e2f0c09c8a2b13b201ec541876c8273130c09c8012824f02941da800d0152350c0ea81c70312012c01e84c3024e01c409cc4fb0449049e077867d014a0ed400680a91a860754078827b015604940e38189193612440a58917061e17c445f882d255d049607786750cfa0294666814b01020c3c18680d9121902ae00680a901e209ec0fd80a5076a350c0ea81c703122324077867b0cea19f423183ff08ea121c64d814b01020c3c06c8e9d12123afc9a987df045e236c0558ba481e302941da8d4306be120c540400d9192029402583b501e206f409e80c301de19ec33a867d0c860494270812702723afc9a98c1924ea1824a1a86b30e5e2e8c5dc8e9300b200347394139838e0ed419d87e314fa042c54080191bbd049e077867b0cfa190c00382f3024e04b45b7412785e604b41459344824b03c4077867b0cea19f43218125000e0bcc0968b611c362d8a092c6750cf619f43218ebf26a63064304872f0c5103c607786750cf619f432180f109c2049c0038ebf26a6306430486290d664a82078c8c901de049409c80c3038e069c07880810cea19ec33e8643014a0ed4025814f02f20a840a58a8103e633341ab810b122e35ba092c1c7034e03c404080ef0cea19ec33e8643014a0ed402588c90312053c0bc80690bce0a840a58a810aaa46ec0f98ccd0249071e05283b50196076c6a141a79192029402583b503aa04f403e80ef0cea19ec33e8643029e05e4540814b06ae11147174179829e0c5419d81271786001c75f9353183249d430584ab0c121554a1a86b30ba23a4c449414b876a012c0d382a081e303bc33a867b0cfa190c1da804b01e2030c00788c903120cbc0a5814f80a6049a0a5c00f01b20a840388a79060e052c2f888bf0b4a15520a5c127026e522c9618759100903c6078814b000e014c93480a500960ed409e832f03ca0d5c540414b81de19d433d867d0c86049a085c3b50096053c085806a81e3012c1da80f101de19d433d867d0c8604e446481890296049e1798127025a3d520a5c67d0cea036433d804b000e014c085813721b2130c34b859f0aa9042e1da804b067617c453e8555098600f2077c0a5076a012c0a187cf038e12dc05480cf018606f40ea80ef029603c40bc82150456042c029821c845708540a580a5096e075402583b50286033c3ed88c90496004c546421da0ba155c95c859d029e01aa10ac0a5096e012c1da814301861f3c0e380cf01de052c0ea80f102f200fc27f84a7042a06f4054810a842b014c34b8d6d20b905e631f84fd28e9052e07780a51a0605e402583b5014a050c06780a9038e1f3c0a5800700a62efc10a833500d6179c2ad84ab0c163afa10ac179014a012c1da814300a6030c0e382a1150207cc01e822109f649040354179838e012c3ed85030ab2179c035816584420cd4540414b814a12dc0de804b076a050c06780a90f9e042e5df814b05e6049c0968b6116c6189c70d40ef814a12dc0de804b076a050c06780a90f9e1b740778f4b0b9216fc3ed80530aa612ac085871d177e0bcc093c12d0e72369c5b7410b9d7e342c60c40ef814a12dc0ea804b076a050c06187cf01b203c4a5c804b014a12dc0ea87cf01dd03c610b8179002103be31e80d98e46001c39440a58216049c07880f701e603bc06c8053014a071c0b680f9076a012c0b28215065e0c3414c8ce9042e01ac01d84c30ade524210acdbf08c214041ff83d9056e0afc035803b09863aa20b2c449154236fa093c10b014a036407780f10fc203dc07980530fc60ed40258839024e059401d4127814a071c07880f9119603bc06c80530fc2012c00c84fd024e154c261840900d60884674931b04c9071e1da80cb03b6391a093d2cd095216542dd857e821703c407b80f3014a0ed4025810b038e13f42a9923f014a0ed40938e4703b60622093c3b50196048409341c78076085c0bc8dbf0a02154c2df8bd4821703c407b80f301de036402980a5076a012c0e3812103b6042c6df8189098600ec10b8178838f03c406c80ef01ee014c05283b50096391c065812709864f440b2c21702f236fc085caa1219d03c606c80a5076a03c407a88cb038e02a40658121021608740b284ab042a3afca259352843b17a42f78dbf0886049a0b2c04b014a036407888cb0216035c2a984e102ca08563b184470e1e104a085c1c70152232c07780d900a6035c08541c7919603bc06c8053014a035c1da804b038e391a0fecead16dd03c646580ef01b2) (ReplayFast.packedGroup 6 0xbc401c403d90c21f643cf807f066e218413d9265171e01ac198831504da2c745a5838b17721f6412682831e92200459a85990b2e15bc01e81630f3a03f4321875d0ab6352c28740fd807a01fc1478d4b01fa18ec053866b01520a2a147c4e11702143c2ad867d214618b2145c40d16e109ee19b87d910c2019c13d828b10010a361468b1c84f70cc401c8e85219d089e1368b1d0fb22184113831506760cdc1988b4b07160a3c035827b0072117c2f68bb91e922cd414882930ec21c0c867429383ba4774a6283d484f721843ec827b0f3d0a4699f90ce851f20b42f988ba84f709b4113833b06620cdc3ec824d050209ec1418315163a2d2c1c5823117723d2459a828f101620b44a388b103a60a4c58182910c062e043508d4b0ec10a4e0e98407298225cc3b04291963a042c1b480a901ae038409e8ac8851f218440088bb0b2a0a2a146cf491669089e3ec8861117a3a7446185ed09c600e4113882f10c22024145c27d1f3d089e3ec8861118617b445e880b0bea20ac5d284e300722d7c41787fd0f3e089c6808b710d9e1a6c867427fa35210fc24a427da05e4162139c1e10cfa12da136c25304d71f6483a42698c024a2a131cb710d5a2e3a12dc86d10d600e212acca70aee1c4c34b818710ea3a1452982751c61092e43589111be21b5c2e29463160e313a124c5031e59091e2c58e3884730204a3193e70fb2097211bc9131e6105ae15a816a845f0b6419f422d874e3df20b9c8691fb503ce27e80f2820b001c1849255101220c482c40cf954a2b1c5f080dd084a0d9a049c64f0e710246040845e80bb3d2c95c403f909605ca01cd26723e6001c1168a9080371bc43d984eb0ae5004606681dd027d003e008800f0026190c517822f0022003c00980391b7e476ca388ef50c92195c51c89dd11963ffc00d823703c21ba450580a9069e08348c8401b80363bcc04891db0cae27740088013001e08bc32180391b7e00fc09f81bd1532481c21388d323e6001c4e1403f8152463a00dc09123b6195c4ee80110026003c3248a3928e2024c0828643007e00e406783ad074e1ba47ff88c713b2083475e86e90022003c009801b13b201744208e6f15062a6202ec011001e004c01f805d0f4e1f9a067d1db0cae27740088013001e192451c822f0c8600e46df805d028a050c1bd81bd019e10647ff9207145508be32180110026003c01f80391b7e0dfc1178091072a0e7c7ff89dd0c7a050c8ed80cf261508be32180110026003c01f8dbf045e274c31e82378c86004c008800f007236fc8ed8ef50cae1f3c4ee422f86fe190c0088013001e00fc01c8dbf074227740a2863d03c23bd2049c6430022004c007803f1b7e024c51c865b0c92197c87791db220652c4a3a82391521024e32180110026003c01f8dbf012618f41174093846e190c0098011001e014c0498a2f1de9024e54886430022004c007803f0072024c124824728e109262fa85528127024c2558a910026004400788cb1ffe0924a3887dd0fc6276471a86e88493190c0088013001e091ea3a823991b241e211bc2370026004400791030cc643bca38864328ea41b483c42378c860044009800f007e00e46df85590bea43bc77a865b18b228e2082c6430022004c007803f00721ea411b80930f5a1ee43d98104846f003c02e8011002600fc3d487a2820b041465a91030aae156426985f51472196c877422f8022004c007803f007251c477a85f50fae1562116c8d3153105ce39b87391ec22f742ee896112de05cc2b1868c82ff240c482870f146503ce33a804b076603dc079817f007d08ae5b886b31771089631a81b726c9087687287a2842b010c0c985a3094a51bc03541e59e1230e20e3c007161e2cf45c58b8910c62ff20d3ca8f000e2aa20c4cf9f10c2416440041798b8a02720b2cb9916362e348038b7e829f3f0c21893a082972d7425d8ba282732d243568b38826f093c4c84127960202a45a483951f0e2cca092d09f1a260f52085cb4b1606434c5dc40f191ae23645c440ef94aa3744a6d40d590364372058c88f0f16175c2ef849d09e902ae6d38b8d17321a8c5b740a59f160de41bb870d0e1201c204ec1b701b10226150829f066a08b2016c04b076a092c19d8c5d150201740ea802d05d20b6c173827d1536112c044879b0a6a3682044cf9f255d00b6025800d06760ed462e8a81049a02240ea8c89049601ac116809d1bbe13fc2638555014a00b424c81b5031e04f2052c8a1247902761da80c10139022603380690be208b4268883b27661552006c3b5009602940e3800d0fb6092c714808900d602ac19d8c5d150202c402e81d5027a030c08584ff1bbd02c62f8823710d6169445f40ab809600343ed83b5049602ac061809d001e03c40fd850311921e7443e88750162233c94340ab838e0224035800d076a012c3ed8e29049603bc11b80ab09fe0352077c4c300f60352055c1c7011201ac00683b500961f6c714824b046e02ac06ac077145644140039270815703bc025800d0fb619ec33e88c9026e1e52044c00d0fb60592006c0ef0cea071c33d867d0c8602941da804b001a02a446481891a8601a40de81d5024e053c07881fb02720cec53e823101560494053808901aa05bc66392bb029503562f8801702f21b746a085550a2e03542e58759117d05e60bc81e50f5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c3818d1d02c220cc99f80390d3a15e415e87f9144601c441892cb23520f7493982910e02232441586dd119e2ed45808b1b16922f3402f80a7009a4b4c10c80850651017e5bf80d71b2200ce4638b6e803b231c00e8007105623240048d1d1062202c1a78379000e00cc02f88cf25e1017e0b08007293a233ca07403382c2001c0b88033293a233c58183ef169500ce1ee9173037200cc93792cb007100ce0dc83dd0dba001c35092cb0072329c5df88cf192e00cc44f8bb716062e6c58e8b8100be374c1f78109217e0cfa1bcc8cf11da08ac60d434f800e3b0a19ed43f23e2314200ec8c91056002468e88310ece2ed45cc801d202a2dba00ecaa514ca001c5dc8b0114521b740b8865b06f20e2458d8385109e0e0c35086b1067a109c1f590db199e3e6c00e8bdc867b2a9451483c102e22d2419e82d307f50cf65808b1b070a4b841a780a906790e0e39c873700aa175c81883eb05a60e0c4db438982c20de41ee828b0dba0e4a1bcc6dd02c20de41c48b1b07270e4c653926f16fe1a840c88d91222a374c06b84ab16ba029c89e43898cb62a945328007177228a40b88385071244bc5a48ac7069a213c054833d0d421ce439b80550bae26da1c9c161052200e44b9844f03260f6c3fe815a87130e542138d49109e38b4667846b22ea07bc0e18fbc86f350fc14582bf23e206e48d48809169217148bc807125a6541458d40099a3a0584419837900120a2a1bdcb1b13c62ee21bccd1d02c2323c419828d06f20134021819127390de6146857706df1a7c0c3816900d6159c026408f807221d4047436b8ce234121abd20124790d0e2198e7911f10cfe32786291cbe024c39b8d4d039a16b44b289a109ed0cf60ed8fca814b03e40524337976a234c85c800717150cc62208492865b06e49d2431d9e420c745d840f181e22ecc46e8b8e8653109c23443278e3a3a0a18ec8dd17190c3e43c887b00710c361268c6086172c9c5918ab31f2e2baa07dc0a7009900ee07d803a861346c459788e117110c160f0891509310c0e1998449092d0bee00382fa86030b5c48242d9891e0c0416c83d286030cfc17f83d285f7233c57342f193e22ef417842f383c219f43b2421d843a1e72178c70f00710b9e6728d111c9a00e2171c1b901b10b1638782c485af173406c42d189261264181833e858b1c4401c42c390ca219c01c42c18f56212415ac2d1111d024603f80908563248c2598c0a855741c457342a190ea3a8a14fc8031012166c2bd42998c5218b436f8efc85270ea46634291889a2572147c71f00710326064804c851b454c61a804c85170afc1ec42839fce20ac98a93bd1002200c01c9265226a30d40c88e6884fb112c224803884f7142c136c6370e1209ae31e82250c6d09460d4875c847300e412e9462844f1f4c9f3936480ef01dc5c2403d8b36416401e41d3800e35a40038f0e835721dc01c4189a10e0c24076c43f007101ee03380650816032c928883e80f3190431d85050d0d01de3df8b8a80e706e4724404d80ee01ec03c8038807b1fe43ce402d97723c3c039804d007a06243ec88610676230c2e8882d23522ee44178947173609b44698b8f02c203b450a87fd1c8600b493183d71fb610649e040ed9772234c5c780ed1772234c5c7869d0d3e459436e8e3f0e6d06260398bb9128e20b4405803d04da2c7443082671696234c5c78161031206ac40482bd03a60fbc58194cb044e117a0d5cbb910162e6c4158861174a0e2c4698b8f128e05c44438aa9145a1ff49318b030c06296414b86b711d5062603989471772202c01e886104da2c745a5838b11a62e3c0b0882d009a1f6411c88c303121ff472181ab24c609449658b031d9605aa0c4cbb91736234c5c781611696202415e81d307de2c0ca65845f031201fc72b423980e6251c5dc880b007a09b458e8b4b0716234c5c78161105a01343ec8331116206ac0e983ef1606532c98f822783721a7a0e9c0ed11d906ae4308bb9128e202c3fe90cd0aee15e40b0926300722c0c1f7860308d21a8420c8699183a334c38b8bfe80e701341368b1d0fb221847e488bb117a2d2c18a838b177206ac07e807283570a345a5407390c21f6402688bd066e01ac5dc826d163a3f245a5838b06620c5445d803d1736221c5548a69100620042dd8e4300723f6c0ac8eb503120f541ee8407031e064c2388b030216072c7fa8ac916e219ec0398623226a281a0c4c419036a06ac234846f07de072c5818ac90766032c6a1404d977200f448d8227105620bc4a387d906760624136886109c641d43ce824d03a6234c5c7826b047244e4026426b974a2d7c4698b8f007209ac8fd87171f7e1054350902d16e109ae28784a702b64594005928a83a71f644309075046209b458e824903a5089e3ec833b031200f41368b1d10c222fc13582310f3a16f42fb81d3805a3f6c5648d4517010626430882d117e03f62ca8800807b1f644308227007a03f441685f3117d03f6113803d0fb2138c0c4882f05221f6401e84e3031220bc4a388610f3a074c07e803883a709f4867815b82b61a720c4c861117e1d443a485ed00721fc40c440fda816433a01ec26d163a24545dc87d9117222bc19b8331007a03f403581d303ba00e45648c6d1702195c070892481fb0cdc430806724ca433201ec331066e218413d806b007a) (ReplayFast.packedGroup 6 0xe42ea81971aad00fe00e8b8d10562ed43d9864316ba4134419880b1206243448e91710ce6012403d803f25ad01ee5a48ac7073e20ac419917108322ed403d81bf08de0c8c01f8ae480f720ac5da8849109610645a48aa514ca28a468e817117ba355c605846907d60b9201fc8c90efa1dcc151829d06da0ee200dc8c7105600442318625176a2eac00e8b8d154a299468e81711062202c5b7801b173202ac32d90cf00f6106401f8eb90dba1ce40cd8392807f196c3d9860708c62a945328a29111e22442eb82f501621ce40cd89b7206200fc18f8ae48163224417a888f0bae1b944a489a5016101ee4158bb50f662dbc5cc865b003a02ac5c68a65145234740b88831101601ec0de81db0e722b1c36e86e5007e2b940688891063e0c6203dc01d171a2e644158d1d00f636c417240d190823ae495e9341163501ee32d86090152118c5da87b314ca05c44058ac700f62d746e985df1aee16dc3728d630e7d01ee33a8f93163601ec5808dff01ae4d0425b8ae480f701ec9a08ae48037004400e801b019b244c867403f8cc236c43048b0101524cf2019c6ab0b12181a00dd0cf211633944e4401180362dfc0088ac70cae00745c6882b176a2eac3d98d1d101623645dc86f100662c6c1c78edf01c21b7437a862d007e2d2448980d1118e0332068c8411212106461740cd83be1ecc405888f140a174457287610d42010c0c892511d1500fe56380e114ca05c4463836916de1e241e2403390562ed45d5801d171a2dfc68e801111b22ee400d8ac70cae1ecc532817110161bc4019862b0dba1bd43bc8b49118e0f1c5b74033803a2e340198133230900ce5bf8011158e036c06f80d70cae00745c68bab0de2006c395882b176a1ecc5528a651a3a05c440588d9177200fc4478891019a2fc43c5862700650336177831b058a1de45a4403397ba24b44b089b5006500fe5d586f10e562a94532884110963ae40bf8bdd125a1b74162891312c226d467d8b49006608640688ae4806717842c1858b0d1a23840a8401b96fe00445638657003a2e344158bb517561ecc5528a65145234740b8880b17320eec00d891d169208ac1cf8d9f0d4a433c3788e0301be355c6e68890803700741dd8b9916fe00445638657171a433c7018edf01ae2c6c6668b011f2e00ca008cb7f10562ed45d5801d171a34740088b9907764c8c00d803f08c6076c13b8b7f17562a9451482710de2380c9cb84f101ae3104066427797322a945328a2916de02ac08440cd8f66033433d84d303d6282c0a0862315ca01041bf86a1140a09dc4468736807f006c0089323003a0eec5cc882b171a2dfc5da8bab0f662a945328a291a3a05c440587ef1692236413886f11c060b2427890a7118e00fa072c28b009900fe5cc8b8d04e213c43788aa514ca2dbc055803f0789006e0089323003a0eec5cc882b021a2e345bf8bb50ece2c6c00d8b4901ca2dbc05586071ba6163c6a684c1025a380c7f890491fe62662072c0111056006c48e880b003a0eec99190cf171a03944208905026711441e140e5976a2eac3d992d7111e1e2c2e8939709c219ec26987e10aa1006e008801d0035013e040807d01b204ca00dc3ab26462e645bf8b8d219e380c22380d706ed00465bf801d171a2eac4158d1d1062202c00883af01ca013c33c867d00362c6c46c8bb904fb244c178401b96de2ed45bf8bab16ba2a94514801b272e12b43458606809f035c23181dd176a2a94532804f04e62b9413e814106fe0eac58d80e9047628141b2839391c23bb213ecbb50f66064446c8bb912260bcc2e885e9112a09f418a89ee809f077402791bf03220e4c4899182809f2d742758ae5009e05141d5905e875f2dfc32188a90ca60f345ae40e596fe0ebc33e80e485e3344417843af9a3a07745bf801d171a0aa41d788d90c562ee436e89130ec61d7c2f4804304fa124a1e6c0cd0da2134c31143af86fe0eac1da8b1b1bd62b92154cb7f01cb38345ae401183ba2dfc5da8bab0f6605c440580e5019a1b4433c862309a62d7432984eb075e033433c86d10c4612ac00880410a5103965a4872b021a2dfc5da8bab0f662a945328a290ece2dbc45486f111b22ee41548b1b079a364432393970c52035c33e84f107ca2b9496b8219109644a42f083d1136606840cc80e507bd0f960258bd087c71aac30385850d190f7e4cd894d18161304190860b08de0e5405e43d19b222f74720899b1fe2182c30486ab09810f3658d86f10f66299436e86f5078f0f1442091690787238459942a996fe22a45d587b30de22dbc395810d154a2994514838b07860f144258949127624cc4b281cf078e0aa437880e70c4e226c002878f06c61a2c235846f059e3f5a1e3c38b17561ecc4548b6f021a2dfc5528a291b22191c9cb862901ae00c433e84e10226366c572804b20fa357409f43c38dea03a46c843bb971a2e6436f8b7e876f233c5c7418183160604145439383be41821c4d3ed17710e0e7a68636869f0af4189422b97322d240e58ac684331edc71c415fa4b62da2053c22b1735023ea34808e80bf057c026401d83a6002600486dd119234740b0800710660074380933f0e0e1c0c01c82bd0d3a15e43fc92cb14460a4493983dd00e2017c5818b81163a086402680a701ae3644194c8c716e10866969808583f627a202fc009003a)) (q (ReplayFast.packedGroup 6 0x2e94210880b103e10a4216c8c9160510a65dc839507de30dc5cd86631772433c1ca8aa9145a29a44638b71014e016c18b8fb1184212ac25687810412079c573442180162e945dc8b4b11aa2cd42108b0306f30fbc46383788843002c4648ba480172e6c5db87cb0a322ee45a58767103235d41f284210956002c25784b921aa109c19088191eda177c33187cb155228b4534839507de180c86982070d421ae40548939127a188c48f89332102026456480450cde14ac5c085b50c561bac6ab442791962c0a210c8191861107e27b8f79097d10763ed8bac88372064838415b8326063c0ad857901f51056a1d942b06ed104e36281672965104600c83fa881f2e243568b6a881b0a442278038881704ac9b69164836306c400a43fd943e0a2a1fdc803100e171c2bd43eb9e6e22121f3c3d3089e113401c43e5976e35dc5cd43e3813603ea1f0c7671e721eb40168bac865b001c59a8b0311a22ecc1968bb722820a341e6869502c2251c095432d800e23445d9865b166a2c0c3df88190eda18240fd80a906be0cb40bf86dd0d2e0a342bb92fd1db905fe1bf865b155228b449e8955160629a46cf87370e722b2405e85d703860e9c04c817f16390f3619692cb0d321a742e28038865b059c61d430b911e225416682f71d5d06aea1f8c1d1af6059c0d5426b903a2fea0a7c505079a1f4c3d1821d046207dc1f0826b17d2190404a803f036a053c0b991d6829f41041ed814e84d70f843e987a3043a07dc643828f27ce089c1b8832d04d61c340d9866d20820f6c1858b2887c331f433a90130fa603dc31b85cd24050f7e481890508a60a3a1e6c3cd11a62c021e8c2c5240a00e21e6caf5000e3d6a0abcc8302ad0f1e4259020878b2c3c3568b0a87870c449a743b9920a240c22982c487232aec05c8b6281e70a3c90d81310071003e27e85010096190c0798143028a026c0eb821719de003a0aac04b02aa17d433e83910ab6128c04d94ad02850bb627e84c505d9095e33a804b04ae36cc0ea8f8b1e9600e2147c71d051d0ebe48a833b0bea39fa13fc90f1ca60b1448141d983b2245445285f304fd0e8e384870d00710e4e3ec82530f410e1e003929686e31c5c389803886db12ac794431f856a4aba178c443088a00e2173c33900d50b8e1628908856b001c18e4277922221a432e40f197d61104078427199820e8c21d8cc717d609b613681af002909b6a0e81af002d093e39b87390b1a1a9a10cc8491112272c60341e78faa014a0aec50502b907962708e1a83bf1714171414f960a2c7c0a78e2c82d32ccc0b4933683bb28ec7ab410f9bf6043a0dfc5b705ee24ea0abcd3502ae093c6a5417f981642145ee416d815203ea017c81d005d05a60038ef882c71db43b5820705610576338826c818b00ec06280fa82af19cc7c541518a361484303413f9732177c5da4139870e079a096c601025904ce00388288257001c0f24127800e2ada083c0072929041635988ec820719141f040ff8f561ec2072c86114d503863d5837081bf001c71f40d190e62002067c1b726a901360ae804c818b055c02640c382c60132060c0ff009902c6060804c81470314026409b8186013204bc16900990236051804c80f7025c0264017802e05b2024c017020d005600a816c807f0054081403382722cf200dc6611a61004600e88331a3a20c4415880b176a2eac3d9801100362d244638b6f007e00cc32d86610cbe2e645638b5d00922b9496b832310823a4c058841900f6232426d404983ba2d24046804b160236b458d8049219e033c385809a819f21ec43c800e8137243420c9035070101260ee804b011a1c3407b863f027e13f4060818f0daa0394093403380362d2402b8bab0022231c01f801d171a2dbc4158625176a1ecc5528a651016012435584b1006641343038609043222544478b5d09562b9418d88411d26212442387e101620344481891d0e56026c06780df032e24b44e286fc81bf00e40828636819f17a4280855081371aac30380d1083212ac8268b5d14520f8c470809b166630a48b48453163600e41b2812b019d034636e870b0b1e2e62058ce9310820342024c82b176a2eac3d988c716de006c008803f003a202c867804911222104058841901a33ae4482870b123902c64158bb517561ecc405801b1122212442588411a3a2d2402b8011154a2994514817108de11a403d8b1b11922c041f58a5d070101ee4158b4905ce24743859169166611dc1724057872a0b92024c82b1a3a05c400e8b49176a1ecc8678b8d154a29945148323064224f44998049109222346ab807b0dba1b9475c8057173101ee4158bb5111a2d2419187b3003a2e3403d8b990e163ae402bc4190e16065c42088e1166645a42298b1b00720e2c1b3836501ae03743c4836b008a14ac5ae404994522a9468e8171169220ac5da832100ae26d4405801d0f66433c5c68a65111e01246ab878b09c202c403d8b990e1618da058c6e50d16178428d860680f71a8c81e40498f660ad201fc01d219e20ac5da87b30c862d2400e8b8d154a29945148d1d02e2202c01f86710cea2e64055891d158e08ac6cf873f0dba1b9437085dd1206355c4a2403f90562ed43d98b6f0c862d2400e8b8d154a29945148d1d02e2202c5ae904d009200fc36e870b173202ac6dc4049908221ec43c888f1122) (ReplayFast.packedGroup 6 0x4cfc36282c717722dc440c8649222a1db425584bd1e1e4a5c15b802511da03bc1ee912500eb0f648f481ed012d00de003800a8007001c5dc80030d4200dc0058f0f252e4c547f391f3089e059c986943f0dba1a3ca09837101be02745b88b812516182483384ab0152138425480fa806f001c99b800700064abc364933f261e0adc3498577081a0f6a001c0070006014c5dc8007000600dc005933f0d9223440ee945517664c3c15b86930aee200c953909e806f001c21680070652001c01b80751736118c58e8003175a1d9c3508a2d14d21a240d386010cb623546108b351ac207741c393151fce00e40cb843f261a1b7434783710e6e1ce4864880717024a2c894810d054a040c67d8d4d1ebe3d745f0820303e101d6003933f0d8e245419c8837117a2314748875328aa076483f8038806f001c1a2888701f21a8434481a716960fbc4638b7122b6033c5648b9b267e20dc1a581fb0f0212ac88a8b810e0219cc31b8cb70946324c07b94e3255d000e00380f90d12069c01b80751736000c44388c90652033e5818bb9169629a4085865b1fe901d60038b1d006e1a240d38a69145a1a843b380f916964cfc1638bb90d8a2dc44648b0300ea2b9c0678b5f085e0fbc0ee814f170244542558ec4819f0fbc32f90d313d202ec0ff86831c2a12b41a84075800e1b145b8803716962ee44648b0322b62b24363933f0d421f5411181dd0f0212ac88a8b8102ba19cc13d84d6806f2324003803715922c0c35088c71b622dc201bc007019e4c1403a801d10c200dc14140cf800e2ee4005933f28aa23442008bb3019e0074742802b007103e600388c9160606fc1bf88c703ce503c97883991592396c0ee80f90676089412a88bf0b3e1b6c0c9818d030e123c17885bb0b7e1a7a12ac8c9000e503c58180f925e20e645648e5b05864aba112c33b267e24543178fc91d2229e207cc1dd000e2324581839915924bc4a0781bf03ce231c5b8837f00164cfc07c92b083bb001c00e92ae837f0e5c57340f98eea12ac350800701f245ec0df40f98c02168c25580071772002c36d833b0326063424782f104d203e412b87131f3a31aa0dfd115170105de0b38c32820f3f9c98a8039087e25cc98640b98bae1b8439b40899ac24302005c00308c62edc5cd8aa9145a2ee400587bf103202245b880a70cb604143b688d503ba0b4c30482cb0a9102265db800300162ee440c87bf08c62e6c5548a2d01122d7c2ef88cb1606050c86a90711ace0c2a044c8cb176e000c0058bb910322e6c58180b91d6a022415540b997722edc40c8b0302861efc3b6820d15ce4abc05c81071701050e1fb86b911d9041e5168aa90f7e206430085190eda083c13388d5166a234c5c7846314d21dac08388ed06920d1c0a185891f52163c44a86eb037e0bdc919414383f6099c28c860108c62aa45168a69127a0c2c499899d008e12fc6a686dd0dd61cc44e39031023e0cd46578ac9083a2a02083c6b7127a0c2c4ce872d14d902e65dc8bb710321efc957876d1772206446a8b3511a62e3c3df81fb0ed612ac09986ed061a2eb2044cbb911aa2cd44698b8f0cce2b2402583b522fe2c7497880b901ae0da411892af0ece02245d682551c661f6c11240898f7e1d9c3c18a4300a607ec37680888173012c33688d5166a234c5c787bf18de050c5d6805314860bb40fd80a30dda4a5a005cba5118e2edc001800b1772203c05c8b9b16e2029c5d288c916063e440bb8bb91042207c5cd8ba516e2232458180a7145a2aa47c88ac9020e196c2318609015230f439c87c1170206f47ae86751f26066c6ff8b1c82ef1b745dc880b159251540bb90cf039a00e42bb8df926da3fb41b741cd887a1dc40bfc57129dd05de36e843f02624c3437941078cb6358205cc00b176e000c5d28bb91042207c0838b9b16be177c3318ba51ba61cfc194819d08c62aa4516860902ea24ac4b581cd017210b2005cba51772000c5db8b9b155228b4534800b02fe10845b8865b065a2d7c3e585df1ba6041444a82cf07ca455439f82f7033a05dc99d432d9772234c4768b8f1e1e4a5c1ee88c9003a2c0c6398f911592033c01c89eb0aee2f9c34f8fed012d033e06781d502ce10fc4b981ba82ff041c5d2400b8016041e46380a6801712ac5cd800b21e22dc2005cbb9176e000c94b8b9b11a62e3c00e88ed07ba3c3c26a84d3232e2d7c639843f0f96374c1f280390dba21041a94003969610a40018ba51772235459a83790859000e5db800b085210cc5dc8b4b17362aa451687670f7e23544698b35171e354425580030eda180c47690b1252e07ec58183dd07e6232c5b892dd096a1824196893d015237a48a8895506be05fca678c730dba455415f8443017a01ec08391951941110e1bf8a2d155224f44998a69015a008c5738047074a492c73a8b1c800712ac5a58b5f17722e6c5548a2d14d21a8405386b30d721adc4658b03281e0fbc20d802f127a434c4998955133a02a402384bf0c46000c33680bf1702072c76d8e6708e23ff46ab443397722e6c321865b16e2231c5d2843309563542219cb4b11962c0ca0790d30152180c218c6a10c4510a60058bb7177220645d2880b16be2d2c5cd842916e2433c217843103f60c5c21644318f0212ac02d442f8fa6014a214cbb9103210864638ba480172ee45a58bb70016))) (q (q (ReplayFast.packedGroup 6 0x1a402c8675076209842f881d307fe05dc12b815d06e215442d1946a80c7018c02c826103a607540ae81d906e205d20ecc3ff001a0ec421e92cb07a60abc15e82b90dc601d404b8135248105761ff84fd0a0200e421e92cb07a60ae404b406383aa016400383b1122e05740ba850103a6018c01c41758cea18da0aec05906e2001c48b83b103a6018e1ff90f280b301644658007001a0ec40ae8175039a244400383b107fe3274220806319a212440ea8339002e005404d807482eb2efc00380ab02ea082c0ec83ff08820f4c112848f037a1ce460b422585fe08ba105cbbf000e0eec8d280070156082c0b4c609015205a41ff844106be0f4c46494c684172d8c36f8b6482eb0f040e6415d800e0ec40f08913039a018e1ff833080b3232c867806304aa080c00683b1021a057402c83ff2829016674481e701ca14642318bbf068a05d49ef8cf7119e304ca0a92a115ca016435886b505920d0c0738225017a182c6a68269127626dc4cc89b112721cf4260820b04d6178a134c1770b56399c01c81bd04ad08960f380e512a2255449d89691fc905d623188c901ca079c4678c130c0e18249508ae516fe28a45d18d4d0e72419c164820102ea0cfa0aec00f1771018e867933703c2018c33e815d001a232c1108409044a00e42f4875d0d420ec4464826901523afc896935284d30d7c0a094c724ba0f62112c40902ee4cda0aec0630762078433e82210812095c99b40638e061c1c01c822500c62ee446d8b3307fe057212bc43d07a60bfc247425584462c6a112c8cf001d088e4698b0f000e088a110c5ef0d8e1d72101c203071a2c6c1108223919e2c72110c203071a2c6c00388d3161d022604482d083e307841d8875f03e20bcc38485ef0072102489140cf8bea496406783a28407003457282fb001a44c20ffca010071079e0f38a6483e31c346e741e783ce233c53441e7800e234c52841dd943e0afc16e405f80be03ea0eccb3311a62c9a0e6c1691df223845c641bf91a61e2c5c341a7857e0adc06181590ade01aa0c6c37d06ee0eb428f4189992a1c5c04a8c8f1ced05961dd8628829f20645c2412b82562aec4698ac682570594469909516e62aec3288298824f0a3c91a40478d763d5a00fc0e5003e40fc023411f9b920d9a085c90f04fe394c43783d0820f013403540e5954a039447788d3034d03964678aa8814f0f843df8bb6805b07ec86a40259b0a1ce2007cf0f252e433c0128107001e04ac7f6810b01ca4cfa007cf0f252e009408390cf014e00b400e8ba5128e2edc3df811f1dba10ec21e8b1d23e615dca058d7b18a22eb40078841024d047e15f880b0086287ca058a790e824b4a016d0cf252e0074787802d1daa433c94b801d1e1e00940838947014e047c0a7947f26de057615e843d07a5053e2bc806929b65264a788841087a41cc58e91f30d2e21d40078bad024f2814573411f812e0f6416f8c44820f433c364811e81cb100409340a78e0e10fc98640538af23c249b6933e804b00b45b89041219e4a5c78784631736002c053865b004a014c30384ab0c1202a400590cf020e2e941f0812b1fda03940858bad0db60a1442082c30f1610fc0b3930d036e04ce2708a5501f504ae2b891a900d607340bb8eb7024d041e0018fe7262a042c8f98571087e53ba029d297219e002c787840300a60f840838ba480a73c3c2019297219e002c083802d014e2dc45cd865b0c124a5c78790cf00ce53c458e840302c20a2c03284632082002c012888714d22aa45d2805316064984a6589370311014e32d88270eda239c4f440258cb628b45348aa9101600744a38ba502e20f843b68607020a12f41699149040e0092016d0cf252e3c3c029802d0016251c366811f82c2100c1e6402d9e1e433c20992970d8a502c01c843d057a0bbc395812b15ce00b45af8053003a2e943e2880b0c02118c5168a6915521db43b58d670956232c58181331592047c5db914b128e05849ab4133865e10f43628679076a0784311848f01520f74099834c823f1f1446986690732309c52c8ff718160c2c47685d50a460d245ee811b0332047a095d0cf252e3c3c029801d174a202c095402d9e1e4a5c8678053101600b457388c7174a04ae838842680a7073402985710aee46a40bb803880a73fb4205402d8842433c94b8f0f00a6002c3f183e1067623dc01691a929e204ac21f843d058600e42f58577117e230c628880b08f23a64760876c825723dc8cb4053a19e4a5c78786c5082604aca0591f3057a10f41978053175a1f6ca3440538cee1b143c187ad00a61db48b581fb09562a0431188cb264904ce1bf8d2111964bc2095c80b10320ebc5db410b9fda04aa081c9131556244c07c8bbd10f200e207cc9051206112416240cf866624540f08305092e010c8fb408980d2019436c407586be00de4648228804b196c61080890c0d003e003800b000e2eb4133802517022edc0018ba50f5a014c5348689034e4cfc3628bb916e2206401b86610cbe2b245af917b001e2c0c9788bfb1aa23c3c94b81fb14ea12ac37681330215003e025864304420ecc007911f00322a3201bc00700062e9440c8b71058e1eb43508a2d14d21a240d390d51e1e4a5c30382b725ba182447684ab01de29d41ee817b00e900960038bb700062e943d686a1145a29a434481a7006e) (ReplayFast.packedGroup 6 0x37f4445912a84c32c3c1c5836504820d9c85d8a1116e6076407484f103b6419c46381fc84b7355457a411390f22c3c50883df12060ee45b986dd0b9242541ab8b870716193c1b281130c51095e671825587aa3be2127c08100fa0362065c0cb12f6090a117c2c5121908a6228949b1985089e71580fa818f2d745cc86630d122dfc1dd93971c3621a427080c682b7059c03e909f07aa48540ad8416844b212c8f74221812e1a7210fcda302821e2a10ecb8719f62d4210dc0cf00c9086625d8c550ed60b540f8420b81360192104c7871d761dba072c0e50615079e07281e70431080e0f380e5049d08060f380e5078d058e07281e702c5035607280d483ff03940f382b083ef03940f3820883eb03940f38e6a83e7079c07290c0821303940f3810883e303948f4411381ca044a08ac1e701ca04520edc1e701ca414209cc0e503ce04e2014c1e701ca00a20ecc0e51f1107560728eae83a7079c0728d56835303940f38a748313079c0728c0682ef03948a4417583ce0394844416f83ce0394100415d81ca079c73a414583ce0394413402383ce0394011414181ca27ca09ac1e7063104c60728ff68253079c4db412383ce03947eb412183ce40c2078c1e71245033e0f3891e819b079c0728bdc8197079c0728948813703940f3893a812b079c072892c811f079c072893e80df079c072806e81130394495407981ca2502039c0e5127901a60728c0a80cb039449c406383ce0394776405981ca3102020c0e517c100fe1618a6a806b20242e2829e802f00d428280070e3a0a3c38f887f044e49dc93c831d28860a7c401856f107e019400b8c9d039900d601b80350082141468d846d2472112c3ed922b007e52a2020c2b5006b2fa401b8505008200d43ed8641012a0174031805928da4d92031c25b1fb5016602c800a80bb1f6c0474059812a03c496d403597d200dc7198079006e010401f80950a0a08743eb803507fe016402e87a700c64e442e3869f012a03c2031c09517d50176915825d24f20f5a02cd1ed17d648ac3d34035806e38cc020803f0a0a08745f487d70fa6025401a805d23da1e9c12e808124f20162020c0370a0a01fc3208073012a01043eb90f517d6018c63494a30639018e2828641035201cc0208ce1081243d41868e7709861e542b6831c808300dc2828641012a01cc5f58be90082017696d800a808338cc01b8be90082404c2828641012a01f403f8cbd0f4e1f6c12e801903ee016614f880322a21a62020c0370a0a190404a807300fa01fc5f48e3311062fac86781891b321a6418685711bd2245c8998409144900de02c803703c219d40208701044210240ae842a80830ec402c803700ba07341ff804080bb078433a80cf1cf9010606681e10cea232c00683b1011207c201bc063006e0ffc0e6403780c6016433a800d0762032c01b835f008213f4280809b024204d4091863b00ba01a44b9871f266d01a601c872712220c0a02ec06905a2245c38f805c824301740ea80f702890176033801500724b2c79b8309057620242cd939e80830ec401b835f019601a402c88cb00c619d400681d90c6e18f407b81230082082c4648a8d00ba154c2d28597024205dc8f888010639048616887e7122e23ec79a828e80bb179c2f8803927521f9a020c4c3247e154a01bc0cb00d2003401b81fb043e07d40f9812906ba032c033806300b219d4101800d076204c400a812107b20a3c2248561028218d402091cb0f4d010633a919b0fce08bc02e848f00820c543ef827915c62b945218adc8283112433a8141061221ec555848d062504c60ea80f7028104a60fa80cb00ce018c02c867502622f5400a83d900724cdc224890d10f60c22090c01507b24cda065c06300b219d40e9816f019604840ba81d50e4e3d2c094863c82eb032c02c86750c7a0484065805900c6074c0b788cb0cea00341d880f70e4e3d2c2df81230aa20d7c11283b106be018c03282e105b609b424783d926510486065817500b1032e02c806303a605bc33a83b109fa140406581ff03b601ac31d81211926086c1af41ff87624cdc31d80f7007210f4249848f0666245a065c3b10e4e18d40ea81b90282124c24780cb05ce245a0b7c67511960ec40ff871d051e1c7c224822903b601ac1958491122217ec11784fd0c6a10d40b78255026a156c46484dc84ab0d7c10d80fa845f19d431e812900b908a614784490e3a19d4465800d0762124c2478911065617ec03580cb02820d7c31a8551044b2324332822883ff19d4465800d076218dc09880350c76140401c88c91402112426e85fb0ab604a4247832b226624320e9c0590cea0954101800d03a6075412b82250c6e08bc28081fe844b076c035800d07620a3c19584490922244447d822506560ec433a81d90c7a0b6c06b8ed70625095e03190ce845f05d4112c50522ad07661af81210c79074e02c86750762074c27e85010a7e082c0a2814701ee032c01c806b0656086c247849926361124453891683a7018c02c8675001a18dc1d890cf051e1124249848f02ee23ec19591bd0f4e455a0bbc493116a123a031c3b100c6076420480590cea05740bb82250072095c0e942258cea1c4c31b417781ee1c5c31f415d800e016499b817702b907660318007001a0ec403481d9122e0b441ff93368417026c649814083b3)) (q (ReplayFast.packedGroup 6 0x118c683808321f610645c788d1171221cc08e40558f7e0e2c40c80550b6222540b180830eda1064232820722ce2bd446582ec82c71efc40c80550b6222541908a1111aa21345c78845171201b442080ad170e2c9c1c58463110e1db43b5814915ea0fbc8698603035205f451d813105a21cac20c891d0ead05261a2821112da252c1228365083204764868a230eae0af408dc2c5123902b63df88191cde38e42d8805591a2233c02a40839a0e0d9202ac7bf0716206488e885f03ea275c02a842512fe11bc1b283231a11000604680830001008e4638b62803f1ecc3b6801f07de2bd401180830119008e00f83ef15ea0fc41f98b83142232bc16088cb16c602ac6d784bd000212d43048069157602b449880cd073e008c08e401f803e2bd486a82d31196027e5c18af5013e28445b180ab097a2354304817b02ed027e32d808d91962d8a00fc7b30eda233c5c78b3d07d22c9c2208b8305962d8c8388ad907ea0fdc1ee87b314220d1c1038349195e0b04131884317123b7404f88951aea16240908b51003e0194039819711d2252c4ce8257097e126c24e941d009a02343c78b0d04862aec33380dd0235027e838832503aa22344c289871476026c0b182570292027c0cc81a30e75098e448903b03a9095640c80a9069245ac47684ab0861051e0a388930f1616b406641eda41e1e343c581ef028203c469d8754839f23545c641479126224416a858d00d104361788ef8817b3c8413e90ce814b1aec88a85910c05011e5f48b5080632d4401b8aba800304341a282d3142220643df8f4516a2011c0528b0f006e073c59e83f300ca01a44e78931006200047378e391b36234446785b1209608ec42f4001808e0b4c044895703e2000405e8262814b0f740fd83a706be02a413140838c86196c324866117062dcc55d8083161e0e9c05240838f7e198455d865f16a20d8401b8b3d14220fcc3248b730cb62e0c32182d31032433c96e870b00d226cc0a38e6f010638e20a3c34505a628440f881ed29b213f473d40b787ba3d145a88601167a02dc57a82e7041a2aec56c83b500960bfc321865b17060784139814701ae3b946ff841904a90bfe1a4826391d2182205bcb3d05a63d145a8836114220d1401b8abb0cc202dc02388d502ed073e1b08385071e0e2c57a8abb167a00dc6808b50806720643df8b7311aa2c9c32482ff008e180401981cf1cde1824303876d1082433c25a802322d21b747f8403390321efc5b9864915b200cc1ee83ef15ea0e94474860929ce1db2019cad911aa2c9c3248601020a23b4467876d1706098c17d8af5072a00ca17fc6bd224a459a17dc8ef08a20e9469083751ce20b141188e9505e5040e0818f2085e72eb40038b8685bb2e140038ba4834b06946c842cd86e62a12128c1b704a10a96037923085470c044f84261864e394c01c828f240908be03488d31421089611286af0d5a2824034422594222d8c35d8068833f23943d9822516c61af435d8a11033e044c0af806919e60c844248895013626c42f08daf033723245c2415f8f060804066888f0b5a06fa089c42500aa11aa019cad916c61af435d80ab11aa2c9c4728f21219e0b741788391066e0984489803305e6057c3d9811300ed057e5b186bb0d7a239479090cf11aa2c9c05582f1066e0b741c88261122600cc1798605225e2b643b58b850336044e0af94af022608ba0cdcb630d7a1aec0cf8a11044a0bec42482a3059a34fc0cd82a4854728445b186bb0d7a0bec4248b8503f62b6403480731262268c0668971008a084c002860d0f1e066c18a888d0a5a2d4427a87e1009634ec15183ad0789066e234819b08e10bee679878d00e607bc27c42f394222104439887b10f2057c01c87b30f16065c44788910b5a074a130c0ab05e20cdc8678f2111ca1a84130884110e621ec43c815f058a00e43d981d719ce223a178d0cf1e42243c431826085cf1c945b142dd91d20d320e7c39d06460b9c1ce8323048e1f340e788e51b15091e1f99422839f1f341ce82470646317c0e7819b11d211c2123c81f048d073e17e8419073a0c8c3e6819f11a60bb4037808f012a026c4ca896b136a2354032882107e238e446888cf08e217840fa8439039e08ec16e42ed96c602ac2db8849109a16d4422815f04c6419c2078d1b0e162dca173c8e908d10b860348be285bf073c23842dd87423eb216dc1e1074e0ffc21d8493122a0b62168c38b069a45d46ff8edb00e6026481442cf90f60a3a157c2af10090b1e15f8edd1d9e104215dc09906cd0ae680d828e856b030c1ea42b196de2e640558658854b0a940e742af8aee00e2155c09513690a96047896a8507001c439879f0f3a140c27f829f060e0fe213dc451183909b60c2826c84d71e346798eba843702cc05d821a83d307a4327826a84f3474c2628f2884d74254991426980f226220f4c1e9000e4d4a0aac7e302a905a65c68b63170602ac32d90cf11aa05a2130c3b9219d077e48281df1001044e56c8419219e073418e8b8d088211542298451167a00e408988ff01c72b6486781cd063a2e3459e88870072044c48e872b161e0e2c867831d10f216ac3f78b8d15b20d9c1b280d7046248b45c387b304c232641b581fd16a2197c3418cd906ca2e1c11f8fd306ce28440df826900d2019410089ab01c6159425080ce84d3) (ReplayFast.packedGroup 6 0xd840b186dd05722dcc01181e9167a015457a806d171a0fbc0e78b2708a200341be825315b2231c6da8b8480db008c5c68b8314222d8c055808b22b602946c88c210c060c5c82480eb05aa250c0324055967a073c59384510046058c15c8b730dba2e0c4658b63015636446cf80d7052a2aea023c16305722dcc36e84471936035c4658d9116c500ce0db82a28047073c593817b00aa011ca13803300462aec3398126808f05ec019805500462aec3398b8d11a22e24023890d061e03dc31d404780da2bd40238b0f02062cf40988055039e2c9c0bd8b8d00022e141f7841908a611547bf80e2804701b457a8103167a008c8ad8b8c808f011c5c6406d971a01b4587813102062cf4000819a80db00cc02a8b8d008e23245f48b8500da2d42023c8d1171223545938047006601545c388cf171e45a4420830f1a520e6a036c1311e8a008a023c033026201543d987cb008e2e1a019cb8d00da008c5b9864902062cf409886010e56284400691271fa602ec587803315ea0e0405282e7240e02244dd40bba19e3c7c098806d001a040c59e802316e619247e991270c0201543958a1111aa2c9c8b4830f032e00cc57a80a505ce0b8490340338262008c0818b3d0066066a036c1310046040c59e8b8d00da2e14019c03300022c3a036c0d30262221c0818919171a106402a806d0f662e1c68d8f1e80db1d9c0118b7302062cf409880d3021a221c48c8b8d0c92015439588d501762c9c036842306360bf417c8b0f11264764448916922522e244728873222a2e1c907879102a2130476c85e0821b06840d240bb81a604c4443810312322e340118b3d16e61064324805514220434468912d1712232468d890d15ea2e1c42080a5062e308405d920f03ee07b2086cb8d0262034c4438103123223544778023167a2dcc0b486490c021cac50888e50d76043c066809b03b60a944b28edf0d7a074c11283f105bd034e20c8055120e433a011cb63004604c45878103167a2e3400080ac804704340698023063a2e145c38b8b0f66040c59e836100aa2e3440c88cf195e2e3c16088d5164e45a4420830f1cde495c0cb8d07019505de7b19256821b043485d8055171e058e5c688d5164e45a4439831c821b040c59e8b0f16c6231c5c28b8d000204345c5405583322e3c162817702c62e3446a802f964e345c18e400180aa00040178af4833f232c57a4199919e2e320bec3e704da0f6a0bbc17702f6114c0e6417ba1762e3a0bbc2c5219d05a60068b8c82c742ec5c782c510f60c720afc3ab0829055ea6883fa82ab0c440dc85cd0071052648a89090e960b8a098c0d31715040e5c68103219d041e15e82b7034e00e42b59043020d03f62d080fc81db10f407640f99dee2e3205ecb73017a2c3a069c10d171902f676f8aba815b231c5c2409f922608dc5de80f910fa00e2044c08912d50036056808d039a02b40cd809f001a2aec1cf838f017a2cf2006c0ad013e04c40068b0f0716034c59e8b5103c20ffca708f4517150036056809f02620dfc0ab800d167a00cc5c5815516a21f1417d83b6801b02b404f8131001a07841ff802716a253845c384bb278e2e2a098cad907420e741c68abb167a0b6c587409f815a0dfc04f8ad9073a2cf4465816881bb0ffc77c409f815a066c056837f013e1ea43e287ad16a22e1c0698b0f23c60b3463a40d387160e3c59e800d1575027e5c180dd16c602ac056837f013e0e2c1cf88d5161e2aec59380d310322e2c86784511fbe08b41bb86dd1b262dca069c65b020a1db41ee81fb01a5027e5c180dd16c6196c05580ad068a2cf409881050eda181c169809e826302b41bf881917160cec77c90cf07fe11044888490823b177c40c90691aea0bdc19240dd919602b61bf8af5072a0e5c1c28399167a2b645878abb015a03745c18ef91e422344867843b22fe39c402781c717be0ddc5c38e5b295a047413c8038823b45fc5b9843b16a21ee470c8cd5076e12ac5c4813724a6331c72d8039295a3ca48e940ad87322aec1c28b0f072a2cf41bf80ad22fe3bda06ec395167a0e1405ec0bd161d02b65b1831d16e60e6455d8385161e0e5c56c8395167a0dfc77c90cf087604dc6638e5b01ae00e46cb91d28107039c0a04055871628443df881900aa0004002823f22d61db46d1878f040a0d942128201133602b48b3819f1476020c300851b097d02b61f9846500d2162444a408390321efc44788411c722b6444a8d07005e2bd44678b8f08c6221c46a8b2701062c3c1c5836508ca232c0cf4083874a45a42288d2102362412017c819040e2fea000c7bf103201543b682c1195e0e2c50880831c722254190802f1476459c301846515ea0844000836712da2aec06e809a805f1efc40c876d195e0e2c05688e90226057c01782b2815b20648b3860307e607c2041c7bf103201543b682c122d632bc1c58a110b12020c8b390b10c060fcc0f88069185a1094066408390321efc02a916b0b121db4657838b11d2044c0af895312ee00bc57a826b033e22343008471048e1cd435f402f8f7e2064160838b005e434c0be815c80ab1efc508838b10320154679889120d20c6c3b6876b0106162457a83ef21a6180c08981a902fa04840984083910e1efc40c88d5164e2e1c02a889101060c6c67980ad0716118c3b68f21219e21cc0a440838716)))) (q (q (q (ReplayFast.packedGroup 6 0xf2402ed169161d016e0158045000a2cf40118b83001a180c405802f00622d4402a83ef069a433c4688ef9119e30a45b9805b0dba3e0481c87370c5233e40a8801480b7433c77c8c2916e611540cb88d11e42233c0068005167a008c8b48d1b12122c3c5c3891d07921ee4443806f06b22fc202ac0231706433c77c85ab0ba600e439b8c290dce2dca022c005167a0fbc0068023170600ac1a5860305aa433c79088d5119e2844420887310c60c3c5c38b8b032e20643d9881f205606fc3c6860d14ee026c047896d00ca264c1098d2d047610e2018c005167a0fbc0068023170600ac1a5860305aa202c1a690cf1df2284401780310832114422a92071a5a11a476d8b0f1522070c14b8e2d057616ac306812301363dba018c005167a008c301880b005e433c790803116e60a3c0a940319e42001459e80231706003401586030a320fbc1a582d5069a00c486740338e6e18a42d682028063054c48286dd123a1cdc31488870b1a445a017cf2122163be2015d0cf1e423be40118b830cb6198c33381e916c62d4455d914501e5009e3c180231706198c28c86dd051e08745b9401580462e0c0028b3d072a202c5c483ef039e2c9c5c78a11170e011c43980d100562c3c2ae8d5505a2044c16a8419084601e40348153120a03344ea86dd051e24742e98b73110e139c42d85b8800b2e347908b8d000a2e1c00a88d5164e433c00bc4411a3500565c68f21000a2e1c00b90bb171a008c00a8b8f0e3e07a446a8b2716e6011c0dc81b300fa1b74a1f887318c648f200bd0cf170a2e3400b8af5004e083446a8b27000a2e1c13b90d51715009e00b8af5171a008c01788d5164e2e1400a81970dba00340028b871706284456c8027161e42ec5c7871f04ee2dcc0f48b8b14b220640a18bfb0ed6081c2c78d4d022900be5c68005170e01dc46a8b2704ee433a00ad0cf171a23540028b87002a0a3c43f8449005d00560118b8d001a00145c3801715ea118c5c18a110e42093c16b80d9008e17242e288d5164e09dc2208b8b002a2e1403b803114b220641338143063a01745338b510b0209a408e40158b922e340028b87247a005478f4031800a2e1c13b8b8b15b21f342208047171a005c57a8b8500aa487c12e846d171100160028b8c803f07540a340059dee433c0028b8b0dae0c72002c023002e2bd42318b830f66007c5b180ab0cb6358400285dd1f4e1cdc39f8849109606746428128800b008c5c1801715ea1ecc00f8b630066003405588d11712196c6b083c10f062844002807915b2260c01883dd119e2e3c22086090c0e3b741a48061055a4b9c10d849d037e357c03140319422008c5c187b30066196c0068d6100d230843c1805b020a0d2c01881f7093a06fa019c3f510420412002c01715ea00340118b83003e2d8c4688b8905962e1486784410156196c3038609190a099c6b087b30f06118c5088073126625c402280050436084c24d849d069606fc1ee83d507a6210476e8107009a3474400400580e626740348005189613040ea90e70f2606246ba40319092062200fc03111ce02b4011801e8063005c57a87b3001a008c0188267006618042318b8314220d341a580a511da1adc07285df0e661cb45a888c7170a03fc71b825500e619b44ce8a6d16e500ce0118b83014a050a018cf21016e08c41e08ad900622c3c00b8af5001a008c3d988870f062e0c508806d00c640cc019808b23022aec6138135014b231c0a740338876008c4678b8f014a0df401989f0816f0f0456c80310f6630245c4806d0f1a018e587843b0f06008c4208847171e45a44828063014a29c438e82bd02f90296027825f19d6398c1d5822880c710ec4829169198e0df4240825f0112093a018c00d08c608ec1b283690342018c50240178062005c5c5401f803e38da00bc017170e2e3405d8b0f08c623245c2808d00462e0c40c8a43016e0412018d0cf014a2e2436b81cc802f02945c480171716218486792771222092c8dc8a90802f433c01188cb01562d8c5c6800d01762c3c0528b891706005c01882311baa346c36e80bd1b7200dc5a84031817600c45c688cb16c6008c5c18017025a02a45b980a5171221cc06e846d0f3e138483390c305321b7406b80370762346c6f8867f238e11fc65940178046232c0558b63014a2e245c6800d01762c3c5c1801716a236e436e8d1b089637542248231054200e205dc271039900c60118b830cc6199c01840a58fde0c72045c02317062e2c21d9181234609c4638837d15760dfc57a8ad901ae199c0e081190722231c5c2841b1719022684b9169057a0a3a036d0cf011201b45c38b8d001a10640e6845108822c3c59e934106ca2b64118823503f6085c12d4089918e2e140368b870f5a2e3404490cf121a2104431878d171608c452181fb046a3be2044c0f9002b3b74a1f81b3030a0052036d0cf01f221cc00c8023183a314415f844125a200d44018cbf26ba229c48e4055983a0c72023c023171a01b405581cf164e015413b8b8b008e2bd42288fe315b2106c056406d839e2c9c22880551fc62b6413b8b8b0f9a011c57a802302c60ae45c6824f16e61b745c1809311a2374c0de8b8916a221cc0368abb1b2a2d8c4638b85041a3ac2036cfe30756396c16c815f234e0f742e28a8911d901560b186dd05722dcc01181e91b1e) (ReplayFast.packedGroup 6 0x415a023c2b707b20bac4034033800e4cdc2bc8c8f0d3a00cc02f804729b5017e99f91651732196c5b740478b9a0adc9b682eb07ae43a41888012808b001c99b81610d26011404b805d008e29ac6c04047800e4cdc022809700ba2e8c349816705864bbc023801310ee1dc45d5880b0b4e20fc02dc76b095603ba023c007266e011404b805d02ce0b0c9778ba30d2605842e5805a808b1a4c003933702ce05845dc82bf18a2201c16185a7008600745da806b232e2e8c174945f046201c46bd8e73175500fe0198007266e00fc04b869318a100fe003933700661a8401f806703261b240c886cd2596465c1458b9900be011c01c80911692329ca5692a128ad00fe0039337007e0afc1fe403f80661a8400a8b49007e15dc653869f16fe1b743818b991b3e2b1c0228d8f01f501160518054807f001c99b8039057a287c9654033800e4cdc2bc803302c2059c01f8007266e00cc02e8691008a15e435092ef00c24cfc3628b6f0c0e12ac0a580ef0f2a2eaa030c007176a2dfc5cc92a11ba618a45ae84e114aa13146a04033808a2dfc2bc8007266e323c36e803303720f5410a8bf68067323c00c8007266e0184a6d8a61267e00cc06c406185ae4cfc9b78053056e0bac18883d6808b15e400c8007266e011400a8c8f0e2e0dc415e82910ee22024021802307ad01162bc8007266e05840b3805d007e011202ec16702c215e4004930f0ee201ac2b38038808b2ed40038579266e2ee45d192ef008a016e52a84ab0b461dac035880b26d90116270850b147e2eaa00ac007266e011402d8015008d016e937869d01da05fa023cb6f01ae001c99b804701da15dc653869f1b2e2dfa023c007266e035c1ed94ef057a166434f86dd06e236445bf4045800e4cdc0238015008a02a4350860916dd011607d8007266e011c01980ed191e01141ed82bd06e101160238b7f000e4cdc07d8c8f006603b41ea8215008900ce647800700661c0c4f5801d22a101565b7889716fd011e00393370d3a15c42bc80fb079a02a41ee91a91fd22d244fb8b00808b1b74099862880672ee4946886517724a348679337010200cc2bb869f0e062e645bf926f14c22dbc68a8b6f219e2ee4946926f04ea064404085770d3e1a8499b803316fe03ec09d8f2880670dc489c4031857a113405a4027910e2b1c5a4839f16fe195c5148007000200c45cc822b0776367c35486a5022e18ac7338e1b0e7a036c2708033175633ec27880270bc634fc4d8809b019e08f4153403390d20e4a018c00702160732017c087061d00960ff80cc800b50fc76e81850009008e187916c802b1b2c8b291a929f900360c98416800b4a541634001971a00045c38ef9219e3c8400680231706001459e8a11005e00544208863061e2e2c48e84550f66241c36e82cf12e62dcc0f483dd11da33cc8158032802b00bc0008b871df2005457a90cf1e4200340118b83000a2cf40128197185211545b981e902a6241436e8973123a367c7f488871576160467c86290e6e0ef42798b0f0bc60f24155402f802a2bd401188cb015500960008b87219e3be400680231706001459e8a11004a2e2c48e83df120a240c5b981e90832114436e904901261cdc7e98b0f03920f240904025802a2bd4012808c804f01a48804025910e00045c3801515ea433c77c800d00462e0c0028b3d0cb6182401780390b56009c5b988c920922e1481690b11eb2009401083c90dba0172017cef9219e3c84015c2bd08a6288a012c09b136203340028b3d00462e0c32d902d21623d6401281c9045d009e006801515ea433c7908ef90e3a45a48e98b0f08320d9c06b88c90c822e14280902d16a100068678047161e001459e80231706009c5b1865b015618240548f2110e63be400a8af511922e148a2902d00022d445c5817304921f5c7968c7b15220a0c27084ff049a04ac0618226804f067c00ad0cf1e423be400680231706001459e8a1107de00ac1a680150d661ae435b80270b5600c402a8047161e0b4420c81530dba00bc0398955008a30a45b98ff11b1a02fa02ac023002a02ac5c380550f5a02b202acb870062009c2d5802b219e3c8477c8c6516e630a4022d145007100c6013801511ca008c5c190cf1e4221044398863170e2e2c3d98db6804f0054472802317061adc35c8005167a433c7908a11004e21044398863061e2e1c5c581970f66074c44840279e4200340028b3d00560fbc8678ef9004e00c40228471240e106417a809b02260684587862b22d22dcc8a28a70808b28440118b83002a1adc35c8027005e01cc4aa80310d66001459e83ef001a00ac1a690cf1df2070c0e5809b017e0bbc1378ff101322dcc1b4828f00b900be011801501560034017403180462e0c00a86b70d7202ac0068a1100ca00be52c80ac804f008c5c180150d6e1ae40068005167a0fbc1a590cf1df2284436e872f22d211c49038d3f161e0a5c212820a802b00340118b83000a2cf401583ef0696433c4688f211df2233c508860310160b54022802f00622d4402a805b1522005436e9169161e044c0138b871a36034420c85c31c5a08c423640278f720f24047806f1382275437f8bf110ba207c0f34015805601140028b3d00462e0c0068603101600bc0188b5100aa0fbc1a582d5069a433c4688ef9119e28447c090390406374c0a28015004e)) (q (ReplayFast.packedGroup 6 0xcdc5d18007039a433c85d87ef0832114c22a844100722d242d5838b17f602840f7876b223a0d9c06b801d16fe03a4009806f03ea25f47378244803b000446981cd219e0f7c48e8c9906d6052c0fe4013a6822b941c5836701ae2fec4c0911d0ed602845148c2f02ea03a40058ac7093612d4259809b16ba2dbc0ae896d01463aec0f583ed21bd002e8b584af03b10026417882d128e000c00088d31016001c0e690cf00120d84228916917fa09fc4828c1b114e002c009803114e2009c1d68377002b035c00a4013a8b23fa466190970112060c15e807504be0e9c114400b8006433c0e6916906c200044698e1f02224f9ca2c8e3d1fd225ca004c82f105a000c00088d3039a433c58d8009021609dc60d8b490716002c5728f951d1a138c7cf84e10462000c00088d3219e0d9470d841916fe488c68d400b8006000446990cf1746202c13387c728b2232c0fe876b02961f5c1414009800600044698b1b110e2e8c85d87ef17560024005838d0476397492b85b505fa21744ea8369034201ba005c0030002234c4a38887039a433c85d87ef15ca002c5a48423084a004c72e92570b6a217404a89d68027000c0e690cf0832042c60d800111a608c41b18013002b2dfc0f48e028013000c00088d317561eb458d894702e2202c0038a29039a433c9a08ae50012002c5a4838b0142090411f876d0ed60d9c4c080d7002a114c22a80390b5600745bf80e901ce009200ec1711452483403d804d01f607cc0648b6e802b000c0e690cf0216003c009c261121a22bc1a7828e801f00044698b7f077607a46a68a2916fe07a46328058801724442208403067605241194009800600044698b1b039a433c11886d701422d22003c0030002234c0e690cf04f631445698c1d1636166c20c844116920e2c003828b07ba3fa4580800b13d1001e001800111a60734867827b163630742208b490716314400c82bf053e170c20c803515a6001c0f18010800f16ec00190cf039a11040d88187030200044698b49071610644058ba325f6001c00488a7007a2eac3d6876d00170d940fd8231046900262d580030002234c51490cf064e37c41dd81e916fe2eac8b58d4d02e9001e48787608007001c99b801502ce004c04b82bf000620245118ad3183e15dc076917908bd000e0039337002a004c04b82bf00061a4c00788068007001c99b801502ce0b0c19b801d0d12004c04b88cf00060084005940b007200b479b400382ce05840018008803b005400393370026025c0b38161008a008c004c0090039008e00a8045000e4cdc0b382c3066e004c04b81610d12008400e880b0ff21a5c8f885cd0356457c1f5401da48637e4035803917b63cda007c01d000e4cdc00a8167058621040098097008a010c71888cf1dba0ba4007802304b208d2009c007266e00540b381610d1215e402e802100262ee4053803b0d2e00fc42082c3066e002c029881900661dac17984ab10ee328201fd4db248d00ee00380130d124cdc00a805d0042029c2bc81610d223c244a3800b26de0af4a218809175a2104019c80b0af2016c035878b0b4a2fd2009c689000e4cdc00a805d004215e400c816702c2233c022828d1e12202c4a3833725de1dac25584a91e5213840098a3f057a510c5d540219746233c16e40158042001c00a8033119e15e434e8c8f0dba4cdc1ed83d528260af410a80df06e212a46318b808043001c00a8033119e15e434e86a1191e4cdc0aa81b91012298415e80df16e2004c1b68606802b001c99b8047002a4b2c1ea83d905160adc1e6933f22ca00ec01c8ca7177e00fc467800f004100ee0dc81b50d3e457407d4021800e4cdc00a83d9056e0a2c1e6933f1836459435083d52596233c001800b16e22d2c5d288870cb6181c25d84bd0c1242c405480fb036a00e42d585772642008200ac047000e4cdc00a88cf00be00ec0039337008e0054467805f07ba2c0c02a81dd00c6064c111808500c901560039337008e0054467805f1d9e0154146926f00c20a4401c81b9036e056a030d26f051a001c4678b031696088c030806b031e03ec06b81b700720af495a83da80c30adc175880280ab001c00a88cf16064cdc023805f00aa0f74006804300c20adc84f80a9100a106407d857701ae497c01c82911bfe088a02fc007001d01560038015119e0154007940e80ab001c023933707fe00ee7f484070ae207741428220802b011c0039337002a2d2402a839f072a0e2c5638b011636018c01d83e280ab001c00a8047266e01542028fe9080e15c487181dd04422dbc350805f0d3e00fc30481b702d900560238007266e10048d4857118a2088402f801480ab011c003933700aa0a44031803b01f6063c09292950796113c157403b800e4cdc0238063052252b401d80c1158e00e45bf926f0cae00fa031cc51287e15dc8bc405596922c041ee8047000e0e2458d805500c607740c9950500cb001c99b943f25aa1ed2031d17d01f501567808b00808f001c99b80470ae215dc3ff87f907b60f6492a841901da0f0c0aa83dd1fd200e42278bc70d32064c006835b00aa03ec0548061119e0d345804061800e4c6202ac007266e517c02a823106f501565e388cf04462c0c60a834a808f1a7c0039337008e173419e82210d424cfc8b2815507b60af41b881e9013a03ec0548055119e) (ReplayFast.packedGroup 6 0x5c1e78013003a00540db802502a612a464e91a909922332012c0030002234c867800710e62eac4208863039a0c3c0048a0515ca21ec00c836104ca1d9c5de834100463fa4028816b05360a7409794028047000c00088d3219e001c1878bbd10e62eac4209257047e2814767834509521604001800111a6433c00388731756218c19b87b3061e28a425582150b3a1324261825103fa2d7432193d90431005624d8003219e0734003830f08aa21ec8e280210376062c00a4021800600044698b7f219e001c4398bab061e210451486dd0e2207a4314925709e60164315401d8006000446990cf000e21cc5d581cd061e115458d800f0006433c00088d316360f7400388731756218c19b87b3061e065c43c88411452238485d81b701ea04044608ac716fe195c92b82311cc631945a4902b013601bc152897d08d63dfc12181c501aa341a009c0030002234c867800710e62eac43183370f660734420837f00262c6c6948cea802f000c8678007039a0c3c22a887b07aa06bc0ac91c5002b002c035400f908205da005c0030002234c867800710e62eac0059441098612a2005c0030002234c867800710e62eac43183370f66210454540098006433c00381cd061e11543ff83d30ade001c3ff80190ece000c00088d3219e21cc5d58863066e1ecc187819710f621040e683dd23523fa45a48341160245641ca925704620d2c3068a8b20564df4106925f238a2dfca2084f302d60d840654007801e000c86781cd0012005440182bd051e0b1440085c501b20adc2b7806b094e0004469800b1746077c0038bab0f3a25cc1ee84031fd22d2448e8b01072a1f649be834a800f003c0048003219e073400a8803057a0a3c16281df0dba00044698b7f1836386c40085c501b2115415b856f00d6027424d801700162e8c0038a290f061934a20801d16363b7c0128ac715ca06b44b9818f1fd207ac466401d995a0df40c6891d004e097a00ac0091002000c86781cd0012003c00b800111a6308c1478b7f058a07a460d86dd00162e8c0038a290b8a281c2bd80d9013a03f422a81ad12e6008470d84e100462eac00a93970c9a13c458d8edf158e0094572804b0aa6155433d87e303fa02ac19b801d08c60422012c38d02dd008e0008e1b09c2308c3ce846d00462c6c656837706aa3b3a011c3611dbe097456382870fb60a245ae813d01460ac2010c905219d005e0018009000e07344018107100100561bb837d04be0a4c8898281117e2472009c38b070a2d2464e8b00801f000c007890d219d003e00180091002073440182bd219e115401c856b0aea055c00088d322d22c6c2208b490716170c20c8007020e047c5bf8367185e035c00a8ac680170024001800111a60734867880310020af40058b49001e45a458d801318522434464803908322c042e1917d0c81004e001800111a6002c5a490cf039a003c8b48b1b0716002440180071002041c15e80130832115401c85750ad6055c464836725ea035c00ac0b101f5004e00190cf121a003e00190cf039a002440182bd051e0b1440085c501b21154503800111a6002c003810707aa0f74172800111a62d248678395069607ec3c0801d0fba031a005c003039a002440182bd219e003c147800a801f000c86781cd08822432005c0030002234c0e690cf0012200c0038801020e327458082bd00162c6c1c282c50b8a036404e897307ba46a42b7816d0699002e220836122d2431c13e8cad14e205e2004c0070006000446981cd219e002468e88311056004419b800b0806027c00b8c1b0dba003c15c949d212e013c4b9804d020e03648d385c916ba3dac009400f8006433c00088d3001200440e6800b002e027c60d8007228a003a009c0ab1ba5003e147923d03ca2dfa005c003219e00044698009002220ac00381cd0016003c1ef8c29123a1c2ca1391df2479003e001800111a62dfc86781cd001220ac008800b1a3a2d2402b8171000e00ac00088d316362d248678337039a007491e841908aa13840508367185e00e470d823101d216ac916813915c9002e22880128013202c00181cd219e0024005845122d2003c009cd170039003e00190cf039a0004469827d04e2306ca2c813705260a3c00a400b80060004469800925de0cdc5d1880b039a433c58d80130046009401680390042002c1c28b01193a06cc486400b8ed6000c00088d317f6065c5bf8a29039a433c0058bab013e005c60d83bb03d206cc70d8e031a9a163c0878c9d01ce2c040148207041e107c81381148017118c00088d316fe28a447090bb195e0b040478993086e0d941b38c2f2682002c06b800f158e2b941398b5c804300b4001800111a60082016c003039a451486740258026000c0e690cf1852345c01c402390160024001800111a62c6c00990cf0102008c147890c8047202c00480030002234c9778ba30ed6202c00480030002234c19b8ba317f602044058009000600044698b1b0026433c011802512260b8a012c463000600044698b7f010201fc58d92ef066e2e8c0038a29039a433c60d83bb03d2401c70d82c91c06163c56384e1004a2eac00b879d0472099c3ed8b5d027e409c072402596fe2c6c51480e12882020c01b82071601008e001800111a60204010c80b00122c6c00990cf003b241408d890c8027000c00088d325de))) (q (q (ReplayFast.packedGroup 5 0x140fe8bbd0902306c0558cc70cb6181c58d878b093a30843c680b900810026001800111a6433c003887317560734187845500121fec1e9925f07b60f740078b1b005a002c01580c28017000c0e690cf000e0c3c22a80090ff60f4c92f88630ece4bec175806b0ff200a443d91c50015002600181cd219e001c187845500123b7415a80090006433c0038029039a0c3c22a83d3056e1ffc00b40098006433c003886310e61d9c01480090fce099c00088d317560cdc0e6830f032e210451488e121760f74009801d002a035c013849b24ae08fc1208367001a118c8d483ff086e1604580898f003e03c2006c0030002234c867800710e6218c00981cd061e11540148027036e497c3ff82b7035e00741ee87670fca21ec0108fe916020034092834d02a600c401383610006433c003886310e61d9c3f2830f0002234c02480250cfa02cc1288b6f0a86188a010c0270006433c003830f036e007401481cd08aa008c0a9401f8f66495c1a689e9048202bc107801e802b00a40048013003a0f74001800111a6433c00388731756218c19b87b3039a0c3c22a8841002a46a41ff8b0113d2495c0fd8231046a2a2c0108907090e00bc1e78e8701850056009801d0006433c003886310e61d9c3f28519005200044698bab066e1ecc0e6830f08aa065c4208a2924ae1e2c010815300661cac1a28fe90b02005431c8b7e802b090411f8015010613cc27880950136267c4da896d0bc2223c9fd80d5041205345e784be8043000c00088d3219e001c4398bab059e2dfc278802080670f74001800111a6433c00388731756218c19b87b300262c041a681cd061e115400e884124ae09043b387e70fca00a40cb8a2902a600cc10f864116fd00ce054908101662b1c5b781d703d500c633883828027000c867800710c621cc3b387e7039a0c3c22a800111a600b458d9113035e004a014c0030002234c867800710e62eac43183370f6621042708a8a8013000c86781cd000e0c3c22a800900523b7415a40298012009c00181cd0002234c867800710e62eac18784550052003c58d802d87160e145a483ff160100a61ee8009000607348678007061e007401480c3079e00ae00190cf000e0004469887317562104502925715ca08c40fc81fb042e0d2c5804029804e000c0e690cf000e0c3c22a943f00f600941678640804b000c00088d3219e001c4398bab10c60cdc3d9830f032e21045148024804f000c0e6800111a6433c00388731756218c19b87b3061e11540cb88411452497c0d782bf07aa004c03d8e77003a00965bf801581c2087a004c7670006433c00381cd061e1154004880726da) (ReplayFast.packedGroup 4 0x7ec3f0816a802700140018007219e0c3c00088d30ade3b3c2548bbd09c213f45bf932302c9002e001800111a60034580800f039a001400390cf10e62eac43183370f662104009800b2351004e001800111a62c041ee90cf000e21ec002801910e6099458d8bab10c60cdc3d9830f10820d0450289e90f162b940fd84e12882500c07b91c4801f0014001800111a6433c0038873039a0c3c0048ba300222eac43183370f6621e442084ab140e131c26684cb042a4db45ae81fd00d617e400d818b158e38543c580ab28821c44339875c801b0014001800111a6073400390cf00122e8c4398bab10c60cdc3d988411fd2132c005c56f1bb50016001800111a6433c0038873039a0c3c22a8009174621ec002943f07aa002c0078b1b001a0b3c48381bb119203ec2438124801f427c1ea837d06ee097c1d283a9082e0494062400d800600044698b7f039a433c003830f08aa0014a1f807b10e62eac43183370f66065c4208a290f1a1e2c6d182410281002e00181cd219e001c1878455000a0f541ee943f0002234c0048ba31c562b1c46488c7160244bc0fe4005800607348678007061e06cc0d780c30006433c00381cd061e11544838003219e0734003830f08aa3b7400088d300122e8c4398bab10c60cdc3d98197108228a446488c71602)) (q (ReplayFast.packedGroup 3 0x3d48d483be801f444c3f080d702020aa2006c3dd0006000446990cf000e21cc5d58863066e1ecc42081fb1a52000c00088d3219e07340048ba3001623245808ceb06fe0d2a005c0030002234c0048ba31192002c001800111a60014867800710e6073418780091746004443c8b01001a12ac50384c7099a132c9b68b5d03fa01ac00d865f02b22b1c0e886070c161a840548194801b002c001800111a60014867800710e6073418784551756218c19b87b310820f4c3ff8dda8017000c0e6800111a62c6c1ee90cf000e21ec002801910e609940048ba31756218c420800d1602003c005801323520d0450289e915ca) (q (ReplayFast.packedGroup 2 0x433c0e688d3000e2104187887310c611545d583370f66002c51b80030002234c86781cd000e0c3c439845500122e8c002800b1756035c0d7810107aa2dfc0068e0d098e2d72006c0030002234c86781cd000e0c3c439845500122e8c00880050016232400c8bab10c600343c0800f0a3e1fac1be8ceb0026) (ReplayFast.packedGroup 0 0x18f80030002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h61 h64 h122 h125 h126 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2747 u113 113) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3913,Z849,Z849⟩,Z1509,Z2117⟩,⟨⟨(R u71 Z313 71),Z2855,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z982,Z3990,Z982,Z982⟩,Z1626,(R Z2272 u124 124)⟩,⟨⟨Z519,Z3257,Z519,Z519⟩,⟨(R u71 Z1142 71),(R Z4061 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2409⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1376,Z4131,Z1376,Z1376⟩,Z1905,(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2768,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3929,Z882,Z882⟩,Z1538,(R u122 Z2163 122)⟩,⟨⟨(R u65 Z396 65),Z2893,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z4006,Z1002,Z1002⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2329⟩,⟨⟨Z554,Z3318,Z554,Z554⟩,⟨Z1178,Z4078,Z1178,Z1178⟩,Z1804,Z2429⟩,⟨⟨(R u7 Z703 7),Z3642,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1395 60),Z4149,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u70 Z1947 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨Z916,Z3951,Z916,Z916⟩,Z1564,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z448,Z2909,Z448,Z448⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2353⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨Z1213,Z4095,Z1213,Z1213⟩,Z1836,Z2462⟩,⟨⟨Z746,Z3754,Z746,Z746⟩,Z1428,(R u71 Z1994 71),Z2659⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2833,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z3970,Z948,Z948⟩,Z1586,(R u60 Z2239 60)⟩,⟨⟨Z484,(R u61 (R u57 Z3124 57) 61),Z484,Z484⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2384⟩,⟨⟨Z616,Z3443,Z616,Z616⟩,⟨Z1322,Z4113,Z1322,Z1322⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z784,Z3896,Z784,Z784⟩,Z1483,Z2033,Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2752 u113 113) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3917,Z856,Z856⟩,Z1518,(R (R (R Z2140 u41 41) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2862,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z987,Z3994,Z987,Z987⟩,Z1631,Z2276⟩,⟨⟨Z525,(R Z3261 u125 125),Z525,Z525⟩,⟨(R u71 Z1150 71),Z4065,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2413⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1381,Z4135,Z1381,Z1381⟩,(R u6 Z1918 6),Z2613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2777,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,(R Z3935 u126 126),Z894,Z894⟩,Z1543,(R (R (R Z2191 u41 41) u59 59) u171 171)⟩,⟨⟨Z421,Z2897,Z421,Z421⟩,⟨Z1011,Z4013,Z1011,Z1011⟩,(R (R Z1687 u105 105) u113 113),Z2333⟩,⟨⟨Z558,Z3323,Z558,Z558⟩,⟨Z1190,Z4082,Z1190,Z1190⟩,(R Z1823 u164 164),Z2433⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z4154,Z1406,Z1406⟩,Z1952,Z2647⟩⟩,⟨⟨⟨Z164,Z2812,Z164,Z164⟩,⟨Z925,Z3957,Z925,Z925⟩,Z1569,(R u60 Z2226 60)⟩,⟨⟨Z454,(R u122 (R u121 Z2981 121) 122),Z454,Z454⟩,⟨(R u6 Z1060 6),Z4031,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2359⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨Z1286,(R Z4100 u126 126),Z1286,Z1286⟩,Z1841,Z2469⟩,⟨⟨Z755,Z3811,Z755,Z755⟩,(R (R Z1449 u25 25) u157 157),(R u71 Z2002 71),Z2663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2837,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3977,Z952,Z952⟩,(R (R Z1609 u64 64) u160 160),(R u60 Z2243 60)⟩,⟨⟨Z493,(R u61 Z3168 61),Z493,Z493⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2388⟩,⟨⟨Z625,Z3471,Z625,Z625⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4117,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1880,Z2560⟩,⟨⟨Z790,Z3901,Z790,Z790⟩,Z1488,Z2042,(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3921,Z866,Z866⟩,(R Z1530 u126 126),Z2154⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z993,Z3998,Z993,Z993⟩,Z1635,Z2306⟩,⟨⟨Z529,Z3299,Z529,Z529⟩,⟨(R u71 Z1156 71),Z4069,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2418⟩,⟨⟨(R u70 Z677 70),Z3609,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4140,Z1386,Z1386⟩,(R u6 Z1924 6),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2785,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3940,Z898,Z898⟩,Z1547,Z2203⟩,⟨⟨Z428,Z2901,Z428,Z428⟩,⟨Z1034,Z4017,Z1034,Z1034⟩,Z1698,Z2340⟩,⟨⟨Z562,Z3352,Z562,Z562⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1828,Z2444⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,(R Z4160 u126 126),Z1413,Z1413⟩,(R u7 Z1968 7),Z2651⟩⟩,⟨⟨⟨Z190,Z2817,Z190,Z190⟩,⟨Z931,Z3961,Z931,Z931⟩,Z1573,Z2230⟩,⟨⟨Z468,(R u61 (R u57 Z3110 57) 61),Z468,Z468⟩,⟨(R u6 Z1073 6),Z4035,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2368⟩,⟨⟨(R Z601 u5 5),Z3412,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4104,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,Z1846,Z2475⟩,⟨⟨Z766,Z3820,Z766,Z766⟩,Z1468,Z2011,Z2674⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2841,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z963,Z3982,Z963,Z963⟩,(R (R Z1613 u64 64) u160 160),Z2254⟩,⟨⟨Z503,(R u61 Z3225 61),Z503,Z503⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2393⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,⟨Z1356,Z4122,Z1356,Z1356⟩,Z1886,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3905,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1496,Z2049,(R u61 Z2702 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2764,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3925,Z875,Z875⟩,Z1534,(R u122 Z2159 122)⟩,⟨⟨(R u1 Z370 1),Z2888,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z4002,Z998,Z998⟩,Z1639,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z550 u140 140),(R (R Z3312 u124 124) u126 126),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1170,Z4073,Z1170,Z1170⟩,Z1799,Z2422⟩,⟨⟨(R u7 Z691 7),Z3632,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u60 Z1391 60),(R Z4145 u126 126),(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u70 Z1940 70),Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2800 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3946,Z905,Z905⟩,Z1560,(R Z2218 u105 105)⟩,⟨⟨Z437,Z2905,Z437,Z437⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,Z1705,Z2345⟩,⟨⟨Z566,Z3372,Z566,Z566⟩,⟨Z1204,Z4091,Z1204,Z1204⟩,Z1832,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3746,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1424 u124 124),(R Z4167 u126 126),(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R Z1979 u167 167),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2824,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3966,Z939,Z939⟩,Z1579,Z2234⟩,⟨⟨Z477,(R u61 (R u57 Z3117 57) 61),Z477,Z477⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,(R Z2380 u126 126)⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨(R u122 Z1313 122),Z4108,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1850,Z2480⟩,⟨⟨Z775,Z3854,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),Z2022,Z2680⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2846,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z977 u148 148),Z3986,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,Z2262⟩,⟨⟨Z510,(R (R (R Z3236 u59 59) u64 64) u191 191),Z510,Z510⟩,⟨(R u7 Z1127 7),Z4056,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,Z2401⟩,⟨⟨(R u6 Z648 6),Z3500,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4126,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1895,(R u122 Z2582 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3909,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,Z2060,Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2748 u113 113) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3914,Z850,Z850⟩,Z1510,Z2132⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2856,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z983,Z3991,Z983,Z983⟩,Z1627,(R Z2273 u124 124)⟩,⟨⟨Z521,(R (R Z3258 u123 123) u125 125),Z521,Z521⟩,⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2410⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,Z4132,Z1378,Z1378⟩,(R u6 Z1909 6),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2770,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3930,Z884,Z884⟩,Z1539,(R Z2165 u105 105)⟩,⟨⟨(R u65 Z399 65),Z2894,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z4008,Z1003,Z1003⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨Z555,Z3319,Z555,Z555⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,Z1812,Z2430⟩,⟨⟨(R u7 Z704 7),Z3644,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,(R Z4151 u126 126),Z1402,Z1402⟩,(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z161,Z2807,Z161,Z161⟩,⟨Z919,Z3952,Z919,Z919⟩,Z1565,Z2223⟩,⟨⟨Z450,Z2910,Z450,Z450⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2354⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨Z1214,Z4096,Z1214,Z1214⟩,Z1837,Z2464⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,(R u61 Z1432 61),(R u71 Z1997 71),Z2660⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2834,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z949,Z3972,Z949,Z949⟩,Z1587,(R u60 Z2240 60)⟩,⟨⟨Z486,(R u61 Z3129 61),Z486,Z486⟩,⟨(R u70 Z1097 70),Z4044,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2385⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨Z1339,Z4114,Z1339,Z1339⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨Z786,Z3897,Z786,Z786⟩,Z1485,Z2034,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3918,Z858,Z858⟩,Z1519,(R (R (R Z2141 u41 41) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2863,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z989,Z3995,Z989,Z989⟩,Z1632,(R u61 Z2279 61)⟩,⟨⟨Z526,(R Z3262 u123 123),Z526,Z526⟩,⟨(R u71 Z1152 71),Z4066,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2414⟩,⟨⟨(R u70 Z673 70),Z3551,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u60 Z1382 60),Z4136,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1920 6),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,(R Z3936 u126 126),Z895,Z895⟩,Z1544,(R (R (R Z2193 u41 41) u59 59) u171 171)⟩,⟨⟨Z424,Z2898,Z424,Z424⟩,⟨(R Z1025 u5 5),Z4014,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2334⟩,⟨⟨Z559,Z3327,Z559,Z559⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,(R Z1824 u164 164),Z2435⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,(R Z4156 u126 126),Z1407,Z1407⟩,Z1958,Z2648⟩⟩,⟨⟨⟨Z187,Z2813,Z187,Z187⟩,⟨Z926,Z3958,Z926,Z926⟩,Z1570,Z2227⟩,⟨⟨Z459,(R u122 (R u121 Z2982 121) 122),Z459,Z459⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2360⟩,⟨⟨Z586,Z3386,Z586,Z586⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4101,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1842,Z2470⟩,⟨⟨Z758,Z3816,Z758,Z758⟩,Z1456,(R u71 Z2003 71),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2838,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z954,Z3978,Z954,Z954⟩,(R (R Z1610 u64 64) u160 160),Z2250⟩,⟨⟨Z495,Z3178,Z495,Z495⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2389⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4118,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1881,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z791,Z3902,Z791,Z791⟩,Z1492,Z2043,(R Z2698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3922,Z868,Z868⟩,(R Z1531 u126 126),(R u122 Z2155 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z995,Z3999,Z995,Z995⟩,Z1636,Z2311⟩,⟨⟨Z532,Z3300,Z532,Z532⟩,⟨Z1158,Z4070,Z1158,Z1158⟩,Z1796,Z2419⟩,⟨⟨(R u70 Z679 70),Z3610,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z4141,Z1387,Z1387⟩,(R u6 Z1925 6),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3941,Z900,Z900⟩,Z1552,Z2205⟩,⟨⟨Z431,Z2902,Z431,Z431⟩,⟨Z1035,Z4018,Z1035,Z1035⟩,Z1699,Z2341⟩,⟨⟨Z563,Z3353,Z563,Z563⟩,⟨Z1198,(R Z4088 u126 126),Z1198,Z1198⟩,Z1829,Z2446⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4161,Z1415,Z1415⟩,(R u7 Z1976 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2818,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z3962,Z933,Z933⟩,Z1575,(R u60 Z2231 60)⟩,⟨⟨Z469,(R u61 (R u57 Z3111 57) 61),Z469,Z469⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,(R Z2376 u126 126)⟩,⟨⟨(R Z602 u5 5),Z3413,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4105,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1847,Z2476⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,(R (R Z1476 u89 89) u125 125),Z2016,Z2676⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2843,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u148 148),Z3983,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2256⟩,⟨⟨Z504,(R u61 Z3226 61),Z504,Z504⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2394⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1365,Z4123,Z1365,Z1365⟩,Z1889,(R u122 Z2578 122)⟩,⟨⟨(R u65 Z821 65),Z3906,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2051,Z2703⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2765,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3926,Z876,Z876⟩,Z1535,(R u122 Z2160 122)⟩,⟨⟨(R u1 Z373 1),Z2890,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z4003,Z999,Z999⟩,Z1640,(R Z2326 u125 125)⟩,⟨⟨(R Z551 u140 140),(R (R Z3313 u124 124) u126 126),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1172,(R Z4075 u126 126),Z1172,Z1172⟩,Z1800,Z2424⟩,⟨⟨(R u7 Z694 7),Z3633,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1392,Z4146,Z1392,Z1392⟩,(R u70 Z1941 70),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2801 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3947,Z907,Z907⟩,Z1561,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z440,Z2906,Z440,Z440⟩,⟨Z1043,Z4023,Z1043,Z1043⟩,Z1707,Z2346⟩,⟨⟨Z567,Z3373,Z567,Z567⟩,⟨Z1207,Z4092,Z1207,Z1207⟩,Z1833,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z735,Z3749,Z735,Z735⟩,(R Z1425 u124 124),(R u71 Z1988 71),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2828,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z3967,Z942,Z942⟩,Z1581,(R u60 Z2235 60)⟩,⟨⟨Z478,(R u61 (R u57 Z3118 57) 61),Z478,Z478⟩,⟨(R u70 Z1089 70),Z4040,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,(R Z2381 u126 126)⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R u122 Z1314 122),Z4109,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1851,Z2482⟩,⟨⟨Z777,Z3866,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),Z2023,Z2683⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2847,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z978,Z3987,Z978,Z978⟩,Z1621,Z2264⟩,⟨⟨Z512,Z3245,Z512,Z512⟩,⟨(R u7 Z1129 7),Z4057,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2406⟩,⟨⟨(R u6 Z650 6),Z3501,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z4127,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨Z845,Z3910,Z845,Z845⟩,Z1505,Z2061,Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z3915,Z852,Z852⟩,Z1512,Z2135⟩,⟨⟨Z315,Z2857,Z315,Z315⟩,⟨Z984,Z3992,Z984,Z984⟩,Z1628,(R Z2274 u124 124)⟩,⟨⟨Z522,(R (R Z3259 u123 123) u125 125),Z522,Z522⟩,⟨(R u71 Z1146 71),Z4063,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2411⟩,⟨⟨(R u70 Z667 70),Z3545,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u60 Z1379 60),Z4133,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u6 Z1912 6),Z2601⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2771,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3931,Z886,Z886⟩,Z1540,Z2170⟩,⟨⟨(R u65 Z405 65),Z2895,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,(R Z4011 u126 126),Z1004,Z1004⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨Z556,Z3320,Z556,Z556⟩,⟨Z1184,Z4080,Z1184,Z1184⟩,(R Z1820 u164 164),Z2431⟩,⟨⟨(R u7 Z706 7),Z3645,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4152,Z1403,Z1403⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z162,Z2809,Z162,Z162⟩,⟨Z921,Z3954,Z921,Z921⟩,Z1566,Z2224⟩,⟨⟨Z451,Z2911,Z451,Z451⟩,⟨(R Z1056 u69 69),Z4028,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,Z2356⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨Z1269,Z4097,Z1269,Z1269⟩,Z1838,Z2467⟩,⟨⟨Z751,Z3757,Z751,Z751⟩,(R u61 Z1437 61),(R u71 Z1999 71),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2835,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,(R Z3975 u126 126),Z950,Z950⟩,Z1589,Z2241⟩,⟨⟨Z487,(R u61 Z3166 61),Z487,Z487⟩,⟨(R u70 Z1099 70),(R Z4046 u126 126),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2386⟩,⟨⟨Z619,Z3469,Z619,Z619⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4115,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R Z1876 u5 5),Z2487⟩,⟨⟨Z787,Z3898,Z787,Z787⟩,Z1486,Z2035,(R Z2694 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3919,Z860,Z860⟩,Z1528,(R (R (R Z2142 u41 41) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2869,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z990,Z3996,Z990,Z990⟩,Z1633,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z527,(R (R Z3263 u123 123) u125 125),Z527,Z527⟩,⟨(R u71 Z1153 71),Z4067,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2415⟩,⟨⟨(R u70 Z674 70),Z3602,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1384 60),(R Z4138 u126 126),(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u6 Z1921 6),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2782,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3937,Z896,Z896⟩,Z1545,(R (R (R Z2194 u41 41) u59 59) u171 171)⟩,⟨⟨Z425,Z2899,Z425,Z425⟩,⟨(R Z1028 u5 5),Z4015,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1695,Z2335⟩,⟨⟨Z560,Z3328,Z560,Z560⟩,⟨Z1193,Z4084,Z1193,Z1193⟩,(R Z1825 u164 164),Z2437⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4157,Z1409,Z1409⟩,(R u7 Z1965 7),(R u60 Z2649 60)⟩⟩,⟨⟨⟨Z188,Z2814,Z188,Z188⟩,⟨Z928,Z3959,Z928,Z928⟩,Z1571,Z2228⟩,⟨⟨Z460,(R (R (R u122 Z2998 122) u124 124) u126 126),Z460,Z460⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2362⟩,⟨⟨Z587,Z3388,Z587,Z587⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4102,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1843,Z2471⟩,⟨⟨Z760,Z3817,Z760,Z760⟩,Z1457,(R u71 Z2004 71),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2839,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z957,Z3979,Z957,Z957⟩,(R (R Z1611 u64 64) u160 160),Z2251⟩,⟨⟨Z496,(R (R (R Z3184 u58 58) u64 64) u190 190),Z496,Z496⟩,⟨Z1105,Z4050,Z1105,Z1105⟩,Z1757,Z2390⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,Z4119,Z1353,Z1353⟩,Z1883,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,Z1493,Z2045,(R Z2699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3923,Z872,Z872⟩,(R Z1532 u126 126),Z2156⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z996,Z4000,Z996,Z996⟩,Z1637,Z2317⟩,⟨⟨Z534,Z3310,Z534,Z534⟩,⟨Z1163,Z4071,Z1163,Z1163⟩,Z1797,Z2420⟩,⟨⟨Z682,Z3611,Z682,Z682⟩,⟨(R u60 Z1388 60),Z4142,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u70 Z1935 70),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3942,Z902,Z902⟩,Z1553,Z2214⟩,⟨⟨Z433,Z2903,Z433,Z433⟩,⟨Z1037,Z4019,Z1037,Z1037⟩,Z1701,Z2342⟩,⟨⟨Z564,Z3355,Z564,Z564⟩,⟨Z1200,Z4089,Z1200,Z1200⟩,Z1830,Z2450⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R Z4163 u126 126),Z1418,Z1418⟩,(R u7 Z1977 7),Z2653⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2819,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3964,Z935,Z935⟩,Z1576,Z2232⟩,⟨⟨Z472,(R u61 (R u57 Z3112 57) 61),Z472,Z472⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R Z2378 u126 126)⟩,⟨⟨(R Z604 u5 5),Z3415,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u122 Z1308 122),Z4106,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1848,Z2477⟩,⟨⟨Z771,Z3824,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),Z2017,Z2677⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2844,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z975 u148 148),Z3984,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2258⟩,⟨⟨Z506,(R u61 Z3227 61),Z506,Z506⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2395⟩,⟨⟨(R u6 Z644 6),Z3496,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4124,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1890,Z2579⟩,⟨⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2054,(R u61 Z2715 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2766,Z35,Z35⟩,⟨Z878,Z3927,Z878,Z878⟩,Z1536,Z2161⟩,⟨⟨(R u1 Z379 1),Z2891,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z4004,Z1000,Z1000⟩,(R u1 Z1644 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z552 u140 140),(R (R Z3316 u124 124) u126 126),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1174,Z4076,Z1174,Z1174⟩,Z1801,Z2425⟩,⟨⟨(R u7 Z695 7),Z3635,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1393 60),Z4147,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2804 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3948,Z911,Z911⟩,Z1562,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z442,Z2907,Z442,Z442⟩,⟨Z1045,Z4024,Z1045,Z1045⟩,Z1710,Z2348⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨Z1210,Z4093,Z1210,Z1210⟩,Z1834,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z739,Z3750,Z739,Z739⟩,(R Z1426 u124 124),(R u71 Z1991 71),Z2657⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2830,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3968,Z945,Z945⟩,Z1584,Z2236⟩,⟨⟨Z480,(R u61 (R u57 Z3122 57) 61),Z480,Z480⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2382⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨(R u122 Z1315 122),(R Z4111 u126 126),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1852,Z2483⟩,⟨⟨Z778,Z3868,Z778,Z778⟩,Z1481,Z2025,Z2685⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2849,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3988,Z979,Z979⟩,Z1622,Z2267⟩,⟨⟨Z513,Z3246,Z513,Z513⟩,⟨(R u7 Z1130 7),Z4058,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2407⟩,⟨⟨(R u6 Z651 6),Z3505,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4128,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u122 Z2585 122)⟩,⟨⟨Z846,Z3911,Z846,Z846⟩,Z1506,Z2062,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2751 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3916,Z854,Z854⟩,Z1513,(R (R (R Z2138 u41 41) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2859,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z986,Z3993,Z986,Z986⟩,Z1629,(R Z2275 u124 124)⟩,⟨⟨Z524,(R (R Z3260 u123 123) u125 125),Z524,Z524⟩,⟨(R u71 Z1148 71),Z4064,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2412⟩,⟨⟨(R u70 Z668 70),Z3546,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1380,Z4134,Z1380,Z1380⟩,(R u6 Z1915 6),Z2604⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2776,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3932,Z892,Z892⟩,Z1541,Z2188⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2896,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1005,(R Z4012 u126 126),Z1005,Z1005⟩,(R u65 Z1679 65),Z2332⟩,⟨⟨Z557,Z3321,Z557,Z557⟩,⟨Z1186,Z4081,Z1186,Z1186⟩,(R Z1821 u164 164),Z2432⟩,⟨⟨(R u71 Z714 71),Z3647,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4153,Z1404,Z1404⟩,(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z163,Z2811,Z163,Z163⟩,⟨Z923,Z3956,Z923,Z923⟩,Z1567,Z2225⟩,⟨⟨Z453,(R u122 (R u121 Z2980 121) 122),Z453,Z453⟩,⟨Z1057,(R Z4030 u126 126),Z1057,Z1057⟩,Z1722,Z2357⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨Z1280,Z4098,Z1280,Z1280⟩,Z1839,Z2468⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,(R u61 Z1443 61),(R u71 Z2000 71),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2836,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,(R Z3976 u126 126),Z951,Z951⟩,Z1590,(R u60 Z2242 60)⟩,⟨⟨Z490,(R u61 Z3167 61),Z490,Z490⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2387⟩,⟨⟨Z622,Z3470,Z622,Z622⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4116,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,Z1879,Z2541⟩,⟨⟨Z789,Z3900,Z789,Z789⟩,Z1487,Z2038,(R Z2695 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3920,Z863,Z863⟩,(R Z1529 u126 126),(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1634,Z2304⟩,⟨⟨Z528,Z3298,Z528,Z528⟩,⟨(R u71 Z1155 71),Z4068,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2416⟩,⟨⟨(R u70 Z676 70),Z3608,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1385 60),Z4139,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u6 Z1923 6),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩⟩,⟨⟨⟨Z88,Z2783,Z88,Z88⟩,⟨Z897,Z3938,Z897,Z897⟩,Z1546,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z427,Z2900,Z427,Z427⟩,⟨Z1032,Z4016,Z1032,Z1032⟩,Z1696,Z2337⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨Z1194,Z4085,Z1194,Z1194⟩,Z1827,Z2439⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,Z4158,Z1412,Z1412⟩,(R u7 Z1967 7),Z2650⟩⟩,⟨⟨⟨Z189,Z2815,Z189,Z189⟩,⟨Z929,Z3960,Z929,Z929⟩,Z1572,(R u60 Z2229 60)⟩,⟨⟨Z463,(R u61 (R u57 Z3106 57) 61),Z463,Z463⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2366⟩,⟨⟨Z592,Z3390,Z592,Z592⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4103,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1844,Z2473⟩,⟨⟨Z761,Z3818,Z761,Z761⟩,Z1462,Z2005,(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2840,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z958,Z3980,Z958,Z958⟩,(R (R Z1612 u64 64) u160 160),Z2253⟩,⟨⟨Z501,Z3211,Z501,Z501⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1758,Z2392⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1354,(R Z4121 u126 126),Z1354,Z1354⟩,Z1884,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3904,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2048,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3924,Z873,Z873⟩,(R Z1533 u126 126),(R u122 Z2157 122)⟩,⟨⟨Z368,Z2886,Z368,Z368⟩,⟨Z997,Z4001,Z997,Z997⟩,Z1638,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z540,(R (R Z3311 u124 124) u126 126),Z540,Z540⟩,⟨Z1168,Z4072,Z1168,Z1168⟩,Z1798,Z2421⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨(R u60 Z1390 60),Z4143,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u70 Z1938 70),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3944,Z903,Z903⟩,Z1558,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z434,Z2904,Z434,Z434⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1704,Z2343⟩,⟨⟨Z565,Z3359,Z565,Z565⟩,⟨Z1202,Z4090,Z1202,Z1202⟩,Z1831,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3743,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1423 u124 124),Z4164,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u7 Z1978 7),Z2654⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2823,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3965,Z937,Z937⟩,Z1578,(R u60 Z2233 60)⟩,⟨⟨Z474,(R u61 (R u57 Z3116 57) 61),Z474,Z474⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,(R Z2379 u126 126)⟩,⟨⟨Z607,Z3417,Z607,Z607⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,Z1849,Z2478⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,(R Z1478 u125 125),Z2019,Z2679⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2845,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z976 u148 148),Z3985,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,Z2260⟩,⟨⟨Z507,Z3231,Z507,Z507⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2399⟩,⟨⟨(R u6 Z647 6),Z3498,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4125,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1892,(R u122 Z2581 122)⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2059,(R (R Z2723 u49 49) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2767,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3928,Z880,Z880⟩,Z1537,(R u122 Z2162 122)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z2892,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1001,Z4005,Z1001,Z1001⟩,(R u1 Z1647 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3317,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1176,Z4077,Z1176,Z1176⟩,Z1803,Z2427⟩,⟨⟨(R u7 Z697 7),Z3641,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1394 60),Z4148,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2805 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3950,Z913,Z913⟩,Z1563,(R Z2221 u123 123)⟩,⟨⟨Z443,Z2908,Z443,Z443⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1715,Z2351⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨Z1212,Z4094,Z1212,Z1212⟩,Z1835,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z745,Z3752,Z745,Z745⟩,(R Z1427 u124 124),(R u71 Z1993 71),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2832,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z3969,Z947,Z947⟩,Z1585,(R u60 Z2237 60)⟩,⟨⟨Z481,(R u61 (R u57 Z3123 57) 61),Z481,Z481⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2383⟩,⟨⟨Z613,Z3441,Z613,Z613⟩,⟨(R Z1316 u89 89),Z4112,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1858,Z2484⟩,⟨⟨Z781,Z3872,Z781,Z781⟩,Z1482,Z2028,Z2686⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2850,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3989,Z981,Z981⟩,Z1623,(R Z2270 u124 124)⟩,⟨⟨Z516,Z3247,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4059,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2408⟩,⟨⟨(R u6 Z653 6),Z3506,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,(R Z4130 u126 126),Z1375,Z1375⟩,(R Z1902 u69 69),(R u122 Z2587 122)⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,Z1508,Z2063,Z2742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
