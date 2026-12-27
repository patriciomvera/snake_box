import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 1482805) (lf 15101272279) (lf 206716306915384)) (node (node (lf 663569) (lf 136351522422836) (lf 663569) (lf 663569)) (lf 8523341879) (lf 140202699612375) (lf 3449251)) (node (node (lf 1286173) (lf 15301836900) (lf 1286173) (lf 1286173)) (lf 44535120453701) (lf 9076870068535266394310) (lf 3522881)) (node (lf 56628540203047) (lf 16040730831) (lf 69826572574799) (lf 3449251))) (node (node (node (lf 172037) (lf 15436226662) (lf 172037) (lf 172037)) (lf 31339772813353) (lf 136904298930329) (lf 1024107)) (node (node (lf 10537312403) (lf 117660227125306) (lf 10537312403) (lf 10537312403)) (lf 1441184869865881632) (lf 12986944728738332016672) (lf 3211535)) (node (node (lf 6375612447) (lf 17046683772) (lf 6375612447) (lf 6375612447)) (lf 8560262142083443769540) (lf 9150666052579048063176) (lf 3440975)) (node (lf 102815948431523) (lf 101553901283135817486237712) (lf 140203907735727) (lf 1187973))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 8120639529) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 711652314142883974) (lf 131954818023496) (lf 711652314142883974) (lf 711652314142883974)) (lf 13758931139) (lf 15772475619) (lf 3178789)) (node (lf 6509830175) (lf 129207314800843) (lf 1071986469458690218) (lf 3408225)) (node (lf 7315365933) (lf 14765719748) (lf 1657386792662171696) (lf 15704563818))) (node (node (node (lf 918828892453732484) (lf 15435874344) (lf 918828892453732484) (lf 918828892453732484)) (lf 8389107771) (lf 69825498701911) (lf 141304358969585)) (node (node (lf 7969714099905612644488) (lf 128657491050586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 98531217821735768159698950) (lf 129757943210210) (lf 3473717)) (node (lf 55528088969251) (lf 15906513101) (lf 132507057873125) (lf 3539303)) (node (lf 12819226795) (lf 999917878962077846) (lf 9445818464107209818288) (lf 12483354682)))) (node (node (node (node (lf 1204357) (lf 1187894) (lf 1204357) (lf 1204357)) (lf 1387139475112755220) (lf 123709622509769) (lf 136905775456441)) (node (node (lf 1712273) (lf 13422362678) (lf 1712273) (lf 1712273)) (lf 105015844126878) (lf 140202699579599) (lf 3383707)) (node (node (lf 6241361941) (lf 136354877866086) (lf 6241361941) (lf 6241361941)) (lf 12101460473106039095364) (lf 9076870068535266164902) (lf 3195205)) (node (lf 126455045701766) (lf 14966972615) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 1220741) (lf 16644186232) (lf 1220741) (lf 1220741)) (lf 3825655833) (lf 122610379350219) (lf 1040475)) (node (node (lf 12147990677) (lf 126456320278586) (lf 12147990677) (lf 12147990677)) (lf 13624713411) (lf 141302345490649) (lf 3326223)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 1117024664621465800) (lf 3359063)) (node (lf 129204361715875) (lf 123709085556937) (lf 140203773485263) (lf 12080685108))) (node (node (node (lf 684626317392527492) (lf 131951596797976) (lf 684626317392527492) (lf 684626317392527492)) (lf 12416614552) (lf 15101305051) (lf 141304358887647)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 15369576645) (lf 15772442787) (lf 3227943)) (node (lf 6509830169) (lf 5436448837) (lf 1941613) (lf 3514795)) (node (lf 129754184655018) (lf 14765555860) (lf 141303419363561) (lf 1089660))) (node (node (node (lf 1695889) (lf 1015848) (lf 1695889) (lf 1695889)) (lf 4094074909) (lf 105785658228184424664121374) (lf 141304291852528)) (node (node (lf 7969822190145161560200) (lf 139652607492186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 118211393167559) (lf 1892455) (lf 3408183)) (node (lf 55528357437477) (lf 8707854109071898132676) (lf 130307900350637) (lf 3342703)) (node (lf 16040583343) (lf 1108007568553853078) (lf 2015458) (lf 14630838362)))) (node (node (node (node (lf 1335431) (lf 14362001425) (lf 1335431) (lf 1335431)) (lf 1482900) (lf 136903762043033) (lf 141303956054201)) (node (node (lf 10403111059) (lf 15301640246) (lf 10403111059) (lf 10403111059)) (lf 139650795946142) (lf 9371950412022486253726) (lf 3260681)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 128106595147973) (lf 128108608659657) (lf 3342663)) (node (lf 31339370061863) (lf 1712209) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 188423) (lf 17046839422) (lf 188423) (lf 188423)) (lf 66524279136281) (lf 122060556427466) (lf 745531)) (node (node (lf 47830836387863) (lf 12483264570) (lf 47830836387863) (lf 47830836387863)) (lf 15235375299) (lf 9445746397716005191840) (lf 3277077)) (node (lf 10671579287) (lf 113813212455107) (lf 131407546245291) (lf 3490135)) (node (lf 1053937981860438178) (lf 8265082710607389065360) (lf 8855513644349823500462) (lf 13422862408))) (node (node (node (lf 9887797121271134814212) (lf 12080021544) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015911211163) (lf 14832853149) (lf 140204310388927)) (node (node (lf 84628054252200188107194376) (lf 128657222615126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 47833655337027) (lf 195720318328900) (lf 3457321)) (node (lf 1008894837821505680) (lf 7315497029) (lf 68727060930661) (lf 3457381)) (node (lf 4228243495) (lf 1540282755513507910) (lf 132507057856721) (lf 1105937))) (node (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 68723570810909) (lf 140202833862875) (lf 3162371)) (node (node (lf 120407060603027) (lf 131956428636256) (lf 120407060603027) (lf 120407060603027)) (lf 127008023044291) (lf 196819494158374) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 1080994218402152620) (lf 3457393)) (node (lf 7583703087) (lf 53332287348761) (lf 17114783975) (lf 15704342535)))) (node (node (node (node (lf 1597603) (lf 15033171985) (lf 1597603) (lf 1597603)) (lf 1396146674501730326) (lf 16711885001) (lf 1153058410315055288)) (node (node (lf 29139004497941) (lf 16643981366) (lf 29139004497941) (lf 29139004497941)) (lf 4228259873) (lf 53332689952801) (lf 3260685)) (node (node (lf 990879889489084564) (lf 16107143280) (lf 990879889489084564) (lf 990879889489084564)) (lf 128107132035269) (lf 136905372803301) (lf 3457353)) (node (lf 10920724719606218129416) (lf 53331750395977) (lf 140203907735783) (lf 1105925))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 31339638497305) (lf 122060489179290) (lf 68726792364093)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 55530505183301) (lf 15504023779) (lf 3473689)) (node (lf 14966579351) (lf 129206375243971) (lf 131407411962027) (lf 3277151)) (node (lf 3288703013) (lf 14832836805) (lf 62129856946257) (lf 15033475168))) (node (node (node (lf 1286277) (lf 14362001448) (lf 1286277) (lf 1286277)) (lf 12550750362) (lf 1826911) (lf 1153061708850118846)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 56630687899719) (lf 128108474425541) (lf 3211569)) (node (lf 11476983971) (lf 14832738507) (lf 68727060930605) (lf 3408231)) (node (lf 11879702695) (lf 122610110881991) (lf 132506789224625) (lf 1105960))) (node (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 4228341791) (lf 123710025162911) (lf 3227907)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 8486466154191170060422) (lf 135805726957799) (lf 3375425)) (node (lf 56628003282983) (lf 100949364644900102929465414) (lf 62129856929871) (lf 3252619)) (node (lf 91882494582086001678942224) (lf 66526963769417) (lf 2039929) (lf 1015815))))) (node (node (node (node (node (lf 548883) (lf 327697) (lf 548883) (lf 548883)) (lf 11363464596172608667668) (lf 14564384969) (lf 206716306915384)) (node (node (lf 1187977) (lf 12080611380) (lf 1187977) (lf 1187977)) (lf 96114251522628260181950494) (lf 122610245099679) (lf 3482023)) (node (node (lf 2214830101) (lf 139653278580836) (lf 2214830101) (lf 2214830101)) (lf 40136939708425) (lf 9076870068535266394278) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 13893198023) (lf 61030076833871) (lf 3473785))) (node (node (node (lf 303109) (lf 15704342545) (lf 303109) (lf 303109)) (lf 31339772813337) (lf 136903761928345) (lf 1024091)) (node (node (lf 12147925139) (lf 119859250413626) (lf 12147925139) (lf 12147925139)) (lf 4765294659) (lf 12986944727638820388896) (lf 3244303)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 1117024664621465828) (lf 3178833)) (node (lf 129204227498147) (lf 123709085573321) (lf 140203773485287) (lf 10201636888))) (node (node (node (lf 79790579942186610048679940) (lf 125354526933016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8120639513) (lf 68725987057741) (lf 141304358953199)) (node (node (lf 963853893275631750) (lf 136352864600136) (lf 963853893275631750) (lf 963853893275631750)) (lf 125907840311491) (lf 15504007363) (lf 3195173)) (node (lf 2214830105) (lf 129207314768067) (lf 1071986469458493610) (lf 3440993)) (node (lf 11879686315) (lf 120960776175764) (lf 1657386792661942320) (lf 16107217008))) (node (node (node (lf 9961593105864873607174) (lf 15704342568) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33539064504349) (lf 53332690001951) (lf 141304358969569)) (node (node (lf 7969822190145161576596) (lf 131956025983066) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 113812943986883) (lf 127558718603460) (lf 3506485)) (node (lf 55528357404707) (lf 14832738501) (lf 132507057873101) (lf 3342701)) (node (lf 16040452267) (lf 1108007568621101206) (lf 9445818464106941382832) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 12483436602) (lf 1335429) (lf 1335429)) (lf 1507509) (lf 136904298930391) (lf 136905775325369)) (node (node (lf 1543675923) (lf 14362001462) (lf 1543675923) (lf 1543675923)) (lf 139650796044462) (lf 140202699579551) (lf 3178761)) (node (node (lf 6241624093) (lf 15436054630) (lf 6241624093) (lf 6241624093)) (lf 12101460469257547055112) (lf 9076870067985174806694) (lf 3227973)) (node (lf 126455515504774) (lf 16040714439) (lf 110621361578709332567834670) (lf 3219847))) (node (node (node (lf 1613957) (lf 1015825) (lf 1613957) (lf 1613957)) (lf 8120639543) (lf 122610379350171) (lf 1040443)) (node (node (lf 6641530511650192507012) (lf 128655343566906) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15235326147) (lf 141302345474209) (lf 3178773)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 1117024664621449416) (lf 3408215)) (node (lf 129205167055019) (lf 132505178579145) (lf 140203773485231) (lf 1089590))) (node (node (node (lf 7379382255801213173892) (lf 136349643374616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16644513972) (lf 123709890977997) (lf 141304358887615)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 15369609413) (lf 8634112179769926238370) (lf 3375401)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 62129722712165) (lf 3375461)) (node (lf 1433647) (lf 120960776175764) (lf 132507192074449) (lf 17046683653))) (node (node (node (lf 1302663) (lf 17046683688) (lf 1302663) (lf 1302663)) (lf 8389107765) (lf 105785658223678075989245982) (lf 141304291852512)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 127007486189767) (lf 61029808136231) (lf 3424567)) (node (lf 55528894308389) (lf 1695823) (lf 132507057823949) (lf 3375473)) (node (lf 8781505959783715651750) (lf 1777753) (lf 17114800375) (lf 15033491552)))) (node (node (node (node (lf 1597575) (lf 14362484822) (lf 1597575) (lf 1597575)) (lf 34638307581975) (lf 15101272265) (lf 136904835801273)) (node (node (lf 84672462880915) (lf 15435874358) (lf 84672462880915) (lf 84672462880915)) (lf 1144019321196232862) (lf 1843297) (lf 3178765)) (node (node (lf 10805813397) (lf 15704490090) (lf 10805813397) (lf 10805813397)) (lf 128107132035271) (lf 136905372803303) (lf 3375433)) (node (lf 10920724719606218145828) (lf 53331750412361) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 319495) (lf 10200875032) (lf 319495) (lf 319495)) (lf 3825639465) (lf 122060556427418) (lf 8389501021)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 1017924579749298371) (lf 9445746397716005126304) (lf 3375385)) (node (lf 12819095707) (lf 120410416455883) (lf 130307900334251) (lf 3539287)) (node (lf 1053944579064430763) (lf 8855378520966094717072) (lf 9372026984762097385646) (lf 14362386518))) (node (node (node (lf 1286289) (lf 442408) (lf 1286289) (lf 1286289)) (lf 12752216234) (lf 15101305037) (lf 140204310257855)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 56629748359235) (lf 195720318328868) (lf 3506473)) (node (lf 1008894837821472912) (lf 7315628109) (lf 62129722662989) (lf 3506533)) (node (lf 7449468967) (lf 1540282755513507862) (lf 141303419347121) (lf 1187975))) (node (node (node (lf 1695903) (lf 117659824472116) (lf 1695903) (lf 1695903)) (lf 95509714816837451367415836) (lf 123710025195679) (lf 3187075)) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (lf 127008023109831) (lf 1612349146650951718) (lf 3277117)) (node (lf 1368103) (lf 6375989319) (lf 1080994217999302828) (lf 3482023)) (node (lf 3288703017) (lf 66526426882121) (lf 17114783959) (lf 15704580202)))) (node (node (node (node (lf 873787397950718084) (lf 15033573472) (lf 873787397950718084) (lf 873787397950718084)) (lf 11437260579666835849238) (lf 14564270233) (lf 1121531562716496056)) (node (node (lf 10182728842672787832836) (lf 1015862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1441185969646010416) (lf 53332555735073) (lf 3293453)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 114912455598217) (lf 132506789388489) (lf 3490121)) (node (lf 96218878664867) (lf 62127843418185) (lf 132507192058063) (lf 1089543))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 66524279119913) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 11953832472922519257092) (lf 15772459235) (lf 3490073)) (node (lf 14966841503) (lf 129207314784459) (lf 131407411765419) (lf 3318163)) (node (lf 7315267629) (lf 14832836757) (lf 62129856946225) (lf 15301910628))) (node (node (node (lf 1417373) (lf 14630469672) (lf 1417373) (lf 1417373)) (lf 104466155389082) (lf 53332690034775) (lf 1153061708849987774)) (node (node (lf 101715094446217) (lf 123159932829786) (lf 101715094446217) (lf 101715094446217)) (lf 56630687883331) (lf 130307497681093) (lf 3375413)) (node (lf 15235113123) (lf 15906480331) (lf 68726792429645) (lf 3424615)) (node (lf 12819243183) (lf 122609976533143) (lf 9445818464107210014928) (lf 12080701492))) (node (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 8523341883) (lf 140202833862863) (lf 3326211)) (node (node (lf 120409073868947) (lf 128658162139236) (lf 120409073868947) (lf 120409073868947)) (lf 8486466157489772093574) (lf 135805324288167) (lf 3408193)) (node (lf 56628540153895) (lf 14027448523) (lf 69826572574823) (lf 3375481)) (node (lf 132503030849709) (lf 53332287234073) (lf 25233924184) (lf 1106044))))) (node (node (node (node (node (lf 548899) (lf 1187880) (lf 548899) (lf 548899)) (lf 1387141674337476644) (lf 16711885015) (lf 141303956300009)) (node (node (lf 1319057) (lf 139650057355316) (lf 1319057) (lf 1319057)) (lf 140200551866543) (lf 140202699612367) (lf 3514795)) (node (node (lf 6241394717) (lf 128658296356966) (lf 6241394717) (lf 6241394717)) (lf 44535120453641) (lf 8781695141208057757862) (lf 3490115)) (node (lf 127005338427555) (lf 14966972619) (lf 61030076833839) (lf 3506553))) (node (node (node (lf 565253) (lf 15704662122) (lf 565253) (lf 565253)) (lf 66524279136309) (lf 9150593986187843141784) (lf 1024059)) (node (node (lf 10537345173) (lf 123157785346106) (lf 10537345173) (lf 10537345173)) (lf 1450199766641705027) (lf 123710025212113) (lf 3260687)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 1080992019110461640) (lf 3211601)) (node (lf 129205167038635) (lf 132505178595529) (lf 131407411994831) (lf 1089576))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 66524279021593) (lf 68725987057693) (lf 141304358953183)) (node (node (lf 963857191877664902) (lf 13422788680) (lf 963857191877664902) (lf 963857191877664902)) (lf 15369543875) (lf 15504007331) (lf 3227941)) (node (lf 53328528777241) (lf 981897982156300482) (lf 1062978719843958954) (lf 3473761)) (node (lf 15906218155) (lf 14765719700) (lf 1657386792527724592) (lf 16644087928))) (node (node (node (lf 1302673) (lf 16107044904) (lf 1302673) (lf 1302673)) (lf 68723570860085) (lf 69825498701903) (lf 141304358904033)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 118210990497987) (lf 129757741859012) (lf 3522869)) (node (lf 55528894275619) (lf 15906480325) (lf 132507057873069) (lf 3285391)) (node (lf 12819226791) (lf 1108004270018969750) (lf 9445818463007429755056) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 13422362641) (lf 1597573) (lf 1597573)) (lf 12349513876) (lf 136903762043081) (lf 141303956185305)) (node (node (lf 10134659219) (lf 14630469686) (lf 10134659219) (lf 10134659219)) (lf 139650796044446) (lf 8265145767599913156766) (lf 3211529)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 12101460473106039095304) (lf 132506789404901) (lf 3162439)) (node (lf 26940786663461) (lf 16040845519) (lf 110621361578709332567638062) (lf 3391869))) (node (node (node (lf 1105927) (lf 1187964) (lf 1105927) (lf 1105927)) (lf 31339772715033) (lf 121510733373595) (lf 876635)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 13624729795) (lf 9445746397716005191888) (lf 3195157)) (node (lf 12819112095) (lf 1663051) (lf 1925227) (lf 3424599)) (node (lf 129205167022243) (lf 132506252353741) (lf 140203773452495) (lf 12482723845))) (node (node (node (lf 900799099506311300) (lf 10201563160) (lf 900799099506311300) (lf 900799099506311300)) (lf 16644513944) (lf 123709890977949) (lf 141304358756543)) (node (node (lf 84628054252196339615170568) (lf 125358687682646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8412634141899923931268) (lf 1876069) (lf 3408169)) (node (lf 123705863938201) (lf 7315529805) (lf 68727060930667) (lf 3391845)) (node (lf 3288719399) (lf 1761367) (lf 132507192074417) (lf 17046741118))) (node (node (node (lf 1433735) (lf 12080037940) (lf 1433735) (lf 1433735)) (lf 8389107757) (lf 123710025195735) (lf 141304291786976)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 127008023060679) (lf 196819964190790) (lf 3473719)) (node (lf 55528894341157) (lf 5436465223) (lf 132507057823917) (lf 3408241)) (node (lf 1450033) (lf 53332287348809) (lf 16712130791) (lf 15301927012)))) (node (node (node (node (lf 1335443) (lf 14630469649) (lf 1335443) (lf 1335443)) (lf 1396149973103861798) (lf 16711950553) (lf 1153058410315186392)) (node (node (lf 1220629) (lf 15704342582) (lf 1220629) (lf 1220629)) (lf 4228358193) (lf 53332690051153) (lf 3195149)) (node (node (lf 14832378013) (lf 139653681234026) (lf 14832378013) (lf 14832378013)) (lf 128107668906183) (lf 132506789404873) (lf 3408201)) (node (lf 10920724715757726105608) (lf 62127843434569) (lf 132507192090831) (lf 3359103))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 3825639449) (lf 999920078253801626) (lf 8389500989)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 1613893) (lf 9445746397715736690848) (lf 3408153)) (node (lf 14966579355) (lf 129206509478091) (lf 130307900137643) (lf 3195229)) (node (lf 1053944579064422562) (lf 8855446076609906966672) (lf 9372022478413690945710) (lf 14630469637))) (node (node (node (lf 1417361) (lf 12482723880) (lf 1417361) (lf 1417361)) (lf 12752216218) (lf 15101304989) (lf 140203773386943)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (lf 47834058006599) (lf 1603340847750348836) (lf 3522857)) (node (lf 1008894837687255184) (lf 14027432139) (lf 62129722662957) (lf 3539301)) (node (lf 7449600047) (lf 1540279456911376406) (lf 141303419314385) (lf 10201653272))) (node (node (node (lf 1695919) (lf 119858847760436) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 123710025162959) (lf 3195139)) (node (node (lf 102815008776339) (lf 15033401440) (lf 102815008776339) (lf 102815008776339)) (lf 7896134315035445444742) (lf 131407277777123) (lf 3277119)) (node (lf 30239321546787) (lf 7449731143) (lf 1957999) (lf 3506545)) (node (lf 7583703085) (lf 48934106505241) (lf 16577781975) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 15302008932) (lf 1089541) (lf 1089541)) (lf 1515577) (lf 16711884953) (lf 1153058409375531192)) (node (node (lf 86321931657363) (lf 17046683702) (lf 86321931657363) (lf 86321931657363)) (lf 1441185969646010400) (lf 12986944728738600517712) (lf 3326221)) (node (node (lf 2214846487) (lf 16644014200) (lf 2214846487) (lf 2214846487)) (lf 128107668906181) (lf 136904835899593) (lf 3539273)) (node (lf 102816082665643) (lf 62128917192781) (lf 132507192058031) (lf 1187845))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 66524279119897) (lf 53332555817037) (lf 2089087)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 112713432342723) (lf 15369789635) (lf 3522841)) (node (lf 8191210140627843104918) (lf 120410416439491) (lf 129207851638955) (lf 3342687)) (node (lf 4094009381) (lf 14564237461) (lf 62129856716849) (lf 15436128358))) (node (node (node (lf 1679517) (lf 15033172008) (lf 1679517) (lf 1679517)) (lf 4094124085) (lf 69825498701915) (lf 1153061708313116862)) (node (node (lf 101715631349897) (lf 125358956118106) (lf 101715631349897) (lf 101715631349897)) (lf 56630687948871) (lf 130307766132933) (lf 3391797)) (node (lf 124256223805603) (lf 14027432133) (lf 68726792429613) (lf 3457383)) (node (lf 16040468655) (lf 135804653068439) (lf 9445818464107210014896) (lf 1105974))) (node (node (node (lf 270353) (lf 128654940913716) (lf 270353) (lf 270353)) (lf 4228309039) (lf 140202833862815) (lf 3350935)) (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (lf 8486466157489704943750) (lf 128108608413863) (lf 3440961)) (node (lf 56628003266595) (lf 14027448519) (lf 62129856897103) (lf 3408249)) (node (lf 97318457409680) (lf 66526963769369) (lf 25233924152) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080783412) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1387141674337476628) (lf 14564384921) (lf 141303956299961)) (node (node (lf 1450129) (lf 12482723894) (lf 1450129) (lf 1450129)) (lf 140200551866527) (lf 140202699612319) (lf 3547567)) (node (node (lf 4093878293) (lf 131956831289446) (lf 4093878293) (lf 4093878293)) (lf 48933703852101) (lf 9076843046387410583718) (lf 3178821)) (node (lf 95668720124038) (lf 16040714443) (lf 69826438291535) (lf 3539321))) (node (node (node (lf 1122437) (lf 16107315312) (lf 1122437) (lf 1122437)) (lf 3825655849) (lf 1794139) (lf 1040491)) (node (node (lf 12147957909) (lf 125356808634426) (lf 12147957909) (lf 12147957909)) (lf 13356277955) (lf 141302345490653) (lf 3293455)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 1117020816129425608) (lf 3342673)) (node (lf 102816082649251) (lf 132506252353743) (lf 131407411994799) (lf 12080021509))) (node (node (node (lf 79791760605864921497911300) (lf 128653061865496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 136901614280857) (lf 12839366271999406604316) (lf 141304358953151)) (node (node (lf 963857191810515078) (lf 139651399532616) (lf 963857191810515078) (lf 963857191810515078)) (lf 13758963909) (lf 15772442819) (lf 3162407)) (node (lf 6509830173) (lf 1053955576194228418) (lf 1071985919098699946) (lf 3490145)) (node (lf 15906250925) (lf 14497120404) (lf 132507192107185) (lf 1015813))) (node (node (node (lf 1433745) (lf 16643981352) (lf 1433745) (lf 1433745)) (lf 4094074925) (lf 69825364451415) (lf 141303956250849)) (node (node (lf 7969822190145161576584) (lf 14630748250) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 127007083520195) (lf 129757943210180) (lf 3359031)) (node (lf 29140078370853) (lf 15906611405) (lf 130307900350669) (lf 3309935)) (node (lf 16040452263) (lf 9076798002144061472918) (lf 2023651) (lf 14630469639)))) (node (node (node (node (lf 1204359) (lf 13422960712) (lf 1204359) (lf 1204359)) (lf 12349513876) (lf 119311441666201) (lf 141303956185273)) (node (node (lf 10403094675) (lf 15033172022) (lf 10403094675) (lf 10403094675)) (lf 1144019321196232862) (lf 9371954918370892693662) (lf 3227913)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 12101460473106039078920) (lf 136904835916005) (lf 3227975)) (node (lf 22542605918217) (lf 8781650092566125297862) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 73735) (lf 17046683665) (lf 73735) (lf 73735)) (lf 66524279136297) (lf 122610245001371) (lf 876603)) (node (node (lf 30238247673875) (lf 136351925076026) (lf 30238247673875) (lf 30238247673875)) (lf 15235342531) (lf 8302034753247350751392) (lf 3227925)) (node (lf 14966595743) (lf 12175328519692063703115) (lf 7449976939) (lf 3473751)) (node (lf 837765199746654370) (lf 132506252353737) (lf 140203773452463) (lf 12483338298))) (node (node (node (lf 368669) (lf 139648178307096) (lf 368669) (lf 368669)) (lf 1531963) (lf 14832853197) (lf 140204310388959)) (node (node (lf 84628054252200188107210760) (lf 126458199326806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1630279) (lf 59930162274341) (lf 3424553)) (node (lf 725166411895472272) (lf 6241755205) (lf 68726792478821) (lf 3424613)) (node (lf 4228259887) (lf 52232641372183) (lf 141303419347177) (lf 1187847))) (node (node (node (lf 1695879) (lf 102266661453876) (lf 1695879) (lf 1695879)) (lf 8389107741) (lf 123710025195727) (lf 141303889133792)) (node (node (lf 102814874558611) (lf 128657893703776) (lf 102814874558611) (lf 102814874558611)) (lf 127007486173379) (lf 196819964190758) (lf 3506487)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 1080994218402152652) (lf 3441009)) (node (lf 3288719401) (lf 66526963769431) (lf 16712130775) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 14630920282) (lf 1597587) (lf 1597587)) (lf 1396149973103861782) (lf 15101272217) (lf 1153058410315186360)) (node (node (lf 29138736029715) (lf 16107044918) (lf 29138736029715) (lf 29138736029715)) (lf 4228358177) (lf 53332690051105) (lf 3244301)) (node (node (lf 14832345237) (lf 136355548954736) (lf 14832345237) (lf 14832345237)) (lf 119311039013061) (lf 136904835915977) (lf 3424585)) (node (lf 10920724719606218145800) (lf 62128917192783) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 1122439) (lf 10200989720) (lf 1122439) (lf 1122439)) (lf 8120639541) (lf 120960977551514) (lf 8389369917)) (node (node (lf 47832447049751) (lf 119860189937736) (lf 47832447049751) (lf 47832447049751)) (lf 55530236715075) (lf 9445746396616225063072) (lf 3424537)) (node (lf 12819095703) (lf 120410282221763) (lf 131407411962059) (lf 3277149)) (node (lf 1417261) (lf 8855446076609772716176) (lf 1974385) (lf 14630821978))) (node (node (node (lf 1679505) (lf 13422362664) (lf 1679505) (lf 1679505)) (lf 104466155389082) (lf 1008927827197264028) (lf 1153061708850118878)) (node (node (lf 101715631349911) (lf 14362312790) (lf 101715631349911) (lf 101715631349911)) (lf 56630151028807) (lf 195719848296484) (lf 3178801)) (node (lf 2617548835) (lf 13758980293) (lf 68727060930637) (lf 3359079)) (node (lf 11879702699) (lf 12617996333166656798742) (lf 141303419314353) (lf 327687))) (node (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228341815) (lf 140202833862871) (lf 3219847)) (node (node (lf 120407194820755) (lf 139653010145376) (lf 120407194820755) (lf 120407194820755)) (lf 8486430125394151096454) (lf 128108608643271) (lf 3350935)) (node (lf 30239724216359) (lf 7449862223) (lf 62129856929895) (lf 3539313)) (node (lf 7583703081) (lf 66526426882073) (lf 1144050661371723990) (lf 16644104312)))) (node (node (node (node (lf 73733) (lf 15435874321) (lf 73733) (lf 73733)) (lf 3825655861) (lf 136904298930377) (lf 1040509)) (node (node (lf 10268876947) (lf 109963645616186) (lf 10268876947) (lf 10268876947)) (lf 1441185969377509408) (lf 12986944728738600517664) (lf 3162383)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (lf 128106595131529) (lf 136905372803273) (lf 3162443)) (node (lf 129204361732267) (lf 62128917192777) (lf 140203907735759) (lf 1089553))) (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (lf 3825541145) (lf 68725987057755) (lf 8523735135)) (node (node (lf 118208171532435) (lf 128656283091016) (lf 118208171532435) (lf 118208171532435)) (lf 13490495683) (lf 15369789603) (lf 3277089)) (node (lf 1318945) (lf 129206509461699) (lf 1071986469458690250) (lf 3375457)) (node (lf 7315234853) (lf 14832672917) (lf 1657386792662171728) (lf 15704342533))) (node (node (node (lf 1679533) (lf 15301640232) (lf 1679533) (lf 1679533)) (lf 4094124061) (lf 53332690001999) (lf 1148553160883421374)) (node (node (lf 6789122479188201341064) (lf 126458467762266) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 98530627489893313900199942) (lf 1062977070778040516) (lf 3424565)) (node (lf 29139809902627) (lf 14832771277) (lf 110016824881924623630434348) (lf 3506535)) (node (lf 11745452199) (lf 1108007568621101254) (lf 8892402629997261095088) (lf 12482723847))) (node (node (node (lf 401425) (lf 131953475846196) (lf 401425) (lf 401425)) (lf 4228309023) (lf 122610245099727) (lf 3416479)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 1646665) (lf 131407143297191) (lf 3473729)) (node (lf 56628540137507) (lf 14966989007) (lf 62129856897071) (lf 3424633)) (node (lf 131953275027600) (lf 66526426767385) (lf 206716306915384) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ad62a48551103a12ec558c2c909c914ce4168aa7152a01a40328533094e1934246842b150f18945434aad8c4a202a299c5331011295e52b85fc8a6710ec54a8813154e20b40448087156220a455a85e1155e1df433f878d155a098431086231016209440b842b04aa09643298532956b2ad44164ab1905a2ac455ac59315671884412473f94261cfa558c5eb0112021c2f185130a3e2084402880f02f6089c16c865909e209d43ae86830dda0852557c22b0bf92ab604480870c7618842a48aab904a164c2f04aa98c3e20c254aca95154f20c4552c61f10592a8e3cb876a95430214041821d044a08c44038801080e2a7e05380e88e83272c3a04a9b8aee13b2340c3f915361a042fd4a9d899217a254dc39f07f2127254cc93312a12a4604a8a90952f09341074a9580a6015c23b848108ad29c61fe8a709527092c053824c95230ad41e34a8f94ea17a2546c16b09a52a2e29c825a9513104450d4a8784aa202a542c54909a11c3e38780629507103430d4a81900a29fe0bd84ee94fb0e7c24e46eb8f021baa53dc7810eb529e6260853e94ef1cc43a486ee94eb005400b84ca94e705ec402498b8fa61e84261898a94e3090c0a485ff093e1a06340877e94df143c28c8821104e05ec536c1f7032d29ae509877a94d302cc1e94a6783ee170252fc6890e52297a532ca0d1041298e51084d294c325ec2694a5f94a60f4a52ec2430bfd26ce1a384388e0317cc4d946878d0e1c0249bc9370e9d296e1cf85c494b30b642784a578456202252aca1d1001294e059880894a30ae42684a4f84ee085a4b3c43b12cd29360bd84f094971b9c3cb86b29493101440949b5936a1ada523c54b09a119d63c58674948b051c34ac69500c5290e0de81b90541290616c839f0b7e1dac4a3c797128d28fe0a0827f053d28f604c8206947705242504a3984ba0a7251bc3bb04211a4e11b825d040919ce34980508ce319cc3384a3585b20f42519c9bd09a51c7e3c4871e94630d841ae84de945f1674516c1850a0528ae00c82f10a02141c2ce8186945316742f14a27880a2362512c78f0db91b9628a85028d531b9435485fc944708dc2ff4a2192f617ea38cc7730e31287e25c84e2943b029c1084a1b848e186250cc2470c2d285e2c9898c8f1f1e3c3664a15937a080a396c7810e59284e3cb87289423107430d4a0f8d4a1d9437a4a0d85b213b2505c4bb0bd1282605180fb0125281e1df82108d531a1c3c3467d80c619f43544a058eae1e5c3894a0381f610e2500c14901a127fe15382f693fb03ec12d49fb8ad6018236ac6870da91b3e3c086ce93f30b2426f49f7926e1b7a4fac9df0d9927ce24489f18b5a195a4f7c023004208224f6c1e500ed27ae25186818d021d0a4f4c5130c29279e37d89e58f1e1b724f1c46d07c5278638a89df8f1e1d324eec7850d771d2435d49db8592138a4ecc6e70f2e1be24ebc6810efd27563bf87810df926662f7899893a71e0c4e8c97109dd1b4634186d0939f0d0421c49c58be627124e6c5990cb1272e3c7878c9393101430d49c789060fa24e2c47708020f8a4e1c4490865270634386e4937f135c4dec7510dc126b64d6830a93771dec3cac7970f2926e64cf877a936f1dfc4dac7810edd26ce24083e893631c643b987828d931de436449af85920caa38dc50f0c291a16342871a935b1c6434187830c0526ae20c861493530b741e8837709d91c3e35187790e1d269e2fa82ed08060f924bcc9790db9269633386149347099410249a1844205ec10484f10db6267e3cb8756933b029c123820c933717ac33184210c31266620283e2932f138c27083650ada01824c7c38b131d26562d7838b00ed264e0d68546932317b42f4498f83d201da4c6c5eb0cc2195a4c5c4c500351a86350898991de188447a4987850a09524c2c57711d9260e10f81f702f605ac277898183261d5c3cb86ca92ff067412b497d897e17a24bdc74d12f31e3c3be4977816e02d44b54975842a13bc4b9c6ed12e31dcc3ae496b82fe060449dc93b000d256e2f982870916197a350c8f50d42256c0d581ad10361fac3dc861f0c4623dc46d83430682006c03b80fb12d525be12a813b086525963c184d10ea31a0c3a8495f8166085a4acc17b04291a864ac895f12b606ac0d2881b0fd61ee447a862311b603e407d80f312ca1a844a88061086225b61b3853e92cf0ad41e4495f92ce10e44af496b850e0952299c5330bd1259e4ad81ab12ce257a4b4c6530bd1259e40d87eb12b22596243848500ed258e2f8895d898217a24adc25912b603ec4af495b8f721fac4a8881b04a604cc4ad854712ba006c4af834100ee25860f2815c92bf236c31188f492bb206c3f58343067e236c03b8629050a23da4adc13310361fac0f480770b52256647b89578c3e23d2350c5ab0b5201da34ac6a10cef014433b869492ab15dc27746718ce2001a4a9c4c7068615124a8c4c70992006a4a7c00700a219c43c48692929b08544a5c77b12931e5c37349478eae13b24a2c34112871214218494185da0f7a49fc2e3127b0cf4159493b80c619d43c586a092731a8403149378d021e4249ac2ab055214fa499c0a3042124c605383c6925f08ac301492d924a180a495c0a7041d24a61f583c10592249e49388cb07f222d2493c3ef07e622e2492c21d0416248e115823710d9) (q (ReplayFast.packedGroup 6 0x5ba0b8c02302e1060e019818285bf00d416f42bb806a0b82022c0250575007e00f80448087007c02143a181020e82023c01f008d0d86044836093ff00f44ff42fd807a0bf217ac03d05e90be601e82f885f700f417d42f7807a0bda026c03700990ede04483b6876302241d843b581120ed21d9c089076502ae01480aa83fb021c0fe41ff810e07fa0a7c085029d054e0428152809300dc0244155810a0552025c0370095263e01e898e818300e406040c580720312061c0390185062e01d818a830f00ec0c340c78072031a0a8c08502a1062601d8188859b00ac1664aeb86ae2baa59ac3f714d12cce0a4823505392cc61a08430965f0d042a24b2d868213042d2853e8f030d041c746df8f021b7a595c19d03d52ca609a8254964f158c2b28060964b0694129469f8d3e018a591c5f308ee196a0e9c1d503a60852590c09904e2081a34dc0510e761a6a58fc2b506111c5e3c087170619283e50780628ceb19d4003470b8ef21c2a58ec1cf039a085258dc095040d1c263c58708963305641294b178aea197a58ac17f09dd2c4e0d68252950717bc5414b118902197a587c6b3019d2a8e4dc85fa93f716fc3abcaa30ead15c62b689fa8adf15bc02f85708daf018c34f86d68e1b1e24386428d8af613ba145c28d00e20a2a586c2d90bf629ac1eb4b0b81660fd41ea4b098bfe25e41024b0788be1284582c36d07a12c0e1cf85770a9a16fa580c5fd137213c257fc26111550d861b083b095fb089c57dc277042925d60bd897493db00ec4f64af98b422bde142865895eb00a401583c695e710141e24aed82d62bb45464af18fee01da577c13707d11a7e3c4869e95db26f41024aeb85520d1a574c8e5083222da573c02900560f22556c66f0cad2a862f586610c2929260fb85c48c0b18142f4467f8112020c16782d90cfd26be2a884d0931720b4394861f0c4a20c440585eb131617a24a8c5eb0cad1e3620c89ae8e9f09dc40446e78f021d3a35bc7810d6d015e02b86e7149220a202bc7290dce20a44168055102617bc1f187a10fa6015c05d85e912a22aca02bc5ef07c601943e9806900ae0304048862510161b743c685e894df1e0438b46e78dce204a4a0c40312811b9e3738aa68eff12e42f4477381460832378c7030de11d7622487288dcf17cc39486e7104e015403287d300d2015c53787830ee61d743bf85750b32164c41084ed059e0f7c1f48407018227ae00b809113651dfe02a882d155a2b2a373c7290892206c3738403101e0e7c203880107d610ec2fd89eb0efd29ce29e825a936326c418446e7905a1b9c410862115be20923cbc5f50bd11b9e4048ae7015a015457583df15d220c455085fd0ef629cc3cb85750dce197c13a821694e70b3c539880895d30b3c404857b15d229ce3c187730eba29cc2794aeb95ca20b2574caa10bf92b9e416805507c62b962f98aa895c710b412a4a6f94de17f24a0c5f512812a064b8872e8eb720143ad87810ede299a3adc75b15022022570c7710dfd27a62f689e894fb0fb453e4adf8bea257256ec3ff0c052ab60298aac935f14744d74adb94d6180a4d7c089010626ba3b8c7730ee12b661f68ad785b20e7c1844ad58be217a2569c73f07a12b462f983de959f204c566c5f30bd12b2e2f986569593152c2694ac7816608a4534828114ee085a351c6a300c52b062ba859914c92afe25d84e4957b0b641ea4ab58a1a137a54fc7730eba13b254cc14909452a561088806950f08f430049eb829227aa537caa11011252e10b894b0bfd1d1e3a4874680a720b455f80530c8e17a4416898b80aa1f4c3d08ab312a21e3e07d878d88721d3629e82588dbb005c07d89b28cff0c8c407405380aa015c029867f0cc217ac331865f08ae1b7412a468984a614e42f4467f80aa1f4c02b80530f4220a43c68665105a206c22b8ab30b26197c2f385f30be2094c12a8809102620840d6842d01f608ac1f7801b0a7e17fc2a485610ef61df440e86890cfe1d5c3a684d1056a0acc40282cf14991e3639484490cdd1ca640b862310591b7607d85e900d2019c3e987a1131625442d842138be60f8a02ac809154e2a54034806500aa129c326848d0856084a299c0850106091c20e8a9e84272a1c4164055952a204c5538ab5105217ac22c843b1582015455e861480ab2b0421d8459152a204c4168ab510522a9c2f58533104e019c3e980550f42084c40386dd04c2202c3118817085617a412c815b153206c236ec5eb0426201c402822703ee1ca43c6867f0df61db414d82750cb215d436e85c08e5318ec36ec55114de2072109c26b043e20140fb878f040a1b6c36e86890cfe1ca436686fb03260a6c10983d28f1f05ac3c7881d101e143c410817b158b0b641e88ac38e5e1a0e341875d09e12b0621d8a95102620b455a8829154e17ac299882707d6185430c821d1586200450d8807100a09ac0fb878f101e0fb4560478f8a2e1474410881d02f615440b5863b03261e3c3c64ac3952a204c41683f11583206c2248abf8c46205a537cabd0c2a186450d851d043a2004407880514d2010439986d514dd2af620e84151002206c55dc14914d21cfc24f4ab98a92138255acab50f1a19fc3be8a56956f193c29f4ab5954e10ec4168533104e11643108623104a205c238881b0d0229c44078801156a18ec1358a1d100d) (ReplayFast.packedGroup 6 0x25e41034c25819e1a943994c238aa216fa610c311183f0a9c1664c1d88920f1238dc5ed0e352b260b58ac8983705ac0ca4c19810201fc2e147278e4e02140448055096d1c9e04280890969007e34f868b003d01460288726943f0b242888a1e982f104c224894e982b17b4289861a85770fec15d4c13847e052414f4c118552303e1ab82cc981b0c3c1e44c0b8bda25723a0c7410945302616c8308980f127409084a2980b0b441e84c03828e042424f4c01812a0f225ffc40307811afe20383c482971afc0a547d188461f425fec39f10ad27de4fb820696eb02045ba47dd88461f723f0c5ed0fc12fee02580e897f310644a74bed97da10c25fbc56109bd2fd6357809a97e709745994bf187da0e7c53e810509412fbe187843697db04d421b46bf8d321afa5f5c4a10696127a187c10f011e02aa15dc041061a0aec1874a3d82f625364a685fc84c7098c51e4be980860c325f3c24f168a2ec25f2c55d0f6d2f8e050811897c30d3434a4bdf86aa0ec25eec26102920a725edc807001e004c008873a97b30fbc46c4bd787260b541864bd58246047c0674bd3824e117c49c4737888e19ec39b4bd180221c125e7c0110f112e762218b9c979b022c1e94bcb872612825e4c33b0761253e16483c082bf057c4a74bc7858a0f0258dcb1b07892f164bc85fe978717b42854bc1897613825dfc159035d2ef636681929777007c0ca418f831e13c25dcc40d16f92ede26481a30a812ed612e8bb382820a725d8c62b12412ebe009800f00752eb625d856909c92eae020830e9753154c1ce85be974f05ac354c6a904092e9604d86af0d452e8e1c28aea8ec71644280455f8abe01443b142bb85460aea5d0c4050bde1852548c9df13ca135c5488208887b10f45ce4b9f924617f25cec39909392e6e11b85fc973308ec2ff4b9794620ec25cac16704092e4e0fb87c49723243c1cf88be971f0e4c34a4b8d8a3213825c5c5e709c52e26355809a970f231c0fb8a5a970b0b141594b838efa248c2ff4b818a26185a5bec5ed16f92dfe13b889c96fb145c30a49d1810201f42504817884618623e0c8170026003c00886f68e2307dc3e04007800e1c423edc17b13a1119e12e87da88bb2df422e88db08ce232a22ec45d08c223225bec8f711b2116c4744b7b833e150a5bcc4890916004a5bbc37f07120ca25bac39d072e1a5218bc317063a177a5b9c6210ec92dc605983d6848b2dc44298245106d2dc6118822f10652dbe44a854f11212db62b88061059613925b5c1e303ce05725b4c1850a152d9e593853e96cb189431088aa96c70e241c282b296c300f401c83e496bf04e40624b5d87120bf25adc62316b318844704b57826a03f25aac54f09a12d4e310891496a313443904b37966e243c2a788fc969f0e7c020830c969b21ac4868a4d11392d2e1c685b300e2123a5a4c06f00d6123a5a3c5c90b9e14fa5a2c6250c3e22ca5a1c4c70bd12d061e98a77043122e65a088b907f20ffc42048b991720ff441d4b4191e6212c1fd88c2967f0b1c1914b3d857e0c8a3f9c7fb0fe52cee2618500930b2614477404b8106012a59ccb3910a608a44194b39847e089c41b4b378a9a154447d47e991221fa443647fb8ff6232c1fb88409457131c264801a93470f1c08b83c08fcb015422787e48fff188c31288a28ff70fbc1fe883c8fef1e2c1f787a48feb0aa416087ea8fe723cc46a83f110951fbe43b887307de22023f6c03d0076142a3f5c53f0f9215ca3f4c16b13451f9621484510f9201823f1c343067610a416683c08fc310643eec5170c351f6e11987d982d608123eac277044e0a6a3e9c34305651f4628e861a8f9314fc0e285468f8b052411f82a08f8309dc113817b042a1eee4ec829a8f6f05a426947af898628aa00dc7c300351e963d987d88f431eac3ea47998f921f4a3c5c7b90fa11e263e287988ef31f343c547658f821e223a4c7b10ef11cee3d487648e6b1e8c3a447318f7a1cea390c7bb0e691c163d287308e071ebc39046f78f6e1c12363c7a10e0501de3cf86f6806f009c01b402d8f3600b2026c01d0d8d012e013804c8093009c0244047804e012a00fc07b003d010e03d8042805f01ec023401f805e007a021c02f0085011e01780468027004c03b4011802201da007c00f00ed006e3fa801a8fb31f9400d47d58fba006a3e9c7fb00351f463f5801a8f331fdc00d478b8ffe006a3c4c7f300351de63f1801a8ecb1f6c00d47498faa006a39dc7ef00351cd63f6801a8e631f6400d47218fc2006a382c7e900351c0e3e9801a8def1f4400d406d80da006a035c06b003500f601e801a807700ec00d4037806e006a016c02d00351b1e3cc801a80df01bc00d40398072006a028c6f700a1001e37b800680c71cec03146998eca1a6233dc7650cf51a463b286908cf31de433c46c58ef21b12357c7790d5d1a3e3bc868e8d871e2c39a46bd8f161b0a356c78b0d591a9e3c486c68d4b1c0c35e42a58e920a9234ec7490e610de63908378854b1c1415240638d4e018a34cc6a500c5014634e80508d2f1a5c028467b8d320142003c67b000d19e633c8006932713244c94b0d87e62c32515c013145525de018897692d700cc4b54a2f8aee28324e6c5f11399288e2628a2e932b0fbc51142e1807a26520fcc07f03f1052e03e814a8137008404d416f8046))) (q (q (ReplayFast.packedGroup 6 0x18212bc11104ad2e561108c5295eb0d941664ae7883602aa507cba90ce51f3620d80e08f870d5c1a247bd8aa2134a354c2250d511ee626085f10a151ece05482108f6309ac31d47ab81620f4c09080ca8f5302cc06547a38a3e107c30a479f883e2df23cdc4c10b4e31c237bc5a30cb11b5e17b83e88407283c14141f383e605a40c9409984e2026410146c9856e135a358c4150cc61862356c45b07a519d6218818d871a14fa09fc5a9090a197a02cc65f0b92196a006c1d1001900a60ab8204801b073414d400b8ac22afa004c66113d1000600087a900520842000c0010f9a003400580091905009e0fb801d873e170a000c001003a1e8c20e8af480030024006800b031a1c0c3d58c850f6619d43dc801d0f46087c02c8029004e1e241f785ff0ef61e1c4a48687000204fc13a86ad0dee0382356c009001a002c33a87b90f121eac64287b307de087c2ff877b12921f0a09fc7ab0cea00743d1821f00b200a40138217015a04fc070468d815a2b9a133c26717290a5e1428252809f099c10281b9053500063d58c850f6619d43dc800d001600243c483ef043e17fc3bd894917c2284c00e87a30f3e1e6c20d87b10d6209f43de804f000202d410c83d307aa117c16c86c90d45013e1f785ff0f0e1a1c3c287470f061c643be89e50f3e1e6c027868d191224e2027c79f0f361ab414b8bcb0dae013a14bc147052e026c103404f8d5a00340058009009e026c103826b0f31013e0278269040e0a840848c7303f11ef6100824b0d6209d46458009001a002c35882750f5632143d986750f721e241f7821f0bfe1dec5098949043205ec3de85f107a6116432d865f0b3219ba645c67500120034005818d0e0600743d180590052009c05680df0def054409482548d631eac64287b30cea1ee4006800b00121e241f7821f0bfe1e1c343877b129200743d1820100b200a40138217015a092c06f813f827e054409681290ded1a461f78269028e27520c6c7ab190a1ecc33a87b9003a1e8c10f879f0f360034005800904ee097457a83eb083a106c3c487b10bfe27543be87830ef61e1c0a3814113ca1c644a48687040a081c10a82170536022c0c68b1d01361aac358869f0d2232260218bd69473164c33746f78f560034005800914721bda643c407078d321600e87a3080e2bd2641c61f0f311b263648182990307a41484c7f83560a1412d4be1843e09fc05b821682bf059c0af49d58bfe275414e4ae7827e0382535ca6b146928e610f827714711f0e3d583cd043e00340058009015a031c0988217026e09dc37bc2550e0519d600e87a3001a002c004841718fd00ae09580c6803b00743dc800d0016002401580290cea1bdc22483c88ceb003400580090c461e6200ec00d001600243cc800d0016002433a878907fa1eac54387870d0e1e143a3877d13ca272c0a4821f04d62c841028b33148609f413f8ae702920ff43cf879b003a29c431d84a306de2f8233ac7ab190a0a043e687ab190a09fc13e8009001600343cc826b19021ee40a4821f15ea320c1f584190f661ec433a874315ce128c24f8621073e11643b28a170f852f2e22f8bca8ceb02cc3cf879b003a1b7c375872d1862081410c8c3302ae19d45e9893905aa2dc2642c009001600343cc826b19021ee40a487ab043e0a7437e8c830dd6257c3d94c83880a2bd2640c4150012002c0068c7f8f3200a460e86230ded31f62a8863a8de7061c285467b8cf61bca63dc949043131e62438430976b05ec11789d393a617f213cc2791769103e20783e298ef07c40e985c098eb11c432d4a7d88b629f2639c39f094531c60d5854095cf10ec5734c6f85020852530c16b14c217f2636c13b026a095a635c5010a0e16740c34c6983ee064a633c07305ed3196259860d095d1f560fb87d4988705ac0fb8c430dfa0a6a569cad314f9318e2a8801a98c30e1421b412f825e0542136c55d04da18ea58dc401078905b60b684d2958715a42b3806095732b0c1ea429982f602cc16c804116161cbc39986d10d4a1bc40cb80cf0532086a49dc51f0655181e16d82dd1275007e30485e7003e240c55c86068c1703cc21b4607924222742f6890d0bde2364305821d0c0e231c16c886b02f613c458d875898ab15842704b1b84d6272c4f28c551635181e00f89030592181a00fc607056a17b42f788d9043a007a62fc3af0651317615382fc98b70fc422f8b7098ab10ec31d401f921a227441787fd10d605ec0b584d70e961d544cf89490daa2d342778219032a0b6416e81d3016e02cc00f4607913a17b448686090c0e179c10e892110d605ec62a826b040a1b84368897109c6240c57685490aa2064c277891b03da15d42ee4c598166213a62ac16b18a9315e0e2825898ab138c4814c5384d62bb2628c2610e21313e2df89b70bf9313609484ae989705ac6214c2998521342624ca67188f277c3b6414384de050c1504c45842e30d413f869e98871b9c2694c41825e053a61fc6250d42229261ec81b0022003c3c5476389821d8a093c0350cee049a61dc401078130e609880c0986f130c2628764824f0dcc0938938986b085c0e8821898670b441ea4c31812e081a617c011002600e25d3c23b174d30b62c8850298570f941c489fe87ff0ffc1fa88d498530ad41e04ab585962ad2600c2b51801309e04680aa92f3) (ReplayFast.packedGroup 6 0xc2a033c053103a20140338079104201a402b881b00a620743c6880f00ca20041fd804113160e7c0cb8a6f17560c3415a867f192e204a0cbc05710360e7c093c76f149101e628785ed0c35019e40280651002014c40e878d101e08740338519104e015c40d839f07f6010403c879d024d019e10e80571036014c40e878d101e2014032880107f6010403c879d00ce209c1cf8127829207dc524876f0eea1ddc3678a6f0e8e1a1c0cb819917560c3425184a105420a7c0a181d1037a0d3c093453380ae206c029881d0f1a203c1fd898b01a2033c04a80b315e6204a032c053103a10740328069904e1464033caa115510196034806700ca14cc5ed841d00a620743c6880f1316015c40d839f04d608cc524876f0dbe1c9c1e2405380a62a943a7883084e719ec139405380a6202a529c41b0789202e416806700ca01a45ed826b105220140b58a948f9f06b42a0405380a62952083c7510f0617f2029c0530ea21e0c552883100ae206c083875b90521d3e2f58cc2820f0ff42fd4053954a20c402b881b020e209c416875b0f9e198441483fd0bf6090c3c3868700a6202c3a78bdc80a72a94418875b020e209c3e786611052015c40d83fd00aa1ca412180530bd2294c6644a958d5220223e7c82d154a20c455584d28eb70324552883100ae206c0a48cc30be617ac409880910521fcc11480b30bf61e1435d80cb012a2a546618057103620b40648aa5106217cc2f587f3105217ec3be89cb101208a4409875b0f62134421d8a528eb7041c4138aa5106220b455586611052015c40d83fd0bf61e1c343877d13ca090c2ad855d029201e43ce816b04d62c8414e82a10cee073c36c81f8820f015c2db8aa510620154083866f03ab17ac2f4410783aa2084083882900ae206c41683fd0bf61e1c34387850e8e1dec4a487830ee21df44e5855109a21ef43e780790f3a05241218a430eb6203c6178a7118fa128c1bb826f101231dc5ba839d0ce604946224c2f84860ad402b881b08762ffc52988128eb7015c40d85fb0f0a1d1c3c187710aa22a944188a51073e296c62784a1094615d42be8459088a30bc56584631025041e55288310bd60754410882d0aa2134415a805710360224041880503ee20240bd8107101e1064191875b059e15d427886590ec209d43438c128f8b05640c341d5954a20c42f88cc2820f015c40d8149073e0fec03c879d047e01040fb8a65032e1b4c36886cf0d761a1437f876f01a22eac18687c5182617142e18107057207040ea8126959f290c269415782ae134a2c7c7690b1d298e2a58a628dcb17c42cc86e49567277c2684a65808208fc0a481f7073e12843a187450d9e29bc3b881991756133c52d4a5f86a60d342514975848217f2403c227050225d23aec5ef0bd1021615682f680af2a9c41680850eba022402b880f082632cc2574727812a081c053880680af1c9c52f8aa51062198c02b882907e617ec3c18971198617c45324a5f905a2acc3938a5f0cca2a9a52fca5f159e20c202bc8130802015a567c055198e2b3a664c5f31025331e393866310520fcc2fd877b14261d7402a8089010a17a44b186451042202425782d9082e2c2c4004a5f904e1c9c02a863d0af619a452ec99110411fd616287f48e4f1c9c2008813082a20a420b8801011202143ae84b308b20fac52e8a5f0ef530be3e780790f3a1cf60f88c2e8cfb15640fa85c080af0224042881300ae11dc25744698cfa1cf42344cc581f610ca661c0550bd10dde1b783770b7d33061a18430997f07dc1504cbb84ea094a551c94912bd0abe15782f68e9b0abc17e41bb83760a6a02ac05510591ca62fd86c792f6135a29cc3f3154628ba02ac74d0e5201542f3861f106232ec31286211016209402984c70cae1b1c29c8cbd81f6096265dc4c9156509961328206997305ec4044cb792f630a2535ca6b0bf532d613582069967019c032806908e232c2028c05107411d363108825098e1324363806700ca01a431186250f82202c07d874d086d32c631187c0995f03ec21b4aab8112021c2a4854f155532b615582cc99571544629475b8eb62082654c2ab15e905d60ba8c6e8a13179c2844ca7993e1dea652ca1314692eee05383c4946703a4073809f018d1bde1948c5d06550b0e2b382c30a7e0e2c159468b82d628cc23346078be21bda0b0c77b1292086405a80b3042a048c3c189710da213bc16c81d30c0e1a7c0b0868b1775303e49a8c0e994706b42a247698cfa1da24b0c4c912c2094a650c285035616ac32f85e70a81327e50983d0993b091c0244c9b83ee17f44db85c09933120c07b8432992f10141e04c95875e104c2564a518ab62942649c8090022003c00987a0992312f425f87a095f7112458d402591622bec44d4023804a008c26a4c8f8bfa25ec5234c6198c210ca646c8010022004c00787349917087c10a4c8998e6085410b817b01662112642c85110f621b443f871110dd31ce4ac88ce985f07d434a4a53856a0f241fe81490bfe1e1435d809514a6032a5e5c2a307a100060008c2e958700045614baf80022eba5b6c00116d901b6000806c969300045a44b6780022d9a3f2c0010fc901ae000806a8073000401c406f800201ba01dc00100752d860008b60807b000401e47ed80021fb22b8c0010ae12c9e0008b26932f00044cb40618002)) (q (ReplayFast.packedGroup 6 0x3c0098a3d12be1cc42fa8d0c9a670a4412a4d3180c20cec5b34d1583ca0a42387c1310122031a1bac16b046606520b0c0111a29048e0bd878312e213bc1ba877b1292058410c821503a60b7c091870e978b31845758436954b0f241e0809507d62f1410341d78bc2075c5524d2f88b60fbc1e84d2d8b46197a379c4b90de519fe12081f70cfd34ae0538c868cff0fe433f8a5a9a53131426187a09a4f02ec0494c499592152c6244b2188062c82692c1650ce1348e1e389a3015512a625484a70781338e2d68ce29a430d0c29f4d1f85e200f268ec26b0539346e0f385069a332a443be4d1783b6178268ac00f00261de2689c5a70b4a00020e3c5e30bb6071c0fe4d118d8a1a5a687c2f105e6003c01e4d0d8026003c00887a49a1701540cb84f707d13426337865a9a0f018416583c09a0b105c66483c496f32de41f44bbf88e62efa681c2250c01340603a807300c203fc1a08cfd19ff07fc2b781c899fb175c2e781c899f710cc21880f3067601824eac2430292275267cca191436108c29249e78536279c1024cf78bde10141ef4cf58486211a620c4b7188212b2679c62f0c5a228a678c4190a3e2a82677ca3f16e933b60fb8c12835306a40084ceb8b5e19620e0c20b152608420ddc1c1037505d6113817499d306841294ce78b2a165c0074ce599ca131c264870499cb14fc2a281e30b2a2f4264ec09f14a5014e0298c9c9587014c5614b6d80a62db25b3c05316cd00460298010801f014c007401380a6004a5bcc05316f115c60298570964f014c59342e180a60b824cbc053132d011e0298046931f014c4c7406180a60182671c2eb0a0901560298055001e004c008803d0a0933860298451089e018266fc45b1469337612183f70c052af61f98abc846b08d46184cdb898a130c3c44bcf80a6004c5e74af180a612142438af099b30d941b383c899af267c5264b238bce276a1f3c4b1096a0d7c1d9431388ee2c8c56581e9051227b409683e7062612d2028c49d1806014266ac4c3098a1c125e8c05300262f42669c38719a310e43808431199f04444c54ccd87c62ca604680c0938304ec59446d5844205ec0b584d70e961d544a486d5138208540c982950409332e1e283c908260b32664c05308a611540304cc783ee304c4ce884c99870fb451a4cb9889e10da563c2810c8111862308ac69967328c654c9210c4623a2651c61f0c52239a64fc9190c3e246a642c0530022003c0098702986f14fc61b85429887179c328853e9873014c2c98b670a86196461bc4c9185f07840d7475f8ebe1a741f6846114692a0616c83f5145e2a041eb4c0187060ab41a24bd780320cfc0d84bbf80a60cec030844d01da10ca5d7c5af0cbd262e098898a972b044c0a74b8581e609625b4c1a50a812c8617483de95cb01cc03a829095830e5c2df4ab582f605fc0b7439b87360ae41844aab8ce631dc34f4aa98b3e195a024c05300912a9e1d984ac954b070c0fe4a9588160f7a4b0c34301f625840364a5d86b20d1a52bc21f149d295645688a710aa202c4434a45914e05ac42a47e98fd2214a4f9c86f04c232124f6c137051126de21c8431022203f24d8c8ad0aa2229a4c5c09101f9204e029865b1026195a496c86d106a21bc418c22904ee2f72000c053001e0002416c1a704a50d561bd8355076920a605e83e2904f06ac1294825891220862d48656903b07a42d8481b80a60044009800f0f31204e09b898e901f2334469885904d615441198aec83cf079c02ac05300a9202e2a88b9490130fd414c42c3898e0b0a111c22312bd1426029810f00c114162848504866308cc6214299844e0a62161c3310585201611d8a608feb0aac3fa42678466099a400c56b15691f761f68bd68f5f17d43d747d58be627ca3dcc5ed0fb91e762628b688f1b132465146b18bd61ac23bbc5a30f71007e2f5801e8eb712f45c2474f83be2efa042c3830109136e26d8ca88e4f024461c41d1898230da0dec0530022003c0098730832f014c007801300221fb2041c09f0125015e02989ec80ab00445d7405380a6207402a880f059206f202ac053103a015402b819701062e34414408984d6021e10f82048107021c0418812810f20b45548057032e014c40e8089010e295c3c1897103a2177c286882105b213c452b878312e2014c40e8057010e065c04481d10bbe20142868cb910410746560805680cb0a040bd8c8a80af2a9c3ad8065104a258c410882700ae206c1fc839f03a20ad402a8acd10260b644d8892c80cb209c032882c8e2f050452240658a9a019233fc9b70c0519ee11b826b161114ce00a80aa83a3014c40e81bd832e015427241978a9201944164083954e17cc661407984c21f52033c2811915019640280651052019c4108809045e17f43c1897119862934404822f0bfa1dec4a4817b00f22b944094079859e014c40e808901060b6440782c90646106c40080b30431019e029881d0c3e20c42f8862114162092032c80500aa019c0328a5c80d30ad42714065880a204c02b881b00a620743c6880f00ca20041fd804105b201a4413839f0e2e065a034c4051026014c40e85190f1a203c16c8065100201044c58057103602240438149047e01a441886610bc615d4276875f0d7614cc404406980ae206c11f814905b20fec0208461193e1acc38980d11802) (ReplayFast.packedGroup 6 0x17ac6b481e91b9135a62f58ce108a211245db86570c1e372c09b8d689afb09746be4dcb82a20a240748c3700da031421680929b8b3384224866f1b8a07a43288dc9851204cc21c85370bd127563f98dc9116223d448e8883109a09744ea4dc98fe618944528839115e21bc13589d49b8b2edc32b85e71886359c216828913da31826dfc28f0c5e173418c8593126a0efc6708bb71b920a244f68d6982663186049806a8e531fcc6df86fd18c237046e285fd0e5235a43be877b1b4627944a487e912be31ca6e4c59303c2076c6c985e09b8f226c485891d147a21a26e2c625115d370631288a69b7f1bac4eb85fd10ce24244ac88988b9b0d8c60882cd08a210e400b85cc85270a3c1b18c21052617cc24083df063a36fa149c62f051e370409d8429186e0a4a6e0c62f051e0d8c6108dbf063a0f7c1f085e7026e359c1494dbf982211441dc8dbe9a2f07a468b4dbf87c2262c21c4dab83c2076c0e44d7d9162226c48589190e2221a2641c81b15e2004c008800f0eca1c843fb854f144328842684b9591ea0fbc46b47558eaa10e2598c07302662bac21c47558222173609980fc851f2e546d5828f0eaa13646b382c51afa25a42e68db5181d17364b48d67198a33ec03781a50a82072450585cd09f216ca4b4c96919f606942a0865114151d563aa8d7d16620a42607cc830ef11d566be828f1b822cc46da8dab172a0ad43268655090212142388c93126a303c6ca8c11063a1c8461e8275103636fc3c4851f00361c142a8880b09a22f6c3aa8bbb0d0e37126dfc81b0e4209d46df4b31851e36ac5ca81e1197a2cc26e1cd51123537066be828f1b562e546608cc5086201b4390806f1822206c6e0861f0ef137065ca8dab051e3314660806d00de35f440d803d00720c741f08cfb034a016c01b843104ea324c6e085e70a6e195c6e187550ea21a1c3c18aaf0f12285c331860f14561c1461e81511466371667687349b8730a42a88cfd003537066e08540985f147c28b85b2981f150c1288436966307a449a806c851f303c6be8dab09b2359c1478d7d1b56303c26c8b9512d2359c2198b3101fa016c6178541051e370632885e896632cc40074c0f9afa303c1444dbf802630f400787f70e5217ec3be878713be1a1c2688551003617840f6870502d62f6c5dd8c130e6936262188433182235846cc4c0f972a36ac0f48c37126a303c19d806d063a36241e24dbd923e36ee30f891c9b13076c0f08d88986f07a45bd8c369b732dcc3cc4db7998a36942184db5801e0e146574db3915e189448e4db1915e18ac48f4bb1976222c2639c88b18e621626c4c0a11b1136be31588a09b5b24542a6891a9b5718bc5ca8bc501f6369407982511afa36ac14881db00da0b046c44dab850a250c6d4c0131b4f2dcc40d4da595d60aa40374da3948a21ba4f0c9e11755368644e82251109367e051806c9b3b0c446cdc2a705e9366618e83c49b2f0aac2f44d9586320d741d84d938bae07224aac17b12a935ee11b821f113135860478d608c5f2d94458862f122535ce458888308ce21a25cacb951afa00446bd8d729b2312fc6bc4d8f84d621e26c6c51f0bc20d741664d8b8c1e082a6b9cd73172a35f400882851add36260e480609ae72e546be801103c2015c6b984bf02b9361e46289131216235c48c884d113636160598a809b070f6417a4d81918a244c48588d70a7224626bec13b026610ca6b9cd7b00e235cc18e8d7c9aff08946474d7d802a2f146b083c49ae701c400c8015059a017407e8bc4966f2cdc6b989009af713246b34d7983ca35de0d3815c9aeb0a1414380109ae7244c2a589189ae309142fe4d6f9a2a355a6b6c97510d535ae5a2862b116135a64198a3d106d359e0f481e10a813596435891f110a08ec435890d123e28f444e4d63968a355e6ab89209ac3043c07e4d5f924e230c46a83ed11e5296646c890d14b2231a5cacb951abb01d403982889ab71d5c5814d5390f621cc43e8a2f10e1318647688a910f62fcc4224b9580ea2e5463082511aa612fc2868d469aa72e5400c8d530a3e0b341ab894315c9335e463886b122a248448188d9121a227416c8b5519ae1d2a6acc4d716aa21f40b588629aaf187c31389129aa72e545728c6101e601cc00c848512860ccc1c1837b059a0c7418f8ad11aa6355633284ac9aa705441e28a931466082c1874d0183fa19ac2f04b9580ea2e5463082511a9e340425f8d469a032e546a78c6101e6094429282c71a0135364628d4d12311b56480890b10d2226c36a88829aa321ac4818885101622726a7c4c51321353649088d7122623d4485875f145d352e48382d9118135261288d478316057268ac61f16a52e565ca80731a8e12fc63082511a2a0572680c06100ea34026a3cc6101e6094403a852b058e34040304bd991ee2f6448f4d0183fe0722523c8cd11a6291c4684b95972a17ac4be8485172a17ac00a8c6104a203cc2188333070e340432b4d4599da350e3438754972b2e5425f82c91a7f2b542944b95890a2e544f88522996f34fc44049f18be227c25cac485086219bc242807300320ad4199834106f60b342098c1d095e2e540538d3d1a7e32dc6a0c9191226240411b8c8e996f2cdc31088fb196e2e6a69fc86d10fe21f443c822b191d34f64888d3b8c42247269cc225192534de2fa83e49a6b)))) (q (q (ReplayFast.packedGroup 6 0x14ec6ec8d4700d6024c10780b9049928f63f4806b01ee10e409c80928fd313240d185448cd72754335853d0bc2070c2a08c61042202b45f3828f0fd222ba4eac66b13aa16546eb49d5976e17840e181fb0a860d041088d448a7b03b407b8d9300c10626394862f107a1454188831d031214f45f68537078a28f424189d4947b10cc087898b07c2275229ec62f107a0c7439482c71bb60f120c4c62f107a14540c485750b2e339c2ca8bd1037a2f3c5da8c92831318bc41e85150e520a3c18e81ff058e0f1441d8341168e374c264853d147a30dc0c4806103f607aa6edc2b5168e37665f388af114e368c49186c78d8e17f26ebc5971ad605826e9c541168e06a469f819f1a8b30dc40d4d3f80c206bc050806c968f02a40518061176e35ac3bc483b886220ec21b483d9822149c2c88a788e5318bc69f836318420b3418c878103fe20f42c98ce1176e0efc1478729090e10a45bd8211186d1ca6317836318420b3418c878103fe20f41dc8dd10b2633845db8449077e0ad402c865d0bce2d1c2a0842d033e084461b806b012602b405c87e916721ca44578277113130de0078bd1190a2f3c5ed8ba78e4209845d347e992462e7c3be877b13be27944a48c37149e1fa269fcd3f06320c7431785931a8a179c29f854106760f146e38dcf8c8a075a6e3c4331b1214240478d93976e01aa6a2c1ff0c5e016424385930cb234fc41e831d0bd2132451e82c7078a01846b08d930a7a10da6a0cd61042128f61e280a501422ce439887050e061e243d08277147934fe0ff862f107a149a51ac8d7121628d4462483d8a2a13043038c11168d20ee09a8d6081d320f41f9883a81cb0874495402b81d21dcc01580e49a2f0c7418c84ac96df22445b784d0836b03f400a81b519f930de4538da309ad30be20089e2952730441668363086124b61de82108f9b0f14549820a8bef09ec45845cd82d6220a1eec485090e320a1c7c00f01f90a3e458891d10d2226c11782771b8d0a2e496887683ff07fc162828b03fe30dc59882ab054e0e3c15f828f03aa0a440f481e517861492147c28b071e07fc155828f089230dc59882a705520f7414886051a2d0f7614285f71b2226341c0801283ff0e3c145828f06c614840ff83dd09b2143c67081d51b9d0f760ff828f06c60e3c290828b056a3084166844908a20efc670831f0632145c0d283dd1b9e13242e6842d04b117362a181e9185e0e34501806e87bb09d414282870f0205442e6800f187a000440d8bd100361c843e6855109a2351464641ff871e07fc26c8b3103aa0a44145838f051e0d8c0ff84d903aa0efc22483dd1a7d07fe1478363071e148414582cd19c2145c0ff8d6e8bb31ec46e241ff850a17ac0ff85e9099606840e445218a32147c166438f8bb20b1414585d9186e2cc415382a9051e0d8c6a08449057e0edc290838f1add30de15582a90a8a359c49a8251087204ec61b438f850a004c24285ad071d37362fa83de9b230a1424280129a83176415582a905160a3c6708d35051e0a2c2ec82a9054e112415f8b311a8219ac68b82909a830a142fb80130baa0dfc4f885269a6b06942a245f7850a0a1c00984850b3e0e3a1eec4d905160a3c1b180751b2201b407d80930dba0f742f445d98bee17641478ce108920a2c1b18d3509b20b2429487971a8206942a084f91415350669f8291166304ec5984d3f80ea01c46c8848f0dba01b269ac28f051633842ec85f70a4635bc0d284c10a8213e42f44c67920a218c51e88948bef0a3c2fb850d0592136422485d9077219ac68b89d51a6a319c1484d1780ea365468b45f7851e0d8c1668515063230842ec83bf08920ee4145866b1a2e34d42fb8291026e03e409d8b310bd231862648c609a6b0a4409b813b07c132de2408dd1131e2b2a2ecccb70592136469f828f051632dc26c8ce11bae0a2c14783b9050e32dc164804b089211440a883bf0422092c0748b3919c2176469e465191ae220c44d8223109917661458b9f0ef62524142850d031613642f486510ca636542ec837b1b9a0722328c287050a09d42f486470ca2075c0ae825901f601bc38287a11a6a1cd265bc28f08920a2c228828702a233841df83b906c60ad461082cd063e3744143828504ea08446ec8dd3196d1e0624285a90f0132de2f385230496258c27a80e9196e2ab459c8d4115e1374e28a86d5049603a459c87f31ba606942e685930a860d0400781bd17a2324c51e87889bb309d46ec8dda9a832cdc6a085fd156718843be8ab311f5376e56a85229bb3145436a824b01d21fcc6e98dd7834a164c2a04dd39672374c6eac6211221374e2fd877d13be356444888f9147a217a6e8c48115a1373e6b381a50a8215141a085b29b9b094421c4daf912a153444b42939b5e2362145c293051527562fb85e885270a4c26c81d513a937264f9888293ab0a3c224828f1b920a4c16483bf07723734317829309b2359c13a804b13aa092c4f680e49b9b281c1474dcb845e28f26e4c29309b22b323aac01706861d52226c44d00c13716310887c822f045c1084dbf859214a26a9cd5310fd35a648988c511ae242c5178918986f0e3400942938c5e0a3c1498429186e04ec144429385260a2a5a2cbe7168a22c2597c4f9153917360d1801109922cba149c28f0c5e173415f83bf063e0c741498dbf1b8a) (q (ReplayFast.packedGroup 6 0x1de2395c7890e7601b4395872099cb136456a8d6e997f06840ae4a05921a21ac46388d9113a202442749e19bb628146b447cd8f121cec036872100de01ac395c01b0eca34e464745cd8b9a21a223fc01b0e0a1d942ba8c48877b243c65f8862841f06b412d415b940e1f341078de70f9a0ef415a83c51776028c0ad85170a26353c00d87050e921c843cc878b0e6a15441cf83fb13c22d420adc3c501462eec6f384f30f9a0ef40ff8d0118220b345498cb90e5611fc0ad8b4888ff17bc23f82f70e4e0f920adc7cd09e60ef46f381ff078a34045498c110e561494166805f17da123c03a838d02b618140fe8d8c8e5711645f683c501462eec2f58dd10bd2056c3a487210f321e2c39887350f4a132c3d083fb05b22dc4395872f13be25c46738a4d19ca006a0adc15b04a5340605180a9077a0b1c68080610bd6094c2f481a1034a132a6f3c7cd082a307405180a903fe063c27983bd1a0230445498bed08de303c6f2c82d00213406163806119d2303a496cd010a551f3649687cc9bc733a40304de188e210c26bbc4c5002206146bb80109aab11c46aa4ddd8b2634c22d9c53f0cd216ca604cc091131361641d83c49a9b34546a64b5792162464434889b0af6201a3afcd6b0c13182449044f3820e2d12149cd9305262f9c44f8855114a22a4456888705b21d7c0bd857b09e524de41d8bc515d601cc6b04467912a24143888862877b1364233420f877a184c10746099166243448d886b18a22272233c5e9063b18241054107820e07fc2f5831d0a1e145c60882cd06c620ec2f483c509ea119a18ec1ff020e361418e8936942b295443749378bd630441668a9300ba0d8c65c8487090a20ec5ab838f078a2a3c2d584678c1a196218ecd8503fe041c6f08ddd056a0c74458846712010c7608381ff1b0a37846ee831d087618944538da3115a26c443787bd126e1ec218ec31d1bc237741e280950c4a229c42a8da3115a21bc3de826b046628526f0c5eb0a3e148433080591822017465c8659090e12142d0838e9bbb063c6ee88b111ea242c48c8869113606bc6efc2770dd61bf46634ddd856a18942f588a710aa22a445689b109a2277c3b68a670aea15dc32c88ab0c1e2a743b987029baf006c6288c929b0b041c63ac5eb1a5926fe44f88a9115a228441c88871b0a22aa233c869110605ac4df8466831f17ac3318c74820f2d14083818f09b22b520c7c18f16892bf60d78898831f063c6d941af82f62bf20c7c1ff035e0ee40838dd7059237441df82b5051e357c2fd878312e21c641088625113e2154454886f11420b6433d818f061537462f98dd116220e2c17b4ddb9216235c48c88f515ae23126ebc449035d373e312885511522ed444348b588da10c21ffc22f07e60b646eb860081d303a41ff83f71169371e20b8bba820b04141504d9587120bda6c9c8b30c4a24825bfcb7f116531e638c8baa8ceb21a4117889a83af075c2a041af835e2d1216bc3410ce906361a0818c85a7022c16b82d312d506be0ff81af090e041c6c9874f00e2136463c843306ae03dc29e806b0a76351a6c9c48700e62cbe5758430835f041c26c82cb035e11c4219862f128a2cbc00780f109060182604c889112e224c44a8539111506be08382c9035e371c6ed4b2f965e27be642862510351e9e4f787a6836b2224447888b073e30220d7c1b5128a365408384d90b2615046ed81af1b9e10ca0d7c5930a8219ac0d78d9316d9376e6968106836b041c16481b51a5a371e2f885289a5b13642f441b5820e0b240258bc51ac20f1426c81ff036a120424284251b2a17a4322864f0e1e17846968dc69bb30b646ebc7831ba725c45264dc796da07ec1c74d2d821a084412580de836b14345e284d908622bac68b8075031634b40da8b6c9b630b645264da59142222c13b8c729813222460488929b27120c1c741af80b603c403681ae9033274440c4d89915e219c484891718a2226269fc62511492ade55b84309a5b2bac03a805b01e206cc0ae8da49a2f2bac4ea84850cb93446688816e989b07dc42f4979832e1e743f645a792f217f20c4c08d0071041e0838449031211cc5498433063a0c6462641898312169c29146698a7e078c2a245a78c5e041c68b866908de0624224852b063a0b1c2d3800f0022303a2d3c4c10b4e19ac2a0819f1a7e0f12334c189020e345c2248669152520de112823d106d345e2248471152610cc18e8319095e04a46c44d138b562dea5d8c891176221e2673c55118512ec61128206935f003c4d74b2f8b562cb6335806c935f206c0088721135e006a4d3c63b0c4a26c226ac6251159120e2d5819f0a81041e317818903fe0ad429585230622120c1df810709aa1d3a083c211020d1d3e2f88d2c890718bc0c4852b0a460c741888483058e07fc15a874f09aa041c26083c50bd2028c05484f916922edc0304107820e2ec226ac4c1165a181c24386490eee17c42a081df032d041e5f38db1114e21546d1886f1362135411d81068e9f18bc21981890a56148c18e82c7078a36246e3808f165e01aa241c4c1165a17d46e689a70906000468985410a16067c3a74b478cbe27542184a3d88da0f7a4eac38715d519a63348d168e530a04443466b899206a42a041898e5218bc15a818906c60efc6708449059a0c6428a89d500e219ac51e842d0a6e) (ReplayFast.packedGroup 6 0x1a5221ac0f31bb2116421a4de59bca24843d888849bcb187c44d828109e510d621a853504b1376664f861f1216226c2bd8ac69ba72a542b08d6e9ba303cc6cbcce10865319e6a6827518cd34b61438285001e34b2633c4f31baa248c6334d4d8bce146c02c8485090e13ec25f84bd00da2f3e0098c93037a2f3c5e880010e9200f43808aaf1bb21e92696c275050a0a1c69644f989f2250a696cc93037a2f3c6e58bd098cf18846334aa9890a2aa2674c8c505b2235a673c9330f31335e67083c899430b941594337886610c4079833700c131d64898a9b123131c607c825497333384573c3c915ce0f0249fc93f00dd2d2e0ff84e495c7003c5e74a95952a35ba226c59718e1112e225844c952b07fc55f47e99ace209a3e6c08507d11b5e00980010dad1d761a085950a7d1cae22483c08b670f041e480a7084913ee07d825489f30cf403744f5867a004a0d8c25504b207840d844f3921621a448e8dcb11350b063d087310f12372c38242ab897a12fc01c41ff85820d8c08381ff0a1e145c656899083ff07fc08384f9055617c432f84f50bd1136600980f908710aae08384d9055613cc6b1872b1ba50aae16081ff15c6041c27c82c109b233841df8211056a10e407d84fb0b660aac26084c50f9916ce69a8d6e89f7041c26c872b1add136616081ff058a13cc57182c1020e0b1427984d919c213e421c8d3501f634b427d8cbf1b71132e2d0865c84f709ec5bf423b90b2233c53f888a82b717bc54a410782b608ec2f5810702b613e416083630b66308411d81ff0bd6339402c8ce1077e08443ae8319057e095421687e90c0a33a426547e981f203ec65087810bd21fa45e8881b17b628ac390880b0f4116ce11d8c7502b508ee27c82c1047611445a584f3002e0aa4155843901fa01cc2d98d6e96970b040ff8d6f19c22d2c0d289528a430674129423b9ade056c28c851f18220b041b18cad19c234d45a2415b82b6339c0ff82c102b608ec670415b85820b140ad82c9089207fc29083b91ba2357c2798ce104aa03ec67487050f421e943a487890e621cec6ec8b98969733845a584c904aa03ec6074b4b95c634d249ac03d00720f82290c52119ce0b042908ce103fe08ee15a84f302b6095407d8ce90475148616081ff058a13cc1298ce1034a35ba27cc2c1085607fc27c82bf1bc913e616084f90a4217bc1b1875d09f217bc696475d995a17a2290c521058213e40ff85eb08560954083cd97020d148627c8cd7055626443ae82c119c2335c15f8521169635341608429126a150c0d284f29bcb0954279475d88920b02290c4f905820d8c0ff85211bca19843ae4de5858210ac0ff8de504aa18ba6f2c2c109f20d8c670852112a606945a24db5913e215c45e81af111120f6242848719d6004a27cc83d09f218ba41ec2c1085607fc12a44f999ae0b0421482ab0cd206340098487126a20f42d984f9168520f666b82bf058a20f266bc2c103fe13cc363c42b04a911ce0d0825a85831b1c1608de888df11bc239801285831b1c6f282c105560b1415f89910a491d762f58485090e19642d0801285831b1c15482ab05ae18bc36382a9086e03cc1608061055637945f68def05ae37b4289851f0a3207fc15a875d1b6a335a6f7c485168e004a6dac63d091e18146da4ded8d8e0aa4155847308de004c33481ff1bca063c6b74deb83f607226f4c2a9086133ae2f88cea9bcb379436382ab058a0afc56a85269bcf09dc4534de58d8e0aa415582d71add378667e80609ba70afc2954db59b6a36fe0e182529b6b0dfc1c685e099cf0afc29342d797da0b5c334801299cb17ac32d4b478bd6198457c46c78d8e13cc0ff8b47169337846db4b47974632bc5f68d6f090a37946dc492d96c22d22363c4f303fe1b1c5928cfa8d8f24b40ff84f316261b1c0ad8b470bd6363400d873b0f32282c39087a110161c125a3c1ff09e62c4c672492d83fe13cc58986c7125a17ac58cc6610b261962496c6c70a3213cc28f8c11125914ee29d825294e710bc53946c78d8e2c642938b4709e607fc1298255034a03cc6f34b1989b2339c5a386c709e607fc6df851b1b6a06b458c815c9b6b0b5c6728593090e12042388d8d0cd61e946af87890e621c143a482d90bf61e0c6e987a09b1b121c07d8c7f1b69339e2798b4719f606940ff825296db24543108920968f2db42798d8d174610dc07986c719ce07fc5a385269bcf0b1c0304d8d89e6339c0ff8de099cf13cc6db8ba3195e1d9467384f316da36dc5d18caf00da0ad4240847107b92db626c8d8d1b7e13cc0ff8de1174610dc67480f316d9378667483569b7f1b1c6df4357886210cc1ab80f300c136760d08d469b1b13cc6db8ba3195e36e26bbc6210f31340607c825a8e57145441e46c78d8e13cc0ff8b130d8e13cc4b181ff0e563396496842f04a924b66578c0e8e571b1c2798963198a303a363cce509e61cac28a8a9318222fb40ad8caf1a021b1c166805f1aee11bc2cd807506ba24b269cc91111f621f4431889502d61aa2363c2b504771e2439d87210e0a05ac11d86c69a0314546088caf056a17c46f089430b3212046ce83dd0f3a01b2395cce509e6056c0ff8bc501f203ec3958d01178a03cc2958b47858e378a395c2b50be22d1c24084851b3a1cac26280110b5e25e2395c4850e5534063b28ce78c4e))) (q (q (ReplayFast.packedGroup 6 0x25c42978d738c422402297c6211216220c44d886914fe14bc4024d45922621f469cc26b1a71344e47a889b11ae07e44264c7398e6234215bc78312e20b642788a0d0b061dec509877d13be14bc55e84d1056e25da4d9c38f002626ca67dc4810be6377455480590b421f3465b84030dad1f36240813702661f3421c4c3b920a1efc4778863108e2f9461d424d849a082a639c8ef108e22540fcc1490f510486090804103f130e6458888317a3097411b8aa48f9b17cc6b287cc94c335cc48046538ca62c9c61c80f3021615942a481c108a208144a28437090e36341a18c4317b6004411b872114c22f42621c285162601b261cc6530a92070461bc5f70c4a0a3a2fbc5f7114d2e9e312889f0ef6284c45488a51986228255bc00f190a2f6c5d38bd08fb333ec21946538fb2042c0e08c730ca630dc16b8487126211c424281ff0a4e351449882d700da2adc7008c38956f164c55b8dab0cb130de24389310b26344a329c10b18e62f242c98ddd0382195c32e85e71ace310c2a0828913da0d0c329853d089233845db806b01061fec61b828e98e731cc2934703801e004c3814c73821607043ec866503fe164c6398485090e24c468982d71a8a158c0368df900c2380607880a10786046420d81529bf3067c67e4d13890e121467084290fca344c2638d4498e7158c3ec81ff0216164c6398cc1086614f467dcd61079131ce0e08b9f0ef6252449187d90216199463980590be60a3c6d28c3707de34fa639cce1021607043ec8593176e33f40cf8b9f0ef6252449185d50cca09d432387550e0633ec0078137051e359461b8d3f07de31ca67dc1ff0f020d0418a8439011e0f1a3ecc1c102162e7c4918e010efa338467d89e51b1a0b5c24389310e761c8438287d90f311d763ae848507612f2602e805f18711d762c986570cba179c621875d17910b5e263834305ad30de3128da30cf621ba55bc593176e017c2f38ab70eba1504241828f0686194c6fc8c369c03042c2c98bb7034a254c2a08543068229cc13a8285050e003c1604a738bce29cc02c4a9580b62a52381c7030f3137762408aca9873377461c80609bf3121c32e47038c4a1c0a329c6531bf210ca6ffc957118937f646588d717ba22826fdc0bb007130e62f3833b187137e629e82510511294e0528a529b7725c43b8857f09de07342e0426384c619ca603c57f0b72301c49c4d9981f601ba693c41b0781045e1da83228217045c08585229a431f2410248b981f622e2650c8ed07de233a61ec225042d2f7e264815c902320e4312884c8bc317845ef854282c3160c4bb410b822e149c17f810b10d624840b084591206243448f87cb105e16dc4088d6d04821d0c3be878313be27944b8810717ca1edc47b8c3b109e376444287d984d61f6261dc3fd14e205242218445094219dc39283a106e209ca5b6c41b17750586085816094072c9c498416192422db4312816111652046085891f13ae35b20b0c1610aca08120b0c78d102224c40b087790682280a408c0f91022365a0b0c93102c21de40d58cbc937b135c4de808697d7078412a4b7b802630f245acb270b2e2dea408c1a504b1182e58985d10f121594593834319c2182a040c449116a30442248c3a80f7020403d881105b20c3245cc09f1a4d16262c484388e570fac39588b8970b01bc1a3493189921d7400885970cd522e61f58931117125d626383430f91255e312889e900f18fc19d85448f1b131c1a1875d089a136231fcb8500c117465898789098e3482085c10b1b7516263c680fb0f11042e08b810b0c3e2402102cce119f506ee26383431941042e08b85271ade158c2db863f037615242b285cf0ba22c9c67082050b12042c430880510f5042e08b85270b12042c5cf897b020d17de437880510a916266708a9501523662102c413096e044c60e41bb900e35bc6fc81ff0c7e045c29385630b6e042e296861f12ae1f1c415886912ea1e0c4b885890216220c2e68204821721a44ba87870d0e1e143a3824110561fe43e382010bee37644268a7102920ff45f5829d021606ea6fcc1ff022e1edc293463f8c7e201e30f890a8ac7158c19d83ab058e113c1b4463f8c3e18fc43488071135161e03e807f053d157e14f82751bed0d460078bd0840b201412089750efa277c4f2820504ce135c13483510abd09ce1b684ec83771dec3ca862b0f0e1a1c32081bb0b0e09ca6fbc25504a603cc6f94a5f8f0a1d1c3be89df02920ff452f84a3069213426fac0ad01951f4e26387d28b1305e42c484ee8bef09d42fb825304aa0694284821083771e1c343877d13be06ea1a9c35309a137ce0d28060976700d401984f08f6f104c3954107856a2a1408342738cee09cc5d98938837706ec3db4df1828e128a6f7c129021a053a64ac449192937b605680ce9bd3028c1e44dbd921e23bc5c885be822f36f408b8d929bcb362448e4dd9883624c26e9c3eb12621fca6e3c4ef02f621a26dec1171ad535961f4831507c52fa63478be899af365c6708c0c952b02a466b4121824a048406744358892371a0b3c4dd020d045e54a8d6f1586059c079811704b214d421b4167952a35bc5618dd31b7a04042a48b9f0efa1e0c3bd89cb13ca1dc43ca84511bca10d441787cb0ffa24844358d65110a227448d81f704d6021c524827f04fa17040b383710696) (ReplayFast.packedGroup 6 0x299c3ab8a7e8bc7178c30a4711849218722f1c01f0c390d862f183610bb91556444871110ad05b6007801300221d22028c55502d9008601080509803154466943138be60c4a5e1c241193529961fd8a64959f17d46854aab898e3182412c5f310491f562d18ddd0982181c3ea85f30cae122c0cb81e10a8e359c1ad80571802142a4e8c5a30bd6198c32b8471098211ec32c813b00ae2f0c0cb81e10a8e359c1ad8c008047008c555405193a201424d7c55d159d102600989ae862710241894ad387da2b4a6c6c5e71a8d25a625d8968852713a414947bb843e1eea08bc037022d360e2628ad49a1700046854bfb8fa22fea4b0c53512c11c8e0098722926f0efc49b4cd189023342230c3f108c11a4611b869094a7114452948b580b622d251ecd8d198910062008a3c8eab1d546604cdf827636425bcc5f316f12f5e1f68cde975f17c45d7427b849e09ea074c5f901d120061c48d828f8701d45eb42a9897220020bec2a90f8501fe33b8673127205f4338407d80fa01fc1504e0388c6050424f417d8afe05f42774e018afe0034277432f8afa24e2152c69d054a0f4422f832e9bf317bc208861a9bc32fcc4ec82229bab23dc4278b7f113a21ac6338bdc9ba30bdc38044218842091c30e4dcf8dd61bf467688689b270ca41958c5d0716362e6ae865e9b13276455fc229157d04ae095814e8bcb17942f185650b6935f662888f09ad7299c4284d5b802e2d2c21c4871928e1dac2e1422f845e2f9218fc625115108be117862e852721fc43b88711aa6356c43e422f845e0c7c1498ccf8bd6282a3ddc7bb19150a4e117831f0a3a318c117831f0a3a059c6678d4505250c7e18f8ccf1ad635ce6b188829ad7333c18f8a158c4a28526b1cd7d116135360078720977f24642bd892090270d9c2b9423b94f62efc11d480d915a234c4328d4b020e225a18fc31f02ce2a54317816710191e862f587a0863f08bc66785251a9a17ac409831f1b161e8667286571aba207218fc5eb153a358c15a81ff057e0c7c2a4802b12661e9439087050e6a1e84268822d016605ec63d874a9ac717ac54e84191a8a37641e083c70092113c0518b43022f00f403781169a9b35346b14d658c3e2d5a6a6cccf0a4a08bc6a682bf1266303c18e8a9c9a9b333c117852508320c741e380a3153a2d0c6074d45889210541e04c5190ba31444474d2188ce22aa409c22f0bde333c292840d1aca2b446c5881299eb003c6fc4cd3844e07dc37e876f0f2228fc5338a4918fa09b42bf826f16e9333e317822f142e364c317822f142e35aa633c9d9035d00ae0538247083a00aa631c5ef080a2f2261dca910eb12f265e483e297cb22a4312890a979f005c0604bc987be02145da4bbf8dd629ec5df444d91622314434844d11352efe5068db493d717cc565865b13d620725dac431199e10e2117c22f123a002c6c446538ca61faa5a5c387068d2c464838897035e219257fc8d112be211a155c2ab0bd12bf64528887114207e441c433d80e6005c19e80fd08712afe13b895e94e702fc0004373872e0dcc24e4353869e0d4a233caff08cd1fee1c58387056601ba29cc07300e216c2294c8a9115a227c4508539115508be11787fb001614a2225c44b177e10c2294cc170a5127ae1c58cd292e702444f5843906b210ca4b6cbb5113508be31787fb12da042c25d8575159a25cc46b890b11ea21a41f7889b045e180c52fc7db0f0525ce4b685751b9d25b6085800b0ff6059c337865d03de18bc40fcbad19c120365618abe8ff7002c29147cd8be6196c0f487cd1aca263c66980008f1b2abc649475d825a04dc07347258c4a3212391c00f0022318c3904653867625b22b6c5f31641113616c8107835e25cc526400b820e002c226810b08e2120424384850a36059c3918653169615b42b88ce113460f2405284248ca7042c28d85e7097e2be432947238216173c3268d4d16951136083844d0015194e0078bce8ba30a1c27d806a889b042c305844d0a362d2c25f8c671a9a17444998285050e2f3a305c56d1ba215c22e8c10b089a12f425f8c670b9324cc037444d8976164c2b08541034a0812005c10702ce002a0ebc4bb0b2615845e4875d03ad002e005862e87430d6421c41ef88660f240998d60820f041c08581ef07422bc4329844d164e03cc63f444d83561684142844d14e6150a293caf10b420a1430586c71b190e86083810b03de247429384fb0742173c2e485d10ca7041c69e4527820e042c0f78285050e2b8c2cf85271552179c0858285050e2b8c69e858986823482293c10b020e07bc48e8285050e2b8c2e785271ba914be1998de08a4f0d043c68588874319742c98dd4849b17cc58841ef820e36ca0bcc6e9115e242457e886680f7207c03d880c820f3514085810708e23254293410782f2042c6a2852f19f6149c0f781071ae507be50e87fa820f17ec3be89df020e09320bcc10b1a8a14bc67d86530b6e23ec48288230fe21efc47788d112260fbc2fd877d0f061e144ef89710d761d1c083852705fe37644318c3b19ea211c5f2846308be05240f7843b088611141e48677012a24e40658179079e13c20f7c1490efa277c5f287870d0e1e143a38a5f09460e8439187250d3e19dc0f781429bf3004400987209a8b149c29785cf03fe09366ec824c8a5f194c6a28b9f0f06)) (q (ReplayFast.packedGroup 6 0x189452a4167889a107430a852502ce207c1e0444d9b92358c12486190c2e0fac2928167103e0f2404a844c8bc3075c3e681e30bd62a7434186550bc2014c40b80488f9b17ac5d08481159610143e68bc88d07196c32c813f090e16ac40d81bd001e0d440098dd7190919560f185eb153a075c6ae85e10832185411784870caa0a2434183c1078a1fd46cf4683889e1f941da874d140e0c8a2f0cd5d03c617ac17d8a0b03ae078c2f585250c2a178432b87550b562a4c14489ed03de17a409983bb155517862f58a9d090e195414481e1146e08ec26dcc1109b6150a11dc7d31bd201b20ebc5eb03c6164c32c8275142e121c53a8cf11552012c0eb8b471c22324c0b681bd06a20b640bd802b17b6322c34186ec80570d4401588091919075e0f18a1708e233c40eb85eb0b26196453a8aa9047607840ed85e10aca338426d83c107920fac04a841d06be11362268b038c4a22844438855113e202441c47a18c4a1ec443744db9822136c2a341e38bd6078c03a84851552339432b8387086210e467087a11c6a094467f4ae19c1e2462540cb0315c22a047114b038c422342540ca4110922a044874ae1918222246308856950327ec44b880d901221923d0c1e3090a17ac55487a083c717ac0f1880d0b62195c32c8ddd08b2121c009800f002234343b282891502107450d8e2e950317ac64981bd0026003c008801b0aee32340598a810e9226ac71d480d83c617ac2db8a75101a107450d8aa10c32146410e862f1c0e382454780130022206c1a88cf504d61d942a78aec94eb33ec5d049fd842e276468e49bf92be27645ee480d83c633c42f5880d090e3394099843914ba0ac42f4480d837a1556646816d1a1a324c4048350847717ac4c68659090e0a220f1c23b0bd6078c57c862e889b211447688cf1152292c449435f889a242a130c4db03fd08ee2248d4508e22cba0f1c5eb03c61964142862e83c717ac0f4865b0902078c20e823b014a027c30c80db143618542f4874d1c5615bc29281ff17320c8c02f83b4847718541e382611ca9078e2f585e90aea07a40f185550bd6196c240874d009232442b7823b0832389c0ff832306be0f0211dc45904a608ea2aac5eb13fa15542f44293852621ea2aac5eb14ea26ac32d848108b208ea130c61502ce0f1a11dc9bf1b0e119c1308b390475119e40689068477119c2a6823b108a218447681f702922b8211dc4671afa08ec3b78b030aa927c624289f0935714744d54e558ade07fa4e7c485139d2d3e1f88b4e9ca3144c7284e539c820ab40f3433d868626da088c4390862044419e4e518b320152727c4c30a051e7643488c511ea299442642f58032004417a85af0f391ee612387b882b313140088d750b5e0562726c5af00da0b9c59d4e4b850a2eba1afc35f0769390e72182ef027a2ebc00942ef8b5a0bbc2804a23944600420eec281113507660ee81d90a0539260ef81e30a05391e43c8843919a224411188429c3f387c4804e4581ba012236ec1a50aca15020aac0fb02aa33121d0c3410b4a264a0aac3a10db904f60f38057131e140a061c0c302aa04f2721c03b007a141a49ec2ef1279346e26184c50071340668d897882b3140c0c281591a0201520f3c50703ce1402720c3870706140271fc5030716141a71ecaed06a138ee14382851aea324c0098cf5001e06f440d8351003615446304e398ede299c71bc62110c5266e123899a9c6b10e407d8dbf0bd138be143828504ea2f6c6ba8c930026003c0de881b06a238bc00d4e3387060c82718c12d096938be13581f702f61eea5dfc90b1242226c0328869177e1f6e3ed86ec9c5b004c008800f16e538ae25e84bf00d9388631089049b7f12f425f806e83fb36fc0fe45218a42018200fc01f11090cde66281a7033a0cdc0364cd38976069456185448a7301c40398cd2841f01cc4ad8287041e14e201cc03d00720fa26eacdd51165385e4588869035e226a5f5cbeb04b10196485888310d2019444d40bb87c602ec15542e987be0f8c70b82e91c4138a61ef83e3010a3852713c329064e0d741da4b11962222b26fcc2471bf1389644f885514ca20e2711c62111dd38863938a5d887229742194e1f9226220c48c8c4910d137b66f683e89c3b087c11388509c3721b444a88971892214a70cc21f042d385e1ef83e3055a385639384389c270f7c04284309c2317ac5a386611552381c6864e0f9226226c3ab88689c1b240431088fa9c17310c0088d75041d1d5e2bb8756992312fc25e8c9100361d943cc87050e6215dc2a68756932f016c4cb41b180c203cc0d8475792aa1d5c5334bd393b2086a31fc5670c7d1da627281ff09c116ee621813f041e34322accc43027e083c0de407d8ed21632018c26b0afe1bf43a1879100fa1ec42dd85b90ab2155c14d849d0cee00c45e94be997d21a8a5c9c26b17252d3e16c8b4e9c1317ac43f8b470cc22aa45ed8e07890e37c6143865a8e831d043d84ae18b822b841504ab99be219da4fdc577073e27ec5174031806a00c40198ab89c0b206c6c8c287041d35366a6820f19ea310e62180fb18fd083e07c820f1a1535361428d75050e004c6a64d0b80e2121c2e88cd386861362621c5ab0356310c26383430a8d326e1428826949705241148abf14961ea25fbc4bb17ed29de5348a77157d113622688d698c3) (ReplayFast.packedGroup 6 0x9a023c16700f200ac14986610cc6011c20c81e30bc10a4e2f58c43153a1f8c064881a808f059c331802b11ea198448c88c5121635a44898a7b0aee009e3b7802710d100ae03c81670cc217ac0158481080a266467b820f077a011c174856d05ca22e40008935050a20b2023c079005612044cc81670cc2083c1de84050bd638a4709899d117210ec1558cf7008e321c04a8292877b17ac6218a9d01920002149cb37024e371413587b1043e27da023c2a7152500ae03c81670cc2198c01580470832078e28e82c913b61e4c2428dbf01f610e41aa8e32808f17ac0158a0b008e388209fc96b0431011e0b386610cc600ac09f8293008e087c135804b0aaa078c20e84670a9a234445f886305b205ec52687590ec227943788687040e08641de80950d19119e23381f70c4223bc46888bf14b60b643b78a7b1499119e42e861710b1078e31081e2866327dc3d8413f8bd601e44be81670cc226742f484bd0ba232440628a08805700ac03c81670cc2198c2f5833118862a743f1813f106609ac0648d4d19261c8c70e8e3c827f059c03c85eb0cc619840158331153a1f8c6218419133a17a45a18b3908ce353464981bd001e1c8c5bd8d0d191a0d44515802d009a02cc0bd813e86632cdc198899d1c1a38842ac87410c42218c405887c8e83387447e887f18a621922acc8971122386c2bb8894889b025421d83c486632cdc2aa8e211672049c19888fb0eae217a198c4191c6e05ec63089850aee1efc3f8884711a202cc09fc2190dd21bac4ef8c01087630a2093c6211129032624285a90682162421c84c71b3100ae0b380790bd600ac4ce86630cc21e3c54e883304d6205c20e80c90a4a186c093821d027e23e42ac88610aa209d4198413f84d617ac54e87e318861984331880f027e15442268aed10ad113616c87cd089a217209fcd4d189a217c09f817b04ea1eea226c3ed073e0b642a887cd14821f5c40183510afa15fc4a2844d08761d02419c7e3188603545ed84c7090a16a42c4481782ce10744ce8661120e225c4698d4b11fa21fc10f87cd10c920360078013006d044e0a88113022a0f123f1c0731a151f36526816b18751e3e710899d05261554023821f131209ac59b880f1c1a2bb430bc85713f6218a2aac621121d11362a8839f0282051c351868f00860c3438a871314de277c4a4876f00a2294401140d59886174439d8bdb01f6273a023c88f1112205c445402b80f2059c33086630bd62ce406a802b089a049c023884511da233c43d8559029202cc13a89fc808f059c33086630bd6011c102805f076e15544758877101621722aac0470aaa20cc42c885f10ae21440a480b30aa227f45208275162d155654e85e91886131c2e882f90f023434646880902d9049e447888910da2244429839f0aa2312c09340479886121424385548057011c03c85eb0bd211346218a9d16861744233802b0379119e242878f00dd00ae6498d0d005605b2226c1670cc2035459c8663166e1134422886111da233c45e889302920fd40fb80410166296c4da80ce889b2cdc06a81e30aee2a020f1c847112a234445f880910c503564838849112e234c40688c080f3059c33085eb089a08bc03c841d133a186c6e48d6303c6266463180d5190e0b2450a41e380f217ac0b38661133a37246b18a150f9a119c50586211a4101e6226822f02ce198433185eb00f210144cc8c630c3602b43938bb505d20874219843b0a6e078c458891911ea226c42682771b9e085a29bc4bb13b5078e61f8405133202b42f5861b043a17a429b865f04ea078c31287ad0fbe22a444388a710aa085c3758c0080f3059c330866300f222c448c88f51136213446b8277157e075c37586fd198e21a203cc0790c2e1f3620c844d045e059c33086630bd62fe4164879313b6113c1e380731aba12ec6df8d611ab6197a30bc419089a08bc0b386610cc617ac02486171b260d54218844f076a357409f407982ce198c3308078889b059c33086630bd6120424287cd089a26746b9444d933a11343f18a150a3a1e4a226c8ed089a23c23f1c62f1416107422c87e30c4a228445488ad113e0b6443849d9813e0f1a438cad30876361240bc8971b5e27ec44a47cd82ce198c22c84810f9a22c447a889b109a235c1f88a768f9b30fc31288a11152221c41c83f1045202cc42a817b168101e632a8b0300f11e4e20c8bf90592276c227874d076a0c8236fc0b313f91a0e458889b04ee075a32ac849112e23c446988ad1b1220c230bcb650bc32cdc2ddcae11215113662888a480f3211443088cf1152224c6c4807883c7212444b88f1115a2c444ec883083af22c447a889b109a220c6f088d6831f1e843c887930dbe1a1c65a828a82cf075c0f185eb02ce381c6218a9d089a17840c7865b0cb204fc2ac84810aea324c40d800f16f60d440098bdb0b76006c0fb880b1a9a26ac0b682d9073e21c22f0c44d03c6059c2f581d70bc2195c2d48e2e8bc31214717444d8bd6078c0b38a9d1886381c0eb8b43141633e42268659027e15642ba8c931036003c1a8872318c2006a226cc431c0e178432b8471089917862ba85a91c75113613a8481090a324c6468d0d037a003c5bd835116720524059801b03ee05ec5e9829e82cf17ac0b3841508e208bc30a41678bd617840eb8dc91ac61f340f181671356))))) (q (q (q (ReplayFast.packedGroup 6 0x153c40285b30e750a4e03680fb17d5078e0ec803b0b3217c42618cdf005627342eb85cf0baa078c21782ad04b6077c28541e383fe130c159843706d213f40798b2b00c107662f8877f007602ae004852a807717c401d877f1822056424284870156288c6cd859903ce015459d8cad00da03ec65c41599c962a4c60881d909b102ae01d82b50be20024242848708e22e8c0ac8d9b03ce130c25c81e3195e01b41ee403b8be200ec72580ab0b32197c143805503b2015414984c50bd10bbe3108d38852701bc07d84390706061c28241d98be2130c17740ab807602ac72585f10892270c2188cc501f213d40b381591b4d0756310881a82cf17c472084c509f102ae01d80090be22ab42d681551c9619bc70381591b5100ee2f88009090a121c23881590076166414980550c9a02ac0b3418f8762177a0b3c3c90782109404f81d8827b244447f854f123904be4808d8f176102ee13585a681573384215897e807700242f88485090e0564238866f052616bc0158027801e369a004c027001200ec24089408077009c4b1803b004e17ac05d85d9017600240138419143e17ac28b861519e22cdc01d86630fc202ac15f893714ba0f14670812f01ee003c5d7856f1b5504be20c85171a9e04ba05dc009004e106450f85eb0a2e18546788b370076198c3f08485090e192402a80ab057e02ec6a7806c8177106428b87e1143e2cdc0558937078a10ac50f87e1043a024c5af87b916ca246444d88b104ee02ea055c21d08320f041e3843b089e02541da832b00a6036c0c78682807717ac0048419004e145c30a866319e2353c01d80ab1c9604f40c38ce2827b0554097c12f057e00dc01e8e26825f0f042278117076a0b9c19040ab8076009c6a785eb0012106428b8615090a121c326864900aa393407d86c7178a0f02004c027001212044cc8cf705e60bc40558963019b2ed41a38a5d00ba262a055c027090233dc17882f3080a17ac6a7803b02aa2d82004c0090077258c0134009804e17ac3bf80270bd600240b3813d004e17ac01d812f152500ee055813d1caa002460880270bd612142438d9b03ce078c6568bc51b0a0174308838f0b5e0332004c02703aa002409e8c11004e17ac72a803b1c962a4c26182ef09b100ee09e8e5503aa009c6a78c110bd612142438d9b03c632bc2f5861503ce1924261803b0a09078e2278cad0ade07fc0f341d5804e353c09e8c11015617ac20e8611082a184c1dc89f11c0e32bc6db82930b5e16640f141678cc2144c2cc80cd154104f60b3862e819b27c432b8659090e0a240f280cd0279059e01385eb02ce198455485130b32381c1494167804e353c6a280ab043a17ac0ea8e4b08fe0f041e38b3708760254306899d013e119c0c3860f02ce246447a88c510d2240444185cd073e2924548876c82cf15540b382e50aea393c39d460d83aa11fc1e380ab0c1a009a30bc147053918366a782491322028c2618d7703a111fe0138e4b1a9e02ac2f586110c2627c470381551c86206c31081d083ab009c6a780ab043a17ac30683c1078e2cdc21d80950c2e267404f81d508fe337c325879888ff20f432c872108fe1cea325ccdf05ca1cea30bc3c108560f1c0138d4f1a8a09240518beb03c518362438485004e353c6a285eb083a184430982930b5e003c0f1429395ee0152055c0270bd61dfc05580270ab21ac46088617083a0ee430684310ab211641498331187e189471288a68c1b02ac60880270ab2185c1dc841d0d62353c6db89431b36183230bc5eb1caa186a306c0271a9e30442f583b9195e078c2d7828500da20f43068b3a8bb316b46c545598bd619845c040ab815618ba198c79d12010a4e32a891883b301b4097c4c30bd102ae01385eb0efe009c0558485090e04bc5a38e50825f04bc0558293004e353c35881d913221dcc261806d03c50766243848503b203ec5f5800e83b3009c6a784870bd6078c1428ceb00da18342618e531c9207641988bef07910cc62b781c919c1078e243848508b200ac67a8c8d16f60d440f1816c852717ac30c83c103ab193436340cd8a0a130c40040ab804e02ac061c599131902ae097833107d6009c6a786b1015626443b984c303a23354694820d0f16006c3a487a50e6a1c840fb8227012a0e7c02080b30a9617144da80cc8157009c6a78cd708ce016c30683bd0156030c21d83c8825f1ac420e82931346121c025812f1465030e02d8e4b0bd6030c143864b03aa0154261806e81872cdc725865f0aea16b470f80c30026059c00d4467804e392c2f589f11c0e339432b8d7502aa33d4009835117b615d43b28c4900350ef600b80fb0ba2031466283bb8776024a061c0f901850cc614986b1004e305410583c7012a0f0421d8b371a4613ec13a83310aaa2462198c33111ea21a44898901109a220c6768d4315910cc659c8dc505cb09ac19842938d62009c2f5841d133a30541e08b37009610ec149875d0cbe15d470f855502cf38e437381670eda0aae4e585d88527044c51941e394ca006a0b3cdbd0b7e17046b58c4d15922ff442e40bb90d22404458888303ee05ac12e89e680f33174713404787820f1c22787e5013e131c08b402b890a121c009402782ce198433185eb00f200ac47a8293008e12042028cf7059e009c17480bb0bc1009e48c890b122615dc4628a9b14f6) (q (ReplayFast.packedGroup 6 0x9c004866f1abe049c32e857512460cdc2ff41e38012357c01382fb0772357c0f185ff01ca10920f1c78312e20f7431081e311290f7648588d7118a226c16c8a4d10d10ee60138009001616dc093863d00fa074e30584e680fb248c2ff87830e320cdc15b8e2100f6248c2ff878312e22ecc3bd8a1312921884468887d112a2f844d481d300f90ade48587c71056235c462891311360adc48043378f0625c419b8e210c42234450688be866f242c199c8d7141a231217dc009028e3384013866f05f609d41428287006624941088095014e357c30187830f0a25c435d8d690207188463940339abe248c19b8c090bfe00cc3be87830ef61e1c4f2897112921a1c4c48d691aa6161c710826b1a3a38647168181040e2ccc081814101160dac5d242fb824e009c32e865b09f6179c129819d03421fec2d84147824e009c2188433010a0bec317802700120ee40058127086610c40798147052730446db8571051712fc2704147824e10cc079802700120ee4005828b001216cc0938431028e10cc07c84f501e633141ee827502ba0dac1998061036e0a4a1eec127086210cc07c84f501e633140ae83331bc613e21dcc027024e10c4042843305f6051c0938431001219bc1dc83dd1a2e2cc414443dd804e0ee40048d5f0b660f721dcc027001219bc0a38127086210cc66280f909ea0ee40088387155a19742f38d48866f30242ff87830ef625c44a48c8b1aa50bee2f98e1307d2101c393414780ea049c2188aeb00e21f6419b8296824f002469e800908e2049c67081b7087612046af845905f6072c13081470bf50bee243848502c1049e093862e82c300ac007815d8022369a093c0091a7a0574013800900160bec093864f0c8a179c0ae8471090a2e5c2ed856b036615c2093c471004e00242408d5f08b2049c15a816085f7049c5d18caf05f60b144be8db885f70ad40138009090211c46af845902c317ec3c1871900f61dec50989710efa277c0b0862103c62dba145c57109cd06ce24280f3086e2fac015834682c3242c3e388d7118a244c44d82d9161a2834602816109e1049e2388481001216cc0138d5f08b206cc0938d5f124617fc3c189710c42078e48288d1117e36c443141b392161f1c41588d7118a244c44185fb05b22c3411b877b128e2c045098583180a25dc44d415d8c5e05742158ce1090a06cc6ba84728367009c240848505f606cc0ae84290eb611c424383b904c2003a0aec009090211c4013828b03c60ad40ae8d5f13c2189429443dd924614a42ff878312e218946b441e38012009c240847103c60572145c1b308e2121c2428481004e00240ae828b17460b1465783b9034f00440d38d7504a50ee63b2801b0f161e943a487310f3215344fd415d9222245c48e854d02b90a2e0048027090211c40f1c5b31abe248c2ff878312e235a46a9826b154906ce3178009004e12042388d5f08b206cc21d81e30bf61a843c1878512e21d1c6b4849d0c422e420d9c009004e12042388d5f05160ad459b81b28517357c2d983c9012a2cdc0ae8c090bf61e0c4b88d691aa6089405d41e39222245c47f854b02b906ce0ae85fb0efa1e0c4ef8971148e134447c88fd117628bc47d415d9186235448888f3122e27ec484402792c6009a066c5fb0f0e1a1c40880cd02b3065c14586250c6a291458440cd91ea22c45f98882812317c43bf40278be21dfc0138481012217c40048159159a130c68d80cd07c624cc1f583dc82b312042f885d8812302440138599049a09d400484810be2392c4ad8acf05e60fa41ef80ad080e2ca41088d3d173e1dec4a482b91106386444d40ab9202220c40288688123009c24085f1015605642d685af02ba114422789b3012204cc09b8d5b14ba271c00c8d1e812300240138091090217c4684415d82b216bc0558027090217c4218843318221f6464c81311a36271c178803d09fe2d2c02f81b302b905660138091077102ae0138091015612042f880091c9605641dc85ad02aa346c23f85ad0be2078c1708d00877312041dc4091890217c461789c30802024409882f305e20b8401e80cd1aea093223fc66f1c0d009e4b1802688cf168c1dc4425848a17fa1eec1d103b22e0a1dcc5f10cae0024337438f91ae0da655f889a85eb13740ff42ef9232244c531890083d72d9448e41478f0a1d1c6ff8b6510321f1c3fc88f511ae127c24e8e03028e0e645c741d993ca2d9453041d191fe219c09e88af0d1622020cbc6250bed009e013862e80b3246447a86811189009e2f880270982168c621803b0b121d3c1438196807717c42428487032d009e2f88009007607642cc850d004e392c02c865704ea0a1c33285cf03fe0744670844f036e078c56a84c503d60d1c5c2836b126634f4149cd5f0bf61dec4a4877d13be0a4c15cc2ef1b890a4e3e3882b0ff223d444d88d7118a240444188691916173426b869117c205dc15c869483d710e41288cfc83c7130c49e801283a3173c0ff850d086210cc66285b309ea03cc12881e3098a336c0e88cd50e421e6439d854f1009078e2978196804f00ec0ec85f1090a121c17a81e319c210a40f5802704c30a1436341eb8b32130c66f802b139a06740fd85cf03d607fc27e82b283c717c4243848505ea11c401d81d90a1a166400481e305262bc4007819719ea0d4440d876504c2) (ReplayFast.packedGroup 6 0x1cc12e843b1531010e0198009103619bc412403180620024019803900fa009c1178059027e010c392811b039601a44ab407b816608c461a869f05ba316a034cd5f00f612ec03484d50bf61e0c38c8625114a2b5c450407b9abe17ec3c1871900f613543128d5f0bf61e0c4b887190ee21df44ef8201114a1f7c45081271362229c44382d908be296c6dd84d309e21a8c0dc86c51569072e013807d17c9051625d84e280870024019803100fa009c09f8d5f00b2242c40d87c710561fe447a88c511ae246408d839f05b217ec3c187850e3225c40e587471bb60c342be857f056a1a8c34f85b311361a3c21d8ce1103e128c0db8901073629343398145008503262d483411326032212eccc108660bdc0988700846b303421941e3914a22b41cf85bf0a922f044d841cb92e20cca09fc0390066009c4a283410222113c17c83b70f0100c603e80390066009c004866f006216a409f81cb0be6196c3aa813705ee271a0e5c07d1bfe00246af802700fa00c45f28575039618942fd878312e2283445041cb804e01f4004828e827f016403e8033006216a44f7403180fa002433780590072009c32e8acb124609d41448d5f0bfe04cc3be878313ae10cc4f2897108761e9c6ff8be5051e34fc26a8625114221bc5068691006101f60198059004e0024337807d027e15d42d48d910002004c6e8816d1abe17ec0dac78312e22834686413f801200cc01c866f004e2ab432e85e70b1234b203ec033004e01f42d48d91037901f60198039004e0024556865d0bce0a1c2c481bc80b3002401985ab0072310c013807d00b2357c0e5866f17ca37fc32b865d0bce17ec6b387830a921c6403d813f036a13542fd877b14261e0c38c877106ee189445287df1142221c1cf82d908c619fc0a38be8836b357c2fd87830e321894093413f8012009c0198c43051d01f601985ab001219bc6ee40598012357c013813f0bf61e0c38c807b0ee21df44f289cb007200cc62185ab0cde37fc32b865d1246179c13a8d670f4e152402c828f0c4a34fc3ef88a1115a21bc348846308be0b641cf8a5b0f421cf41a7830880b300cc01c800900e2310c0138d5f1bfe04fc2fd807d056a1f645d3843b00b104fe013803318862f92093cd5f114a228445682d9073e1a04184843b056a16ca01cc009006600e409385271b65049e004848108e2357c2fd81270ef6252401984810012009c2388d5f036a36d2093c471001212046af84590066009c0f18127036a04fa0f1c027121600cc004848108e2357c18f81b5890e12142408459188605b40de8a6b1a1904fe53586251141049e4628a6b11ad04862a180e98386177a01cc009004e00cc01c8af118863792042cca50e2500e62388459010a03a46ff812708e2120400480850b660ad40138d5f01d22f946ff84590bf61e0c38c80390bf61dec4a4822b14d63692074c009090211c46af8487090a116401980271886382c0158b7b001e05b40de8d0d00360b641cf85fb0d021e0c21d8719163e16ca042c00908e212046af802708b200cc0428dff024203a4093c43b00b234fc34084d48243002424084711abe009c019808517ca37fc22c82b500f903a60198027090200242388d5f010a11642fd8ba7187102162388487090a120422c8c4316f605b40de8d0d17b60b64653899480fb17ec3c1871900f61e1c343877b12921df44f289230f4e00e453588cb11a622844398a57073e09e413b825d0612322c16985a6807306d444b4033824e009c01984490862021401c85f3080100e60048d3d0c5e049c0198027024200e421a813f00fa188445f407d804e049c0198121007210d4074800900fa241446888470bf61dec5098c09028f0b64585413f91ae35a442689710f063372090c9c301f21124218866502420eb41d3834709ea0a1426541218cca270c2248d550966105c6f74039801200cc4918039004e302403e89050f7e208c46888bf121e21f41f98b9b04d61df43c1877b0b4e27944b88949142602545f08c1d082e211c50680b3046a15f4619813e80fb188401cc009024e00cc4e180f3089210c4013890b118a235c6c083f30cca002c2fd82930f0625c450685750cae2e2c15b40338066002469e40338066009c2f9812700722f24203814719c206dc21d800900fa16dc5b285f317920fac48587c710561fe447a88c5122622c4426824315ba052453887830f0a1e1c4b886bb0e8e1a1c251836f0732078c27685750b0a093413a829d053e097c33b86d9024224e20f1c2cf060a37b203ec66f13d500e601981e3159a051c22785f319c2049c013800900fa002c01c8cad1a5628dc71441e38c5e00240a380330be6113c6708127004e01f400581e305f600e6305897d06f600e425e82c509c50bee00482b883c700cc47a88c511060fe411b86010f0625c4013800903c6083e13a84f283c7226c013890b049a15d46e3407d8be600243378aad041e196c40e898f196e0e1c1f484071c2900ce317814703c60efc108814703c600246af844f19c2049c013863d006616dc00582fb04ea248c03e85ff0c160b143bd828b12920cdc5b9837b81f605546ad843906f6177c0e18cbc866f235c44d88830f32088c70c80fb109a02b404142fb804e002400585b7024e18f427d807d0c160b141458db88067009c00482fb04ea0a14143803285f7))) (q (q (ReplayFast.packedGroup 6 0x9c01c844908e2104c4e18c17086215bc0fc8aeb03fe01cc1d18383095e0ca4086814f01b230720fcc03903731edc0134039807218ba0dac383055a2972081c0271a4e08d204bc009038100e600481c1001234f401c80970122009c164810319c206d41e381f9037203ec04f843906aa0e0c024832283f300e40aa81b5012e009c1648103001202442278ce101ee34b412981a7033a072e0098116836b00e404b8091004e0b240818ce1002a06e40da4015804e100c20d8015077906e603a8027059236fc6ce893e836b009c01c80970592040c00481b5012205540dc85e709c603dc18a8d2d04aa10b43ad8621034e1d920dccaad103a34220dac09112262464485857712da21a204bc009012e34f2081c433198a03cc57340f7850e31c204bc097056a2cdc07b8ab3173d03de48989191202220c6bf889a812f00240dc81cb036a2cdc21d802705fe025c07b83c71a46025400a801709f62a3c2e88647196e248c6b887f30f0a1aec08140f787d6097204bcb37122624643e3882b0ff223d44808883109a242c44d8577106e0ff454389d3189e323c3c1877b0f0a06041cb839d12e2284c35d8c7505460114383870d01ee1a7c16f80970f55072e0da8b37087600e4013800912821fcc12e81ca837306d401c802708360f1c04f81b903f200240138039036a072c59b843b04f215b412e87ef124617f43be89cb0f6109e600481b5166e10ec01c85b1155a17cc12e825f0872095452e828709e9097e21680f909b200443fb425d8bf60aac3be41f9836a078e670819d052d072e59b80aa8373009c20d844f001217c455685ad076a11fc72582e10022203419141b5807210cc0798431198a009c0048ae71b6e0d5c57589d5034201d46c18d8d155900e600480391a7906ce0a482290f5100e601c862e8363121c242802b0022045a01cc039090e12141308e2d1035068e59a889a807300e42408929004e253c20d82c90792025406f418f96f634346468c930462052449789dd0f51058652588988073002401c8911001234ea01cc487090a058401c82610c5d02062f88081145905b649b8210828f0ab45ae412792ca17f2088c8911bce210a07bc2ef0ff224046928882807300e431740ed8a4603a602483248073121c2428481004e00e40158b7b001e00446868cf51926006c3b287f70a9617ec3be878513be1aec5a882b501d22db41e48c8d012a08c40fc40e9856a121c242800f004e2b9c02e81b28073121c2428285007203a40d38253033a06c2074c0090902009c5b682c7079202543f980df8bf61e1435d82450206344a040c4c3098a01b2021c09f08360f0a01cc285004e00e412a80f30a4100e602e805f058e095407d8b9880672b0c27040318cde1972013c009004e36cc01380330012310c0648d9115c5009e01c8033004e002401884490086164c332800b019a195c2f3806918aa072a034c6dd0409010e01980390062112466089c3004e010c0348081045e037c2248081007235044e14081806600e4218833b040a37dc2b4896880d3010c01980390062112466089c3004e01a4117808101bf112c07b8569051601aa040c031007201a44e18d61183a105c1f58afb004e02045f285fb0ef6284c312889f114220e40a38886810322c446b884d0bf61dec4a4836880d300e40188033008612ec22489451386009c1028c4301f2324c0d28569000206f40b68bdb044a15044e285fd0aea06d2021c0330062112401c8cc11386009c0218071089603dc035804b834613246a34043807200cc018844919822a4c00480270102251402184350e56072c2fd8c4319261dec0de816d1a1a32345098146808700e401884490086072c0194043806200cc01c8449198225146218043147a382c06a8d4d1926006c4058350806300e40198027001200c42c9800b0096037c093806881bf01cc066845119c2113c5938bb70762177c0e1895300fb24cc0354069809600c403480330b2600e40e5845119c22c9c0f18bb7068204442e4404b806201a40138009001600cc2c98039024e012c126875501be0bdc03e81370e01037e2c98945068211446708cd1164e0df4090407d806600e42c9824d004e17cc0c786d6809700cc0188593004e00240058127007201f4039804b0cbe179c066845119c2113c59383b101d21502066ccc1086210cc19d80ed164e14f2025c0330062164c0138009001601a4093807d1abe00e413a8755025a04cc09b8d97124615945db804b0582092c066809f01bd01f603e80091abe00cc01c803100d2009c0dc85fb0efa1e0c4e5871903c625141a0811108760be43c083911bfe3704312886f11420b6433d87a1099e0c220f1c03100d2009c004800b006600e42c981cb08a233845938bb70e0600cc2c98039031e197c2f384828397330454987d8831f1d540ed8a9303de11442278b27031d06e603e803100d2009c18f407d8012357c03e413f82f6226a03ec009006600c401385fb0efa279403488b1001601f448081278976315203ec8830b9a1a4a034c027001200cc01c8593040a032436e80598bce34b432f40438066310c0648e04806300e401980270012016403e822f006217cc5e483eb0bf61e143a3804300d215d44ab85fb0f061dc431281e280d319bc5654043806600e401385f31792101c1f5884d11ea231448c839f0086) (ReplayFast.packedGroup 6 0xb24641802700760afc01b8487090a01b40d3816c8077121c242803b005600443b28485090e075201dc037004e37640048459007610ec13080b983d620445b28a7111e900ee01b83c9004e376424080091ba600ea04bc1f9084a09143c286bb1a26189457e403b812a037c69e4037890e12142408027001200dc15a82c9190600dc01382bf00da18bc2438485034d00de24384850902116400d8027001200dc578802b16f6206c0088bdb0eca1fdc01e880d007633d428d8327064a106c1c883ab191a0d1c54387850e8e127421d843715ce043c1e4403b80222f6c2a7803a806f006c01380370a3638ac4ed4037801200dc041c07903a10206345886680f32e7c0ec877c8073092c071403784c21204013800907822b9c1e4841b012a043c5f5803187820fac086401b803611c401389c3082600c40478c1c806300e400d8471089210c419d8009004e305c4e18cc1128a104c01b84350f6e0ad40188d9100d604a454e84b10c8614f42a48db3010235c2018c03115c610244bd878c806f00e400d84711386009c60b8449128a33040188009082600dc03c8129095e0c6c00d8471007211240138413138604a40048c17026210c419d8cc119960c3c12580e680f32f6c67a8ae310360044391803b900a1c1201bc1b9003500c603885ab046a01b426482648037025c0048031056a009c1648039003600ec01b404b8172020a01dcc4303dd006e01c803b003603240ff401b8072009c018801b1b22002416482b5006f36cc5cf877d13be084c26b8da30c4a173200dc03b004e00dc00d85f3080603041f1401b806e0024013803105920afc15a80390fe6012c00d84c9002206a42d585410a9204446d9401b8e421e243cc80d3003500de01d802700620afc01c8009083600dc2f98935002216ac5564037804e00c41638a5300c2106c00482c9007601e415f82b50072012c11780368097310c7058d4d00962b8a088c5fb0efa1dec4ef894909a203b6088887880f3119c01c403b807601e2069c551144101ee2438485099200442d587e480f3002401c8031056a009c16482bf00f6121c24284810fe606c42d5806d0cd615246d980810bf500ee004803900620ad401382c9057e00d403d8487090a1204163841b14a6018401d803780f200dc26480111b66120c5cf854901031df44ef84d1042501ee24384850902310c7058d4d15e2012e40d801b0aa21fdc510403b801200c401c802705920afc2918035890e12142f884c10b4625e401d87ed06220202018c031126600d2023c38f116100d60238039004e00d42f9840303762a7449a4035804e00c46ec8039008e012c233844f0012374c01a822f03fe0ed403d857501a60b3c0e540d3828a03b2062c4ed121501ee670897505fa28dc1904035889e00e46218a37031d00c6023804b018a00e4233802701a607bc1178145006217cc2b6840314e60f8a018c031001200e4023804b08ce009c06981170fe603140f78ce1036e10ec2ba85a90396003c01a811b00f636ca018c0090072011c025802701a6045c06281ef1b661fcc11182750061088e2fd877b129208f4312886f114220e41118886847b235c4268883113608f44af41ef81923644007411788362762069c039008e119c01380d31a460fac20181ef045e0514025844f0072011c0698d2307d6009c20181ef03fe0ed40048467022e15d40e582cf01d901ee2fd877d0f061dec4e589e50ee225245098be504ba34fc26a89a70c4a30643d6886f114220e444388a700f609c4507425d92321f1c41588f5120222c446b884d1106226c03d8ba9047a098a0e5c1cb0bf636ca109c8a70c4a240208bc0090096011c0f7803903fe119c22783b519c2009c4ba811683df002401c80470096031467080c91c1636440d28c8d10662b8c6498d0d150e08f43bd89491976257a069c0470096031401c8467089e338401380090836063c0ff83b503de034c2f9882883ff01cc1a089b683df08bc1da8321059e0bf43a683430f9215d46d98b9f03de1e0c54f8ca083df17ec0e5c78312e213b45f2418f8072009c0648e0b1b22072a062c03908ce113c6708027001201d40388c430b560ed4117881f01a6063c00b8aad0bce17cc3e480c505fa10b41dd8320831f00e403a80711886034c0138009067a348c201811681a708bc013841b078e0c84195809f01a60cf410982fc8097011c01c8027128a33042188433067607fc5b68a951bd20f045ff83c900c20fac04a8235031e1f640f7806b0e9e012a0c7c00901f2063c571423580e2310c07e41ff808e040a08bc2fd01d9011e01c81ff103e07fc0238009090a07fc22783b5022e120401c8027036216ac3f284c10e9a03b20d8c487090a27ba023c44f0072009c20d83c7013e06c42d587e50992011a0ffc117090200e401381ff04ba2db454a83c910760cec1aa814700c22eb411a802684cb017402d87eb0ae60d0c596425d83fe045c00483c9012a37944918c39017627ca11ac00901d9036649180d915fa099468941ff92c600e208bc487090a120422c8039004e00246218c931c162bc4015800f1a1a1fdc2fd877b142608d422781ff022d08d601c8c430bf61dec5098c93004e0f040ffc41b166a3232086c10d03f323cc457889911aa292c425410d8bf61e1435d892315fa2f4406cc877106a21b40d988728073)) (q (ReplayFast.packedGroup 6 0x2c9c5db8975001201f401e4009806e338400d80150b2611445938bb712ea00b40158009004e002c2b1803b007a01ac29e80471b6600c42f98403017e0f8a018c04b0cbe09d409689ed124600e43f981d7084a1e1c01a8687102237f405980308073106c04f80388097179c4fc89230bfa1e1c343804b0fe6056414740478982061c372403d802a0024013801b001600ac01680370076164c6708451164e00f45db8702807b0e941a081208077006c2c98009019201a46c8805500b100de00a8945005a00ac00d8593019a206c3928015128a0024016802b0036164c06680270016015402c8068805b006c00a802d08a23384593819f1bd500d63bd8949042e226c018c625110d00b60158015188601c42198d61042200546218071005610cc6b08027006200b420183c48063005462180091b6500b6013802d0012006c0158433002a33042c98c4305920ad40388d610ac601341e287f3084a00f43be877b01e2277c4a4806d01da2a14498402d802a310c03887d90057121c242848108b20024013801b001600542c9802d00622bc40158055001e00045bd881b002220345ae87f7006a3234053841b0226038201ac011101a01541218a71029217fc3be87850f0e277c3a3868709420e4419286f7056a0b2467a84d10a9218e418b81ed054100c600a801b006a00540168009004e006c00585630b262db4018803701522a5a018c487005a009c5b681530012005400d800b0ac6164c3228a9d00620afc03680a3078a00ec01ecb2700c207ec18b4031953a310c2408027079237a411d883b1c9a051a016c015003600b4018803599c210a445a402d805a06c2018c01b004e002400580150ac6164c01a803714a6006c00a8593004e158c004800b006a00dc0168031057e0b242438153007601b404b8930806f2c9c03081fb0bb900d600d802d004e00c415f82c9090e120400a8009006e01343f98153006a23cc45788d5007a00ec3c489310a92020201ec02700360afc02680091096164c5938317078a02540b04035890e009c00d801500620afc0268153005a00dc16484810012011c01d803500da132401e4047804e006c00a8563008d013664e8a53140601b201bc5630ba607ec498806100da294c0a9803a805b009c01882bf05920ad4243848509021164004801b001600542c9852d084e149c6218e0b03de353406a87f7192601545bd881b1a1a06f4026802d00ee340c115826b0ef61e1451085a70d52284c3a3855b0aba300c5e681650ce61c7c33882db054900c624384850012006c00a8593006e00c4670807b103e10a44ba88b515e22adc40d4047964e01840cf81c8807b1fcc2fd877d0f0a279435d80d9012a046421786690a9230da01dc0f117c500c601d8037090200241e48095006100ee6938026806f121c242848108b20024013801b001600542938c431c1607bc0158c9316f620343fb803d045617fc19283270f0a0e4420d87471476323200ac009038218bc0138015057e00dc00d803b13aa16842cf843902aa03e40ae403b804e005416382c9056a002400d8037001600ec2288ce1077e03dc03c80c101a61fcc0418275008e34f2041c009004e03dc67082bf059213ec32f85f1010602e4074806e810701b40cd80e680f3006c0138079050a00042b6870f018e315c1bd407989f60934063403b806e009c00a82c9056a002400d800b086210cc6628aeb02ce03e4079856d0e1e00ec3f98b4904ea011c4798881123a235442588991af6020a023c923084a1df43bd89df1292391c3288b6f16aa2bfa01dc0c1012a1b5469e89230bfa1df44ef89e51ab204ba00ac62f006e0054004801b004e002c0e940158012009c00d800b006e037c00a8079007603dc07e40158036009c00a804681fb338400580b9074a012419282eb05c600f4074c1a101cf0ae4107825281bf009c00d8009001600dc01d843301f23314218807901720e941c180e88107052436f4079806e0024013801b0016106c02380f700f1011e0aa80fb008e10e203cc0370036009c004800b0076106c03c84510876037c073856d018e030404a808305722e52073c01315c6004452e893504bd037e20d815101720e9419082cf05d6037c2b6824b012a031c07140df8106248c2ff877d13ca04bc15c88831216173443489a1113502e6009815c80f310c42198cc501f213d40238011068e00f440683ab167d011e1d28e328077002401b802700ea01c401d8451017201e400b897314ba358406080d30fe6011c6d940d3804e17cc20182e88183054420d803880f302e401d844f00e201d401b8009004e006c00589b7068e0ac42718009004e006c00585a100ea00ec2278071006e02e44db834708a203f40da80c100f1011e212877b129220445b28046818317c459d40b983c600ea041c881123a04f46bd82e48077040c01bc037126600ea021c1c50bbd00ee01d8037090a121c00782610086009c16480090105002e28a800a81032204457808111fd00ee00d8485090e00dc007802700860b1c5e280f100c207ec01d800905922e8c2d08d85062e025e2a48db3032e02aa03cc1d900f205e2021c485090e00dc007804304c210ec22c80270012045c05c4043890a00dc243800f007600242408027006e010c3f983c9012a025a01dc0fb130d00de24384850902009c004803b056a) (ReplayFast.packedGroup 6 0x333c65941dd83ba24820f7c5eb027a37c400741ed91ea052442641eb8a3a14da088c3f10221028622a80a0825f17ac33181e5050e0a1409741e79492216a0f2c6630bd6339432c85ab02d9078e2578611096507661fa8a7683af06340048b44831b2b0c079856903ae14d421c8ac301e62fac4e0818d001d075e25d863f100d063625d8009031a159c5728df683ab029422883c483a730443fa8af50a7d045e110811683a305ec1108c1a839324640e48c9e839708cc1338a2503e50726004862311c506f667083c1078a2f141638508837723dc5c3886a8373069c0048d6e836f10645be41b5850e003a0d8c4a10e7e29a2005c1f70a96002c56441a796b6069c489418b83ee05ec10f816b1306064c2ba86cb0cb2252413a895882f307940c5414f829e04b609683e6829f0f9c0bc814e835312242cf8aca834f18b447341a19232213447a811f1189067e2d485ab001d066e2f78a0a832f11640c2ca170309063e37689710da21ba44ef817b149a05ac1ba830309ad024e049806a830b33cc455863111c105e61f3805d022a2a9a0b6c47b02d905de2f586630c2905d625d8561171905b623e800e82cf105433385e280970fc402541659c7e141c6cd84e2824316542cb800e818315f413985be80db0304605806c81830304108410f8a82151c1ad834481832fac0d582530e4e0a1403885ef011e043c0608405168626642368a9d125901b610585ef02ce06b410885e9098e01ac0c4808f04aa0594007813b024201b20b2c5ef00e6059414841678bde094c12c815902661c9c00781658912209430883e282c3195c32c8af90276003a0aec7bd13ea31a20acc25904a604cc148415591ee246c08fc39f023d028620a80a9078a2f1c050806a82a73304662806a82a313140c28b6b0a05052e26182f10207373423a8d3702063732054ccc91a0d01be0548455078901b609d8aee80d701ac037806d001d051e2ce859b001d05162608c2c827b122c244800e825f003c23d88208253357432c838d0cb504861f1840d055d030607f80c0823f05241fd84a2823b17cc505411995b62af208bc16b152100de01b83228223116c55d40e18bda144c3b14011883e0382007c0130022003c40d8c0f001232c2073c6eb0dfa0a7a070c51f18bd0326052814d01c1031e2f3856916d1019614082170c8202b422c8031059e0f82003c8f501ce226c03280070a26305406481110789001e2748869079a21341148921050223d43fc87c7123219b46768bb90e361bf4462833107f60e7c232800680cb242c47a80e7080a17bc426889b124221a40bd80c7110609240328bbf0c361bb428f85190da22314480804106e9031e47a80e70bde031a089c3c706c62bca063cd6f018e2d0c67340c991ea039c2f784050c36044412487af078e03241b182cd05da1d8c6b741118222028c12441119322130c2628798821b32cc6b78ce10982164436e40e781ce235a085c97709e1040e2fa83db0272079a07ec5ef151103de37b807316ee12b425a8115029d03c640a8009105d02060408b4e803b07dc1cf80410292128c3a187450d9e29bc3b88a6d061a13ac00e40ed85ea3512061c4151839011e06c8c3f008e1164061861f01d9011e30f804701db18846058914808f011c00486610c4623243ea8b5881d303a44684047808e082c123861f109e0024311883e808f0fc41e6861f008e036428985ed0292127c31280f1113a221c3308599168e03b432c40f18e861cb41f88a6881cf039c42640e98c42235a073c0e71135034e06988f7113a248446c884f11662ce44df40e788c22482023c0d90192144c02380090ab21984550859919e208741238ba107d602bc073888f1082232c07487330de22afc4528b47139a03b64c681c7050e0dfc03d40e994d2116406140e787d600242fc8445088610fc57487e70f6a223446e8815107e216c4648041029202cc06786b50d721acc35b89df0e32252437e87dd135e037e6228672815f213443488f51136239c46288d70292020c02080b31849011e21d85130bda011c60a8247015e037c426889b01ce248423088d681bf10ec02380af087e144c2f680d901d20f141e08d4f0146037c605892d1b6e24da06fc4c301bd03a630f88e881cf1ebc57980a31a9e2d82057c0d9187e23d2023c0d907d61074202841901ce187c0238210800f01040a486b70dd629bc0678175061a2eac15d80af0546001a073c84d10d223d444d892111ae23141408149045201040598aa3161d037e1538c6a81b3144c2f68667082a185206ac25904a604cc64040d396fe09ec39440cd85022232064c4b90a26265c15487b300c1031e54e8d6e81832fac69940bf97d60a4205cc4050bde30ac4cc409780e604e44ff8cf6811b17bc1e38d23011a005c4cc8d9507c9020e05983f10d5902063898a1317ad01f620e8c59144d01ee2468009091d01e6004810a80ef0e041c684b480b3147459140558bda17bc502404d844e05ec4c08a7e8097124c1e688e908ba10fc55d4047814626446a784c30ef100f625c87968077047c08e821680732abc4dd8ac6806f0e44524403583ee05dc0a5829e806313b44dc8aae805b03e452e402b817a103a013c65f1472196a00dc7670b19005635e816e8017311c52d4009804e006c00484710cca3252004c03719c2006c00a859308a2)))) (q (q (q (ReplayFast.packedGroup 6 0x6e44428b451966030c0378d45058e0afc0308df700d606940bc8bde8023004402c8885063a06e402dcb4304f617a202cc0110a3e007c029c86b0466246c4818cab1241007e0f581b8802f15042a283870689004620f86150f3e005c02983a3002204a409684491aca179c0dc860902561fa400740178022005c20f861d084204a43cf8615003e187c5df401780a60ea420f801102521e7c30a87110bce01642b7857300b60714108875f04a603540ac82591af21f24038808f12c2005a029c41f0c3a037402984ad096a04540308e450652185403b85e707060e2c3e481b880a7107c30e80f700a606dc0088129083e2efc30e86150c3e007a07bc41f16ee01da06ec41f0c3a0b1c195804901ba114c25b4077883e1e7c30a85ef0ded004607b841f0a3e199c30e83af00220f1c06d893a8023199c3d185e70a3e2e8406c80f7083e18741d78129057e0b1c0ad801101b603740618d05096a01dc03a8071092101de0e38077068a17942da85c7038615120adcc5d00ea0e2c0e340f7875e199c28f841f009203645d080f682ab19b402c411f823e1dd20a8c72f0ee2292443440df816608a406f411f847e01040a483fb073e1aec342874701a22eac08f809512cd053e2028af3047a0f1a0a6c155118d052e0958beb086610dc1c2800e825703e44b740ed897e083a06bc5f315961964142813c80bb035c20580ed02560174253845308aa266467b8c27183e0f1a02ecc9702960a9c58d80d701da0b3402e8533031217bc094840b13c632ca0a5c0d71636102c2f7815b07ca11e4594412b8bde102c30c80ed01ae0922076c0d70bde03b45d0814d08a6149409584f70bd104ae20585ef02b60f9423c810396522f3c16683c681db102c06b85ef01da056c1f28479094e2ca458d40ed825e102c076814b02062c6c6a7806a820704a42248cb281db102c06b80ed09520f1c20585ef199a01cc08140ed81ae3084229835d01da11d4081c1a30c0903b6205806f133204ac63240d7881617bc06b8a1b048e37e45dd8d2b014e12ac253845317f6308467b40d78252035c4908b5715be355a06bc12901ae072430f8d5081af102c2f780ed0c2a04bc25c810302960bcc12680d7094e0f8c05e814f1bf5035e2f7840b0c3612e40a5810305e62bcc06b809f08f2053e0a8800e81af102c2f783e301ae078a097c5ef081604a4659846d0892384a076c12901da32ca096ccb3025306e40a786630bd610540bb851d042604bc0f281f9097604a46b3812c832f15fc197414f832e053c20a8663036216642d785ad049604b60b6800f00e604b20d8c14f082a198c0bb81b119ca07a40d9859f0b9638c400741b3882a05dc0cb8524836310540bb8197029e05b42d08524832f065c09781b8832f198c20a8b7d029e15d400481ff0ffe061644d890b10d21f6c0d7414f8cc617ac12e814f0012097c446414f8366235c0c2899b036617ac331826503fe10540d88177001207840cb80d9029e116446281d9109906ce33185eb04ca06ca0cbc1ff0012149445e88cf108a0fd40cb8a7683c313a413141b1830a198c2f584150c3208740bb899b04ca07fc3d1851704c206c40f081e5121621a448c889b04ee09c20f0c6630bd609940d8889b0cc617ac1328415030a05dc28b81b1121617ac33182650f4606c448c85eb0cc6099420a81770c32145c4cd8261043a06c44a8816d03c2357413a8053001209cc434817b19121bb44b884f1059e09e41918b3d02fa151c13dc211099201aa13cc4a506320f02139c86904e33224376897112aa244a130c5eb0cc60994189425d88ee195a0a7c65d1aba053a0c2c25d0cc617ac20a817704c20994004852504c611dc0c242638ffe0d7a12ec41502ee147c33185eb04ca07fc12e80090392098c13887ff10d109c62f5866304ca07fc34580090aa2097c47342658cb2195c142816c84c71894441426193a206e212fc1b90c6204bc0ff425d9202002431188dc849b28c41d9424b8cc633ac0b68ce4836b167c0da8ce4805717cc09e856d0056003a122c475164108f61b18cac83df19845a381a903dd08ee1c483830861051e0a380570a0908d60b6865c8463127424f834d0e2d08be2be85b91572301a111c23f14d9053620a8c9700de31041ae814c843f17b44ae81b8842714644d2405980b226aa107c4bd00d507fe45881b3968a06c600487fe80cb15ec03241439492050c67741a389ee0aba0a6c3b306fa11d41ef411991ea0e7c48c4035844e00d203fcbb300fd02161f68084815f2ce4057410d87e206c2025c61f009503fe0868b4481f70fc40d940f581c60952051c5a314f101ae051806a81df03bc03540e381ea01aa04ec09d00d5027e04f806a819303ec035408f811e01aa00bc01701fd029611f8c68803b08fc00e4037806e075c25d8acd196500de06488d703f22474052884d07ee158448c890b0a92038c3c1877b0ee2284c44d8231016604641ea88c5059e0b242098869009200da071c8d7123a337442640c991ae07e448e80a5109a075c0fd8cdd0ef6284c0d140a5913607e448e80a5172a075c0fd8ac30456180c3bd8a13146a106c16489a2814b07e448e8ac311ae242c0528455082e0f2c16488c507e60b6406480ad0cea0462064c0a5082e11541e582b5029a0324071803f043a26b20fdc8e711ea116c46b41f983ae) (ReplayFast.packedGroup 6 0xd60248075006901fe024807e819701d402481228047012403a80228187012439b40b380ea2dd2058c075009224e2054c04900ea1a7a050c07500921a62031c0750092018a04cc0490d3502360248696810b012433b4069809219ca021c5ed0bd600446b2804319c206e42f58be703fe06942f380d50db9010e2f685eb002235940dc85eb17ce07fc021812b0241010e2f380690dba1f940218d3080df01bc0ff40778de21e1c557407580ea002403b87e680fb268c05440778c461fe203ac7fd0c3e1fe200fc4bf097a007a038c5151452076c4e6406f8ffe18c4473406b8c4613b446f405d835a069407180eb0672018202cc07102b101560e488d703f6231408c815107a1014e47a88e71136213408888d6809703bc03040499056012431e862301e1012630f882e808703cc0a5403f8c3e0042019cb4300d500be008891e800700fc463800312060b2448189210c4623a468a80490976075c26f4003923600fc46380430096248448f88f71ada1df43c187850f0e272c3b886bb0e8e1a1c3128623116623a402980030f6218ec68a888504de0ad441787cb0ffa3764105884f042208740a48a71012a128c22c837701960d24102812500be1cf42af4003856a35b43c386870f0a1d1c35d877b14261e0c3b8877d13be231c49088f7105e1f2c3fe843b088a110c02a88851b4209ac01980510d2e02ec34786af0e16025401780450796000c201809b11b205245998b0705422f5439e40558886111421d82b5118e20bc3e58dd9109e2ffc1e482430292236404a89af01a21a5c347870b005e011452484951795014e48f81c100a9012e490891f11ee0fac1fe8bd9109e012c4818053056a0154072812680ab368409340539a5622146d085fd0efa02ec4e580950f6210ec1e5404b8592321c6958095110a368405d4043807e248448d8dad1242154448184bb0086231a024c51100f1010e490855112061524558403f924200fc48180430a9236b425d87691965010e48f88f707f2246c2fd87830ee20bfc0dd403f923e23dc1fc891b0bf61e0c3b882ff124215440dd40338aa2201200fc09f078d0046008801f00660554019801f0a3a0b245fb81b88067007c0198885043e1064021851f124209ac481890d10d605ac44e8089137a1b8415a86d112e207445a6803f059e0c9a021c01f0832240c10f890d10d600cc442891b03ee015444e4033843e2434008886b113a089c4ce80331baa2482019c033133a01b40dc4033933a2364435889d044e24340bd8903003e004447b87cb0ffa012442783f1029202cc01984191242034c025891b00860e441d583a500a609d410d86ef0d761d1c07d844d0945014e6fb825304aa06f40ce80f9001d010e28f84190dee0ca403a8ae504760e2c0fe815900863382025c0b3044e05ec0fb855118f60574630876b0df205a42bf81428067213c46c889d11ee012c490401f803e221402e884f118e014c435805900ee12e428781b90f6600ca02cc0111242007c442805d109e240c02c804712361544037405980a621ac02e884f00ee231a00fc1b9003e12ec65481d70ed1007e435805d109e08e44638041105e1f2c3fe890302d6248400f87530da61b8c364819501322a342ad855d0d2e09ac61880290cf1007e463805311b221ac008805d109e240c00f80851242016411c804111ee0fb435d86850d3a0c340468499019e01f444e408d918e014c46c808500ba213c00888f707da2dc444e4085859e0b64070890c803f248447b891b010a1a145a7801e810b15440b5875309a501be46388f710d6047c0dd405990d6240c02e884f002223dc463805302d608e402088d907da20bc3fe862515221ad436686fb0e2a06640ca87dd039a09ac02c8b33016202cc101405d80a621ac44e841d133a221402e892100de05ac13580890dc225c44de82b5078203fc486817b14b101be0dc805d02ea240a02ec011113a2674442886b083a014c47b88c711b20fb448d81b9073e07dc10f890d05b2015448184bb03f213943b482b508ba0214184405380a6248202ac17b044205ac08b8bbc80a7014c3108adf1229014e029899d110a21ac44e8411118e243402e890302d6015202cc149047e033a029c05d080a17bc029805919ee0f9409c8b2902250166029886b109e227411688c70082004402c8c97089e32ca02cc2cf11ee231c42783fb056a0d8c1858af30e3a02543528a0080a70164029843b183e325a02cc4050bde33dc1f281390205014e435884f118e010400888f707f60b3c029891b073e0c3438c87450299014e0298249080a17bc60a89c918420232029c92110d6213c44e822d0022011c4868dd500da2d4a008c86b0022231c029891b01b22434037899d109e04bc02c407780b22432037c88500a6246c06c890d02ce1464481886b02d6004446384151242227402ac26b022e26f4366875903a20c0c5a64053882a06e4029890303f2015400c81b900a6240c25d876909ca0b2c03781ad002d01be02989030b6e06e425d84e10a1e182202ac1b900a6240c02a8ac30ad2028202ac1b900aa01bc659844905ae027a037cc1d196501560dc80531206004402a8a0a80b323641fa805880bb066c0dc405991b20a6444e4053924213340dc8c0b002216dc02e8dc300222674502401f98162432008c41f043e007c008866700a6)) (q (ReplayFast.packedGroup 6 0x244a005c0090252002c0208025003e00f400e805300861f4421182c90172036c1e3403d88762fe200fc025003a002c541840d0592276c1e3801f01da0922012c00b19e2002c20c80410086007430d804d1216240448c8055025223d4004803310d200f4124806d00490136020801d001604a402184230c36091c026405580161064020801d15421782020c00b003a010c0dc80090982168c281850105d60b9c08781df0f890076005851d0a3e007459b85170b75007600588690a2e242c44d817b0a3e246428e8901025223d400480330f8e089c02a81fb11ae007400585170a3e04a428e804d008224aa02ac0410016147c28b851d02520154495804c804b226c113817b03fe377c012404d90d2226c113891903ee242c0bd890111ea1f1c44185cd009a31a40e5857d0d9a1b2c36886d513be27944cf89490dfe2a34043820909e2086451f855304d20a8c045807e80ab002c20688691136089c28f891903ee145c485817b0a3a2404094884d03da015403688830b9a029408b86cc80ab226c0ff802504ee039a020c00b10d2226c113851f123207dc28b890b02f61474480812911ea010c307804100aa33e442681ed010216ac072813d01d1020632c80d704ea039c012405590d224640fb889b1216220c2e68d63009a15d406b40418c1e002c434889b0a3e145c485851d1202246400480330252010c01e82470316220a01ec8d703f621a444d822702f623d43e3801d909a07b40298083021a11041a5872f0e660e5c36886f103e6037a005c12911ea0024462800b003a07ec46b83ed10d20104289803c8083002c33080430c2a107400e88d7025223d446283ed021500f6485813f158900760058661003a00f42ba859f0b42003c09e8ce5050e06140ff403d801600744858661118a04a4021898d0352196406b848b027a07fc0ed889b06c214644348e171202063c441810701fa0b3c089401d8cc2144c2cc89e9003a26340d4848b07b2051a00ec6611399002e094800b109a00f40f684e9003a21a201ec009034e00f421d890b0016015448089190252002426085a30f3a074c64b81fa807b242c0dc800b109a2314094803d0e8a068201ec8690082246409488f507f604643688719061a0b3c3bb81730445002e0dc800b007a020404b814f098e132404f4097815e074c04b819e815f04a40048143192e017c1ac88130a7e19a42d4813d001e02f44cc4081823a00f620e88c51232002c485812911ea002401988d717ae1cbc39687190e862b6453e82b508760f02005c12911ea246446281190012010c01e841d10d224044ce88830b9a002c48984c10b46074c0408a490a92028c1e0812900120d6409c4081923223d40058913098208cc3b786cf0e5a31a40b9850b059e1e5c0fd88d707da0f4202ac869025221340f6803d003b08fc09488f5118a0fec48c8119001200cc485801d010210ec46b8115192e1ae415a8c78807b21a446281290232143c25c88f5001200cc01e88d707da138c15a8055109a2eac3898a130106226a02ac50f0972010c01e80af02ca05cc09488f5118a235c1f68009006607ec43489190232220c3e38a11043a226c0fb84e10a92296c02a81510ede1dd416886ad0d9e1d1c05a819317e210f406c40af918a04a447a8009133a21341fd803d015d0446277867d156903a613a8ce480e301c41f78c3f172901c62fc87f3124e0fac0388a1d0fdd01c6445822500e2233442c816b1a3217f2038c2c91346007c2728ac301d1016e28a859900e2071a023ccb3034e099408f8827046900ce4738cb30372011c09488e311b6216c02181f700de044441f805b1726304c43a8275162600cc108405b808e238c42d812d11ba154437e8c4b10ea06e4021805a8223048c37e885b008e238c09688dd0aa232cc09481230ede292446d81f70222126c31b812b0541048e02388e3025a23742a8885b1896049a088c04711c604b446e85510f221ec409340478372216c0238875046604b446e816b11ce32cc33080430b26285c31281ff15f205841bf888d038e022428986db11be25240884047911a048c0ff81550a3e22dc02388df11ce32cc330812911b6216c0a68107107e0b6407e88c88247055428f88b7008e237c659866110b6010c1278af9024a04f4464888d1012048c50d883e82ab011c46f88e71966198409488db10b6010c2fc8a190c2a20fc446814d03fe07bc0918ae8829b319c4184047808e239a0a1c405192e04e64d18456825b06e40218a0a8257089c4464127933a21d2092c04303fe2d1c0da865681cb08a467680e50df1048e4648809083a20fa08fccb30c46223413a80430be2239446f8dcb10b50046315801081730b24193832b06fa1d344ed4097812e02e208acaf3192e02546fa80b88227010c20283e516520842088c17b00862564637827516320042085c009015d01ce02186150cce2a84003405989921512016c0091ade00b429c834317da33840d28c6c805b03e4004802d00e6365c0d2805880e704ec638402d80e627040164103835a2f7a07fc0c9086d010e2f5804281ef045c37440f184d2185a072c94912b101d605480688087010c6594049809201d411740e180ea012411840df809201d406f40dd80ea01240cb40d9809201d40af40d5809201d42c740d38092042a068c0491a21033e03a804908d1) (ReplayFast.packedGroup 6 0x2c45b802904d6279410387850e8e1dec5098cb30c421ffc30f895b1192006c22c8b9d1806330c011401b99661ffc4ad88c9050e046c3bd89490f0625c43108b5b0c3e013c00080330e9e197444688df0cde01042db806300362832014c03311ca013c00088db0bfe1e143a38cb30ffe0dac1c9800f093a256c22f88c8804309ac027803311ca000446d802b161217fc3be89cb0f6206fc3c386870f0a1d1c3c1897113ca32cc5ad86250c3e1ed42ba85a30b26067c46f88e3023615442ab8e0100d613bc01483730152028436080690dea05c4078817b0505002e135804f0066239400088db005617fc3be89e5040e1e1c343877b129232cc3ff8031004209d41438d1d01e20a6c599888d0f82050458e800b06d602a45c4402196b61ffc01988e5009e00ac2ff877d13961ec42a4802505fe00c401085410a7e005412a402184d6013c01988e50002236c0158b090bfe1df44e587b1037e279410387850e8e1dec5098cb316b6179c25d802711ba116409e8c7d0ab612744648b05004100c66598b5b19361ffa015ccb316b61ffc00088db006623941fc83fd00e222dc41f8c9b0055009626487ce804700cc472800111b608dc1fc85ff0efa27942a489d711c209ac02988a311d21ed446f85f10b46028c3cd888d065a022400e803b037e09d413e8099010a009c32c80b10ece116409e866f072623242db82d50b160de2002c095014e03ec41f400191ce008c473862111c2223400288dd097601444748acd119200f401988e5000222dc1f9806710ea239c135804f0bfa223401d877b12921e0c4b8877100a2124c3da80730082033c1ca857d00aa170a011c02511c5000602288df0002012c471400180662394446822b082617f43bd8949006223a401c8001114606bc42d40018066239411585fd0ef625242ba857711c2000446488e7000a013446e40018066239411580230be62714122865f015a04dc5278001050a228a01cc03311ca08ac2fe8a5f10b500c601988e5111a08ac2fe877b12921e54066857b007200c410b8065079e2322022c88d143e2374274804500da238a022c045075e199402d40238046012e01288e6804700cc47288e30096232422c87b5111a08ac01188b707e6180c3c1877b12e201cc02e88dd00db01b447340739426301416c894707ae15f4069405d88b2012c02888e9111a008c01988e5045622dc46483f30c061dec50983d10096232416c803d8122237a011c8e3111a239c00288dd00a223a40118625114600f4209894f094e33243108659018e2382028c61f11cd012e23b8044807b00f4022828500dd011665188e8807b04ec0b682908047328c474816d0b56069a00bcdf3002d007e0f4813b071a003a00ac1ab034a017400783350f86012a002c03311ca08ac3da8551003e01b400a85fd0ea21dc44b8800502fe1df43bd84d109a62c5427889cb1292058c10a827f01ba1c2401e8c7d06a6008c1808044807b09bc14a808506921712011c551003e1dc40f3401f806623943c18aaf1119005601988e50aa22abc3be89df00da1e0c3b889cb0f6a007c52485c503ea00541a987b100ce21d200ac551155e1df44ef84d30f0636ec4b88771139608ac0288637007600f4011801480a3154463e87b104de034200fc03311ca1544557877d13be01b426987830ee225c406084d11b761dec4a489cb04561ed41a4801f18fa09b43d8826f01a202144ac827f0161007e2a8803311ca2abc3be89df00da13441a484d30f0636ec3c3868712e21dc41158637007600f435e86c3004604442de82a1003e126c2234023955e1e0c3b8855112e203043bd89490efa277c115805101760424011406d8066239455787830ee21df44e589df0f6a08ac2a8806d0cfa170461181f109a201cc1a4887504d602ec3d8803b021202cc06140738b6e00cc47285510c4a228c46f8aaf0f061dc403685c100e607c433e807d0ef625243be89df0456134c5ad8cb30b46020a039c03311ca2abc3bd89490efa277c115815700e631bc13a88e90c422384040874e80db237c03685790b0223844b188e8810717c4100816f0d821a9c0c1821504ea197c040c2530c0e06ac03fc16d0cdd01f601988e5155e1e0c3b8855114ce29241b8806d80662394557822b00da09ac0e0887480e7055c10a406d8ef625243c187710aa2188430f8c7700760352033c033038101560fb885a80a718944734025804a1ffa027c03311ca090442d404d8976002401988e50c7a011c1ff8a5f116e15d416484130bd2031c03e404790b600244354041830209f410a403d89d2037405885bf06da01aa01dc7870d0e1dec4a4827f00760a72012ccb316b619942c98046803f09bc082401d84561df44f282070f0e1a1c3bd8949009e30f4599808d01162fd2005c08b042d001e005801d007a007c4628025080a04bc003401f803e007420c851f00e5009644d803d1216007442688d7101221a200fc00b004a002c5ab8920803b00f400f899d10d2226c485817b0016248400e890111062efc033851f031e231201ec00b004b010c4ae8d56803f226c0218a11048e220c00e841d043a002c0ee88691202007c48580f712b1007e0218a11048e10740058921003e24645f388b10c52239c0ea8d4f03720514593879b030d007e00585b71aae302c5df401d8016248402186271416))) (q (q (ReplayFast.packedGroup 6 0x1c2638541035604f40b680110a7d001e002800f0016116400180010c46001c48e806f196631fc0b6813d00e217ec3bd8a1311360014000862311ae247403883d3166a02b4426809f012500461c289c100f5003e00580030012001c0378cb30022131c047800f091204f40d580230a85003e001806f000e002400884c7001d00462a080150a7d003e0058135000601bc6598021000a001c04780030002188c46b800b00322404004891d19660e1423d80a300e2242c2fd889b001e0874112820d1105003e002806f0d420004311891d0ef6284c69782db17ae1f1c009400b800a000c0008623123a32cc44d800f0bce130432f890b04ea002a007c00300de00242a080070a7e005412a800500121504001806f000e14fc00a81ab0002188c659889b123a09d4143800f067e0cd41158017003617cc46b80770021006e0028003001214fc0378541035632cc143800f066a0cfc00b80010c46226c48e822b070609d400380150036235c00e877b1292004610b895f015a0044426401d800a000431185fd1239006e56883e907d602b44a54019800601bc00484bb0a82001c29f801504aa001400180010c462474659889b04ea282c2f8800b1215004604e8092801300140018cb30002188c00880370be21584003806f0012035c4ad866f08ee392c68786f28013001400180010c46235c659806f0022158401b8ac3123a19d40808007193600140008623123a17f43c386870ef6284c4a4889b196617c40e4806f00321bcc13a8287059e002410b895f001e34bc05b836b006a21a200cc0050cb201fc32f4013819621a2008c005000600043118549123a0704055400b9b9621a2004c22b1299001e00180010c4601bc44d8b13000a000c03780010c4624741158275155e1dec4a4821502e6040a001c009168a004407c8003019206b426480070a8e094c01289610521001e0048b45002203e400180c900162c4a001c01b000a0024003802f084e2d140088343098e03cc21582d70a922c9c0e4800308de06ac2a385751786011a003c61f00122d1400880070032054c009805f12ea007c6fb401b800a00245a2801101f2004c4ba8121068610c4003861f0892000a009c009168a08140048b45002203cc07c842b098e0d0c03082d706ca2d8c00981ab0a8e007c129401180122d1412c81a519c2052a003c009168a03cc21680110192131c003801b16ce194a00dc009168a004406484c7085a03e400d801303d219a41b38df6803700140048b4500220324003891d01f2048448c85751202131c21680f30b4a0e2c48587d3056a0d8c0308d350a9213443a5875113be267c3c1876d09de17f42e0819110d10046002842d00122d1407c80f3124224740d684c9132601642ba81210a920d9c0eb891900c237dc4808cbf131e05cc02b83a10702242c03c828d0eb225c453d89df0f061dbc26885fb0b7e0ad41f5830706422312003c0f901e60d0c263818d19a619a403082c3001d001600281ff002200140ff80090c620002002c1b9000e00140218688801b2a2c2f44007808600145898007001a06ac0d2802d040a33840078385168603fa003c0051626010c0038b43011e096a003c01b000e0d9c1ac8542800f001400d8257000d006e02183c50792106450584da800f00145928060800b0014128801d00862d0c0478a0b0266002c00d80ef0192001c572812908ae0cd466c854280370f141e4841909b5001e003801b007d008e1a2817d06b20f2200ec0431539006e1438285001d0016002800d8002188c003400b833e3202002c02d001202fa000c8e7001621d410880010066239402788db196600342f980710bfe1e1435d88c9111a002c0028874801b2d6c5a185e916b6002c13d8874801732cc5ad87ff009e00cc472800111b61ed4135802b0bfe1df43bd89e51426081c0058445088600341b5801b005217c4446801d04ea009c22c8023011a1abc010895b11922f34534809a8053237c00d800d06d6013c01988e5005617fc3bd8a130f0625c46598b5b0ffe26a4464895b0043326c007401b801a002c319803311ca013c00088db005617fc3c1877119662d6c2ba85931582238a006c03311ca013c01585ff0f0e1a1c135801b004200341508d1d039e02a401d888c801b1ed400088db0016110c222801b00460234357802104d6013c01988e5005617fc3be89e5040e1e1c343877b129205040a480a90136003404582191119008e027803311ca00ac2ff877d13ca099c42d40218002236c0058443088a10ec135804f0066239401585ff0efa279410380950f0e1a1c3bd8a1316121ed435580691486052441f809b0d7e2f34464401b8002236c0058443088a00cc472804f005617fc3c386870ef625241358b090f6a125c1508d1d1486223458e827f00e9002e01988e5009e000446d802b0bfe1e143a3877b12921e0c4b8877d139609ac5848cb30c422d6c30f87b50f6215240df80210062002c45b802900361f040118459111a00ec01c88df0e9e028c13a8383191605cc3bb40398082028403187390ece11ac506858d0aae0122011c02b004200cc472800111b6013c2ff877d13961ec4018800b116e00a41358b09037e279410387850e8e1dec4a486210c3e1ed45ce8c0301c2008c020888c803700ac010803311ca000446d804f0bfe1df44e587b10062) (ReplayFast.packedGroup 2 0xa1c0048b1301e90026001806f001234d400280030002188c659800700de067c14385ab123a095409880eb16f2018444d822b000600043118cb3000e168c485800b19d20af4159400b800600043118cb3000e168c2ba80c512e21e0c00e4009800632cc003806f033e0a1c29d40078016000c659806f0012)) (q (ReplayFast.packedGroup 1 0x179c26484c701c60032000c0031966001c037819f050e000429882528003002400180010c460b3c44d800b000a08ac48e4009800632cc0378007033e) (ReplayFast.packedGroup 0 0x6e40018cb3000e01bc0cf82870002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1269,(R u106 Z2250 106),(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4060,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1541 32),Z2420,Z3333⟩,⟨⟨Z633,(R Z4151 u126 126),Z633,Z633⟩,Z1800,Z2641,Z3619⟩,⟨Z916,(R u71 Z1994 71),Z2814,Z3861⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4004,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1377,Z2268,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u106 Z454 106),Z4080,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R u32 Z1613 32) u64 64),(R Z2460 u64 64),Z3384⟩,⟨⟨(R u7 Z695 7),(R Z4167 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1846,Z2694,Z3683⟩,⟨Z1035,Z2034,Z2841,Z3902⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u32 Z1393 32),Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z521 u91 91),Z4109,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u106 Z1724 106),(R u121 Z2525 121),Z3488⟩,⟨(R u32 Z749 32),Z1892,(R Z2748 u125 125),Z3759⟩,⟨(R u6 Z1077 6),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z2881 u52 52) u64 64),Z3930⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4042 u84 84),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1485 32),Z2388,Z3295⟩,⟨⟨Z575,Z4135,Z575,Z575⟩,Z1772,(R (R Z2589 u82 82) u122 122),Z3568⟩,⟨Z849,(R u70 Z1947 70),Z2780,Z3792⟩,⟨(R u71 Z1150 71),(R Z2218 u105 105),Z2909,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1293 u25 25) u58 58),Z2254,Z3087⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4065 u91 91),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1581 u91 91) u96 96),Z2425,Z3341⟩,⟨⟨(R u6 Z651 6),Z4155,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1820 u52 52),Z2645,Z3633⟩,⟨(R (R Z948 u84 84) u91 91),(R u71 Z2002 71),Z2824,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4010,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1381 32),Z2304,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u106 Z466 106),Z4084,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u65 Z1673 65),Z2467,Z3390⟩,⟨(R u71 Z714 71),Z1850,(R Z2698 u84 84),Z3716⟩,⟨Z1043,Z2048,Z2846,Z3908⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4028,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u106 Z2356 106),Z3245⟩,⟨⟨Z527,Z4123,Z527,Z527⟩,(R u106 Z1733 106),(R u121 Z2532 121),Z3501⟩,⟨(R u32 Z758 32),(R u6 Z1918 6),Z2753,Z3763⟩,⟨(R (R Z1105 u82 82) u94 94),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2890,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z4046 u84 84) u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1493 32),Z2406,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,Z1777,Z2594,Z3574⟩,⟨Z858,Z1952,Z2786,Z3825⟩,⟨(R u71 Z1156 71),(R Z2222 u105 105),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2259,Z3097⟩,⟨⟨(R u65 Z405 65),(R Z4070 u91 91),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1585 u91 91) u96 96),Z2434,Z3355⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1828,Z2676,Z3651⟩,⟨Z956,Z2011,Z2833,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1385,(R (R Z2323 u105 105) u125 125),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z481,(R Z4088 u126 126),Z481,Z481⟩,(R u65 Z1685 65),Z2484,Z3417⟩,⟨(R u71 Z723 71),Z1879,Z2730,Z3722⟩,⟨(R Z1053 u69 69),Z2059,Z2855,Z3916⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4032 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1468,(R u106 Z2362 106),Z3255⟩,⟨⟨Z553,Z4127,Z553,Z553⟩,Z1748,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3512⟩,⟨(R Z789 u96 96),(R u6 Z1924 6),Z2764,Z3780⟩,⟨(R u7 Z1127 7),(R (R Z2191 u41 41) u59 59),Z2897,Z3941⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4051,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1500,Z2411,Z3317⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,Z1786,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3579⟩,⟨Z868,(R u7 Z1968 7),(R Z2801 u126 126),Z3829⟩,⟨(R u32 Z1172 32),Z2230,(R u121 Z3036 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3999,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1346 u25 25) u59 59),(R u106 Z2263 106),(R Z3101 u122 122)⟩,⟨⟨Z433,(R Z4074 u91 91),Z433,Z433⟩,(R u32 Z1595 32),Z2444,Z3376⟩,⟨⟨(R Z682 u94 94),(R Z4163 u126 126),(R Z682 u94 94),(R Z682 u94 94)⟩,Z1837,Z2684,Z3656⟩,⟨(R Z977 u52 52),Z2022,Z2837,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1389,(R (R Z2328 u105 105) u125 125),Z3178⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,Z1705,(R u121 Z2516 121),Z3436⟩,⟨(R u71 Z730 71),Z1884,Z2739,Z3754⟩,⟨(R u6 Z1069 6),(R u106 Z2154 106),Z2862,Z3924⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4038 u84 84),(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2382,(R Z3259 u125 125)⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,Z1754,Z2570,Z3546⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),Z2768,Z3786⟩,⟨(R u71 Z1142 71),Z2201,Z2904,(R Z3946 u84 84)⟩⟩,⟨⟨⟨Z315,Z4056,Z315,Z315⟩,(R u32 Z1537 32),Z2415,Z3321⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,Z1796,Z2625,Z3614⟩,⟨Z905,Z1979,Z2809,Z3854⟩,⟨Z1186,Z2240,Z3052,(R Z3975 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3981 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1290 u25 25),(R u106 Z2251 106),(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4061 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1560,Z2421,Z3335⟩,⟨⟨(R u6 Z644 6),Z4152,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1803,Z2642,Z3620⟩,⟨Z921,(R u71 Z1997 71),Z2818,Z3862⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4005,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1378,Z2269,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u106 Z457 106),Z4081,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u1 Z1644 1),(R Z2461 u64 64),Z3385⟩,⟨(R u7 Z703 7),Z1847,(R Z2695 u84 84),Z3689⟩,⟨Z1037,Z2042,Z2843,Z3904⟩⟩,⟨⟨⟨Z162,Z4025,Z162,Z162⟩,(R u32 Z1394 32),Z2343,Z3242⟩,⟨⟨(R Z524 u91 91),Z4110,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1725,(R u121 Z2528 121),Z3489⟩,⟨(R u32 Z751 32),Z1895,(R Z2750 u125 125),Z3760⟩,⟨(R u70 Z1086 70),(R u106 (R Z2165 u105 105) 106),(R (R Z2884 u52 52) u64 64),Z3932⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4043 u84 84),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1487,Z2389,Z3296⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,Z1773,(R (R Z2591 u82 82) u122 122),Z3569⟩,⟨Z852,(R u70 Z1949 70),Z2782,Z3817⟩,⟨(R u71 Z1152 71),(R Z2219 u105 105),Z2910,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2255,Z3088⟩,⟨⟨(R u1 Z370 1),(R Z4067 u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1582 u91 91) u96 96),Z2427,Z3351⟩,⟨⟨(R u6 Z653 6),(R Z4156 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1823 u52 52),Z2646,Z3635⟩,⟨(R (R Z949 u84 84) u91 91),(R u71 Z2003 71),Z2828,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4011 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1382 32),Z2306,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z468,Z4085,Z468,Z468⟩,(R u65 Z1676 65),Z2477,Z3412⟩,⟨(R u71 Z717 71),Z1851,(R Z2699 u84 84),Z3718⟩,⟨Z1045,Z2049,Z2847,(R Z3910 u91 91)⟩⟩,⟨⟨⟨Z189,Z4029,Z189,Z189⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2357,Z3246⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,(R u106 Z1736 106),Z2537,Z3508⟩,⟨Z761,(R u6 Z1920 6),Z2754,Z3775⟩,⟨Z1110,(R (R u106 Z2169 106) u122 122),Z2891,Z3937⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4047 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1494 32),Z2408,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,Z1778,Z2613,Z3575⟩,⟨Z860,Z1958,Z2791,Z3826⟩,⟨Z1158,Z2223,(R u121 Z3026 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1339,(R u106 Z2260 106),Z3098⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4071 u91 91),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1586 u91 91),Z2435,Z3372⟩,⟨⟨(R u70 Z670 70),(R Z4160 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1831,Z2678,Z3652⟩,⟨(R Z973 u52 52),Z2016,Z2834,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4015 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1386 32),(R (R Z2325 u105 105) u125 125),(R u61 Z3166 61)⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,(R Z1687 u105 105),Z2485,Z3432⟩,⟨(R u71 Z726 71),Z1880,Z2733,Z3724⟩,⟨(R Z1054 u69 69),Z2060,Z2857,Z3920⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4033 u84 84) u91 91),(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u106 Z2366 106),Z3256⟩,⟨⟨Z555,Z4128,Z555,Z555⟩,Z1749,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3514⟩,⟨(R Z790 u96 96),(R u6 Z1925 6),Z2765,Z3782⟩,⟨(R u7 Z1129 7),(R (R Z2193 u41 41) u59 59),Z2900,Z3942⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4053,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1506,Z2412,Z3318⟩,⟨⟨Z616,Z4144,Z616,Z616⟩,Z1789,(R (R Z2619 u52 52) u59 59),Z3602⟩,⟨Z898,(R u7 Z1976 7),(R Z2805 u126 126),Z3830⟩,⟨(R u32 Z1174 32),Z2231,(R u121 Z3037 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1347 u59 59),(R u106 Z2264 106),(R Z3102 u122 122)⟩,⟨⟨(R Z443 u42 42),(R (R Z4075 u91 91) u126 126),(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R u32 Z1609 32) u64 64),Z2450,Z3378⟩,⟨⟨Z686,Z4164,Z686,Z686⟩,Z1838,Z2685,Z3658⟩,⟨Z1031,Z2023,Z2838,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1390,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,(R Z1715 u42 42),(R u121 Z2519 121),Z3437⟩,⟨(R u71 Z732 71),Z1886,Z2742,Z3756⟩,⟨(R u6 Z1073 6),(R u106 Z2156 106),Z2863,Z3926⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4039 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1480 u89 89) u125 125),Z2383,(R Z3260 u125 125)⟩,⟨⟨Z567,Z4132,Z567,Z567⟩,Z1760,Z2573,Z3563⟩,⟨(R u65 Z837 65),(R u70 Z1941 70),Z2770,Z3787⟩,⟨(R u71 Z1144 71),Z2214,Z2906,Z3948⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4057,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1538 32),Z2416,Z3327⟩,⟨⟨Z625,Z4148,Z625,Z625⟩,Z1797,Z2629,Z3615⟩,⟨Z907,(R u71 Z1988 71),Z2811,Z3858⟩,⟨Z1193,Z2241,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R Z3976 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3982 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1291 u25 25) u58 58),(R u106 Z2252 106),Z3083⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4062,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1575,Z2422,Z3337⟩,⟨⟨(R u6 Z648 6),Z4153,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1806,Z2643,Z3629⟩,⟨Z937,(R u71 Z1999 71),Z2819,Z3863⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4006,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1379,Z2274,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u106 Z460 106),Z4082,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1661 u41 41) u49 49),Z2463,Z3386⟩,⟨(R u7 Z704 7),Z1848,(R Z2696 u84 84),Z3690⟩,⟨Z1039,Z2043,Z2844,(R Z3906 u84 84)⟩⟩,⟨⟨⟨Z163,Z4026,Z163,Z163⟩,Z1395,Z2345,Z3243⟩,⟨⟨(R Z525 u91 91),(R Z4111 u126 126),(R Z525 u91 91),(R Z525 u91 91)⟩,(R u106 Z1727 106),(R u121 Z2529 121),Z3491⟩,⟨Z752,(R Z1900 u69 69),(R Z2751 u125 125),Z3761⟩,⟨(R u70 Z1093 70),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z2885 u52 52) u64 64),Z3934⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4044 u84 84),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1488,Z2390,Z3298⟩,⟨⟨Z577,Z4137,Z577,Z577⟩,Z1774,(R (R Z2592 u82 82) u122 122),Z3570⟩,⟨Z854,(R u70 Z1950 70),Z2783,Z3823⟩,⟨(R u71 Z1153 71),(R Z2220 u105 105),Z2911,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2257,Z3095⟩,⟨⟨(R u65 Z396 65),(R Z4068 u91 91),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1583 u91 91) u96 96),Z2430,Z3352⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1824 u52 52),Z2674,Z3642⟩,⟨Z952,(R u71 Z2004 71),Z2830,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4012 u126 126),Z88,Z88⟩,Z1383,Z2311,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z474,Z4086,Z474,Z474⟩,(R u65 Z1679 65),Z2482,Z3413⟩,⟨(R u71 Z720 71),Z1852,Z2700,Z3719⟩,⟨Z1048,Z2051,Z2849,Z3911⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4030 u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2359,Z3247⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,Z1742,Z2541,Z3509⟩,⟨Z778,(R u6 Z1921 6),Z2755,Z3776⟩,⟨(R u7 Z1116 7),Z2170,Z2892,Z3938⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4048 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1496 32),Z2409,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z610,Z4141,Z610,Z610⟩,Z1780,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3577⟩,⟨Z863,(R u7 Z1965 7),Z2792,Z3827⟩,⟨Z1163,Z2228,(R u121 Z3027 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1344 u25 25) u59 59),(R u106 Z2261 106),(R Z3099 u122 122)⟩,⟨⟨Z421,(R Z4072 u91 91),Z421,Z421⟩,(R u32 Z1589 32),Z2437,Z3373⟩,⟨⟨(R u70 Z674 70),Z4161,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1833,Z2679,Z3653⟩,⟨(R Z975 u52 52),Z2017,Z2835,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4016,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1387 32),(R Z2326 u125 125),(R u61 Z3167 61)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,Z1693,Z2486,Z3433⟩,⟨(R u71 Z727 71),Z1881,Z2736,Z3743⟩,⟨(R Z1056 u69 69),Z2061,Z2858,Z3921⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4034 u84 84),(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u106 Z2368 106),Z3257⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1751,(R (R Z2564 u49 49) u52 52),Z3515⟩,⟨(R Z791 u96 96),(R u70 Z1935 70),Z2766,Z3783⟩,⟨(R u7 Z1130 7),(R (R Z2194 u41 41) u59 59),Z2902,Z3944⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4054,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1534,Z2413,Z3319⟩,⟨⟨Z618,(R Z4145 u126 126),Z618,Z618⟩,Z1794,Z2621,Z3610⟩,⟨Z900,(R u7 Z1977 7),Z2806,Z3831⟩,⟨(R u32 Z1178 32),Z2232,(R u121 Z3039 121),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z1375,(R u106 Z2265 106),(R Z3104 u122 122)⟩,⟨⟨Z448,(R Z4076 u91 91),Z448,Z448⟩,(R (R u32 Z1610 32) u64 64),(R Z2456 u64 64),Z3380⟩,⟨⟨(R u7 Z691 7),(R Z4165 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1839,Z2687,Z3660⟩,⟨Z1032,Z2025,Z2839,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1391,Z2331,Z3211⟩,⟨⟨Z507,Z4107,Z507,Z507⟩,Z1720,(R u121 Z2522 121),Z3439⟩,⟨Z735,Z1889,Z2745,Z3757⟩,⟨(R u6 Z1074 6),(R u106 Z2158 106),Z2869,Z3928⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4040 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1482 32),Z2385,(R Z3261 u125 125)⟩,⟨⟨Z570,Z4133,Z570,Z570⟩,Z1763,Z2579,Z3564⟩,⟨(R (R Z840 u82 82) u89 89),(R u70 Z1944 70),Z2771,Z3789⟩,⟨(R u71 Z1146 71),Z2215,Z2907,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4058,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1539 32),Z2418,Z3328⟩,⟨⟨(R Z627 u69 69),Z4149,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1798,Z2630,Z3616⟩,⟨Z911,(R u71 Z1991 71),Z2812,Z3859⟩,⟨(R (R Z1210 u84 84) u96 96),Z2242,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1292 u25 25) u58 58),(R u106 Z2253 106),Z3085⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4063 u91 91),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1576,Z2424,Z3339⟩,⟨⟨(R u6 Z650 6),Z4154,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1810,Z2644,Z3632⟩,⟨(R (R Z945 u84 84) u91 91),(R u71 Z2000 71),Z2823,Z3864⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4008,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1380 32),Z2276,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u106 Z463 106),Z4083,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u65 Z1670 65),Z2464,Z3388⟩,⟨(R u7 Z706 7),Z1849,(R Z2697 u84 84),Z3696⟩,⟨Z1041,Z2045,Z2845,Z3907⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,Z1417,(R Z2351 u42 42),Z3244⟩,⟨⟨(R Z526 u91 91),Z4112,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u106 Z1730 106),(R u121 Z2531 121),Z3498⟩,⟨(R u32 Z755 32),(R Z1901 u69 69),(R Z2752 u125 125),Z3762⟩,⟨(R u70 Z1099 70),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2889,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4045 u84 84),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1492 32),Z2394,Z3307⟩,⟨⟨Z578,(R Z4138 u126 126),Z578,Z578⟩,Z1775,(R (R Z2593 u82 82) u122 122),Z3572⟩,⟨Z856,(R u70 Z1951 70),Z2785,Z3824⟩,⟨(R u71 Z1155 71),Z2221,(R u121 Z2936 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),Z2258,Z3096⟩,⟨⟨(R u65 Z399 65),(R Z4069 u91 91),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1584 u96 96),Z2433,Z3353⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1825 u52 52),Z2675,Z3645⟩,⟨Z954,Z2005,Z2832,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4013,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1384,Z2317,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,(R u65 Z1682 65),Z2483,Z3415⟩,⟨(R u71 Z721 71),(R Z1876 u5 5),(R u61 Z2702 61),Z3721⟩,⟨(R Z1051 u69 69),Z2054,Z2850,Z3912⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4031,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1428,(R u106 Z2360 106),Z3254⟩,⟨⟨Z552,Z4126,Z552,Z552⟩,Z1746,Z2560,Z3510⟩,⟨(R Z786 u96 96),(R u6 Z1923 6),Z2758,Z3778⟩,⟨(R u7 Z1118 7),Z2188,Z2896,Z3940⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4049,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1497 32),Z2410,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,Z1784,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3578⟩,⟨Z866,(R u7 Z1967 7),(R Z2800 u126 126),Z3828⟩,⟨(R u32 Z1168 32),Z2229,(R u121 Z3028 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1345 u25 25) u59 59),(R u106 Z2262 106),(R Z3100 u122 122)⟩,⟨⟨Z424,(R Z4073 u91 91),Z424,Z424⟩,(R u32 Z1590 32),Z2439,Z3375⟩,⟨⟨(R u70 Z677 70),Z4162,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1836,Z2681,Z3654⟩,⟨(R Z976 u52 52),Z2019,Z2836,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4017 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1388 32),(R (R Z2327 u105 105) u125 125),(R u61 Z3168 61)⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,Z1696,Z2487,Z3434⟩,⟨(R u71 Z729 71),Z1883,Z2738,Z3746⟩,⟨Z1057,Z2063,Z2859,Z3922⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4036 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1478 u94 94) u125 125),(R Z2379 u126 126),(R Z3258 u125 125)⟩,⟨⟨Z559,(R Z4130 u126 126),Z559,Z559⟩,Z1752,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3545⟩,⟨(R u1 Z795 1),(R u70 Z1938 70),Z2767,Z3784⟩,⟨(R u71 Z1139 71),(R Z2195 u59 59),Z2903,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4055,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1535 32),Z2414,Z3320⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,Z1795,Z2623,Z3613⟩,⟨Z903,(R u7 Z1978 7),Z2807,Z3832⟩,⟨(R u32 Z1181 32),Z2233,(R Z3050 u91 91),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4003,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1376 32),Z2266,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u106 Z451 106),Z4078,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R u32 Z1612 32) u64 64),(R Z2458 u64 64),Z3382⟩,⟨⟨(R u7 Z694 7),Z4166,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1841,Z2690,Z3661⟩,⟨Z1034,Z2028,Z2840,Z3901⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u32 Z1392 32),Z2332,(R u61 Z3225 61)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,(R u106 Z1721 106),(R u121 Z2523 121),Z3472⟩,⟨Z739,Z1890,(R Z2747 u125 125),Z3758⟩,⟨(R u6 Z1076 6),(R u106 Z2161 106),(R (R Z2880 u52 52) u64 64),Z3929⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4041 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1484 32),Z2387,(R Z3263 u125 125)⟩,⟨⟨Z574,Z4134,Z574,Z574⟩,Z1768,(R Z2588 u122 122),Z3566⟩,⟨Z847,(R u70 Z1946 70),Z2777,Z3791⟩,⟨(R u71 Z1148 71),(R Z2217 u105 105),Z2908,Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4059,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1540 32),Z2419,Z3331⟩,⟨⟨(R Z628 u69 69),Z4150,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1799,Z2639,Z3617⟩,⟨Z913,(R u71 Z1993 71),Z2813,Z3860⟩,⟨(R (R Z1214 u84 84) u96 96),Z2243,(R (R (R Z3075 u58 58) u59 59) u64 64),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
