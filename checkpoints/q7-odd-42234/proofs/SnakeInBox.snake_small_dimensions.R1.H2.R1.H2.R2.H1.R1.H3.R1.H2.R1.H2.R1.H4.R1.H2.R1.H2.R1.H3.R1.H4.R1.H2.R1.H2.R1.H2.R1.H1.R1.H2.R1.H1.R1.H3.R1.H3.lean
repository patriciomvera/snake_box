import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2474016 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1105925) (lf 548899) (lf 548899)) (lf 15906218155) (lf 40136872591368) (lf 60480052543558)) (node (node (lf 1712273) (lf 14228267092) (lf 1712273) (lf 1712273)) (lf 270246767524872212) (lf 7449862223) (lf 62129722662989)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 132507192107217)) (node (lf 100617059360931) (lf 9445602264933595480224) (lf 6376087631) (lf 1157563659344281792))) (node (node (node (lf 565253) (lf 14227767301) (lf 565253) (lf 565253)) (lf 11879702699) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 954862087519248516) (lf 16912621692) (lf 954862087519248516) (lf 954862087519248516)) (lf 1515577) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 14832853147) (lf 9445818464107209818288)) (node (lf 97318121824421) (lf 46734143692867) (lf 123710025212113) (lf 3244301))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416605737) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424628740264) (lf 132506252353737) (lf 7584211047)) (node (node (lf 29140078370853) (lf 126458467762266) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 68725987057749) (lf 2072811)) (node (lf 8560118009301034107016) (lf 117111747322053) (lf 8302034753247350751392) (lf 3162407))) (node (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 8855234388183685070992) (lf 14027432139) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 14631223386) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 50583239802900) (lf 131407411994831)) (node (node (lf 6641602578041397330052) (lf 128658296356966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421857) (lf 139103322218709) (lf 17249050813)) (node (lf 1053944579064422562) (lf 6912794691) (lf 59930162520101) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 11274616837) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 119310502125765) (lf 495452590436827174)) (node (node (lf 3557007381) (lf 15033573472) (lf 3557007381) (lf 3557007381)) (lf 103915996881045) (lf 14966989007) (lf 68726792429645)) (node (node (lf 6509830173) (lf 116561118134336) (lf 6509830173) (lf 6509830173)) (lf 139101174472891) (lf 136354476007624) (lf 141303419363537)) (node (lf 6715398561535624495238) (lf 4765294659) (lf 123710025195727) (lf 3162371))) (node (node (node (lf 1613957) (lf 15033171973) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 58829979623499) (lf 132506789404841)) (node (node (lf 466977) (lf 105564391079976) (lf 466977) (lf 466977)) (lf 4362543145) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 3422904355) (lf 16644636744) (lf 3422904355) (lf 3422904355)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 811059)) (node (lf 101716705222823) (lf 55530505183301) (lf 123710025179297) (lf 3162383))) (node (node (node (lf 1417349) (lf 11275395112) (lf 1417349) (lf 1417349)) (lf 91880723694654925561987088) (lf 1053962173398221003) (lf 8855486620552901755048)) (node (node (lf 981886983952629915) (lf 119858847760436) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064487979) (lf 8855446076609906933904) (lf 7584210991)) (node (node (lf 88253503491431971867082756) (lf 138553095848026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299262110) (lf 68725718556749) (lf 1925307)) (node (lf 58827831877675) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 3162411))) (node (node (node (lf 1433759) (lf 11275477032) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 10805813397) (lf 15704965226) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 121510599237781) (lf 1080995317913600174)) (node (node (lf 1368103) (lf 131957099724906) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 139103053717709) (lf 1153060608667254972)) (node (lf 4094009387) (lf 127007083520195) (lf 55531914428452) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 1490949) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 10182981059645553156100) (lf 15436226662) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 103366241058964) (lf 16040714443) (lf 110016824881924623227781164)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 50033349713947) (lf 141303419347153)) (node (lf 26940786663461) (lf 5033746499) (lf 123160269275294) (lf 3227907))) (node (node (node (lf 4899282953) (lf 15435874309) (lf 4899282953) (lf 4899282953)) (lf 16040452263) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 68725987057755) (lf 141303956185273)) (node (lf 128104984289445) (lf 97926681079912863791333380) (lf 123709890961617) (lf 3227925))) (node (node (node (lf 1679533) (lf 12886007872) (lf 1679533) (lf 1679533)) (lf 106114751783081) (lf 7315497035) (lf 1925227)) (node (node (lf 6241361947) (lf 128654940913716) (lf 6241361947) (lf 6241361947)) (lf 279256166205636650) (lf 5704933443) (lf 7449960495)) (node (node (lf 125905424130211) (lf 131956428636256) (lf 125905424130211) (lf 125905424130211)) (lf 35738221944865) (lf 123709890978005) (lf 68726792364093)) (node (lf 10994520702001000833058) (lf 8412670172896167501956) (lf 6778806307) (lf 3309873))) (node (node (node (lf 1187857) (lf 1491089) (lf 1187857) (lf 1187857)) (lf 31339638579237) (lf 15906611405) (lf 62129722712141)) (node (node (lf 14832345237) (lf 105565599039546) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 56628003266595) (lf 138554572243056) (lf 56628003266595) (lf 56628003266595)) (lf 106115557171377) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 7315267629) (lf 1035937878814244998) (lf 128108474179749) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 12885426181) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 128107668971721) (lf 127558852591782)) (node (node (lf 117110136348821) (lf 16107315312) (lf 117110136348821) (lf 117110136348821)) (lf 12752191671) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 864779649745649808) (lf 138551351017536) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472885) (lf 414381199000682522) (lf 132506789224625)) (node (lf 216195324652584968) (lf 13624713411) (lf 53332622934048) (lf 3211529))) (node (node (node (lf 237585) (lf 16107044869) (lf 237585) (lf 237585)) (lf 26941189365801) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 24741763391523) (lf 16644735060) (lf 24741763391523) (lf 24741763391523)) (lf 106115691405487) (lf 51133398294557) (lf 140754200363192)) (node (lf 8560118009301034123428) (lf 125907571876035) (lf 123709890896033) (lf 3277083))) (node (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (lf 132503030833321) (lf 6241755205) (lf 59930564976683)) (node (node (lf 4093878293) (lf 12483739706) (lf 4093878293) (lf 4093878293)) (lf 279255615845777434) (lf 1744981) (lf 132507192090831)) (node (node (lf 99517413531813) (lf 128658162139236) (lf 99517413531813) (lf 99517413531813)) (lf 292768064398032928) (lf 121510733455565) (lf 68726725247036)) (node (lf 102815948431523) (lf 5302198343) (lf 7181459523) (lf 3178821))) (node (node (node (lf 663569) (lf 12886089792) (lf 663569) (lf 663569)) (lf 270246767524986916) (lf 5436465223) (lf 59930565189677)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 990910679573102740) (lf 508967238280806448)) (node (lf 127004935774371) (lf 141300197695649) (lf 6510338139) (lf 141303956250817)) (node (lf 3984766962290204688420) (lf 44535120453701) (lf 1062977070777794724) (lf 3285391))))) (node (node (node (node (node (lf 141841429446660) (lf 1187845) (lf 141841429446660) (lf 141841429446660)) (lf 11879686309) (lf 43985364631560) (lf 60480052543526)) (node (node (lf 10403094675) (lf 14630469649) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 4058707078566841499718) (lf 62129722662957)) (node (node (lf 999903581619609754) (lf 16644522042) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115557187765) (lf 136904298930377) (lf 132507192107185)) (node (lf 127005338427555) (lf 9445602264933327044768) (lf 778331) (lf 1157563659344150720))) (node (node (node (lf 1122437) (lf 14228168788) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 270357) (lf 98967321215016) (lf 270357) (lf 270357)) (lf 35737953542185) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 6644080675) (lf 126457259802696) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 14967070923) (lf 9445818464106941382832)) (node (lf 101716168335525) (lf 55530236715075) (lf 141302345490653) (lf 3260685))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 62125695672361) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 120407194820755) (lf 105565196386356) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120780456) (lf 8265082710607389065360) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 128657491050586) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 53332555767837) (lf 2072795)) (node (lf 1400875) (lf 125907840344261) (lf 9445746397716005191840) (lf 3211559))) (node (node (node (lf 1302663) (lf 2031751) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 13758980293) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 15033876576) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 46734747664404) (lf 131407411994799)) (node (node (lf 8412490009117514285188) (lf 131956831289446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744829) (lf 123709890928797) (lf 16980484317)) (node (lf 1417261) (lf 6912860231) (lf 59930162274341) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 11275378728) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 5704491029) (lf 15301640209) (lf 5704491029) (lf 5704491029)) (lf 103366442524836) (lf 16040730831) (lf 68726792429613)) (node (node (lf 53330676293661) (lf 119859653066816) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 1794139) (lf 141303419347177)) (node (lf 8486285992611741450374) (lf 5033730115) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 1122439) (lf 15033475168) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 50033081278531) (lf 136904835915977)) (node (node (lf 466953) (lf 109962437656616) (lf 466953) (lf 466953)) (lf 106115288719541) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 6644129827) (lf 138551887888456) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 1810525) (lf 679987)) (node (lf 128105521160359) (lf 55531042054213) (lf 141302345490641) (lf 3211535))) (node (node (node (lf 1679493) (lf 12080701492) (lf 1679493) (lf 1679493)) (lf 91882494582086001678942224) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 8855446076609772716176) (lf 7449960551)) (node (node (lf 88255274378863047984037892) (lf 125359358771296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144030826654) (lf 68725718556701) (lf 1794235)) (node (lf 58827026554915) (lf 8412634141899923931268) (lf 6913040483) (lf 3244331))) (node (node (node (lf 1695903) (lf 12080021521) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 15906513101) (lf 1941613)) (node (node (lf 12684894365) (lf 16107618416) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 119311307415701) (lf 1080995317645164718)) (node (node (lf 25841275035683) (lf 16644915306) (lf 25841275035683) (lf 25841275035683)) (lf 106115691323553) (lf 139103053717661) (lf 141304224751857)) (node (lf 7315234859) (lf 127007486189767) (lf 59380406452260) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 1491077) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 128107132035269) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 15704342545) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 14966972615) (lf 132507057873125)) (node (node (lf 123705863954589) (lf 128655746220096) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 423388948615282762) (lf 132507057660081)) (node (lf 31339370061861) (lf 6644359235) (lf 122610177917086) (lf 3260675))) (node (node (node (lf 9740205152083120300036) (lf 15436128358) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 16040583343) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 155035032059931) (lf 125355600674856) (lf 155035032059931) (lf 155035032059931)) (lf 136902151184567) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 4362592303) (lf 53332555816989) (lf 141303956054201)) (node (lf 101716168319113) (lf 97926681115943859833552900) (lf 141302345474265) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 13422878792) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 5436448837) (lf 61030211084363)) (node (node (lf 2214830101) (lf 131953475846196) (lf 2214830101) (lf 2214830101)) (lf 279256166205636634) (lf 745555) (lf 7449927759)) (node (node (lf 99517413499043) (lf 16644833376) (lf 99517413499043) (lf 99517413499043)) (lf 292768064666533936) (lf 123709890977997) (lf 8389492828)) (node (lf 10994736874783114616866) (lf 1630279) (lf 7181492323) (lf 3162419))) (node (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 31339638579221) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 120960776315028) (lf 62129789829200)) (node (node (lf 1324083581899038754) (lf 16913465468) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115557171361) (lf 9298167940976408625308) (lf 141304224686273)) (node (lf 4094009381) (lf 1035941177416278150) (lf 130307497435301) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 12885991488) (lf 73733) (lf 73733)) (lf 4228243499) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 810733704834072708) (lf 2031633) (lf 810733704834072708) (lf 810733704834072708)) (lf 12349530278) (lf 1712209) (lf 139104127639781)) (node (node (lf 1008894837821505680) (lf 116561655005256) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139101174472877) (lf 423388398255423514) (lf 9445818464107210014928)) (node (lf 252224121671548936) (lf 13624729795) (lf 436900847076114464) (lf 3326217))) (node (node (node (lf 368657) (lf 16107217008) (lf 368657) (lf 368657)) (lf 35737416622121) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 16644374568) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 123709085556937) (lf 7584211051)) (node (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 68725718605901) (lf 140754200232120)) (node (lf 8560081976655523119240) (lf 117111747289283) (lf 141302345441489) (lf 3211553))) (node (node (node (lf 148439304618000) (lf 15301927012) (lf 148439304618000) (lf 148439304618000)) (lf 132504104607917) (lf 7315497029) (lf 58830516477995)) (node (node (lf 6241361941) (lf 12886392896) (lf 6241361941) (lf 6241361941)) (lf 12819341499) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 292766964886405152) (lf 139103053766869) (lf 68726725247036)) (node (lf 837765199746654370) (lf 56630151028807) (lf 7181459491) (lf 3227973))) (node (node (node (lf 1187977) (lf 13422362641) (lf 1187977) (lf 1187977)) (lf 270246767524986900) (lf 6376005711) (lf 68726792478797)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 6308905030) (lf 62129789599792)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 6510338127) (lf 141303956119745)) (node (lf 11879686315) (lf 43985364631620) (lf 127558718357668) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 1089553) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 43985364615176) (lf 56631426072614)) (node (node (lf 10335977619) (lf 14630920282) (lf 10335977619) (lf 10335977619)) (lf 103916265447573) (lf 14027448523) (lf 68727060930637)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 123159866671304) (lf 141303419363561)) (node (lf 127005875298467) (lf 9445602263833815416992) (lf 6376087631) (lf 1157563658807279808))) (node (node (node (lf 1220741) (lf 14630469637) (lf 1220741) (lf 1220741)) (lf 12819243183) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 172041) (lf 12215189544) (lf 172041) (lf 172041)) (lf 4362543157) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 14967070875) (lf 9445818463007429755056)) (node (lf 92919941079177) (lf 55531042021443) (lf 123710025179345) (lf 3293453))) (node (node (node (lf 1417361) (lf 1105937) (lf 1417361) (lf 1417361)) (lf 62126769446957) (lf 981897982156300482) (lf 9150666052579048063176)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120764072) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 131956025983066) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299327662) (lf 68725987057741) (lf 2072763)) (node (lf 32438747504683) (lf 125908377215173) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 15906480331) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 15302312036) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 50583239688212) (lf 1080995317913796814)) (node (node (lf 8412526037914533249156) (lf 16644882534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691389105) (lf 139103322218701) (lf 16980484285)) (node (lf 3288703019) (lf 12027736546106405347394) (lf 59380406698052) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 12080021509) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 5704687637) (lf 15302008932) (lf 5704687637) (lf 5704687637)) (lf 103366442524820) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 6510092321) (lf 123158187999296) (lf 6510092321) (lf 6510092321)) (lf 103916399665309) (lf 51133398278171) (lf 132507057856721)) (node (lf 8486322024707295297670) (lf 5570601027) (lf 123160269373646) (lf 3195139))) (node (node (node (lf 1368199) (lf 15301640197) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 30788473225224) (lf 116559507521576) (lf 30788473225224) (lf 30788473225224)) (lf 101717107974313) (lf 101553901283135817486237712) (lf 139104127590573)) (node (node (lf 3615787041520735256611) (lf 119860995244116) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298023808193998979228) (lf 53332555817045) (lf 6577340466)) (node (lf 101716705222821) (lf 55531042086981) (lf 123710025113761) (lf 3244303))) (node (node (node (lf 1417373) (lf 1491079) (lf 1417373) (lf 1417373)) (lf 91882494649641645491191824) (lf 5436448843) (lf 9150666052579047833768)) (node (node (lf 1946378261) (lf 125356405981236) (lf 1946378261) (lf 1946378261)) (lf 33539064422427) (lf 696403) (lf 61030076833839)) (node (node (lf 88255274414894044026257412) (lf 126458870415456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 860289795624386718) (lf 105180088500219139439820828) (lf 138554170359994)) (node (lf 58827831894059) (lf 8412670170696942895236) (lf 7181475939) (lf 3309867))) (node (node (node (lf 1695919) (lf 12080783412) (lf 1695919) (lf 1695919)) (lf 1378133375302656034) (lf 14832738501) (lf 62129722712165)) (node (node (lf 14832378013) (lf 2031798) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 8265136760400524181660) (lf 141304224751841)) (node (lf 3288703013) (lf 127007486173379) (lf 130307766132933) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 128107668906181) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 15704662122) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 16040714439) (lf 139104396091627)) (node (node (lf 123708011454623) (lf 131954281152576) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 423388948615282714) (lf 141303419314385)) (node (lf 2066251531580122365960) (lf 3615931174303144902723) (lf 1843297) (lf 3293443))) (node (node (node (lf 756683911430455428) (lf 15704342533) (lf 756683911430455428) (lf 756683911430455428)) (lf 8781505959783715651750) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 155037179543579) (lf 126455112319016) (lf 155037179543579) (lf 155037179543579)) (lf 136901614297257) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 128657088397396) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 51133398294605) (lf 136904835801273)) (node (lf 101716705222793) (lf 112713432342723) (lf 123709890961569) (lf 3162395))) (node (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (lf 132504104607919) (lf 6241787981) (lf 59930565173323)) (node (node (lf 4093911069) (lf 16644472884) (lf 4093911069) (lf 4093911069)) (lf 279256166205571098) (lf 680003) (lf 7449927727)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (lf 292768064666533920) (lf 139103322218715) (lf 8389492796)) (node (lf 96218878664867) (lf 43435608825923) (lf 6913024067) (lf 3277117))) (node (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 33538661834789) (lf 1695823) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 118761551593620) (lf 62129789829168)) (node (lf 1324114368627269666) (lf 106115557105825) (lf 1826911) (lf 141304224555201)) (node (lf 7315234853) (lf 1035941177349128326) (lf 129757943210180) (lf 3309933)))) (node (node (node (node (lf 172037) (lf 13422362629) (lf 172037) (lf 172037)) (lf 7449468967) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 954848892909928580) (lf 2031761) (lf 954848892909928580) (lf 954848892909928580)) (lf 104465954168998) (lf 53331750412361) (lf 130307900350669)) (node (node (lf 1335331) (lf 119860189937736) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 14967087323) (lf 9445818464107210014896)) (node (lf 252227970163589128) (lf 111063963566275) (lf 53332622835744) (lf 3178765))) (node (node (node (lf 630801) (lf 2031621) (lf 630801) (lf 630801)) (lf 62125695688745) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 132505178579145) (lf 62129856929871)) (node (node (lf 55528088969251) (lf 123159932829786) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 68725718605853) (lf 136904768684216)) (node (lf 8560118005452542083208) (lf 125907840311491) (lf 123709622460577) (lf 3227941))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 7315628109) (lf 495455339820105802)) (node (node (lf 6241624093) (lf 13423263816) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 46734814781461) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 16644866148) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 121510733455517) (lf 17249050861)) (node (lf 1053937981860438178) (lf 6912811079) (lf 1876069) (lf 3342661))) (node (node (node (lf 1319057) (lf 13422960712) (lf 1319057) (lf 1319057)) (lf 252230719546621972) (lf 7449747535) (lf 68726792478765)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 123709622493385) (lf 62129655382064)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 794719) (lf 141303419248833)) (node (lf 11611234469) (lf 360328107062231048) (lf 129757741613220) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 1187973) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 114912455614661) (lf 60480052314150)) (node (node (lf 1220629) (lf 15033171985) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 14027448519) (lf 68727060930605)) (node (node (lf 4362346525) (lf 109964048269376) (lf 4362346525) (lf 4362346525)) (lf 106115557187741) (lf 136354006204616) (lf 132507192074449)) (node (lf 127005875364007) (lf 1597507) (lf 778319) (lf 1157561459784024256))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (lf 16040468655) (lf 1663051) (lf 132506789404873)) (node (node (lf 466965) (lf 102265856147496) (lf 466965) (lf 466965)) (lf 3825639465) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 3422871587) (lf 131954818023496) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 14698504347) (lf 811091)) (node (lf 128104447402149) (lf 46734412161093) (lf 141302345490649) (lf 3326221))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 62126769446953) (lf 1053955576194228418) (lf 9150666052579048063144)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 8855446076609906966672) (lf 7584211023)) (node (node (lf 55528894341157) (lf 16644784218) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299327646) (lf 68725987057693) (lf 1925339)) (node (lf 58826892337187) (lf 125908377247941) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 1695879) (lf 11274616849) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 14027432133) (lf 16040960235)) (node (node (lf 14832345243) (lf 15436529766) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 8412526040113556504708) (lf 138553901154406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691389089) (lf 139103322218653) (lf 141304224653501)) (node (lf 3020251173) (lf 113812943986883) (lf 59380406698020) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 12080685108) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 119310502125705) (lf 128108608413863)) (node (node (lf 46732801187861) (lf 15435874321) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 14966972619) (lf 110016824868412175078228012)) (node (node (lf 10625756967207516209168) (lf 125357211287616) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 139100906021045) (lf 51133398212635) (lf 132507057856689)) (node (lf 1384489) (lf 6644342851) (lf 123160269373598) (lf 3219847))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 101553901350691461298487312) (lf 9298240007368016167116)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 53332555817037) (lf 141303956185305)) (node (lf 97318121808009) (lf 97926090784102505085681668) (lf 141302345490593) (lf 3293455))) (node (node (node (lf 1679517) (lf 12483354682) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 5167996997) (lf 9150666052578913616040)) (node (node (lf 4093878299) (lf 126455917625396) (lf 4093878299) (lf 4093878299)) (lf 32439015923739) (lf 6107603027) (lf 7449960527)) (node (node (lf 99517145063587) (lf 128657893703776) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 105181121517887267174711324) (lf 2072701)) (node (lf 58827831861283) (lf 8412670172895966150788) (lf 6778806339) (lf 3211569))) (node (node (node (lf 927837191354318982) (lf 1490961) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 15906480325) (lf 68727060930667)) (node (node (lf 12684861589) (lf 16912924796) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 120960776315076) (lf 1974385)) (node (node (lf 56628003282983) (lf 16644964464) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 9298167940976811278492) (lf 141304224751809)) (node (lf 4094042157) (lf 927851487757353094) (lf 130307766132901) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 12483338298) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 119310502109321) (lf 1071984270166769830)) (node (node (lf 117110136283283) (lf 16107044881) (lf 117110136283283) (lf 117110136283283)) (lf 104465954168998) (lf 16040845519) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 16644571200) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 423388948615217178) (lf 141303419314353)) (node (lf 252227970163589156) (lf 13356277955) (lf 53332622934096) (lf 3326211))) (node (node (node (lf 900799099506311300) (lf 15704563818) (lf 900799099506311300) (lf 900799099506311300)) (lf 1450033) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 87421711769747) (lf 128654135607336) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 132505178595529) (lf 1957999)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 68725718605909) (lf 140754200363224)) (node (lf 6789194545579406164104) (lf 117111478853827) (lf 141302345474257) (lf 3244315))) (node (node (node (lf 647185) (lf 14630838362) (lf 647185) (lf 647185)) (lf 106114751766697) (lf 7315529805) (lf 59930565173291)) (node (node (lf 6241394717) (lf 138550545711156) (lf 6241394717) (lf 6241394717)) (lf 270248416591036442) (lf 6107586627) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 126459138850916) (lf 125906229436579) (lf 125906229436579)) (lf 292768064666468384) (lf 123709890977949) (lf 8389361724)) (node (lf 102816082665643) (lf 4899528771) (lf 6913024035) (lf 3350935))) (node (node (node (lf 401425) (lf 12885426193) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 5436465227) (lf 59930565189709)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 120960574849172) (lf 508967238280806448)) (node (lf 100616656707747) (lf 141300197728433) (lf 6510338139) (lf 141303956250849)) (node (lf 7315365933) (lf 1646665) (lf 129757943210148) (lf 3342701)))) (node (node (node (node (lf 303109) (lf 13422862408) (lf 303109) (lf 303109)) (lf 4058562945784431853606) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 954862087049461892) (lf 16912449553) (lf 954862087049461892) (lf 954862087049461892)) (lf 12752183462) (lf 62127843434569) (lf 130307900350637)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 14832853195) (lf 8892402629997261095088)) (node (lf 252227970163572744) (lf 1613893) (lf 53332488618016) (lf 3195149))) (node (node (node (lf 630829) (lf 2031749) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 120410416439491) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 12215287860) (lf 120407060603027) (lf 120407060603027)) (lf 864792845495992488) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 53332555767885) (lf 1153058409375531192)) (node (lf 8560118009301034123400) (lf 125908377182403) (lf 9445746397716005191888) (lf 3309861))) (node (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (lf 7084346957107568115856) (lf 3984911095072614334532) (lf 495455339820105770)) (node (node (lf 3394471143134332141588) (lf 14228570196) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1548349) (lf 50583239802948) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 123709890928845) (lf 17249050845)) (node (lf 1053944579064430763) (lf 56630151012419) (lf 59930162520133) (lf 3162439))) (node (node (node (lf 1450129) (lf 14227767313) (lf 1450129) (lf 1450129)) (lf 270245118056103956) (lf 5302214727) (lf 68727060930661)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 136904298930389) (lf 141303419363565)) (node (lf 127005875314855) (lf 9445602264933595545760) (lf 6510338127) (lf 1157563659344281824)) (node (lf 12684992683) (lf 360328107062231048) (lf 1892455) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2474016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c5544aab8c4a1dac39c4aa9912a17342f2866b0cea19b44508a85950a2262553c087051d29f6040807f0cd619b453e4aa5900601c40458986950b020403f806100be1dac39287c38e42189437645e38f8621a42f1814510da04dc43882af05160b7c4fe8a850eaa2282542c05f00ba0c3c18c83488f8704dc03f807b0f86224444e862d15092a8e2e68aa18cda17923d5c7ab00b52a7e35a871e951f07cc0f6835a950b2a140dd47c3912a17343e188990cda1ae409b85e5113a0e7c2ff8a8f10fa0eac44084ff11122a7625486f2951f020403f807b00c2017c423864303760704547841e9537199432f845108612a6615d81c0952f1bb43904a95811209ea549c08d13fd1f0e09b8a9311391e3e0b987c30f1b1e3c3c64a9380fe01ec31f81c115230ad44384a8f856a063400a83f4951b05a43014a8b811a0a02544c17f053d1e763ce8040950f0a844c64a8582fe21c2541c4cd150302342704a7f87ba13ea53ec725113129ee17b875694f30eac2f24a778392073c28a8513016210bc214898694eb02340a282a704f91f963fe87e4864f0e6423183ce864b0c9c0268324948312fc5204a73856227860bf81be863b0c744f04a7188d6119c2fa4a6f8dbe060c30a4a6d88e2014c2b386b494d711b41e44a6988da0f3a533c6df0e4529961538a63806202b2530c7430af2251a52fc319051929761f5861294b705a40cd4a5984ba0df252bc725044e1c6a52ac66b0be929462bb8598947f20d433a882c947b1b045064a3182d20a6a1a8c351107928762e98a0d87ba18024f3c2b713cd26f6181828a86a320441a880a9137a28fa505c2ed05a526f6150801f003a26f440682a510321dbc51c8841102a099c176827e941312a42ce49bd937a26cc50488190ef61dbc3bc8829108220e42be859d0b3212a42a0881d0a022082504c2a9101205fc4188a051042140440e83dd0042006c20049bd85421cf44de880d054e202431686391062292c41649bd85421cf44008021003627f44d9822f1412202415488190ef61de41b1882910720a2c097818b0c5629421a8c81114160d445068819137a20341598a39102a099c507c01f003a09f24dec81114160d445068819056626f2506ca31021a28f44144351902228c45068a2b101a007c00d873b056a20240cf801f003a0d441404a0d93922062505c811141620a43bd876d10322104507880d13660abc0b48a0c9417204450587331462043440c876f1472210440a8a55101a27a44d981691439282e4088a31021a20643b782b3108228e440a8a55101a282c39e4a55803e26ba529c32f0531282e159801f003627a44d9836302d20a2c0d38a0a94a320742548404949f0abc39e4a4d8d46014a525c021003e2752524c3c50be9291e353872494831a8c3924a258d4e289251fca41147e2062522c6c11487172c3004a0982d2282251fc2a1137a20341538809147e1ce24dec021003e006c4d989fd145605a419e8739147e20240cc89bd106218ac30f8625103a20b441c84050de217aa4dec8010042006c00c85ff03160044097828b051e0c5c04e8501137928fe010801b13ea28fa520c2a10042006c15282a9101a20244d9817f0e7228fe4188643137928f627f8a05104128ee2e586c10c0528e619b8298946f05fc30a4a35848e067a519c17f13bd28c600e801b015928be117806e945b189439b4a2b855e1cea514c1691365289e15c873a944b1aa40294a238c7a1cda304c6cb0c1128861e084ee8f6b1ff43da4a1f8c86276a50ec2b3066e20543bc83631072007c00d89af101a26cc1458a0b003e05fc0ae8831105a19fc4d54a1b877e10d41ce4a1985660a6250bc26704f9285618c82ab06fd284e14485fc942319bc37a4a0f803e007417b8280941b007c00d8a05104213fc39e8a091417066c4044a0982fe18e43218831105a20741ee8a078b961812502c021003a27fa501c15d0c7617da500c3c700a527fe26684e293fb0abc14c49fb85ce1d5a4fcc3bb09dd27de356805293eb18b44f9c2bd0e7127c609881dc93df0ab414c49ed8ef61cda4dbc021003a26da4f5c2b90e7127a6155829893cf09741c249e5856a0a6a4f1c2bd04ba06fa4f0c31b00a5277e156829a93bb1dbc39d49db85761cf24ecc15d0515275e298875693ab172c2f449d385660a6a4e8c05b02ea1eb43e2c7fb0f89273e3b789cd85661ce24e5c2ab05352726159873a938f0f1421249c58c3e1cda4e1c5010e6d12061f184fb090218024e0c2b9137f1de439c49bd903a0f7420049bb89a616041f184fa93730f4c30c49b7899e138a4dac319070926ce157829a93631ddc39b49af84ce0bb413c49ad875617a24d5c5cb0bcd26a61e384eb05220c5c4d3c31500a52696267872c9347084c0e849a18fca1ff43ec499f8bf617dc23786a500a526762fd85f708de0f224cac4951329266e2e6866d0cbd26660bc862d0c31265e2e686750cb92656119806e9327023446547ff8ffe000a4c8c08709c1263e1d584de930b04fc4c2478d8f1a000a4c6c08d04f52616001814713091eae3d5898b80821e7e3c7879e93131ae430147898f161e2400149878006261602087890ffa1e724c1c05b09561ea43fe87e8930319fc4bfc2f70ea925f621f839c8fff016c3c687ff0f5525ee3d5805a92f305fc30c4977829e0a3a4bac15d0bf5) (q (ReplayFast.packedGroup 6 0xa3c14580ef01392e2647f82e7122526764ce8b87805217ea5c2c46b09852e0e2e58a78970318fc5704b7f82a217da517c02d145d2df6012802909e92dee47a88f311ee2de6267898e96ef099c46c4b758b9617344b04b738732111a5b8c9470a0224725b1c025005213da590c26704f12b7e34185e683d32d8c0f4484789c2028c2cc46b58b320e860518acc83d30e8444c856f03d21544444852b0d6a2b7c318888d0e8e1f0a35ac3a1113214ac2b7884703d2154444486b50c622b7e450808100fe15f459087250ef22c3c43c46b596da21f4448808100fe017c0228061008e22342e58747112a1ad43768adf0e3d2db631e8a96954b19d43a943a18ade211c44883a115492da60b486049657091c37e4aa5908e2244595887d07ba2a942b74b2b908e224445081e916d2271c44685cb0cfe2db45958b6f873e17925b6c84714862242595c08100f60f4c1ee8b2a96d700c42014b69908e22440f4850110fa15bc1ee8b6a83d3228442388910ade2c14040807d0086011c29588810ae62da42e3850310fa0f740f4889916d70e84552c6010ba62d721d0c6b916b907a644884cd131e2234040807f0c621c94391866b0d261adc44a85d309be13843ad865f0e5a0e9c1d0812903d22a925b4c777113215bc2958b65965a2d7257cc185053d271e28089c6908f15bc3a3856f112a211c30f86250c56223444c887d0b9a19b457c855b14f2220257cc66d16662282423c8470a561cdc57c87770ef22da44444af9912a211c57c88a1113219bc599c52b0ea52be62b7808100f614ac2aa855b1112220439b84cd0ed622642be84fb16160f4c57c4847966614ac5b285b31112211c3bc8b6990f215f45874b678e9621d25b2cb6316ca211e023804516c61acc02f804300c21ba430988470ae6139c5b34847908e018428183ef072e2d9e2fa8b3096cb22842958b5b0ea52d8e3a1856e96c31de45164b5f8ef2289a5aec74711292d6e040807f0cd61c8439286d70c3a225433a888c96a3025c1464a7d82ba06da2b8c5cb0cfe29e22b7cb05010201f4021804714fa15bc2b685710ebe171a2b7c56f11392bf60a2827c952f020403d884700c2108c21283b707e91d8e040807f0d6e1b2c3908695112915be5a8856f0ac2222457e888d14fa221429585790e8a1d043b18875112a2a5c44c86bb0cda173403888030cbe134c53b4a97810201fc02f8061145a2a5a5accae70e752d5e086835496ab04341ac4b518ebe15be57e8a7d160a020403e8043008e14ac2b785c716a222725a9c08100fe19ac33a871f0dae22525a8c8a1111a2d3e3bb8899169b19fc3a94b4b8c3e185257ecb05010229f403e8043008e2bf42b785c7113a1dec43c87771132228429589fb165a21d43a4889496930f4c27d49c78c6e271a5a3c6c111312d0e2698a7e95fb2bf444e4b418d761bca4e3c08100f6271a57eca7d160a020403e8b3911321d0444a8b410c6e187c31c887d112221a435c8b43111212a45a3873b113218dc43e84a90c7221a437d8871048e2bf25a3c76f10f22d1612386fa96871db42e34b4194fa1d7c39b4b3f8aee2c2a59ec62114912cee3198a4896731a84040807f0ed618c43924afb82ba188c2fd4a7d913a011c0218a7d09fe15c444085b30a562a0c4368871136a017c02e852b055e2b3457d830f069227f24dac07f00fa0ae44da4b378c661c923d6c7ad00b52cd630e85f494fb221402180470ada15bc444852b113a140443e84d30aee2cd453e8a7f112129f63b5808100fe2c4c31286d70e721c943508a7d11192cd62bb8b0b11312cce30f8b318f862232597c6b70e412cb633787529657107443e460b877e17d4305839c965304dc2f34b278cd617da592c2df0ead2c8e1768756964319ac3a94b1f866e21d258ec6b90ba6180258cc08716312c6e04b829096330e7c27a4b17828a26aa58ac1450bd12c4e040807f0ed618943914b118cd61792587c10d0b312c36046827c961712a42cb4b09828a09e2583c4cd14fd201e040807b00c2211c023880707ea0f3c20f4b0580c2017428e8592960700c40a28a34960305144ea4aff848e067257ec2b310f12bee043808d051a21b257cc42310f92bde12386f495eb27f44384af38cea179a578c5410ea52bbe26684de95db01fc03d82b513c12bae1e9841e95d3173457147c3912a178c2e687c311322b8e33685e68f87178c44a85cd0bce2254040807f00c2017c3358ae30e5e1f0a53ec5e3112a1734399873514fa179a573c2b310e12b960bf89e495c719d453e876b11412b8615d87388f5315f42cb478b8f161ea402d4adf8c4a2b444484add830a26ca56dc1850c352b660c2861895af14b42704a85912a2a142f18ad295ab04345044a85912a19d433688a111322a143b5889c950b2a1433588950cea22843368899010201fc030805f14fa1c843b486ed09d2189c3128506950b2a1444e4acd899a1382542c2df112a2b3456a866b0cda2a1256ac5e3112a2b4e2e685e695a30f74567c6cb0c012b3644a8aad11412b2e0868031055202b2564c1910de92b1e16f8ac5855e0a2a561c4a90df92b0603f807b056a070255fc6cb0c052af6155838495770ea42f24ab987460f5c2004ab789aa1e2255ac74511412ace33a875a95631d0c2c945e38bc62272557c52b073e13da556c6750ea92aa626889868bc7) (ReplayFast.packedGroup 6 0x30f61d88c3780061f725bdc39308f2137c1fc84531879034e0698b7a986b099c3964b7b98422dea069c0d3126224b4463893b09a6099c619cc430e59034e61084cd01a624f449f8825110622bc4648145054e30ca069c4cd01a620b44a588cd0a5a099c39684df09f60e4c2898597089e0fe461f40d3899a30d445188cb101a21ac29684df159a13ec289859907560eb41d280d3186d30d613384cd0e5a26dc27d8c470a5a144c23f8c34988f30ec4aa4b7b91f223d440a88fb118223dc29684cf16f6137c56685150a260fdc1d2808f09f6311c39680b304d21e443db4c498cf207e261bc47f188e1cb41358791186e1f9c3d084330cf2212a623c5cb0ba230da622c331117e28644614c438b9a1d0449a4c4188fe30dc21983a908a217aa61fc47f187b0ec43ec87df0f12175c1f24c3b84ce1cb42e68c398e82253a61ac5d10b9e172c26f83ab186930de23f8c3587ca000c3f14c3384ce1cb413e8b210b9e174404782e90f121e74618c53f185f0eb426f4c2d886630ae3c887e69853172c3964c27925e15dc4964c258a5a2a0a611c2e9130d215e1708856984315f42c1893c94c329844a94c1f92a614c44a34c1d8912124c2114c1b907a254c44d896f0b32165c08484a1894e12843d54c1981320c5c1464c1791d219d44724c1581f6046a609c6b100a630461e385fc981f08b41188134981b060c30d4c0b8c4e184a604c4890991301e24983f4957f174c55f4c05929e14c44a14c03916e253c489810d05520d52600c6b90cb92a16542888c97ff2dd45fec6750bc92fee2e685e497e32fc44b4867512b52e1e0138b868b1f009c012828e8b1b163c035858c97f3019c031859097ef0f0420e4bf5876e10725f9c2a911492fc6337867f12b12fb64728861117d21364268bed0ea52fbe27a80f109dd2fb63aa82ed119614c4464485f8022217a5f5cb230ea619fc4664865809e0312431c02f005a186a427c131109d21860a289ae90bf025c42ec28f051a08240b1485b879613ba426c84d0ea52166280862b0e79215e13382a31611215628088538c6e1cf2428c10d05520d6a427c1fd02c1213647c853111ed212e0a189aa802f20ec00b484990462142422c81b109d210e409884c906f210c425482790562122400c83f10891ff641b88008ff7207c3fe47f9901e1fea3f9c8330ff11f5e41787f28fa7202c3eb47c9902e1f4a3e0c8270f911ef640287c08057008c015406f80321ef201ac023006900de0118036803701cc00d400f801e01ba006c00d00dd002e005806e802f218400b485190aa005a427c851002d213642680169097219400b484990b2005a422c863002d200642f80168ffb214c00b47fb9096005a3fcc85d002d1fce42d80168faf212400b47d3909e005a3e4c857002d1f06422801680cb019400b406380c6005a017c02f002d00b60168016805700ac00b47bd9002005a033c067002d01063eb804080071f5c001479b8fae1e6a02dc7f300b51e563f987948f2f1fe43cb47938ff21e4a3c8c7fb0f211ec63fd87bc8f5f1fec3d8426d8ffa09b23d3c7fd0f911e8e3fe87c084db1f4c136405b8f5e016a020c7a700811e863d080408f2f1e8c02040038f2e000a3cac79500051e4e3c980028f231e4400149a9805226a25cdc02f17352db62808b6c97d31ae450e46098ba618225ccc02f17310d1e3108346895f18e44f9424d80ee0932125c0770495043e03a810e81230074048424980ee09220a6c01f0299052600f81488297007c0a543b180420ec21d7c021075d0ece01083b2895701e425544ad80f212ba019c0790959006e00d803297630ae44de4b85856e2ec24dac76f13692bb60408b8494d700a45354a698c5a2bb24d1c02914d1132604084c887eb00bc1fa43ef805e0fba1f8c02f07e10fce01783f2879b00a41e644cb8102132a261c0810985131e04084c6898b0204262409b804a026a04fc025013d0276012809c84c301fc130425f80fe097a132c07f04c9046603e8118806b00ac01a4037805600da0f2c1e51345046e03e811a932b00bc4ca4189805a06221e4c0290791028601280a084c701fc131418d805a06320c5c02d03150f3e01483ce879700a41e543d180520f420b3c02702cd058e013816282cb009c0b24161804e05825d7c07d175d2dce2318b72864f00a41934be78c721cf25f2c10d054a0d525f1c05106592f8628385be97bf1c74245872497bb069420f49b982d226e25edc58312592f66070837e97af0f0c2fc4bd5897e17125e9c6970d32014a5e8c20103b92f3e201840507120eca5e6c54717970bfc3ab4bc981120bfc13d4bc781b609ea3d2c0410fe61e925e2c5831787134c27d4bc18cde1d525dfc53112592ef62de87249777045c1c0479f80821e7c3e74bb980820ebc3d087db8ff61f6a5d5cbab11bd2ede1e98612976b14c43a94bb388ca1aca5d8c15d13792ebe07b80e102352eb631c873897570ac451c4ba989a624b25d3c77d09821c8a526c3c30be91ac63528a4c8d5f1abc02886b08fbf1ff43ef4ba582fe0a5a5d1c33111b50d1e1f58618868b0d1c034834497431ca43004b9f9162254447c8b9d848e0cc41a94b9b87de121c24a871e97330d0c4ca4b978ad615a40294b958aca159c0294b938af6167423c84fa9723013c0288322971f04041a44b8d89521ae433786f29717))) (q (ReplayFast.packedGroup 6 0x128c2cb4ca1826e17da64fc5fb0bea32761058160993729c42614c99848e0d4a64bc2e9192b050413c4c3f833e067408f817490a3091c4284c03920e0acc46e484792d212a449247e38fca1e72069cc2101a617743f18847127625244aa88d7108214b41338885899a30fc3964847908e2354610884711092dee35b8612910b251c4a982670bba134c39684fb06a224e42968b7a908f30844428c03118e232c46484cd0a5a211a649c4d318e1300e13387411926134c601892f1052221c4a7873905421cb42ec85db011a2b3413d87890a7214d4174879c9927099c49684cd0e720a840468c9189c609f463fc39f026e17ea601c2670e82134c63f8c7111d22734489833105c2300a63fcc2119220fdc2ee8c7f09a6099c27d83d306a2316c30c82310e5a0e4c6498189139a317c6468908992708c408e812f0bee1e3434d86a10fc21ba423a83e498ff134c4188c7f09f5324628287369913062400a812f133931fe1338c891265221644288c718fe323e26684fa910b18dc30f8885125a24745838940910b18dc30f84d3110a2534645ca7f123d221626982670c6e177444284fb06a2322a646c08d15ad322e26983dd123632262968b7b0e59221630f86311266319c4b1852d16151f8e0698c210fc622144a4895511ae134c643cc8311de2734642cc5f1231320e30f86371903259c63dca7f1255221661088851146232c46484d318f6230c19884fb18fe21ac40687370e72140415088c5021a0f642cc835906aa14cc29781ef04761eaa63fc61f0c6e233c1ee88c498f731ec4e688be98f7187c31b8c57919e29fc4624885858e099c44288b1127a134c63d890d05c20a8c5908b9f026e315a63dc741129e31c44a6861f139a238a63cc6370e6d31be12382a306a5319e30f863712452216610826718ce221462f890a910b1d044a18c7b0e4e31e43658c7f0c0222141e983dd123a2dc46374c7f8c6e31f630083dd123931ee6388c79928231d630f873905662382633c26709a6319c6308741116e31c445a861f0e720acc4524c718ba61cb2633cc5f188a319c2e985d90bb631c430f8b870e6e1ce42808c750d422ce462b85f5077e0f1c2738769063a082415f8161025e2b6430a8c77892a0fba63ac65109a613ec30f83d318b6186411886e908ea31341a88003122a31ce15988ea98e331142e988331122244463889630d4218c42fa83c70e6e0c74273876898e3174c44884d309f60f4c6398c7112461404637c3c518dd31c62e98831111e176c2ec8c7098e7174c418888f0bb6176431b892318e30f640014c6789a631cc63486a1167218c42fa8b87078e319c51684e70ed21d0418e891298cf18c435085f5078a0efc63383f114fe31c2639c4d309f631341e9835118e212a41ec83dd1616319c299852f18b61adc37d823d04861eaa638cc6d0a02271c1e2863718df00d42104c6d8e822492634c74112d1319e3a0896098b7187c3094c578d4218c42fb47e381a625cc62b88d48007000c3c487e307ca2c2c299852f18b605043ce4c63847a1eaa62bc8bb1842315c4a9894718be1c9c3cf85d30bb2176c4b289170f3e13ec1e98c6318ce0f4c4b28c6915b223b2634c3d312ca186430982310f3e1d0444d883d18d225bc37484750f1a1e243f083e509522c2c37985330a5e19cc3ce4c678c3a18844b7892909521bec11e8c6698d70efc1ce4c698d421b742fb85f502c20f141e3825b09861c92633c89b107a1874310896f12522c2c25483d90a6614bc379897b0ce6262a631c6b70d76184c30e896e8473121c26140d398420b1c069823912be22cc4a588cd127e099c269895d0e5a318c62f890e98c7222c416874112b2174c2ec85db12ae13ec47282b30f22216439c89210c4a0f644ad87ad0d7612a4611c23d0df508e616380d3047225cc46a8c2318af31144a34c49866a1eaa622c2671883134c3964c3b8e82250a611c5cd0f3f1d044b54239984208e445788c91292215c3a0894311c21734485814511062094159873b16e20a9c0188ae90bce2c840cd819f0cee19e417582150f3e0932226c6250e7108e62698c3b188a08e446b889f108222f413381450e5a173c2e88c410a6614bc6114239865e134c62b88a3101a21ac633872d09f609ac45f8c630f221f9c63485130b2e145423f844d016208e43d084331892230a634c80d18c61e4443585330a5e08e43d088c318923192631c3e107ae233c62888c49893050c17182410392312211cc86b101a1d0415988d10e760a6c2808169118a0f5c1ec87910f5a1e8411c86d1039a087a62bc4d304ce1cb463181450ba2173c62085330a5e31341a88c22988b134c62b88a3101a21ac62288bf05320a8415988c3021a16745c9835506b20b8c11d878b0b32115406e879c98cf1734632c74111a1315e269826718ae22f43968c638b9a1d0445b4c619152317e1988c5d85c22f9262bc26709a6051462b872d188317342e885cf0b96134c27d851306a230ac6204c5784ce134c396852f0a6605142e785d118ae227c4208c23854e308c5904c5b8a6614bc3ce82e918b1315e2e68c5310ae315a62cc2a71641315e2e68a1918ab1d044894c538e8223a2628c501189f18ac39b4c4d80f201d42ce4c3b92aa30ec4654c4b8b9a1cb2623c16f02da1ffa621c885001e002c00687c0987f13ec5bdcb7b0b2d) (q (ReplayFast.packedGroup 6 0x22ec1538d309a7b1a4c2fa4d3192a6355c4a988bb1ab62f3426c8d311a79000e00189529afb1394271853f196d000e2be8cdf000625ca6bdc61d0d4217da6bac5331ae92a564b585cd12b9000e4a388bb04ce02ac153849d192e317c48b877312de000c4b286c112de226c41e84d30e5a175c2ea8a950f1208f43ce84a70df5000e45d89470bfe000a60dc2a709b200c42548ca3199e165c3d0839f0a561f6c27b8bcf010e2bf2001c96f054e325c24e889b107a099c269872d09f60e4c54a8059047a000c09d816b032d2a564b782a7113620f460d84a10a5e16743ce80a3152a1e2206bc4a91616035c2ce454f88ba153a6bcc4a50ce21bca6bbc743184135d605885149ae700c42004ca9828a172c6544d718b3a11542cc4d6f830e186a6b6c39309f5359e0c082969abb038c041809a9553099c5544bc78e8624ea554c2eb178d2a5609d827c893b099c1758a9481a701e403a859e815702ac0698aa9118e232c4518d5d093a15142a38d67117d35a6177875503d60b426b3c8c710d620346b387390e76140446280311aa235a44c5897b1ada234c2548c238d92308a6b6c6310c4a233446783dd0daa290a6b5c33512f535a617787550d161a1c466863111a5359e15082b31abe230a24ec86b101a1d5c3a989fb05de0bc4461857d0b2e115c4c588bf10d62734159873b0a022314585849d11a625ec3188625119a233c2e583dd1acb05bc3024d63856622fa6b0c68b1095357e1988cbe9abb02ac46a4aa99196150445188d5117e1d5c3a98d0d05be0bbc1788aa8997f0b9c5ab4aa9901a21ac2a0859708ae262c3f58599020a27ec46182b306fe0cf419f8cfb08ea32fc4668beb155200ca67dc86d0016003c00687f8997f32fc4e64aa999f60eac344813d1552137a69dc74711a102ae05580d31aba0a9c69d4bbf8a822efa69dc0ab01a634ec6aec8b11ab222ba69dc0ab01a634ec4a982ed1642325c43081370276252c426c93d110e20a413382c7109a2c8c335845d0a7a1e84269872d0bee187c3c885d5129934ee05580d31a7635644418825179a099c17682c7109a2c8c169845d1a4934ee6ac88831a75356e4a38d598a622c8a6abcc871271354624e8d1d87b2100a055cd1d0a16034c0558d511161355613382ed16461d5422e8c971aa71fbc06882d29aa30a9c44388291a93099c1768b230eaa117464b8bc90fdf15343cb87ee8157142c13380d305da02ac6a488671012353e5918bcd0eaa0b4c168854503d6348a6a6c00d0fa535261538d489a9700344004d498a16351e5e6826705da2c8c2a2857d141e0b4c6268d249a7b142c13382ed1646151444d8a0f1a4a0b4a055cd1d01a60cd41988d3d115a229445488bb0566273439d8501115635245e688670156351c4bd44a38a8a128a055c3d9093a02ac2014d4990ce099c1768d4912f62f246a3c80910ce0bb459187550a8a351c4c54d4987b2127413d80a50805351e343868b117218c44594d3d81a60a9c69e4d458c6227326a1c25b0e49350636589649a7f12742ce4d3d9a7a15f46264d3d8a1634ee17682671792325c5908a0f066a2c8c3aa85451a4a34ac16b8a0f179215143ce87a7027634e426a872c9a73195c0e94d378e8e23a269ac3c50bf134c65918bcd0a5615146984d3389e624e2698c89b04ce283c64b82ed04f6021c4c58861066a24e44ae897b09ee0e7c1e28929093a00c469583d507f934be3a3896a9a5b0f142774d2b9642325c694c13b130d349e1df84ee9a4b325c691c7970f7202d2690c747129d347e047827e9a3b034c64388b11a370a9c13382ed131934662c384fa990f150459140d381a6321c3a188d69a2f1e741d287889a2b17344684d1391a61b044674d1191a21aec4694d0f811602b2686c57d1195342e2e885cf0f19321e0698c870e862552683c6cb129d340e4a886bb129d321e6438d03117a32144b9808d054e099c683827a89a332e454084d10f19341e04682df1a1205144af88ef0566273431b86310c3e24ac4b8896709521b045328d070df534261538a17811a285a683c105046e0e12682c13303b51ede3c887b70169340e3a180d29a0302d41694cff8756138a67ec07300ee067a67dc3ab09be1c9c4d64cf9842e08740cb4cf787f2167267ac3ab0bd533ce4878cb50c621b0448a4cf192b61aec4ac4cef92261aec48a4ced8dea1bcc11e84a099d71344674c5d90e59339e046827e99cb13343964ce3854a22a2670c26705d6023c13d4c8781a6321c66fc74312e5337607d838099b7003c005802c99b300c40ce4cd78cbe11443324c9d8bf617d40978c9c99ab02d416b4cd38d263332668c69f0bf9333e0188404999b18742fb4ccb8e8e25b2664c681094e1bca660c1450bd5321e069850b0e8615f46608c8712bd33164b886c112cd321e62f8919190e1c9c6628cc7939a23ba662c6310c6e187c4b8892b147a259a660c8bd054e22f40a28267164209f417582e901463302661c2b311dd3306420889f0b32167422a854f80821fc42a74cbf8c6e18c44628b0b11a532f636b86129977253436089509973150c29f898a992f099c64b44dd84fa1c9c26e85e8996f04ec0a08aa8996b243c30f89109967329c3c84cb18cda32be2548b40995b223c3d54cab87f2165a654c5e9163209f2653c5d9194b135c39647d98f161f62651c52f0947) (ReplayFast.packedGroup 6 0x2ac3cf810f0a9e257c64184ff0a0624ec6eb892a99071dec0fc454f8ef607e427f893b099a320c66341f9939223ba087c2671ba2043c3a08dd909fe376c35d81f915d2373c4168921126235e4153849d0f4233ac266854f0e59376e4ac8a75126937663a0877b139237644728ae9828a2ba26ecc9c911d1375e04683ab13fd043e6eb87411ba21dec1a782670b2a37644e484ff1bb61aec0878c710ba62b3c26683dd1235043e6e78923106224cc6bc82a7021d376e4928d9b168625826ecc8e90d76237450e88e69baf1dec30f873905421cdc27f89cd0e8237441a7859511d21aec6018d791b9e099c50788df021f023424e8d89021e29926e8c77b0a06313c6e089c911ca05143a08b750bce19b44744dc18ef6140c63c479f92e21d044b482671b821e7c625895a8f3f1dec6e0874112d231c44b1861f139a23aa175c8bb0f3e25bc4b98dd105d5373e03c80770df527de35589f68f7733f40a2888a821f1eec087465b81d21722175c929113620f413387410e8625ac4a386bb09a61cb465381f90bb635e44c3826705d602c416b865b0a352c165828dce9bab009401488230ac213e2582c07d01022c142e44dd3811a24da6e8c5830e86251a6e7c07d0102171a6e6c56109e5372e3a188829b9313f42b08d2c9b8f067c0cd8215049936fe2c18dbe8f3f1e7c4b94dc589560ba602087ec83f30ba40a08243039219cc0fc4d1f84ce0bac68f4dc3875a1a04660479f81560a9c1338c97093a226c41e82a70f3e24e40468a83099a09f4271872d02760e3c22c89868f3f13f42b0879f0e86251c269872d0b9a34b44ae4dc189a636fe3a189449b770cc46dd4dbd8546245a6ddc2e11931367e42b893e9b371d0c61d4d6389fa154469640ab8156000c6cf8d9b1ac61de446188cb1b6a228a6dcc3dd0c021c9c27d4db78c4a1cf26dac2a91abd358e00188cb0afa358a6d9cdad1b5e1e742a286850ea536be2a382f10ead358e0558d9f0e9e1e1400188d31b3621ac40688cb1146358c2548dad1b661bcc342867f1b5d36ce4698dad1196358c36486c710d620346d8c0d709461eaa6d7c4a90062333c58584030712151c2a083b387661f6c3d04dad85de36a634387549ac7231445f8d63056636a44678ac9119a21544638dab8a821ad2564ca3b0cfe2b244d54da98c56216446385410ea62fac6d3c66b1b4b17d46d1c39f15dd358e35b86c1119e18ac30983d31ac6216464788c69b430bbc3aa4d9f800602ac46b8d9b0ede1dac46988a31186091c1988b551195367630f85f696ab0aa45aa4d9b800623526ccc5d702da180a6cbc39908c60f2a5abc33116ad36561eb84fa9b270f741fd4d91899e137a6acc5d90f212e7e1eb8d7c94a7042c06d8598909b021c27b454f8bb61e42001c0ab0006153c414888711622e7c4aa8a530ef22434198884d125e0a8c176826719c22c8c16985370a923492426c4d905460cc4443882910ae252c4d78c971aaa04dc09d850b1099294e2a780ab00062e7c4aa88b112a2294c6ac892f05da221c414826716460b4c6b48d8f8a6e15242a58d229a7304ac69c4d5989b20bb4443882904ce2c8c3aa8d6905a60b4433586850cfe03443f7894b0f3a1434396812b0f1217544a6861f0bee04dc6a7c2a7135d31863d287cd05da099c6304c1b8d0a1bca529c0030156153c5cf878511c60acc52988e2973f22c4163876f0ed6243417082a3173d153e60d854f1b1e3564404886705da099c6a74d8f9836000c055833111521de42a782ed164622e429888af0eaa19bc3a388b69b1b17dc2fe86370791362e153898c81a715040694c61935e34946304d838da60f6c3004d7d89aa13ea6b6c7471225306e2be8c1a9a8f090c34386f49a63007400f827e9837153c60d82ed04ce0a9c5e68a0f1646151429888831a5613546b6872c995314ac2794c858e8e224a250c0790941318616b813b03a5306e285854f05da099c1538bcd135e283c64b8b231a8e1d5409d8545066a3134692879d05ae1e9c69c872d09aa34aa2a7c54f0156000c45e876f18c1153e00180ab0a9e306c49d8c850ef225c4420889f04ce0a9c046849d04fa04dc0a28d7d12be0e7c2fe85fb0cd618dc30f892b12ce12a436086f298371dbc3b587431836356c4848c251215306e1338937128a20e444b89150af2133c296833105c20b4453b8c688a9f153c6548c850a9e32a44a4800301561de44b885791082227c13382a7093a325c6988c1b125534c613385010ef225c46988d829b130a9c24e8c971315356e1988c6f85c231ba654c0ab00061dac3b78c5f10f200d46c48c5f121615e448a8877054e325c24e8267141e32a448380310952328c20186fb131608f41ec897a9953317c15382670a02356c3158637195224426adcc5f122a356c3358d8a995332a44874d5b8de6126c212839f078a356a6c5cc5f14923156487814515d231526c4c76b0ede245435d8c549b0b328c3d54d7f890e131a2a7c00301561d0c62f89190ef2142c13382a7093a325c6bf88ef12e2210444f84d90566360c280854f1255360e153873d1b0614ac6c2892b1b0f15f45854d8590b221544b38ca912bd360e15384f309de021c1cf827d028a257c31b892b1b0312a46674d7f92e21aec6654d5b9982243a2a7c57d09522c2c2a786f29aaf14046964d3185661dbc47740038006)))) (q (q (ReplayFast.packedGroup 6 0x1442484ff1ba938862a487529c3f0a3c1ae82908fab0e2c21843018f2e1f541804e1d804a009c18c82909c370d6406a83529c33114c22a8aee9c2f161c1c94e1582f60cf414e4e138012001c002852b0a822d8c4244e118ab613da2efc7530e5a177c26f4e0f827a179a706c023004e09740e04e0b8ef6289a704c6131bfb186436f81889b87051440280191b8637f44d64e078b9e17443c44e05837a070411182629603002400380050c4a18fc3f98b010fa5380e0048007000a1dec3bb881b1302005a700cde10fa537fe36086f49bef37dc00b4dfd8b9e17444c34dfb8b8a1cbc2e04df98a92261a6fbc2490fe537d60148023009610846bf84249be7190c39e4d17875a345a569c14715a537c634f869d00a537be1ee86049bdb18f42124deb87c20f8c3ff4de9863e0c840294de7811a138a6f2c4c108450fd61cb83f483a3086409281d09bc705742fb4de185ee0a8c0a28dd888fb19fc123847d0df9377e17d810706b511f633f8ddb08fa2bda6eec0b30a35376e3aa875305f60be422a8dc49bb3179c6e9c72904f1374607d81189b7f113c1d74dbb82ba1a7c34e828b051e03bc02948279112003400588269b370bf434587549b2b1744134872c95930abc14b42498d82172c33f89ab0bca292c51d8ac90ea61d546e786f503e6047c22c821501ba262c3d287cf0f7e09244bf81489b1f05fc15a81bc9b130bdc152828104f2022439482690bce17a4344868b0746261a6a2c7791a89280627984f501e628024d3cc19134d26262e989889aab17bc2f884729a931b5c30a4d31804a00a427c4b09854e2c22695c4ff139134966eb881e99e70f1c59a4cd98ac215942aa856f10460c744844cb3873e2132630c2df1b152f3e25f85c89553160c49f480984b60e02378c4cf0a290bae2c189488257096c390410f8156043c0ba88b905d604ac404886705da099c5918dad1b1e0b4a095c5950255079e09081e703a5120e3a388ae8257202443382ed04ce2c8c3aa8dad05a20b4c06886850cfe1fbc3d2850d0f7e1cb4095814b135e10ae053827e85d722e440488670662229445488bb1a3a13fc28188ad11560bac2668cf307270f6427d41f98246052a0bac10f015616540fc817508560e4c37882a71a360d44241886111161f6c44789c50ef636ec43b47db8d82373a241c59509050e4e0ba859507261bc627f82a706a2346c13382ed0fb6160c6a4439382ea10ac3788331072636fc17546f1854e05d42158331072636fc176859516461d546d6868515521fbc2c28c48885705d4215889710721bc415382ed16461d542a4854b192e1e943fa8bcf10c21a325e7c26719d634aa378c2a70b2a225c41c84838b063552215c2ed04ce362427f842a82eb0bb4133817509fe140c24187db0de22c8c3aa8dad05a61a14153826705da34c406887a1135e04ec69287910a6e14346ca891a8de30a9c13382ed0fb60d4437847db9b1621fa378c2ed0eaa1a146d68b2310c22aa43788b230a6e366a378c82112361e8462480310fb6127c5e7448385da099c215cd8b126d05d617682671966356c0ba8b230eaa36b416882d30d0a19bc1c982a704ce0bb44d7813b01a234c42ca8cd882eb32cc1538d5b02ea0e4e43b8d1d10dd05d617687550cde1a145918dad1ab636fc19a8267155231243d086c70f8a26bc13d8c6102761e4426b842b0e5a0e4c2ea848302ea1bc4052819c9b7f204468e88189b370bb459187551b5a19bc5548685066a3182659c2ed04ce165441c88971b122c8c3aa8d6905a60a9c068845d0f4a1fd43d0826710c226bc346813b0f2232cc67587ee9b130cc447589151a3b1dec4e442eb8b0e33ca0fcc10f05da099c055859503f225bc1758b230eaa36b416882d30d0a19bc1538d9a85d70a9c17584fd125200c46c4849f1a39362644d8d6b113620f41768d890d0a1d526cdc0d104ce0bb469889af0276226c66cc98b0f3a1fac3d381d300b208f4611821919b212aa0fcc10f12de0a9c0fc4cf3964636b42a58549189107e61768267141e325c0fc82eb16460b4c44d8d8f127132a63da80b485d70bac5918c838a6e24e2175c335192e099c50782ed16461d5444d89390a9615243378c6083f30bb4133827b010e32a4591410f81560bac08781f911791e7e11f835283f3099c0fc88a905c21e7c27f88ad18f30a944c6479f8eda1e7c62ac2a10e751e7e0fc88a905c2099c13d80871b9a023445641f98eda099c3a088b70f3e13fc45684cd18e21cb445a88a50b9a07e44e6479f8eda272445241f98c3e22ca087c2eb0156043c0fc879f1b7e1d0c2c18d5b1215153e2c1894483f3153c0fc438f88160e5c1e541f98ef60e3c0fc47bb8aa213ca1c7c841113e13fc281893b071e24aa2a7cdbf0a9e315428184ff0b060a9c6cd8267141e2ba43dd8931071e24822a7cc550a061dec2c18d9b0a9e1aec4e6861f0e86247450e894098ab1dec4e485830a9f1d0c470410f85d602ac087854f0f3f25c46ad89188a9f153c6ad881910ee1e7c27f85031212241c1c7c4cd011a0a9c133872d09c609f424e8c97074e0e3c694479f8a9e356c3cf8c5498d3170c2e4848909891e7e3b68c790bba1cdc39d82a11b7632d46018cf31b71153e3b68267122a0cc417082a310ae256c590827b06a606442a784ff1ba5153e39b861f12c62afc634410f85d6) (q (ReplayFast.packedGroup 6 0x145808025105e00640a380050012001c3fc88331c920bcc41f80230fa60904052819e803300140048007101621243fc88331c9238ac02488371002001400480071092009441780231baa1f4c4158019002e2c0c3fd85010c5637d200cc10d004a20bc0048007000a008c3e98145100a00643128a2d0a02207c0188a6507f635440cd819f01120ea410a87aa8093009c3fc883304de0d3c0248009000e00144008025105e002400380051c010126012882f1026002400380050cd619fc33a883b0ffa1b5c0248b7d8c5228da024c6d71026012400482c50c4a32f430a818704be1c7c5cd840d16f938ae0048007000a009c58088129017009c4098009000e00144058b0196022112405c08d004a20bc72482f31015370e3a2883690170234012882f1c92202c0a28dc29c231db46fbc5030e6d370e012882f100a006413e82810e560bd427183ad1b85202e4058009000e00144098df7004d1fe600380050012204c01387f91bef0ad440042f385e6051c1404b6389a6206e2c18a7e8ff30024003800510021fe40048007000a1f4c5b1881b004e39246fb88128ff338ac4158025105e002400380050fa62d8c40d80271026212472a82af0ff22df40a28501103e0f747088009000a001c4098027055e1fe4012882f100a00646c44e2b8012001c0028e2b1092200427f8b7c901f39444074df7855e37da715c009000e001401388131c56394615788009c57002400280070fa62d8c40d8e491bef1fe40468df69c3b0f741d58d729c1b13046f64df7804a20bc0a28b1713aa0a0413e81f705ea37da701c53d0ead37de012882f100a006422d8dc3874a38ac3ce4b638012001c002802710262c0615988008b1f0bfc0448280804f009c5b18009000e00142c78801004a20bc0048007000a008c7068df69047092400b458f804e00944178b631c92204c0048007000a1f4c2c78e590ff1205e2a08a82804f2d8c0048007000a20dc0138e4f1001009e5b18007000a002470e87f9004e204c41f863d0c861f4c0ba8e028ae3088c1c140278012001c00288011ca2207c5b18e491026002400380050b1e1fe42b880271092208c51c8003102d208e0048007000a008c70687f31ca6005a013c007000a00242c787f9004e1f4c012882f07560024003800516022bf46608017011e1a0c6e14027804a20bc1d58007000a00240118e0d0fe6009c00b4571903e002400280070b1e1fe4409877b1a56208c0468025105e0eac580801715fa202c01187f3004f172c2b8802695fb051457e87291359394641f8005000e00245b18e4f106e0094417858f0ff239443e98e49102639664308e029ca300240038005004638343f980171ca21ce21fdc025105e05140048007000a33042f489d50cd6173441987fd0dae32f430a83d302d20fec0cb849b046e1c7a716c3a30b9e17a2715c01904d21e22701ca390f9134fe0b481bc9a4b12e438d4b638012001c0028801004a20bc5b188230012001c002858f0ff234fc4158e03106e1db4692873a9c0734fc4158007000a00242c787f9103638ac3bb8e03002d38ae69f882b004a20bc0048007000a38b43fd85031c561cfa716c81b16c6208c69f882b000e0014004858f0ff200944178d25004a20bc1d58007000a00242c787f90e7e380c580883a9c0700944c0882e9c03008c7004d3f800e0014004858f0ff2204c40d8d3f106e0a6419780050012001c62e8e2c9a7f001c00280090b1e1fe45b18823103634c62a08a7a96c7206c0048007000a39545b18e03105604342be8d310ed620dc69f85989c07001c00280090b1e1fe426c8025105e375470188369a6300240038005002e206c72a810d0afa16642ce852b095234c428087fa96c71cec27f882b0afa04342cc852b16c5395e19987aa9cab00240028007100139260048007000a392442488010542204c0048007000a163c3fc82a7054a202c42280231c1a1fcc00b8e511a56394e0038005001220ac5be8501103e0f747298e11906e38443e084d30aee13ea729c025049220ba728c025105e002400380050ede092441b4e4b8a822bba724c007000a0024150858f0ff23924152881a9c933924003800500120a8441f858f0ff200944178813066e205c725883705da2c8c55685370ffa1d1c3e04e4b800e001400482a10b1e1fe43b787391c960a9c3e94e4f8ede1ce2726c5030841392e012882f0012001400380230fe6172c31f8643002e207c2b883ab004f20dc2f2866d0e821ff2011c8130046009c6c7c62d1b1d392640982a10531391e0bf8ba5036e2e1e11282628097023471b4029845e062a012c007000a002441f80250ff200a40138e47170e18e43e981750f92012c2fe4e47907e00a401386310bf500964098025004e0abc1474e45830e0a7a025c04900961d243a286b29c87062c14f4e41822a170271fc2ad051d38f6093811f04f112b623c84ac88f7167c23d80329c7703e408c4e398a6e1d5a516c76b145938de267853709c138d63bb8a2c9c67091c718c4a90df532561798c949c5f0bdc1a94d29828234a2709c62d0e7934fe709882a8af715ec69f4e2d8e8a1f22715c009000e001431e862b1bed38a63bc863d0e7d383631f8e0c9c4f062430d4e258d9e1e2a711ce070bd136a617e8da89c2300a40128e1094b31dcc52c4d258a0634926eac009000e) (ReplayFast.packedGroup 6 0x2a7c30983ef072e1d2427783490e660a623b1c89d05f21adc438834f0ec62d1c53485010bba15bc42c862b189e0abc58288750e921d1454f87848ec715bc444810d0afa21c417c889d00be017403088810ec6201c1578cfb01562a0c43a854115691d8e2b7888914d222443b1880b1141201e440887105f2227435b85dd1d7e224436088990c7a201c00a8e7a9d7f13342b788890afa18ac5a486129d7b37b41fa8422968f22445b68b469d7707c40fb835a9d37117422b859e952f0434405c5410b310be617c8331101621d2542c5cb0c05202e3a28e9b114104ce099829e85f315bc4448a851122172c44e857d1b72180430183e307c205a443e856f1122222417c888116da140444c8a970c8620bc43442f98ade22242be887100e2017c02e880300c236ec4d98cfb15060a9429f880b05f12a164388a8510d229a444e4a8590e21774022818f113a2a144508b5312fe1d5443682df055e0a2c75bc163025e26ca5a9c67f113218945a94eb58cea173455685e71d570b7c09b828a9d3715bc444805f00ba01843a4874b112a310c2988aa49a5704bc0b14a858bba21c40c7889d069e017c02e80450e821d1443a8349160a0abc14b818502c621741458a850ec21cea582c56f01551d8e36088990ed61d8a57ac6bb15ed15be44e856f10ea34ac58283310eee226475588a105ce21c457a8869048e3ad41a94af5960a1ddc44c8af5110213fc53482b511222f9c74d4eb59d6a21c22b7c07d0ade020457a8881113a13fc75b85c09d373a6c4464eb18e96310a695cb051d6221e25b3c01101892c1657a8881160a13fc44e456f95ea22042a8856e96bb0bec5adc54b0ead08fe11f8d2a969f35144384b318c3e1ce257ac06100ba020403e8b4f16ba17142c9857515ea226475588a1160a133427d887107a62274281887d14fe22445ad86250eaa32f45b38b311a8a21e25aec1e911392bd644e86ef1d5622845a78b05099a020403f807d03d2140c2e2887d0aea29fc4488af510f22c7c15c8739070a187c16f8eba963f21c4030805f00ba33ec03f807d14d20acc0878b1f07052bd6030805d0b26017c57a8cfb16ba25fa57ac34f00be017475b834915e93ade030805d0e96164a5a7c89d0eee22643bd88791d56228402e805f00c22d3c29b8c4316ce3ada75dc88d1d7319fc3aa4eb79d5622845ae875496cf0b9c5b34eb580fe01ec15082a9054a21a44368a6911220924446815d0c720702759c2b117492d960ab8290969f2d3c44c877711392d3e02e805f00c22d3c6218eab16ca228251ac031055228d25aec66f16b93ac63bd889c969f3aac4508eb1111a2d3c44e4eb180fa142c2b7808100c201742c985c1113a133475588a10e5e295626f8753073e2952757c2e70ea93ab604e82909d573aac3b6889c92f3188c4bc4eab8e863aac040807d0b8a017403085929d5715542b74ea983e20d4a753c29f03560a62752c16d0f213a8e28484ee85d30ba40194ea18fd600ca571c67f0bc92a7e040807f008a011c5898a9e8bc722542f18ae29d3f1bb438f4e9d8a822cb274dc76d0492228274cc3dd14853a5e1d58e958a6e137a749c267163e21c20b5c23d02d60672748c3ef0c253a3e3a088a09d1b150429688a10e86310a745c42307ea1092744c8a1049222624f8c3370556013474380e301d20b741bd8749044227c41454e8785560a32742c2e711b13a0e12e871c9d0318fc73fc2b50e7139f6336865c9cf70a6c01482989cf303c45358e7780260272737c28f051603bc7374e75851639ce185830d00a539c6147828b0bee17ec077846f1cdf08340294e6d8c5a276a735c7530eae1a14178879c9cd30aec01a4e67806a107a732c233069a01ac3744e638cda29e2730c47101e6014a72fc4d70f213976294874b01ee03840624e5b8ed2396627b85f30521374e6e985e89cab130427e85be9ca718a40be861495771a2455d4e518ef2096c1be4e4990e20034005800f108538ae3b9825d0e493806260877d0b9137d6010801f0bd537c630a861307d206140174de980821fdc3464dd5894e14fc3d44dbb8216150c2cc4d7d882a29aa695c2450f55269e1c48d7c800b00144d34cdb800a37a24fbc00513ed304e0028df097a700146dd4a01800a28025dcc00519b52e5e0028c1280cb00140324063800a018a033c00500cd00b6002802c805f00140174863800a218a5cac005172d1ac600286b0971700145ca4a6d800a2f4a512c0051715267e0028a6c8f330014512431d800a0c72268c005133d014e002805285f301c440182f3811a043417c82f3015a13443cc801a871b1cb43a98bcd071a15142a08bb899f3118c2224bf9840a098a581c00517f12c0607280c495fb07f40ed482b800a20aa41dc31906ce20ea53ec0e907012616076811a909703c404e483f82c60a2a41dc0e9051920ce15b8a7c905f091c5aa482b8d6e1b0443187f2903f0a3414882bb02c5204e3218504901f0eb41d289849017172c40287f91016203a3fcc9ab10961fe2407cc4712f6065c0f8898a901705bc67c8602900b050c3fcc13d130d0fee158833717490be609f826904f9090631e8df6814b140c6274049811a2bf2013c5031c51009615a80198c7e1cfa004c77b1a55001e31f89b0800b00240038005004e204c00c880e80471a2c17c87548033009c4098009000e))) (q (q (ReplayFast.packedGroup 6 0x21b609b839f0bf1200e2ea83e10c0113961e284f680e3018402f805d00f633ec2b7888900e2200c27184e50e5614fc2a18cb704f9178e45081e98a82295203dc047111a010c43e807b10f222744da863700fe228203dc07b113901fe2f1866b008621f4023888d0bea01fc1e2888080f7011c446804310fa15bc44489c71102043403d407f808e22342b788890bc615046d3407d8022055c512407b8ade222402f805d00c201f474685988087011c446807f10f2010c5b6889d0c6217dc09b887103d221b403d82af10d20aa40188a31033507a603f8879054a07a2405c4cd14a907a603f887903d2228417b889d00862db4023888d0c6217dc09b856f1112017c02e80611642202c53d489187ba35ca0f4c047111a010c59c889c810318d46f140438ade222402f805d00c2226444e804311221b0404088a10e863a4a040c8990ade222402f805d00c23afa022c5790a622c2a021c047111a2c1458983bf00fe0fdc2b7805f00c2010c3c287410dd22d02021c0430102011c446861f03d201fc43c87690e7222845488a8e80870204023888d1626187c2fb8b05077e01fc1fb856f00be011402180611d1e32cc39c86e905061d041964e8f8ec21e12659c047111a01845a0c3ef18b52c4e2b78889113212a4440856f1112017c02e806116263ac44504b138ade222402f805d00c21d0c62188958af214b42cb408196262254335856f11122d0444c407f8ade2224659889d008e2234040807f1d1e18c43bc87249d1f2c1444e839f008e22342b78889113212a474788951d8222843b784af199e21a2760c66f0bc53a4e62185791b713a3e747856f11122264254805f00ba01847494ebf89523ac62f1866f112a3a4e3a38c431d1315e42988596960b2c14023888d0ade22242fa8cb38cd62db45898899112a2d062548b411131313e0978618960b2274023888d0c62226431c88690c3e22441ee856f160a2222589c047111a19ac34d8b12986f004404d4b6d808e223433586a116252da651280111cf52c4e45085e38bc622042b78af111112a6631889c08bc7018402f805d0bc6227403d8cfb0ea62d4c589887480f7011c446863900fe01ec0ae8a9896a70bb43aa4b4f82ba0adc1454b138ade222402f805d00c214c47584a8f8ade2224434805f00ba0184154810d0afa16646af880a94d3021c056480b8a623ac443a45e3913a21a4405889116260f4c4388047111a187c30986b70c3205a42b78889138e21f401884d914d215f444c8d4510f20434154897f015a16640cd8a8f0bc52c4e434880b1122011c44689c710fa00c4589889908020e7c4388047111a187c2fa805f00ba01846a28879169e1bfc39c82af12fe33ea5a7c2a9008e223430f85fb026e271c43e803114b61852589c869008e22342b78889138e21f4582c0311609202e2b78889008e22344e3887d00620f744058899160b12a4201480b808e22344058b4f10f1202e023888d138e21f40f4856f11120aa408683dd0062202a561c61f0e7929a62b78889008e22344e38a9d10f91f0e09881628f6705dc14b43af986e0eba3b1c011025e28922f1c56f111201c440185450a8e1e5c3d98090823f174408f85e685f305a44ef407d8ade15f44444047913a1d8c2f1888103d20be443c85dd0086011c03e8b0509e62c243b1887d05f221e4534876f11422d4c3b788a10ef222642b7888900e2200c2be8a9d0d8e1b243aa8ac303de36c203eca6905f221e458989b5057222845a987c300fe01f45a3c385163f0b7c3aa47c38f860be443c8b13136a22842b788890afa1d8c43e805f00ba01843bc889916161d1c2988c42962715bc444857d0ec621f417c887900be01740308b130ede1de44508899161614c43e1874718852c4e53482f910f21f0c58f808100fe189436b872294d31d8c2f1888103d20be443c85dd00fe01f40228043008e22442e58a6916261f0c5a38013079613dc04b87490e8221c419582b307092d1e448887d07ba2d1c03f807d00be017415c8383070a0c0c1a68b5996d226ca5a3c05d0ade01842c881e900fe01f402f8043008e33ec04d84f707960e6443882b314720e0c0628e930a521cb42698c4296270be443c8a6916b12c26513809a960b004c42d4ae78026026a534c2f910f21dbc3bc8e888ec7178c44082f910f214043b1889116da226412488a10ede2d623b1c5e311020be443c8ae710b1178e2b788890bc622443b188a116a62bc2403c57d0d691d8e2f1889105f221e43b787630c4a2b9c39c47638bc6224417c88790ede27d4030805f00ba26d467d807f00fa2b9c1c28309021e21d22f1c2f910f22b9c403889900be017417c88790ec622843b785cb00fe01f41c1838506120d344e487410bc5201e030805f00ba0be443c8763114226d467d876f00fe01f45738383070a3a4c16f8309069a3a0458488688ec70be443c856f111209242a088990ef22b9c03f807d164a0e1217cc2f9113a1adc2b78889010201fc2be876310fa29a4434880715aa220444c8e1d11221894589871f114219ac5784a69913a0be435b8871010201fc53488910d82172c44c863f15821c7c09b8a9f8cd6179a403c89d0ec621f42b78889021a15f443882f903d21adc1a785dd10d20aa40188ad51132201c44883dd101702b46598400900f07a4040807f00be017403086250e46) (ReplayFast.packedGroup 6 0x54319861d07920144036874703be04d40b48f949f2f25b455f89669f2b1d1c4b28abf12d53e4e03e8f3e9f1b1d2c036806b002a0e7c1e68415069a0d247c6863d0c561d1c3a189c916ea1dec7c8cf5d17e23e3e2f287531e9f3d3c4984f8d8e9601b40358327002200541e7804f018a0d341cf8f8d1d9e14a27c6c7470e863df27c5cb750bd23e127c4cf851f0f2dd47c04f8592b2255c4908f8387ba21f27c0c5e9114223440a288b69eff25ac4ae8afd12e50d961b483650e413df64b5895d114225ca7bdcb751eed35066a0896a9ef3256436589569eef17a44ae4f7584be1e0c3904f739ee63d92773c2bb1dcd3d964958f6512e13dce5ba8b1397e22c4c2f2895912ae3dc65f489209edf0aec1454b1392c625a44ad8f5f16253db62be89549ed715f44a64f698afa25427b3c60707ba24927b2c96d17d2259a7b1cf5f09f53d864b18abf12d13d7e4b183dd124d3d764b8896d1542257a5bacb7512b2174c4ab4f5b8bd623927acc5e511c93d5e4b9896f12d624e474e89529eab15f44a94f538a82238a7a8c57d12953d3e2a0894a9e9b25c44b68aa312bd3d2e46e88eb11d2239c5c688e29e9310447a3c46707913d160f787ee9e87398c2e0482390461f5a7a0c9670a6e250279fc04f00a20caa79ec15d056e0a4a366c16f0d9a180a5e7c77d179d3cee233846d0b913ce612e8629037d3cde1da841f08c20e725b6c14f16d93cd627e8f269e430e7c7904f338a622382798c15113393cbe31186149e5b02c44c34f2b864e107a794c66f15ed3c9e3108e8e9e4b0bb45e04f23806e06da790c52b09dd3c7e17b83549e3b26d430c4f1b8c361b7436f800c9e3305fc78bc2b105353c5611287209a1f041c68749cb867e01744e54f138e461c6c103825e8f631ec43d04f1185be275a787c2ad17493c360758118886b10d424c8467073912b620084ad08093c2e0df81bd0406098a784c0531e0f0f1c2774f05944a027402681629e0718540c3807a9e03080c1304eff890e0fba77ec25f17353bee147828d10ba35547794ef982be39bc2fe4ef784460982712c6d11c493bd60bf829a8e2f1c5c385820e9de70c5c18a80529de30ad401a4eef8c86140415a873c9ba317246e885be9ddb07fc0ef4eeb8c56393a774c1510bf53b9e0a7828a98ef185463b86189dcb1dec39d4ee38e5a0b2432f4ee1830a05dc3264edf8e2a170a182c307060a014a76ec62100f50c4e189831100a530464fb8c109db70cdc14b4ea983ee3aa2730c9530a5a251a021c0431cc139a60218e689cdf010c7374e75808639d2738c0431ce10016021800499b7010c66d49f7808627da609c04318252f4e0218bd29403010c5004b9780862e5a006c0430019002e021800a801f010c0074b9580862e52358c0430d612e660218b989717010c5c54a6d808629b24cfc043133d1e660218798863b010c18e49a9808626a2268c04309a100d60218034806f010c01b499580862652029c04300a53b660fb83009daf189c36e83eb0c2d3b56021855d0ab2014a769c4d30aee29fa579c5cd15e53b4610481669a97010c0078d4a9d9f124c24b8ada970719d45c14ecd936a0a7a765c043172a1aca764c04302ba378c2fd846f1cdd3b1e2e185c708d21312739c0431ce53b162a08aa49ccf010c3158e669a9b010c0078d4c9d87010c66d86a114993b0611881889d7f13cc27b84fd07953af6021855f0ac6014a758c043001a002c00787c89d2708ac0ed4e8f80860f1469685f50bf62fbc238820b00a53a362be8a7e80330af43bc80189cfb12341cd84449cc703a408c4e538cde234270ac61d0c2936fe29b87529b4f188430a4d3985961452682c6cb11a12c160808b0499e71e9c3ce4cb78c821c92659c25b070932b6021871d0e36096c25f8b8b063a1da2174c66b09361c6a06cc5410afa2c1c2668aef159a13ec3a987570f520eb406c83e30d160ba264acebd036b010c0da803497ff02ac4604bed8492234a5dfc10105312ee60fd825e8b5b010c2d6811714da1c825b6c17903792d060c3861496730f74589c6cb14852c162c48cfa95fb17345fe4ad3808618f426085031c5216fc15e80351bda108c1cb89a2959f15dc2cb4ac191f605144534ab597da2292548c04d0ae52a3e480867f11f52a2e5df892f0a6e24f252ec48508c2131a517c17b052d271e021800d001e002c41b49b58462011e021804682eb063c0ba400384de000a450c65117fd1b9e33c8ad28dcb1b9403686e6913b19fc37a4805803e2012407c01f101d043e137810e913320c4656488d8b9a39f2444c2a3192922063518cf290fb174c56748798b9a398a43ac6df1ca521c61588e1490d30e2c6df41eb83d634e2422c2291a091fce0988afc8adf010c006800b001e1fca03fc043001a002c007884480f72974038c0430016003c006886280c322ec0bf896480bb010c5174047801a2ee2021c047111a010c43e805d0c6e227202fc1610bf901762b7806100be017403d8cfb054a011c446804310fa22744e3888100c2017c02e807b19f6023403882810ade018402f805d00f633ec170887500fe2ad2038c871008e2234021887d026e17ec1e28881073e2274030805f00ba01ec67d8137158221a404680708bc70bdc1528a8a8adf011c446804310fa22744e388810c6e21e42b78889099a21c44e6876f0bc5)) (q (ReplayFast.packedGroup 6 0xe7c72a8d971efa1df47d685c51cba0dac00586dd1f893eb638384b900e1389e155885c86cb3f1c1b2834d00da164477d43659fa60c9c7e381df073e389c7f2841509d6164424b848906ca3dfc31f86250ef21c841af8faca01b1b2c6dc500b854e21827f2cfe51efa40163bc89c89fcb18947bf4e279c4e18fc312877900523c8c4e44e279f8e389c770852916e60e646cb8067012e3f927e9c3271f8e077c1cf8349068a01b4119822f200a40247e9861b16ea26cc7f54fd380da40241cf8f4d0c362dd43228fd3082a0edc279809700c940262058fd8a00f0ad439d50059f8e0d2477d8225046601b41a2839f0b221694801863d0c7e18943bb8a2b1f1224144af891911ae215c45e45a58b4a169c3905003873e3dfa800c6271ff53ff647d8fd5921e22cc6da894a9f8f01ac7e34efb864e01b40348233045e08945b985291dc213cc20a8efb20023f5427f8ffc9fab2dcc2948ee109e610541cf90030e5e1cd45d7838501ca031400983cb07de3cfc30d8fd5051d400e20a8ffca00310541a28f231ffb19147fdc61b1fb30e5c1f74f238e6a0a6a77dc32700d23b842798415044a08bc119806d073e3bec79184ff1f8a119c7ec83ca9e4710541cf8aa10e420d943978363051a3ec43148f7b026e3c8a77dc32700d23b842798415044a08bc119806d073e3bec27f8ffb1fb30e5c7ec4ffb80da0fbc7ecc61b1ef93ef64b686cb12cd3bee55087210e5e1e0a713c4f3082a1422550c41308ce130a193c74b064d05960b2820e90cb18b47134705801e002c3fe87d71546005a193c7431f7a3f847ec832703be2a8407e85251fc6105443284990e0a18f431586e48e0b149407e8349069a3b8438286e50c1a0a6c7f48f5690cb003c0058865079d1c161a4834d0c4e19040148bff09321c142df8fe505563bea5ffc6ed06ca0a6a550cfbd064e077c2948101069a0d2455082b317fe18ac7d5c6431cf52ffe7de83270a5204041a4834d03be2a84159839f079a0f4400780510b123fec7a68f910c5a058c7d58ff505be0a2c5ff4ffb856618fc3128e7a954304041a4834d1fc20e7c7fd800f001601744e583cd0ffa1f5c14d84150b9a3fa47f28aa09ff7162449c895d12d625cc76289529fdf1dcc3904aa192ba25ac550896e9fd30da47fe4ee181063b82070c0e102313ef611782331fb21d0c30d8fe91fde3ef419e8ffa9fff1cec7fec3670b913e465ba8f909ff70e7c7e84ff996ea3d747b482491ed53ef61a28fd9045e08cc30d8b750e860e7c7ae8fd31fea3ef416f8ff7826e2b127facbf10ea93fce0348ff180da16427f7cfe9045e08cc1128fe10e421de4398829b06893fb6124896e9fd73f4c7a64fe98e863f6411782330c363f7a7f3c8a111c93f963208fb09fc70f341e8801310c93f86209846707a13f7e1cf8f7c9fbb39742e04fdb809e01441944fd988160e5c1e64fd397e217943aa8fcb921e0bdc466444382a6083a0efc1df1f8e0034115805d088617c409a4fc7820203f47e5852888871d1c115822f073e3f4c2218135026e3f1c321863d0e862dd42f4895f1ef2256c45988e517e21bd419e8fd7848e243a7e3c22f045604d47e9839f1f8d110e7e981df16e60e7c2218fd5826e3e2a7e9c2331fa6102c6064fd383be08cc00a83ef18193f3e5f88fcf12bd3f465ba88e50bca2fc47e7c96d0cda25c27e6c963154625827e5c74716e53f2605588d89f7b2dd419e8fbc9f8f04dc7bd4fc58efa1c827dec5e911f625644af890f12b63ebe3378eae8887110c78bc10101fa14a2221c00d00ba08ac09a41df8e96110c0ef841508160f141e0806b00da0d341a4806b00221d0c2798ee11f5e3edc7de85891e2e3ec431e8fc29f7b13cc7db87431e2e3ef431e80091f873ecc7e0c0ab1f7f23ec47e824912013ef67de86469e2f05dc78b4fbd8c823ec43be8e549f6f3e9404c815300a53ebe56d8ecf092214a2770c0e30189077e035874b00da0d341a484431f5e17c41e38fa503be3edc2c487471dc23eee31886391f753b8677086351f613ede3a3806b00da0d340ef834900223edc770863900123eee05588f311fa23fc5f489009f733e4c4694ee18c9a3b8478b4fb780da01ac1a486350c623ec425c877d0b8a39741b58fb589221c827d9c0ab12093ec6055890283bf01b403580110e8e061409a8ecf03be01340628529091a124456d4faf80d61d2c036834d0692110c00a8011073e0f2c027846308ce031429487470e86162424b8ecf1efa3dcc1cf83650c7e1de4390873b06be13ac7d6c28d015623045608f8a9417099c5054fab97e22d4c4538cc111f53e4e4678f8d91a22fa446244438e9601b403580151f1a17c47c98437088612142478d8d0792105431983490e863d5c1b7c5bf06de1702637c8b511fa244463788ce9f53398c1484fa78ba6180a7cfc94d11fa244462e88ce9f3b133446f4f9b899a24da7cac9350ba624ca7c9cf8d0be21d2c036806b002a0d341a48f9b1f2a18c46c682b31f3a15d42c487430c6e18e47c9828b015623cc47e8fa114fd3e563a58f8d00d601b41a68f951f3e16243a387431ead3e967798fa385560a2a7d0c4cd11e93e6600a83c91dc23e627cfcf9b1f3b01ac00a80110e8e14a437280c5009e0f24205841309313e6e2f8806d002a1d1c310818507923e6609a805103bd3e563a58f8d0be2) (ReplayFast.packedGroup 6 0xb9c4614aa197e6245a1c7c8fb13f6243a1aecef3052508ae1198f148053077c637855b09ce13b42a8846d0a562a84014863d0c863dec0b282b91de60a320b2c3450f0a28aa014caa10456077c236838f18de139c2ad8ed509da154429583cb002a00a41ae902103c218b40b28e6510c905964e48e2706da0d8c0b2435d86920d143c2806b0e761ba414a82b50c361922014c1e10c7e18940148f7f04b61de439d8a2706ba05927bfc34513663dee05588ff11f62a944824aa183be31bc1cf855b1efd0d963148f7c8457077c236838f18de139c2ad8ed50aa214ac1cf806d046608bc115822515423fec00a83b70c360d947bd900720433f3c3a98f64a00f1de40954f7b868a3dec3248785200d3dee31f87210e6239ea1b2c64506ca3dec095813720413fee0ef8c6f0aa211b41c784e71daa156c1cf83cb1ff618f4321862b204e0d1481a8a27206540d61a2822504560d8c1b4820f2066054c42f8064a0673f04477502796ea0894115833d0f0a28ac1928fc1041e257c09b85e89ff708bc1198ffb1fa62b8a7ffc06d06993fee30d8b7495c725744b98ae312dd31be3a18c6e9fdf1dbc4e44fed84b63fba7e6cfcd12ad31be1cf81df08da0f442958c6f1fd93d765ba8b1b1eb93fb6295897316363f4e3138f7c98df18f47a68b1b9f9e1d4a0efc74703bd0dbe7398290864f25744b98fed12c9077e3a5874318de3f4c19385f103be0dbc1df83c5078e3fec3189027069a01b40328b73098a2c6c819859109fe1dec7ff50338c3e1694815c4ff1f75409e30f8005204700247dd4f25920625ac79289729ff70c9c2f88c6f06de0f1c0ef83bf1fa63fec815834d00ca2c6c1e290270c46408c7b2502da062405a815c3c5202e17c41e38005206140a630e901696373bcc58d400585560014145502186c6083a7fdc3270c3a0dbc4e9c3c5202d224649288b7112225821b7cc6f064e17c44e9836f0c6218e47fd88328e0b02ac38289049ff70e7c70f808713fe237a7f4c7570a8224d45e08936971b387c419c8bf021e23621b7c9d31fa60d34117823300da0c9c1b78ffb17190dbe1938c6f13a60dbc7e9834d00da08bc11985f11ff64084419841508260f0c77985911fd20a2a419c225045e193401b8832a0432c141934ffb8c423fea1b7cfd3069a01b45b985f10a523b8470f902906de2c16319901693a731bc19e832703be2c1430f86390316274a5ffc4cb09312c16637833d1fa60c9c2f8902120562ffc818902d1eae1624582810f1d6140c6311901ca05f1ba40384bff864e17c4637902103be40ac19e86330c6a18740c58fd3067a3ec42c4800f1e8e2ffa815c9cb05560a2c2c4849709120d7c1b187211ead4086637833d1fa60c9c2f89021205240ac1b7c36f205b18ec80b436f8c9a3d5c20a841306dd40ae31986351f621df45f084670972003c1e450298c3a188c813d0231f25409623183990791408e481896b1e4b25bc79288d4a0433e941558463051e407e7708528a03b240c08788d49df73bcc1484c6f8e863bec7e9834903be089411583270be231bc1df83c700ca406c2928084a037025c04a8325041e014a637cefb0aea3f4c1a4822f068a0c9c197901b0c62187c31c8637136631bc7c9c905021e235a637d01d099a3d8c27d8f9318de0f7408788f2a03b24d447a89091f5e24da80dcfd3069208bc119806d2036402430d8b8ca0373bec0ef83271fa60d24119822f00da402430d85910a4a405c20a84130c660ee43c080651ba23c8e04980849df73f4c1a4806d16e608bc1198345064e14a43a18ee11df613cc1e28f232012186c80bc96b12523e0c4b24ff1920e24445f489149fa701ac5b98f169df70d1419385f103be0d240368233045e2dcc2948ee11df6004c05f829b2012186c7e986371b1a26cc7dd87350e62119c2df4fd38be22e341488fdb02320f2420a84130c6617047ab4fab84ce0b841694efb869201b45b985291dc208bc11985f100ca3974062839707720ef4072861b05222e343188fbb098a37ea5c6c939120625ac4b288d504ce2bf62668c708e0b1c1408788ff11e623f44808b8d11f11c1646988cf118a232c5c688d0864f1d2c19343658f061c8432243278e860c9c7e381df1fa60d94382834d1cca01b41178efb15fa402480184ff0ef6186c39d82bd1fd2104c3244afd9f8e1c147f8834c8e0b3f1c1cf833d15fa3eac2c487049f570e7c7d5841509d63dfc1599017203318b47b950179f9e404c09b828f202d3eae1cf8f7f056627241b190191f563dca80ccfcf0c5618b480981370516405e055901595822302809c5eb1fcb2484589c959129632bc4ad4afd95fa002458984150c9e3c643224b139f8e16945b9848506dd2bf67e3839f15fa2dd47be82b31fca10545898f64a02317947c24fe58b4a3eac6cb4afd867a3f1c57e862b1b2e169479180470c1e183424c846709952bf61cf8fad15fa169420a8f190c9d2bf65b983991b2e019c3178afd10be02aa7d6c8ff11f62a8c4804afd85563ec22d2cfad0a510d967e98fc7073e0d943be8afd069a01b4119822f044a3bec39085a508263f94801863f1c163e244774d059a0a233a807c95d12d624a459c89649fcb402430d4fad9dc213ca57ec3651fa63f1c0ef839f067a3eb42c4800f0016271c3eb8afd0ff93eb61938fd306ca002419e877d1f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x244442b88cea10b0994499508391de3d4e7a988dea0c31cd414c47a992e215044a84265a0c2259a0d5c74304ca06ac841861d0c4229ac2a8892912de254c254852b0f52254a841c26508da14ac0d585f1210618cc31a8a6b09da1544481897301563bec4fd8916a1070994236852b03560e7c4b2896f210629ac494855112a612a46c98928a10725cc48185f10c7640744fd89171f4a23b283dc75718de230453d88f0a03731bc83a88c084cb1d0c1324fa987ba23727a2c8ff12da253c4898db5116d26a64b28929160e24e2132c1ab21160992307c0470539099613288ec8a4f398c2e1426580523a9c3a381ab005217c44d48fa920f60f1c84282648a4b240408788d288ab19bc5e08b2d0d761bd437980dd08aa3d12265c8ff021e2342132c1ab005217c43a389a91f5241ec1e3864d2106132c57c8e4504ca40bc0f08067053e406c307860d010a149c29284989ca7394c4695083835600a42f8874713523ea483d83c70c9a0e7c57c8e4504ca40bc0f0858900ce0a7c80d860f0c1a02142938499093624a466788baa0f741ec4f4901ca0f71e047ab83c908ce1934722902f0b122f827d4c9a90e8e06ac2f8841508260f1431d83c321061e047ab85c9203a41ec7d449a9835626a4845c61d160b1d1c582508997462362843c6cb11d141fe48288f90a8223d27fdc5070b813e6647e8331122126a601489a91c833a9c47649a98e8e00a40d58f9920fe0f142f88ffb00d60f141e384c51c8226a480e5085800a407283fc747120625ac4b9896f1f5e245a825c58b20fe14a27ccc8ed1d4e01a42f8904b210a0f247cc804f00c6030c04289e9014142162f883c321073e9480e504b80d62dcc03485f120963e6403180c30a52162c7ab504b8f02412c7ab5081821e22fa83fc0f70b8941f6156828a9c83162c720507b81d6374283cc961124a211c6c950778df607c437942d785ae0b4c10d81d2a0eb0bdc478507191ba238c254907097b303945ec507391ba29fc473507191ba364c473506f882a104c2e0506d926641ae53f891aa0cf419c47a4a7d81de29f2834cc4d110d419e17688c683571d0c0d54fd78f620522606c5eb0dea218e7eb88b280e301c46068862a0cb2394831c8e9154623aa0d5c747035541862a0894c9047002c4e3856f001a208a82fc93b1526235a82ec0c300c5416e33f8b52a0b30564145505791ce415647788e520a70924475504d849224527d6cfcf1f5a3abc7ba8eb3122d06ae0d5904ca0a30a7c476504f89222dca826c39f15c53f764318c0d1fba162c2c4800c83571d1c0d5504b8b163f4a822c57d11c540064c283809fff045470044438132025c77980530886018a7efc2ed05ad2c0e77082908a3b0b1414c436596ee22fa0d5c7430a3a06ac1b28029160623b258ac6df04aa3f12581c5890b162c0c753864a96072c0c023829e96071b7c0c3900086cb06ac01483650a3b189c7ef436586ca18a480743658c9623b41e685090a3a13cc7d8809715f22c0a0d5c365073e06ac23689a309da40e41e58fff0c4e2dd47d88efb026e3dda0d5c36500522c543be8fd3035623b27e9c415082616fa58acb1511d93dd647288e9182e2fea58ac1ab0c8227a47d8436580523dd481c839f208a3f4c81c839f1b2e0f2c1e684671fb6411c275836515430b0c1468aa120922ad44ae896d117a235c2e68b14a09323ec47f90150b9a17a2823c5290b8203dc2d25045873e3f4c0d5504391f60cc448741ab9b2e0f2c2948467053e0a640d5864b15f2183c3068187005a1264061800a9eeb3dd4476504196ea305c2f24f7580523a9c1cf8fd31ee940fe4828331123140f647f833112253dd601483cb0c960144233829f0c1a061c7ba503b828a235a81cc551134540de1c78757154a2e2281ac90512aa246462e88d680531d2c0145033a0661b0435d8960a067258c3658968a05b0ae414650278b121262810c6310c7a0f2a803c95d12d62a8c4b74ae392ba25ac2e68ae29fff18d432083ca9ff725ac494896f12a625cc7bdc6bb1e7b19bc54e4d7d8afa253a290c96b12de2cb44b9451f91d219bc47540298e8e00a2205c4e71af9077e4818b2311a900a60ef851d00510d162ab805282cb133449d4029805217c40ef852b073e059400983b9077e147c290861f0c720d145778f7e868b0da42058345055e2da25c6c7571ec914863a185f10a4240b2400c8d3165a2342290c52b06d23ab459289728a3f059401483b90c3a18c480b440b813a387a1b4c0f11ef5059601485f103be11b41b48551078a13b4273855b0a3e102c30f8165068a387c7dd41658c3e0f142f88fbb000a0592205c55b09da0f142f8846d0a421934400834508163c924e9c06b1ffd200671f8f248a43154427685f10c4614841a28e1f1f61148631184ed0be2407476a828f0a420a4414a808503fe04d4400451f86d200a430e863113a5102e7798f3c86d300a42f881df08da29ac6be8d8d0816104c310863b0c661d0c236851f068a2e34078857306d220cc71dcef305150da61b383690b8d2e365c683448a3f11b428f80f10ae638ec7d280a09c771e042e380f91cc5147e3728f570aae38ec19e833f0a3d3dfe47a810f118d147e28f8e1f09323ac40878cfa9c771e0471d85c69ef703cc1484f15917625bc794891680531d1c0144e6581fa02140314c6f85da) (q (ReplayFast.packedGroup 6 0x390432743b587321d2c29480131cba0efc1de9003076a01ac2628ffa876b17c428e903083c3408c32387430e8e1d2c014839f03c21c5c31983b50c4e19047d88f771c891c5e3a187470e961c5c8078edf8c523ec484f8e45920625cc4b5895d122e2c0e33a8eae93530ab41464717873200543a58529002617c430e86351f6226a428ecb011605078681180130732191c72e8aa1082a191c8118013073239745508743205214a400a87470e9600a428e80690176078428383bb00a61c5c16f897312d62ab44ae47178e2e04dc4b9896b15e62572550cedf0b81147629487430e9639741cf8b011dc20314722804d1efa18a40b18aa105221472814d0230e8e0ee481449a980d2062c8284717841e1c5c4d44e458efa0e044d4c7190b89191e3a1874b204600a43a389a92142191c7228fad876e3d5a722c39f0c8b19143278fad1e99191e8508747073e16242c5800f0c8e39148324647873e1d1c3238ea720c942863a383bf1eae0ee42c4858b001e400c72288eca00739043264f7796ea23b47bb81371f4926a681187471352400a84fc9e911d926a62ba83b9077e18744d4509d918e0514456509b8446083a84cc91b167224ca84bc1451175424e24484970e4142464b089252066283283ccb9f0ffd3a9675287a0a0e31aec37a5049924a3a344a7503ba07622f26accd590f5940e635d8970a05f1df45f047a98f5224da815c2f71781408e3a58292a027243c33a8912981b1cd45124baf8a8224d21e6c58b0a510a4e3a1835d035600a41e68c0d052618943168baf20131d1c7adc0ab0996149447d88a715d223025d7c62b07960144312862d073e2ebc2758735051e04dc6958ac90e8e3f3c7ad4eab995e25625d7c7471f9e0dec15c89fd11de110e7fa8eab20250dee3c28a2b11de3f3c7fe8bfb1e890a4e60681ab079a0d74014839f052618f431f90211b2e013c23684431e7e2ebc39787351fce0dec1bf4fe78e8e359c055829711fa23fc7c5c169157d2ebe2798fc9013635740088529053e3fcc0c544438c7a408431f839f08861de415c873b09d60a3c09b87471f15110e028839f1fb6110c27587350519110e3a384431456359a221c7470e620a2c6958ac91acd0a4e1ae839f05261d1c7b9437b982a2ebc2944293981a0d740d586431f863f9c1e683c10356190c1ae82b91de6217c1bd84ed1daa0a4c0a9806500ce018c411437b9fce0f341e08ef303560ae420a8c0d005213cc04c8053051607f4101837b0886046a7f3c1ab0c8630341ae8fe71f853fae12488fa9fcf30340d58643082a1e14515835d073e1d1c6b3c8ef1fce3d12606c1ab079a0d741cf903909fe359c31586250c5a365c1e58467208e16248048c0d1fbb18943a38fcf0c5a38ee265904917f6303e08788cc981b13fc3dd8747208e16242c5902f1f9e025c7058fdd00ca1adc60781370bd630344ad4d6783560f3427f835d20720e7c6b390210eee013c23387471ba200248114d6783560f3427f87bb06ba40e41cf8d671b2e0f2c3248467208e16242c588231c763d643bd82bd0e753d663a38b751fd538ee27f80971c1601947ed8ee69acf06ac1e686431c76359c00488329acf38ec0d5864308260f3427f87bb06ba40e40148f59012a03a42e485c10e6216242c5882300ca359c4194f5986ba06ac3218e3b08260f3427f9039205538ee1e681ab09fe382c0d583cd09fe1eec04c835d2072104c014839f1ba21cc43a38fcf16ea0a647ac43cd86ba06ac1e6863d0c8618ac71d8fc31c7606ac1ae83cd0c8618f420a90711a3a20ca838ce3b03560d741e6862b0c8618f420a83cf009e3f844d1902b80521d1c84890929c7706ac1ae83cd0c5618f40148e3b073e27f43a38fcf16ea3e3c4774e3b83560d741e68643082a00a41cf83cf1c761d1c811cf7511dd38ee02882af1592382c535cd2b1fb60a2a1aec74306b9123e473840b91c641e443e90711ebd0d760d586370c3e18c42f88a6b078e123c20584ed06ba154431b861f0a471d1c7dd435d8a460ae41ae45238aa21e1451587471e95123e53581ab091e148c3a39023205613cc31b86390c3e18c47dd877b1aba42542ba90331c75425629485bf090a2dca811c6370c3e408a291c48f14d606ac31c861f0c621d1c8158523212723bc8409060a05718dc30f902a8a4706ac535848f0e8e00a42915061914e23f448088f111fe3d0e3608f288a47187c31b8fbb09e60f1c31b86311aba148c84785290b16398c2e487310531148e5b9852300d612147a14e3ba10223cc6dc88fc891f29ac1e381ab0be2123c6c6c2b91c75123e53581ab0be200a44fe848f0e8e41843188637078e423c30f8d8d1e95423e262806b091216926c6c3c709e6026402980970c3e18c431c85f11ba21cc4477828b03fe40cc421813502d23d844748abf0cde22d457b8910891f00a40d585f10c62187c31b8a6b13fa1d1c5b9806b091e12146c6906189d61cd41474d8d89e6026408c85c11e9529ae0d586370be200a46c68a6b009e119c3a3908f20c2286431c86311065418631c86311066418430f86371f76424614c87311ba1423e2338637204a29ac31c861f0c6217c484782b9051e4244849872f0a0a412c77085290aea40cc46e8db911cd424e7058f4aa1230ae45b4508f809e3f6c1458731055e1cd46e88f4b9e9623ba846c957116a) (ReplayFast.packedGroup 6 0x1d0c3a5874712ca25cc4b589030d962c144b785210c7622ec476810f11aa3ca448b82ab1a95359e7718bc08a431d1c58285209a971b2c5188fa6981b055c73d4bd989722e364e582989713014477c4b09812e13da4c1c47913052b8e1548352952325a44a788470de52a3650688dc944b152c2a4879c93ff05745e985fc8bdf17bc34e8e6e8ae702642b9486585da099c168483f820e1eaa419c5ed0355202648d8541123d1c5e1ee892a8ae73b5427b452192ca24a44b78be912d511560058d4a8207045408143458aa60d12209c339107d0f460288a9086bb082419641e192ca21f44b54029873e078423681ab0052187c31586250c5a10541e584e709da156c2a880150e8e1d2c1ae8fad06f70ae442e435d8e961d1c1bd8f5a80531d0c0d581e108da00a41cf87470e960f441ae85511dbe2b8a1e8c52b0c3a14821aec39f07a2189c80341ab8e8606ac0f0846d06ba1154209839f0e8e14ac7ae4455873e0d743a38f7c876b245c17b88d486bb1d0c38b863903c211b40d584130e960d741dc8015002617c4014874708aa15cc1da880910663bcc75648338c7220ca404c77b0566272414b85b50ae2062a22ac55706d211521dac52b00a60ed475682df17190ed61928833053e0ed40c547178e8e1d2c1ae83b9202d1c1640480528dcb1d5c4b9464f925e12a448d45a58b720e0228ec8d114f6244a247cfa71ecd0a4e25c9026835707842ad839f0356123c3a3874b05260edc7b941ab835607842a8855b09da139c236852b073e18c431f9021002a1d1c3a585a50a3a21741578d668b4b1de44e48b5f1f91147683d8fb28357123c3a3874b03560edc807448f877e408a221c25b060a083a20ac61f0c560f42209c6310c7a0f42205c9211d56252a1dac22921350786014839f2046004c00a8399072e07843a38743076a14a43a584150886104c247851d0c8618ac3728fc30b4a1914034840a8a3b0e7c7f1806b00d21ba428e8ea70c9d16967fc8f508a3b19247d689fd10c9123e1cf83b90c3e11544fe848e88271d2c2948e5d1bf6104c23384c51fc201ac03685f10c3e18e428e818b053e20ca221c415073200543a580131cba0e5c1cf83bf076e0eec22190190b4919160628ee11602013440f45a58c92169403580690dd221944fe90088b4b14a47708b010b4a1cd47c4444389fe423c2e04415873200543a58529002639741cf86310c7a18fc31284151fc60f447f08069017601440c58163053e110c3228fdb1d5a3f22322c6310c7a18fc31287790e0a0ae4147808711ca27fc32247059e7e0dfc39a8b0888871ddc82544158c4a18fc3188399002a1d2c29480131cba0e7c1dd841508861c14034818b053e359a382c6250c7e18c429480c51dc22c042d2804d103e1cd47f344438c7e18c43bc87171aba13cc39a8bd906fe0e0c1028052882b13fc55043b58e960ed4811874703c200a4221806d00d210542c8464f9eea3f3c728897088ab187c31c8704882b115400a8013073e28945c484150c8618ac5ba864f1fa23f348198e45151a2b22327ce0b0c9d2e267e7839f07a22e243168ba396ea40425c4c0510c92058c0278b891fb63ab47ee4b898c9e30347054a2588aa110c00985f107720ef403684c50c72187c7b28b891eee36344fe8c0d11b22e8c1738f4d0e6228927a6c5c9020a2fcc1aa4d8d9eca3ee40879060971315d46c68b889c770ae41454b898c3e18e47dc8f7f021e13344798a7f11f91156221806900da11542c8464f9f9e38ea22ac44300da0edc1dd84c5077e13640348575073e142c2ca864f0e621dec5c4862d0c8e11547ac4b898b2a3f3c26c850b1c8a11544b688bd12322bd44b844559fea2e2475a882d111611544ad464f89fe193c2e444438aea0e7c7c08f8f1f623eec205862d1f21102e1cf8fbb1e9a005420584430c56062c5648fc088870e7c7a68fcf1f5a0abc2214fbb802a18e430f818b0772102c5648fba9f633e041cb8015073e0efc1db90191f1e192443289fd1eb53eb67e780ab099614944798caf11f13e3e24b86e89f130a347ad4f818b12162c0074f779fe2244a728c96d125632bc4aa4baf975e253a205c397002a21941cf88ef08163f3c5ba8f8e8817238c1cf83b90816258c633893304ca2c2a722cfcf1c82257c722895a9c8339045fd88d09c8b2564466902b121d39065fd8cc1116d2e0e49288b711a2012449a43b58e860ed241fc25507011c5e77982b91ca220fa1dac1e10052408c00980150e8e0ed43a587170c4a18fc31e86310aea0e7c6b389fd1f12191a38bc6250c7e18f4318839f0ef21c5c1e88b090e6a0a6439a805102c623bc5128f889613272451388ef015623fc47988fd11f62e0c47a47178e2e1cd4275885d05323f2238bc73b13920ae47e443b58e86408c3a3802903c21d2c1da464792da24ac8068966876b18943bb858b0c7e18f4318801500260e7c32385a90c9e0f4402781191c1627241da464f802613cc0748b090231191e31287770c7e18f4318839f0c8e3f841e885c900a21cd40b18a2505320ed647783650769191e3bb839f09fe18f431286311f0a2dd431f85e90c8e28ac82088ee8c8f3e147c4903a8c8b426449a43b596ea3e04672893083c3408c01486470e8e1d0c0f083b51f5a1d0c3a3874b073e19141da87430e8e0efc7ab43b580260e6472e906f076a))) (q (ReplayFast.packedGroup 6 0x259c47e80c520b6258a291c0c5000a259c4b181e10e8e2584819866f0a4618e445a8af71222239c31c82b92081148e0f0800512ce1d1c4b089570a460aec75a452383c20014062896312ce1d1c4b090330a4619bc32488b515ee3fac488452392ce19bc4998af1129900160f0906f0c6e20cc0028f8d20a2148a7c6c1e120de18dc0628f8d12e224ac1ee8b1d19953e36062800503c241bc31b86390e8e40cc84a8f8d021e23cc50e88fea12b4254469509b8c72043a84cc6c107ba2e8284ac901126e346c45c50918e8e1aba837c1e120de190c062874716123dc6819909112b23dc44ad509184923d7c5215087867a0a62837c0c5000a3d2a832c5031a393d2e2928f931eea09246074ea58d8225c26fdc90512aa246446b8c0da07e3172584c97112be24ac194c6c11d31001600281e106520314752883320a21d1c31b8f4a8653031482a80059d4a07841578dfb106618e42b98b89000a0ca4606828a800b0abc5c48ed5161215cc029906102ae17f42328004a0c30abc73d4dfb83c23a9406282af0e8e1abc01490511bf6140477784ef09ea28ac2ac87851f6e39ea6fdc7471bf63d92828c55109fe13ba6fdcdfb1f093a963a381e11d4a18e431b80c5209623744758be911d1412e157904180fa39ea818d031208241264d98169131141068488727209140c67cd8f691ec53f8e101820505213a967528fe312be03144b881e10d823a6449586430a0622f43a38fcf12da382c57a89189fc73a9406281e10e8e3f3c7ba8fe31d5e243c3bd90310c863e12818c64911ca409e2818a2a9fc703143a38fe320a53fae2818e0a9fc707840628dfa9d4b03140f08ea51f0f257c4b88a3b02d226cc4774f7d80163f8a553c137154d3a9606281e10e8e3a927bacfeb12013a9672e90531bf70abc6fd4e5d92b625647a78b2c9bf7092475a8968818b1d1c062449d87ba00c41538b170336325c24e840308ae3a926a7c8ad118e215c4844b03915a231c84e8d4e91230a2c09b89ac8e1b04bc016470b8c7a14144e440c583c218c406287790e1623f44ab896112ce2c0c488470b83c218c45ba863d11220314385802903c21ddc3bc872f0c621c34277852b206d0a4e08680ac818b0784318863f0526031447e895712c2259c05586751d5e28664048910818b07843188b750c7a0314448c92b1f7a2832062c1e10c7a18c431f82931f0a2dd428580dd018a23fc4a78d83116e224c41a8891075235846d7879d1ca21e2a062c50b03c218f43188f8516ea2b4406e4005800a156429480c501fa27f2450c0ab10130ae475a470d83c218c431e870d114224944908809154922864508f51160d228659c894f0ffb15f4583470d9236409c7c3429383c20a4c2a884ff0b7e13bc386802885270784318863d1142078431882930c7e18f43fe892b12be0f747de8a428ffb1ff4492890711e62c0c49047fd9f0a0fc41d587fd11210fc649d890911ea24d458189308527078431883f10c7a0a4c450c95712c224cc49189670ffb0eac45043f18aa213fc2798e0b09de357484a429383c218c431e8a190ffa0a4c4b6892b1f7a2872149c1e10c6218fc31e829307e222ac40e887b124a246c49086751ef90fc63188f86852712e40f0863d0d6e3dd42a984371bf63974149801307e128668188a1911cd40c650c903097fb27f446b47fd96ea1ff481888e68ffb0cf419f89c7001a002c00788490ff61f5c3fe83ab17f940c65ba908715193e1e5ba8a0c9eeb07844e98009097218c431f863d204e13347bc90290756263c29585c5022e014c7ba8f86a0531b2c49250278d9624d2811c20304120e026f5c26b1bd540860af85fca03324044538af711e1405e2488446a02304344a74e3f82ba38fa807c20901ca014a806c8df150222fa722c4591c8940260ac907ca00f245417088d2a0072cb44b04c018ba630027fdc51f0ea50e3e1c787530eae2a3c33f82e712293fe64b18957210a2d327f8ceaf12293f9e49d8a8311ad3d364478f4d10f53f8e006800f0fad3f867e689209fbb13dc42e828f02a63b527e8cbaf12d93f364ab8b0712613f0e4998e9912353f0655b872c9f7740dc83f8f4f175e19d475789091d8a24327d9c1170b893ec663787548ae701342b94fad921a27ec47c4c2b8d8a2a1410a86f4886330ac218480f8b96203c4d54fa7899a30d2407c80f0bc91e6e3cd87dc871b1d5413a838c9f2309244a84f8f81d203ac1464f89926e092449d4f8184d61e2266ec10119b93df626685cb17f6120455f83a5188d16b612a86db0b593dd61558f7380a23e940a98e7a9ecf021c5664f5d8d520c6c3b44827801e209a26ec4dd0e593d6647c82671195037640e887b124a1b2c06e887c9e9b01e403983dd080509de13b84e29df3234417688fe9b431a2c6d04ee391fa27ec48841e18e860782290c2a916ad0786290895d0a1625cc3a3896512d61b2c44d883d01ba078276fc6d307c61802756c34306821152755c07500ee0d626a6c00b1a993a9e23c86008aff15fc4bd898b0a8e0bec3ab4e5182de1b545424e4588ba17925adc55308e52c4617f8b5a8fc71514344875283570e7c58881aa8f8707f43e141f38e86259a06ecaa515e62284556899708b207cc06e847f0fc61f526c6c2ab052d0c2618487689a971dc43b440f7828a2bca070c0f701c12c164e589e88a43) (q (ReplayFast.packedGroup 6 0x71600281c5198e0d1415c90b3215e42e447750af800a071485787a9a16a13343a390330f5207a44a788f9129a174c6b3c66f1acd1ea64a887a91ed21ad285cc9cd13d239ec1b190b782ba41f285ac933126e1b04497887f104223d46d98747126a3e54337865f039e2adc6b350b382ae39c2858c8e31ea6201a857c005068a27046634fe988da17d2663ccc7120a259c49d88d704ce13346388cca998f0d140028cc7139a1dec7f488c7119615044034fe9868a001466389cd0ef63fa4856c8f51f4341fc7d08a809fd30d1400281c5198e27343bd8d450bba3fa43a38267215e42b2842d085164542be1768b2317822eba856c95110721ea47b488849fd30bb44978f658e8e3fa2663c345038a331c47788d911be0d9445f877b05da362c25788a4998f23bc0e2800511be238c0f4c4cd03d11ede0558779095d0d1600287b7068a331c85688ef055e1cf428187471ec942b63bb9025a0a623ba663c345123224ec48290a511ad2e261708c78868b1edc0e28005198e0d1485682af20a61cf468085030b6614a4812874717122ecc2fa50ad91b2236c3db8cc7068a1d1c855c51f1d5d0d160028777068a411e3a3905311be133482388e6a14f057415d8e70a08f411c47487290d962a32663c1c5000a331c47a88f111820a9417b9095811a2a4c63f82809f5f0bdc13d4cc7800a1edc66390951f5e244448a88c3021e0ad439e8503120e0f7458e8d6c9f5f42543a38c6f214e32544698faf11a142a64b08faf12c5429e49b8faf126942563db81c5000a1ddc1a28cc71d021ce41508747212a23f449989111e96233a84ad095120e3e0c4895095a12a23cc7c188fea12b31bc84a8c6f192a23144688d051439425648d88c7115a0f74018840118fe2c82663c8db06ca236463788df18f222fa3dbccc711de1edc0e2800521291ede663893b099a259c48c8955108224140e285dd0a16235c1338f6d207e221439685430baa175c3db8faaa14b0b8464a50a38a0a1cf2823c72d0ba623a26ddc1571339331e0e28005198e411c6dd907f1f4229526ddc005038a331c6dd9095855e01f47648e7a9b7700140e28cc7208e36ec4715047925e23d446f90951f7f0abc7644cc7998e3dc647a8ef1a0fe383654188c0998f0ba434c8f59198731bc4868c7911951a662a0907a85d324bc4848c5f118d071634c81c5000a0ba4584c77b198d26fe3bd850319861cfa174c699127613344b3895f0b9624140e2800505d22c2461a850311ae26fc39e42e992be259c3bb834505d224aa1a2c7770a060d1439f4699838a001434c877b1c1a27344724e0d800a071434c877b139a239c0e286990ef600144e68e0c8d333bc447d890f0d323abc3a38bf09de31a647df8699208e3bc434c87471ee1414e15787389de31a64778904792c624447fcc67f1d5d3d2e1738c949de307142818699000a383439e82b5055e3d2a706c69920a5353e77189328d3307143bb8ff91a9e1a641598ad305720af44728365206e263682388ce8d3307147fc8d4f0eee001434c82af056a263447d88c1114e3b446fb88f2931b3fe434c8ef1056a0abc0e28d4f131a255c46788b51da22a4c491839f0a0638324c6cff90d320abc6378d4f131a243c4668c9584ce31e24c6c1c50eee001439b8ff90d320ad40e28503055e353c150898d118a3874451469991ce23940e28ff9214a353c00290a3068b1ddc26085c70b7e03b41a2811900d601a464a87250e461a6437650a5838a3fe46a78503214740dc1b282bb11ba38744524d4f9a9e423e15988de9a9f23d449888df055e0ad46a7506d939a2362823c923116a3b461538048977b09740df81c1025e3b440b3838504162ef281bc5cb19c926366378267131934fe6c48a07026e34fa7fcc1c5000a3e1e3bb87389aa735a46a941c5838a3e1c7c8c95512963e444a64f87838a3e1c7fc89669f0f3e1c81b89051276257c46b85cb1f4d3e1e0e28f87206f0714771900f9f12092441c889701b13e262a08f510d693b8e7c489309b7715044fd88da9b270abc47149bf855e23ba0e2c1c512aa26fc3a38fba87e31d1c1f841c5937e07144b390851dc53406071828d051e3f6c80747938412014a0e2c9bf0a1634044828841113e24ec4af8f6d123240fc2e584cd0e5a30c427d826b1b760f841f187930f221ee43d080b505c60b540e287ac9a0326fc377850b1b2641fc7a785410a8e151448482e71d5e1a2c410887f00821fb43d287d10f3a1ed4484857d066234041fb9095031e04342ce8357006601641254d01a0da1cac6804d93937e1d1c81b49bfa14626fc15e82b311c6411c4778541211d0ba62e583ab1d32364c2f286b705d126fe00289bea14700144e040e38106038c04e50a18e5626464c8828ca13f235c4fd88c2a12b24ec4568db512111ff63fe88dca11f411c0558fa115022302837c0ab11f9411e05588f4a04f23ec45388c115d223fa79ec5050e7500163a18004943323ec00188cc906728a430145238eda409a002ca1903c20014291883320a2253463380c512ce258c3a3896120663cf250cc0c5000a259c4b188fd12ae19fc50c8b53119d3e368479046943300144b3895703c2286415d87471d6a258250cc00512ce255c06289630cfe078445a874712c240cc57b8a188a47001429188cf018a001447e81e11f1a426c4ab4f8d800a) (ReplayFast.packedGroup 6 0x172c2ea85d7121e257c445882d13f60cc42a483f481bb07142c4858b01ba08bc82a45a3a09a243a117c2af10460a6411789b281bb0fc40e285890b1615d428587770b5a0abc8298e810c7a1d1c5b481370b46191c4d680dc8b5b236c72488ef1d5e2c1c3358a5711b90fc63a183f08423233c69d81c50b16162467d8211119e15d446384cd10d620343968deb09f50996132893912ca254c0f085ad0b9625743a181e912e516b613285ad11aa1ff44a98743127213344b9854111da0aac697488f8c763b223fec2651206245c49c895317d6337a3d4c15d2166177a385d0b31cf5177e0e081bd04460632132c5ad111e1ff439387290e861c2c4a6893304ca259c2ef8e4b15e2255c1cf866b0bea18c43a3900312c51c2e44785ad0ffa1d0c2e98ccb0b5a223c3fe8dab0e161ea43a187271dc6237c47181c50aea3d4c31b81e89dc7172c7c88f8912611c2e44787790e1616b444787fd1b56172c54c88e49b571ff44678d3b8ba634ea3fec7fd126623f4266874312ce239c6d589630e8e25848198d669b571de438547fd9b561d0c3fe8f710f523a9441947a99f423b8c3a186370f513e8685a8743201e3e427b8c74311de42c446f4f5394fe23723fec7790e163d4c4e0863d0ffa238a7a9c77911be1c2e38589cc9b5707142ba88cb0e86231c6d588d69dc71d1c818488f838a16b444788c111b22c0e7f98b8f13f9223e2d68b03111d3ac615d86430e7134be3968b2521412fae2a089fa960707143a18ff3171e2c0c4fe8bc791de236c7a989fa9607232c46b8541213d223e0e285ad118e3fcc5c789fd11bd16be3be82550d261b6c38e45ad85d2240c49c84cd12ca34bc61a43f58a9635a44c342e9a19a0ba475883f511fa174c66143f58b12162c2ba83f50b5e15bc2d6810f10e2239a2d6c56f0ef6095447382b31a8a0cf45ba85ad070516be3a1826f0b96174c58185af111e2fac5e34df99b1622e269bc77b095d2fae3bd84af021d2f1e2e5872714fe2482447cd370b4516be3bd85031dc6043c2d5c2bd0c861cfa1fac7430e5216242c585950a162f1c1fa8831111e15bc488896704223e644fd8eaf0a92152c6b488650f4a1f340f543f58a1615d42ca8bc70ba60fd43a38b071249168e583892087eb172c2858595178e09bc19287290b12162c2818f71021e190c7d085af0b4616ac5f583f5171224621fac26f05da3ec433585f50bee0f0c1fa83b9026e056c0a8842304fe014c0158087017e03d25f5c5d70baa172c394826f12be410c445882d12b62fac5888d691bf13e8632185030e7e0a8415a8fa111de0bb484a4fa192be0bb46a94f718ba609bc7b88fa10cd61a4c4b68eaf12253e8628187770c7a1cfc2608a570e4a17dc0068203035a05827b8c5cb12be3d2c4874eb19f42433417485890b1615d47b88eb1215a23d4758826f19ca421c1b250ad91ea1d0c85690d3960e23ca856c8f1120a0bdc28190ad1eea18dc42982a1212942b6478890514ae423e335897e9ee31d0c7b850878566421a7b8cf7105d13b8e31e8ee29ee309bc7b88fa716053b8e28184c1003200d47454b0392761dec5818ee31efe18e44e688de96072c0c49890859a8a237a581d0850bba00dc581863f177b0af45de8018a10b1dec31e8503211e1cfa7b8c5950a163e9c5e34a578eee18f42608a569aa731e44874bc784ce242443f882112760b844fd83311d5e11746a942e9a19a2f1c3a182e911fa42144b342e98ba61d0c1748cc38e8e23fa174c72705d2172c2e98cc31ee2175c2ea87290aea42b263dc72718f542b6690826f190e210453f88850a7e30f482f4f71a1aa24ba661c743198634de6a28d369987257c7a78b2285d309bc17487431ee10ba63a1826f05d21ca413790d3215a330a174c2e911e942b6137869895db1c8c576871c9f4324cc7d388fc978f2f1c85690d70e863e8286bcfa7215b42b447a892f0e86435649d82ed1ec942b63a190ad04de3e9c3bc88df1d0202aa867c00b001e433a85cc6b921711fee005800f001a1fea869d0a51231433e00688489a47190c73f4bc79a462f1c3a18904978f3e9c5e38d238e9e42b48678d22a1a311ac2634d2384ce142c484887f125e20844fd8eaf066211742a38a0b1ad2348a867c26f18de099c6438c79121943360e289651a5e4332436c08d152621b413f50cd838a240c1338ce5127134be2e98d2e948f12f45234cb99862432c4c58cb9011e1382865c683028e26aa1c6c01f071939ae6d68e6aa1931aec7944af58cda2bd2761c595000537d63198ec293e30c344f842f3854a0bca626cc4d0f551fe66fa87f899db373c6764ddb80f2376a5dec77d17790d1615583449a330f8c68c4823801e208a569c77915a505d613781748b5b16bc2d6444380a2110a366c5d30d9932b63be8cac9fdb1aa47f64fdf84ce3f7a765c4711d953d763b98f5ca18f156c2774e798556297a3eac49307dd113e22787d499f313b473c4399873233e2021c20d00851b164c5879d12f61b143c4435b80ea01dc1ad50c58d3617da362c6c502e2180a861c24b06ad430648f890718be23127d5c3311f5542fe0ae8e7a8ecf1d9c5eb8cdaa17b166408688daa177056c2fb4bf397e6236a85cc66d1539331e3928bdf098507163a181c4976717d45d9839c868b057483e8377038107160028345198e0714857c77b13d5)))) (q (q (ReplayFast.packedGroup 6 0x1e2417a879ca32f18b439c4aa7954e138a8cac40907dd464e1fa8446907f0d4c1aa823b107d095e0df81bd04ae059a4caca3712f20cfc4ca519187d20ee420f4a4d80a627dc5264f3792762524722c52d14a126264b78965131225aa128c3e7083905f60be8251037d12c61f584b1083d1b9e1f48f3684eb2bcc09f86e70b9a2a945568e4504ea0bfc39687a11cbe1fba8c7c6210be913e604c82af149e0a3c14685f101e613e28c6c2b91831462614680e50109089e8c585f500da089c8c4871aa31717d45ef87252313104464d5187869e09bc83d518591b22d4c45f518392062d4c46a44538ee239521d9c453076545a68b48938a3031d0c477517f82be17da8bec6231bc545ee1238ae2a2f319ac8bc8c169c4319ec33e87a09bb71a147104b2b9bb62caa8bcc1570bed45de3168ae0a2eb1a9438f51738c3a184a512cdad144a39aa0c6c12f031945c60188ab883fb07f40ee516f848a19cc37a4f2f82fe3cba8b6c67304861bd28b5d16511fd45a649483ab12b9459e4838879121d4596479887911f53cae268815b00a5297652e8f2aa2c70b8c4c550b58c3e26627accf59216903ae1be8383060a3bcc10680eb065545863278936a2bf24dc48d8be912654576566892ea2b722f433f88b8a2b3257c52189669dd318ec774515792da25c46008966a2ab188487149a182ae17f2227c8691342113a229c45908a6165a8a9c96d0b9a257a8a8c3e90739453e01a841ea29b23444698bc111ad0a4e471829311b5452e4798e9911f545264b188cf11fa416c4ab4cd182be33428a3ce99129545163c58db2a2871cac169514182d2281a89fc037037544f60aa85f6a2770fd45b985f519be439a89cc971117a2bdc48c51378bda00a289ac96b12ba19d44b951338736184a853c17f1e15400e85389b5200544c62808a1ea25f423447e512d8a02190c39b49c38c6e270a895c3ef133144a64ce8c9f02c201441e451278eda1cda892c8f11202229c47f8f291209448e1fa839b1331105606e841500513c16782885ca2431ce42d3873ca23f19ac2fa8fcea23b24644958ad512a9446e4848ad5123544664318352a22f0fb430951158ef22732889c1870c2d4446537800ca21f0af42828be6a21b19ac666510b9f3a13ea884c493092e184a20ac46f0829441e3ab867f1f95441611382230c2908a6114822d0c2941ae835895ea207256c45c8ed1124d40a68148936a1ef2bcc87b5101924e1aec4924be3809e2f8a02ec99900ba265430a50ff84661ba287ec02d005e1862733c3eb1ccd25f61f6897ca1f71dbc4fa50f99fea23ba87bccf512493c7630c861304621ba2038cf1d00e140a635d8934933318644da861285d318b41f7899905d128be28289c487eb1244246861287e3185424a861885d30fbc0168618842340a449141c5856a28ba06ec265038a1d2c17480dd04221dec15c83f507e143d62e9865ea1e710ec239432d99be0cb25c1cb8312b12ef631f8037177943c649d895f1256235c76888bca19f35347be87fb219e3b4467d50ef8416059a875c015193d15c686787fb160e15ba0e2c2650e960ba40e280dd0b12162c1088571038a15d487588de8423084446040e981d20e12876c8e911d621e446e498d931a255a875c4cd20e543a601b81c0a1cf438c2fa846500a5168e2d18910a1cb2fa446e50e38bf6082c2fa4bed919e235c5f688cca1c320d444987aaa1bf20b444587aa88e311c435950dd857a1de431f8738a1b7094c0bd81bea1ab150486a50d98e4a1c6c113825ea1af19d44684f4f8eae1d547e886751e9d435628e8ec5121e1d4c53d851d0cea2332869c4230842119c26350cd8de612a447150b591f224bc4868b89119542c631c82bb0f5142b68238912a157252c4a8891f10f2253a854c9b300ba27f2853c0471e15427e15a8df2814303c40505087856a2eb2835c96d11ae25c457488bca09b244455f8912a08f253c4b48ad5124928be1a08a2ea087258c45a90318cda2bda807c8e511d219b44755003844e06fa196c20d06593e86016829a9f13172c4484f71866e27f27a9c54115993b8e4e688e89bd70acc51c4dab868627f269dc6a31499337e027804d0d65332e026815f09a132e631c90a6987b17f401485f68f3722144d3879a90a30bdc4284beb856a23aa4d6ca83135a2a4a3cdc2691879006e00d879b076128f63188d3c935b14fc61e46479d02238a307c57d099a13ec1f18cb91ca225ea2d6c543021304242cc45a98d061282132c74b04c90fd628186370e7d0fc60e2858b0b1215c41f888e70e8641521f8c1c50b1616242b888e7038a162c2c4857107e20fd22b8c2b90ef634744e582970b5215c430743f1838a16241f88575160e23721fac2b90ef6433c12a88df1a3a272c2d4838281bb07142ba80dd11fa230447a83f5160e23cc46c82af03e50fd60e288f50b1215d43a188fd120a3dd486983f18c7a0fc206ec21101ba1d0c2d6891112ce0fd43a390a88b5b07142ba864707ea16b415781f3135a0abc0f9872720d5191e0e2857507ea16b415781f30c8e26b658389271256241c1738bc10ffb1d1c4924647926e28f448d45ad87ea1d1c46d90ab11dd0fd60e285890eee18c482383f18eee140c260873f1cd23a2a0f9c50310a5037606e891103e6255c7578675045f1d1c4b040dd84221d0c1f880dd0e52) (q (ReplayFast.packedGroup 6 0x36dc3128aab005a0c2c06189c103fe164436e86df0dae191400a800f10b2217404384e90e961f0c4728acb154a3d12322c85910be43f463b8185233e23bc592828a8b23217c42c85910c2a184c38687d507de0a2c035828f0e962c0427485288b2300543098615072e0fb4426859110be3f74274874b0c8a14a2426c06903121f0c2748fdc83ff216431281ff22660fd474841ff81861894555830b13821b5c35b88591b2e109c7ee80870e96265a016c30b018618944e0852b1d2e0abc5558a6b10b22c0c42f8f0500d607fc3a587470f86109c01686b7132e2dcc426402d8c2a184c0c2839b0059265e7a28acb132e3ff2565c8bd12aa2464565892a8f873c5c4fe41ff9d2e0abc0618a6b1606217c7828625155627f414d8343030a00b442e80990e9a32f436b8a6d073619a43e1884503fe0a2a782ce97055e030c5358b0310be1894854829b0dba061488b802c96072b9474b4a6b86163a5c1578aab23361d2c31289c116061894185852b1d2e0abc555919b0e9627046808ef5018614a43a3829b030a3c14009919300a229aa74bc81f05762aac18580c30c4a270447188db11de14c4470874b11b23abc3a39178903f18944e0830b0a562f1c40f88ef11c6236c29888a511c236d43a588d8945b005463b481f818618944e08aab145a1dac28083cb063e0a143b28cdb21b2119c27b43cb8ed61da435487990d4e026427b881f002a0f2a256c0410fda12b2742c3ab11b92f1e5e3874b0e8a0c2c8cd86251382308485e8d5e978f0c2c31289c1178e1d0c704c8e311b6308446f8dab821a23842968598978f18944e0830b178d357e18588e2978f2f1c46c430b818618944e0877720a62b8439b87390a0613fc1858013002a3a146af87430e8236ac46f866b1bfa38241e98de38b06323a6afc6250eee414c570830b002a27046af86d70c2a0624882871d0cd61d246f14d5f8c4a1ddc82980c31abe030c3bb862520a61cdc28184ff11be239446e917914f13a1618586250eee414c57080150e721cdc27f850301862704141828702c63f8c105871d0e4a1b5c2d88769236e1d2c4778ba911be239446e8e9711c1357e4728c4f8b9a23a2222c8db1d0a23ba185c6250eee1cdc2818ae1138211141858c4f0c4a1ddc8298ae113821cdc2818e09088b0fbc77f806d08890c2e312877715c2414c7048625197a1ddc39c873709fe2b8482980c3138200446af8dab06161d2c8dbd1791bc546ce47d8905155a23fa8bccc1711dd0c2e06186250eee1cdc27f89c115c21ce40088dab20a6140c3a6830b010e46cc8bc88dea36b24fc4a48675128545e626684e322f23c8a8d9cdfd1f3a237c885ce3709c63c8e49583ab12bd37f649f892d128626d448e430b85220dbc1858df09b5736ac148831f19b637c625f90d89b570a1404e80f10ed1357e31287770e6e13fc2819053018619ac46f88e511d223744dac5cd14f1182e3aa88ee86d3160c47040c38c4a030c00a8157199a0da48b986ff0e6e182c28184ff1339182e1b491730c4a030c85982af02ae333437f87370d421a8c33585fb197227044da860b11de2fbe57888de8c1713ac148836f05be1d546d5436987a6182c3bb83688c17189406181570bf632e4537801513821cdc2048eff07de111636e8f1286d3030c0ab8ccd0d4219ac31290b3055e0a8426889c10e660da4222809909e5111647184450e9630848854445888a236c6af88ee818718940618013236e1ddc5f78dfd149e182c6f885048c1746dc3bb80c30dfe182a6fecdfd236e18943b583d317de27048da874b23663c8c47751b3a36e1ddc4714f2391be15047914dfd8c4a45cc8d98dfc975313345d44befa36e030c3128ccb11020efc02985f517de026439991bb89ee010c14651b989a623828dbc0c30c4a2b848298dfd072e17d4350866b07a627046f1874b236b2f144705189923214dc4844de391b623bc75788d88187189465c80c320a61cdc6fe91890a02140c6f151899dfe0fbc533818907e1378e31290fd1972030c8298dfd0e6e332c2828d3b00a60fac2068a671bc6002a533d10514cd37f66fe91729b5722f448c85211209111647a8af11209030e31290fd088a378c222806900d61dac31290fd1972332c35880530bea0f0c23183ef197a18640c48dab01861d32222c62521fa32e466589c1209e462422286b100a617d41e18fd9173646c6036825ea31318541f886df0015413e8b986dd2169111631290fd0126013c3b58cb90c22413c157818900da08a404280bd017e11143a686930cd1413e04991889e47236c47789fb11b10c3618682dc9bc702dc791460b8dae18942fa904f0dbe378c1cb86190312182c52749b5a2e61b743128619136a32f48d888e3055e414c0c28aab0dfe17d4827860b073e25544fe8e65125e2bbc2958f17151539962758e648c17182c1dc85048187030c4fe80851e2e024c2368052a3672e0437f8de2a3631cdc3bb91af949e238a8d6c8c516a623ca83acb5320ea1d528d5c8e30af223828d4c8e3117e469e46d8c5f11b1416682c8052a34b13fc89351a382be014a8d0c76b044e331c3b48739040606b41b8825ea33f00548cec12f18ed3f5e2fa872f0ed107b63508b3a83231de451141098a66042208fc9ab0dea047c0f681911fad39867308938a3372a2c4a489550a5a24ea8cccd950502) (ReplayFast.packedGroup 6 0x140c3c246c38d863a9c37941ab80d606aa3f3c247032d10ce035806d069107962e583a5075a00842678a3b0d82291439681270a26373c23f87910f961f9c219866d20e2266c53b81e4823f432c341811e99ff18b467f84ff104533fe316863909fe03745d4863f05760a6c0d3828f010e1d0481990bf1fc23f0c67f9078a17f160c819891d12823a6449f50798c5a18fc493892311ba28a451d5059924e24ac49082491245400e4938b7912b53ff62678a809fbb2a0446440478952011a7d9c4ff1e0a13cc6938095812a018a7d6c92f125a45847444fa9855e42cc85f4fa19f1e046a7bec77d1f653c5e3a38e7d0cd132962ea8ca49e270d847864f0b9e1601a48014ee9878a3ba220dc3e9076e106a784c973122e27ec4814f059d7a3c22772c5f70bea057c1e380529d8302642b184f29d2f082c0b14e918c463b22734c971128a38dc49b433b8676002a724c61507e21ba26e1c8e10a5a238a6cfc76f13d5354e35d896e80cb272c787406380c60192033c2b718323bcc82c406580ce01940054cfb8a1213c234bc6d700a21a5c38f84610e9233ec3344d4d860a0cec1c04cfb908a3522631c17f0c5235220c6c63f1d0200dc0c681be98a71b7c36e800a981717142e184c10a0d2e261f58c0a96ef2ddc46f88db17122362621c94512a225c42bb810d0a6216620fdc1fb04c1299e27784f30782278e04c8052938f13f4696465b8cb637424dcc6a1010126b609781889093299c78946558a621c9c3a986550a25210e312862d021d20ae31d8a489047237406e88e116c6239a3ebc76d11ce1f5c3a188e1104618f441388df09fe15846e6873b050a0f2a413c8dd0ff6239a411c7370a0613fc7ce8fa90fa51f5e3b687d70c621a8466585f70e722e2c14187688ff7160c58347d791ce23ac3eb874111d2384487247d791ce23ac360863711ba28342e98c528fa7160c27d440195fe26e4200444591b6111484483528f930ae43e0c77b0e7d1ef631b8855078a270c73484250b6e355a383c8b70baf0ad4474459f98f2236a2b7c26f05c209e422a90a5213911be4858d9f115d11566a9893087531db438385b10e6d0d2e15c89dc85d311bc27741ab80da0d2a044c2af051901fe4b1894d15aa248a038c8e910f22392037c67f1769011e086859e805f24843368924805719f417e8754802f19ec3a9400f8c461862005c00b08a9003612e8641174d002e017802b00fe0034005800f00e2011c0378d4d10860a8c00b82471ab61f2414f832f1c5e370a037ce49056a3b02017ce9119f500ae017802b104e3a5c772402f8056209c006800f001600bc27f8503011201bc85a862d1d22433a044c00f001a002c87e806f801a003c005802b104e13fc42484cd0a061fec2b780dd1036310a015c2e90ff60034005800f00e2005c037856f0d82002c006800f05d21fec037802b0add01be31590fc80570ba43fd85950bfe01bc038800d001e002c017802b0e4e133426988490f82140486986370fae208c0d590c680df200c2ff82e90ff60034005800f00e2005c3de806f008e0ea442189b319f6175c3eb8cc91b2a432c61a87c913ca0a7c14d87891a9a0cdc150879d028a01fc04491988baf011c4d98cfb0b2a01c4006800f001600bc015863721a6140442480dd184a310a1d4c7fb0b2a01c4006800f001600bc015806f008e172c2eb8f7d0c6e434c2808849135a210c4d98cfa85d30034005800f00e2005c1748a6b0add0ba6006800b001e0fdc1d482e90fa50ea6018800d0016003c0388017005e42d43eb84a90f7a01bc2be882b1aa2333c1d490770df6035c631407180e2392241bc63f13c515c6280819080e3003c006800b00e20acc7d04071808e26cc67d800d001e002c01787bd005601bc03f80710ae21ddc6f284ff1d021fec39b8d4d0c621f5c0a288370e8a36244e34837808e0d2414f457180fe209c086800b001a003c02389b319f60a942b88837053e1d141a44571853e0cbc78f4071801a003c0058047136633ec01785710c4a01c22b8c00d001e002c42480dd1886160c54180dd18860034007800b109200bc015852d104e15c46f2c5031bc93b06007800d00163e8274bc2b31c913a468548e489bcb18f46f24bf789762fda674c4d519d1365e6cb873a9d17354483c4db7857607fa6cbc73d0c7e1e120c6c18d0381357e04584e0978f07fc1578bc69607316c580cec10c310466745806b183a16fc2e380ed02312b2e15a8be68b571dec28185aa94d71b0452dca0d0afa1c9c53f4997a26e414242fc85f0afa217c0ff82af005a18944e090bc90bf07fc1578d5e909b0b948b141ff95560c2c0ff8625138200b4426857d1f5a2552426c1ff06161f563a58c208b2315e44a441ff95561894016830b138216440ff890d13f623e418580c3129600b4552884c83ff18944e0802d03fe1f5435a89088fab00b4587470d830a0a6a2c8c955161e24620ffc30b03fe238c2be8625138200b485e81ff95ca36dc3128aab005a0c2c06189c103fe30842c8870d121a255449e89fb0faa23e2426c749129d1f56269885f09f60f4c4fe8ad906863e8442e912309d60e72386c6251382030c185802d155621640ff859118421c3443b8919121e22a4483890b0062128c2cc8109157202a414d880514b51c36185802d03fe19166108b0e8b23238c61090bc83ff))) (q (q (ReplayFast.packedGroup 6 0x30d4479431b8fa61d1447a80e9075224c406f88c70c4a24cc24e85cb186903a63eb852105661dac4e4874301be18fc1d483cb063203a43b48ac50636135475b45218e8a12743a180df0c4a15bc29088f7103623f2290c56f0fa612743a180df0c4a1484496881b126514862b7874301be18fc1d48521103e24fc457890b10ae232240fc56f0a42037c312863f0752423424e881b0add14863b587d7093a1d0c06f86250c7e0abc51584ff1366308473d812f158a0b7c53f88b5122214844a6456f8fae037c31e86250c7e0ea4491856f0e8226cc7c589248faf037c31288e7103e12743a180df0c7a189446e87d7235629fa1e5c76b01be18f41d482b90632297c1e58a26903f1d1406f862511ce207c2e58365093a1cb22b4c4d90ad10c6e2da831a931b159418e47d381be18fc31e898d11561d0c48e862512460ea4490887b103a12743a288f30b961f4c39683e307c209ac3c88e510f59263626c898d16ee2e0c3a18c0311c12e0e26c898d16ee127406f8625180647345c14c0389b2037c312863f07520abc5b4874116ea224418f8eb697072e0c40d894c970714b45bc4b7787521d0c06f862515523f324c6c74301be18fc1d4898d127e22bc76888c8931b037c312849d0c7a18fc1d4858314fe263224ec743093a2ea2560c941099e24ca53ac93f099e24c226ac051009a15b47ae449d81be18f41d4876b143229d44e4849d1cf20c641e5449d8e861d1406f863d0c4a18fc1d484d309aa24fc48e88af104a232444188f71282051424e4a758ed628643a2874301be189431f8a75055e28ac3a084ff136605a473d904d025e2b1416f84d3115e23dc290893c94eb1d143a180df0c7e0ea4269893f115e232447b885712150f2e27483ca94331d0c8dc49f3915629fc45a481f875223922b7c921118a23cc4558857120d15a647288bf114a237c76888dc81bf0ea43b587430e8a1d0406f8e81170223941b288e911c212b62e68c4081bf1d0c3b5873701be13fc61085010e7212b415782b911c2238c26988db11ba043474688e7103e1662256c76b0e720ea425682b3117e23943a0876b0e7212b41598c4f0ed61cdc06f84ff0e7212b4159874506ca140415088a5028a17a42f3827d073e19ac04384f7172a15a412d8cc6895b1dac39b80df09fe14041d487410e8a1d0c610856f095a28622b7c0ab09a623da256c0ab1a2a23044788ac111f223cc08685e919ee13ea06fd1cf0ed61d1406f89f31d022ddc45f40df8752472c8e7876b0e72037c1a782b31806239445f88a51da2237a06fc3a90e8a1dac39c82a12396473c02480df118a246c852890681bf0ea43a2876b0e720a848e591cf0092037c466890f04ce15ba06fd1cf238e1dac39c82a1239e0ea48e587450092462c06f8857118d037e1d487450ed61ce4150873723961d0c5d491cf0092462c0188741170614143778ed1075621ac40688c9095a02c4172808b0a72041c06f44ad8b9a16543968a750cee19e42564049918223d447d88a7009223ca8e7d1cb0ed61cdc2828739055e473618587d6a3971dac39c8743048230848e582af0572237c6d5c8db1b56238a8e5c76b04821d143a191cb048227cc74091a8a39702ac46088f511f2309447b51c980d601a43764d159a2a173400188fe94eb17348e48a7514f2231a8e4c8a704ce228a8e3c8ad1bae228a8c5c8c31da224227a4c90b066223da7a3c8b71f0622aa042c08500c5345668a88cc94eb099c76888f48b6322fc47288a514ea237a208c58312810ea6318876b0e6e10441d486310d4217dc2fa839f0ed61d0c39c81ad044e0acc1b887690a56139c5d484df11bd10461d486310d4217dc10185f50ed613fc5c587691e8e1ce40d6837102c2436400a8f4887531a84318876b0e4a1c741d48233046217dc09b87451e8e1ce439b82a1231616c43b482df053e0d9413c88be87531a843b5863117be1c7439287410bea3d1c39b86ed0822462c27f85b10751089e8c582270bed47164628879118d34ee3198d3aa38734ac14d51c18e3e0ddc38d4cb3916e19d4459431b97160c6c6594349971e0d242e0806b0989352e2b08d4a96032c0430951bf878600da8dec33116a912862508596a36f0c648d0c7750ed1371623b8dc4a2fb45dc01b85050ef6381615d815d22fa0704103815d1c0936ee00a8dbaa3330434483517f877a014a7b1c61f0c6e3d8a8b1c63915c144de15c8eea8e1f414c47546df961e2452074c3190f321c3c074828c87531b7c3b586310e721cdc35085f50bee1d143b48b9123420f241d483970346003a36fc76b0dbe28ba113c2272253080c12f4f4793721a8454c876b0c621cdc6658cf92316089c12f4cf98ee22e2c86c8769097e336a555cb8b02be17f467c82908127024c03146ad8d5a45fa203c4071e8d1b7e31286a10bee1dac4e689c121ba32b405286df135a3a9a1d4c6250d4217dc2fa876b014a0c2c55582bf1d4e06148948161072e082410191730ed20ea43925117855e1c2a87ec50321d72d8c48d50e58ede12ba869c3971605433e2828ac2898f46441f484c70916316a130c37f070a089413050c78c6e293285fc7f30cd12e665cc829ea0f313fc4d84fe18a023a3a7e1c73d0e7618f43c24091812202b2753c3f10c3231dc7ec90ea8db71b6436d800a94ef03e414f462f8c5e0ad439c873d148b) (ReplayFast.packedGroup 6 0x158c27f8c69822e31a280bd01712e2259c752892b153a255280bc8eb11c623743a9853114d625027e6c6930cd623ac47388db0d823f2e57b88a49f87242c26789089f77255408689189f532a7457b89069887310c48a4f3191922d4c47b4f0b8c6e3f82778c5631f6534560ab81349a0f22f44568dbf115d13e63a48c131a0e46346838c130d361a4c68a82af09f217bc27f87850e7134563358d150f0a458c4e18ee711d61b0486688dc9dcf258c47e88b512222534737c2472379345627f8ec09a0f1a6c3a3869d0d2619ac65c8d150bde39bc39c8d070ef63ea463dcc7b11dd341e65c8d150e721e140f98d071dab259c4a48b631255341e65c8fa91a0d37ee4a288af121628d448e4d1585720abc4778d078ea633dc46f8537128a22bc4858d058d822bda67bcf41126531ee8cd8ba914aa237a576c38515da0dfa627c3f11e1530263608f6d125631ec5064ba391e629ac47c4b6d847a1bd205fc0bf00c52d668598b5181260a3258dc74512012c4e13e84e3134e34a2576c2251e0125f617b827880bb040402e4977826e363a3e1c5011f851b0e2ff80dd0d86140410846c3831e1b0c36587068d8705f431f873c8993341c4a6444f813a13fc003817c871b05f404d86cb071a25343bb8e8111cd0e3604d86cb0d6e05f404e8595031a0e34488418d8c7e0af400c877904ba14040c6806d15d90e3604d87431f7a3de4365809b0cea3abc3a588fc8423026c10887431ef23ef45ba86cb0da61b54227838d1a09113e04d821107ba1b2c5ba8b5911d10e365e68d9b157643821bbc67516ea283443d88c51746366c1c68af283772584506892482fb026c04e87430d5e05f432180290e8641447c88fcf16ea40cc82c8a0d153a258a0bec74301360ddc3a1809d0136113c7c881bb02fa1cf428090590992256c5358956899340cc74c874b229105f63a18f911f9e2dd40be41bb8e86026c0dd905320ad06ee0dd8ee70e86027422786af01361e144ed913120ae2b140ac828d00ce3b54275809700c610ec87987c3181228e480f444f813a13fc39e41bb813a06ec27f87430d5e4144014809b0e7a0dde15a905683770b7c3a18fcf0eaa06ea131c73d04af0af43c241bb8e86026c7c88fcf16ea02740bec95f0e861364285897112ce3ef44b68aa30d86455c37984a9089d026e04e87430c5a25dc28084ff006e026c6db8ae105762db47e786af0f0a05f40d681bb038204dc0ac8ed504ae0a2427b839f11de098c2f58b1284af2d440ac8063051a093e76a809909d6014c4be84c921e506ee1bb8e4903420a2a0d6c9e106da3c3a04dc09d12ee140401b862d01360af40d6817f0c5a02744bb8501006e026c15e90dd0376070409b87431f9e093c280826304ae23aa131c92115e6249212bc4ff11d21aec5798a9d1295093e7e7895f22a6179a0ddc09d12ee026c3a190dd1f9e08dc0dd896d20e225c20ddc7431f9e13fc28081bb11a634444628a9d119506ee27f84d90376253c414888704ea252a0ddc7431f9e140447488dd195e23aa0d6ca2d04ad026e04e89770a0200dc27f862d0e86313c51685a719ee1ccc04d81ad006e06ec11b874b19c611120d6c1ad02cf43bc0b38051198d026e5168037049e06ec0b3804d11de31dc30c8013072e026c27b852b1635093e127910504c5093e1278e4899ef18b48cb81bf0f09169e31682b50b4d313e0bf8c4e99c722fc15288da837f06fc0de8a2d04b2059a627c74311de45e445f8c0392fe236a4bbce13056a39b43a188ef0e9645e48c2440f8eae14745528fca813b103c86e809c8b4f363c60189e0813b027406e862d0e961d0c2d3803712ee0ad40bf8d8f13c228b4601c20302cd25de45f88ef182e41d22d3c743013a103c06e874b0b4e18be2818e348b4f3eec6fd440f813a03743a58743081e25dc3178fcf0b4e23ba4bbc40f0e863f3c04e80dd0e9625dc6278c031f6223d2627c90f1d5e23ea601d1ad075617942e68a5b95ca23a24bbcfcf12be454c49d8f230bc9212e3bd89f4881f212c3bd809d01ba1d2c3a18ae5081e23ba425c9f501b9169e7d888d8881f43e47e790671de20bb457888ca813b03743168db71cda0aec60185a7013a442478e8505081e0fa45b68062813b300c04e874301ba36dc15d8cf70a52212c671409d81ba36dc3168a5b189e013c04e897700c533de07180dd057636dc3a18ce39dea0a3416f90f88b4f0aec06e8e6d0c5a2b846db874b0e86169c28185b30ef600dc5b68063189e34042944c4f8876296a601c2bb01ba39b43168ae11b6e1d2c3a180131806169c28185b30ef6340429483f507de3c72601c0dd14661d0c477908311d22a944724b838a0600da4c2c38506fa03e44c24b778c3e1ab252fc2b51c2525de15d897694b7296c899919294b71244374901700d2448a191c0ef04120a24191481f92c224948198a5a8faf1c1c8cb47d38c723cc23b5ca8b14f51a664588ed11295168e47a88f3114e3b4447d456f8b462462290c8c311a62bd446644d58d0e37fa24ec49d054e338a24ec8c30552228a1d4c3a9129d0f2e46991c511990ea649a8943184a234218dc8f711ea309446040e99232242434c890c81bf0ea406f8625093a03a43a2874116ea0c6c47e8c35119d0c6e3a187d70ed614844e4831b09fe308406f86250e8a1d041d48b7501d2127431e8a7f118a)) (q (ReplayFast.packedGroup 6 0xe7c66088c0998723cc47c853111ee3dec6614f1f98fe23c42f188f5018a0af431689f510b200dc46c8a7302fe0db61b6829698ff178c47a8c7f11e6374c87c88a69ba723e4086834f0dde063c01a857d11b2374c72bc49b0b39374e0628859055e140431587370f0a10941e287411eb53706097816098ff23e4254810d0afa1672388c10d0b39178e26c85e30b2a14b4293907e8bc7031447c85e30e2218ac2818dc08e23178c06288f911e61c443bd82b9166223ec63f89050e820c6447f85cd112131fe47c87110ef603142f182b916620c2c480853711ee1d1c8b54711818a23e42f1830b09b21c44736862d22ee1db48be89050a6e23dc5d1c74702f91c4638888f292ef187c44ec2a90062100463f8a348e2323c406288f90bc60c2c48088a7048e00c415488d912ee26ca0a1c247113a17ac36481430f55178e26c80c51182178c30f862d0c56168a2f1c8f90bc623c43bd906c8bc71c4426c85e3120a1db439c90f30093037c48088c1054a23cc06288a7009200c41238ea712ef05a40ce45e3806e236446080c50af625dc2f14711818a1c444788b198ef60292388c503224e241446c909f0af7230454985e3073e04dc2fd9014818b03142bd88f501ba23dc3888637163214dc29689051c2223e258cc57b01ba23dc58c88f1174623e4528c10d14a12e8e06287110c6e140c5d18dc1949e23625d1c57b1c1a23d258cc0c50e2237042bd88f511f2037461086b493631ddc12048fd9a8a2362388c8fd11e60f742bd88f501ba378c47b457b818a23f446c857b00120acc6a288f910aa448c480457b818a1c441b4857b0c6e29222bdc0c50af613fc2d4890111e223f458c88a70e220da44798a31187a26c2518c137146926c65b188f68e2323f4062857b09fe16a448087110d821db458c91248e2315ec06284ff0e6e265c47b89c311e62d8c47e45a98c6226c22bdc8d9018a1c442bd82af0b5218c45188a4e8af715ec2d4c9010e222e8c47e457b91821c4447988f901be2414478810d102a21cc2be85990a8e15142bd85a88e232c64062850113860f1431b8035084a10842438b8f0e22292269fc4250842121c5c7d0d114912c6646c80c515960ad47778a3189fe23e447e88f307ba281c47f87471da623da503ca310c1116a6152897f1e3e3aec72b40c591b223ec2d488fd20ca172c40a8873018a43742b888a711e600c41ee8d8315720a066238a06818b16a406f890511fa419447d85cb102a21cc47880c509fe140447c88f3006e15f41ee8d83173e281c0b48c471366229c460863f056a34fa062c5a901be45243bb91390b5223f483291490eee23e406f80c511ee134c7ba82af0f863a3447940c58b5241948a4877701be241414082af149e03147f98b8f05310a0647888fb031e230480a901b0546374c58c8280a293037c478890511f620544398a2b1d021cdc46090150c7a36244795139914e44ce15a8d969eeb241447c853120f516a647e8f75120a149c47e8f75120a16a447c90650eda13fc39d8741120243cc89945a991fa3dd448289010d8223ec83285a90ede1d0447f866d153a23cc28089c911b116a62bc88fd12021b0483288fb11e216a487c914aa0cb23d406e88f720ca23e4296857922722c3c478513981ba23dc83288f911ea14b446c88fd099e23ec1599139131e23ca89cc8fb03ca24043bc863d0e7107962bc852d099e079426f506591b2037447b88fd227241948a488f4a273236406e88fd11ee23d489c91498ff623ca89cc5032272037c3bb8905145614dc83d51398a0624047ba8905213e148c813c741204d44ce81382af11b1448e2ca8ba28a4f1d0c47b44c58c6e3842244c4c500d6122429350f99dde236226ec13f09ba3652879c2b511b143be2ee9164a19b381c2f250198d06050c67a45a992021b044538247069e205472890190df604242d4499f8166145234ac25d0982190400687250d2a1a843548799133e3df408b849719ba0e04119800aa14b2904350831d199a1da40ad8b8a9ab32a3c3a946bf8c46265475944dd8e4e1cac26e46bd98263b92330c6610cc61afc35e8d58a11b0ee48a8506f822a171241fc0b701091f4e3378bb488a725542548970823f0aa441f403f807e047a06cca7f119d031e12480d8818300543e940978ac2114a031c09700c502f605e8062816f02dc031409f8182018a041c08300c5004e00980c68023004404f4f318022031a411c8af0a6e22b227cd18912150da634f882309f21d1c34d866b20de13fc56587491daa3cc42698368a0df1a7c41187470d361a4c335906f1da9420e4b1894520eb2d8c493506fa0de2ed480f4b3f8aee12a459f859d0a623eea837c93d20cf25345b1891ea03f25144a08a6b12390da61b49072904718e47f0469f8d3e1a4c34d866b1046259c752913890471d2434f84f90cd6208a80bc8c9021e23da411d01b0ea91a7e34988230d3e13e40048f0b0e9202ac8378ba30a491a7e34d84f90d261a7c3a48f928d3f208c3a384f90d3e304c34e86930cd6405c49b89331efe24b445686c115ee2ed4484892f05661dec08b830504c1405e335874709f236fc3a48f309bef1dec6fb4fcd8e8e3082411d017104618dc80b87470d363f342818c7a9f9b3f3427c86370e6e1dec3a48fc8a02f3c2c349869d18263f3480f87470d3619ac80b501f8ef6) (ReplayFast.packedGroup 6 0x38d601a8de487671d3c89a40fb97e223d431380fb0766314c889800a8767361c01a874f1c6a230478f913517e237941d98cc311f53c7e5f8874f06860a643a591b5226a379415988fb20263b0e2988a7a9c6b2fc43a78c172269387e04f82dc81f70f4c47a874f01f644d447d8bf10e9e305c4608cc3009223f4706cbc31ba71d2c8da49a3902e23e207dcd87006a2fc4335874f0982268c89a8a570a061ddc4f6800b1bda03ec79d83ce93472fc46c380350e9e44d426085030eee27b46f689a30b7d361e3a78ef5056a44d26acc2b102fe00dc79c4d258e3a2f7c3764d1b92ae19d44b04cc39d862fc486e8c5f2025305e15781fe97fb2fc43129115182d2dde5f88bfd0c4a2dda5feccc30e9e2ff48bc4cc38e9e313e004917897fb23e43a780dd236a255c5f882b3004e1fec47a4b8f81ba2f1c3a5809d170f02ac0244a2f8efa314c6928a2e96ef2fc43be881516ee029447a4b7791f22fc418588c10e9e0fdc5de8a8f07662d466f59178951f346c6594a2f98a6002c12a871c88d311a426148fb91f6252a4e5c8ff12b21a2c87048ff8cfa19d486f48fd8afa3d4447dc675129d23e649a8675126123d64928675124123ce3bc844c91e30cf419f800a914f229c65982a9202645e44538cb3054e230489a82a11f9e19ac1afc35f13f9230686b88cc86bf0cf419f800b0ef211341af9004914f45e41508fcf0cd622f415382a911ae246489a81ff0ef228ac45389cb06bf230475b8ac51c3e3e945b4835f096a13a42758fb508e523060ff8f72914f45e445e9135054e2ff23e0c77d1de60dfc1be811704b6014a2bdc2ab1471149e46f8dbf11c1131e29d87528713188c0f0431b8092240a0a1c66b0ed1031617b8e38809301244828143098e0ecc6ac4049818a01241c4831b0a4d0e263b680a4863723e42bd838911b2142c157831a8af723e428580c5009218ac72788f11842050c58744c7809223641d9838911ea050c062857b0f821db42638e0c8f830124062862b0f8115ee4828049018a18ac1c488f50af607a447c457b920a012446c80c50c56050c2818a4f1a3a41ea024c8f3076624040a180491b0e23e2024c8f311b20ecc4808143018a01243bd876d11e224145a688fb0c3e2b9444e88a680930e2447a88d907662404062857b120a1d0447f90ef11f6187c84389cd20a60124478457b871223d446c83b31202050c0628b4d11f6187c84389cd20a615ec47847c191b20e2447a814320a63832263c61f16ee0abc76490c7216600d40278321098e2d423acc2b30f810ece062862507661d6447847618ef228ba1d9c0df120a050c062834f10be41ea1c4c143071223041d988f10ec2037c47e49ed89fe38d23b0c3b311e203143b0861f151e23e48d289ec951f24045478035018a1d841d988f10286165447b804711e52a3e06287610c3e0ecc54780df11b23bbc0bf8f2f056a00dc62747618ec2236415a8761018a3bd446c4761871240544538761151f0ecc47889ed871223040a188fda30e24123b0c3b311e2031406f8901146a23cc3158501224e374a1d9c389118203141d980df0ede1d0448089f511fe229c3b08ae911f51d8606283b30ede187c83643b3828603141d9861f0ec2240440a88f913da0af442c88fc93db1d8448080c50766187c40a88f9028600d447b88fd9b0e23ca47bc61f0a020f14210842507d62e3a40ac4ff13d91d8647e83b3818a0ecc48086250eb3445446c43b38dde0eca2f1c5f71dca057c0ab8ef087130e2446c43b38286356448243898286031415781ff07120ecc2758a2b1586178c56282df0ec2241454787588bc703141578389076613ac42c81ff1cda229c1cf8901026e178c062885911e624040048a3511e1178e4798d8111f10ece06282af10b200dc1c481ff051a0a3c10483b309fe178c31691771e1e27840d68b868bc723cc48088f909520e7c66788a687670abc147828d041239b45618add02c50e2606282af10b223cc1c484ff11f2031415781ff1202050c6c34389818a0abc5618a2b09de1d7c482814303fe35620a1c3890bc623d427f88d9076628ac3b68905018a293c30f88fb1c6a240433f862b11e6297c453800911e214ac40a887309de0e7c55188ff0e8e23dc269853d0a76385c0a14c7f9fee17aa1d9c0c50bc623d41c484ff11b2297c45383b3018a178c47a838909fe236452f8e3512021db44e290268767178c47a838911b2002448280c509fe38d446088f11202260447d80c50c3e178c47a838911b2002447884ff1c6a24042958d57113a23ca1c4c8d90bc623d41c48901018a189488a88f111f200b4460852b15ca229c1d984f709de021c2808c7f11e50ece0628389120218942f188f5222a14ac01688f901be241429888f715ca1d1c1d98d571d4e061466183bf09d63c7c05f80849e3f0efc1e38d570c4a2b9488a86b109a2014c11382030e662e6c8278fc70531330e06285e311ea0e244808625222a23c429588f91aae00b457288f31182229c279808718ff043453243b3920a406c8d9438991f20e242a385330a4e24121c4c5e311ea031463f88f1198624143b78c510bc6330c48288f90e8623dc2bc874111fe3c7c453881510e623cc2548031199e100c1c48caf0cda19cc1d94cc39e3e31fc4788cc3114e1bbc2f188f50a56031428088591aae13bc15c88fb151e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e48564d1ba06618b430f862b2052440c35d88b719e23b444924bb18a5a400a404c299181e0cfc7d0472f8e5e1aec69f88090e9624025d7c0f715e6234c09b8bb090131cbc35d90330c5a187c67890391f9e0b1c2928eaf10122452397d0330c3e34fc357896912da1b24363872f129e0844814874b0092224c41a87358f162892397c9691a7e1b1c36490330c3e25b43168d1b124a224c41a86af00523f3c2ca88470ea614ac5d784ef0afa1cd4397904719de1d5416f859d1b6204140f182609a7f40cc30f8fcf0c5a35946c2896d116e25a44ac89431c1a23440a282a70d921b1c6ec82ff05fa34fc5a64e0d92d2250c5da894f1c1613fc8148dd38a6e2d326c2cdd32071035e2bb80d71b09374e6b290330c3e3f3c3168d1b19e21aec49388b9128a38346e94e29801223aa706c0f717f6234c1d58e0b09fe24da6e9cfcf176a340a6c3c4ff1c153596819861f1aca40e467790330c3e33c46b28fcf1b0e251436886cf112e20e43a980230a7a14ec3d54d87a066187c35d8d6599e23f3c4b4896d1286244c36386c90ea6008c29e8d3f8a76438268ec90b0a62246268dc62b2065330e2e685e701ee04dc5628d10996f13fc108873c99670abc75a4c898c3e17d2627c087183b0b7c044488d8d762232607c31915da0a2a5f8c2a304760ccc7174bb992b6288c5dc8970944713fc68e89150eda1cec3a282b5144601225dcc969155a256a5a8c04917d6043a500c28f02be28041464b39878a18dc2808d3e95a308a45dc871e958f327c2fd85f5025e1bfc5a547318e621cce5ca831f158d1cc639889f701320c8472c47318e661cc427785fd05123f5c48b47318e6602641e38cdb00a61da40af86ad05161cc448b473389e613dc1e38cdb051a1da43998916958f2e540af8291172a057c2b589f709da17f2547c8a511ba38cc46d405f80a21aac02f4a8d928a30944694a579c72238251fca2b11d5288e42b88b89397045400549a39266246c7ca8a0c91fb457c49a48fb9d0a239247cc2a7117d060e75388f900da01a40c1912b216a0e5c64f48f999123a9a47ac53711c123068bb8dbb16011fe682988e88c0b023449645a38a4a01247c98c0f0cfe043c406886b01563ec468e80090a06231c46283ab219a2892207c62d146d0e8e08788c2837f305c15a817f037d0dde0c691150ae243743128b751f0a0ddc45a88b715a222aa1bbc18d222a18945ba81b506ee25842f38b170eaa04dc56388d086ef063488a8625001215c415983771d6a03dc467437785662ce4365891f1d6a0dda0c6c1b511ca23a4207818d09fe0064302418d8ef2063431289f513d6168c452418d91ce17341d188a50032063428086b715190e8e47387f9074623723fcc5011c520ae42d1c0f7117d103e47288e90b9a06d420785a3057e2294302885f11ce0e8c46e850111810e8e47185cd10de179455d87530746151c3fc4605806a1812460c5e51e421d4a302c9ed11ce1b2c43e8a1d07a6379446e45a3881e236c0da82bb114d103e47288e90b9a06d42d1863f0c0a1cf4280840e914f25fc45f46c38eee13fc39f4605836a23942d188db13da07fc04d88e3117e3b0c47045a3914a236c6f088bf1d6a23a2207c8dd11ce2b4447441bb8e9601220dac35f20261d3c89a8bf1036a23e42d1877711f604342078e570e9e44d45f881bb11ea06d447c85a30eee45e4777863d0a02293c0558049006a103c21183d31c19168e3a7913517e206ec47a8501144506d61af90130e9e44d407d84d901ba46d429b8bf10b0606d43bb8b0f11f506d61af90130e9e44d407d84d901ba06ec47a8bf10c7a19ac0da876b0b4506d631e84c10a061c9439f81b50231160624a86ec843b181410e860083771d3c0dd91348767013c25f846d1ba10846014905083771d3c8bc8a8f0e9e084447d81bb1da646d20ddc21111f606ec46082af151e0f7407d8b75147e281c4498959141a360c3618cb322e20a02108c1bb11822a3c1ee835f202603ec5ba83b317e21d3c3bb8e81145632cc45384ff006223e406e91b51a1e295c2c08d65139506ee4d18a8f07ba0fdc07d8b750e9e2d4433a8c1d11f606ec47e8211178646d260ec9a317e22dde3bb8e8093472a3c65989a31f0625625a8ca8f01f62dd47bc8a0c93470d7c8098a3f0cea05144498d88881f2fc43bb88fc86bf1d3c89a840f06be23044d184ff11f6330c5a8804893471d3c89a8bf10ef227248bc435f8e9e45e43a7913505722fc43bc866b1d020d7a207c40f16ee23d2207c74f226a268c5f887790c7a103a5bbc8f9189e295e5838a8e9347230452b89a311f5295e460874f226a2fc452b8ad38b562ef252bccb30e9e44d45bb88f901f62fc43bc866b006a3b4447a863d0982295c2818ad30e3630743764c4f8e9e44d407d8c4f01ba160c8da4c4f8e9e44d42be8c4f11f52ff63be825d1797130465b4b898a7a2f2a547c0fb1a35168e460840fa0a645e207dc74f01f645e21d9c6890cf6256207dc0fb17e20ecc60b88c10c4a1d3c47d8cc30092445420785311ba503ee5f883b3182e230407d877713da2ff480982f70b460ad48cb45a391f20fdc3a78a8f0b461d2c71c91b481f72fc447a80fb13331b745c440fb91ea361c5f8862701f60fa44cc83b3182e38d447d88fd015601241a182990566404c86a810d11f21674280849b0835) (q (ReplayFast.packedGroup 6 0x2ee41dc85f50cd618dc3a0805b0eba367c82988eb17d73f2c46d4bb98c6e1ab40ab90c70642024c81680891c2238225dbc9fd05720a6c73d8763025e14045628363144d2ebe3588ee4849b18946a44215842a1a2434587a10f4a1f4412682f71c7a1e425b5c25f00a23c5a5b0cc9d1d4d2d4634e8c131de62d2e049902c963738e46278e36955f021c0444a5b9586030c5b082be90a312fc4284a238bfa0efc03149d1983a1d5a480c7490091224e08a8d4c90a3157c6e848478ef602aa1e7c331021e326445143b3922a24dc0628944823313043bb863d0a0600d46f28425072e0ecc42383cf13da0462423c5030b51201e15d8be68ff3270c42a8785057a1f1e01a8b388e1f1dbc15c831906fa0e1407c883b0235175e1e98c8e899701b47ec44a185661dec39c440f8566103a238c2b30b2e126c207ce6711e20a62201c5011e4d0e362828a5e808f0aa4018810d095202b4667804705fb021c55741c787a6100a09cc913124a011c4a7405b80b623ac02d824f12e204f44e78cef05fa469468181391a22317c58d413980b6093c4b887431a3640cc09e82fd234a340c2bc89cf12d21b3c368889710721d1452780490a021b7c88085330a5e2e7c3c5897b146626cc3c6879d117205a42ed81c704d604e409642fd827a016c1278971139e1d0c68d902905fa414c3b68d030a5a15e436f42fd9a22016c12789710e86346c81484cf027a0bf46468d0285fb1db439c82b50e8a1492127c05b11d6093c814805b05fa3444046874f12d240cc35b840f0a4a3cbc1c68e68881f37ac127902900b60bf46888cef1e960bdc480874b1c72346a17ec05b11d6016c12782fd0e9e3f3c4b48cf10b9a04f4527902915e225442818a7922010bf609e824f0e9e40cc35b8c5b05fa0e5c88f85f519be39dc58f808885fb016c127813d0e9e0bf47cd8a4f20a61e1428190330d6e316c1f789fd049e40a409e84330e96346c17fc53714a90bf609e9053049e40a48578d0305fa40b41b189e885fb021c7a9424f8e9e016c819813d0d6e0bf467782ff057223ac56e918d049e316c7388ee502be17cc23884f700c60fb45c6424f80b60bfc819813d05fa33bc40a82b911d62b7442c803713d606b445c873d0e9e25a43578fcf19e2389c6618063175e0c54127874c85ff016c819896905fa33bc68888eb18e61adc17f83d3178a251451c85251e5e0e3217fc05b12d240cc09e86b70c2e316c0bf8cf101ee22e217ec05b05fa344409e82ff149e23aa17fc2fd1a220d3c3a7805b027a13fc3c2870e85fb0d3c3a7805b027a0bf427f8c430f0a1d2c5a8873885fb016c09e873d17d60d3c02d813d20661cf45a8874b1a361d3c39b878505ee09bc35b82bf177234fc62d405b8d76103c4b69033027a0bf44a782ff2052128402d88b71cda140c8be8cf102fa2d3429b8d1a80b704f481986bb05fa253c25090af19de224c36386c90bfe0aa42658a4f0a064404018824700b61f1c61f44cb8d7623a2250c2ff20521aec17e894f081e25b468884a10a6e250c3a580491df2325467784cb1f9e2d4a265c77b095e132a250c6bb081e25b428e86bb05fa253c3bd813d1dc50bfe09e86bb05fa253c27f873d144604f435d82fd129e13fc39e881519de344435d840f12da0bdc819813d0d6e25fc7fa866b167a2d2c2fb9101034604dc51a88b685fb1aec2078595100e175c68885950d76103c4b688350d921fe445b8035054e211c7e78cf1028a21846ec804905fe0bf42be84a10e963012423c6bb116e165481986b718b623dc1e99101108e2daa3fcc6bb14b640ca2ebc6bb0bae33bc819813d10a200dc4f582b90ff222dc0d688e890a304f42eb8cef05721cf42ca86bb081e1404403d0291fa2201a3fcd10100621aec4239101027a40cc35b872f976e100a2ebc5950d76103c09e834f0f0a175c3fc8d108baf1aec2eb88b7081e21444b645d7881e16541a787850d7604f40c787070e71103e35d90330d6e23a4207813d0d761d0c3978cef0bae40cc8d28d0311d2346c2bc88930d8e1b242ff88b7006a091c1548d650a02293c68888f719e205142698d9513a2065a6b2c6bb215934fe1e98bc48baf1d0c68d90290e5e33bc35d85d70eda340c8088e448baf1aec09e87390bae2244511c2af11d122463a284ca8e5f1aec09e876f1dc504f68198d6511221cbc09e8cef0ede18b451186bb11d20acc00487451012132a511d0330e5e187c6b28891027a33bc3168e2919e225a42e6876f11d60acc4048d110e8a30d4024413d9aca224439790330c3e33c469f86bb027a1db427f88eb144628ac688413d9a7e1aec4758d031a7e1b4435d88970e5e1d0c68d90330c5a22e4315910100620aa42bc88391aca187c6788e8b027a36540cd8a291a2134fe819862d116e3594448872f0c3e33c469f894f0eda13fc3a2804910ae344451588e89a7f40cc1a7872f0e8618ac2ca8d3e9acb1cbc3a184d31a37251435d8942912340a46b288912052359468d8d110e5240cc30f8cf10c5644041d586bb11d60abc553caa70bd12246819861f19e218ac492862d116e25a4394872f1da234443a288e9055e224416f831919de40f48bd4d65a05240cc30f8cf10c5618b439787431aca25a441a8893128622dc49283ab0e5a406427185cf0ba21e4426f808b0a6a1e826b2d0330c3e312c6784d3f9286) (ReplayFast.packedGroup 6 0x43041ee85cb043a360c52587aa83530d3c13782c72351052e1a7874f0c4a1b5c6a48cbd0cd21d1c1cd8f1707ea014434b846104461c6c12f87770352466c42c83ee824327ac3778a7b0662282c068897f08ba19ac1338d6910020bb43a782a5141e26bc13d87a5026e1fd43468651036a333409084d909b603746388cf6824325fc4f586ef04ce0cc46b48a7b08ba200450580d1054a283c3d287f50d1a26bc43286570f7e04840a5818f00821fc453d8331141603444bf845d04ce000c39685950a1a15324f5c97f14f611741988a0b01a2099c6b4880105da2194411801d0f4a1efc3ce82a5135e04840ba81f91f812006400887700ee01d4176833106ad208e152827a9003200443f889b140a27ac4d78137148a219c0a28822948b006431f82bd04ba14048744a059136200443f889710de0bb4004888713ae2f04642888294033a0443749eba1ba0a9c43349d18a1a1cb24c1c6291d05211e043827f026e30f2411c88b1a8a21ba400ca830a6e220c44d808d05da099c13d84d901ba0a9c4338ae510dd07e62f081f889eb0f1427e84f488b3116c22c875a8f932b9406e46e392f205fc5cc469f89da139c500454f8c520782262c7691cb602644fb4445878a1ccc27b809913ee284c3b44411985a144a207c20901de014a1e7c4110a9e466c1e883b318421a7c222862b1a9e3e441e784c5081a194404389d1081d1a7e2a7841123360f441d988ef071e1d24340ce5d154a23a22a7c3d10766037431584450a9e23aa2d6c74700b510461e884110c56111447585ad00b61d1c2d686c708220ecc1e8862b088a16541fb88db11de237c472867f1b7e341c4128b2a8b5b10441d983d10c561114477854f11b6239433f8af71a0d153e4778bf30e96012484488db1ff20b9c88c44118b2a0f441d983f701ba15bc6a78411098a153c2d6889f117a257c4b39159048e2bdc72886fb0d02260a2d6cb5d1bb61024445893f12ae20b44318a750a6e135437d8dc50a25153e6a78cc50d823d045a68956898b353c2b780dd128a25c429b89fb009213143a4805a898b258c4ad905708e328a4542441181ba153c1d980dd155210442c1846b849225221e8cfeb07a11026124867f1e821d4a1e8c40907a1103e42088bd12be25c44a48967198a133c8ac8d990a2633241c8847f1859102615c876f0e1e0c64607828b1f4201a478043d187a218ac1d9840887a30ecc6cf83d108132edc82b43d187a20ecc6cf84090dc22c143a3919b11d61034043902d05be1d5c477440da3362ea4270915d127624b403789308813184c1e987471752308427d43d18766367c15c83cf13d600d4204840d0aea411456e89e91c4e23c41b180e313660fac1458d2b14ba0f44294440d9f9e016c2068841117a25c449d896d12aa16b48b68cec881b3f3c15c8e5d0ea63ad47e8440987660f3c7e78c2123361d4c204437b95ba0dea204d19b12be25c44b6895515460e7c23888ee879f03747e78d4f1f22466c3a9895f12e225240f28966876718dc262839907660f3c15c90b3081210342078e7b23363fec477440f8a061f22206c399079e0ae42048ba90c6e42cc26283b3163210346108b491605102631b83cf07320ae485984c50766037458c8ac3081a2c0c204911f11de2fbc471440d8c6e0ae4738815f0dc6463c207846b0d650f3e1cc840d01ba1d2c1e780488a4f24dc5968934881b131401a86370a4e13141cc840d0ef6466c1d9869e8dd72a344a8469f875220045968a83126d10362628035073218dc4e68527117e237c02588e087670e641d98637057242cc206869f0bee17d40af83c307723bcc5a58052881b18dc15c90b31586103458183e908122d448c7440d8c6e0ae4738815f215e2b0c371918f081e103486886e118b51b8e31b82b921660f0c1dc8ef300a6024c04443b387660e621e7c0ab108e02921d9c7490092420431b884713990e661cc849d006a131431b86e3079e1d2c29383b3118e23247298dbe8a4f25247f3905f178a466c1cf83d31c990ece1d9852709f22a0c484452785ee1bac49a866f0a4d1bae17b902b1c72250a1e7c0491f2614941d18c6f079d1b8e3a38399098a1d240248f9307463dfc08788c90c1714dc4fd45278eaa425449d4399898a18dc2228bf30732149c3a58049211223ac46d88ef05ce2f041a98247116d149e31b84c5088a23bc2628637088a23ac1cc84c50c6e11147fd860b0cde149a305c9430a6e24d21ccc637098a11141cc874718f5122e5d48a54873318dc2628445073218dc0ab85f70e8e19ac29388ee873318dc26284450e92012401a850309160e640f9874716060fa41f5860b0dd60a44042815f00a602dc00586e304523c5c33588ef0ea63abc27c46eb850e024c60985f68c170b7c14185f70cd6182a245c4bb07861092222d053148a293a1ccc749098a1a7c31b85f70bea057c0ab83990786037401a8049088a23bc46d848b0cd23c5c24286ea8917125424586eb93f6108c2818a8a873303741cc874900921bac2228669046208cc56488ef11b60b9c52b88de888b012406e88451d262b245f988ef11b623ac222882313f5111612384448dd71bac85f479b8d9a45b43d544c58e8a13123aecaef140a37543cd44c58eba012426280aa8ebb1d0c31b86ad218e0c843ae8ac50bf60e7c14880871752138c46f475d8c6e))) (q (ReplayFast.packedGroup 6 0x4ee00c81e70436099c0a2895d128e2004153801f027618744b28ca50f1a18cc49480311ad6311c24188650426067210dd08b0a9e425c4ae41f9803e0514694895d0c3a32944b241218efa12e40fc801908ea01ac0f3801f01b620041768b530eae19ac22e81f50436251c29e8c49024225ac6f486db028a1c8412e88ba8437422c10e41f989721df40f3813700320bb45a987570cd614ac5ef871b04b61b6424b81b51efa07e42fc805307862f820fcc4b90efa07e45ef85f904b60f1c75e8f7d00a507e635286b11d7a3df2075c25d11e20e0c075811517fa002c01b90da83cf099c17681e683d71e5c3dc850d0169036e176826701b6079e2158b2081b7036c17686ef178236a43ab8b5308ba200429e801f0f4a1f340f3850d0f7e099c396817503f1036e163826f00321bbc5a9866b0cfe0bb43ab852b03d6136422e8da91002099c41e894712ba407441583890bee211c09b8d3304fe036c3f785950a1107ae4008019107a24e451287a70f6a2c4410d82ed0eae2d4c133851f04fe136c19a872d03d60b4a28fc01f16a60bb43ab845d1b522f0440087970f4a1ee43e680b503cd0cd658880b483d70cd40f58cd484370bb400c8c830ead079e176826705a63f7c10d81e681d70df479f80ea89f324c429b893e890720f43ff4461803223b20d4c6351d05048600c883d1002219450581cd01621eaa074c1f50f6207e202ed10900b900a615e8be6803303a4014812100121dec0d4801904de12bc84041a9835200a4090877b01d2002427f826f0e760af455a41a9805204843bd80e909fe3152090c01901d200a427f812104de24545a9867f0cd6243c0d4810f1596338a0d4c26f135e04dc2fb8639074500660748029024200640d4844d121d06a601480e913da048400c891105da099c2e5872d0352402c45441a98eee13fc1378e8119c609ec26980870f76242a00cc02901d213fc1378009003206a455a844d89fe16a20d4c26f11f22292014c0e902420bb40d48029121a1de4226894b08c22c8415386471161118609b8145148a22c2226c1a9024200a41f7890c805306a45a9866b005218c465081a900520bb43ab852b16a619ac074812104ce2c8413f8087089a0a8442a826f09ee0f1c230849d19c6241c572891108df0f7450344618c621de4663825d000511360d4802905da275c090839b0e8e244c6a288e88737242c6a288e080530bb43ab852b16a611743358bcd13ae06a437780e90242200413381b50ca20e6c487893f105a1de46f481f504fe021c47284f7005227321cdc2ed13ae06a407481210736242c3bc844d026e051452288ae889b0bb459082a711c23a04457439b96a608763a381b483530bb40d485dd20b63fd44a889d70e8e25120d4c74f05da1d5c09081a9121a24541cd8d1c83530bb43a7875716a6117433580e909b2200413381a9043a2534414894b12a21fe46d48003123e18e42fb813704fe036c5b187ee843b06a4176874f01d2275c10e87f9203e1d1c226851f16a51136074874f0ff20bb44eb82b3089a25144b18f5f0e8e281c4b4444d85da275c0748bc1089a08bc4a0444d8e9e1fe480f874714d6249210ec74f01d2255c4ad800311ca3bbc535905883530bb40d489d7043a24fc3a38ff4843b0b1c137821d0a4a2b94475421d81d20bb43a78b530cd6187c2fb813716421fe44eb8bc1054e087428f8ae5116d087630f8c89077e31dc10e874711c108760bf848283532d4c33582ed1296187c2fb813716420a9c458814b95ca238a074c2ed04ce09bc0a581a901d20874643894b16a619ac61e8137132609fa1f7cd4511c508760a585dd03520bb43a783ee81d306a4074814b05da1d3c497821d0bba0fbe3a38f4e843b0bb45a9866b01ba24c430f85f7026e2c841508b310ef23d920d4c0e902960374137877b035208744988b1913ea187c4e68182843b06a4074826f0bba416c49b8ad308de0a9c45641a981d2052c06e821d20b606a43bd826705da1ce4312862d1bf10876074877b029603740d48b3105da099c1f7862d04390fbe3bd8b3105da099c39f850319ce362c01b88e5026e363c45941a985da099c54340e9829604843a7826f058e03a448480dd05da099c0d4891507372f046b641a98eee2a1c226414b82421d3c0a584f91645052e1f7814b05da1dec1cd81a905420af415989af026e11bc230861f0bf602944ce801521a511be176826704f626bc137808d213906a60a5839b0ef60bb4598846120b611341768937175220e429b81a888c338e4498439b8ef624b417682670c0a362c13d88af0542465a0a5c12105da099c0a5839b125a24fc48583ef0ef6362c4709087115d0fbe3a7919b16450e6e0a5812105da09bc163804b121224c4842874f0eae3dfc69b919a843b362c459414b85da1d3c0a588311266250467b8ac103531d6c33a86890d1620041768267186a36542e785e11e5a0b5c68f8cf28297099c2e58ba90e590486133897f066229ec33588651416070c4f581210bba06d47a5814b035224cc06e85cb13a224b20d4c97f024217740da874714f625fc335833110ca070c4f581210bba06d40a58a0b069e06a42ee826704de0b1c237912f0a1a30a20d4c9eb0c7e41e44f5826714f625fc335833110ca070c09085dd036a052c50580d108ba35a41a7880104de0b1c0d48eef1f3e) (q (ReplayFast.packedGroup 6 0x36ca23ec03908f91eee01c8d6a8f6300e462447ad80721fba3d5c03912f51e9601c87ac8f1700e43c5479780721e5a3d0c0390f49010601c80408f3b00e43d046fd8072262a37bc0390f391b6601c8c468d2f15f4486469591d6204447280390d82365486588031992261a346c8e12372206a33ac0191145191e75e89e31d7d178675e84fd14cd08864878af3122507ee11081fa8aef251429b89368a9f33742e3454d82be1a7c2fe40b7812a02dc07a451f998e1da412d8b948a1b097431490a489eb096c5c544f1856e276415b863502ba09740e08ef30d4646fc2fc44db8d462f5a23dcd3502b62e52231c0390a622ed43ab85130a2a07dc22880cf1bd111867ee892c87231b2c43e83910cb90ff63208e82866b251406f8946843b466c5d4900c843701bc47240778a6e01da03cc049003223ba03bc05511dd01d6883875280e717ec1cb899c80af01bc4904055969a239201ec549185d00ee5f6913120b100e601d8039007a015402b889b08c2226426d889f00ea220c06e833500e621ec6b1807708f501ce03a88831136118406e833520a20e7c02a803b00ae00e401e889900e601e41ee83fc80eb136c44f807500f2086c10e88868437015401d8057007200f423088991136160c10d84ff0a0621fc583887a80ef226c03b84f110cd086e10d846289e31ddc500421b913601dc433863f0435118e44d84db113e015401d8057007200f4230889900ee219c43782b515961cfc86f877708c5086e10d889689b7372c26d889b00aa00ec02b8039007a118444c807710ce2d8c43d8eef10dd086e02a803b00ae00e401e84610435136e44d846101ba220c02a803b00ae00e401e889900ee219c26d88870eda2d8c43d8d2310dd136e43f889b08c2037444180751c8911ee86f84638492225a230c07710ce118477a886e88c301dc433889b056a21ba22cc6a1063a352a227c73309ee0f1c66d829088732ff434a86a706390f6e156888e876f05740cc435b8d5646da032c6dd00c901de03b889a83330c647d140778332227c03b80550076015c01c803d1132037c3ed8896843b14c42bb859a8333066444b807700aa00ec02b8039007a086e3ed88988333066443b80771e9a18f4227419985520d6c4358eab065e27f44374195855e39c2069c3b709dd01de44d80d3026e33f401d8057007a015401c821b21c2065486f807700f20664312889700b619b437b419981a604dc03b8073033205a41f882a7055221ac4378b0510ed065610d889b032a087444b4195913610e4069813707b6065221cc0c310d60a841518b310ef221da0cac0c30c3e063c03b8073032a05a4753442b942a0ffe811816087b7063c1ed83ff0766226a1ffc40311350f6e310889b0c5e037c443889f080607a443f4389812613dc16bc0e70109034e44d80d3113e037c44b821b05ad034e1c4886b07fe221c10d80d30c4a18ac21c887a81a7086c435803b00ae00f402a803921c20f6c1ad887707fe221c069887f00ee01e422c83770855116643583ff110e086c1ad887701a621fc2fd83c510f610e4227d11510dd10e601d8057007a015401c90e11ef6225a1ffc03b00ae00f402a8039043643841ed82a700ee01e41ff842b912e016c37c43ff80e601d44f6887f011a02b21adc2f705460d6a1edc05700aa00f401c866b1b3a23fa1e6c3191c750e2644d821b05ae217c44b42d78dde087602d8dce8437086c16b821d113642bc19ac8870afa41a210ec877055221dc3a0889f06b60b9c10e42d785ae21ac0c78749021e21ca16bc2d7066a334c445433590d60cd40b4814500ee01cc1538194866b086c6a4427f8d2609fc69e42d785ae21aa176c6670c290b5e09b8741113e0a9c3a489af10e509fe36b87470cd2118c73e8cbc84371d0444f889b007600f402a80570072086c86f807700f2189444b867f0df908763a488728437187c44d421383b610e433441f9978a25120facbc5129107ae23d859883cf079c29e853b0f49079e3ab875305f61a243d2419d80a63af451041678eda1ce20a3c5f50bee0f1c0a8815b1de2014a0a0c5e70eaa04dc16f8f6e827f1d1c227413b8c723b22090cbc70f0a45da075c2bd0ef2097431f883717020704097816681d30e7c27840db89fa380205ac0db03ce00640748b5305da1d5c22e8917066221940fa8801003e282c06887a50fea03ac3cb87b904ce310405a40eb83ea178432b868c81d3036c00c896f003203ac5a982ed0eae11740f381f50cd6007c09b880104ce307c4a9821b190e2f3449c87a50f9a048445d80e904ba1cb447682b1038200dc69a895d027e2ab40f582d6824309bc0c780aa81d7079c06d801910020bb41338121027603ac2308137028a25746c58939054e09ec04384f512522f240a0844b164e1d6c295853b128e34cc27b83bf232a051c4b584470bee1ac47c1896515b202fc1e6912a828f1a4c61e4141828a25740a08595003e04dc69481470fde1d6c6748de8828f3294653896519a625aa075c019027604843a7826f058e22ec476877d056203aa09dc1e7003e006440082ed04ce086c4a3813b117618d4320862912ba24a44b28147027e32942e5872d1576397c79687cb0f420b5c29e8ab2827700640f3821b128e20041768267028a0a9c4ae8bc90c6618740fc892912ca116429d80310eb6115c09d83db07fd) (ReplayFast.packedGroup 6 0x1d2480b4605844e1ddc4a285dd119205341578a3503e62472111c227032a1ddc4a282230c3e070445783b3113a2472111c61f044e06543bb81c1069e088c2fb8b3d026e37ea111c66b11c2065427f8ac300362524157897f119106560e0801b069e089c3c28631032a088c0618ac711c20efc23786930d621bfc3a68615030a177e04a8a5688df18c420180c3199a213c2de874d14c2030c666884f02c20824101846f0686387a237c6311736413a111c1950036088c4a488c9211e2504113801b044607041a780ab00921d244a185d30d961e1459d8c7c84470d3c113801b0f0a18c40e0911711c106561a7822700361e1449e81c1129224b469888c9178e06540ab906111c10656318819511c107062378cb9119106f60ae8639057606f40e082231c0a2fe456285de88df11bc49687c7123a18e400d8949069e089c01b8605054a34c449e88e10eee0ad44a28faf1e9601240e290a721322502237c7c7123a18e400d8949069e238415a8acb11fe13fc464893d05ee2f941978f490e92250c5d2846f12811f1e47087c71192006c4a482b51dde07cc4968d3112791f1e00d82bb226207cc49e919b0c89006e113801b0f8e18e415d815d14ce1d9c4ec4a678c7205748628943100e037c19a891d17d225044c3917c8f8f089c1a787451e921db449e8335073720bc457401b81be006c3a0805a8037006c4a0839b0a7f2b94470439b844e1db449e80df066a0d3c1cd401b844e1db4464893d01be0cd41a786c100360e6e45782471c6224743e3839880370cd436082270eda308449e85dd031e238456582a5021a36e45b8892d0c0a2a0c54980ad0a7e269c00d422791c2421c113894901be0e6c4a0861f20a6299a1cdc8e1210e089c4a480df150a24741ee887d1875089e4709087044e2a141cd82af14562cc480f893d09fe41021cdc8e1210e089c4a2839b1216232480b902b095d089e1cd890b210e18c482988c9044e24f408c844d123a24b47a58049175224b4464839b121622bc412897f16ba12bc5f886cd0726161c3c544af8e92250a1c9cbf10d9a0e4c3c542278c621cdc1cd890b0b2a25fc335822687370d3c257839b128912be53a84af11c12a164e183b2895f00242574a758dde31d449e88e1139a18dc80f44af895e29d44a044af928e12bc54282b900fa17fc73d88e0950b251c257834f11c20e6c1598a39202d29d663a894694cf1d1480b421f824e04a410f451f83da147a530d19d0bed16f630e827e8b7716ec2de8aec80bf013c1e3889500bd297618e91a08a3f1a843b988810c3a0c7422c851e94af02f404247a58f4a30fa525c39f199d202673180f905311c3e4b3894d116a36d448841b181be0abc0cc876f0e1e06c440440d7847a035a522c2af02be39d2516c4ff0eee28aa3facaf711851a3e06f91311ebd15ae3d087f50d1d11ee31d856b13ee11ea512c06309e528863c29024941f01b4034912a941735144774a0791c6236c475904515aa2372502c76f057d2806415851493d70a2427b49e3839e20aa4efc7990ed22e5412d89848987436466391b109850d1615e8855006e12bc4c38345216127464bd90b0933b297c477417982f228b24c5c04d22ea080c268498782ba39b415d8afb09d60a3a4bdc63511ff0ab4764489fa3463e9244dc04309ed226604c902100a50c8e19185fc88ff18cc69a4447878e11ca1bcc1cd039e1ffa105c20b002a058a100c1cd0f1507862e986c10c0211fc60041819ac6080410581e1077e083414880630e8e04d4028828b09d60de42c58589001606040b49033091e239a0f0d05103c2438a1bcc5511132111c242806b0b7e17041bc8e62913315447c647bb80b61eea26dc15d055a136c73a4897836a1d4a44acc3709ed1eee6a9896a8f1b0a6c0b48a848d9b19f433d86f681ab1e343a289030b2a29844a3883d0d9a197c66b8665125219cc217842d01aa09ac58585330a1e1ec416c478d8b2a29842ec85db0d9a035449446cd933625742ca883d0d9a25943c684a70f7619ac4fb865f019617642ed883120e2090c12288bb122e1afc47647bb8b2a2cf48c789391cc2368a3c6c5950d9a25944a3899b12ba1bcc3358b3d112a24e206ac94712a612a43c6897320ee35e406a478d8cde166e60f875281ab20f43a2890310561f1421688310a6635d4395859b0f1a03543dd82d28f8b146c28b8e5f0a661e72366c953157e05a436688bb11da0a6c14f89df05420ac419788d5122e043444b46cd8d76200c2e98edf1b321b3424147a58f8a1e9244bc35505ee317c4b987451205223e65486f691171fe41d9488789a62322013c2b90b56009c1e7488392b6037c4af487f8f161bda43dc8c916c62312361c63f05761b0a43bc8af116a2d8c45541e7916a092445940398072079a241c039090521ce01c8de88f3700e43cd47ff80721ffa39ac0390e69085601c821481af00e406b47d980721f62330c0390cc10a0601c828090df00e4589403f807200fa426c039109921ae01c914490cf00e469448658072345a08fc039023d09d601c8274908f00e4512483780723882418c039130d1b1601c86c485e700e4179460f8072183a11fc039047d203e01c880e860300e4180457f807215fa415c0391e59201601c8e24818f00e4063480180723b623f8c0391cd51fbe01c88048fb700e46c447cb8072)))) (q (q (ReplayFast.packedGroup 6 0x2ea40ca892d123a089c02488251c2e1cd44a487411bf90c961138049033e24f409e88af032a24fc4128325065e25241cd8d87125a009c5d4891d08c2251433f84819c2e1cd4238c6c916d911860ca893f033e24f4192839b1b0e24b41978027123a04f4457830b1c3a25021cdc39b119110860cf893d001223821cdc32f1292089c024813d115e0654805893e865f0c9409e88af032a24fc19a83190e8223245748942864b238416f8325044e3d24485813d115e45ec19a4325844e0b7c09e8195064a0cbc1048eb6865f242c1138f49033e24f409e88af05e645ec4a242f3855e0c2c5168b6885033f1425c84bf1126002a113c749044e23244a1874505e62522113c745032a250c4a4813d115e03dc49f419f8b2a04f40cf80490156089c19a8949033e012409e88af050236d44854281832a24fc113894510be250409e88af0b96089449688250ae22474018824d87ba360c10acab90501067e197819f11923dc4470419f844a24b411389450ae2247409e88af0062065449f8335129220940a282a7073638b40cd819f0b1e05a410a8b17049a25021cdc945032a0cd41bb8948865f089c19a8949032a24fc09e88af12160cbc4648749236a3782197c227066a252425782f3832a24fc65988e0844f08944968595032a24fc3778227129209244a0832f0f0a3144179432f827a1bbc1979017065e23240ca893f044e252409e88af0e9203dc4a1432f832a24fc113894904922504112892d05722164179c91d05e61d2448e84a9027a065449f8227129219fc457882500922a7461186c710d50bce7bd8942844f08944968195127e089c3b787410e8a250c024866d05e6289c6578b7085e7165409e80aa844b23840ca893f044a24741d582f3066a2a8c61d42f3832a24fc1d58e4b129108960ca893f104a08944a082f3018e2522179c941066a1b0409e88af032a24fc412860f08e22322112c59509b22ea40ca893f027a22bc11282a105660abc48588c908c205148cd833505e60cbc14f81690fcd0bce09e839a844b18ac2ca84d90e72089419a89cf044f1d14485813d115e3d244174225975204f40ca919b037e1e145e38460837f1de451c83d10b4504f64708ae5037e0cd40ca8941090204f4893850314ce247209ec941127a10840df83350d8224f4112892d027a242c1138543032a24fc2e5818f104a0bcc46482bb0e8a01245d48a3b0e5a09ac553803f10c91086210894089032504321891d037e29d419a4421837e065449f8335217230ea09ec1bf01be065449f82bd0ede393c3a091970c8604f44a08e99123906fe1128227233610844a0884b1292065449f81bf128a19fc1128227233610844a0892d090223247368503123a00dc67a81371b1e23d2240c90b037e25140ca893f130225220dfc421128218b41128227233606542408503006e06fc47044818d6610861128227233625240ca893f049225143bb863f0842247428186c50e7d1086112892d044e466c4a48195127e09244a287770c7e2b846eb88c8844b14fc4a0822511c23a0432242258842232415d9131006e23842408db70c5a3c3c0d689e1044a429a240c9410842232415d848111c20f740ca893f228226ca210c4210a7e2502210c4210c8b25140ca893f06521912210c195127e108406f87791292242c17b88e117ca0ad41978481052e0f748a04421832a24fc49e84ff08421ddc3b6894512920924359c6b31281108627f86c50e75089e113892d084244b448e87c70c5a2504361894514eb0654533c329127d1f1e21087390d8b0ad447046c388423a0447044218842232436180df0ef2252453d890a8d872514113892d032a24fc47082b509020ca457289408d67297c4704645923a3bbc4704481923a2dc46f944218902089c49684210d861de449e86451215108624082bb044e24b40ca893f128a1acc27f876d1c261082359c945044e24b4898891d127a12a461085968903089c4969131123a0aec0ca893f232e2e044a08329128910862358940844f108446482bb044e2524240893d0eda059c7588cff0e75120621088c9090228cc47044819282089c4a48335032a24fc21088c90576172c41284cd15de2b346188481074a021c045828f0d8a04dc56f4227884223240ca893f0d6625046db82268d67108446484d917520aec0ca893f0b9634ba210c26f0f8d089e5a68944832b089c0ca890b0ede1dec1fd892d233610843598b850f8f2a0c46446b3844e065448583fb0ef20ecc35944218842089c0ca890b0ede1dec1fd919b12921de435983d1164a2d3a359c227032a242c3bd8c210ede0fec8cd893d0ef22514585891c88430124113819512161dbc3bd83fb2336252459188c887f7089c0ca890b0ef624f43b787790ff20fec30f901e87f7089c0ca890b0ede1de43bd87f9123a24f44a2894907f63dec4a186bd062e026404488e087f7089c0ca890b0ef624f43bc876f0ff2407c46484210d660fec02446b3844e0654485876f0c0b00644a443fb87f62382210c227032a242c3b7877b127a1de43fc8949123a251480b8f7b095d088e87185f5084a088c53886b2844717d421284210d3a35fa060c0c1006e06f20e0c7771e160e620cac2270036070445782a9032a1ddc4a2822311c225043608247129220946cc8af71a8e28446ef868512861e843df860504de) (q (ReplayFast.packedGroup 6 0x127481d8f6d035a140426c81f30b3a35c4444827909360bd46f686f7073e388a0f9c3f70e5217a42f3845b134e089a0d6c8ef0086305c46b802d12be189488a891910ae24140d6802d0e92454a0d6c04313da25544778625222a3eec0168c17031e257c81d88d71eda24ac2f4839f14ca021c27b852b0b31010e0d683f312e207cc45e826312320aa44778043055e216449589b3006205a457f41f3835a13fc4ce8262835b098c01681f3117a18b421189f5057a0e6401b817911de0af431681ad0b4d108e3c28e7f11dd07ce7b6826312e207cc3c28c51223907ce0f987bb0e8e098c0f987bb0d6e063c016858d11de0acc42c81f507a62b6c51c8b871c4e2e340318243888210d45ff41f391de25c4016895504c6210415988591256114c06b897112aa07cc54e40d7804e134c37d8e170486035a131c971005a257c4208967198a172c13188bd147605bc0b68edf10061ffa210c4ab00821fb2131c42104c63b521ccc5011be5098e016839920b214042118461225a190c131446188c21d2c7c944618e8e25c44b3896d209223ba211c02d0732416421087470d5e32dc47782af20d5108677788ee873300b44af8967198a0fdc38b8a4283e71d1c7e74043805a168c3a4906a805b0e640168421008611344b8861f123207cc211892a88430e6430f8043123207cc495842112e2108e477889d15ca22f2210c02d07320c2c3bb81f30c3e23bc8438ea7193a0e7c82f439983e60e643a38ed48733259c4b681f30e2e21f2016c1f312563db4016896707321d247de8db8873300b402188ef084240fc81a88ff222d00b61cc80431f7607cc49589551eda1d2c81f85990b3a40d401684528733010c7dd89551eda166402188ef084214ac1cc88ff14420abc859802d1cf50e660138399008623bc0f9892b12aa108448c88d718be2414211846115ca3a9c59f8185193a25c427583bf08de295c3584461804e134c0f98f6d1901108e013804309a60e6447781f31256108439b87850846206c4b344239a4e2b2c753846f09e6061404a86b08733010c477842112aa24640f9893b0a0a293c230404383e6010c4b38423073224ec1f9c00911dd0e6602181f31256259c1cc82eb160d010e477861f056627346a2877b07e607cc49588bd12aa187c39e84530a0a00c425b8043095e10161cf8404895f187c64484f7182602645b040438c3e139c2748c89008602245b0439983e624ac1cc83a112aa108425789671416114c4778ae5117a1d1c25bc97112da32bc525911e895f0e641d081f30847282c6048970884307cc318861f12e230244b343a1932e20521ccc0dd0c3e2c240f983990842235a1ccc1f301ba1d843a58049221e043a124c423123107ce4778249080607cc15788d7056a09241d0893b0732046454180ab23361d2c48241f384920e8448c863710b21ce40f9893b0f0a2554061846191ae2a0c8cd84238e96303402443a18566351435f88590765092631b88ef08460acc6fb885512aa037449d824907423cda211c8ef0c6e108c0f98503056a070439b442392aa3eec211850101ba3cda211c8ef0c6e293c46b8e8f01ba24ec1248a82832318dc6fb81910052222a124c52b1aae466a0ddc2b511dd062e097818a81371a8c7f4400580a63bcc078828c8007000c00281bb01363084132861f0492343415c873d19720ecc282442184ca105e30f82b9214509260028c210136099430f8003208a0acc12483f382fe265414e424998421d2c02481bb021d026e04d81bb800a3f340018c2104ca1d2c42f80490f6e2e3a002cfcd000606ec0028a9906ed00160dd8fcd00061d3c2ba8c2101361fe43a582b9000a1cf48598345231a3b94124806309d213ac87190e7176614a4770806b00d22e341f981891c91092615c902d051e010c2f984f6800b187c3a5800481373f3404d41bb984234347e68d7d0006108486e8f690cde1d2c5a9804881373d4461081bb1ed209247b58c21013635f4450800284470f1428082228007000c61043af82ba18b44ed8e050bf6261c20b80c0811f023c418439b806e429a001d04500061d1c6be4003875e1a5c3a5804905ce15d40018005016a2ab468691171ea1000e1d7874b00920e6c3a78785182e000c68643af87361d3c3c286970e96012417387470c7e35f405a8aad1a1a3efc7a8439ba08a0e6c82983af184210863a58b86875f0ebc7409044875f1a5c3ea80491d5e15f44a8866f1f9a253a1cdc57d0faa1a5c2ba804905ce308400283310c4a18b47b4917b11610cd63a38376865f3ea454e88aa864b247c8a3894c81d3021c07442278e5209a41d785e8832b0fac25b8422827b30043ec8868804f089c024813d115e065449f832f066a2524013890b064a23240a28267054625f2192c19f127a0cbc4a28325125a28b44704325865e25140cf893d0616250409e8027023224741928195127e23841578f88804f0cbc19a8945064a067c49e8195127e1084496839b11920ae4185802712823e2448e439b844e012419783350c090cbe377819f127a1184257832f1b0e0e6a257c195127e19fc3368c3b12911186113813d202d0e6e1138049027a22bc0ca893f12163d241548af512861d041cd432f844e04f4377901708c222bc238832e88c31bbc09e88af032a24fc1e883cf12161d0457a8942873725241738c98865f) (ReplayFast.packedGroup 6 0x6e038876d0e86006c45f8b63210e233c4bb88a280e31db403882af029a458c03e8b311cf505363b687410e8628ac5d49053069e0534498893515ea33fc456414d8eda414c51582af0e821d0c01380df00b62f1467f864915ba217404384e307560fe443186fa80e31db43a08743004e05345d488df00e2160c5989072829b1d0406f805b05420aec47488df102222941238af50062343c57b86730ce21e8437e86fb0f7e28d424f814d02d61eaa0b2c0ef007e00b43b680df11a6249c3a08165126e037c3a18027099e25a42c188eb055e414c7b1895b0756173455341658eda037c27f8a3e81df02b4051802d01de012417082670eda037c0b2810f210e31e446f416581be426c8d240ef814602b402482e104ce00b43b680ef02ca158427f873b09e60a84043827a82cb01241708267069e115402487410e86009c0b28b7504ce3eac39684cf0a22223449a41658e86009c133876d01be310408781750b9a1f5a077c0ad0092099c016874101be256c3a18969095a009a056c7450059028e0168745005a1d0c01384d3005a00fc05180ad02ca03bc4728743004e060c2c19072830734dc30f8815030503be016803f0092028c05681650e861d043b680df139a00240778d370c3e009c02d85831346315c133819b124a31c4633419b835a099c1538351033506b640d88b48337160c04680a7152627cc1d3886e81df0024016876d007e05943a180270e8223344418921105a25644988267011a206c4ab89f511660a9c13e8ce11f4e1764433867101dd05963a180270eda037c6c38e0b215e0ae45d4819b1242239440d8cff033205944ab419b8572382c3b680df1a6e303c2da811713ee46da056c74101be17740568d8703360f3446f88dd201e04dc67a419ba15e382c15c85dd0eda037c0cc8cff0c9205966078add0b6a3a5c8db40ad8e8202b42b084ff001213bc1cf80df20c502b63a18049015a231c1338ba9186502b63a180270bba037c3a0805b015a249c492802f0b9a20740b240ad81be1d041d58a930bba0f2c46840a38e86241c3b68027014602b448787311f86236c829881b1969059e82988c082cb197432f842d085e0de2077c535074e1294214845e819b10bc21480cc815b1d0448980df122a17740569167121103360e48830815b1db427f8a2b11b5028e06f8915120e1d0402d8913014602b433685cd14f224242b084ff16de13ba056c0df0092230c133890f015a3f0c484808d019a059c1508c90819b244c02d80cc815b1db48d2856109fe1da42f684ee8147241c16f8b91014602b448491a5019b287465a40ad921e012446182670eda167c6c590871151028e06f8915120e177433685cd14f2242466c84ff09e603bc573885a807f00b428191270c86037c01f8523015a028c45140ad805a037c3a08503007e148c89386431122140c7f78523224e18dc06f85210a06449c32180df01471d14021c10f009100fe06f88eb0e8223a428191270c8600fc4528503224e18dc472850306962ba445f403f8a06449c321863701be1d0402d88eb11d223943368bea805b02b401f80a30c5e00b44aa803f0086028c5e388d712760924013919b1ff900b601f804301462f1c46b893b005a257c04680cd117a40ec15388ef056609f41338a391209033686e803e814702b401f863d019a140c05180cd007e02b43bb85030c7a1cfc0dd8118819b010c06e89550b22466c066403f808600fc056802d11de03a63a587c9079e168a066c0430d6a24ea01fc04312e202b449d802d12be009c01f80cd0b560af44aa81e512ce3bd447740cd807e00b44af80cd12ce331447782b30f19033602180ad079e235c49d808d12e200fc3158043015a00b44df840c81471d64477403f923225c40fa803f0d8e0f8c23c896703e62d1445e403f805a257c021893b004e03340b282eb014e07d41e9891912e202b41fb884101461bf43418245007e259c31580e907ca1f7c3f48b7b0df212ac2ca852d1f761662074c043127600b4074895e814700b44af80431276009c066816505d6029c0fa8971015a0fdc3f080a30d0600fc1f280e9874a173c2f2403f92e22104752803f147503361d6853515dd029e29c84e1019a1452051c919008605944b8893b005a257c42086f7047e1eac70386c906661cb410f886509c6029c0518358815b010c49d80e9004e133c0168f23015a379c46b40ad91de066c572802d055e010c056419b91de0abc021893b01d2009c267802d1e46257c4b385cb154d03a6016804311de1f24878804301ba23bc572804301ba23bc157802d015b24ec791816515ba217404384e2808723bc016895f035a259c02180ad12aa1ddc51682411d0240ec49589d5073e414401382eb168502b6016895f035a259c2e58043108203a4280892b0e2e360c056891921ba22f40188214815b06b44b3802d12be03a4280892b0b96360c42080ad117a27940b481ad12ce03a4280892b0afa3e5c53f84d30e8e2522056c10d0afa0aa40188d71015a2ae452986d90fde066a074c043200a24642ca9133117a0aa40d689671f7615f42cc859d0a56126c113892b0e2e00c405680e91ae5089e01a81ad12ce010c016895f0c7a37b4527839f207627520d6c1f3035a22f20f9cae511dd06b6420802d12be010c4f68955031e00d431288ef222a24647dd8c1711ae))) (q (q (ReplayFast.packedGroup 6 0x43c4218f86814b2cb428e404b814a009c05181750c3e012c4628b63119d012e052804a82eb029401385371015012e0258026814b028c26c803f01ba1d2c3a3861f009202940b5901b1d4e32741cf86751526203446288d111860cc44fd8eaf099a152433e8e17023d05ae30f84a10305029601f874b009202943bb8e8102e902963a5803f1a6e406c02487470e9e00648a640a38e9e136401f8503014a16a41d9909f014605ac013874b009205d600c88be82d71d3c01f8503014a06442d484d901460ecc84f80c7917e14dc53d88da814b00fc4d8874f09b200fc28180a3018e0124052816b119a234c7fc88c282d71d3c26c803f0a06028c06380a5203601240b58f4b1d72243a0b5cf4b122902963a784d9007e140c05180c70ef616ac02180a517d903be01388eb1ba62392074c8d314f62452063c74b004e14dc07740a3943e0f3a044c59709362bac647405781860eba02ac18b053500fe02b8055007e437404480ab02d501d63188a54807f00fc03a80a3004e15e454b40a380ae015426c80a280eb015c02a803f09b201d411280a381ba1d2c5e380490f9202aa03ac03f099e01542a0875705be01d446182af132101d6612803e80af00fc26c8003011201d406e805701462a3474e87490751015e26c80dd004e1d3c5f6805707ee136406e874f0a822a34204875c8147136403a80dd1752022401f8541009202ac31c8a5480eb01d401f862b0c3e000c02a874f0112028c2d1874b00ae009a03ac4d9007e150402a808901461d3c06387850e6e14141d980e900ea310a063c0550e9e136405182b3139a031c1d981be818f015426c82b32145028e3a782b502fe465c3c2829d0c5a05fc1f888f08113015401f85410eae0b7c7b3808880ab136402a803f0146089406e861f03d1028e02a803f0a82133c051861f14a9028e01f85410ea615e4267851308a21d5c0fb8515019e01542ee80a3018e00841c580410fba0ec45858cab12c621f423140c7807e133c059c54109bd028e2678055007e150426f86ef0a821d4c2bc84cf0a2611443ab81f70a2a033c2ee80210dee118c3da86550e5a0b2c059405580aa00fc2a080a3004e23745bc88e480af15045d88b0b00ad028e26c80dd01462f1c472803f0a8205d2051c0a309b2239401f8541018e05d65a688ea818f1d2c1b290dd0b61028e02a803f0a82031c0518026818f13643ab80dd0e96406c5e3838e8147150444b86510eae1d4c0fb84cf0af2144c28a8451019e028c490882d161621ca051c5410af22de4587890680ab00fc2a080a3033601540ba89fb12222064063890e82eb012401f819b02e903be3a4889680ab066c26c80a301ba00fc02a80ef0c7a009c1a789c1015615e42678541014e26dc27088e50ea638e43f181ba833700fc02a80a301de18f426c80dd004e15e4267854103360d3c4e087b7014e2bbc4db84e10ea638e422d81bb811a20020cdc03f0146136406e80270af2150485e40ef89b21d3c1d99056814703bc02a874f09b2066c05183cf035b1d245c3419b81de015401f84d9178e02ac024817595e205363a481b481df03bc3158055007e13642a083b3178e1edc024874b091503be315803f03d218ac01f874f0a8203bc1c7874b11ca310c037802681df13642a08bc720f61d2c0138de307a632f444b40a3807e150426c868080ab1364051874b00aa09bc3a7821c8147012401f8c8700ab028c26c803f01de037402a8bc7117d01562a0805511d503be051803f004e03bc86e821b11d503be321874f117e2b843c2803f014613645e388e71022031c47240a3807e13642a080a321ba03bc0a6817514a2009a0bac0dd018622fa0a6d0dd11b503be077803e81471d3c01f80a30f0a3ac445f80ef9a62236a051c643007e13642a082bd0006028c06e848a81470fdc07788eb014622fa077c9d915f60f0c77940a38bba15043ae403f91c6053401f80a309b20ecc3a78951210e1e1435f80ee82d737ac024414d814625444a5867f09b205345458752829b028c3a784d9007e03a447140a38146136406e803f0c7a053426c8a8b121a1dac3ab88cb05be238c557915c814705ac486817509b22f1c051416b82d600fa0bac4d90e962f1c0248019119505ae31e814da22a238a01fc14d004e1d1c0ba90ab09b2053401380dd02d600fc20b88ca829b05d40a6895082eb05ac01f88cb09b203ae2828b5e807f05ac01f83ef01d500fe4a884d9029a00fc013874b0092238c1c6810e81d700dc48f80eb0d3105ae486816b119605d43a58f4b009105d626c876a82d7243448f84d90e9e05ac0ba80c3075e187c4a888b10f0a059c518807282eb05ac26c80dd004e05344a8863109b214148d7416b923e05ac4a68003160d05ae26c894b121a2f1c4a8814d0cfe009c3a58eaf0091059615a88e2829b142c26c814d121a028c3a786ef029a1e148338537169a252c6c98b30829b053429b84cf132613820a6c5370ea619fc4a584d90572433c077c4d901ba009c29b86ef007e0ecc541875711960b7c5a7403f923e136406e803f004d028e3b588ca807f2d8c4a6401b805a037c3b6803f01460d3c07781650036158427f84ef09e601c632d84670911006e00d88c50e822494038892320922372038c76d0e8224948bb88ab15ea248430f905311b9006e03888c7003623341d58aa318c9) (ReplayFast.packedGroup 6 0x437447788bf11b604342cc8531004e1d2c8d3407980ee238c014807911de43ec0a388dd03ea44c445f8745234d07d603b88e3005201e447790fb11b6411446f8b0f0e86370a0a3c02900f223bc87d8077208a238c254871111b501e6377807711c601e4472867f028e23745da8a9d0b5a009a0a3c03f11be1d3c03b839904ae44b203cc03f11be00a431680791fc2237203cc03f11be00a44c388bf00ee238c8228b0b0e9e14c4013874b00f101de014862d003600fc46f881509fe39b445f88db13da23ac03b898111c901de014862d003600fc46f881509fe39b445f88db211e051a014c1f500ee238c00d84ff000e1d3c82b8029100e009445f407783ea239c03b82bd21ba0e644758a6b11b901de10a81f5043644c428088bf043a01dc477421d917e14ac6ab88e701be1d0c47091b90a661a5210dc595208a236c08688dd0436037c50488ea8437239c46e8037042a07d44778531004e29ac475863f04360aec3d487470319086e47788db117e0bdc5f2874b211108562ca81f5042a0af486e839911d623748228b0a842b08544778595000642f210aca190b2a411410a81f5057a0e6483942158b2a411485e41f591be0374470803f0036370c0fa88db14a2238a0fac8df007e006c47782bd13ba204c72740478bba1d3c377905711ba19fc377859511b600fc46f874f0f0a011c4529177114d07ce3508d7b0c3a057c67c41c1838214ec29b88210df90706412892d0a921bf20dfc27f0dae2b420ddc53d0a761b044018d991b5a20c20cfcbfd0a0d066e31983c509fa13040c8842502b600d20c8c4fd1d7a34b20c1c4290a6a144a08cc2ab17b1042e7f68b8a81df042c2cc4077804a1d3c01f8d9722660a8446f80ef000600fc03b82f711be29ec29584f3010e09ec47388dd0e5629fa077c74f004a190c39b8785226600640248f0b0e92063200bc545002d01de01f89090e9e009405180770f860a84488863d0a022064486857d11b644cc4548e8f121e172c0a28d610b1e394476f87e31899028e0528025121a028c3a5819e8147009403ec90712223b4c4864077922a1d3c01f890912220094486856f0ff229ac48340258e9e009427f8077014601f42b78acb021e01243a48f77018f13fc56581c1138501f60518077004a11343bb8e81121e22a40a2807d0441029600c80488147236c03bc07700fb0064480407780ea06d44bf4075804a01d403b863906d2051a03bc02509fe01d4565844d11d6009403a818f09fe2f9c815870680eb0094226826f00ea043c024874b07f61d241278077205620d445b82a3048e012c6ff8685014a1bec717853d06661e5c3ce90e10f72161423b8d991cbe377203bc02500ea113408780490e9601dc1fd8d5720e901de17b852b0ead01d6012844d003201243a488b512c6093c7948960804b00fc06e8933004a01d401f892d00ee24dc08c90ea80ef00fc37783b321d501d601f892d11be43f45654025807e24cc06e874f1a9e01d446f8777004a140c48d8ba917b629fa03ac03f0e9e353c4988909104209bc84e81190fb6246a025c24509a900fe26c804b00ee0ae401f877b00ea2cc406e80271c720b7c26c804b007e01dc15c877b00ea2cc406e8ba9004e028c2c18e37155e41ca03ac07700ea01f4416895b099a031c3a587470092093c4ac8d670bb617643c48846818f012c01f80a312421dec3a7802716c6255c4fa8027099a442c472808706f501f6051807500fa009c29b84d9175236fc33f898f124d01f603b874709b2012c01f90af082a0ae403a80a30e9e06d435790f7026e0a2c77990ed160a10dc2598b5a80ef01f403a80a309b203bc4ad8927075601dc2bb8aee80ef01d4077807d12b601dc3a580490e8e06d406340ef80ee01f4077890f0322060c013419180fa1d2c024874702cf06d475740ef8cfe36fc013874b00ee01243a380c780960abc7578eb5122501de063807d0e9e03bc03b802681df01f43a580490e8e06d475788da818f01d4475407d80ea01f4475807d0146012c0b3861f09b201d40608dbb160601cc09b80ee80fb012c15780c70e9e136403a803f00fa187c56191210b66066c0138ba90321066e30f82af0e961d1c680913b0a51064630f82fe80fb012c15784d900fa028c03a80c11cf5060e58d804a818f012c05184d900ea0304063861f2096059e26c80dd004e028c41340c78096028c26c80750182414c063816700e604dc47580ef91ba229451a88da818f136406e802717520bfa03ac04b09b200fc18580dd004e133c29b807501de00fc025877717020c2c06382f3031626ca078c0511be103be034806d009642a4063c03f00960c2c26c80dd004e14dc26780a311f6137a04ec0f10b91012e051874f0096027401384cf018e02740138537099e012c05188cd131e231204ec0ef013a00fc02584d901ba1d2c312804909421d1c0da8fb081df0274025874f01de060c3a585a28307009c29b804b150614dc4668b4d11a503be051809d009613643a787c915ca009c5f684cf018f0234885409d807e02743bd804b0e9e031c07789f520ad03be063804b0306043c024874b01dd060e26680a3118a234c466867f114620345a68537004e1d2c2408048818f012c04e80a3007e2ef42b4409d813a031c0bac747004d027602584d9007e031c01380dd0e96027402488bf057e)) (q (ReplayFast.packedGroup 6 0x17ec335806b07d612c408d8979036606bc4778b470355003e31083c501ce04442fd83e903120694007410581ce188452483c522aa044476584e51dd204140c6862100ba0f140738afb149245540888ecb09ca35748738a4d0a521d320c6c0e70c4229241e2915502223b2c2728ee9031a04160278cdf012a1d0c0829150831b188474783c501ce2bec524915502223b2c2728d5d0a023cd42fd866b21ce29341958a890e9a1dfc294890323023fcc60a8eaf1c92236c0d1837e828f14ac3a988ee8223188452480e70d623ba443a8111028e0fa404a883e828f039c31083c50bf629248b9800f0e022f72088cc531db904161fa844881cf011c3108a49028e1a4c35886a1078a45540828111193e02642b984f70e9a039c0c0830d052a0d0c6298e14830308a40ee41118c4229240a386b11d1e14041e285fb02ae061453782c51c2a3b5c00588f102221bfc3818a7d11360e020a3c6211d1e1404524814713ee0f148aa8b9509ee02643a2901c828f188401a8189078a17ec0a3815703020e2435e41899e6a0f143108a492322454424290d0830318841e285fb02ae45545248ecb19be13dc873915100c5051e31083c522aa17ec5248dc1193e051c7658cdf1129051e31082ed1491050e85980632375041614d83c522aa18842fd8a4902fe06146e080352376026403186e700a503de08788a280f31b5c38f4077889e13ac2fe404791da00a603c8077008e23bc00d80df11d600a428081888053011c00d88ef005203dc1a587451f9103de02388ef01be23ac00d81ac808f03dc02388e700f21d3c82a87770482237403b818d0e8e1a3207bc07900ee011c473874f20aa063401488a511c603dc46e857111b636d448040f780f2011c47388e50052229440880310b96093203cc077008e239c01488a51e1623741ee807911c629ac4758d73073e28f47c188e880f303dc45f804700ee01e478588dd11de239c01283a10d1903de014804700ee3c2c46e88e707ba229401880f711d618c422689c111c6411446d8bf3021a166414982fd1ae503de02380771e16237447386ef16c629ac01388e309fe265c3a58ec10bc60604782407980ee00a401a80790e9e006c06f8b3880f3037c475804711ce1b0446e80790e4e283203cc74f0036237402388e7208a29fa03bc8df007e006c02380dd208a36ac02388df007e23bc06f801b01ba23846e184cf0052071a023c07700d600a44528047003600fc46f89ed09fe23ac10a81151c161dec58c8ec7117e23e40b580ff0202010c472867f028a376416f8cdd03f60b72023c0790dde00a402388ef03ea041430f81471b3e03dc0a141f58dde00a446f8f9d035a1d0c6e181c7a01a0d2c1e88504835b238c3a288db005206b44524105808e23bc03c88e3005222940828745031244dc46d81ada11220ba0c4c6ef11c623743a081c6820b23bc03c86ef005203dc0a18a0681ef21645028c50808f01e437788e3005200fc02388df01ee239433f810511ba216415c8b870e921d2c7998896820b204454e8bb50d8e1b24013878b0e961f2c46c40f7807e237c03c86ef008e1d3c471861f0ff223747bd88e901ee463435e40f7805201e447186ef0e9e00fc46f87f911ba3dec0d688e880f3238c822807700d200a447580df0c4a23bc42f803f11be02ac024874b11c214c403c8a5b08063a9c2cc8c9d031204bc3ab810509ce13ac26882df017203d203cc8eb01be23bc014885f007e237c03c818c80ef01dc46f803f003623bc0fa80f7117e44dc0bac505069503de03b88df007e006c47787431b862a0a03bc1f500ee00a401a88a502ea2c6442c8c5105721dbc45f8b3911de010c472874901ee23a20bac1f500ee23ac46e8175117e050c10e88e50cfe086c4718221073e087a110c029114a19fc660421f89fe2ccc277421b80ee07d446e8175028600a445288f9117e0874472886100921d2410d421d80ee23ac46e817503ea05ac47184a90c3e00a445280311d4e101464e4143917e23ac01488a511ba23bc00d876f0e82238c474805b15d2239430f89c51d4e327427383c7153a0c740a1417583ea01dc4758d8711c605d44778d9f0e82187c0e3c8e9201e32ba0bac07711d607d46c388e309520ae401488a5006205d430f90b3038e2c020bac07711d607d46c388e311ca19fc10d8bb502e9086e4758f7b11d107d603b81f5042b085446e801b007e237c3a788eb0436187c472867f043a4244108421d8052229401888db048e2fcc2ff91b915ee385c36487a48437006c01488a511b6091c5f9821b11c2160c44e8a35173e23946ef87ef0cfe131a10dc029003600fc46f88a50062236c5f99051073e100210ac01b007e237c27f859511b623ac01488a510220fdc42c82bf0f7a11f447241f580ee23ac01488a511b6091c471804711de1d148448b54828f00a4475803511ee187c46d8029114a227446e404791c600a44758035114a1d3c01f88df008e187c11188dd006212a439786b7151d011e01f88df0e9e238c47588e5008e1e1462840778052037c62988ef007e237c03b818d10be01e64f681ac80ef037c477803f11be27b431280290186100c4408c5b1c2a08e44c58dc1199a19ac06f88ef007e237c4f680c311c601dc3db80490e962ed4470407781be22fc60188ee805300a403b88e3208a01e447580df1b6e) (ReplayFast.packedGroup 6 0x6c01d8049018e053408780430a4a03dc86488d10e8e091c406803b0092006c1738331004e0d4c1508ac30326233a021c14d018e010c27f81c5037600a4527861f132e420a0e2c4ff038a187c4cb8876837700ec024801b05ce0cc48bd4193837627ea0a6c193029a009a0c9c0c709fe00ec0248997021e0714461414d8086241c06384ff0bba00ec02483a316c632d40e240c78086006c0c980c71032241c454890f0cfe11c40e3803b0092134c70b8bc507ae05320e3c01b121e19fc0139051073e1d1c5fd8912818f064c063803b0092006c17383311d5e19fc88c41c5949e00a20c9c04309fe00ec48a80290a4a0abc527864915ba217440489b3030e00ec02484ff003627ec29589fd020a0d22063c0c702822452063c04309fe0a8439e86490076012406388191152243c1d18bf315ba21740318387003619fc23884ff038a1d4c29584ef0dea0e7c0c985ea838b00ec02487bb0d8e1d1c01384d3029b1ffc13585d10e59031e00d874f0076012417382a91166456c3aa404380361d3c0638043054221642b781410552079a0a0c2a91171010e00d874f018e050442c856f007601240a688b912b6258c6b08e510b9620e4173833109fe010c5568ff51d5e0e3c3a381c708ba14ac01c80d3023e1f3408e86d303a6180416a83df1055053617383311932079a0a0c04302730abc0144043818e006c01d80492036149407488590542010c4518b9d118503a600d874f004a2fb2063c4ff00361ef40078025018e22fa01dc03b0051030628083b2815b04c40fe40a38cd60d7c30f8ee4812b165c2cc84a9233101d6484852d121900ee3a580ad1bd6028c01d809500ea1d240da874f004e2ed4264832501820abc3e140a38e921d3c01d8095004e01d405187f90f0a421c074813912c61f4c4b04139804e03a42988141027225a20a0c87d10ee3ddc7a18f5e81d32544486894f129a3d0c45840a380760254013807501d2028c83340e98c623f82051c0270a620254074897b014503a63188095222e02540138531014703a453d80a281d321ec467409580761d3c03a8095001e187c57287491bd603a460b8ea7030a32741df846f0bbe1ac2074c74f004e1e1402d9053188605042988c0511623ca448640959bd6009c01d814d012a03065da875511960bdc4864095829a00ec03a82af182e21643a4805b15223ad47f2403b80ea13fc00480c10076297c4f68095121e0534459895b15ee1d243dd409580ea00243a789ed09fe297c007861f1586293c3a4805b1d4e061c0c28295193a0efc04a84f30a56050407440959aba071404a816b0bed07165e8832d05b905ae427835d05b905060a0816b165a244a0b5caf714f6394a0a0cb2d116d00ee03a800909fe009401d8acb0b52050468988d311461d2472987f4828301d427f8acb0b52002406382af0e92016c0a08ebd1f66055c14581f50cd626cc43b81691ec22bdc826414180a2291201dc07500120094060874f004e23344878957145a256c01d88b3029a341201dc8cd145a255c5b1803a818301d400484ff0e9e17743a481b502d600945ba80c1000e05045f640c180ea1d2427f80c082d713fc57280c18bba06d444b852b09de1d541cf82df18fe390203ac7490e9601d43a281c5005a00fc49a88ad004e03040b588c70af6087c8c490c9126d05ae3a5802700ea1d140168ba9007e2f6c0e280c1126a22b41378221126e19bc574897f09f246241d9816b11f908863a2802d007e1ddc120891b0e96009c016853d00ea00fc4568821044237ac8c44221872625fa060c03f0a4e030410f8a7b118d087e185821d855e05ca0e2c02d007e24d48cd8527018229ec46382af10be2a9449886310e15030601f89091a8a225a03ac745005a00fc5d5807516ee24bc3a5919b1212309c587407580ea00b401f8bab038a0ad40608d4f14be18b45c190a6818300b401f807517560ad43c291971a9d01d60e2802d007e2eac03a874b184e087203acacb210e00b401f89090a061ddc03a80c1118d0876016803f175624243a5919b161e24ba03ac6391596421c15a85030eee0e6c03a421b8a5a15e435a40898a5a2bbc1cf808883df10bc2148830824b07bc092417385361d8c73d41258dfa3a82000c173024a000454d4215894e306a0fdc7f3199907d673983c713d617f20e3c93f128225143a0846a8367018c16240d381a628920d7c7010e061df43538799063a159c08b83810b8a08cc0808497001506b63be8bd514b906ae26086330e3506963be81a5063a159425f86a70b8a0dd439041a58efa068c0d287990e262eea0d2c4bf0efa32b452e87190b49068e3be810b0ed23df43cc418d86720cea0c4c33f0f81051e12e82b706f9046e0298b8b06b504461f38a1a804f009c4a340e780ce157c08c877d179e16fc07383610f6604164fc8a2481cf019c12e837d11e20ba4849400f801e04443108a4901ce0414609869b0cd63ba404a814709c9044608280e70c4229243338f2e820b039c77483c515f61884747850122aa292433581111d9613946ae8105001e0254526811b03020b7c3aa89728303060416e411b8c423a3c28083c501ce455452481111d961394774800f012a2934082874b1e6a19ac08d90ff1e5e166c477411b8c423a3c280800f1e6a04441e2915501ce292476584e51dd20254526877f00a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc46388c3008600ec02480ab15ca037409c402f805e009400380571dde2b9404a80751a1a23146898db880eb00bc01280430076012403a8915200e0cc45f24075812a015c5728eef00ea052c01d8049008615e40748c5f120d025602b8ae5004a233c02b8ae500ff00ec024804312223e6462e407d90560222017c025000e00ec02480ab01ee037c0178057005201d60038025007600b480d804900863bbc00180a51186203446788c506623a34769872b1b5e35a416984a3111d015e0038025018100be06f802d000e03740a64025804a025401b80c300ae00ec024802f01be00b44e881b51d5e0342017c0c300ae009409080950086001c02d8f770292009c0b2807500fe248c4939059005e01f203fcb6300fd059601282bb012a00dc31c90b30379052615d813b02f904862be804280fb2dd40c7826f007601242be84d309f61a3c1ee83e1103a24944908c4104d61e543df85e722de0522012c057018602540128007005200ec7a280490e1e1b2c514848e804b030c3a18027012a015c06f8043000e00ec03e881f1dce21f47af80251e8d025602b8095024200a4157885501ba059406f83b28243025431b8057057644c475889d902ba03743b38164812b00a402b80951222010c0038121226203744998f6b0273009c2968b0e82430abc02b8957000e0484016803f0f8624ca090c0570186258448880df00b6410a04ac121004e0254013821b0085048602b800704ca1d0c09c87c2812b142c014809502421404527863d0186016c02b8b75106504860618935121224c4456816501be016c8188936812b00a428580c3226224d40b280df209224da03ac0dd004e010c00380950af214b403a8937021a048204ac04301ba009c2bc8007032602545d84193926e193c2cb40c380ae030c06e874102cb001c016814da33600fc01d804913f62422061c0290186001c15787410f8503a63608db881871d04016814d0076012402b80c322c62e042b780e90281053602b80070f0a00dc06189d101a200ec024802d05ce010c4eb81418e8e009a068c911120e243c1ee802922822792061c747005a010c01380570076012400380030e1e134c76989f31b6a241a044c7c50a5e145a02bc0c300ae037c0688027008615f404489370a5a1b7a044c057008600ec0248089121200a45198e6f115902260a08089006a28cc014408981a2009c021862b0afa02220a0c05701a2009c021857d223614b404a41218b3a1664296864e81a31d0c061c057178e04e40038121079e1e1479e405790be030c02b8747000e010c01d804902fa1d0c7e7805b005a1e14628832f1fe1030e02b80070186187c3a1878520a600a202bc02900ae009c01d8043000e01241578c1715ca1d0401687850a622cc47ea89fb00de245202bc05700522b941578c1715ba216442e808700b6010c068890f1166256c719892081a3016c021857d000e0344823810d029a050445c8a63124d0536336832e81a3010c48989151962241a02bc0270052030c30f89fd007610cc5e283d31e39010e02b8139000e010c060c03b170d015e02180070076012402b80c112a2037c01680ab007e000c42f892f01a21c3a09fc0031aee00b2060c0430182001c48688b100760124123894b06620aa442b88e306a6232c16f8ac5026e28a40cb40c1800e00ec024890d0662010c45882a910521774060894d027e254465d824715ee1bec1a98e1b1d52115c173856b0ba63b7c3cd413f800e03044a6805701be00b401f8003125e03463e18c8a8183001c021803b00920304068895081832b0c30f8007121a010c45886ef0182227448f4057800e015c4a68727121a010c45882a9105200ec024813f12a2091c1988cbb0c02180c57b86fb06a605bc23c8457109a1eaa09fc00701be00b401f892f00ae25343e1891f09a60f74013887d1a41015e02180070076012402b80d183fe02aa02bc007121a010c4588951055200ec02480570c3e252c0688741005a0b9c5ce40d192a2253c02d903080af001c48680431162254412380d1129e016c02b8a110059015e3a1805681a3001c39c87410f09015e26980268087001c01d80490086015c06f802d007e24bc09f839901a200dc4e880b5119504fe003816481a3001c4a5805701be00b401f892f000600ec024890d05ce010c4a688290732247c1ee83310eaa27ec5e286890d161eb4068914314fd015e02b82b50086001c09f8f910f0a2eb209fc13f02971d0c013413f808600ec0038057056a25444a68b63123e190c7778d231eb226cc0b48a3b129627640ae876680af001c4714043800e052a012c03b1cde0122003c01b007e00ec02480251212010c06388c7000e217c02b89371ff224c2003c01b007e0374499802721fa006c01f874f000e201c6a740c78036029601d80a48087006c01f8025007601240218019118d010e012801b007e22b448482a9003600fc01288ad0076012448482e70662010c42f8c99126d010e012821d005100960218025145a00a2012c043003627b4012803b0092230c757801b008627b401288cf0eee090446284ff0e6e19ac1088b63004d010e02184ff018e201c09f803b0092006c3a784ff0086031c4038e6d0ade44c401380e98e9e41645e28b631ebe3fe44ab40c78086031c07480f795ca00a2063c04309fe2b2c014404389fe) (q (ReplayFast.packedGroup 6 0x30e00182c08183000c4b740a580061dfa051c0030f050256001897280eb000c49440718006142202dc0031271015e00188d48093000c32640458006259201fc00312b900ee001864a805f000c4a98973127215044fd802d8e920c6a014c689176900960018506803712ec20f401980063c544b54009800620f4481896b016207ba003c0030f0201c2001c02900120064001802507ee00b435b8add000e0ae401d8ae51b0e01d442e8063007e1634013801b178a0f4c1218b8c805b0064004800315ba001c15c803b15ca361c012807510ba018c1c3801b0e8200b401f8027005e20a44a888b11296134c33f8e1708e21eac3ff8d0b1c1d00be01d800300320024572802500ea1d04016803f008a00bc254867f116620b406b402f808a00fc0138007003200ec3a0802d0a6200240018add05722b9403a885d00c60e1c00d80951072256c269868b0d12012439685d1005d011601f802700761d045da802c807700a401f803b00ae1d3201fc0090032000c00d80071b0e0ae43a1802d008a25443a3894f005201d475a803e808b1d1c02280090032000c02d80750051016e00d80070e8600244b4802d05723ad44ad4045800e1d0c0168019004a0024001801b0e8e463402d80a3153900fe0038743005a002400c8d87004a0fdc00180fb0815000e001803f004d000e001802d00ae00a2001c003008a255c00d8963000e002400c8d8700de2532022c003000e002400c8d87129a009400d896301a20114016403f8006006c4b18007001200646c3894d004a1d0c0168f7b045d000e012801b07ee00fc0c785ff01821924068802d018629ac00380090032361c00183dd0149034600c8009000e1dbc18c80c78e661312061c5ff000e002400c8d87003632ec01280031b71030601285ff0036001c00480191b0e367c0168003018232ec6dc40c1804a29ac01283dd000e002400c8d871b3e00b4001801b014b36e42d681f8807f009401f801b11720254074403f807e00240038019014a006c2698ba3004d012601d80491a721d5a052c6390689025600380090032361c09f4057800e002400c8d870362367a01fc025000e002400c8d8716c629fc01380030e8600b200dc01b01be00b4003800915320cd400c401b800e006400482b903fe009c6c380df005a1de45c0801b129a00a473d829b025e015a00dc02716c6009200cc019004a0fdc0038009003600fc0ba802c8037001c004801b004a00641fb80ea803700640048007003600b46cf81b111bd006e00c802507ee3eb400c802507ee458449b892f1042002401d804901ba1f2c2828e6d115a00c46a88c230f150066014801b007e00644568009000e1dec15c803b009202540ff8b31126e24c4582867f08ea11c405287471d6a24d2052c8210eaa0bc4177878b0f5607043f840958012087400cc01b007e1d3c0038009215e18b469b90dd1a9d002601d80a50036006401f8095000e1dec00489f51efd02960148007014a00941fb80190a0a3fba052c0190185025600c80df0185006600480f7003101fe4c28768803300ec0688b868013001c00c8009200a00a2004c0070012037400c90dd0076012427f80aa803300243a380090e8600b401283f70076012400c8fb88013001c03f802507ee037c3a08fb9004e00ec024800921ca2dd4622400980121654060407f805a0024013807f1da6009203fc03b009202d44674009804e009400480c7110e160c06c400980120094465894d129e0f7458e803b0092254406f8094801301fc00380a5018e002446340d18012001a052c03b0092232c3a08095816a00b203fc025007e00b400d80df00fe25444a683dd163a30e203fc0270a5a00942bc8b0b007e00b406f801b0dd50096003802500fe246c01f802d00523fbc00d850480ff009403f8029000e18dc01d8049056635144e783b3005a00fc76480a480ff0094014810f024200ec024807f012a02aa03fc0d1024200ec024863d00fe1d3c00d80aa8243001c08783d10c7a4452087c0d1000e190c86e89cf00fd034600382b31dd603440ff8a33079d034600382b31dd6030e016803f00760124052c0b5118d025600385030eb101fe016803f1a9d0096003802500fe247c004c009005101fe003803b00fe2c6442c82bd05722e1a03fc501000e15c403f82b3005101fe00388530e7627743bd8f90804b00a40128595000e1404159803b00920e6442c89c9015639ec14c829b025e0d8c5624025800e00a4159859500760124012874318da273c01381b109a62314133807f18e2248a03fc8c5000e037c493876f21f62cc44558ae912410096014802500fe001c159862d232e05fc01b836d14e501fe012802d000e00a415988f3124e00ec024810f118a01d4490867f176a3ad43fe802680eb001c1598c190c3e227c77283c708ca050c021cc6b07da2c12012c025005a001c01482b30b2a00ec024804320b20ddc0558e7b0e8e0a6c097802700af3c445624043805a001c0148d45124e00944558923103a00ec02486c1021e23144018d99042a351c01780270e8e4124492402f8afa00ec02484d30a622802012c02d000e00a4159803b0092437482c813b016a2312003c029005e001c01d804900ae03740138ba9004a099c0218c2100ea01fc296872d06a2172c442405795ca015a03acc5f1211009600380251a1a) (ReplayFast.packedGroup 6 0x1d1409380950cde19f43ab82fb0f3a01043d787ed012200c40f542c181ba04341a88e9b058109b600280d902a2037c00480dd06a21174136831b06620b06154810d1d7620bc65f835505ca0b52136c009007e117411d808b000a03640a880df05521cac06e80d106a219ac3a2809501460a8c33e87510a8e1bdc1368045001e3334440861d05e909b606c810d06aa0ccc68c878a8477015c0a880ab06361d1416741278cf602ce3a28094811700140a8805b0116015c05580dd01b234c404480948117016c39480d101160a8c06080950ce619c4179408b801200fc02d80dd0e5619ac045861d0bea0e7c09380b30129049e39580dd09be14b40a5408b8dde016c00280d902a2037c15480dd021a1cac004835101160d540fb8e9b06b208ec09382c105a9049e2a0857f161d022e022826f00b6001406c80dd01a20d44198831b0e8a0254198872b0a82138404586cd04da049c55f42bd8c6607c6506807482a3001406c872b001200fc06e866b03e20a8c31a815100b634c42a0805702ba17e41cf84de82a3002401f81f1054619ac0408009007e07c415182bd0c6a0344335805704d20bb40a8815b05ee014c1e385f485ef0d4406586cd0f120e1c2ef42ed8c6a17da15ec31b008e099c4bd805683e3002401f866b012a07c43a2831b008e099c02b815d0e6641f403b8f0719b507c604a81f105da015a0f8c05b0012025400280d901ba0434394803f01a2057417b831b008e0cc483e82df19b60d5c22581f105790bde187907d008d0bd60af84c285e71d1415e831a85db099c04442eb8786463a174c6730ce21bda16ac0410fee1a42002c005008d0766126824900a6057c22181d914460dba166c2ab1832227c1e382c589de2cec038417389ee13cc1e28070800b034416280950cfa1cac06e835102e614ac002805704ce09a418d82cd044100160b982c5012a0a8c004803f01a219ac15582d50a9a306477280050c3a0934022827d1f163b6a16ac52b012a1cac3948d2f00b505ce16280950546002401f80dd059e015c0b982df062a3bcc18b82d300b615043ab42d3878e27ac5cb42cf81a2025433e872b01ba0d4413382690636088429882cd8af20b340f78512859b2e2404a4173858a02541518009007e03441558e870516055c1668173055628e413e41738cd60204155835104420c6c13582cf113e0b4c0318b0502e612d436e861d0e350b4e69d83bd027e39da166c009007e0aac14581571d0e0b1404a82a301a20d44335857b04fa0c6c13582cd059f032c04986cd070e1e22166c2ab05163a1c06e889f059a016c2a090a0859b055c0318ee504861c546aa42c58e56002401f80dd01a219ac3a2831b04ce015c18c8d7702960b0c3b4877301821eec06a8659059e146a161c19902be057415583190ebe1ccc002807f08da17d40b9829b0c3a3bda004c5dd029a0024044418790ea0d040c380e9052d0afe3b983088013034433b86790bba053400482bf099a312a15fc2bf01a10b062a18d5e857f173415ec72b01ba0d446bb814b0a5a0aca004c5dd055e0534068866b00b600243b9874506360af43b48b9504b60afc023826700ae0aac03f42bf8bba05340a584ad01a10af63a2831b02960c6402b84d30577099c62542b98e5a135c16989e305a100262ee814d0012052a0e6c04500063a62058cb0f01b900262ee814d001202263a2831a801303741a880d10cee19e400485790d9e1b44058853310fd002606c833101ba15e406886790cee19b42e683510012199415c81cd039e14cc04487a1059a1f445ab810d0552430a004c0d9066203742bc80d10cf217341a88659057635d4004850f05b209ac0f7400981ba15e406c833105760b1c28a800918810aee395851105b10ae63328513039e135c03e40b18d9e1b443298517016221fa004c31b04d60022159c2b3085e144a15ac3e1191d0ace39686f104d620aa157c0d1018219b401f42a381a219bc060419b8e561ca433182cf0a3106460cd81910d4a11fa149c2b104ba21c44e5838284f7099c13d40ef8a8e03ba0dfc61d037d09fe285859284fb142c3a642658a1615b2131c50b1e61004e285801284af142c22440c98a160322013d05d004d02fe05f8026849f10fc013424d8ab2009a124c55d004d02ee05d8026848b156c01342438876009a120c58b004d08e62c48026845f155c01342298aaa009a113c553004d08962a88026844710dc01342218e96009a06ac74301a906fe34981be843f005453040a7899e029a073c2b701cd08761a883788437013c4284215809e31a20cec4fd0339060e31a8f2a811f133c0c1401d803a023a108c63309b5007e00f88668043008443241958c4e06520ffc775087107f627e8bf683f30e5c20341f581f23c4a0f3cc5316f9077e294802683a740cc06080d1133600fa001c0031a81067e001819e8367000c0d941c780063d5206ac00301a907160018cfa8383000c24141bd80062a520ddc0031e1106c60018c0a8327000c372417d800626220bac003230505960019168829b000c89a414980063ab20a1c003076904fe0018ea28277000c817413980063d5a097c003064d04860018f24821f000c0ef40fb80064072030c00300c103de0018dbc81d7000c16140e980060b1206fc00311750376001895281b3000c48b40d780061e1a068c00312d5))) (q (ReplayFast.packedGroup 6 0x402380f5023a29740cf421f843e3f64104897902c10476478877d097e3cfc2e281a5023a0454629423180020c142af8010823b23c43be834f034a0c7466c86ed097e06b408e8373052d067e05a809482e7136407a8047000219ac0b9805706320464779814d033e08063be85c502760dd459b419f8efa089c2368583166a0324520871b04aa1bb20b9c173063600442958a8282e70b7c07a80010cd6099c0b9814d10da362c31a80de82e7136416f877d063a12fc2b285bf033e362c06f40f58002011c33580f502e605320f5c8f1070105ce3a2831b029600fc3be817311e20a4c13f80df022a285414c80570542099c0a28279161a0b7c6a5805a82e71d1418d877d0972424c24b825d0216037c8db876900ae0b7c0a28c5881eb0004023866b01ea05cc0ebc77d098218cc69d872509ea29720b9c77d0296134c2ba80c9195a075c2fa85f711e20a4c13f8fd9022a472456c842a81eb025407a86330c3a01140b980750267287406840f5808e19ac000877d03ae025407a81330016095439281190b42015c00881dd816a0c6a0ebc4b9092e1c6a099c0450efa09048e481ab02072d8c03a40f58efa28bc02e811513d22be475983ff0bed032630e80f481071df43b480950636020c06488f081070c6c041877d0ed20254081800b019312e47be889f0259020e18d80830266002c06484b91ef904ce3be8769012a04541bf82ab025b02d402b40838efa020c08a80bb0e09020e3be800b09723df40298b6704b604ac1be86dd0562390a008c2210cd60afc023814d0002020c008411d84aa08c43904083860a12fc3be84d30b06020c12a8b15148203d6022863303ed020e18284bf0efa020c2e283731471020e182877d01060dc451c40ad8c3a28ba041c4bf14821c84849861d0dd9004600080470cd60afc0a683370efa03440088381022e0454041826302660b72041c3370efa0df41588381022a045c04180ad1f8a12fc02981d7046a05a438e861d0c66011403a85d31bdd02b60368ecc81070cdc3be828100161b7472140118002011c33582bf029a020c04a833701a20d4412e825b04aa07ac065883703ba07ac08b825501060cdc1a8811d1cbe080400580b905ba03d405680110bee17f4275812c84031df425c8f7d0aea3b3c24b8045035607de53f807483d7020c12e825504b60cdc3be8053097e077409982dd04c603fc83741dd82c233347214083866e1df4155830313e226f41bf837d051a057c0ab811504aa077416e82210026020a0ecc77d048204540d841cf897208e42e241518bb205420e5c4c1166d0716270805a82e70a8c000877d036a03441a8866b0d6e000c30e871d0e36096c25f880500a6032c36641719506015a0a8c5db003904fe2678ceb0e5a176c32b882b05b104c602b827b063504b63be825b0e323af45cb81170b91024606e8b0f01b100265ef8c9a800b03a438640018012000402d8005025a00fc09880c1038e03743358aef073e463c04841318012000402d8005025a19ac01f861d1b4904b606e85410a5a052c04a40ab82fe3922040cf19008d01f616f82e1216e015a002c0d1008a000402d800515f9007e7798b59113d0006004803f01a219ac040807d012a0a8c000801f00062cec03a8a1d0089007e007861d0166007c12e8b9b12f2011a00fcccd0636007c0ab80aa803f18740598881063602ac0318ef31d0e011a000c07d012a0a8c0408009007e19ac00f800081ab333430e913d0262444402980b905b9007e30e80b31102003c00f8046817b003c440861d0166007c30e85f5199a003c05e8fd9233e2c0205ec06d0dba26b430a401f860a333430e8337141e087c05682dd013e02f4629912b00a645cc243898a800301f404a82a30102002401f800501ba03443358045000603540e3800103b20b3402340018cf619f41a88057179a33a463886cd0f461f9455b801f0ba62afc76f81710001007e2e98351003e05b4096860903960f8c62640d599260112059c3bf0be901f63a2808101a2002401f80dd06360544022851f01821eec0a58579016619c433980d50cb201f2059c009007e19ac068808101660544022851f0f76030409f83c7073e0c6c0a580dd001e01d41a884d70bb210bc0b980df0116014c065839501aa0ba41ea820082e703740078d8100e904fe01f800f027d01f61a8807d01a905460a580050213324c06840b38636002406e82450af22e540f1803f0e6614ac3a78351015611ec03a8b0b1946042416a4091961601d2045c623217501f60e7807c8103020404a8009007e037433580b300ae1d1439981510636035c01f808b01b20cc4086835505ca3a6c04840b382e60c6c04080b282e7036462f80dc81231bbc1a8809103ee0b520a8c0c7088a336c1e38a130389024606c803f01162d5a040c0d9001200fc26c800501ba03441a8866b0546024429587510a8e04340a88057011602020a8c151010e05ca0a8c82301b1049e110831a8123034415180d9001200fc26c80dd06a219ac086804104de022c3ab82fb0103049c048808101bd049e59d8074812319f433d879d0f5e00c4048408b81b2011c154897b01bd01060a18756800b0024068800502a2037c045823b04da036406e810d06a20104198833306361d1409380950cfa15fc2cc404184de136406c82a901ba04341a882c10636) (q (ReplayFast.packedGroup 6 0x1d1402ac14b0636134c0c5403b897201b43b887690e8a336c18f843313de03c412f803b212603cc3904027800a01143358001002205343b880830ed2009c376805500ea000c099405589821c8438d82050c82097a013c005008e00040a6866b01061dc43b4801100d2009c02a805d012e05ec3b88cdb055a12fc1158296812f19ac3b8876905be03643a2805700b60234152813080bb1dc401f80d901be00ec078831319b60c6c42b805680ab1dc4260806902e21da2013c001029a052c002804504fe134c2c1809703ed00163358001008e00440418101029a187409f817f000a0134665815b02aa036404a806b166a2dcc01380df00ae03dc09b80d101ea26bc18d402780d602cc02a8027010a077c0d9827d02920a62013c027013e09f202ac24101fe01740b5827c800b04fc3358001008e0044080814d0c3a05fc002808300aa2cd405d888100a603940898ad9016d02ee3358001008e0044080814d0c3a04fc0bf806b01b2025402a8b3516e6020c06880e515b203d413e824103be02ec8bf802681eb016c110853701e903960358b730c22039413e824103be03f414f40b7816602da02ac61d02fe01a40358b7d04be1c7c260805482ff314c5be8b41001612e4894871e827f0404886814c81cb0d0c14f4005820205343358ccd0cd600040238011020205340418b350412187403d806b16e600141de839700a625e430c80e51b8239cc13e824103bd00161048b3500f604d430e813f1a76103c029883f02ae2dfc002413f80d60f247ed8be302920a0c14c407b8c3a314c5be9173168201ec7ec83ed1df904d630e8191110202cc6668209081e014c8cf8c77141e20fc0bf825f0016314c25c871e8203011c0418011000219ac3b88769027e040402d87450296067c66d831f0bc212fc10d88810346069414284f707763f640d682ad026a03c20d6c00b18a635ba09ac62900d23bb412f87210c1a04d4732829e834b0a3c40485c5177e09fa0d1c31f0506068c31491c283473bd467c419f800219ac080805b0296011c00880830ee21da409f874509a60c6c0c5861d1af6064410f8b348317015c13381bd0e590406041866b00021dc43b480470bfe0044080831104120c7c102831b1af6015c01f818b01be01845e58629227d062e42b80d8820319ac04180010ee200443b482df020212fc1898cdb0636015c1338c7901b103a614f829902fe03a2080c66b010600043b8804703161c843928c530c1a29dc2e28101053d062e335800100221dc40418769027e011c0c582530016067c0808a88833f171407c8a88831719ac00080110ee2020c3b4813f04be01a40b8cab11e1a171209fc06d09721b74390871b040a18a412f411d899e023c15940c98322040a04dcb9f00e9020e041809b0192025402d852b0022036406880f513f6049a07ac4cd06a2160c4fd875705f61b343da899e8193016c00880d9000203441a882291716159c3a281e30636160c19880c900ae099c047813e8193016c266815f0192134204dc08300b61334295800101a20d440a6803f037a08a433b86790b061d14159831a810714ac00880010cd608942b08ebd029a064403a809501b22d8c53d804500ae057c6664055966a3f648b940118002015402d80111d7a096c0238561029a158c112866b09a6160c064817304121342008c05500b603d400080470cd6004404d811d067a23c41b0836b0972352c7e2814d0922111c041411d8002026c08a877d00aa016c07a8e5500ea04740d2814b18a605665b18044823b0474000809b022a1df4008831b008e0564005825506fa067c155805682b304743358001029a026c08a80ad0efa004418d804700da067c02b82ab1f46051c0c5829c823b03443358001029a026c08a80ad008a174c02a805b01ea1df472a807506ea04741188fc4823b000425c811c813703d4000877d0022011c33585c5035a12e40a6811d0efa171425c88f1097e0e0412a808280ab03d4000877d09b201540d8809b0cd600043be80550ed2053407a804700220c6c08b84d902b2015c08c889f1a7604ea0acc77d0ed2067a02ac09b09b203d4000877d008e0344295817104522e2c267825b03ea16e40d1805506fa0aac02b808d0389015608a8c53008a174c19b833d06ce0c6c10080570332056402a4201899e30d20fac00102e22e2c12d8229099e011c295809b0efa2af40f5ca8100ad05ce3be872517be16e40f541718a56026c000877d008e19ac0a681f502e6187451788f1022a0dfc155817083eb026c00080470cd607d403a80d1008a174c10082310efa04ac5b18235844e08bc02942018efa12fc25c85b911e20e0412d820100a508c635b8a0c84032d8c11741f5829a00043be866b098218cc0d5872504aa1bb43358bfd098214ac24a8da3229d026e26c80f500021df4335811d0972026c100813b0b8a05340fa8375063a291c0d280f39fa61244239409b8cd6000407a84d9023a12e404d80f302e601140018231057a26340a6423189721df45ef871b04ba096c24a8053044e11b42c1914f160e01d20b9c00109721df433586dd02161c6c30e814c813703440de85d304020114079861d199a026c3c9411d823a13340b9411d8002016c08e83191de60c5c18a814d0abe0b4a08ec05b04620c6c0008057023a15840cf411d80ae016c118831b0cd6) (ReplayFast.packedGroup 6 0x31c16f8cdb063e0c843b284bf0bc20b4c03a81bd178a0f641eb821d06a6197c11b8b2e818f1dc46a580c70d521e6435380990c8e0a444d4820a80e3025c06c80dd01fa01c40608001008e036406b87bb018e00fc0de8af70203037c594907c81fb0c3c18d82df16ad01c603883f70dde037406c810d06a2025c3a2831b029635dc19884d31aea35c45c9859d16ae04941ac407180ea03f401f807101ba073406c810d008e025c27980871466298c06f40fd80ea037406c810d008e025c4bd80df006229a407e409781b2011c15082a901be040404b8cdb00a6026414640978542011c06c82a901be04045ca81050216025a082c04f0542011c06c82a901be04045ca8113146604141458741012e067408487450ed20a6414d80d7086605ec0d381a1097a3a7a084c04f0e820344022803f0f32030435c878c820b011c06c82a901be04045ca82a10eca0474275810902090476187831b009e0a8402380d90552037c089803f146601142e58101172a02a404b819d01ba071c2ce849b08e6109c51980450212018c3a0814b070e034400089bb043a198a04bc075008e036415480df1466025a089c2a901be38fc0ae90b70132304466d410b851a13dc1e08cda821305dc14d41078486018a080c31f201103de2258107047d0336328800106a21974066865e81b7269402d408b823a072487a40898ca2022c0de87450111022e02387450636036c0228b8b0d5235ec30e808b026e057c101820901be015c0b9826701b203dc170827881b71d142e980898452158402d8b8b03c614ac1a880890635029e02280a71f0601d2053c0450ca2000405381010f32045c06d805b099a31c4328800102021a843538f5d03fe1d1418d804704ce015c15591c31f4904060ff80df236e075c02b8b17007d029e02281ff006a13043b886510002174c29582290ac22e2c4c6810b03c6096c35481d7007e029c2da81010dda08b410781371355040601f86510002125420e80f5873e2fea053c05b099e19440008351070203d42c1831b0e5a09ac05381ef033503f603884f281eb0cdc02340f38002034403a803f136a016a04ec053051a009404e40e5836e06e4320803681771dcc1b089d3069a1da4234822a816f127c36386f2816714dc59640ab844a271a03bc00501be003c022800101a2030435c81e1157e05b40b7806190060702002c00f00c218ec1e2897500ae1d1418d8005029501860308077138e18ec1e2911f012a1d4c06e81210a62088203bc52b01a20304596809480c318ec1e28974800b099c0848044800319ac0008047000a0abc151809500c2016c2b080c10e8a0c6c05980b700da02ac06f807709de373469383c714ba03642198d5b00ae2be4031407781be372403a856100ee015c6ad80d900be297205bcdc900ea158406080f301be02dc03b80571ab6036452e804f00a20f1c07285fc80ef15848db80771462036205bcdc901e6037c2b080c109de373469383c71fb2297406c8d5b00ae018c0c28adb0dd2018c7608d1503aa3c12059cdc900ea025e0ac814a80c3034400282a3012a018402287450296025c18d407d91e20c6c2e9807d186a0edc02b40978b0603042e984cd0ce60d4405b40898b060472030c001000a0a8c04a80bb00a2013c3358047055e018404480f301be01d426680d10182385c05985fd073e025a079c9790c463f642fa40b3826e03040c780b301cb23c408d8dc1053d02ee002866b00020abc151809500c2022403a84cd017617f42fa81370c46037c0728a5d0a562e2c0af81ea81cb02cc06040bb800a011c15782a3012a01840448075099a0304068839f1fb225e478e80df0be2385c04bc74501ca0c6a044c6211e3a020e1e98bc50295018600282af05460254023800101a219ac0368475012e02ec2ff83470c42463c055816900c20f0c04482c7018219c433585f7026e03041a880fb0d5a2e2c5268a5d0196020c06c823f032d02ee00282a3012a02240688045000a0a8c04a85d3099a030433983510296160c05bc11d18e221f429c826b07c21e2417440978cd6011c00282af054601b400080c1012a025c05580d101761d1406f80750cd603cc2fe80fb026e03040af80b681e70c6c06f807508ea03041cf85f101cb1334338867306a2052c5e283d701e61e743d880e500ae066427180d9010e0a443c882df146a048c13582b881e714e426f40e584ce1cb40a884e2817701d4060806d012e02ac06f85f7026e1d1418d80bb1a12015a05dc0c10d5a02de5c591b7016728d406c40ab8c4602aa04bc07501a22fa4022408385520a9c06c91b700ad01f607d8abf02d23632013c07d1929001600280d10cd6000402380110106009c01d8095008a03640018097016602ec05b805a81770c6c0c8809e816f01142e981f1012a02cc18d84c10c6602dc1e9914f073e133474a8220816f21f402240b3808a174c1a88a0d00ea064402d8ce516ba09ac36688030f11025e04a8351016e064402d84cd012e0c6c0dd80b30a9631c41f08f810d99025e1088143012d02de04a807507ba02cc04f831a816702d430482f900ad027e03a806987ba01a204bce39044101a65e282208077034402285d30ee21da43a2831b0296017402d84cf0e5a099c01d405d8192011201dc0571bea1fec03a40278cd600040238011010600140a680270076)))) (q (q (ReplayFast.packedGroup 6 0x3340f34009800a016c046803f012a037c1538067063638dc110400580aa0024002801d0116011a00ec01d000a0c6400480550d42075c55591b6800b0074004805502961d143a0800500e237242b0805f08b2297406089f706a2037c02b80d1063601d406584d31c2e0a9c1338c410bb2176c64b821d011d017e004805500e21584002805e80e3015c038852b1506016a038c07100ae052c02d84cf0e8a0c6c133874101a201fc638804480ff0074004805500fe27dc3ba8087004a0852043c05b011a001406f82a700aa052c26787450636099c3108c9080ff016c00280df003a00243ba87450636099c630876880e3002400e80550e82001435081d701a2029c0448d7b0c3a3d748cf816080ab011c02a801d0e8206f4000803f16520662033c145142d00260048046804f019c0684009803a00243b9802706320aac038805b010e00743a08011033204dc0de807f007e23c453c8075133226ac02240878d420b0c3b4407f803a0aac0cc83190ee600146c6837d04b634aa03ec2ab13322e32038c01d06321dcc60c89de804f002400e8027029601c428f804503da040a038c0dd0296016c612805680cf01142e980da804f1d0402b803f037a002400e8741000a037c0a280110bcd002606e80090e8203440608001029632bc03a8027003a06640ab8e79010e0aac26980671832018c007889f0e8a044403e804480cf134c06e8ad700b5009e01f801d0012066409b8741000206f42f34009800a1d1407d4005800a009c0788071003a001401386a10c6a38ac5bf87730e8209745ef814b0012019c523831d04ae1da407e847b04ca028484682d680e3007400280270d4218d4715877304ba2f7c15888f106fa29c418e4067803a1dcc18c82b713ce051c41d874501f21e6405d801d04ba1dcc3208a47063a01fa013c047004e016c00e8741037a00fc0338f190089019e00e82b1099a00143a080d104ba1dcc3658e9900ea1904523831d14b20e1419b88f10e5a0c6c5ef82670f3220ec02b4027808e0074002874506361d040de82b11e32029c013809700ad009e00e825d0ee60c6403386a700fd00160238027003a001435f8044800b007401383b700ae1d0406880050ba6052c3a2831b04ce036a01dc6bf008d00160138741000a034403a807117d20302013c741004e136408080d100020304022803f06522afc0e98aa303c2086409e40278182040402286c1007e172c02d84cd0e8200040688027007e040402280470b961d1418d814b00b6133400e82b1007e036c133803b00ad009e06e81e5004d0406040801c801300743b986a1001103c600e87730c6a1d0435081a90a1a03c207ec01d04ba19043b98a47063a0ff46928769239208cc80040f1803a09743b981af1a4a38ac11984bf063a169452e40a7803a029c06840cd822a0cfc1c14091831a0e02002c7410009022e045801d06322d3a047c78903de0ba4330408b803a1dd418c81990556057c5768117023500ee00e83190e5a4284145852b026e2a7c8db4037855a3a4200ec14b003a037401b805b0a5a15e4048402781ba0d440e38afd1a3230c464790f50cba0f840948430803b1d0401b805b0e8a0c6c00e80450006052c2c184cf01a2174c000835101161cb429c826b019900763a2831b01a2052c01d80d905c2099c01b805b099e0cc40138583057600fc3508b35073e036c2ed85d909c60b4404781c9003900ee013804700ae28cc01d803f006e016c3a2814b0636034404480010ee203f43b48cdb01e2189c4da807481fb28cc01d803f037a00dc02d80d100021dc43cc80cb099e1cb44da826b00ea033426086270d6e212207bc02104ee17a206bc24308e500ee4dc81f2804f035c01d804701ee1d1401b80d900b6009c1ed80fc81ef011c06b803b0b2a1d143a080d906360cc401b805b099a03041a8800101a21eec08080450ba643d457b8c3519ca037c02b82c9216e0d4c1aa8cdb1a3203da080c0d906360cc406087bb000200dc02d835107ee1884013814b07b61ab406f8a4d048e032c37c835305c62f1423c8100804f0c6c06c8057004e03ea080ce19084103f615480de81af1d043a2803701ae016c0de80571f4e0c6a06bc745006e035c5ba835101b2000406880c100b600fc022831b15ea0e446728c2b02fa09ac3c740d781b20344060803f15ea037c519804681070904005403b8e82034401d80c10d76036400080c700ea2fa4038c045008e020c4bc403b806e00fc0688075018221e402d403781b21d1418d803700ae0b84198803b17ca037201dc0710e82011c2b080d70d42352c09a803a81af00dc02ac7450e82015204bc2671882052a038c07109fa00dc6e687450636036402b826705c2015c043882280e300dc06c80470e8a01c418d8057018201d40a58b63178a356c02283d312f2037a038c03f006e036418d833100ae0b8413380c100ea0a940a584d3178a310470b83d70ba21e7c0e040378e8200dc2b080dd01b20434122852b0af2166406e403780e2011c06c809701ae0c7c190819d01b2011c04b80d701fa06f401f831f00ea00dc060800101a2036457a80df055a179c0e681371c8d03f666d830f0d560f1c19184f681af035c0de803f018200040688af50201035e3dd80c1000242dc063caf701bd025e038800101a2011c06c80970ee21d140a5831b0662) (q (ReplayFast.packedGroup 6 0x157c18a87c11f4a3a1c478815309da0944031401580121df472a803b002a301c0fe8ef31f6e3a1a005c00900e21df412a825b010608d402981b103b20dd4005822303be038c14640838472020a050c26b0381027e5828008811b0024046861d010e22040298099049213dc1df8085030a2d945378eed1a29027605084c2812300244d085f50bfa334475e84f709de018c44c8287051210f42dd8d54811f0024155808f067e0dfa047c0090c3a3bcc53891c10dba2c12046c61d010e1b5c2de8cd31a7a21143f984cb0c2d01ae29e806a811727a40044065801201945be405d8a7a0172044c0090556306436b877d02321c3458a812b1c4e076c0298063087a19a2043cccb001101e626086270dae01e465e808b220a2daa00ec08109fa007401a8195000a13f42608627044a024401d82412221007600484c10c4e13f420d8d49003a061401d8063107e3af45368fe300f10096004877d1e32022415580251a760622040ca33001101f603e800880ff280c004406b85e21d6a003c00902ba0f6c71f85fd09d6001a024c00905563064024889e80cf01ac0334049878e014434e819d00123b942fe815d0091013e00483c7049a13dc2778a491342106406b8062809b0024027804d022e0c5c04e40778012046415584f10c6600d403b804f062e2d643e083b911e20f9c20f4077801213c401a863302321df4358889f0356072c1e18255083e34f42c0401b80e2006a02bc009078e0efc2f8805680e72ebc004407180121df4155804f022e08bc3e081cf11e1006e00484f1006a050431981190efa1ac444f81cb0356089c1e18255003611cc24686ec80d7002408c82ab18320894358889f078e2684239810709ed019e00482ab18321ac444f83c7049a0b1202fc0090556013418b8f8f216e098202bc0631df501062ba813a8077002427e80d2805b13f40734019801204643be82ab019a19ac0da86db0e4100461378009808e002401680190022017a016c02d0c4628dc02086e30635006604a803b00221eec00c403b807601c402b805b0022025403380c080af00ec03580df00e2002401680110182015c1a88095001e01d46d48b890e920a8c06880b720e201fc11e878a807700b40048221007501c6004802d0077004401d80fa80d70204016c0110182015c04a802d00b602d418d80fd00cf02cc07b402d80220114052808f005a01dc04f405f8e9203ea02ec53b1061005e1788e028023011c00b80fd0022025402b80d9018a016a00ecc531e05004600b800900ba004402f80670efa009419f811500d6007430e8ea7030a0ffc66684d100e601c4381861280bf0024008805d002e1df40128115003a019c02f833f00d6187469d8d4d060a096c02980b90302061406a87031b4d019e008800900ba03f40438004804b18746298f03168245cc012800b07da124c77f85bf0b8e1c6c07686b0802f011c00b805d00ce02341a180e8811b005c004805d0022019c0c3861d1102314c005861522e612e40c283ed1316177c02940678012017407e806718c60012033c05f0009005e004801101fa017400b8047022a01ac3be800f1102187400e8ea700be00140c28d4d017a327c3818fd90c25005e008877d00120174440861d002e019c0468305017a1ac42b18117082602fc005871322123df2046c00900ba004407e861d002e0012033c00900ba003c0088c530efa220430e8d5904ba060c4c187230cd612e4038817500cd017607e805d00b6015c04680c280bb03f4008805d001103e60ac8074818738dc04a40bf870a0e0419b80c2810b02fc04240878c3a16f434985af03f5010609680948057050406840178d26021a008c02b01ba03f404a85310012005c02080dd012a03e402f80111769008606c802100b503f602b80b5024d03e600780f880ff1b3426386f680bf16f44278cd28057025402b80dd00b601fc02d80dd012a00ac3a4801115e100ae06e80950a82043a00bc057012a005c06c80b500bd005e02280dd06a2025408082c70e92034400880030ba600ac00b87a7012d005e5e6801701f904060ee809481fb00ac37b40559dbe1eaa004c0550b2a015c01f809506a2002426c802d04ea034207ccd59008d00b602b802d016b02d404a40f78e92034202ac0dd012a023c02a8bb504410016002827c805f00140174007800a001a078c0050375036e00281928197001489d40bb800a0532053c00502710296002812e8147001405240a1800a028a04ac0050129025e55f81d10cbd023e002805703ba0252043c77d0db61c6c38e84b9010d022627e8627098202240478ebd041a081c3918c53022a153a048c2250b8203840ef814107ea2dcc277408f8efa189c04484c11a863af2038c11700e1022e260862715a1022631384fd1ffe00d46298195174e021e12a800a80ff34c406c4009800a00fc04a8009018219fc02d8057016a36fc0934021800a037404a81c7152d002602d800900ae001404a881701b90026004804500b6015c01f807f206e0114002827104d2172c02d80950bd2021c010868b101d021e002872b04e602542a584e080ff002402d8057007e001426680450b96025426e872d1b362c4407b40098012011a038c3070121019e00288ee8013001400480d9012a015c02d8f4b00bf0c6c4bf80558e920002004c057001200763be825d0562) (ReplayFast.packedGroup 6 0xc04a800b014a0034055814101a201142e9805b099a1b046b3831a801b000c005809506a2011436080a501ba00342bc8531176a19ac337868500fe037c6cc84d31376200c208401186a2133c37880cf002220ac16585d50e5900360238003012a028c06e80a500be0444006805b0a82036c16f8f67021d0036001800b014a0114360810b009e037c335869d0dea034411e81e1157e05b4030400b8182000e04a800b00061874006805b099a0bfc0238095001a002c001801301b2046411080011d5e0c6a009c04700261df4001800b001a00940698113009a1ac40568115011d004e04a800d00b60374001800b0c3a07a2005c0470026002c04a800d1b7e016a009c095002a036400680030176318c017807902ca02540068012802b0254006800300fa0594009c05b001614dc577400b801603640a08029024d002e023800d0006034c009877d00e2044c00580cd016a01f40794013812a00fc006805b01ba3b14015400d808e005400680030c3a021c00d8ebd002622040298073001e13dc1df8c77030a20fc03d86930be603b40024015801a000c30e808700363af4009888100a601cc007801509ee0efc04280e502f203aa00dc047012a004c06e800d000618740438881001e002404e866b176a0056001800d001e0884046401380060034440861d00e6039c0878046801b011c00d80150006003457c8003030a0d0c5e283d31e35003604a803f002a1d240688023002a1d2400080d1007e009c01f8015003a006c001874901a20034000802d007a134c2c18099006200e405780e1002603fc28d803309d60e5c2e08aa10b861c24309403d812a000c0a486dd07da186c14a810080730004068803f05ba070c01c80f5006500e60de80010cc60342019c583084e0e741e98bc28063032c16d8298805b018c01f802781ea13da011c52b1549007600680150efa011c062800300ca034c19b81070e1a0df412d81628037088400a400d808e025406e8015006e0364110853100190056023809506a20c6c01380d906620b9c00a80df003600fc001801d00ea00a40a08bc513f60f64011853b023d00a60b38094804f011c00a801b0006034c06b870d01ee018c01380890009009e089800301160cf447880830dba0fb412784988037025418d80dd002a037c00d8db501b1006e023809506a20d3c00a80df01ba0c6c01f80030dde034c38681c701ee01f40318075070e00c400d81410a62134c0148d751b42166437e80a90f9e1fbc6e3401b812a00fc069810101a100560238081000500360e380b0800702540068003002a016c3a480011b7d000e04a800d0636005402d8537000627ec06c4003812a00340018045003600045da804701ba01dc081401b808a000c00680150206025402d85370c6634f41cf8d90802b02540068003008a00540008bb50192037200ac0030d262cec07c800d84420c6c006802701b1003600a81410002003406e804700b61334001804500e2006c089811100ea089c0208a7e802b000c0338046801b0254578805a800702541a8802d002a0b1c00680d9008a00fc2e5874901a20004001802300721f3404b402d8442005604a8351001a0364022803f0b960c6c00a80df1ac239440198eaf13f61a2429e86fd00a900560068015005a025402d80d90c160c6a00ac351012a005400680d90636011401f85cb0066160c6208eaf13f6011c135868b0a5602fc05c809b00b900ce006802d81b20c6c013c1410031005604a800d01b20c6c02280dd002a36d406f4019812a0004757401586a202540c7831b01b2037419882e7007e172c377810d038e3abc4fd80ef08ba1a2c37e87cf0fd616741ab824b00b2085c5068032801b003401b8046801b046c18d8015001a037c2c18045007e016c26782b5003213ec1f18e511b32070200cc0450b0600fc15a85cb0da61b540508ce4801b0d4404a811b002a016c2678537063604743be8045007e030c12e8583160e011c03a8019019a003436d82b5004e09ac3c8803d0eb601ac177879c802b047408d84d30b0600b40238045006a034c00a81f6805b046c08e8045008e00b4081411d812a046c01f80dd0a6204843a4811b008a0c6c04a80dd007e1bbc014811c8243025455280d0823b02541a880dd0af214c401f85cb09a634643968bc314fe09ac1f087890fd200cc567411b808e00fc069802b02020252039c09900e50466004861d0dae06fc69e81f90c2500de0698a38801300dc0044117a16e0022089c1190011044644f8008821f3a1c004410b87b60022084c69f0011041e7d18008820b1af4004409381260022031c06300110046008830082033ad400440fd8bde002207dc9ff001103de713800881db0dbc00440e99f4a0022073cef300110396859800881c72f4c00440d79832002206ac85d0011034e15580088133026400440cb850a0022062c3030011030e15b8008817f0ab400440798cd601e40da401f8012050431080cb211a007c05f8b04803f007c00440bf896618841f583c3229d010e004870d1832227c1e384f700c6090c021403b8012306427e803b033a157c18a8fa507d22fd42db85b915d902f603686e10425005e6d08753002e14ec37e408994da022205cc00909fa034c7608177029e067412c80e4816b1b6c5368720805b00b400440158012046427e80151d7a))) (q (q (ReplayFast.packedGroup 4 0x14405e400f8006001c0518013001e008400180070026017c0888c1305d5004e3a4800b012a004c02d803f1ba60502009c00b012a0504006801300ea00fc33f80df016e11c4005809506a200fc33f831b002e1eaa009c00b012a0c6c01f80131ff20362009c141008e001c001800d01a6004c06e870d006a035401d80628027002c04a806f007d00360238081000f011c00180950026001c151800d01be2c7c08b400d812a000c005800705460114360800d00232bdc06c40078e92002c04a8351008a003406c801b00ea001c025805b0d820c6c07882e7066215242a586f7160e0f742c38ba10c0e1e2c10c82d0800f011400d8075000e01a418d4007812a004c00680d905ce0cc400c8011003a037c05f80e3000d0076005917b01b1001e00180bf000e042407d40118016011400d801100e9006e0058013001a036402286c10036042c063401b80060254009800d0546042c06f8749012a002c06c824706360b9c1988ae28027000c052400d8026003407c401581a6035c08240138282003403a804500162fa4068401194d60372006c047001602540018013001a029400880d1002a02cc02d401581a6035c08880510339004600180950016004c00680450d8202941a780490216016c06f85370b0636fc3ab86870d0a366400840138442) (ReplayFast.packedGroup 3 0x4c008800901be005c03a80b708e2002c1a880950e6a016a00bc007000600340698009003e029a008c003001a001c00580010012037c3dd8011000e034c06b8111049a010a009c001012a0c6c00980159d5e0362009c00f012a034c080803e801f00340684001800200363a48047012a0c6c00780d906620b9c006801d01bd003e003800f002a004c370809e8027001c0a0858300b6006400985d715b5004e069801301fa027c009806d002e044407480e70fe6043c33484410125006604a8537099a29540094015800e000c0698013001a005438680fd00ae0242007c00b012a0374007807509523a240a04017800e)) (q (ReplayFast.packedGroup 1 0x1406c800f0012037c3dd8af6801f001c00280d901020034001800f001600fc3dd903101bd001601b800d000a000404a831b002a001c000800b0636) (ReplayFast.packedGroup 0 0x47001a001c00180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474016 : (runProg 6 (evenMask 217) (s2474016,get4 s2474016 0) p2474016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h63 h64 h125 h191
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2474016 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3896,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3994,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1978 7),Z2765⟩,⟨⟨(R u71 Z732 71),Z4086,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1502,Z2263,Z2888⟩,⟨Z935,Z1637,(R u43 Z2393 43),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3917,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1139 71),Z1849,Z2676⟩,⟨⟨(R Z473 u76 76),Z4012,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1375,Z2019,Z2790⟩,⟨⟨(R u1 Z798 1),Z4106,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R u125 Z2312 125),Z2909⟩,⟨Z978,Z1695,Z2463,Z3375⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1174,Z1890,Z2692⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,(R Z1425 u76 76),Z2054,(R u63 Z2811 63)⟩,⟨⟨Z856,Z4134,Z856,Z856⟩,Z1571,Z2341,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z1003,Z1730,Z2483,Z3498⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3972,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1212,(R u70 Z1935 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),(R Z4068 u27 27),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2844⟩,⟨⟨Z892,Z4153,Z892,Z892⟩,Z1616,Z2367,(R u125 Z3188 125)⟩,⟨(R Z1056 u69 69),(R u43 Z1760 43),Z2548,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1100 70),Z1827,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u12 Z433 12),Z4000,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1312,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u12 Z752 12),Z4091,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1511,(R (R Z2274 u76 76) u107 107),Z2893⟩,⟨Z945,(R u1 Z1644 1),Z2410,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3923,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),Z1860,Z2680⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z4035,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,(R u12 Z1392 12),Z2028,Z2794⟩,⟨⟨(R u1 Z809 1),(R Z4110 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1531,(R Z2324 u105 105),(R u57 Z2927 57)⟩,⟨Z982,Z1705,Z2468,Z3382⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3946,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1184,(R Z1902 u69 69),Z2696⟩,⟨⟨(R Z630 u69 69),Z4054,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1433,Z2062,(R u63 Z2815 63)⟩,⟨⟨Z866,Z4138,Z866,Z866⟩,(R Z1584 u127 127),Z2346,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z1013,Z1741,Z2487,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3982,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z670 70),(R Z4072 u27 27),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2156,(R Z2856 u127 127)⟩,⟨⟨Z898,Z4158,Z898,Z898⟩,Z1620,Z2372,(R Z3210 u122 122)⟩,⟨(R u6 Z1065 6),Z1775,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3909 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,Z1836,Z2639⟩,⟨⟨(R Z446 u9 9),Z4004,(R Z446 u9 9),(R Z446 u9 9)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),Z2779⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,Z1516,Z2294,Z2899⟩,⟨Z952,(R u1 Z1653 1),(R (R Z2433 u107 107) u127 127),Z3321⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3927,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u71 Z1155 71),(R Z1874 u5 5),Z2684⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,Z1406,Z2038,Z2801⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1538 63),Z2332,Z3096⟩,⟨Z990,Z1716,Z2472,Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3954,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1194,(R u6 Z1915 6),Z2700⟩,⟨⟨(R u6 Z642 6),Z4058,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2072 57),(R u63 Z2821 63)⟩,⟨⟨Z875,Z4143,Z875,Z875⟩,Z1601,Z2356,Z3178⟩,⟨(R Z1025 u5 5),Z1745,(R u57 Z2497 57),Z3550⟩⟩,⟨⟨⟨Z315,(R Z3986 u27 27),Z315,Z315⟩,Z1271,(R u70 Z1951 70),Z2756⟩,⟨⟨(R u70 Z677 70),Z4077,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R Z2165 u105 105),Z2875⟩,⟨⟨Z911,Z4163,Z911,Z911⟩,Z1624,Z2380,Z3304⟩,⟨(R u6 Z1073 6),(R Z1796 u107 107),Z2583,Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,(R u7 Z1122 7),Z1842,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z466,Z4008,Z466,Z466⟩,(R (R (R Z1371 u75 75) u89 89) u123 123),Z2005,Z2783⟩,⟨⟨(R Z786 u76 76),Z4100,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1520,(R (R Z2301 u61 61) u173 173),Z2904⟩,⟨(R (R Z974 u52 52) u148 148),(R u65 Z1673 65),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3352⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3931,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1164,Z1881,Z2688⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,Z1414,Z2045,Z2807⟩,⟨⟨Z846,(R Z4120 u60 60),Z846,Z846⟩,Z1562,Z2336,(R (R Z3100 u122 122) u123 123)⟩,⟨Z999,Z1722,Z2476,Z3446⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3964,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1202,(R u6 Z1923 6),Z2710⟩,⟨⟨(R u6 Z650 6),(R Z4063 u27 27),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1454 u61 61) u157 157),Z2117,Z2835⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,(R (R Z1612 u64 64) u160 160),Z2360,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z1035,(R u43 Z1751 43),(R u57 Z2505 57),Z3632⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3990,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1965 7),Z2760⟩,⟨⟨(R u71 Z720 71),Z4082,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,(R Z2169 u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨Z928,Z1632,(R u63 Z2385 63),Z3308⟩,⟨(R Z1079 u150 150),Z1800,(R Z2590 u113 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3900,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u70 Z1095 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z399 65),Z3997,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1306,(R Z1979 u167 167),Z2766⟩,⟨⟨(R Z735 u75 75),(R Z4087 u60 60),(R Z735 u75 75),(R Z735 u75 75)⟩,Z1508,Z2266,Z2889⟩,⟨Z937,Z1638,(R u63 (R u43 Z2394 43) 63),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3918,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1142 71),Z1850,Z2677⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z4032,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1386,Z2022,Z2791⟩,⟨⟨(R u1 Z802 1),Z4107,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,(R u125 Z2316 125),Z2910⟩,⟨Z979,Z1696,Z2464,Z3376⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1176,Z1892,Z2693⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,(R Z1426 u76 76),Z2059,Z2812⟩,⟨⟨Z858,Z4135,Z858,Z858⟩,Z1572,Z2342,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z1004,Z1731,Z2484,Z3500⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3974 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1213,(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),(R Z4069 u27 27),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2845⟩,⟨⟨Z894,Z4154,Z894,Z894⟩,Z1617,Z2368,(R u125 Z3192 125)⟩,⟨Z1057,(R u43 Z1763 43),Z2560,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),Z1828,Z2626⟩,⟨⟨(R u12 Z434 12),Z4001,(R u12 Z434 12),(R u12 Z434 12)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),Z2771⟩,⟨⟨Z755,Z4093,Z755,Z755⟩,Z1512,Z2276,Z2896⟩,⟨Z947,(R u1 Z1647 1),Z2412,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),Z1863,Z2681⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z4036,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1402,Z2033,Z2796⟩,⟨⟨(R u1 Z811 1),Z4111,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2329,(R u57 Z2928 57)⟩,⟨Z986,Z1707,Z2469,Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3948,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1186,Z1905,Z2697⟩,⟨⟨Z633,Z4055,Z633,Z633⟩,Z1434,Z2063,(R u63 Z2817 63)⟩,⟨⟨Z868,Z4140,Z868,Z868⟩,(R Z1585 u127 127),Z2348,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z1017,Z1742,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3983,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2753⟩,⟨⟨(R u70 Z673 70),(R Z4073 u27 27),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2158,(R Z2857 u127 127)⟩,⟨⟨Z899,(R Z4159 u60 60),Z899,Z899⟩,Z1621,Z2374,Z3301⟩,⟨(R u6 Z1067 6),Z1778,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3910 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),Z1837,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z453,Z4005,Z453,Z453⟩,(R Z1321 u122 122),(R u71 Z2002 71),Z2780⟩,⟨⟨Z769,Z4097,Z769,Z769⟩,Z1517,(R (R Z2297 u61 61) u173 173),Z2901⟩,⟨Z962,(R u1 Z1656 1),(R (R Z2434 u107 107) u127 127),Z3323⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3928,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u71 Z1156 71),(R Z1875 u5 5),Z2685⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4041,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1408,Z2039,Z2803⟩,⟨⟨(R u65 Z830 65),Z4117,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1543 63),Z2333,Z3097⟩,⟨Z991,Z1718,Z2473,Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3956,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,(R u6 Z1918 6),Z2703⟩,⟨⟨(R u6 Z644 6),Z4059,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u43 Z2076 43) 57),(R u63 Z2823 63)⟩,⟨⟨Z876,(R Z4144 u60 60),Z876,Z876⟩,(R (R Z1609 u64 64) u160 160),Z2357,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z1027 u5 5),Z1746,(R u57 Z2499 57),Z3553⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1272,Z1952,Z2757⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,(R (R Z2166 u105 105) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R Z4165 u60 60),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1625,Z2381,Z3305⟩,⟨(R u6 Z1074 6),(R Z1797 u107 107),Z2586,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3914,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1124 7),Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z468 u76 76),(R Z4009 u60 60),(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R (R Z1372 u75 75) u89 89) u123 123),Z2011,Z2784⟩,⟨⟨(R Z787 u76 76),Z4102,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1522,(R (R Z2302 u61 61) u173 173),Z2906⟩,⟨(R (R Z975 u52 52) u148 148),(R u65 Z1679 65),(R (R Z2459 u64 64) u176 176),Z3359⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3932,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1168,Z1883,Z2689⟩,⟨⟨Z610,(R Z4045 u60 60),Z610,Z610⟩,Z1416,Z2048,(R u63 Z2808 63)⟩,⟨⟨Z847,Z4121,Z847,Z847⟩,Z1563,Z2337,(R (R Z3101 u122 122) u123 123)⟩,⟨Z1000,Z1724,Z2478,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3966,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1204,(R u6 Z1924 6),Z2719⟩,⟨⟨(R u6 Z651 6),(R Z4064 u27 27),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u125 Z1458 125),Z2124,Z2836⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,(R (R Z1613 u64 64) u160 160),Z2361,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z1051 u69 69),Z1752,(R u57 Z2506 57),Z3635⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3991,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1967 7),Z2761⟩,⟨⟨(R u71 Z721 71),Z4083,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z929,Z1634,(R u43 Z2387 43),Z3309⟩,⟨(R u70 Z1086 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2591 u113 113) u122 122),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3998,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1307,(R u71 Z1988 71),Z2767⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1509,(R (R Z2271 u76 76) u107 107),Z2890⟩,⟨Z939,Z1639,(R u63 Z2396 63),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3921,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1144 71),Z1851,Z2678⟩,⟨⟨(R u12 (R u11 Z529 11) 12),(R Z4033 u27 27),(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u12 Z1387 12),Z2023,Z2792⟩,⟨⟨(R u1 Z804 1),Z4108,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,(R u125 Z2318 125),Z2911⟩,⟨Z980,Z1701,Z2466,Z3378⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3941,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1178,(R Z1900 u69 69),Z2694⟩,⟨⟨(R Z627 u69 69),Z4051,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1427 u76 76),Z2060,Z2813⟩,⟨⟨Z860,Z4136,Z860,Z860⟩,(R Z1582 u127 127),Z2343,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z1006,Z1733,Z2485,Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1214,(R u70 Z1941 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),(R Z4070 u27 27),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2853 u127 127)⟩,⟨⟨Z895,(R Z4155 u60 60),Z895,Z895⟩,Z1618,Z2369,(R u125 Z3193 125)⟩,⟨(R u6 Z1060 6),(R Z1769 u3 3),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),Z1830,Z2627⟩,⟨⟨(R u12 Z437 12),Z4002,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),Z2776⟩,⟨⟨(R u12 Z758 12),Z4094,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1513,Z2283,Z2897⟩,⟨Z950,(R u1 Z1649 1),(R (R Z2429 u107 107) u127 127),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),Z1866,Z2682⟩,⟨⟨(R (R (R u12 Z553 12) u44 44) u140 140),Z4037,(R (R (R u12 Z553 12) u44 44) u140 140),(R (R (R u12 Z553 12) u44 44) u140 140)⟩,Z1403,Z2034,Z2797⟩,⟨⟨(R Z814 u145 145),Z4114,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1533,Z2330,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z988,Z1710,Z2470,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3950 u27 27),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1187,(R u6 Z1909 6),Z2698⟩,⟨⟨(R u6 Z638 6),Z4056,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1436,(R u57 (R u43 Z2067 43) 57),Z2819⟩,⟨⟨Z870,Z4141,Z870,Z870⟩,(R Z1586 u127 127),Z2351,(R (R u125 Z3155 125) u127 127)⟩,⟨Z1019,Z1743,(R u57 Z2493 57),Z3524⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3984,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1237 u9 9) u27 27),(R u70 Z1949 70),Z2754⟩,⟨⟨(R u70 Z674 70),(R (R Z4074 u27 27) u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2161,(R Z2858 u127 127)⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,Z1622,Z2377,Z3302⟩,⟨(R u6 Z1069 6),Z1784,Z2579,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3911,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1839,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z454,Z4006,Z454,Z454⟩,Z1353,(R u71 Z2003 71),Z2781⟩,⟨⟨Z775,Z4098,Z775,Z775⟩,Z1518,(R (R Z2299 u61 61) u173 173),Z2902⟩,⟨(R Z972 u148 148),(R Z1661 u161 161),Z2435,Z3325⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3929,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1158,Z1879,Z2686⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4042,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1410,Z2040,Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4118,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1549 63),Z2334,Z3098⟩,⟨Z994,Z1720,Z2474,Z3441⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3958,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1198,(R u6 Z1920 6),Z2706⟩,⟨⟨(R u6 Z647 6),(R Z4060 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),(R u63 Z2824 63)⟩,⟨⟨Z878,Z4145,Z878,Z878⟩,(R (R Z1610 u64 64) u160 160),Z2358,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1031,Z1747,(R u57 Z2502 57),Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1274,Z1958,Z2758⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,Z1493,(R (R Z2167 u105 105) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z924 u3 3) u27 27),Z1627,Z2382,Z3306⟩,⟨(R u6 Z1076 6),(R Z1798 u107 107),(R (R Z2588 u113 113) u122 122),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3915,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),Z1847,Z2674⟩,⟨⟨(R Z469 u76 76),(R Z4010 u60 60),(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1373 u75 75) u123 123),Z2016,Z2785⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,Z1523,(R u125 Z2305 125),Z2907⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z1687 u105 105) u113 113),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3372⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3933 u60 60),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1170,Z1884,Z2690⟩,⟨⟨Z612,Z4046,Z612,Z612⟩,Z1419,Z2049,Z2809⟩,⟨⟨Z849,Z4132,Z849,Z849⟩,Z1565,Z2339,(R (R Z3102 u122 122) u123 123)⟩,⟨Z1001,Z1725,Z2479,Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3968,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1207,(R u6 Z1925 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),(R Z4065 u27 27),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1475 u89 89),Z2126,Z2838⟩,⟨⟨Z886,(R Z4150 u60 60),Z886,Z886⟩,Z1614,Z2362,(R u125 Z3186 125)⟩,⟨(R Z1053 u69 69),(R u43 Z1754 43),Z2541,Z3641⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3992,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1968 7),Z2762⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2260,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z931,Z1635,(R u63 (R u43 Z2388 43) 63),Z3310⟩,⟨(R u70 Z1089 70),(R (R Z1821 u44 44) u164 164),(R (R Z2592 u113 113) u122 122),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1099 70),Z1826,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z421,Z3999,Z421,Z421⟩,Z1309,(R u71 Z1991 71),Z2768⟩,⟨⟨(R u12 Z751 12),Z4090,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1510,(R (R Z2273 u76 76) u107 107),Z2891⟩,⟨Z942,Z1640,(R u63 (R u43 Z2399 43) 63),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3922,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1146 71),Z1852,Z2679⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z4034,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R u12 Z1389 12),Z2025,Z2793⟩,⟨⟨(R u1 Z806 1),Z4109,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R u125 Z2322 125),(R u57 Z2926 57)⟩,⟨Z981,Z1704,Z2467,Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1181,(R Z1901 u69 69),Z2695⟩,⟨⟨(R Z628 u69 69),Z4052,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2061,(R u63 Z2814 63)⟩,⟨⟨Z863,(R Z4137 u60 60),Z863,Z863⟩,(R Z1583 u127 127),Z2345,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z1011,Z1736,Z2486,Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3981,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R u125 Z2728 125)⟩,⟨⟨(R u70 Z668 70),(R Z4071 u27 27),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2154,(R Z2854 u127 127)⟩,⟨⟨Z896,Z4156,Z896,Z896⟩,Z1619,Z2371,Z3199⟩,⟨(R u6 Z1063 6),Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1105,Z1834,Z2630⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),Z2778⟩,⟨⟨(R Z763 u15 15),Z4095,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1514,Z2285,Z2898⟩,⟨Z951,(R u1 Z1650 1),(R (R Z2431 u107 107) u127 127),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),Z1869,Z2683⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,Z1405,Z2035,Z2800⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2331,Z3095⟩,⟨Z989,Z1715,Z2471,Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3952,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,(R u6 Z1912 6),Z2699⟩,⟨⟨(R u6 Z641 6),Z4057,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1445,(R u57 Z2070 57),(R u63 Z2820 63)⟩,⟨⟨Z873,Z4142,Z873,Z873⟩,Z1587,Z2354,Z3158⟩,⟨Z1022,Z1744,(R u57 Z2496 57),Z3546⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3985 u27 27),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u70 Z1950 70),Z2755⟩,⟨⟨(R u70 Z676 70),(R Z4075 u27 27),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨Z905,(R Z4162 u60 60),Z905,Z905⟩,Z1623,Z2379,Z3303⟩,⟨(R u6 Z1071 6),(R Z1794 u107 107),Z2580,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1120 7),Z1840,(R Z2643 u113 113)⟩,⟨⟨Z457,Z4007,Z457,Z457⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),Z2782⟩,⟨⟨Z781,(R Z4099 u60 60),Z781,Z781⟩,Z1519,(R (R Z2300 u61 61) u173 173),Z2903⟩,⟨(R (R Z973 u52 52) u148 148),(R u65 Z1670 65),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3930,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1163,Z1880,Z2687⟩,⟨⟨Z607,Z4043,Z607,Z607⟩,Z1412,Z2043,Z2806⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,Z1561,Z2335,(R (R Z3099 u122 122) u123 123)⟩,⟨Z998,Z1721,Z2475,Z3445⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3962,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1200,(R u6 Z1921 6),Z2707⟩,⟨⟨(R u6 Z648 6),Z4061,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),Z2833⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,(R (R Z1611 u64 64) u160 160),Z2359,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1032,(R u43 Z1748 43),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3989,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R u7 Z1962 7),Z2759⟩,⟨⟨(R u71 Z714 71),Z4081,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,(R (R Z2168 u105 105) u122 122),(R (R Z2882 u52 52) u184 184)⟩,⟨Z926,Z1628,(R u43 Z2383 43),Z3307⟩,⟨(R u6 Z1077 6),Z1799,(R (R Z2589 u113 113) u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3916,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1132 u151 151),Z1848,Z2675⟩,⟨⟨(R Z471 u76 76),Z4011,(R Z471 u76 76),(R Z471 u76 76)⟩,(R (R (R Z1374 u75 75) u89 89) u123 123),Z2017,Z2786⟩,⟨⟨(R u1 Z795 1),Z4105,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,(R u125 Z2310 125),Z2908⟩,⟨(R (R Z977 u52 52) u148 148),Z1693,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3373⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3934 u60 60),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,Z1889,Z2691⟩,⟨⟨Z613,(R Z4048 u27 27),Z613,Z613⟩,(R Z1422 u76 76),Z2051,Z2810⟩,⟨⟨Z854,Z4133,Z854,Z854⟩,Z1566,Z2340,(R Z3103 u123 123)⟩,⟨Z1002,Z1727,Z2482,Z3495⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3970,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1210,(R Z1926 u166 166),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z656 u142 142),(R Z4066 u27 27),(R Z656 u142 142),(R Z656 u142 142)⟩,Z1481,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2839⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,Z1615,Z2366,(R u125 Z3187 125)⟩,⟨(R Z1054 u69 69),Z1758,Z2547,Z3642⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3993,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1971 7),Z2764⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2261,Z2887⟩,⟨Z933,Z1636,(R u63 Z2390 63),(R Z3311 u127 127)⟩,⟨(R u70 Z1091 70),(R (R Z1822 u52 52) u164 164),Z2594,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474016 ok2474016)
