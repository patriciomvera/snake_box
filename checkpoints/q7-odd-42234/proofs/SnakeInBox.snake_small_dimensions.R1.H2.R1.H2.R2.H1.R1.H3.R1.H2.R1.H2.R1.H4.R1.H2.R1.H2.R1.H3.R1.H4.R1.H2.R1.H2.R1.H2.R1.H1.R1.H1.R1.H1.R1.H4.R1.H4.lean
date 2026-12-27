import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458747 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523849851) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 3473789) (lf 129205167022243) (lf 129205167022243)) (lf 6912811079) (lf 9298167940976408625308)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 3959840803) (lf 13422960712) (lf 3959840803) (lf 3959840803)) (lf 100344827939109294114947140) (lf 106993846205060452603936802)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 33539064487963) (lf 126458065109076) (lf 33539064487963) (lf 33539064487963)) (lf 51132995624981) (lf 59930564976683)) (node (node (lf 125905692598437) (lf 3473751) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 52232909905995) (lf 17114718415))) (node (node (node (lf 303109) (lf 14020088513050138345532) (lf 303109) (lf 303109)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 48933703852101) (lf 140202833862863)) (node (node (lf 5704491029) (lf 3326217) (lf 5704491029) (lf 5704491029)) (node (lf 33538661720085) (lf 16912621692) (lf 33538661720085) (lf 33538661720085)) (lf 7449747535) (lf 7315693637)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 138553498501216) (lf 105015911276715) (lf 105015911276715)) (lf 121510599237781) (lf 1071986469458690250)) (node (node (lf 127005338443943) (lf 3490145) (lf 127005338443943) (lf 127005338443943)) (lf 1441184869865881632) (lf 122610245001371) (lf 17248919729))) (node (node (node (lf 237573) (lf 14093884496544902529118) (lf 237573) (lf 237573)) (node (lf 4228259887) (lf 15435874309) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 12986944728738600517712)) (node (node (lf 5972959253) (lf 3375385) (lf 5972959253) (lf 5972959253)) (node (lf 828761849185206420) (lf 109963242962996) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714439) (lf 7449927751)) (node (node (lf 2886000675) (lf 3490115) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (lf 5973385289) (lf 16980484331)) (node (node (lf 89462576903014139050622984) (lf 3342697) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161633475) (lf 68725718605853) (lf 811091))) (node (node (node (lf 918828892453732484) (lf 1153061708850118846) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 14228185172) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 120409073901723) (lf 3162407) (lf 120409073901723) (lf 120409073901723)) (node (lf 466997) (lf 128655343566906) (lf 466997) (lf 466997)) (lf 1728595) (lf 8121016393)) (node (node (lf 55528088969251) (lf 3342667) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 6510288969) (lf 1957999)) (node (node (lf 32438747504683) (lf 3506547) (lf 32438747504683) (lf 32438747504683)) (lf 117111478853827) (lf 139103053766869) (lf 1040503)))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 1335429) (lf 1335429)) (node (lf 1053944578930204834) (lf 3383707) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12027736546106405347394) (lf 69825498701915)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 12148170915) (lf 14630920282) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 15369789603)) (node (node (lf 12684861595) (lf 3162419) (lf 12684861595) (lf 12684861595)) (node (lf 34638576050203) (lf 139652204838996) (lf 34638576050203) (lf 34638576050203)) (lf 12544200349672429731908) (lf 109411845445267746617638954)) (node (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 104576584825608357357961242) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 12684992683) (lf 12482723845) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 1144037465621479630)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 102265856147496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 13134568224772871192612)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 136354743648356) (lf 855787295844221098) (lf 855787295844221098)) (lf 8117540287063797563540) (lf 1071985919098699946)) (node (node (lf 15503515811) (lf 3375461) (lf 15503515811) (lf 15503515811)) (lf 5570601027) (lf 999920078253801626) (lf 140753462198448))) (node (node (node (lf 630813) (lf 14093884494345342271550) (lf 630813) (lf 630813)) (node (lf 7449468971) (lf 16643981317) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 12986944727638820388896)) (node (node (lf 50031738724379) (lf 3522841) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606375) (lf 125356405981236) (lf 12416606375) (lf 12416606375)) (lf 53331750412361) (lf 131407143526599)) (node (node (lf 87650737709102135901454371) (lf 3293509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094074909) (lf 8120967257) (lf 130307900350669)) (node (node (lf 101716705222823) (lf 3457387) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 68725987057741) (lf 2023651))) (node (node (node (lf 148439304618000) (lf 141304359002361) (lf 148439304618000) (lf 148439304618000)) (node (lf 1450033) (lf 15436144742) (lf 1450033) (lf 1450033)) (lf 1053962173398212802) (lf 9445746397715736690848)) (node (node (lf 981886983952629915) (lf 3408169) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 116561655005256) (lf 8120639541) (lf 8120639541)) (lf 745555) (lf 8120999977)) (node (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 136904298930389) (lf 69826438324303)) (node (node (lf 10994520702001000833058) (lf 3408249) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 123709890928845) (lf 2040055)))) (node (node (node (node (lf 1597575) (lf 8255266875) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 3506559) (lf 3020251173) (lf 3020251173)) (lf 927851487757353094) (lf 6376087631)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 15302008932) (lf 1466515) (lf 1466515)) (lf 14832738501) (lf 15772442819)) (node (node (lf 14832378013) (lf 3375413) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 128657491050586) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429617172) (lf 131407546245323)) (node (node (lf 1368103) (lf 3195229) (lf 1368103) (lf 1368103)) (lf 4228259873) (lf 122610379350227) (lf 140203773452463))) (node (node (node (lf 1630343) (lf 140754468700348) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 14227767301) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 1144036915530023070)) (node (node (lf 810733704834072708) (lf 3211535) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 123156577386536) (lf 101716973740197) (lf 101716973740197)) (lf 14027448523) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 3375425) (lf 123705863954589) (lf 123705863954589)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (lf 990910679573102740) (lf 59930565189677)) (node (node (lf 2751782949) (lf 3506533) (lf 2751782949) (lf 2751782949)) (lf 97322144410151951708749891) (lf 53332555817045) (lf 140753327751344))) (node (node (node (lf 1417361) (lf 141304358953151) (lf 1417361) (lf 1417361)) (node (lf 91277957943850287122169894) (lf 17046683653) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416455883) (lf 123710025179345)) (node (node (lf 87421711769747) (lf 3277083) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954128038) (lf 138550545711156) (lf 104465954128038) (lf 104465954128038)) (lf 14027448525) (lf 1108016365720846502)) (node (node (lf 15235063971) (lf 3342663) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 991321) (lf 16980484325)) (node (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (lf 46734412161093) (lf 105180088500219139439820828) (lf 1859763))) (node (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 17046757502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755211) (lf 7181475939)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 8120639529) (lf 126457259802696) (lf 8120639529) (lf 8120639529)) (lf 14295916739) (lf 1621361843396739112)) (node (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 136354476007636) (lf 13503516619794991923246)) (node (node (lf 102816082665643) (lf 3506553) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 139103322218653) (lf 2039929)))) (node (node (node (node (lf 873787397950718084) (lf 1711436586065690716) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094042157) (lf 139269) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 12913288357932669026382)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 15704662122) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 7315693667)) (node (node (lf 8117414157133615939732) (lf 3506485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 121510330785989) (lf 131407411962059)) (node (node (lf 1324114368627269666) (lf 3318163) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1441185969646010416) (lf 121510733439131) (lf 16040960177))) (node (node (node (lf 900799099506311300) (lf 69827243663423) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 15033171973) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 53332690051105)) (node (node (lf 466965) (lf 3326223) (lf 466965) (lf 466965)) (node (lf 101716973625493) (lf 136350717116456) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 1062975421309026468)) (node (node (lf 1335331) (lf 3506497) (lf 1335331) (lf 1335331)) (node (lf 4094124061) (lf 138554169589866) (lf 4094124061) (lf 4094124061)) (lf 974943) (lf 68726792429613)) (node (node (lf 26940786647049) (lf 3178857) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 51133398294605) (lf 974899))) (node (node (node (lf 1679493) (lf 140204310388959) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 11275395112) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (node (lf 135252682408102) (lf 119859250413626) (lf 135252682408102) (lf 135252682408102)) (lf 14027432137) (lf 9076870067985174806694)) (node (node (lf 15235113123) (lf 3162443) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 66526426865737) (lf 16980484269)) (node (node (lf 828759099802173576) (lf 3359091) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926090784102505085681668) (lf 123709890977997) (lf 8523817079))) (node (node (node (lf 1695903) (lf 17249050849) (lf 1695903) (lf 1695903)) (node (lf 797232803100295312) (lf 12080783412) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315529805) (lf 6913024067)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 136901614280873) (lf 139651399532616) (lf 136901614280873) (lf 136901614280873)) (lf 981901281160872082) (lf 61030211084363)) (node (node (lf 99517413499043) (lf 3539285) (lf 99517413499043) (lf 99517413499043)) (lf 1432213954964701230) (lf 52233044189259) (lf 16040943791)) (node (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 8265136760400524181660) (lf 140754200477880))))) (node (node (node (node (node (lf 548899) (lf 8389615723) (lf 548899) (lf 548899)) (node (lf 837765199746654370) (lf 3506557) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302181955) (lf 1826911)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 1378133375302656034) (lf 14227767313) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 14027432139) (lf 15504023779)) (node (node (lf 85837127663781805736280084) (lf 3244337) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064422427) (lf 128657088397396) (lf 33539064422427) (lf 33539064422427)) (lf 51133264076869) (lf 61030076801099)) (node (node (lf 125906229469349) (lf 3490135) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 52232909905947) (lf 17114718383))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 11275378728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436416069) (lf 140202833862815)) (node (node (lf 5704687637) (lf 3178765) (lf 5704687637) (lf 5704687637)) (node (lf 93089501971846011145191444) (lf 17046683665) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5302214727) (lf 7315693605)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (lf 119311307415701) (lf 1071986469458690218)) (node (node (lf 15503532199) (lf 3514795) (lf 15503532199) (lf 15503532199)) (lf 1597507) (lf 120410684874907) (lf 15906513073))) (node (node (node (lf 368645) (lf 14093884496544902529086) (lf 368645) (lf 368645)) (node (lf 7449485359) (lf 15436128358) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 12986944728738600517664)) (node (node (lf 5973155861) (lf 3408153) (lf 5973155861) (lf 5973155861)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040845519) (lf 7449927719)) (node (node (lf 3422871587) (lf 3178821) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 8120901717) (lf 15906726093)) (node (node (lf 97318121824421) (lf 3359083) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 53332555767885) (lf 811059))) (node (node (node (lf 385041) (lf 1153061708849987774) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 14630838362) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3211559) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 136351925076026) (lf 8120639541) (lf 8120639541)) (lf 696403) (lf 8121016361)) (node (node (lf 29140078338083) (lf 3490125) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971869) (lf 8120967257) (lf 69826438324327)) (node (node (lf 58827831877675) (lf 3539315) (lf 58827831877675) (lf 58827831877675)) (lf 125907571876035) (lf 121510733455517) (lf 974951)))) (node (node (node (node (lf 1597573) (lf 8523833435) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 3408255) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 6510338127)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 12148170899) (lf 15033171985) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 15772475619)) (node (node (lf 14832345243) (lf 3195187) (lf 14832345243) (lf 14832345243)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (lf 12544200349672429731860) (lf 109412288176133265261412394)) (node (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228358201) (lf 104576584825608357357895706) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 12483338298) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 1008928926708908190)) (node (node (lf 117108525670547) (lf 3293453) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464594523139899412) (lf 109962437656616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 130307497681093)) (node (node (lf 270365) (lf 3277119) (lf 270365) (lf 270365)) (node (lf 855787295844221082) (lf 138553766936676) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217428) (lf 1941613)) (node (node (lf 15503581351) (lf 3391845) (lf 15503581351) (lf 15503581351)) (lf 5033746499) (lf 990912328639266970) (lf 130857723101360))) (node (node (node (lf 630829) (lf 115457101795695841518534718) (lf 630829) (lf 630829)) (node (lf 4228243495) (lf 16644087928) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 123710025212121)) (node (node (lf 155035032059931) (lf 3162395) (lf 155035032059931) (lf 155035032059931)) (node (lf 12819308711) (lf 126455917625396) (lf 12819308711) (lf 12819308711)) (lf 53331750395977) (lf 131407143526567)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 794713) (lf 130307900350637)) (node (node (lf 97318121824393) (lf 3195245) (lf 97318121824393) (lf 97318121824393)) (lf 55530236715075) (lf 68725987057693) (lf 2023635))) (node (node (node (lf 1302673) (lf 17249067261) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 15704580202) (lf 26941189365801) (lf 26941189365801)) (lf 1679437) (lf 9445746396616225063072)) (node (node (lf 981886983818403986) (lf 3424553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466985) (lf 119860189937736) (lf 466985) (lf 466985)) (lf 680003) (lf 6778593321)) (node (node (lf 55528894308389) (lf 3260753) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 136903762026697) (lf 69826438324271)) (node (node (lf 10994736874783114616866) (lf 3424633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 139103322218709) (lf 17114783975)))) (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 4094009387) (lf 3539327) (lf 4094009387) (lf 4094009387)) (lf 1035937878814244998) (lf 8523604059)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 15435874321) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 15772442787)) (node (node (lf 12684861589) (lf 3391797) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510599237843) (lf 131407546245291)) (node (node (lf 56627600613411) (lf 3277149) (lf 56627600613411) (lf 56627600613411)) (lf 4094107681) (lf 122610379350219) (lf 9372022478413690945710))) (node (node (node (lf 4899282953) (lf 1153060608667254972) (lf 4899282953) (lf 4899282953)) (node (lf 12684992677) (lf 14228168788) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 1843297)) (node (node (lf 954848892909928580) (lf 3244303) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103915996995733) (lf 125355600674856) (lf 103915996995733) (lf 103915996995733)) (lf 14027448519) (lf 129757741859012)) (node (node (lf 88521290514576) (lf 3408193) (lf 88521290514576) (lf 88521290514576)) (node (lf 1548349) (lf 138553901154406) (lf 1548349) (lf 1548349)) (lf 6376071251) (lf 68726792478797)) (node (node (lf 3288670247) (lf 3408231) (lf 3288670247) (lf 3288670247)) (lf 13356277955) (lf 53332555817037) (lf 1007735))) (node (node (node (lf 1679505) (lf 141304358887647) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 141302345490649)) (node (node (lf 102815008792731) (lf 3391773) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974287270054) (lf 139650057355316) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 14027448521) (lf 1071983720075411622)) (node (node (lf 11476983971) (lf 3424585) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 53332287332425) (lf 15906676941)) (node (node (lf 828759099802173604) (lf 3309935) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530505183301) (lf 105181121531399715726917660) (lf 1728691))) (node (node (node (lf 1433735) (lf 17249067233) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 11274616849) (lf 11879702701) (lf 11879702701)) (lf 7315497035) (lf 6778806339)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 128656283091016) (lf 12416622761) (lf 12416622761)) (lf 14295916691) (lf 1621361843262521384)) (node (node (lf 95119098552483) (lf 3424597) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 136354006204616) (lf 16040943847)) (node (node (lf 129204361732267) (lf 3539321) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 139103053717709) (lf 1693419988264353848)))) (node (node (node (node (lf 1089541) (lf 1711436586065690684) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 1187845) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 123710025195727)) (node (node (lf 945853788618653843) (lf 3383707) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 33538661834789) (lf 16643981329) (lf 33538661834789) (lf 33538661834789)) (lf 5436465227) (lf 6778806309)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 121510330785941) (lf 131407411962027)) (node (node (lf 11342766243) (lf 3375457) (lf 11342766243) (lf 11342766243)) (lf 1441185969646010400) (lf 121510733373595) (lf 17248936145))) (node (node (node (lf 237585) (lf 69827243532351) (lf 237585) (lf 237585)) (node (lf 1433647) (lf 15033475168) (lf 1433647) (lf 1433647)) (lf 972888033719779464) (lf 53332690018337)) (node (node (lf 466977) (lf 3178773) (lf 466977) (lf 466977)) (node (lf 103915996881045) (lf 138549740404776) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (node (lf 8389107771) (lf 139653681234026) (lf 8389107771) (lf 8389107771)) (lf 12618104422856315781190) (lf 13429720636300764741676)) (node (node (lf 3288670245) (lf 3211625) (lf 3288670245) (lf 3288670245)) (lf 13624729795) (lf 68725718605909) (lf 1007715))) (node (node (node (lf 1417373) (lf 140204310388927) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 12080701492) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 141302345474265)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (node (lf 135252682358950) (lf 123157785346106) (lf 135252682358950) (lf 135252682358950)) (lf 15101206733) (lf 8121016421)) (node (node (lf 8338730055520019054755) (lf 3195211) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 5973385289) (lf 139104127590605)) (node (node (lf 828759099802157192) (lf 3391859) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681079912863791333380) (lf 139103322218715) (lf 8121147495))) (node (node (node (lf 1695919) (lf 17249018081) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 12482723857) (lf 1466419) (lf 1466419)) (lf 6241755205) (lf 6913024035)) (node (node (lf 6241394717) (lf 3457325) (lf 6241394717) (lf 6241394717)) (node (lf 136351858458792) (lf 119860995244116) (lf 136351858458792) (lf 136351858458792)) (lf 1744981) (lf 61030211084331)) (node (node (lf 125905692565667) (lf 3359063) (lf 125905692565667) (lf 125905692565667)) (lf 12819325103) (lf 52233044189211) (lf 17114718439)) (node (node (lf 102816082649251) (lf 3391869) (lf 102816082649251) (lf 102816082649251)) (lf 43435608825923) (lf 9298167940976811344028) (lf 1153058410315055288))))) (node (node (node (node (node (lf 141841429446660) (lf 8389615707) (lf 141841429446660) (lf 141841429446660)) (node (lf 1053937981860438178) (lf 3539325) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912794691) (lf 6510338139)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 1482931) (lf 14228267092) (lf 1482931) (lf 1482931)) (lf 13758980293) (lf 15772459235)) (node (node (lf 10805813403) (lf 3260721) (lf 10805813403) (lf 10805813403)) (node (lf 67624059232283) (lf 136353669906516) (lf 67624059232283) (lf 67624059232283)) (lf 51133264076821) (lf 109412288176133265261609034)) (node (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 50033349713947) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 12080021509) (lf 11879686315) (lf 11879686315)) (lf 99135164195684672269221896) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608782372) (lf 17046839422) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 6778560549)) (node (node (lf 14966841503) (lf 3522875) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (lf 121510330671253) (lf 1071986469458493610)) (node (node (lf 11745419427) (lf 3539297) (lf 11745419427) (lf 11745419427)) (lf 4765294659) (lf 999920078253867210) (lf 17248690353))) (node (node (node (lf 630789) (lf 14093884496544902398014) (lf 630789) (lf 630789)) (node (lf 3154468903) (lf 15704342533) (lf 3154468903) (lf 3154468903)) (lf 58829174300739) (lf 12986944728738600452128)) (node (node (lf 10330573028833030733832) (lf 3424537) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 61029808365639)) (node (node (lf 3422904355) (lf 3195205) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 729173) (lf 15906726061)) (node (node (lf 101716168335525) (lf 3391851) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 68725987057749) (lf 679987))) (node (node (node (lf 647185) (lf 1153061708313116862) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 15033491552) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 837756402579759250) (lf 3227943) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 138550948364346) (lf 3825639465) (lf 3825639465)) (lf 6107603027) (lf 6912811049)) (node (node (lf 55528894275619) (lf 3408207) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 8120901705) (lf 61030076833871)) (node (node (lf 58827831894059) (lf 3252619) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 139103053766861) (lf 17114800375)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 8523620447)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 1532083) (lf 15033573472) (lf 1532083) (lf 1532083)) (lf 14832771277) (lf 15504007363)) (node (node (lf 10805813397) (lf 3227955) (lf 10805813397) (lf 10805813397)) (node (lf 67623924883483) (lf 125358956118106) (lf 67623924883483) (lf 67623924883483)) (lf 12544182333624451366932) (lf 109412288167125515646877738)) (node (node (lf 8412526040113556504708) (lf 3539291) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358177) (lf 104576584816600607743361050) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 140754468831452) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 13422362629) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 1144037465621479582)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464596172608667668) (lf 116559507521576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 130307497681061)) (node (node (lf 6509830173) (lf 3309887) (lf 6509830173) (lf 6509830173)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 972894631594852500) (lf 68726792478821)) (node (node (lf 8486285992611741450374) (lf 3424613) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644359235) (lf 999919527894007962) (lf 1153052362329948336))) (node (node (node (lf 9887797121271134814212) (lf 141304358953199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468967) (lf 16912449541) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 123710025212113)) (node (node (lf 155037179543579) (lf 3195163) (lf 155037179543579) (lf 155037179543579)) (node (lf 16577454265) (lf 128654940913716) (lf 16577454265) (lf 16577454265)) (lf 12396576851988690042896) (lf 131407143297191)) (node (node (lf 11476967587) (lf 3162439) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 8120901705) (lf 139104127639757)) (node (node (lf 101716705222821) (lf 3309933) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 68725718556749) (lf 2023603))) (node (node (node (lf 1433745) (lf 141304359002337) (lf 1433745) (lf 1433745)) (node (lf 3288719401) (lf 16644104312) (lf 3288719401) (lf 3288719401)) (lf 5436448843) (lf 1859683)) (node (node (lf 1286173) (lf 3457321) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 123158724870216) (lf 8120639529) (lf 8120639529)) (lf 6107586627) (lf 8120770601)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 136904298930377) (lf 69826438291535)) (node (node (lf 10994736881380318609451) (lf 3449251) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840344261) (lf 123709890928797) (lf 2089207)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 7315234859) (lf 1105925) (lf 7315234859) (lf 7315234859)) (lf 1035941177416278150) (lf 69825364451407)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 15436226662) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 8634112179769926238370)) (node (node (lf 14832345237) (lf 3424565) (lf 14832345237) (lf 14832345237)) (node (lf 94905178115550791936065562) (lf 138553095848026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 119311307530437) (lf 130307900334251)) (node (node (lf 56628003266595) (lf 3342685) (lf 56628003266595) (lf 56628003266595)) (lf 4094042145) (lf 122610379350171) (lf 17248936173))) (node (node (node (lf 9740205152083120300036) (lf 139104060407996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906218149) (lf 14630469637) (lf 15906218149) (lf 15906218149)) (lf 972891882211819716) (lf 53332690051161)) (node (node (lf 954862087519248516) (lf 3260687) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447589) (lf 126455112319016) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 129757741858980)) (node (node (lf 123156108132496) (lf 3440961) (lf 123156108132496) (lf 123156108132496)) (node (lf 4094124085) (lf 139653412798566) (lf 4094124085) (lf 4094124085)) (lf 778323) (lf 68726792478765)) (node (node (lf 3825541159) (lf 3424615) (lf 3825541159) (lf 3825541159)) (lf 13624713411) (lf 68725987057755) (lf 974947))) (node (node (node (lf 1286277) (lf 141304358887615) (lf 1286277) (lf 1286277)) (node (lf 11879702695) (lf 1105937) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 123710025179297)) (node (node (lf 120407194837147) (lf 3522845) (lf 120407194837147) (lf 120407194837147)) (node (lf 135252682408114) (lf 109963645616186) (lf 135252682408114) (lf 135252682408114)) (lf 15101206735) (lf 1108012517094375590)) (node (node (lf 12013854883) (lf 3457353) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 66526963769429) (lf 15906676909)) (node (node (lf 792726454291169416) (lf 3342703) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042054213) (lf 105181121517887267174711324) (lf 135255098540210))) (node (node (node (lf 1695879) (lf 17249050873) (lf 1695879) (lf 1695879)) (node (lf 11879702697) (lf 11275477032) (lf 11879702697) (lf 11879702697)) (lf 5436448837) (lf 6778806307)) (node (node (lf 6241361947) (lf 3244331) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 136352864600136) (lf 16711622837) (lf 16711622837)) (lf 14698569923) (lf 1925227)) (node (node (lf 99517145063587) (lf 3473749) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 136354476007624) (lf 17114718443)) (node (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 139103053717661) (lf 141303956054201)))) (node (node (node (node (lf 73733) (lf 1711436586065559612) (lf 73733) (lf 73733)) (node (lf 4094009381) (lf 1089553) (lf 4094009381) (lf 4094009381)) (lf 48933166964805) (lf 140202833862875)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 16644186232) (lf 33538661834773) (lf 33538661834773)) (lf 5436465223) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3359035) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648923) (lf 128657893703776) (lf 103916399648923) (lf 103916399648923)) (lf 117112149942421) (lf 131407411765419)) (node (node (lf 127004935774371) (lf 3408225) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 122610245066955) (lf 17248936113))) (node (node (node (lf 368657) (lf 69826975227967) (lf 368657) (lf 368657)) (node (lf 3288719403) (lf 15301640197) (lf 3288719403) (lf 3288719403)) (lf 972891882211819656) (lf 53332689952801)) (node (node (lf 729121) (lf 3195157) (lf 729121) (lf 729121)) (node (lf 846777897163571364) (lf 139649252048936) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 1892455)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (lf 1777753) (lf 13429788191944442740780)) (node (node (lf 2751766537) (lf 3228009) (lf 2751766537) (lf 2751766537)) (lf 14161600707) (lf 51133398294557) (lf 1007699))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 12483354682) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 141302345474257)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 15101206729) (lf 6913040457)) (node (node (lf 1351717) (lf 3244363) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 8120901717) (lf 139104127590573)) (node (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 123709890977949) (lf 991351))) (node (node (node (lf 927837191354318982) (lf 1157564759124410592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 7181459523)) (node (node (lf 4093878293) (lf 3506479) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 48933972369429) (lf 59930565173323)) (node (node (lf 125906229436579) (lf 3408215) (lf 125906229436579) (lf 125906229436579)) (lf 12819325087) (lf 51133398278171) (lf 16040911055)) (node (node (lf 129204361715875) (lf 3416479) (lf 129204361715875) (lf 129204361715875)) (lf 4899528771) (lf 9298167940976811278492) (lf 136905708208312))))) (node (node (node (node (node (lf 1204357) (lf 8389615675) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 3359103) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912860231) (lf 53332690034767)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 12550840499) (lf 14630469649) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 15369789635)) (node (node (lf 10537361557) (lf 3309873) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115739) (lf 138552693194836) (lf 34638576115739) (lf 34638576115739)) (lf 51132995510293) (lf 109412288176133265261609002)) (node (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 104576584825608357357961290) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 12080685108) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 140202699612319)) (node (node (lf 10182981059645553156100) (lf 3244301) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11363464596172608782356) (lf 98967321215016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 59930162274341)) (node (node (lf 999903581619609754) (lf 3178813) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 102816351084699) (lf 128658162139236) (lf 102816351084699) (lf 102816351084699)) (lf 990910679573217476) (lf 1062978719843958954)) (node (node (lf 127005338427555) (lf 3342691) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 999920078253867162) (lf 140753462198480))) (node (node (node (lf 368669) (lf 14093884496544365527102) (lf 368669) (lf 368669)) (node (lf 4228243499) (lf 15704563818) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 12986944728738332016672)) (node (node (lf 1269787) (lf 3490073) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 123157382692916) (lf 12819308723) (lf 12819308723)) (lf 1712209) (lf 108203214782563297027211302)) (node (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (lf 4094074925) (lf 6510288969) (lf 139104127639781)) (node (node (lf 92919941079177) (lf 3441003) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 53332555767837) (lf 13651140118577370775602))) (node (node (node (lf 647215) (lf 1148553160883421374) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 15301927012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173263995074) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3309863) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 139650460008506) (lf 66524279119913) (lf 66524279119913)) (lf 5704933443) (lf 8121000009)) (node (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 123709622493385) (lf 61030076833839)) (node (node (lf 58827831861283) (lf 3375481) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 139103053766813) (lf 16712130791)))) (node (node (node (node (lf 1335431) (lf 8255266907) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 3473791) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 69825498701903)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 1466531) (lf 15301640209) (lf 1466531) (lf 1466531)) (lf 15906513101) (lf 15504007331)) (node (node (lf 12684894365) (lf 3277107) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665770) (lf 126458467762266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200348022960848916) (lf 109412288176132714901618730)) (node (node (lf 8412526040113757855876) (lf 3178845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228325409) (lf 104576584825607806998102042) (lf 140203773452495))) (node (node (node (lf 1368199) (lf 140754468831420) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 13422862408) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 1144037465621381278)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447603) (lf 119858042454056) (lf 103916265447603) (lf 103916265447603)) (lf 100949364644900102929465414) (lf 125909316706469)) (node (node (lf 794657) (lf 3350935) (lf 794657) (lf 794657)) (node (lf 846779546229620890) (lf 128658296356966) (lf 846779546229620890) (lf 846779546229620890)) (lf 990909030104334484) (lf 59930565189709)) (node (node (lf 1384489) (lf 3457381) (lf 1384489) (lf 1384489)) (lf 6644392003) (lf 1810525) (lf 140753461969072))) (node (node (node (lf 1286289) (lf 141304358953183) (lf 1286289) (lf 1286289)) (node (lf 7449600047) (lf 16912523388) (lf 7449600047) (lf 7449600047)) (lf 12175328519692063703115) (lf 141302345490653)) (node (node (lf 155037179789339) (lf 3244315) (lf 155037179789339) (lf 155037179789339)) (node (lf 12819259559) (lf 136351522422836) (lf 12819259559) (lf 12819259559)) (lf 114912858317001) (lf 1108016365720846534)) (node (node (lf 12013838499) (lf 3227975) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 729161) (lf 139104127639725)) (node (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (lf 55531042021443) (lf 68725718556701) (lf 1859795))) (node (node (node (lf 1695889) (lf 17249067257) (lf 1695889) (lf 1695889)) (node (lf 3288703017) (lf 16912539772) (lf 3288703017) (lf 3288703017)) (lf 5167996997) (lf 6913040483)) (node (node (lf 2214830107) (lf 3506473) (lf 2214830107) (lf 2214830107)) (node (lf 991289) (lf 125357748158536) (lf 991289) (lf 991289)) (lf 14698586323) (lf 1621361843396968520)) (node (node (lf 88253503491431971867082756) (lf 3375445) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 123159866671304) (lf 69826438291503)) (node (node (lf 96218878664867) (lf 3473785) (lf 96218878664867) (lf 96218878664867)) (lf 125908377215173) (lf 139103322218701) (lf 2023655)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 1106053) (lf 3288703013) (lf 3288703013)) (lf 1035941177349128326) (lf 8523604047)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 1876069)) (node (node (lf 14832607389) (lf 3473717) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124557991190806554) (lf 139652607492186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 119311307530389) (lf 130307900137643)) (node (node (lf 1324083581899038754) (lf 3162463) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11806195463340117327904) (lf 121510733439179) (lf 16040960209))) (node (node (node (lf 756683911430455428) (lf 2089087) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906349229) (lf 14630821978) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 53332690051153)) (node (node (lf 270357) (lf 3293455) (lf 270357) (lf 270357)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 125909249589412)) (node (node (lf 123156108116112) (lf 3473729) (lf 123156108116112) (lf 123156108116112)) (node (lf 4094124077) (lf 136355146301546) (lf 4094124077) (lf 4094124077)) (lf 778311) (lf 68726792429645)) (node (node (lf 2751782921) (lf 3457383) (lf 2751782921) (lf 2751782921)) (lf 14161584323) (lf 53332555816989) (lf 974931))) (node (node (node (lf 1417349) (lf 141304358756543) (lf 1417349) (lf 1417349)) (node (lf 12819243183) (lf 1187975) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 102814874558611) (lf 3359011) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252279705766) (lf 116560715481146) (lf 135252279705766) (lf 135252279705766)) (lf 123709085556937) (lf 1108016365720617126)) (node (node (lf 15235080355) (lf 3539273) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 6510288981) (lf 16980484301)) (node (node (lf 828755251310133384) (lf 3482023) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042086981) (lf 123709890978005) (lf 2023543))) (node (node (node (lf 1433759) (lf 141304224751841) (lf 1433759) (lf 1433759)) (node (lf 11879686313) (lf 12080021521) (lf 11879686313) (lf 11879686313)) (lf 6241787981) (lf 7181492323)) (node (node (lf 2214830101) (lf 3260715) (lf 2214830101) (lf 2214830101)) (node (lf 16711622825) (lf 138551887888456) (lf 16711622825) (lf 16711622825)) (lf 14698569875) (lf 61030211084387)) (node (node (lf 125905424130211) (lf 3490133) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 1794139) (lf 16040943823)) (node (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 9298167940976811344076) (lf 140754200477912)))) (node (node (node (node (lf 172037) (lf 14020088513050138345532) (lf 172037) (lf 172037)) (node (lf 7315234853) (lf 1187973) (lf 7315234853) (lf 7315234853)) (lf 4899528773) (lf 123710025195679)) (node (node (lf 3557007381) (lf 3211529) (lf 3557007381) (lf 3557007381)) (node (lf 29140480991253) (lf 16912449553) (lf 29140480991253) (lf 29140480991253)) (lf 6376005711) (lf 55531981545509)) (node (node (lf 14966595743) (lf 3391803) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 129207851638955)) (node (node (lf 11745435815) (lf 3440993) (lf 11745435815) (lf 11745435815)) (lf 1441185969377509408) (lf 122610245066907) (lf 17248919761))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 3288719399) (lf 15301910628) (lf 3288719399) (lf 3288719399)) (lf 972891882211803272) (lf 53332555800609)) (node (node (lf 729145) (lf 3227925) (lf 729145) (lf 729145)) (node (lf 846777897163571348) (lf 102266661453876) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 6913024071)) (node (node (lf 6644080675) (lf 3391811) (lf 6644080675) (lf 6644080675)) (node (lf 33539064504349) (lf 139654620758136) (lf 33539064504349) (lf 33539064504349)) (lf 6510288981) (lf 15906726117)) (node (node (lf 3288670217) (lf 3309929) (lf 3288670217) (lf 3288670217)) (lf 15235342531) (lf 68725718605901) (lf 1007667))) (node (node (node (lf 1679533) (lf 1153061708850118878) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 13422878792) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 141302345441489)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639465) (lf 126456320278586) (lf 3825639465) (lf 3825639465)) (lf 8265082710607389065360) (lf 6913040425)) (node (node (lf 29139809902627) (lf 3260747) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 66526963769417) (lf 9298226494919463764140)) (node (node (lf 25841543503907) (lf 3473779) (lf 25841543503907) (lf 25841543503907)) (lf 112713432342723) (lf 121510733455565) (lf 8523800679))) (node (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 13422362641) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 7181459491)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (lf 51132995625029) (lf 59930565173291)) (node (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 51133398212635) (lf 16040911023)) (node (node (lf 129205167055019) (lf 3441021) (lf 129205167055019) (lf 129205167055019)) (lf 5302198343) (lf 9298154428528259072156) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458747 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20245918a65151a203c585884d17522174131885905b521365c38717163a202459188031642203c5858a8d14ca213442a8bc9097a16a418d8830909b2e1c38b8b1d10122c8c4018b21101e2c2c5468a3b17962dbc1af8061179e1f2c42685a517a712244164bd18fa60c742d34bcf8e2e2c744048b2310062c845e6c86b10c52f2e38b8b1d10062c841ae8b6f970e1c5c58e880316de2c825e4c383070201f25c3c28d0e2e2c744018b21101e2c2c2f28a8d1476179c030835d10122c8c5c3832904562f1e435882e970f1c5c58e8809170d2f1634487d4977f1e04435885e977727f44f44bb781462b1a4dbc9d7136d2d7e5af8004971302742854b7381a60caa38bcb730e2e2c8a5bcc15d0d712dce5dd8b2116f22dcc0ff820103f22a345328a3b10162e24585846108be11645bf801900fa018407182950bce2ef238bc7ed151a2dcc5bc81f914762eec590871706be0184243886b176d1c5e5dd8b2116e62de438b883506fe2dcc5bc871717762c840fc8a8d1476121c030810b177e1c745e1c86b10c12eee5bc8b7303fe08040fc8a8d14ca28ec400880516462c2c230845f08b22dfc00c807d00c22eec071829507062f0608b832a977f1f34417885106552ef619581250b4d2eee5bc8b7303fe08045468a65147620044028b23161611845d480191773038c2d34bb796e62de438e871703fe2edc590883306322e244308b22976f2a345328801100a2c8c5858ba910bd2ed61bf832a975f0fe42624ba1912a26ba5c5cb9b12f52de651d8a6516e608045bc8b7f1616201459087cf17162e4e3a0872096eb05945ba4b8b947629945b9820116f22dfc585880b0eea2c8a5bccb7303fe07e45468a6514762e2c5c98b231002202c5908b0b01c2038c06d807d16f22d9c03087210bca130c2d24b9397162dcc0ff81f9151a299451d8b931642201458580e101c6036c5d48b8516f201842d284950e412e4e5b98b8b064e2e4c5d088350e2a2eb63f687d497432e2c5b98a8d1476042c1928b6717412e2e5d78b7317262e2c2d68b0b10162c8c4028b21175a2ed4412837f10c92ed65d78b8b0b5a2c2c4058b230e422ece3e48bb186fe219a5d7ca65151a2e4c5c585ad1616202c5918b8507062eaa5d6cbad06561f3441a871310cd2eb6190883110a220d438a87d497172dcc0ff820103f22e2c585880b16460dfc5c98bab851a0caa5d3c32b0f9a21825c5ca8d14ca28ec2d58ba9164620045908b8b0bce01825c9cb7303fe08045468a6514760c7c5c98b23174e2c844028b0b16fe16b45d4c6270c4a01f25d3cb9316462dcc18c8a8d14762e645d04ba58fd62e8e34587d4974321ac3ba8861173f1f243904883910600125cec89112e2142a5cdc89b12dd2e5e05182a696eb00140b68b7497272dcc18f820103f22a345328a3b1002202c5908b0b06be01845c5c5e50b562dfe27b84f500312dce5468a3b16e62dfc3e787d1065e2e2c5c98b231002202c5908b0b06be0d742d58b958bca01825c9cb8b16e62dfc3e8832f06621f3c5468a6514760e0c1c08b8500fa1c945cc8b21100a2c2c31285ac97172dcc5bf87d1065e0cc45468a6514762e245918383070201f4229845f17252dfe5b98a8d14ca28ec5bf8b2317362e143948b8b065e0cb41498295172e00625c5ca65151a2dfc5918b9b170a1ca43918b7314762e645ca8b21100a2c2c22f807d07022e2c1984b9b96fe2c8c5b98a8d14ca28ec1c1832d06621f4c149829500322e543938b991642201458586270b592e661af8b66972b2a3451d846108ae2e4e585880516420d7c1ae806096ff2dcc5468a65147620044058b2116162dfc2308b89065e2e2e149829500312e264008b2106be2e2a5bfc72716ce0d7c2f3832f0fa616aa5b9ca8d14ca28ec5b9810916fe03840718b79171e2e14591880117162c845b38b88971f1c8c3948237091201825bfcb7302122a3451d8b0b171e20145bf4b7396e6038c14a8b0b0652202c5c3c37f16452dce5468a6514762de45b980e101b62e1c00c829306522e4c391872916ce117c590807d10022e525b9ca3b14ca2c2c4058b2316e600641498b6896e72dcc51d8a6516f20a341948b93172e1ca25b9cb0b10162c8c1c18b72970f2a345328a3b01c2036c5bd846116ce1ca45908801170d2e5e5468a6508c21174585807d10162e561c08b22972704845468a651476099403e878b097a2c8c5c4880110162c8458580db16cd2e3e585880516422e245468a3b02120d740308487171d2e463ba8722971f2c2c4028b2110162c8c5c6c86b10592e2e5468a3b1002202c5908b0b06ba11640304b89951a299451d87270e4a1a44349801901c60374585880b170f2c8c5c2c78d0f1601f25c1c8b11703013444288a496ff2d9c5904b7d910221fc0024b7b8d2211843934b798d221a4c00c4b77800a2dd6026887f13ea228a5b5cb6b115d2dce146832896e31d5c0304b6f90122c8c5b6c86b10612dae4fa896696d30dfc1944b678e9e1d340304b6588be18942d24b638fa21f345aa4b618696206a5afc069110627dc4584b5d916201a25adc89313fd2d661dc83b50e412d5e0ce86d496ab068c36a4b5387de2bb25a8cb450fe52d3e17787f2969b0fbc5a5c1830d6d2d262a4854d15d92d1e2a48b18968b2d142a1854915f92d16582853f163d2d0e072800700c1) (ReplayFast.packedGroup 6 0x206c1cc872b04d221cc3c084d50f5931460c186b4989f18845df4c41818e02ec05e812f1472310452887e1008a010450c80230042007c61d8a49189228946278a4d06960ab44888913122a246444d88911126225c503893313fe25dc42188450732207429a86170c26090c28680690ba222bc4fa898e989f31245128c4114a2008400f8c4b055a0aa4199833504f60cac5144c4b8fd2312a626c4e30a19312e48c889712ee244444d8a0710ee1f84011801f108a1fdc29a85690a1a28c2624c7e9050a0bd416a4c3b8fc202f405d80c70046007c3f989e713d2226c4488a0712e2211429a86130a1a28d451884ef1875311e19d881c987f21c461f4c45912a23b2621c7c7122228244ec4c4190e630fe3f68a1b142a218c43086210c461e0c03e4c3d87ca149a61cc75d00c130de2e28510986b1dec4304c1793d230464fe89fa980f1db461b4bf78046007c5fb48898c122112126ca190fe6279c44d8a07108a210c2568c36833302f405d819103322884444824d180e292417b87e905ae0a343fc8a29100e20340978a4d14a221b451c4c079442286c00d8c070f921fbc3f68a4114a21b6c3708c34980f1efc3d98c3e91c713bc61c488994420644020800106de092c0cb88e3110a2334065830705fe301c16c82f714921f744444c078fda0dcc5284889804230c451286c3987a0a92126c0bb017a066451081910042007c1268a4905ee1fa45f982d905ae289413d87d1051a1fe45148335055a22244888a4111361b44503876110aa3044528424d817602f40cc8a21182e1b0c13d87dd0322010450c8c3105b6289413e8a290196301c1bf88cd0932294444288b10fe601a44f3824d1136281c6084c17817602f40cc8c410d871fbc3f68a4114a21b0c3ee8c1698831f7461fca210322008400f8c31144a0aa461ec913123b22444f487f291cb11842d6488980822864010801f00020ab4488889b123a25ec1878245032e238c47288851112233445980cd17f201a261dc7dd025e28e442286030c2628d461cc5d70b4d30de3b780689237226448d4c35901a20044058a3d145a28a45268a350ea21ad4359818107da01842f3835f106930ce3a887b098630a1417982d6985f225c4bb4c2d8a1a26bc4eb897498570aa4614c977184f268c48c4c2593fa25c2611c2f90ff930865d089169837279c600ca09140d0a8e2da881c8333064405e80bb0046008400f82a30366066452487e917e6289460d8c010f7a1efc1548919112e25dc2868a31025e28e42b487f7183f21c443b8a511002293260eca29100e2932600c49903222fcc51287e9018e286c0208a190042007c00d8c011452032c14688cd05b622141b7837f11622944034812f049a28e46088a071136244415683330696293443b871790620cbc41785f1092a1c5a608c7e1108530065f98a25182209f448889191136225c48e8977025e0cd451c8c01061d306e5f98a250fd2301c514812f066a304451c89131232224444b893312ee30041cc4c198ad21fda600c7e90046007c1b7837314a221c443187f70c3a15a451a8bf7146106660c887dd0dc61ba45208a3d0fde1a0c36887610ee61dec5228a51101230040cc824b182f210c503889b13ce1fca60ac291051e00620ccca19000201a40cc88b3182727944724c018dc629043f781910dd228f434186d10ef629443b98a4510121bb451686d5081a301c51480410002019c30b819911c6221446680cd09d20dcc6004c1197e62894607c021003e09f41544c0d8196204c0664c0b861e302644d891c980f0a3416d88f7943628541be837b00f90c361f7843e86131d1c41742a3832202ec010801f048a23dc184830b060606cc18686e3054530162b587f6861b06cc12288f7061a0c0c1858309032202f405d80411432008400f8001148206643f788e311ca221444488cd11660334034861109d23004151ca4917e628941518913112224cc1cc4c038ad204bc51c4c018fba1ba451e86830da21b543b0877b07f229445ffc53b10962ff64bf89ed14192fee459894f93ca253a5fcc7e309d21844203853a97ef13942864bf58ef61eba5ddcbbb12252fce14287e905ea0b5a5f8c87b0fed23de02180410002032c0f488d113a223da5f7c27d06820a925f6c49100c12f4e2438bd297d708f40f44be9874e11bc22583db17cf25644fa894297cb1adc35a84930eaa01825f1c6b70d6a124c1f94bc989822f225f0c791098201f25efc2010e512f763b9872897b71f9c3ea4bd98fb2210a5ebc6710e5a1c125eac6710e5a2d843828bcf93f22f2e50489c29793099403e4ba98fca21bc42f4b8787862dbe3478018909b19c438747178456018218ec717163a200c590880916462e1c5b6884d063a2e1c38b8b1d10122c8c4018b21101e2c2c5468a6514760d7c1ae806116de169c2d487cb08a22f244334b6f8e2e2c744018b21109a0c744048b23063621ac432484d8e2e2c744078b0b109a036c5468b8710062c8451d8b6f06ba01845d4875710592ea638b8b1d10062c84404886b16452e9e0fd8330909b1c5c58e8803164220245918a3b151a203c5858b87063a29945d4838110d62e9c430882d06be0d743e58061091216aa18ecb870e2e2c744048b2310062c844078b0b151a28ec426885310620d7c1ae8061105a12245e587d3063a16aa5e5c717163a)) (q (ReplayFast.packedGroup 6 0x28c2475cc5900871efc010801f003a010c51282e10552244c44888c3018a04bc60f40418082328405d88eb1955317e1a0831091d723ac1708a2491d732fc6248bf303220b741758a210346290462f8c6d06de0a1450d8a15003623ac514833b191228c42b58039145a330c44d8a07194a21bc5284cc392620e7413486dd03b6060c51e48eb8fc60dbc3f4837f14a218346528a07141a226c449896f133626d462d8643146216d42b58a35145a13bc20087d50cda1b7463c88eb147932fe16e8c918fd21ff2020c041194232fc64e8021003e32440978a390ad228c462c8a2518b625d44bb8895112e26bc48c82ad05520ccc1a5833504f61f0c5268a290e2f286c011802100361c5c417883102161cac24a80610d521d7451e4c918046007c00e80c51182230c44d8891130a25c462c8a251922330c1998a4d106216bc2888a310ad2178451c8a3509d218142c44cbf997e317a661c34b192132fe65f87f5025e007400f80c5118a224c49a88c11136281c3f48cc318920b54512828d19220cd45144cc386de0e6c6528a5110d20dfc526833b145132fe0978cbe99831f443914cbf997a2894648834b18d932f63f48c1c983f307c51c4cbb86de3122646cc8d0a2132e64b889fd133932ce3e2850c99631f7c3b68840983b0bd43fe4c0d81c60cc250cc75300c123ae3428a4491971cfc3d5430593da23aa022ccaf1039010600f801d008a286465c804119622922020cc0d11962204493804105c232ac51280439892010c528837f10d23072021c80118d9010606387bf00860104010801f003a031446188c51122224c489893505522894624836f07360ccc1828a2906aa2ed46594cb9943214f42a8854b149228e460f8c9c996720045284a19808a328450c8cb314912d364f4889112e22d3265bc751196b0fbc3594c7d8eae31f25a6cc5b14621b845a68a2c9967007c00e8cb185de301e06288c7112e27c44764a19808a328450c836f1892301c5124caf96b62452603c36f018e0b84648833305fe2eac5144a19808a328450c8c0714a221bc6554c898b8a322462d4cad96b625ca603c045194228646038cab85ba329e3f487f8980f1f8450c82e105d628945108bf3180e211443d860d1471301e5128c6d140e226c4b781a3148206443f48c07184615a462d8a30980f283444989b512fe281c44d899b0fc2010451c860d0c86308c2e285b5146203342b588cd145a221420088b1180d31b643a8a4c980f14ec3e08c069433007c00e80c51182231444d8893140e24d46368c59144a324450c8ca714a132a60d186d0994f1fa40638333176a28a419a8c5714492ed61468bb49433007400f80c51182226c50388c5112624d450c839e994b1834651c7e1108931b6063839b073e28645288869149a31b419d837f145128660208a190fc2211442186170c26090c6344ca18a7a15442a58a491472327e43d8c9d8fd21fda64dc4c10f5d32663c7885e992f1f643f94c959082324e600899a9923008400f801d018a0ab464088c2991f098403e4c8d92e61924645c893133d32264bb881d112e280a5cdcb9b140d321e17a87fa990b32044994c838c1e191c250c4a1108132064fe891298ff27f44d54c7d8eb2018263dc9a3118d301e50c8c070d8d2d3636d86e3147a2d345104c798ec61b1a63bc3eb0a4d31d644989ea98e727d44654c7193d627b449a4c6f908a12b44214c6d86660d2c19d8a25145231ae143832a98d301a406688b118cf27dc4664c0d8082303262ac56b0ff906660cc8910970b18343f08b84987f281c44d8c1993ce23b25c2c7f311ef306c42243918a7612ac42041999136281c4224045817a02ec09480c7143628540978a39008a0e4452488f7033229344028803100228d45228a510c3a1fb40938b8510cd0e4660c8c6718aa0e445284c198f7e008400f8c3f1892294451288010552293443b8c1891ef23dc633ca4d18a7201c4008a2906fe294247bca1b142a0e4452887ed18a50e46406880b101228a451a8a4511ee176c30d845f0b5106663df8021003e06641c88c65944a0aa4631c913112230ee4f488ec87230a141c882d50fda29444068c6287230bcc51086e30dd2290451e86830ea220bc15a86b483331efc3d98021003e21b43f98a5113d220344488a2912260a3419582a906b62892022c12f033202f405d8c3b07220e340224c63945231861ad832a808b0dbc51c8021003e007402288ed14921fa46248a25055a244c60c889110e223a452881c106e628845148c4b85ee0a3416a48ed8fba1fca022c36f018e01140208a190042007c00e89e713d227bc44d8891112a25ec489897113f623b41568c5b03822894510828505e60b543f787ed148229441b983751452032c19588cb119a0d6c4408885149a263c458881d00d22fe42e84c4185761ae261dcc41025e28e405e80bb018e008400f8c3b1492312c5268c5f18b2289460c834b055930663f48919112e25dc62d8c191461317e43d8a3898bb15a43fe4c5b8046007c6264c4b8042007c43b8c5514a2312c62d8a2505520ab413d827d066628a438bca1b00361c5a62dc87718b31fa462bc2f50ff131563f48a1b142a314e1c28387189e01f261dcc41025e28e405e80bb143628543ee8c3b14a20dfc3f68385070e28a403e8c4f149a0cec3f989e913d6224444989fb126a) (q (ReplayFast.packedGroup 6 0xe246c0c8690ff10e5e17580c503720e5a6bfc12f00660bac0624d7b9ade2a746bd8d7d85ea29e26bdc16b1af30bdc53a4d77811a02240ed4b5b96b626b26bac2f51ae70a1415e4d3f811a022469f4d718d2e35826b7c53d079622444f4815d011a02243748a7503b635b616e88ec9ad713ac5be46a5900635921e5c3cb153a1a946b4c6e914e9359e43c882c9acb1cb440d4d5d89ce2dda1e5c6a514ea05ac53c897102ba0f2c17a853d1aba2a142b586eb1501358e43a87f89abb138c142850d013a0b026adc08f011a0f4e39587b087971a9453a816102d225c429e8a1b00fe0f2c540856b0ada2a1454683d7079e138c1e9850b0b8e2dda1e9ca1b00fe02845bb43cb8d4e0f1c3528a7502d629e40b0816913f6276c0ae83d507a60f2c54282f50ad22a3434b806f00d6014c028804f1ab613842748d5d15121d7c2f08875106214bc1ad82b3015a03942d58d0308ca18bc1e187e50fa9356e34b8d61153219c402980511ab61d7c43a8ca69ac31f843f18aa51abf354454a4d5d943601fc3de84e9000a2a2443f8881114601346af8aa10bc235726afc5cb1031356e54c8d5b05820af429083331aba2a84401881a9abb21d44164d5b84f60a1c3e3881114f935661bf8a7c9a9710e42b746a58d4a2a540ae808d0112352a6abc7610d9d355609783a09aa704b45c1cb8300d13546047808d00a601443bd8d371a9f1d7c3d54d4d843a085c1d04d4b83460752352c9710d493526387870708e6112a6a3c8030e5a2d826a2c2f903b5350e04f82a68d4b057429e808d01121b6c36e86a503b62a7454082f90ad629e45428d4181463132442c12f0c8d220e44288829a7f0bdc0ed4d3d86fe0b6a69dc2e304fa0cd41524d398c1a210269bc08f011a21ac5fa4d3586de0b6a699c0a3055934c60d182da9a5f228c0264d2d811e02343d84d2b8d4a1432694c53d1a4f138c692c0a30a15348e1788a749a430ba43f94d1f86de0ca268ec53b0a1a346e1fc8d19878e10e268bc4010a75345639688189a27028c688c9f1185e142a687c34b1039343621c8a8093a701a43b888b71332274a685c7d5078233d42cb882c9a13078c0f385890b0e0324224844316ed341e3dc80a302d60b941544d0593ea25621b4c3b5090a0fda1b3c36900b60d9a681c4ef0b4d3406418882f19ff17d463e4cfd8cde19c45988773166d33ee0d181d899f3123c24586b299ef1dfc0d386d099eb2f4c2314cf3892a01842f8875e99e312441f94cef89220fda676c77f0f5d33ae3bd8a9499d30144029808f0ebe1ec2673caf90dd62cb2672c029005628bc37286eb148628fc671c6830d6d33861728cdf8066031266eccdd15e21bac55a4cdd8dba1b7c5554cdb8c122c4a5cac5e71729336625e84b10f5d160641089f91136270c4ec87050b021f1a66bc78109a61eba66ac40d0d9d334e3e7852c99a30b8c4764ccf8a86316a666c2750f5d332e3d882590f4d332611a806092ab275c4aa4cc78e561aca662c6050c85330e522872d147932fe61289e8995708cc0304ca1984a1442632c19105ad314e44d897b0a752e6e40c8b87980227e25b8c77517512d3644d8a07194924ae3068ca512272ff429d48c793da25fa29acb8b0a750936504897a80832e6c420400180822924177804114923284010801f00021efc63288ed0a6a29443f68a1b142a007c00e89e913e2224444b8971118e316c0628a31025e28e41268c53070e0dfc1c28a4d00fa28a443686211022217c3c58a448a6b1efc3dd8021003e2034400880b101228a45268a35148a31943ee802300420d6c3f989e9112225c44d58c5b1462178441a872b0e8e1aa451e40018082328429a8000921722d44e8892a8a6b1f3452487dd0042007c00e890b144a1fcc4f489f11122225c48989ab118e0aa41568c0f018a1f0c199834b145204bc52685351471242e52487ef14821f243ee8b4d0fe51c5e3e48c50800301045248ca100021c5c52848eb86c60d845b847178fba008400f801d0fe627a44f88891112e244c4b889ab13f6231c62d80c5146204a40978a3911d6093451282a9055a303c13d87c306660d2c5148a4d10da1c5a475ca1b142a0e1c1bf8385145201f4310887310be12dc33385af0bd6311c5264001808229243ee8ca10042007c00e87f313d227c44488897122626ac46380c5025e28e400082a9055a303c13d87c306660d2c5148a4d0a6b21e438b4001803a007c650804114921f743f989f1112e231c062812f147227a4448897118b628c44f3889b140e285400d8a25050a0004520824d06de21143018613146a13bc2eb87d50b4a1a0c5c38a3d015a1b9c2958567145909361428a1b142a006c16a82f3144200dc37686e9145a28f42b384dd06190006650804114921f743f989e9112225c462d8a31144a0a144f3889b140e276412688b1110a242c00088eb06de211429a86130f8e28d433684ef0fa923ae14288ea8003289414287dd00020a0c36d8373147a211442186130ec628d452284ef19131a143ea4c6d81c6026a61bc183183f1a144cbc73f0d69128624f84a0849b1f64142824d06de23ae16a82f30dc6288245cc9f5132d223e011801f186d010e034888f1171010665087e90082010c4758c0385ba1fe2475c8eb144a010c3df8021003e00741548c9d122624644488897118625dc0628c5b1806) (ReplayFast.packedGroup 6 0x27aa6d5cdab0c9e327229ac5351ae136be0b582ac9b57180c2d7806f00d6014c0278a8d0c5e18044348dab112629e26d5ca851b5314fc0518d7112e23696448899d190f04bc321491d887e2a02449c7e9190d20ae2d7806f00d6014c02785910bfe18c42fc8da510da192c6d6882b150a151454287cb0fa6224c48e8d71013a028c53c82c3105e014450f82f30ea2062248eca850f961f4c449860312de226c4bd8dab10ba36a448e80a31b6229e26d5c96f113625ec430832b14fa36bc53c83351b5536a64bb8897123225bc44d897b05ba180c42e891d0f7236c453c837f054e342e19a8a7c923b1f3c3e58a8509c6023c044853b07f20b2c36c8da891271fec54e87dd0a860bbc4498d71123a25c2449c09d01460afc53c482b8b2236b4029804f0bf2192c2ff806b00de18c44368da515121f4c3e787cb150a180c2d7882b11260b542a288610ec201bc6858db512f6226c4b78db71a4e29e26dbc97d1122261c2a284e3143601fc036805106b60ad453e820310261c9c54c8d09102625f444889c512f6226c4b78509078e1ae454886710d421c1a6dac54510c20ccc271808f011236ac53c82b51b6214ec1fc8c87153a1ad421e8a911b671b9c5404db18fba0bd454e4daf80da295c16d82f30ef606b26d5c54509c6028c6b88c291b5536b6035804f0132039a6d5c08f011201b402882dd054e1ee413e853b14fa0fe419882050f0a36a654a84011b4f10f454048938f962a14028804f11262a74643837f06c9224e199836f0fba151417787f313d227ac448889312e224d46b880b70735369600b80130b2213e26d1c08f011a1dd43a087ac9b430f542844d9f95322024047808d00a6014443a88410ebe36763b087aa9b1318743334d1d89c614224d7c6050c81225634b88950fca26ba68dc2f719f526be4378d510ff22a5436f8d78912b36242b68a8d154a18343f0856b150a138c1cb8a990ce214f404780890a2e34744b78975113622544bd89af0a76346c3544d1d8a7a15ac5428aa50fc215b4546860d1a3a2a64404808f011a35c42e28aa110ea366e3d78d938ec2210268ec4e3011e02245038a0d1136224c4b7897f1a39363e68d853a9b132a0436e86eb152a29d44e1c2f7138535962f085a4985b0dbc42249c3811a022467d49ab85ee0b5a28bc72d1ab621d455043cb866620d2109c09d072e1a5c29e808f011a014c0288d890a2e2a843af8213153a0f2c3d848af85f21fe21e5ca990ce20e5c1e58a8d011e02343d5886f0ec22a940978a9910060e5c33886970a7a35843068841140e226c4cd89a90c86191c35485c508462a142b58a8091032204457806884272a8402980510d2e1d7c54c8c2d154a1f6440186711436023c046807f0dd21b6c53a8a950f561d846af87f313ce27a444d88911386281c4d589fb17ae1c1c42086a91aca20641d3846f042615e42528101009a112c68288a29abf023404482dd19f530b634b86db1abd145e28b886b0d2e30b428b804f143e20c429080b50166004c00a809505162eb46a886949b1b06a45f9451795320e5c6c485170ce230b46c78d931b1a20c26ccc1a90db1365e0d486d49b2b023c04486eb1a193636029804f1b19364e54c8671072e30b46c485171b1e01bc0358053009e287c41885210166005404a809108ca18bc2d64d8f9b1e2a246c8c5db1061363e047808b00de01ac2bb8d8f0a4218c43334d8f8aee2a9404e83cb153a1f6434b853d011e022c044806f00d6014c0278a1f150a02cc27280150dce0fdc54086310c26199c2d7850b12de226c4bd8d8b8a760fe421c4517954a14f454c8517151221e454686091b15363629085f89b17202443a8a9d0fb20bbc3f989e71136281c422884106de0dcc3b186e914fa2a543f7828d1a6229d228bc8790a2e21d454e4517954a14f43ec8517135622444f48b4e8a2f1fc46c48397153219c4047808900de01ac02986a90db61b9c1e38a95150210e42b8862f0816148428b84650b4936266168a990e561cb45508d5b10ea21e441a85210ae1361e23285ac9ae3138c2854c2d985a2a74199809d072e14f46b88a7905d2318e63182ac9ae30aec15b808d01121ba40ed8a74985b0ccc047808d185a35c43958d8390ea1ec26bbc6950fa935c604e8397153219c46b883cb151935c61998c2d1aee35c26bdca1312770e6c44cc899127535de54c806f00a6013c50f8811101e29f4544835b016a02c42908517002a024423285aa9ae30ccc6168875072e023c046806f00da35c4503889b122235dc3fc87e70fca1e4c3d74d718d2e023c044806f14ae014c0278a1f1ae22a042b580b501660adc00a87f907ee1f9c20b84389aef0ccc04e82dd056e0ab453c4d718d2e023c04686dd152a35846b887ae985b02741cb8a990ce21a5c29e808f011a014c0288aa10ebe200c39683cb151a30b4542856b15021a944fc889b140e1b7454a8d610f5635c66a88d6f8ec234e45524c2d89c617146c2850a879714f42b6856915022a1427183d5185a1aa21cbca990d2e14f4047808d00a601440ae83cb1122230c4998a0b1ade2a746b88d7b1aee29d40b58a791b060a1c16082bd013a0ccc1ad8aa10ebe200c3f482d506de0dfc1cb8aa5025e210c546876110f61eb26c2ccad1041360e0ae8d7714ea05ac53c815d00da01ac028804f050a0af41b587e905aa)))) (q (q (ReplayFast.packedGroup 6 0x27ac4fd8d0f14f232f454e82ef0fe6386c2a68a809b9f0dbc1b98dce9c3b2a24550880500da01ac028804f00de014c422884106de0dcc3b08a7d051a0ca419580e70026005410284630d0a1cfc3904c27984e373270dc08f01120c3270cc3f90a7538561da86b2997f32fc2844c2781e610dc047808b009e014c3a88c270ee61a1454a8d83153a385c70a85f89c2f21e43344d838ea2023c0468d829c2b1b8435983ef1501309e3a887611512023c046804f00a616bc54c880f184e1a0c3bd86b30f622a9443a8879153a2a342fc87d90c120fbc4208a81140e157c6acca091867266c6434c278ea2023c046806d00de1e4c43587b096971a0c5a5497792ee309c15348cd86e6210a079cc330cb614f45448437009e014c2d784e901e62a742b4856d150a17fc54088cd15220f54284896f1412281c6ac8aa51016184c6e18e138fc2364a6acc7e510be1dec6d18a9492f727f40ee891f061d25664898840919b03cc54e8c330ad215b45408a85151213a432d853d0b5e2334552880b0c26256462c8a7892b31f840518d7112de28244bd8a070a760fe420087e9152a1a0c6c986ce919b30cc32d80f3153a15a421b87e510c62a144668d5889f3004c00b84f8919b1f9429e85af119a35c44bb89a31232315c53c82e1066a09f415348cd8fca028c451cc5714f103ce5448c330cb6013c02980f30c262a944518dbb0bfd22ce459806891472a240798613154a30cc32d87038ace2a04047808d1c2503ce61987dd151213a432d853d00fe16bc0798aa510160bbc47689e913d6279c4fe89ed141225c44c389db141a25ec2c385891082211429d824f09560eac03488b113ee23344ad8703150a17ac6f38aa08e0735c428480f108de032c22683070e061f1a079c2ef18662a24274853d0b5e23b44f489fd12e203cc2f58a850a120f1c29e87dd13ce28244bd853b07f21fc40478089087215ca079ca8909d214f43ee89e7141225ec29d89e913fa276c4c389fb00fe286c2d78aa1100a206440e85870b1211cc19980f30442128c1d580c7009a228c5da89f514fa21fc4ac8301000a113433f87c69c271ebc3708cea98672a2402780530bf230cc2fe4d8b8fd6217a619ca8d086e362c54e856b150213a43028c33154a202c7098aa50fc214f454a84010a76260c4d18a111b9a364c5524e1390ea023c04687b10ea22a444e18e118dd629d2619c56b150221a43f2885f011e02343bd8a950dba30ca6dec751178d36ee047808d1b79362e6c58aa510d6023c0468dbb1b99362e28f85af0fb22a3430487f10a7a15d42748d8b13da267c7084d8b811e02244bf8d8a9c2318246434e0f9926190a706c2f11abe29d2705c6e11a6e2a52704c9a31341381e199832e9c0b00540718d869c071fb44334bcf979e1c1a700c7d308c22dec19385ac9bff0fa43594dfd8ac61fca6fcc54b190d37c66f886429beb1cac35a4def866620726f6c8070682207221bcded0c0616bc21b864f10de2a3454e8c478fba36c2448c807188d10de6f78ded086e16bc4488a9d0fda023c04687f70ff21ebc2b582f70ef62a0453a86e515292246550808f011a37d43bd8775152a2a6440187b119d21cac40c89fb112227a46fc8dfb8dc22a026fcc08f01120fbc21f853d1bef0bbc4764df5811e02343d74df386fe21826f8c24d133537be21b806f00d617842f5862a9bdb10dc037806b0c5e175c3184de79002023c0468de69bd7023c04486e9087e0fbc5484de9970e20726f3c7b10f5e1cac3b088191bcb2e1c420491d811e0224373891c9bc7190c40e8de1982226726efc36f10c13776182899e9bb702b41614dd9871a190a6d8c5631b61375e6e587d49ba31c6c198489b8e82023c04680891b9a1d843b987b1152a20a443a8a9d0aaa3744503889b13ce1fcc36d86e305ba0b8c5488dd594ea29e46e9c18303b537464208849101a0dbc6e7cbab14f93736047808d0f5e20943d54dc3811e023443a87ae97f72fec0344db58aae321a6d5c0a3055126d64f689b4986730cc5484b4f8d161c82415c55d169d10de54286030b5e01bc0358437154a18bc31887e10c96176c2ca8dab15422a74400854305de23b44f389e91136224450389fb108a343c40e836f06e629e41998c6b14f910de029804f086e180430e85fe886f10dc6da882b0fca15c2415c4371b6a20ac2b885af112e3602694c051143e053c0c34897950a225c685c28514f1225e16e827b1a52028c4bb889712320a9c1468d0a905720ac035806f086e18ac2ca8db50c0616bc6e14dcb8026005434a4dc992fa27f44ed4dc38faa370c5d2868316de2a44109809a9b872a14546853f09c601bc52b8dc30d0e105c2b7808f011210e409783c70a12371e4b888911b8b26743214dc3952a2a1429f8a911716370c5404b8b8fc6138c20083d50a762e2c2844dc3811e02246e083bf077210e26e0c08f011201bc52b8053143e105c1fb84389b4721a436f87f914ea368c17c8895014629e25b7ca57143e1a345b7443790562a1427186030b5e023c044864b1b562a743ee854305de23b44f389e9113622444bd89710a7635c428483f9078e10dc54080a308020f5453c8a9515221fb46dfc2850d061f526dec7af1b771ec43bd87511b732a546dbc6db152136d65428dab153a180c2d78a8d0a861f746d8c2ef025e1fcc3218c8b9916) (ReplayFast.packedGroup 6 0x2f8c73ac02b0d6d39ce24784de93b7276c3e34e7182ee1ad2647c02f191d39be3c1838110c139b613a87830f5d39ae013802b0a5939a656b8ad515b62b646d0c55309ca3682733c38710c5399641687b1022e398e11783649cc329b403e4e5f8b4e16a41e084649c7719bc3388b2e9bcf04242d54dcd876a11926e4cb130ad62baa6c7c027022631f26afc7c71b9214ea475ca3f11d62b224f5c027005614ba4bfca9512fe2a943f58a9105622a743748a750ef635443458ca892ff2a544b98aa105622a7454887dd01e616bc400897f151a175c54285430dd229d4715881913fe27b44f58d5f0fe525fe4b982b1153a1f742d786330c1a2a8441b887d1bcd25ce1588a9d15221f740798437011e02242d785db0bc22a345a28a8509c638ec54a86e71502389c6e68aa50ec21dcc3068a991012210450689ed12e625fc6c785089c770ac46dbcdb71539367e13e82a492e327f44b88d2496ff1a143594a07941a281c4f68a0912e6266c4d0c50b016e190a44dc643112f02dc6b8451390d2226a158c0f30a26178454282b1152a360c54889a10fca368c44b49a18a2621d41588e3a912f144c3f28b7e8a2703cc44b85d7151a0ac454a85af1b3e14f42b58a811542144c55288010c1a04bc321899d134227f44d189fb1422343c6528cbb14f1144e3f2886f0a25367e6cf8aa51cbb1f9443787f69b3f16bc07982b1112e175c5468d9f152a3904540854715421f8c047808d0c1a39743d587611cb635666ac8a069cbb20043f1872b0e7e2a643b18b9b1cb5367e6cf8a909a2b200c68a4e5b900234e2727c8011031367e54a86dd1b3d36966d289fa9b3f39045404897856210dc047808b009e014c300887b0cd215b444b8a809af3028c5018c2f1ae1226e3f2885e912f2a5436e8a91011e0234036806f0f621ebc39f87930fca144e3fc86e51af10c9e3f4828d05b50ac628987e7086e0c9c6cf851301e60c9c44b85990bc20ac45468a85154a1f84306889a9c0306a416d489781e60c9c2f085130d161f9c21b85af0faa305423085ad1c92380441287f7112e1fe2193c2b10a261a2c07987e7086e013c029860109de1f5460a868b08c216b4724832717b9232e047808d0ee6232a6b0c56b1c350ac6289868b01e61f9c21b808f0112287c02985af0bb6175c5508a8509c6358455288011c9e2a042b6843d087e102c1e383f70ffa0ac44ff89ed12e639662a285089c9f10dc28980f300da014452b806f08321dcc72742b1943e295c40c8d0f0e5629e415886b49caf32b42844e5593da25ca727c68b0fce1b3c208801709ea118439485ad04060c9c3ea4d618fce21c46b04d9f90d235863c2885e8a27144c54c87e701e6013c02985af16fe2a8440187f710f621bc5468601154a13bc3068d61140e28244cd8df89ac321ec546886f154a18343f087e7194a367c1b9868314fa352e14687d496ff21d43fb451381e6023c0448a1f00a6144c346868316fe176c2f083f71c9e352a5bfc0530a26013c5bf86010cb635825bfc6831522014c028875f011e0234044856b150233a43d587f50dd61b2c0ec8a748a272a645bf8aa1100614f43f3804f00a616bc72a865b151a1804289886f154a1f84306812f0c8626744d089fd134627ec5088d0f1b3e36fc53c4e5596fe35824d6c9ed135935863f387f915322a84401853d01e6023c04685af1ab61ebc3bd8aa51ac22a342eb8a8509c620644ff89ed12e6142c0518d7c9ac31f8455085af0c1a379a5bfca990fce03cc50f8a5700a616bc2f08d8310ea35445488d610ff22a9440488970faa13d45bf83f71caa36545ab8a749cab03cc2ed8a8d0c1a17845428dcd0ec2138c29e884107f2244a158c2b102fa2dfc3ea4e53941a23164f688c492a727b44a94e51951a175c5424e4f8d923732726c8091085392e38f83309c9301ac0278e44982b287c52b8c149c8f01ac027828d1c8b0a440724e35850a1f5270bc7610e45309e097864881e710dc047808b009e014c0798c270bf2385c2ff4e2790d6369e3bd8d8a984f38d454e8e270bd62a342a48a890c0a1f742748e45184e2a44079808f0112373469b8761154a202c4208a0d13da25fc29d83f90dce369a722ce35153a309c6dc4e438db62a52720c08f0112295c037843d087e0f8420b4e3f9836210271ec08f011a1d843b187ad0e822a6271ace3501e6327271dc08f011a1ec4036806f0e821e4c6e64e39825e0e6a71bc7e70fed38d643a8e269c6704bc1cf4e318fce1ff2717c2eb14e9389e21b808f01e6022c02780530bfa19a443d8a9d1c4e38b63ec8e249c4f10dc04780f30116013c02985fd0cd22a245508805184e2a4404485af0dce1b6c5408a95087a21cc1fc8aa50c2613a471588191c4e27fa715c08f011a1cac39687ab0ee62a6270fc19d0da138763708e1e984f10dc04780f30116013c0298c270bfa19a470e8e298fba1f8454e88711549387621b808f01e6022c0278053184e17f43348e1d1c4b21cc5524e1d951203cc0278053184e17fc2d78e251c39389e4f6897f0aa214ea712c3330c2613a4550880500a2013c40e89ff13f227b4504897f140e2114420836f0ec2386c5408e25153a31241b64e258a9a14ec37083f9152a388e3418e218fde1b3a70fce1b15013876544861301e6013c0298c270bfe2a8440285af1c3a283450589ed13fa)) (q (ReplayFast.packedGroup 6 0x29a44fa8a6b10312d5e53885fd0a4d29c629681150a4d29be1458a6d89e61f5252cc4370bbe2962535c81b06822b1c2da8ac494d320144038ad894cf08943914a658a922762531c9870b6a276252bc0130516295a530c54b163d297e5638549159d2976018802f0db127de0a689f694b705ac5f74a598b26178c504806094af02b452ac2c1057e293e119818893eb27d456c8805103128de13e8a1785be05ac1524a1588c20f12504c72104561ca24fec12f05d60e824fbc227030d27d656d85b515b127b63f28da293cb15045c549e38fbe31e200cca330031276e52789da93b328ec4ec49d79496275a4e8ca5313a1272e52389ca937b28bc4de49a7944e269a4d1ca431345266651f89989323288c4c8498b9456262a4c3ca37130d27863f78e0093bf1f9c5ab407d943e01f24c2ca1f1309260e50e8982805b0094016492f803624ba4eec0291d6d00de01280368073009401c4035810200d203eca1700f90046008807c801f003c03e400d801a01f200cca610031276e537801893b3299400c49d794da00624e8ca710031272e5358018937b297c00c49a794b600624d1ca690031266653380189323296400c498b94ba00624c3ca630031261652b80189307295400c407380e60062038c071003100c60188018805f00bc00c402d805a0062497ca15003101d603a8018809b24bc0264005925e0012450c92f114101a64cc806891532744454488d93a22232445c9d1111525ae4e8896a92bf27444af490593a2241245ac9e51169221e4f2888692cb27944de48dd93ca237245fc9e5117d258e4fb89ca92b727dc4c8494193ee256a479c9f711e5236e4fb88da917b27dc45e48b793ea22da478c9f511e123864fa88e091f727b447d493f93fa276a1d8c9fd0761040e4fe8102927b27f44c3491f93fa247a46bca0911ad05265048148924b28244c248ad927a22b2487c93d1249232649e88c88903268c24048d39346234a486c9a3131524264d189828447275c11147c793c61f1a47ec9e10f8d23ee4ee87c691af27643e348d593be1f1a340c9a70d0112be4b284ae8903258c24043b1927e0ec2469c94107610a0e4878282916f242414148b5921a0a0a128c8fd04a1088e47d82228293235c0a4410391a6040a456c8d5020501a645b8068915322d4034404d915a0132453c8a700992236454804c800b2234002488b91160012443c88700092f7e3498bde8b03200c2c04d0990223422781c68d1bfd3c0634686b299071f646414eff96a22c7a745c0311d15375e04b8dd69c0b13dc7024bd590062f5243fc02110fd3b763428edc9cb71f8472d48eb8ea223aa77ec56b1c8133a60468ce898f319dc63c4c358fd630d2744c0311d1138061478e009deb1fbc77a4e978fde3a5a630c28718c136fe3f78dbe9b7721ac6dd4cf78d1e33da77dc54919a12f860188be097bb1a2c5ee4271810a09c2053c01f014d05be010816e82e300840b843db80460f6a5f4c02317d10f6601183d887bb008c1ee4b578d1e2d5a266c087099900d600e80349df320045b04ef790022f625ebc80317ad3ade1138eb69ce7023c7394cf1805633c2677c02b19dd105e0188416882300c420844138062104a20ac0310829137e04784de8163009c05840b3804e02ca13cc08d04f104ce0458132826b022c09a4037805a00da09bc08b026d00e6016803897d7083c5f54bc980622f221f9c02b07e502d601380b4831f00a40c741ad805e06b21fbc02b07ed0fd601583f4831b00a40c64189805206220c5c0290315061e01481869b9b12146e6436980560da246cc17502fe081243fc66f0cf219ec002817110fe27d446c4ef5851a3a5a779c12f05c20e6a778c1170c023bbe02f836c9ddb117c2d24eeb88be1c82774c4c3096a1eba773c7a9096e1ec2772c45f0d161e1c3904ee39926191a4e4c9d7139127ee4fd87f28e271c4c35a4ee1854a24564f689149d97184c57d49c593fa2712458c7e510c122964008ecf0ed201a445889f7114a3b2c39a873300993b7e1f686ba9dbb1d243908edb890a1aca4fdc9fb13d13b66091832a9daf1d0c3a280609dab07e41944ed381fe2072768c22b04093b3e2e58ecd86a62072765c81b10320d4c1a885c900993b2604f8353054d3b1e07f82a6915701344cc88aa9d8b184c761c4e90a753b062da8afa9d7f30444be4ebd9002206a485c90b00d125264cc89489d3b3a743234cc199820ca24a3c9e5128d3aee04e82a69d7325a44a2c9f712893ade0a6818c82ab05540a983289d6b1f443428689040a0ca2759c3f90d9d3ac640285b510313abe2d7864293f727f44fd881a9d5b1e144334eab8e561aea754c76310812dae2668b6b00d13a9e10083289d4b0f8c3594ea383220762750c1dd06613a7e2748afa9d3b131c21e4e9b87da1aca74cc331065204245c74a198eaa28626ebc0991bad25364fa894c9d2f068c1694e958fc22cd2749c4ef0bc220c46818e918b4a08dc0848bd300c13a3e2d785e10c860b663028ac485a30b643e682d099531fbc6544e8d93fe267c2e5881d01f2190a6cbc68f0fde365a745c411096613043d54e8986fa2f22743c25f04091b0e3d987bf0d853a162fa85f300c13a0e2f785f100c13a063058647093a14ea73fc05d00be0d9273ec125071139ee29f8d1c9cf30b0415e8113016539de19d8ae097c7) (q (ReplayFast.packedGroup 6 0x138c7a48f6b946a2a1c5578b1302d60b9c3f98f6b13d13d2613e84e31ee62ae47a488d713ce34827a4cf730cde3d246c58b311eab1ba455a4c0395622c7c56382e704fa1fcc4f4893f0cde300c6c58b1a84d709ac20fc5450a962bf2135c26b15fe2cac51e8b1915922c3428985b104fa138c7ba8c25127a24fc2848587075e11bc20f853b049a266c320849b1ea93d5e1ed80051295107e2d8850908de0ebc51e84a31eae0ebc51e8b250f0a2c9c33f841f1edd3dd6271827d0b6225f44ce853b1eea16c4320849d147a0eb44a6896f124a161c2368f559eaa3d5e33d86771ec93d567138b249cd319fc7b7494d875a1274284841b08ea2532135c26b155a2bec5618b0709d209f428987c7186719bc3388b010f0a2c0a135c4e304d62abc5628b1504fa0c2e28987c70cde19c45878785162109ae2718e690b623d545538a2515a2144c7bb826b184a24f4284858707aa0f3c7bf853b049a30ca135ca77144a16c4271897d133a14ec3208643093a3d5c4b78975185e24942c4858701920eac23688fd05020c041858883110e2d744ae88a7089a09ac0b482229eef19bc3388acb0f0a2b327abc0b70a153d562d884e304fa3dcc55d85131eea3d263378671156a1e1455b4e6989c62c845588ac70a2609f4683cc030f8f1f1c48d8a36980719bc3388f5692a33cf46018f7112a22d147aa8845141a282c72a88c718ea341c7a48f7909d214ec7bb8aad1cd22c127bbc93d17ee16c42c3850907560f547bb4f79965239a45594f779efe3de45538f4d84fa24fa7a4caaf162639a67a68f329a0f2ac458f8f4d1dfd300e79e8adb15ae2b9c5148add157e2b642d8853f1e82211468384e5141a309449e88c71cd239ec6b885890b0e10641e780a51f11254679e8f7112a22c2457f8aad03322b0a4a8cf3d1ee2138c4a88b1716162c3451a8a87155e2b14422853f02d6282c1728f6a92a3138c4a88a3d16322b2459685b10a7e09f44228a0d1416284472a88c711f624f470485090a760eb42c3864108de106c60149518a8a138c4a88ad3154e2b1c51288450b6228345058e55118e24f4284853b0b0e0f541e78f7e92a325444228b231ee62af24a8c27d09c628345058e55118e23ec49e8bf70a763d242d88587094625427a4cb21156205ac7bb469f9e921a7c7c6c7e510c53e2e4928bcb1a121c1a34fcf3d0d3e2b6c56b8ae7145229ec56e8abf15b216c47a084e50fc214fc6838c25127a39a42848d710b12161c20c83cf014a3e244848a11108a2104253824f1e9f3d3c0654f898a763de449f80cb1f0f09fc7c1c887119d341e56b8adb0a7e1f8456c84e51e8216c453d897d133a282c29d86410c862114420849d049e010c454896d11a2341c2c489891caa39a4284841907ae1332683c0ef01951a7e34f8f811f063e1468387e115a53e163f08b089a0f341c3f0853f16453e0e3f08b169f031f845964d078fc22c8c55e85b11a4e25e448d8d0684471cc4111469f9ee23cf434f8ad315862a9c5638ac9144a29dc56285b109ca14fc7be8c25127a14242c4858707aa0f3c7bf853b12122844422884106ee0c1c2538b5d127e19d44414f7f9ef224fc14086df1edd3de633786751edd3dc64068813162d1a7e79e869f16122bfc0cc8aac9edb1bac7b7469f9e7a1a7c58c8b2d161a16c429f8f711ef9300e251894d87b6250c4a68b7d0cf6102234fc27d1e7a3db42728f7915622af45398a210b6214fc7be8c25127e1424337869f156a3dac3f38c029efb282c7a14f798a8a3de27bdc93f14153de679e8f7303322c8a7bbca8b147209f46128c81127e19bc339867516361f9c601827d0552367c0528333067a221c41888a70b5e3d9a7b9c4e50b623dcc4be899d0a76190400082e5010e12740b584e51eee19cc33a895112de25e4492891b0b12161c6cf80c908da3d4a4a8c6750ce619bc28483d512a13dde272827d1eeb23f46178d269ee716c47b8cc251a4d3dbe2518951881200144a84f6d9e7a2c5c0cc8aae9ed709f46128c81127e0aa46cf86730cea029419e8b7d1a5e3da62e18f6787ae14227b2c44d1ec7221c4ae4f618cde24fa7afc6e9155d3d267a48f5d8fda218a7adc2d9158d3d6657e860515f53d5e58d878516393d267aa8f3d1e913d567968b3e9ea70cf45bb4f49968a3d047a48ab916522b8c56787e103330dcc0cc8a369e933d047a48f5195521ba456e4f4f98ce2d727a6c2e70dd22b227a4cf491e970bb41718aa69e931f647a3c7f31e8b279c6008f4386e6211251bc335146d3d06406880b15b13cf679e8f3f8c1a184c5854f3d9646181458b4f3b83e61c9279ccb1f0b6a2c4a79bc4b5097e10f279ac2011d313cce3f98b470dd215245584f3188661eaa797cb230b6a2c5a796cb2d0dd22af2795c3f10d713ca60d386d89e4f080476b87229e4b3b5c3904f2380f612ec790c7291412080a78fc80710062b8278ec4bf09760f1278dc07100ea18aa78cc12f0c893c5e25f84169e2b20144018b109e272adc58e812f05d60e6a788cb3b0e5a2cb2787c12301c93c36037806b0c5d3c2e59d8b2d1e130cec3524e75805239d2783c029004e0b02316c69305121f52314c62d00f218a2782c07500e218ba75bc80710022b9a700c4f10d221f526d1cb49163e158457a4a618aa2298263cc68d0d9d2e2e6fc8ada94d72c642da8b0c93eb) (ReplayFast.packedGroup 6 0x32942408f129f1f1a143a3882d105e1acc2488cc9822e17e217fcf3d1ee20bfc4848a111e850bfe34b82ff09d214ec1fc8a5f0ec23d6c42042ff89d229047a1891304fa2c042d88f43141a284472a88fb1c12362a128c26b1ee20bfc1288b2115a22d266198b408903226450942519e7a3dc47c78a5316462a9455e8b1715a6094429e854719922be2128c27d09d22a94529833505be094459a8481167619dc6af88d70802244457c82a70ad60fbc04e87f70f9614b2240c6850e8e1ad4416882f04663a12128c4e904fa0b7c19a8aa314a21a0c3f387f70ad62be40978b4916763e744628915118e23ec6708d9f0a7619f433f809f02ba059c1fc83ff11062df435b86b51a5e297c36a8b5d078e1cac2d9844309961d840c8837104da079424082509f3b04bc19a8935133e3bcc4fe86430c8e0dc413785b70b6613245c14b498e8e2d243594f8f9e7a3dc47c78aa7158e2b142a584e906e632945068a111426231c70488990a761fa453b8a250fee1fe42b582dd158204bc1ff8643073e0e6c2db85b3043209b45c14f8f9e7a3dc413e8f9d15622c2c2748373066a0b7c4228a0d122a23ec6cf866d1f1d33261f787f70f921f2c35b86b314e21d6c6644f9d9ee230ca7cdc6770ec624fc7ccca0b10813e5e0a58d970da23e5626084109693147c4164a5f8d061f9c36742ff84d63cf47b88a5f162a2c845688b3d15762d04274827d05ce15243f989e913ce320449e893f18020bfa52fcf7116922b4c5638acf14be3d2c1b98f938f8e1fca5a4cf7104fa2d2459f8b23157a2c5c173854909d21fcc4f48c81127e19b47c8cd3b1f1f05747a34f8987de2be27a3c7510d692d2679e8f7116922ac455c85491e86283463a8d2096933cf47a3866d1efe283463a8f5b163e0b9c3f98cb716913dfe7b88f429efb14ec3f78eb285ff0b9c607884506ee21043e0854911da279c4f8824d1c1214ec34f83ad09560bfa7a3c27d1ee23d1c5588ab9155e15242748d5f127e0fe450588410d821d847118ab49e8f09f47b88f7d127e13a45858b130a920b9c7a34f798d061aca7bbc4b309bd09ae79e8f7104d62c645648b2d1ee73d0c7adca131132128e1b9830b866a3bca17fc8b305fe057c443426b8c520bf4135830b09463dca7a9c37717053cce3e882d48947128c79e8f711e662cfc55e8a3717763bea799c19915723d2c79983730f8f2d344f344a39e7a3dc4251430b9e7a3dc41858b17155e0664562430b8f8e0c2a747c54b16411f1e3e38c038a962b1a3e3cf710a96128e591819915610c2e2748f7106161f1c1b784a315a22a7c5268abb168209f40b58ca5141a245447d86730cea3d4c2db85b31805128e1b784e91eb62b4c5538a2514ee32947478a0d1416283c50888c711f624f4704853b05021fa47bb888712ba3de42c386410b12128c23680c9114e088c2264f79944a1fa47bb888714ee16dc2d988a704463db45664f7787fa3014560422382d20cdc13781e304453db62d78bfa9eb70dbc274827d1eb6235c49f89111416211451b8abc9ed71b7c59a4f5b9eb619c433a867304fa0dbc7b58a51146e0b7c19a891119023024499830f073209b4137888711ea07aa7b5c16b0cea19cc1b78ca5141a28447a989151c1216dc2d9869f0002300a3e3c4e91ee21f1c5698aa7144a29dc5688e8f06e632945068a111426231c47d8e09113209ec3f482d505ba04bc3238e8107360e7c19b826d1102190c23b81011a5d3a3e53b8a79144a289c27486730cea19c45668373194a282c508893d1c122fec2d78e8f1d0a161c320812d041a11b45bb47c79ee21f1c7adcabd18670dcc19a8b8b994a284c4a8c8991de51f1e13e84e91ee2254461987c7168232945068f5311f51f1e13e84e90f8e13a43368671171617d41588f53108a294c59d8e85146e2d9c488882f124a08a42c384410e4d3d4e33a86730cde13a45068a0b118e24f429d858700023db2619c27d09d21f1c2d985b70b5e05ac339867517162a7c5268b41194a283448a8c0385ca3d4c6cf4b8b8ce22e2c59d8bfb8e8220b25c5c16b194a283448a8bfa92a309f42748f7112a21f1a17fc69f06ee2104255888105fe16dc2d98d2f067a2e2a4a8cf7112a206645a0495182d613a47b88951190224f460182ff85fe1622601c5af02d62fee418833317150bfe17f8b8b85ca367a4a8c4e912fa14ec7b8899d0d3e282c339866f0fd21bac4a88c0515f125461bb884109562fec204469f810e020c323430b96462ac40cc8ac684d71a7c1b7895104d60c2c55f4971927a16247c4858686172b6c56b853f15b213942d8897115b22b6c3028ad70b6226745c5426b84d63d647ad8d0706162d146018813155e2c4c0b58f7698073d6c6018b0b09c63daa601c4e50c0a300a185c30b1026204458a8c331621341e58c860516190c2e7ad827d09c6341c3028aaf06162c52683c27d16422ac4683851284d709ac409881115f62c2c5868aaf158a2c54588816b0a7e30cc5898f7785ce0cd43614c338a2609943c5838715132a24008800d001e261a135c26b168a30cc57f8b29147a2acc58c8ac9161a3dd6173827d09c616c43f989e913ce27c4612893f049a3d26704853b1b1725343204c33968a3d245568afb15862c14274827d05ce1fcc4f4893f0cde30cc6c58b009e93138c6018f491ee72a9c3748ace9e93))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6481289e913ce304448f8c0110360c3c421872b0df607743b090110e462c72812c4fb1dfd408e2e28ded20432d344fc4feb8c1e17146f689ff18ea3fac55c82e91fd13fae27d8577168a3faa7f6cfc701993fae2e28ded13fe245472a827d0682223c5a482e715362d7463380cd014a0aac285815f09cd2d262e28ded13fe39544478a031c1227e46008c75122a0d047f48d9f1f8e3d2454d815f16910e4630b83909fa3185c4898cb09f270b9c13e834113d2279c6088c81123e37b440d8fb31b3e3f1c153847f02be140469788a7110e235c63988f10cfa3f42732c2e51bcf17146f689ff122a09f41a08b9696930f34475c60f1fd50f3644083cd16b9094617e825116922b4c5538a7915a2399456185e11bce20c44168acf0dd223aa732cad1158e2a9c7c98acf06e639945648fed05ba1b7c3fc87e71595407e69783cf16f940763f386d8a03719c45665019814203127f6c80d0dbe2b2c71b853d0c1a32945088a13025e382444c86431c7216bc7f64e65901a0bf453c8a27202e2b1c3068845142238243a88e65105a131c2d7853f0c81405e418882f0eba2e5280ac60d158d3e4e4068ac70aaa0dcc5638f4b1f250f3669783cd1105404e255853aa01b19d433988829693094417e827d16922c8c5908a3b151a2ac4406900d15fa13bc2f08de710623a4458f83330c060b9c7a18fc3141940365918ab1151609f42bb833505be40345cb50118d061a1458d900f8ec62c72806c2df066a0dcc406827d122232046048c0112660c441878843108a0e6c12484ad01de31a27b6cc6701992d2613e8b491eda2aec5a082e506e64012805cfb51a4a139e2738882a0130f1c35b50078d0a1ad2800c15304053dce44388cf01993db65a4827d1ee61ef44068811157a2cec17280a3200224646178f6d1a49400615382a9066605ac1848b2c9ee73dcc55e82e504fa4004802c3351fc1400e3f38b34a00314fc55e8aa314a209f427180a3066a0dc409782a712222464640824d185e38244998d711d0227f42e385c311023ffe1378d2e9ffb25dc6b84ffb819a0c427fcc28f052227427fbc3111feb031c2d34ff38aaa1fcc4f48c251fe322044598b5d1a5e3ed444383cd89ce0f342844fef98ea24827f6c33310613fae25086409fd315543f94fe786223efc1874fe58c1a3d0a7f1c4e70cfa23ea7f0c0a31de632141534fdf8d2607dc3914fdd81460aaa482c0cd11a224141384fdb89c623ea7e3c27d067e3ef605282a69693094417e8b49101a20445528abd16822c2459d85e11bce20b459f87470dd22cb25a4c25116923ef47e38b409fb30044006802e9f8f18347e34fd7854e03c41884fd58e0e11cc3874fc7960e2aec59e82e71bfa279c60088410ec23f1c59586e30dda2ccc57b86830fde0fbc3688f7f8d6e1acc0a58f7e9fa7319c4798fd183d63f3e0668314932f1a0c4cb4fcd8d0a1d2c35c4fcb8522026a7e4c6830d693f1e3748b3c9f7b0bf47b98a53154a2af45848b3f09de1784418882d1d2208dc3748b2d0e8e3ef41b24fc583220b6a7e1c91518ea0a9c3f9809d1f8314f42954b4984a22d2417e8f73154a379c5844f738c1a3dca7dfc24918d13a46418882d1d22169a749cb67105d379e2f08831105a08dc27789eb1d26379c3a3875b00c23ef608481130b5614bc787c4bb1b99379e2f08831105a08dc27789eb1d26379c089806117a616ac0488f0e9bcf08dc27785e113d614ac297856b09260fd403083b51bcd344668887f29f771dcc3674fb9921e284a7dbc3c70a193ed62e385c317013ece1738f4984fa3d227d8c15f02ce35727d7cc290a213eb672a85089857028c6158d258aae34927d5ca9317053ea63768aee883b107420d86409f4f19f4276893e9f4b16cc7d1c4cb0c813e860dd83989f3f2cc455a8f9d85ce1fca7c7c6b70d663dfe11a81869eeb33e426f4f49867a39a60b382a485ff13b45af426b803e008415442519ee23cf4135869704a20bfc5838b1516422b445268b410b6209f44d08f429a27344c3f949a18a7e138c5068a111caa231c7a488fa85ff1a5c79e8f7105fe2d144d08b3f1646294455e8b09162e3dd456949a185fe2d1479e8f7113422a9c5678f43141a31d46c5c2f111d926867b88f3d05fe2d147c7827d1cd213a44d08ab1163e2c741738f9b1dfe362c58d4e6984fa2bec5578b131622138c1738f9b0fe62c3c6c5c9e70d060934600853b10820fe43b08e20934309f434b8f711efe13a45068a111caa231c63a88fb1c1214ec6c588ed05ce2ab451089a098a7314c4f34d8b80022c144d0c5b11b150bfe79e8f7105fe2c8c5848b1715a614fc2d884e304fa3e3c59d8e690cee24fc46b899d12de2682734c27d1612138c59185b10a7e294459a87e70fee15bc05184191ae225bc126892511ae14ec2c3867d1cd13c4e4908989140f342418742ff9e7a3dc417f8ac3158e2b14271853f0b62281c7a142ff9f1e3cf47b8827d05fe14f471b8f1309c614fc58e8f9b16353c4e57d8b01160613a47cd42ff84fa3e3c79e8f711e2613a417f8afd14722a2c58e8f9b16361f9c3fc82dd1e86283472a891511f619f433f80a31ae20a9c5be85bd0b720cf46974f1384fa2bec58884e31f362c3c3f387f905ba028c7a18a0d1caa245428682a9078e057467142ff84fa3e3c79e8f7109d20bfc7cd8373066a) (ReplayFast.packedGroup 6 0x24544928c010c1213946cf88410b0e23ec0af84a7075e2d7a1eed04d157a0b94732904d161213bc55e8aa314a22c8c2bb827d04a20d0417e8eb707ba3f5c31b8911123630245028311061e37b482f881a8c6f2c247c48b3f05fa3adc7eb8aa314a209f41a082a714b62cb431b89f914063024704831111a6408a31bc34104fa0a9c04e82fd1d6e3f5c5518a511bda16bc2e4852b0a5e14f42b583c715f200cc81784eb07fa18dc13e90549f132c243748b2d1f12246c50289f31bda1fcc2d790669f132c241a086e9165a09f4153809d200637b44ff8c751f121fca801c34104fa2c2417e8eb71fae2a8c52885af0b923f0c490905487bb39948268b0909de2af4591857704fa09441a082fd1d6e419459f83dd13fe27e45018915181238241538a5b165a234c82b900291a71724469500384fa245455e8d9f02be3d245518a51204622ac817831511f2091c0f5867d207d234e04e8b0911a614f42b58af9099602dc32448d38a5a0fbc80143dd96122af42779065167e15dc1a082fd1d6e37b4767881b0b921cac46989171222255412683dd041a1cd439c8b3b165a1a1435a8187029e254e3f487d487bb2c245518a511702229c4a389530a7a15ac57c803306e20ea68348b5d07fe109429d86a107520f72212c4c907fe1092834c60b16b9254e2d7895320072be437290030fed254e8188e371ed62cb2469c5af1546294413e8d9f1e920a9c0af88ab013a23e4295852f0a7a15ac1e38af9006640bc27583fd11a6408c18a86379242254c46384250c6e14ea469c24703d640f438088d311f94196584827d06821ba4596906513fe245463a82a70fe602747c4c53d0abe3e2429650658dd22cb45848ded0b5e419448d89f30fe6419e29e855f20622be2832c34116121ba4596827d054e027429783ef20c71bb457c504d9cca15dc17e82511d6e4134558837305ca31a65458a3904fa0d0460589ff13f224546048c01054e0c444218c6f01e237d46344c0b84fa0d046f6881b08fe302c5a980f501fe0c441539061922a24825a9c5d1111a264a377cafd04fa0d043748b190dde27fc48a8c75054e1fcc04e853d0dda2d4c29646ef95fa0d043748b19151628e413e8ded103616bc7e189210dde03fc153891b13e61fcc29e86ed20622bb2377c47f04fa0d042e8898f132a31cc377804ca09b39942bb827d04a20d0417e8eb706e641345398a210c1a21145058c11123e37b4767881b06220c3c82fc5c9042a3fb282ec00f1321413617e8eb705ca413282dc00f13ad413682684ef0aee40847eb827d068237b42d785c90c1a21145068a0b1422245448f8e0904d60a9c188809d0a5614f434f90229faf09f41a08fd6a0b3158c6905039a04215dc13e83411bda16bc2e490390c1a21145068a0b122a247c1359054a09b0b948264fd79d9e27fc4fc891518123f5a826ca83146215dc13e834120ae3efc4228a0d14162454608891f209a37b282bcecf195e3b227dfc60f04fa0d0482989f918123004188830f1f7e210a829c60f04fa0d046f6881b0b92302c5c088ab16ba27348298843141a282c48a891f20ab408c188505384fa0d043b58249061e1cec490891514b5302e13e8c0aa0a32a0c5188577160a0b9c6fe904f84fa0d044f48c111902247c6f68ecf209b0c442e49022a097280c824ce090c853e8e2e48fa2a08f2884539837704fa0d042b187f313d2279c6088c81123e30046f68ecf1036367c2e4821f0c1a223469788ab1082234447889cd114a033439d831502ca07aa822cb5b1035410e3b18b30a0831324323503f89d623ea81ec6ff03d53e7e22c84de8ddf08547e743fb9f3e27fc63a83fb1bfa2a6a1fdc34104fa3e7c4ff8915054e027452d8a031c1227e46008c0918ea254c1fd85490ddd3f4e1f786ba8ddf14f45828b2909de14b41f78da287f709f476487f30682367c0af8a5b04fa3d2413585770dde16bc2e483fa8ddf0ddc13e834111d601a45ae89bf17023f4c30686411082132c3b186ee9f3f09f41a08ded1d9e16bc2e490391f3e24544a98c75054e02741fd853d0ac62c1481dc4ef0a550fee81c827d04d63d241a082a7013a2e0452d83770fe62c1459484ef16ba14bc1e383ef15ea1324019902f07f6109281cc27d06822a6c54186e909de2a3c81c853d0abe40c453f50398fe627a464082a7013a14bc1f790378dda29fa7cfc001141a0d0440d872b1bda172476783770aee40cc48d89f314c21fcc3068e5b0ec2229459b8f9f0e722ca4342872313ee1ad27cfca0d10821d84490872b06ee15dc13e8b81111a2d744688cb11f3e1a2c391903583ba3f3a819ca0d124237b42e48ecf06ee09f41a08d9f1e92408c0af8b8111560c545ae88f90c1e07ac4528840a0630fbc293502f9b3e3d24816c15f16ed40ae1f48526a0473d247f6c88d11a20332732c2511fda2c8c7328abc9fdb094417e8eb706e6408c558857720560b945458a3904fa0d046fa8fed108537d613e83410ed61dbc1248b1d16360c3c3458921121e24545028d9f14b6206c0ae8df5163140ae5588a8b147215dc172827d068240a46378fed941a282c48a8c11123e3f1c7a48ded062217347f68c731a5d40a613e83411152220446890291bda206c2e685cf1a5e302e7a4821518162442814c27d13fe27e448a8c091fda0c42813cab104fa0d0458f82e70dd2)) (q (ReplayFast.packedGroup 6 0xbf475b8b231bfa245c488891b190225541268a05126637b4767881b0b5e3cbc2e28b0909de2d4457c85470b5e2c8c2e28b091e5e13bc5a88af90b920d0455e8aa314a200cc83389fd06e209bc1d44dfd957a0d0413e9091068209f4153809d17de057455e9057167e2c8c6698af90ac23d2455e9057167e2fbc0ae834104fa0a9c04e8cd315f20bf475b8aa314a22c8c302860b1d9204bc6fe85c9099637b46f086489bfb37f48118b5d06e241ea7a4cabd20ae2cfc5f7815d068209f4153809d19a62be45918561157a415c59f8bef02ba0d0413e82a7013a334c57c8f490d2e0bf475b8aa314a22c8c764812f20961724455902f139a13ac1fe853b1abe25f433e8c110e76206a825d04b1bd941961368b5ca07716bc81d8f2e99a715ac1f78cd30d6d415e59182e70dd20fec5968b0920ca37b44ff891518ea2fbc0ae9056a0cb2c8c17383fb16123cbc2779064981706641288b4110ea302a848d0391611421e1e38ce2a0a31394284504f8cfa221a605c19916462af46058b3ea0532be481f8b349beb0ff47f54c69825a03fc3214c0b866a41644f489f31902226469d81bb13f927d627785e10a550ebe33f88868333094440683af1bce28e45458ab110ea2c841b982df03322bf44fa8c6f108637d481449f585be0d0413e8a0d14162454608891f1f8e37b418885bb0b9a408a0ccc2df06e6203427d8c6909f60b7c1b98a8b147220344228199141a282c58c891518222fbc605815d0aee27d2814c34104fa0b9481c891b140a37b42dd9028a07b051c81e4c6998d215dc79e504d922a0a9a823ccaf1bd940e61728b96a04f32bc153502589de3cf27f5c4eb0a753f5e6f68de10c813f0e2da8dec87bb0b841ee4f9d89d224fa7c9c4e30a753e4672a8d249f131f9c62a4e65924a266a6fec2e5200a3d245c04de786e63d6c66dc80d19492d462b59030969312e423246efa10e16921d7cf910dde2ae417283ae8c6f1cfc35943af963e2ae41a0880d04fa2d241d78b050c6e17146f689f918123004188830f1086336c4224b499536292458f8ab9101a09f47ce8b131e722d246f6837713fe27e45018915124a30047048bef1e92057c7c446ef9f2220345a88a3915162ac41738fc30aee1bbc57e9025204e0ddc7c946ef89f60b9c406857709de1bba5a8c2e916a1336e1248fea96a32d4466d8a0c96a33e445a88de7155e16d46f689ff18ea41326f3c80d0aee411c6524b519f220fec4068b51075e2d248288afa87f717147f48c171bd90ebe40683af1bce0fea5a8cf91101a39943048f9d16a237f451a8a87209d3e7627d880d07f63f5c27d880d07f640e2732c4fb101a21141fd8b510b6a39946f64f919f3a283448a909116422ac458f86e90dc62c6458d86831f2142764fb8726a13702946b8509989ee0a443ea4f478d063d1a846c5b72119425e59b8671165142467ad8f9c9fcb31d482c4f9d9f3a3f945908ab11e86180c8488f3ca12b0a3c849c6930fa9424658f84ef0bc2169c83e852b0a5e1ba458c908f87de15d2846c0c90b11422e3718b32a113048c04d5087824616aa842c1ab0da1420e32384770c8542060d586d89e8720347a1507f88821c8283ec107012202c283dc27d066a3bcc1889075923e24ca19fc27d067d3e767f28b1f15620b9c57e827d014615747ce89e919020cd41534fe784fa3f9a763c74710690cfe19f8ec6a0e311fc5c04fe5901a3f9280ac7470d71401613e833f1a850f7613e900484a30f741288ad3158e41c480a9075142541e61a1881b042a0c3a83ac8990fd241d43fc507786ee2d7283ac2dd20e70dcc833507187ba2b1c5538acf202a283463a82f11bf940561ee825105fa3adc80a8ad2a0df02ac08c506d819a0c4a80ac373202a2112835c48309bd419e19d8e38a0bf1714448505594f20034008800f134d3efe4f48c1111210f7612883dd1f7e415282bc7f30abe1b8c57c90031669415655e82e51e5e37b45018e0913fe31d45918dfd167e3cf43f4812f0c8614f43fb4fbf87ba09447df82dd20aa2ac455785b50c1237b45018e0905d22ae43f487fb0a7a02ec321505585ca3efa760c5c51d813efe1ee825105fa3adc7df8ab1155e0dcc5a4504d9bfa2ac27dfc3dd04fa09441a082fd1d6e3efc5858373209a244448d8c091802281418888450af637b2826c37306820bf475b8d9f14b6057458c904d13eb2c2c13e82fd1d6e27d43958f3d108a13a450688fb20a719b435a504d93f240ce6008f3d10893f0e58582fd163e1ba458c8fc32066246c50289f50e561b8c3768b1b15da40fe3418cb4a0670d0458f86e916322c2c7e18d9f02ba1b8c3768b1b15da400e1f78ce29f872bf42dd8ded13fe31d477f4fbf87ba0bf41288eb706e63f5c5a48a35150e3efc488891b1802281482988449f7f2d245438a351fae09f41a082fd1f7e21145058c11123e27d46f6831108fe408a1d4cb81114e251c1d44f89a0ae298430488eb0c822d745c0888308da13b42c34b5196262d44732c9ff19b731d46fe4b518dd22c345438a3505fa27d43958b51123627cc6fe4b519bda16bc13e83411b3e40cc0ae8fc30f9e1ad25a4c5b50c1237b4469cb87108918de2e28ded13fe27e463a8c011fd2336c42243af875e2bec58285b51bda27fc63a8b50875f0ddc13e83410b8a2d246f6855513fe27e45898a491536) (q (ReplayFast.packedGroup 6 0x14bc2d782af13ae1f34430886322661dec3018a3b13461f6c6d8514189ba10fa893c00b0012001c14289a7224e0cd489c513f824a048c19651338f9a218443187830f0244be311807ca24f0024003800b050a269c73a8a53055e275c17187cd04f61f4486687db14861dec4309125859e1b4273ac00b0012001c15789d705c609ec3ec90cc943f1f4c015802700160024003852f0bc217ac4c3860914750c8e3c1878100f90abe3e6827b001600240038323055e276c50f8e7514660a144d3912f147e21ec3fb856d145e0f541a591149ceb1f4c2b48e6a943f0b8489e42af86461f3443b87f9064621dc50f8831055e015c02a9124943f0c8c43b800b0012001c2d785eb0bb628cc4c3912f147e287c4de856d1c6e268c2a2866f0fc60a345158813227d287e19185eb146621dc003800b0012176c4c38a1f225e28fc27185af0f9a15041ea850912de09343fb864b224e1f348a187e11ce9449e3098e7594a60b1c4314a1f864621dc3e687f886470c8c0038009001644cc4ed87cd1ac50c8e50f8a530fc228ec0038009001644cc4ed8323224e1f3413d87d30fa245042f08e6b0ad6261c517880b09d239d451f914312fa24fc33786711486272c79184110f0e0b2436851438a7a345c29d8a4307f23c8a8a0ca3b1466138c16e85af04f61f440058009000e39d451f8285134e30ac17b816b132144fe271827b11fa30bc693913d850a289a50fc28d143d3c8e3e687d116870b2436a4a1f800e0024005913313b621a48938a1f0fa6015402c8b430c4e17e4735856b0f9a1fe40058009000e0bdc67289909687002c00380092266276c50f88690f9a2d0c43084c30f0601f25a1d127000e0024005913313b6287c51d832310ba04945a189a31e4644d61c2807c9e4721741b78a2b0b5e09ec3e987d1143a015400580090036016400386251e46261c2fc8a47050a13a44098e6b0ad6269c29e8a2f066a345c4638f12968704943e687d1168612fc16786d896871f343e8807d04c21b4250fc7cd10d2218c28982650f020e1c03e43238f9a1f4c0058009000e180c306860514a6261c434851310c6099450f8383064644d403e4a1f8a261f34434886304ca1f4c50f805700aa01641c3807d168644d625e85aca267449c51d805500b220542fe91350c061834529886f226544ee1a586491bc2208a89aca3b224e16bc02a8059102a1f4c3008e6b0016001c004853d1b4a44d44039139851a262a89bce09190d44d60058009000e0a1468789a6a2671f343e9800b00b22ea45b888630f061e04232807d024216b2897c7d11ce9449e51d87d30016002400389eb1466138c893912f13b544c63018862a25f0a345158009000e002c14289a7146617144488f919f2227fa80fc3d7203d44b646b89f8a24f28ec8938a530fa627ac519800b0012001c142828d134e28ac895c37307b944a625d85aaa24f015c02a886910620a14892c28d06c9448e09b81330caa04744314d178fc6345a890c739069a208a88fc74b0e92018288ec05d00b61d7a88dc3bd0966105a88cc405080e2d7a88bc36106c601825f6c82f105a0d841b18bec995720bc41686b5022e32aa884c23322110ea6271854507514456271854512ef028c4bb850ca227137421e51118766105a887c4dd0cd5443627488faa2171d843d4510982120db2883c32b04520cc2122c245028207a2882c34f02560e82881c7c30549440608f8132a1ff0bd453050fd88de0f6287dc1830e961d2415e82c10226018287cc80721ef0c7456d50f5951a003c00689d8a1e719d413f88fa9f771a2c7dd50f186a21ce440d50ef8cea09fc49f50ed85ea0b4a873cb8121cd43ae1a085bb054e30a428550e98d1a1a3c4e550e789522d72872c1a305ee075a790c7d11e41185630a8cb0a1c71dcc36850e1804e00ac29850df87e21aca86ec7511059436e30a8840a1b3185c65850d78c262c3286ac4e50b11434e3a88b0ca1a321e441850cfa1960c3a866c55d01462eee6908bbb054d432e09e821103d5432605c82aa92b30ffc4ac50c7827e05c2862c15d0d69430e07a8b52a18320344908a0d061e1bec42150bf98e6033285ec9f9124a161a85dc4e318a542e64878a04a16f0dbc4f050b5985e23f25cbc2e1172d42ce27785d70a5542c61dd84b9082130e63ad8c38a15b1a143a3802900561ae2855d0ad215542be013802b146617ac29850ad8116023c21b866aa157022c0478668a15319dc49f50a7809a25b2852ca3716190ea6051850c84a30ea45698ac704a218341b9880d158e2a9c42290a394262264850c2eb20e5427e2e583451039225e3218e55112d4246359907b878e39ea82bc53f0a7540ee72a90239c12226a7a4c21f1035302e39a881a84a30ea41288ad110ea302a785c5af079538ce1758e329c730ed424283f498170ea45678aa705e2302a6fed07d0a5d302e1d48acf15a62b1c2b187f312ab279c600895497470dcc71c4955901a0dcc65243a983322af460582e5157a415c59f834105fa3adc59183a9165a296c48c891b190231ec7048a05126637b4767881b1e1616bc79785c5161213bc4aa853d0ac2149c57c87e907c21b7c7fc8ba31669255659185c5161229442e48aa30e722e04097906713fa0dc45ae89550ad6182c8208af892ab2c8c2e28b09207602740df80c487532af482b8b3f0682) (ReplayFast.packedGroup 6 0x46fc0138a331af228ec5158a530012001c0058f07134e0d2c1918a3f07aa1ffc8b287c5014614344bc8e55123627fc15686a31df128ae004800700163c1c4d3834b0fd20c8c51f88711b0228ac13e91650ffd3606157837f10c20b4c4318263225d35e66bc8a530012001c0058f07134e1fa40138a33055e360416a407d8b8a01f26c0c36f06fe0f745154d798fd21fe40058009000e35e443a89da9af30024003800b1e0e269c0138a330b8a35e489a407da2fa1f146924027801600240038f07134e009c03e8a53194e317451d812f0c1a21d44ed83fb0c86378489a4c5d8fd231723fdc36f05a901f600580070012009c3f48f07134e01f43fd8d8113b51fee51d87e9064628fc0058009000e0d2c1fd87fb1bda1a944c589cb10de1dd46f947fb825e1fa45018a051c122264779864306de21bc898407d8ad221c43fd40279b6218cc00580070012275c1918a3f1e0e269c27d91bf143a006c3ee88ed13d2279c6088c01004e276c1a586a5139645541b7917f025601f45298801226a3be48bc90f10e6e2d4a03ec7ed070e0e1403e912f0f1621cc42f51558016002400389d7237e23b44f48c1113ce093460087dd055e455452987ed05a94556004800700163c1c4d38323147e200489a8ef921e216bc39b90e10ace28bc8d19155130d468e50e801b09d245e42e0915706ea2e0a013c00b0012001c4eb8f07237e23b44f38c010fba36c4157802b004e17ac29787cb05aa12de003800b001245b44c3836f22f2294c1c384b7070a468a8bcc80b0c2621126d8c00b000e00244eb8f07134e46fc0158025147604bc3ee88ed13ce27c41268e0922f2276c8b6898709d218146d8853b0c8e16bc1fc84c721c210e42ba5179a37e23b44f48c11055e0d2c8bf836f05aa1fb41fd9178a383276c4c388051a1d46fe16e800b0012001c78382e1134d46f63bb87209e0f0abc78351bb804a00a487251b98b4a130c39051b78f16189443351b58146466a8d5cc7522e3150c47650ad84c60b6a191c02b00520c8c3a886ba9d571f7c1284a4784c206b2191c32314a642b400380090016276c7558a4b236a269c157805700aa00ac01486bb06da1cac39f86b719c63be4523866d134628044fc87df0ec6272460088cd0e0e39348b8898a86473aac52587e900ae00ac014886f0ff21adc67182f723560e141c3827900fa0c8c7748ba8a36b0abc013802923670bd416051b1903646be6088932a2a706ac16d4eab801600240038eab22a626428d5c7c9055e00244308783035a0b6a8b7c803103942b60058009000e202440089cb215a276a755c009000e002c8b789a72356268c3ed82e30aa23aaa8d4c565145d45be157802700520bcc1604eab8016001c00482af004e00a475583330586269c1a589db0ea245ba755c02b00523aac8d4423f849608fa8d6ca1d00362dda09dc14302760a9211fc23f073146ae015802919c540563429014a353002c004800722de1cfc3a88a4713b6200c4fd51a78c92127c26651a586b60b0a8d1c62100f9468640190a8a25f1884897519f8b76201440e519d90ea38da8cdc4e50b76142a8ccc87b1c6d39a61a38e68a32f0d1c1528217842e0e628cac3330655464e2e28deca323171489a518f83fe0cc28c6c9332317304468751898ab21fca8c3c25b0e4546160ff83810661234e40085bb0c26234c89a518386960e628c0c205065d40b60b3902c9f7b0d247de517f91da31c41cd51578c2e0ffc29d5123805600948a050af879e221a4f5c34b219912de27d805700aa17ac857886d13d620c43e5915706ca448c431866707020e0c25b807ca2fb0d2c05185c50aae0a9c48c8915185e27fc28587bd1a1d0fee51d800b0012001c1fd8a62a2f7182c8204ffd814615147fe5179a26a294a02cc0550056009c02c852d21c213bc2fe51778f921fda8bad027103545ce3b48880a2a700ac01486e322a545c60ee8d1ea2df00ac01486baa2db00ac01385e122d713bc29751698c12202c422858906de031c1954929911a24a28b3c02b004a450467251658ada28bc8b1c3d5222945860058009000e00642b490ae87f7002c00480070b8a0fec2778018a2bf0e9c225515d982e3fa28adcdef065545660ff807ca1d7139487551578f96217a8aac4ef13d5454e6718a42a2a3188c43150eb814643aa8a7c8d713cd453617490cca2971394285447788ea11dc68e5149a28e0e6c07d80f71ae1451e08080fd1ae144f630e8862a2730d044fd4e7582da287e1a382a4855f001c004800b2272001c004800b143e28cc1578a53050a269c19a8e74943f0abc5298a1f2279449e1b991389cd707fc39143fb8016002400385af0b8a27ac00c42afa24e001c004800b10d6276c4398a3b228e0abc4eb87d30056009c142828d134e28ac171880707f60064735852f0a7a16bc3f98c171a1d451e0058009000e0abc8a2c7dd13ad233640688cca2871ba44c8513389d2161a893c00b0012001c14289a7224e00648998a53143f002c0048007143e44e289ac8011a1d287e406800b0012001c15789d70fb200ac01387d30a5e16bc735853d05c60cd41b987f313d2279c6088c01103a211450f89daa26744cc1c391350056009c3e980070016002489380190a5e16bc73582af13ae1f343c0885f0c06192c6238a3aa26700ac01387d3000e002c00491270032)))) (q (q (ReplayFast.packedGroup 6 0x449c3ec89d9130e202c3048845141a31d477d8285134d03be0038a3b13b226144c1892f0b5e3a142f0820d130e281c6808bc70db221d44e8899913ae202c3048a3f0fb229944d384e91df627a44f389f1127a300470485890b0e211447586410c8611b41ba80ef1705281e00380750be617842318987130a3a142d78a3b13b209ec3e88983125e0ccc1ae822913161c9c40989cb14862744304837309d23294505891f127a281a521c00700ea17cc2f084630fa2261474282290e4e272c1ae898b066616bc51d8007130e204c4ec87cd04f6260c4978f1b09d218145e68e2706de268c78986770fc623ea36cc007050a269c2f08987147627644c287cd04f61f4401780311a022f1c43a89d113ae202c30487d914ca0b8c3f984e913d2279c49f8c010cde21044d187610db128fe00387d10ea228fc74285f5030a2f9251fc0070fa620d488b82b307e214ba51dc5eb1acd28be1138202893f127c5ae4a278d161fac36c4a23800e00bc5f94a1d857e0b0c17c8188896f183432043fb90da20b2191c34b10450abe1eb83cf16e90166003802f00621b6c4d180558d161dcc369402989ba10e200dc007005e09ec13e898b00171fb469e400982ca09fc1544007800e151400d4007803614f40058009000e006401480551496317417b91671321015600380090016006c00c80290a7a448c8d44029805214f402c40298a7a00a4870402ba08e2fba014c5eb0a9628ea013c68b0f1239aa00dc027064628fc0058009000e006c51382f505e60fea012c78510c1006e8e38a4300160024003802b0032006c014893500aa0d1c4ed80250016002400391bb22c2264451d826f13f9015e87883510d8500a663a88c7122a0c8c51f801b02da001c0058009005600648e38a43237e01541a389db054a45b43e287b9130e1fcc52591bb22c2264451d826f025e18144fe89391c123c1c672401b800e002c004802b0032471c52191bf00aa276c00d8c75189a001c00580090032002c0048007237626448ce856b19c9006e014801a804b00a40058009000e288c1998335004a262a014ca0d126a001c00580090056006402a89db052e471c52187ef055e00a402b82db06de3bcc51d9161228a12da02bc0070012002c015801900aa276c14b91c71486009c02b81a303560bec13c87410ee621d43d44029800e002c004802b00320abc8e38a430fde01544ed8a0d133e45b44c38297004e0ccc19a898b0052275c17d87dd03460b6c1b7837f22f2294a014c0070016002400c916d130e00a4013401b933e001c00580090056006402a89db22da261c013801b06660cd44c580250053458451d8605025e190c2d790e10fea20c2012c0070012002c015801900aa276c4ff8935052e009c17d8a1d147604bc8e38a43034646fc1578057004a002401481d504d209d41cf82051a3d28768e090d08037267c49a800700160024015801900aa276c8b68987238e290c50e801b144646ec8b0919d132228ec2b5812f1de627f43028a2f04823e94321917b0b6e2e0a511c935052e471c52187ef004e46fc157802500520bec0d181d504d234d41cc49758f2e199a02ad1c714861fbc1918a3f00160024003834b12ea288c4ff86a500aa272a511d1c7148646fc0058009000e31d45118c4d91da275a511c8150016002400391bb132233942b5916700b1015602b8055052e20541b682af001600240038b611df220144038a53130e262c1bf8bb516d246dc070915892eb20541918a3f00160024003872b0e5a272c3b9868b19521a2c3b987ef00ae002c7dd86d1035609e43d58e8b085a137402c43fba286275a015c0a3064628fc14b8027237e00ac012800b0012001c1fd83472396320449989e9189a264417d826f13fa1bac51d89bd113b15b48a043fb81460c8c51f8297004e46fc50e800b0012006c003889d035e05ac17d83fb12ea25e45d0891b05520ab43e1833306920d2c4ed8a23064628fc354872b10ea20ba1fdc0a309c614348df80a3064628fc44e816b225e24cc4618027052e06bc17d800b0012001c1ea89bd1a4e16bc8e1856d0fea28ec1fd812f13b603144188333037e0e828e1c323147e46fc44e91c71486009c14b81af05f6002c003800907aa26f40158025087e137451d807d233a276a8d6c56d0fed44be1918a3f143a006c6128c8105520ab43e283490a1a288e1eb91c2913b46fc5118c4d13d227c463d889c989b002c0048007004e0bdc4eb91bf22e122760518323147e3094640889d05523ef40b28c4d07ae0f3c8d64c4d984a313244ec0a3064628fc50e801b0f8a14341eb83d5079e44bc44e8d2f006a04ac06251cd84822d728e5c34702da0ab28e4c4e90c0a14ea8e3c323147e002c0048007004e471c17b8d80a383002c00480070b5e175c2f591c0a38f0c8c51f800b0012001c36f89909e0f00ac012853b0c8e0fe4783490b92160de28e2c12b014222b28e1c3cf225e34ba8d1d1190a75461e1a9809f055945960d68263230d4556263913184d21eaa897c01b04fe2df2783c4c7087136c613483989b031b6c4eb4d7986fe0b52013c009000e002c1918a3f004e275c01280290dd2288c0eb81a30db6268a519c4d50f4d28ae1b78ef2804f002c00480070fd235e451d802713b621dc3fc40279af228ec43d8d791476002c0048007004e26f42b687fe804f) (ReplayFast.packedGroup 6 0x2a844018d950e561ab4546856910f6199c54287af0c06138c3c98d1716ea25f45448c110b762062356c6331a9e2a4434186851b2a1ab454a8517011e02340448f1b0f5e1fd40ed86e514e93c6e6a78a910d062a5420087e30d0a365435586ad0e562a646c18aa1100610643448687130a145c158866d00da01ac037876123d641545b089ff136a1b1c37281911e3547ae3e7856f015a14ba6cac08f011a01b403787ab0f6221bc3c94d4f8d2e145c0298d950ad62a048fa86dd1a9e2a526cac697011e022402991fb1a9e2a5436e91f71501353e34b85170f920234044868b0d1e353c36586c91b2a29d48f587f503b1353e047808d00a2014c6e18d4ea3ef37041df84389e373c6c53a4b6f8ad602d228bc7cf0562145c542852722ee023c046806d00de21bc5b78a910d061a1435591fc96df45dc43d8a8d10de2a9443a8aa10f9e0ac428b8a850a561f243fe82dd23fe2dbc71591f6a3ff014c3e782b10a2e2a1429383b90d2e3bf41fa51fd8f261eaa8fbcaa1100201b40358051009e01bc04880ad20aa0db4097834b16c2373c8f4d1af0735145e8bb82b1011e022402984fb23ee2a448fd887510de21ec21f8aa1154a2a3454085c523d2154c1ea851713ca2a5228bcaa110022a44047808d00a2014c3458a990ebe145c3d58e4f0ec227fc4fc8e55180214243db8840a3f70ee41fb51f78d0a2a643418a9522ee023c046806d00de21d4437887b15422a943c987ab151a1d8c39585c51c9e47dc4fc51f981c616aa8fbcc011cb547d61dc83f493db47c454a8d8313da2a428f9c3b9148547c63bd8dc2a3d70144457818d1e353df62a58a8c9ef713a47bd91789c4315444fa4e1b8faa13cc4c2428391160a0a4face1b1502479c54a89f50d0638824face1b150227d4710c6e7152127d670d87dd23ce2a5470687f313ce300412689f5154220048f591e910821d847108a8509c63df2710ce21205713c48154e2180de104471051eb93ea2a8440087dd23ce2a5470687f313ce30044f48c11011e02342d788190e5647ac8f7cd9d108147ae4fa8aa110021f748f38a951c1a1fcc4f389e9182216bc40c872b01e609343068537151a175c54291eb1aaf0f1c35949f58ea2386c3ee91e7152a38343f989e7180227a46408c2500da01ac03786b30d6a0f1c0ae91ef20aa350454283e9082227d404e852507960ab24fac06d00d601bc4fa8a8901e6202c309852b10821f2c6ab51ef950231443768a748daf1f2436b51ed8fde1f5270dd1e71c3625fc8f48a91152a1f740478089087a10fc1fc83b31c1a1fcc4f38c01049a14ec3de884506de1fbc60a82db1ad3068c6b451e9811e022c301860d0cc62a3270dd1e7152a1f7404780891c3610f421f8a8507f20f1c8f5890913e247a28f5c4e323ce2a543ee808f011614ec301860d151a198c2d78509184a27a48f4ce0d0fe5479e35e808f011201bc37091e1150147962668646a3c71cdc3b78b82a3c310f4888843ea3bf1fa48eec2f70ff1476e1ad8287065100963f58024a3b30b5c52382d4a3af1f7c72651d5802a02ca83ad075061d474e1008726a3870b0415e81132385474614382bd239f0d5c1ac8060a38f0a2434482c1057a1ad435b81130926470e11b8060a3831f7430688410a7612ac20451bf8f9a0cac1988117045201828ddc2f9006d46a601b8438a2db15146935167921a28428b0c6890d71456624a811700c145162768886a01b24f4405858721aa211425380f1049e22a44598b5d11a2221c80680cb050224fa8a1d12f0be23464626914186ba20ba7a7c58f0b0e03d47a7512f906220b41af8c4ca2532d9c1b18830a24f14bc35882c2a24713742b38660a23f06843684f8b9f46190432184c901f22e0a638c80f1f1518ee31d881d0c7218d41cd8c710fe518ee4ff8a0518ea22643f9863b0735446e4218c6f04862d7287dc7ef0da243ec36751178fde1dcc7dd86d121f7102c0d48030a1c301344e7873aa08f1a74881501789de44a4681500b8a7e02947f58cb91ae1257e226895f11a13fae09685c70c853f663e987cb05ad3cd621f911b08753c9e08980b09e4b0b0404a8cf29e37023404481d480af05b402b4f07874a3faa5f6c06d00d601bc27084ef0a7618145444007800e2fb2782c007222d30e60038c389daf001c88f4e93800e3a4a74cc00721f532ae0038caa9d23001c7484e85800e405a741c0071fb139e60038f269b13001c79a4073800e01ca6c0c0071e4929660038a5880e3001c0384075800e01d2017c007005d00c6003803094bb001c52e4d1f800e3a1250cc007143134660038e829a03001c74c4cff800e3b5a679c0071cf133960038d0098fb001c6794c4d800e31f25cac00717292f960038be480c3001c0304b8f800e2e3a5b3c00716cd2e660038b9897a3028c097800923960314805889f00692dd6047808b1b11294e68c850c81df001c3e687d1005e00c4529899901de1b544d18b750ad636025bac00714a600bc01887cd0fa21b544d189990dba26f2521c49307e903be00380ef130a31f400380ef0fa6290c293849314a60fd42958031005a044c418843d0f3e03ba529c75101dd292e40586131081290e00380ef130a33fa51fc48508c51b660038f0481df001c0388075147603bc4168835171a21d44eb86d90c5e1f4c2d38bd1140f042407246d993a2)) (q (ReplayFast.packedGroup 6 0x356e49e8c1101722a941cb8aa100da01ac037861d1a9e2a244028a53a1aa467c0638333176a429a05ccbb9072e2a84047808d01161f8440091e70cce180c6cd883700de01ac047808b1772479c33386310c060e5c55088010fc242ac271854509f628345058e55118e31d4608853b07f202e42b68a811a2e2a546ad8e29103502e6271854509f6023c0448a9d0ae623b405c8a52a413283463a882aa3cf2ee415883971542479c54e87e1105547be3b08bd8a3cf16bc047808d13d230441e98e4ea19b054c1984e29886e013c199834b067629e453e828717b613dc27a859f01662614197814d058536ee27a87d497733d14177854511da279c8f78e2909c6482443983971542151447689f31132279c60087f123de01ac036806f219a16ec54485af09f610dc03f8aa51c42194c2b98dbb240a479c5ae8ef7152a090c3b0839921f60cec27b8bb914f936ee2a28e29072e2a8447689e9190247bc86685cd0b9e10dc03f806d00d6286c0378b81069a27ec6dd87390e6a087c5488a9911962a543718a7518a234cc82a520987223892809c4ad20250e461268c010721481e27b8bb8a40b01fc1ba8b5ca3fb38d427b84f5016626148f8c17d058547be1cb91ef154143361cb8aa1219a47be4008e24a19b38a42718545072e2a8421b807f143621ec4398a9d154a0bbc4158d1113d2279c0508c2518223004284881d10320f1c23e82210e562e048f38a951c5643328f3c07f21b22d741ba876f1ded43363598a909e8b21ec54e4e49941a282c72a8c110a12331e40c83c7198d391e656919a8a2f118428b4e2d886e169c3ea82871c9137ee6ab85089b771cac1cb8aa11c5a27ea04bc0971c920a4c4c24db3900e0cec40d491d869a0e621cbc879072d227e23085a4872f0e5c54e82ef1bf6023c045891d0cce36ec4188397153a2a943ec8603215614f444f8a7906b629f4476880d1e89227e1cb8a9d152242ac44f8a850ace36ca44fc397153a42ac29e88ed072e2a7448e90ab10620ccc37389f118f627a46408c2509c614f403f8a1b0146349c28682ad00120f3c157816b110603ec44f8035018936ee1cb8dbb153937ee3a88dfa872f42ac2b68a81072e47c454a8d830dba2a421cbd0ab0ad22a142b68a811bf6023c045891d0cce180c6c18741072d384e1729114872f2a441ea8aa50e56023c0468a99072e202433886a913521ebc6008e129bf724744164dcf93d230946fd4db795322024036805113d2279c4e28c01108623341b78dcf14fa391c19481dd040a1c1c33b89e1152925ce4c284111b3124762ed80f28d5b32a453a45178402261221bc9730d5a2a4428b8a9d00a647ec48e90cd1b6e2a543568a9100a625cc8fd8517153a10dc550808f011a02243738a8108721b2443c87aea19b25cc28b85709bf70ba48668cb3814632ca6dbc6ad1b6d35461df84169a1b086c1cc497392e6145c54e8437154238846fd497380a61ab44b991f5078e145c54e8a91086e2a84336853d0ace2a346868a99072e1b6c54a8e0d11da27a44f38c7f18021aa43958d511bf736ec5524d518a2e2a743ee808f011a183440491ee9a1b145c54e86ad1a1a2a424b9c43715421ab44b987cf0a5e2a4429382130a2e2a74686c68b1c851ab63418685086e2a8428b8a9d011e0234036806f1b761d448fe44378a2e2a74047808900de1ab42d78d5123ce2a546fd8a85240a1a1c20b843713fe395468e83c70dc2343221bd2050d121a1c4c286ad086e03cc029806f0d0a381453e85af1121481635691e71b6e2a528f3c6bd0d0625fa6fdc517153a2a548f38dfaa40715d429651e780de2a548f38a910d0e105c900c08f01120fbc21c51e78a2e394636d8a9c9c3b038c1974d5181e615242a18e508d5b1ab428b8a9d102a1f3c0298d51150a149c70e8a9123ea1b6c54a92012409387628b8a9d0d06375670e8a949aa31ab428b8a9d1aa21a0c8f38a949aa31ab427d8517153a014c54891fb12391ab66a88517153a023404486ad05ba0ba41788dd49da7374c53a46ad80d601b403787cf0d5a014c6a886850d0e11942d28a8909d2145c54e8683152a1f6c344898500a2081454c853d102a1f4402787f31da627a454291a1240614bc04880ad20aa09f453e836d065d480e28b8a9d0d062a541f78dfa9da713942dd8517153a1a0c54a87db0fa21fcc68889e9013a028c6088a79233e0ccc16181830dc629d26a8c8151aa136e66408c1106a60ab43618ed29aa32a4428b8a9d011e023404480530dce1b6c5408a950d1635449008ce90f561b2421c91fb0ace21f2356c81500d601bc35692071b7248049048d2c9b73145c54e86ad240636e2904c6530c5d480e28b8a9d011e0234036806f0d061a1454a87930dc22a0490187aaa40f145c54e86ad1c422a92902c517153a023c04680890db61eac21e86c9152947fe2c386f910811ab6356881524022a548ff8a81240636de28b8db6a407023c04486870d563c5c21c520180a2014c34586830ebd47fe28b91f78dc22a728f5c5750a4d354634586831aa1429e4488a7c9e37429c2664d9592d213326a7c06d00d601bc2e285bb151a187454446ad811e02343d588530f61145e047808900de353c54886830d0a1a1c28b8a81082e10e43558d948a2f353c548868515321a0c54a85170a7a0ac4047808d011601b4035806f1b06) (q (ReplayFast.packedGroup 6 0x228e0458a8d00da01ac03785af0b6a366c544409780a60144548808b151a10dc036806b00de35841f79201153a1adc5a5840b02ba05dc82a87dd1c1a261482c84f313d230446408bef14fa0a546be8ef91549014e0288a9101162a3421b806d00d601bc0298a75233a2a544518a9d0dda2a046f59201119614f41fc840b153211943ee88031b1627a44f38c11049a20645f685af0b6a2a242d285ab1e1a025c6bec7eb0fa9228e53a919d152a014454888cb11462a6455288031c3635f47184e1b81162a343f38a75086e14f4175812f241606a47298c151c35394e53a80511522358454080330562022c546843707d213c47c7852f189202741b780c51ca63292905c7e700a22a446b0843700de1b54208801707d22fcc7c7519d80a22a4437186e5153a35845404dad851a32226bece5d154a35f40458a8d025e0b740288a911ac22a042b08a7500660ac477c834b13fe28144628899018a2e8c1cd809d14fa0dbc6d6852aa1db05340c450a786b620d2494c92906a9410610087229ca3066c1694e4181162a34036806b00de17142da90a7150935a61cd83a1048209c2674c90104e127b63df806f00da01ac82a809d06960a9a028c0511ad22a544f686dd150127b654a8e410ad63942028ca8519d235a454a8e5100a22a944f68e5c99d30144552904110de01445528697011e02343d7877519d141066b48e5115293df63f287f89dfb004c0a58cf29ad33df454e8d691df93df60288aa5114721bc4514efd886e01445528e118fd61dec3684dc18116158c5464a6d8ec2396a4b9c01501611c0e6f4884284271714727405180a22a0470880511502084c4e186dd152901463f0821300a21d8441b87031dfa270c4b987e9086e29b487d470381162a3409787e10c1a01441098e2b0fd21d8441b843700da01ac0378a851efa25cc6e082f520aa36a42e285b115422a243818a950faa13dc87d4f7d8ec2022c546808f011a270c54a870315421eac2e2872b0c8637847274dc1950a022c546812f0fc201441098e2b0ec220dc34b89731efa1fa46e0801723b13df627187e101162a3430687e9086e01b4035806f0d9e1b441fc81a90a76231c4cf85178c8616c428b8a889c871f8430684e30b8a14ec75f8e4e9c57022c7be4213953a084c7214dc3825e420a4bfc21b04420e8244ac47f08f21922356c60f2081084e54e80510ec210dc37486ac80a3022c5468697086e1f840288a9d0dd21b6c37385491c4229d454a897f150232a43f781a30ae21dcc36a82ef04260fe421488ed0a5e279c1268bec80a31f840458a8d0c1a20dc036806b00de1fa402889c314ea25cc3758a812416415444a8a8521da15ac420919d14162a846088e2b1df1225602889c314ea1bac540806f00da01ac905905501162a343068da9014617145508dc3233a1dcc44a520b8fd2022c546860d05ea1ff43fc8c550a7a21d49058a8480a31fa40458a8d0c1a1a5c0288a950dbe1b7453a8a8105ee34fc77e80f3150a063429f88af10ea482e550812f0b8a383c72d51f785c201f26d6c7e9051a13bc27984f11b5a26148f3c331220b054c16d50ed886e01b4035806f10161f54853c4ef15113d1614290ec9c7b052c0c4497381160a34142825114f91c0e43a8e3c8a2f1f541cbc4f709ea2612079c08d0112076c0a581d88173076c0ec814b0319022e0458f4501722a140798a810ace25ca079c0f3214e2a92079c517153a1f741778397154203cc53e833b100e02e4319807f14360dcc38150ab81f60e6a853c8730115389621b851507d236de60a87d49ab70bdc3fe47038a9a45fc4fd87f3025627a44f389f31822300444c889122f20e6423f821b16a503ce0458e2501e62a7428bc87b011503ce04583970fb22a84400870301e602e4542863300fe01b4035806f1c42153432982ef11da27a44f389f113e630446008c7b1132210477b828d0c2e184c1b78375240a2204544895b11fe13bc2d28d9b1ab6145c40e847f0ba2011c88280ff01f6337c138451780fe286c199834f069a0ca45c087330a2e2a626adc0b9150a03cc04586531b3613bc2d283971542279c6008ef706de0bbc3ec880113f60ccc6db8517065125ce0458e211c491c0e0458e2501722a143818a990ec2106421b806f0ec60a3454a87ef0faa13cc27889728e0702e454287610e0610dc14687d51ab61fbc54a4e2989d2184c68b4d9b81c6340a6adc08b10f647da381c06f00a613bc27984f108c62f7c4c2408b872e2a84047808b01e6199c381861d154a200405c8a85215615a454e87dd0c0614f404682ef11da279c6008d9a9a9f057c441470381722a14855806b00de023c04580f30cce18c42b48703153903ce05c8a850bae03ca5fac34f1773173c40e4b758b9a0f442844a5388821cac39048a3811e02345fa40b9872e2a84047808b00da01ac0378bb901722a946ad87b30fae1f7454e82b10cce2dd43018d4f1512228c4b78e55124a27fc52948a38a8a228a6adcd5b1c5220ac54e4e2981722a945dc8545072e2a84047808b00da01ac03782b10fca199c5ba8d4f1512201471489ff1caa228e69388a29c53343c4488a7914fa0dfc6244d5b872e2a845dc80b9154a27a46088d5b0c06023c04586670b5e1fb47144d5b93d2304405c8aa517720e5c550808f01161fb46ad86670b5e38a6431837f214d) (ReplayFast.packedGroup 6 0x1fca1e5c06f00da01ac044905500a22a440ae86b1079501f64648978809f01445488437009e1cac4ef86b5150a0574037806d00d6022482a834b01162a3417080a3055a30a403e45178a2e2a1250dc15d13eb0f1c35d49df91962a040288a91086e32d21cbcc811b3d0ac61f7852e80ff3204612806f00da01ac044905501162a3403f8a1b0a1a14443e285c30b8e3ec4154408985622a741cb8d23072e0b740288a91011a02246e942b19c560ac24c2c5c51cf50e5e1cb853d1b8232f454e4397872e145e0288a9111962a041f78e2c872f0e5c5508a8505622a7447689e9184a26121cbc2b1153a022c4658a81011e0224037857113ea10fc21e8aa51a6e4442158c28500a22a444658a8101162a341588d610fd20bd4542812f0a2e0e5c4cf8e55130a360c550498580a22a440458a8d086e013c2e2872b2121145e009817d19e50e5e0458a8d086e01b4035806f072e145a465c051152238b469c8aa101162a3446585c5150a0fa47208ceb153a10dc3f48db6919726145058c1119d62a746948d2d10de2a9469c8aa1119644d45f68a78930b34e45508ceb153a34a4696886f154a02340478a6d0f55232e7058ceb153a34a4696886f154a022c5468d391542304489a8a7913be29d43728a95130a2a142a988ca930b33ac54e87e700a22a4469484370d6a05f44ef8d39154234b44378aa510020ac4716841907d2394c4c280ad1c3614aa465cd391542013c0288a9111962a6439a873319d62a746948d2d10de2a940458a8d182244d453c8801011a023c3d5876100fe286c40e889106660d3c53e8b81050e04bc7ee88c1118a30044cf88430d5a48127eecceb153a29e44ef8a750066031404e8faf85ea0afa705cceb153a34a4696886f0fc22a92675cd390fe2022c694808f011a33ac43e87b099d734a4047808d0dc233ac3d54d3980a22a446c18a9d1a72382c55243cb87960a9269cc0511522360c54e87d901162a342af8d29086e023c046806d00d601bc37686e10f5629d454a876118a2232c82a8a9905c620243f989e7180234e2786c2930fa929b60458a6d15193b4e3998b829ca710dc03784f309e210444c2814b0da938b60288a91086e34a4359439781162a34036806b00de180c3028a89072e38b2717c4e10fa938961e084629c431fb4146837f05a5383600980b09a530144548872b0ea234a26a2c28519e6004c8ec4d29809e2a82693c01501c9342e2aa89c398ea23b2411c5c51c9e1f648ae40979c92396a029c9ff2076280a027c053150a342c02789ff18ea025c8b88a9c812f013c5028899140638244ff8e5501162a344e1809700a62a142e28051152210dc036806b00de1fa4411817d0a7e1f541cb8a890c0a321a411c9df14ea2a140458a8d086e01fc50d882306661f542708557025e27f428585090c92190c136826f014211d45c0849e90472a140458a8d058602742ab8d70809f342c0458a8d1386025c0298a850b8a013c0288a91086e01b4035806f1c9e20647588823154a1ecc3de8a890666349c54e87e523f9349e199808b151a17140288a91086e1554688809d058605f41cb8bac9a17270c16e8051152202340448bed153a0bb47694bed93be38ba4e1cbed00a62a140458a8d0aae270a5f6c06f00da01ac82a8053150a022c54685c51caa27fc19149c380de01b4035905500a62a140458a8d0b8a349a451c3c702ba1ada079c9e918220c8a04bc0f3153a342c0298a8504f60ba405180970fb7201c1a0917481e70a14079808b151a014c54285c500a22a4421b806d00d601bc82a8d290aae028c35b83c71f5e03cc53a8053150a01bc036806b20aa09ec451903881e703cc3ed48a38682025a3edc06f00da01ac4ef905504f6014c542808b151a0d2c5b089ff122a1f6c16e917c8fb709ec046808903b605747ee40f3900e025e1468a7c80a70144548806d00d6013c03780530fb62a7415889df012e20044018805100e2a9454c8a8914fa1f942778c8905260a544c280b107d214ba04bc05115221f6c54e8d611502014c1588097152a270c3f1840117da14bc1f48d4505ee305407989850fd2228a6a2c05115221f6c54e82b11386014c04b8a950fc63584540840117da14bc29587e51c492fb60458a8d00a22a446b08a810ac201bc036806b13be41547208bed13db462c4be49c380de01b403580530fb62a744ef9055009e02c400a8c151385228e0458a8d154a01bc036806b00a61f6c54e89df20aa3c3416a836f194a282c60888191b36228c53e49df80a22a4404680891a89270e3ed8a9d086e013c14b80b109e6254a3edc097152a022c546806d00d601bc3ed89df20aa158c69082e913d2304464089c313da2d824e1c06b00da01bc0458a8d012e2a543ed856313be415469089e918223ac454484ef00a22a444e187f10a5e37ae847852a9bab183c65849df80a22a444ef80971ba9277e045805115221fc484780511522014c0c184370d6d270e0458a8d13863f944ff49c38b5e0c8a04bc05300a22a440458097138600541f484f11696277c901804f0161270e4e1809700a6068c3f5843700de104436a4d45830635126cdc3411035277e0288a9100de0ac46cd852f07d2261420889de9b370144548804f1b36148c5a580b09b371f9c0278c230161270e552809700a6366c4e18a9c9b37022c3f885751c41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4936435912ea28721e48a14bcf8ce21a943968bce9a1b10046af49d390f217ac298852b0cd613c426e83f48fb31f645ec8c6f13a508761108d0c842f087410b524b81ce0184090835d03ea0ca2924cc1b119946261929188a48f1ddc3bc800c854715dc53482a29eab3d5455986e316493d5636d8f54a2b32cac3748aba809f013c8ac51bb809e46ea8dfc04f237d470e02791c2a3a3013c8e85143809e450a897c04f225d471e02791c6800f013c0034f05809e3c1261cc04f18713b5e0278ed69d27013c7494e99809e3a62655c04f19553a460278e909d0b013c7424e79809e39e26c4c04f1b1136060278d80801f013c007400d809e0032008c04f0021347e0278d1e9433013c50c4e89809e3a2268cc04f1a3134060278d0099ff013c67f4d8f809e363a672c04f19c931f60278c7c989b013c6264b95809e2e525f0c04f17c12f960278be4806f013c01b4039809e00e25e4c04f179101860278060971f013c5c74b67809e2d9a5ccc04f1731453e271914f22e149163be9243881a17ea920c04f00a20034008800f006217ea91fc77b0fd63844367840d00d548f63a08724a477013c2f185df00c148e627486051a2d48de119818c942f1ee450b5235846a0b0a82dc04f0022416a730c04f0c4a189c730523391062e0413f8b68a4632184917cd3705b548b63e78493092a14ba915c04f0306314435b8493238548a63e487cb22f5489e53a92258aa230fa8e7c04f239d488e08b836aa44308dc11a82c4a43f41cc8d78db2a43b19046348f1aa437171468a51a9809e46a290cc04f16ce1c8a4bac79512e94176027801120b9485e0278f050ea23a6a90ac7ef05ad484e1c0832904be219a76cc1251db1484602785e90bda0182907c5471a2d48362ef85aaa417481427b84f513b620044e85205a4022d044028b16a40320044058b14a3fb1c9c390825f040547ce1c391d7809e003c00680111315462e390918b0e49216e3e4885b0e41474e3e48860a33b013c3ba8d810e4a21848c5c693231309741015129809e44a4416517d822a0afa8bdc04f07de40c435986b714e2125411a8060a1131f443e79088a2f312e41dd8462a2bb005c22e8204a2af013c22c80610bba03542d351398fce1b4289bc2950526269a88fc79110cd445e2dd8e4ea223036c19750fd8db62b2a875c763159943a61c3838520a9437e2b88434a13f1884848c78110bd423e13987aca11b171430689e50a7e138c3ef8801141a282c5088e55118e30447048d1d1ae214ec727881d096e0f5c07e84070e723c6a83cd1e103a3013c0e88036a0d712c4835505988221b3a81ec9f91802328a81dc841200328447f2c557226d3f7611282789f6323345c38db29f5724fc505884a9bcb200c6f28d149c8714fc7214fa784660ca27cdcdb31edf2e1c7a14f299802249442288410b0e093c25389d29d07117c23084109cd315b421a4e53890e11924d7c53f135d39062718ac29c5f138c716d12d103138ae56e816b1551386e2d685a502160392705c05b0c01374e5808dcf959647dc58d4dc79d822bf42dd8b0a9b83155c0978dc71a4936de0cf82d29b37044c1b64d8b85ee0cc40a981ac9adf0e146b74d838f16217a6b7c78d10c13586027800f002200344ed4d3f887610f424583f69a7305ac6154d3784c6014602780509a5b00bc16d494d8f8225320ccc297033133ae3ef8cea8daf1f648c446d3809e041c03045fb8dae1b4a2fbc5f700ba17ea4b8c4e912e134a64039138855f00841574d23900e41e20ccc837033133ae4048f9a87231f841c84cb384fa43aa4f5c2ef13d5234e3f088d2991f29047d54c2985c245f260ac54722f52fb63f0915696d30b7c7344aa5900e427a550c75321bd2a762a88d8a9533204c84644258a8e109254ac3ab1edd2a464078fa6951b201c6cd4a858d16445a540c76323ad29f63bf911e94f3150c6b84a758fc245e224fc087093d1856405861494db1a3c7944a2f8d26474a513c785144d277e1d390fc91970a345b448c9842a40f228bc25b200110de35591f28797053451742a18d1643a2047c43b096610fa046c04f001e003400889a28117335403f4089870e0b6a03fc04f001a00440078a5c80df1b3416d406d9572068c598406b809e323a028c00f1d05013e037806d00d6022482a82e100a22a440278aa100fe360c54e407f8a2e022c546855500fe1efc3dc87f313ce30040278aa101162a34047808d1a521ec43d5886b1add01fe03f808b151a15540278aa100a22a4421b808f011a34a43d886b310d60f1c55287d90fe627a46128c81079616bc73d407f80de01b4035808920aa01fc4648dab00de01b4035808920aa0a844f48c2500a22a4421b86b7078e022c546855519652326037806d00d6022482a80511522232c54084370d6e0fbc54283e3182a0f1c0458a8d1232320461789e905422a743f48557014638bc28642a180de01b4035808920aa022c77d8a8c80ff014454888cb150210dc0ae86b707de2a141e3807f153a1f74150407f80de01b4035808920aa022c546815d1a7e29d42ab812f014601fc46181bd01890a86037806d00d6022482a80511522232c540843702ba1adc1f78a8501162a342aa87f313d230941e384e30a1a0a8421b80511522057435b83c700de01b4035808920aa232c54083ef150a022c54685551b9e) (ReplayFast.packedGroup 6 0x1c296cc29125b13ab63f58eaca79f4b3c9e753e590ce16949f1c4bd1b994f8611482c2a7bf0d0418a41fd8d2607f439153dd8d2607dc39353d981aa037c9ec8060a7b716949e885aaa7b33f7c03853d7a6560b0a9eacb331a2e2bda9e9cb1d278232929e8c1232655364e6008d92a79f014416d53cd96524f2e57a86eb15714f261b98adca78f38e41fa84910b494f161b98ae4a7871d8c46653c186e62b829dfc7d30f96069416d53bd82d62b429ddc00d01c94ee60098188a76f4e4c40e8d151ced4ed65728b2106162b428c0c37b051a46029d9c28d23d94ec60fc8726a75f183458e538b824a4e2a9d6ca8126254e1e1439386a173201c19d90b91bd94eae2c9885d0e414ea65718ded159d4e2627a9388a74f1fb471a5389802a11849c453a5957a40e456953a38bba01829d0cc251a394e7e2718b06a73b138c287539b96062c245408b00a733045408b82c2a72f0bcc9b3539584ca217a7e5c1211f9601c285cd0b9061d4e4e4488adca723375c072538f851e0a4403a538d8a922c829c4d3890b594e2e03c81211b9a16b29c4c10b024203929c3d1cf05853bb627b8eed00194e16090807109ee169a9c1d20726d216929c0c00d097647e627b91f8a6ff2be43708b349bb70a2c6ed537d8a9a150c574537b890a0ed41f9537995c62b3c13e8310a6ef247c4998ef2a6eb09f419a8310a6e74c245848ae716762cd45698b3f04fa4dc61718677229d4dbe1288ae6a6db0cd48a64c0f981e28a29b5cb0915ce2b4c59f827d13d54da66e683b500e94d9e14282c0a6cb38ac55f50eba1d62b2a9b1c7dd0e5a27ea9b0c5750a55428e8518f42a6bf37342d2535d876610429adcb390ec62cca9accc01049a21143de831d10122bcc9078b2ea6af1fa46a553558c4a16949a9c4f509ee01d29a8d351101a2024570535195ce204459d534f8fba1f8459f532b81224caa9a6c10502654d2e78f8ae510222ce29a4c4f509ee01ca9a3c07700f618ba9a2caf30ab22c0a9a1cae515a228dc55d534180ba017c1b5533f86962b2299ecaf70dc22cca99dc1fb02b54ce61c08383001d4cce9869332a66f3adc4068ae4a66b099412e8722a6674c745a053318a862c22997c125024216a2996c387070a003a995c10701c9317e13e8c5ea6532c6c56f830b15954c9e5db850ca64b2c0c33b8b00a647138c56b53218fba1f8c5985301a6022bfa98fc6250b514c7640088091671410e8218b36a6372c9c3b18b24a633279c4f98c0111322114404831d1de62b3298bc2f905794c565a0860d16414c4e3068b1aa6231a3c5ed4e958fbe3a52987ce3b164e19dc592530d9002200c59d530b9646261458453098fc63a52983c60d163d4c165918549167d4c0e3068b18a603171458c4c998fd6326297fc35f00c14bf621992fb89160fca97cc06108b23602888c2870e461d0c67f91cf22214bde59985bb161d3fa63ee8fe8913f13d444f52b9801e4ae297ac48b092219aa979c3610eb220ba8d2c28723494bc627790171b9a16aa5ddc7dd0a5e149c04e853d17754bbe27486050a9214ea976c7d105814bae34186ce925b05dc5f14379925a0de2974c6830da14b9e0648b7681d3042407452e590d649b2971c68301154b86148828f01dd4b7e1c3862310cd4b76341917aa5b7048c14683311db208a410252d9851e01c296bcd2f25ab31cc06552d3818e2ed2968c5b11a492f0e3c18bc2a59f067c16d52cd870a0e1c00852cb8a5a29c405852c9833e0b42962c65325894b1e2058b62a58b193c29352438f1e490a961c34b07354b060978b22a5774adc95d52bf9a6e1b525aac68316a94af64f88e090c8d4aee09284c304ca4ae6006801113a14ade261812504ca003a80cc12b20314ad63d787a7046209e2959c8dd114d4ac660b919ea55f28643d552ad88c247f274bc28505e63a5a955c10f02654aa614282f307253fd644883110b5e3fd2953c33b20ce24cc60882a2a54b00dc21e4db7850a0bcc6db52a387e2149a950ccf301664a7e02d8188a53b1b4494dc1ab01154a662598410a52f09e4745529583560e141695293822e14ba5a5cb35157a2b4c5a58b2ca2af187c8ab52918ef209d43d54c95992a1912947c28b05122742946c4e30fc2357a945c7250e42056410151738ed645ca1c9c1a324290e2e2a4860d10021714945881d071645c44f389f1180238246ec8ca4871718341c583931c1f383c652528b8b8a200430689ff13f2280c63a8c011c1245c4652838f0c854a262ae8d20a50b4a142d3528789de340c942c5a501b6116403050718696200449a89ff141a460c1cd8ef91a1e086c88d80fb20e14a0e177812f22fd4a063e787291412145a93fc4f509ee268a93ec39924f73214152527985ee00da76ac35d1da949de2b58d5aa4eb0bcc14291c2a20319ac8808660a4e720444078ad8a4e33f640cd802ea4db3394931926ca4df15ac72e526d905e20b42f98f04a4d71fbc1c2911ea4d305dc35b526782ea0af2932c831105a498e3ab8f049f2b1b447ca86d483fb07f400752618bd60fea92fc7d302f20d84161525b8f222182928d25b06c20d8c928525b8fa60b0c92d851b187220d292ec32f0242039a92dc7d3015e0b0a92cc7cf0d720fc428c883524af0d7c1ae8060a4ab20c4416835f1871494e2218b82a4a31f3c0308f2b98723caa927c35d1a3d)) (q (ReplayFast.packedGroup 6 0x20baab4c0e300e93d364068f4caacf1794416556585c62b2a70bc80d06e60cd413e8e16aac7158c58d5561809a26542e9527189ea13dc938555f8402056aaaec5c91c9d556e349815aaab305946b555578e865452aaac28116f9554e1409551827a3f3aaa7c293065d553612e832aaa9709f446b554992de45b2aa3c5e119ca2fec4168c4d1b1e0424aa2d2f122d5550e00890f49e7733fc3bc8f3aaa83004c0594ca1994227a2754c8091d5154fe0639374aa7b0cd41718398aa772b6c13e8ac6aa7318345765537810e020c3244e51851e3942a9acf43157d54ce2778526aa632834463946f8a8251ba14fc29f0a1954be2e487371c9d54b67ed89fe83d703340f5552b8a9e2bd26aec5110a1202946ae550d8e8a5432a94c141032d549e1ab817f050e0af2a92c07508c9548e34991bd2a46003a956c0170d224ab2a91c77903f9548627791eaaa3f028c288551d8ef2003aa8dc69108c22822a8cc89115bd545e4488ad4aa2b1164517551388b204540305511803217144ec550f852a026aa86c35704ee07e40bf8238aa173fac3208b81093a2d72a84c0e12a0f441ca5c55058a7643cc88c4d898d260a4c6c454a3852a528aa81c80113fe41c4a71c37529c554061be837b20b54a1e91d9286a9d70a1c8e794eaa9ff1d0c22c84d907d6177c24b54fd8c1a2a2aa7dc083010a0e7aa7cc25115b953de006905ca9eb136424b52ffa9d63b5497f54f39e0a20d2a78c967099953be24e8b6aa9db4fec5418555151553ae195832901b6539287bc80d21ed53a639c834d1d7928563488a14a9cf20043078b5d1702172c1a7881ca9cb07e403050ab93e622644f48c11069e42ac40e5285972a4a1248ec26f12392ee61a98bb8a1db089c87654e397ea2e0a8a3c5cf228e2072a70c4a522bd537e1a4839aa9bb091438754db8bae448aa52c9c518223454a528bd68237046c9a64d479596351c5925275a4ea4d04a0654d9815a45aaa6bd4d7030a2e5476354d784661d1c342817d1e0a11648fe54d5830a2e5441a54d3919a2b5aa68c8cd157d37f62778dfca99f01e430f8e5ea99b272450753c3a85618349e154cb8ea2176c6b354c990fe24fa74cc1830d0a3a6435c54c798362f62a62c10b0b592de66408c11151a2fbc3958b78a98752e491d8dfca9832b543708adea97f13bc05794a89c2f2484506830f1086077470b54bd868209f418754bb82562e0aa5cd23b1a0552d6a5a8af6a96f11948fc54b595d217145765381a702481aa59c625212152c62008af6a95f110438753af86fa0dec007535998024d649898a81275d387614a8e1ca95b429c0c28b9497372e6c42154ab8576026aa54d23b0a5d529e27a85a70b4a036c22a8060a94b16bc22085a4a947038c9039107065616b491d93a3022e121c300505b801a416aa50d3a3250939ae3bc8e6aa74717649d14fa79f4e061a8dec45f2379527e39a8b76914b1dac452549da20e48eaa4dc15f04fe064c0a4547988b60042705c05f1c151566a3c85550ab15266635832f04ba0812a4bc391191d525654b8a4520e22ce2a49c4f5002203842d6549186962b3aa47c60d15f9523659f943715c5522e59d9135159951ce9c38287044e51caa44c77516b1521e1148726a11f1e0c8475485852607d41984f458fd23d12a41c7e104a1520630d861f002151fe57b8abb0dd62caaa2cd459163951f657986eb156d51ee312946b00214f5e50393d6a8f32ba42af8afca8ef11fc40d525b8fd6496a840c7ef210150aea158840a8eb2b0c0b58aaca68b4d145795473a39e0ca2a38c19f04cd15662ac8aeca68b2c0c597934528df138c68b546d896a130c3d651b989ea1bbc8dc93f3002151ae3f2886f1cdd51a661480189c971f442d08e4a9d4f0a4c75354678b560c7c393545d85265172a32cab50ec62adaa31c4e319d551862d285a7090a036c030545f81c20cc299dc2930d1e4cec0d3800ea77b4ef455d545d84020cc2a2dc3f1270d51662e28b02a8af2cdca2ac6e9156d514e070861f0b514cee99d800ea8a31534578544f8eea4be2a26c4ef27b614aaa25c1ab05a5512636f8abca88f13bc9ed92f11b9a511603c932aa8872c9455a8a371595510614282f526ce1f540a88a54a87f2c049fad3f5166550f63e985ab0dde391289ec7e510e244f2a1dcb1f15ea2cfc6d19307194a2ff468b4f6f9ede2242a1cceb7103950de4488b87119950d675b881d06762b9c89a8abea867207419d8d0f157d50c619d834b157d4b863f792e10fa94f0e58d93c315b550be5708b39163a428455b542d86e62b52a14c5a928520392a15c845284b50949e0542989ee1692a13c05105a150963b1941ca84713dca03542185220b6aa0fcae515b6171456b541d86e62b7a983d307167d506e2718b08a83323345728e5b15b5505e30f85a90236199a8dcc45f237150561b994138c1a2b6aa08c2e315a5503e8eb8f432571503614282f30579502e06c809aa813169c2d586251b99501e3e987cb05b601449df802ea80b2bf46a08ac6a80715442a28b0483d70c54188824703d54f7e40393dea803003406c93e900c14ffe68b8adea7fb2c0457e920f15d14fee34f8a8aa7f3044c04d53f780fe29b452e53f58b8a2c6a9f9c72104be1c9a9f8c59501354fbe5838d4115a14fb60b9815aa7d7304c0cb53e98f1a07cc39153e781be) (q (ReplayFast.packedGroup 6 0x2bf45458a3909c65104563953b1e9a23ec50589ff283243645b08bf529d2478a648d3091922571ea1f964299234c24a208c9115ca2c1c5958b41262a2b4433793fd89c63fee7a18f4d1415324698494410aee4ff47fd8c909fef4ff475b8ad715fe2b0c13e833b06e619bc6528a0d141623ec48f84e11fed4ff675b8ae716122cb4a0d8ad304fa1714687866f22593fee9848ffb0b8a574c337952d2a0a2afa7fdceb726122b5c57f9647067618342e585c91f361ce47fd488b81660afc16093412bd10786203888b110e234445380cd066e0c4c0f088b29ff728c4541804d12da22ac4838d2f18e64c24584860d1e86284c44c8a111c12282c48f8a0d118e0dcc29e8ffb0832588c0d7812f0c8e0e74266806704e13fee9fe87c51ff5510620b87e92c960a142d387d501664bb415f944102fe571ab25c28509ee13d47ec961d19e53f6e12c87928167024408380b2882f4c2470592230b5e592c20b8b2116322bf487c95730cde27fc72a8fdb2a761fa417a96558ffa14f45c4564b8b5e590a5c4c27b0f8a2e2415f5505ac8e28a453d8ae715ca4c8c56e853f0c1a423499b9433108227fc3b788c72a09105eb2584170b5e591c3f487fd05ea0bdc9b796491d55105e2d796470fea15bcb2a8a2914f62b9c5728add0c1a42346d484172a6959562b785af2c8e105cae9866f2a5b54b45a0963115a554b699b964504fa54b4b265645ac8a2b4220bce0b24460a1415f82bd022a02cc3008013002a1244246818917e631240e3826108720e2403c8416ac8f591c56b5653a866594665691f6ac9f58ac5a0564da62a36a2a96d52d2865592e2d78ca72612590c17a82f704a24dbc7558ad715b659263068da8ac8f2c1c58496458c1a3dbab21cadf16662cd49898f6eac472c1c58496231559590624a848d0f6158fe3728ab2ac7b2b2c56486dd158158ee00a84f72bee16b2b1cc109021e397c2d484b10ccd58de74295671e0958d657c86eb1579574e56e8ac9165a2bfc8958b18a16b42d4284541790ee176c6c8882d1e0a122424794172ba558ce43a92f3172a4992931d263106158c62e296089d572afc7558ad2ac5f1b7456a5449a8922cb2b16cae5160e2d045908ad12c574f141ee56299ffa2c22910c18525da488435c562780e201d40398d86ac4b13bc2eb85690a4d50a6116822f0585455e02e805f08b217648ab9428ab4b0034ad256238c1a428ab10c7e92c35587e3f482f52c3613dc27a8d451fb258760a5802e92571f7c200892aac370bd43169619850a4762b0bd3d30ec65062b0ad0eb15a5584e579876315f1584698d8b2cac1f2c0c3b18b08ac1b13bc2f08e90aacf1d6cab355ddabba2192b05c28505b5582619d8807103a581e4ff8e5522d958161409118ac072e542cb874f27b958061b78e029c5f171471755ffa6423f6aafec75d02f61ae2afdcd3b159957e655a8ab70cee2ab455b8aa709c6552aafbc4bd08c9310662088349c8b39149c7805d08c957d60978b1cabe7060c9cb55f186c2577aaf7c7ed070a219aaf6c079002a116c07285acabd73b1c2d395e98466579e0848060abcb415469d91d6abc72b243378acaabc32e5441495df82fe5032aeec5d72b7555d661295749dd71e2c7755157a746455c2d255db81aa16a2aecc6772a95480e9959202abaf19e433d8883223241a429d540183fa50040394fcd8bc648ec76b8fcd044e1c8a504c45f141156463f6886304ca5642aeacb8f04520daaae9c05d092a50a2ae8cb0722da2b42ae7c7ed2b562182ae6c86b2a8d528e1c18071237b13dca514f9f8d0a46f242dc7750e7e3e7c42d87a6ab972c049fa95189bfb37f468155c9830a48ec8f555c782120daaae2c45100c1570e24385acab8341541a091d6ab7f1dd439f95b8a97b201ca5e55bd982e50caaddcd0322d6048499555b98d0a4cd439183cb0d7156de1c08bc3249a1f345ca8595220d56d65ca8759228156ce14a949ca98b117cad694c516c9561e3a09586ab63097491e859317f556be43587750e82561c42f55ad99fe46f2ad5c7ed070e0e14a59905aab5302b4901554b9022552a52dc2e714b5569e2a18b06ab4b003c0088998ab4749345ca875906ba2f1a918c37f0fda0a34918549d8b2a5272ad0c405110d567e8b58a55058205e491d559da8b22ce25d8c7ed1761566e4809599825e35a2acbc7ed177d565656f8ad52646345a6c3d3bb0022361aac9c38510c156461c38d60ab1f35ac49f4f09a6964edca0f93011e125162ac6c33505c609f45dd558b870236240394d6f8fda35baac4c9e9182236cc56a89e7049a27a46088adf157e2b6cac58b60a0bb003482e86e9133155f627785a7265614ba294c5750a51467600680112af9216e42d862509bd3e7e02e805f2339216e3ba885f10ca1f2442d91bd1f3d561eac39588ab171ef490751b98d2211848dc5589972a2e32ac3c05b0eea1f2490c8229178d52fe02d94beab0b02b404d557daafa276aac1c7cd057d545e57b94b52a2d56063f6886129664cb2a27c6432ae54676a27919d00c1285627a8a14aaff276ca88957d9122262aabdc38326720044abcc00d003155dea8b8af6aaeb027453c519d8f9211648ce557391222b6a8c4c857231216b27b1cf63089555c69ed916a9af735ec5404fbd8f8a3ef2ab7cb670bce2e64418556d85d22afaab5c5e524ae) (ReplayFast.packedGroup 6 0x2cc45678b3709c609f44088677127e282c9b693c3167d4db620b8d4190d61fb4ad58bcc9a2727ac20b8b45160a2bf45618efb13ce30046898b0906e64e6a689c33525061fb41b78bcc93d7105c9908d1313d620dc99b887d26da55b458f8b21158e0b8c77f8c751a8155b641b933706e655b459e8ad10f8e3beaab6c8370b8a50d4b228f6f13fe4c1c63a82e31fd14db65a28b05160e2bf419d837325053e7e39f8f9e9a43305c77d4ce9a25a50ca4f5c417264252546898ce90eea34844f587bf100e2cf49b68ad09a432d145828b0715fa0cecb0092829a272d145718ad72ada507c9918d13157d33a69a5932119d227ae6908b1f16422b1ca9d89ea9a4359a45678ad110561714ade4ce9968a4c845828b0714622a0c57e8ac316064c941718d211a520cec941812f04fa27a44f987330e6a0dc46088c81127e226455284eb07422e048178ce8acd309f46148335229a2cf2b33caed09462b02b32c6850e8e1accb2dd65b0d69598e342874729ae1ad27dcc373119a3ee49ba5639a61e24fab1ac18323b158a64138edf1e09505e2ed94172c713366b148ad28a2758d459644178a26105c43a963319b22fec2d785db2612477c1288ad715b64c8c5738abf0c1a370266cc4172c6621d466c85db2c7336444168e7f2c72313266cc41710ea1fa43fb8cd925fb21d474287512bb220b43438b95046608bc35d92fd0f6133662899309082e21d43f487f905ba477cb198cd90b5e179c5ca8c4d105e0ccc11787a91dce1e4c132826305b609ec1288ad71ffa2afab30c22f2caf1ec477384de99b321d44168e91106231343ab87cb09ea04243fc87f707ee16a472f856f19b212e425881d10871144e20b851310d23e3413287e52b5e58cca5987e50ff20b7487492cd070e4cb400691d7011a006c00c84e30146272c19a87e30cee585e153954b122158264888b96abb3559c3a88caaa8fb51f4593549596122b4c5a08ae72c622c8aa20c1832819471e3428e34a21705f48e3509d89221aca83cd43f2c1122763b191a11416393220bc89d221641e45728ad1066a09f458384e316661f8c44e841710f61fa48ef87f7157615b481c909d12224d2c59c867711ad47f68fe909ca0f3227483c910b8fd20bd41428c592c961ff4445865b0b4d35061b9833b126a27fc50683991b66210c134872b2215228e05185451caa24546a088a305594d36333934d0b5141e644e841710f6510498490790fd2477c3fc82dd213a525456f8a4115262c0456591e316695256984949515aa1b945545495a92a576284ec6850e7e1acc35a937b21395256271833b1d6e525456086e5154d525613e8b971222245446b867716764f04a4a55d995d21b9455651e386e6478aae0c22d0f61510643d87e5227a2dc45d494b30f060e1c99690e9259a57048eb800d0032006c4e58b9709c6244404687e32bb12276b2b889d160e138c59987e31642293457284170d2e15dc568827d28822d0498a9337278a3d0c5068a0b134223ec48f85c70cf219ec7b99374a88322745d4886f0f02564244ed617113a51028fec6850e7e1acc35a937b030205dc8fe565f85ea15bc3fe565d82fa2f8ab2dd37b2cb34fcc1e58726ac2f585cb2bc2f5050a592c445917da2fa169ab0bc89d2c2e592656b8adb283e2b9cb248abeac2f2274984952d082d57a64ff89f91802585ca0d8b3b0cee23eaa96ceb7083e30cca96953b2bd154b675b85c52cae54b4342873f0f821acc1e38e56abd30cec51c8a8b158e57a459156579d6e1714a1a952d13f219dc60093d3167530ce57e8b0918662b0aa34c4811949395e72b9432a1eb046408e81349f5b16bc7d6489d975221bc3c187811f1a47cc4378f8d17521e043c18c59265a4b341c390e921ea003413e9468882f227420b965716562cccb21907990f615b483c87feacaf22745998b2b082e1f9443887f70ada590e36e8af6a3c70cec13e91e2994f2aa43758ad4913b105c653887b0fd20bdc44e8add15521bac8d68ad4913b329c93c82f705ea105cb21833b2cae2c945658ab504fa1bac7098af1078e2272b2bcca705ea0cec40382f72c86595c51e8a8f15922acc3f184e304fa40e448888d7261e2dc459693c923c5595e3f4841710f61fdc65382f7082e15b466e507990f61374334866102224e8c099807900ee41e43d887af0e8a1e4ab23c5af1ff9590e57f8b0105ee588e36f8aac994f105c43d8ca6abd30dcc8f150c39a46430c188517d8b5a382c243922322fa1802ae3d64b0b4d541672a91f69ba70f3c5af4417882e21bc3f294b31752564420b886f0fca1fe417a841710de1f9472e853d0ff20b745b8930f2696374c58c8afd15b62c6c58e953b158e0cec39687e309c6235c4b789f9122250144108507054d374e20b886f1f1a1f94a598ba90ec22dc49a58f0913fe541472a8dd2aa0b4c3c3f1836f13fe3954a8291f721d154164fc8c091402272456b8ac316063fdc9ba954b0882031c27085ac9fef2bfc5eb8b0299232244502889920e5105e64882dd082e4c24a208ff7164228e45458b1915fa2b6c59190f90cde0dcc27182f5158e54ec47d9070a8834c24ae34ff79fee2b945838b2b16824c5433784e31e86282c7a682f515a13fde17a8ff70b8a0bdc12895051d55478e17080a3209b41348384c9199222c6c59187df163219bc59090f915b6)))) (q (q (ReplayFast.packedGroup 6 0x2bfc6ef87e525fa59b21e9c7f307a62c042718adf0c0659cc59a93091ff559d65058f42ace71f9431286272cde0232b38c7e52cdf0e14b364ddf801a00446ef43d38fc60f4ab36c86f0f0621824dec00d0022003c4de4ddf801e00621e9c7f307a6377c572917715ba21d48ef966b8dbe2aa2b27c68525fb1cfc99a4ddf8fe64bf41e98ddf2c9d4ff69fe8b40ac9f0a5cafc964784a258c643a91deabf3593c5904ddf8fe64bf41e987e50c4a189c43795f922ee377aafcc7f307a64bf443786270c4a1f943018ddf04fa1f9443787f905ba0cd42718fe12bf22acc58c90391b5224442d7954b17f62c9aafcc33504fa58244889647052e2fec36f95f8ac130cd4ac04fe190de477a6efc27d1642358419a8fe10f06377ab00c22f0f594bf61e98b072c0245de43a92fd22ee5762b00caff10ea57f68ef9622aaf3382475743d3902a0f4c56b941f15b63fb63018da887a7180c13e880707a63fb427188fb200e28347a18b229fdb09f4301857716122a0c57e8a311ede3d0c7cd837308fe172c5058c11123e317c6918fec87a70f4c403827d0c4a189cabc84e311ae2444af4c33b2b0309f45cb557990de1f943ba88610eea35bcac092cd2af10f4e403827d102a0a5c1e995e92a5a3c221e9c6030fca21bc72e853d07a60cec403827d09c656aa1e9c7f905ba201c13e95b914622bf4541833b025e477c82583d3155a172c2e4902eab7313ac2028d5e87a72bf419d88071232320448a8e09126627fc32383a116c2131c13483d29437028c1d48a1b05553c2e11986ba8fe71fcc20b8b312b723c2c33794cb1651572650588cc9e1756e420b8ae3160a4c8419a827d09c63c2cad555b9882e572459e8417166219dc59b866f0cda105c594841715c64c843f995b9167e2c1454d8a4923c556e639f88730eea21943d387212b7213749bd55c9882e2b8c59e8807066a09f458284e3264256ae46b9608a6db1fb4ad588628fe7105c598936d0cee2cdc3378b1f15c62c1414b87f32c625722af5c0a50b8e142aaebc0a50a154db620b8b1f160a138c5719321200e105c14b936d1679572659e966516514db62bb841715c64db47b9500d89ca40327f9c7dd1fe518f63f1863caa1f1f04a87521d803e4872953c2fd254d18ee3ee863a81d7004c0754f7b90163dea7e8c7e31fa14b6e09292da9c8b4b6472248898fba2222044c291011136663f78d98a03b21e49798d1924c909763c287e510e2217c30e868b0c422184092806b203a01fc12e8729266a12248bc4bd185c22f42a85c69f2a15403600f900c9fcf12b47f355bd8d3e2e0a31ec0830c79543e3da95d6a43b1a7c90e4f2990163ca27c5c69f1f15538e40094e29e27203c78951c18a924702a02c4ef2b914ede071950ea6b33a549ac511b810a446a7f0c2e11fc122763ef889c9257151c49550b984fa42e2925c41f28093c7e78f93b681d7492c0754f7b8fc23dea7e8c4071fa13ee64068fb8a9330a1ca4c558b8fba4dba941c54925054b6e03b92daa29f1f748a7500b8b8e402a694c7dd1a5127ee3ee89fa9a231f7468849558fbe25528f9c7e123e539161468e449f9b1a147e654c58c4a5312a39c05f28e5511e2929446a70b04949c2542389ea508a5e7c803179d22264058888935f16c44d747db84fa1f6a8a6c7dd22993cee02d8f3a9d531f7c754556d8f1a562aa25c7ef2895526e33d949aa7bf09f49ef5389a712227a62fc80718bd4bbe3ee92ee81131fb404452df8fda4b7a944c7dd25114b4627292d09b331a3c6cc52958fda4a5291cc54724714836277920ca23f1fac88f4e6989ba39a273cc6931cf120ae3ee882aaa671a24afe54e18bc254ca9cdc46f29c14cde25f841096ab1fbc5aa52778fd249da8aec07b22b9457e237915e95431a0c55052bb906e4cda74ac8371d29468e42e92baa26f0a1c89b4a3f876a28fa027c237009d401e13e85c5100e44b46f64f0b9022203459b95af167d344e0418085074127ae3a390068c7b18f48d147f3882e2d1499089eb1a2656bc3a087f3145229ec56f8ae315ae2b6c9918abf15ce3bec30682e313d2279c6128c811802093429d89551e1641ee13f91189e171b6c56e8685200e1acc0ae83c7054a3c2c73d495586ea1dbc42447f3882e27ac68995af0e822d1499085771ee609444aa907b158e54ec59182e3101a1fcc8a78c750cda385a83dd07b15961b6c5648685200e1acc0bb818107c60fb44d38b9509ee57aa83dc2e31fd227a463a8c811a76057483d900727364dc69b88b34a7370b8c13e880d229d4dc636d8b2ca0f719b470b8b350cde1ad4596495595fa2b0c58489551df53dce5a2932114922cc45828b1f159e2cfc98384e304fa0cd440683731e8628345058a1111f6247c70486790cf64de47f58f729a2727ac20b93211a262b7c5718adb15c22afc77d89e7180247cc83d8ae6a3e71834754507b90d61fb4acb885f179a1e0c8f94d1393d6105c9908d1320f62c7c58d8b1d158e54ec4089370a4130e1c6c3507b882e4c849cd907b26e62b4cb0a920911994f0e138839ca6e7565c3f690e9179941ee9cd8417168a4c8417187f313d2279c6408c011a7641ec40683731e864eb49e9507b82ba105c99087f313d2309413e937310224d4459786db164e1d445c686bb0b5e41ea9b9d321229e4dcc336930f10d657629cdc4172642) (ReplayFast.packedGroup 6 0x1cc4382517d869645f458e921d1d5145f62e2913513f245f46008954a4432bf4b078b030696396c90ecb870d4947f62d794590b4a1d8c2208bd4a2fb138c2e2853f0c1a3f448be827f1ba7183429f85c5226a27fc5018e551c12261462d869f1ba545f646b8ceb13f2522a616cd61001a02346ef80510022003caa1880105b626644978983211a18346164e9d80ee03842d385ad090e3bc47058601065e04549db8e5708ca005c1024e5788c208040384cc7801e006cb39447788ee232455f4b898ada1ff223bc8c908ed275e403880d1681232643d8c5888ef105c30e93090c36187c3018acb15864154569880d08ee19bc33b95e31cae2b3223bc4170c3a2b4c30f861b20aa08ec56593090c062b0c2718a77144a54d45068545101a231c47d96050a7507f62e28c251822331c4c241e191922c7c0fe8acf15c62cc458289d7260e0784337867708ee2ca459b9663167907865679321167e4c1c5988b0509c620345a2837328763d0c5058a0d118e14ec1fc8b1f142238247f58e550aee3dcc59e81e10ea22e245a28b1f0ae200dc0978e9ca0131d4435a921729a92e26b1b95e1030658a441a41e1880a247c58284e3153629245948f69127e0a040f049d791922c7c0fe8acf15c62cc45828b890cda19bc33b8b29166e598c59e85c50fda42649d3889109ea27fc4eb8e5502fa40244c24b89919207f45678b89184e2cf2887c28521d3442c8ec4c2790d64bcc5ca926317192e260fe88c9160a2b8c5a284e3163e2b3c5988a49102a201c7b985c51122180c30589ff14063954aff8e09130a35c414083c7013a309c59490e90c6e2e22874c3c705e643a455c86e515e918de3428636a1d32d1458f82f30ae200dc097843f098e19225c4c27b1712442c910934106d6488c084917d26a6397a613c5c51122280c70489ff1caa3da41ea83cf110625a42668c26a00f32ec4224a1b893a487223bc53f0cf619e433787bb0676171440e89ff140639544638e09130a316ca37864108ee3d5a464c41703fa232455f894d082e1894313900723ad23260fe8a1b1191401e1c28c489bdf3094608893f1bde2e227b9c53f0b8a3dca7fdc8572592509a7b9cda51121286e20b8a1b26123dccb1996469ee74d1c73e930918922b4c5638ad10b8a591250dc4170c4e189450d84170c4a189c70bd67100a22fca50dc7e520aa43a4b3648c9882e07f456188c9129b4d1c73e8c489193105c31386252ce2377a3f9cdb72c4107f61e987f303fa187459f8ae304fa2c142718b312642180c19a88c90cda19bc33b86790cf62ca459b894d0e8e385c72a89151435253659f837304fa2a6c5248b3d1f363dbc7a1847f0b9e282c608891f1a462dda464cffb167d07f61e98b31119219dc59b866f165219b45718b050fe6180c14b85771ee618943138e610f1a07f458f8ae3129a2cf20fec74703fa4fa45ca92ad105a275c427909891930f4c5828b1f15c64c843f98577052e3dcc2719007167a39843c1886b2b9d113ead88bc287a71fcc30183d30c3e186c30e9309089e1eec4648adf23ae19bc33b8add15c22b5c14b8e57a21e47f2464c8c90bb621dc8bb8bfb261d23263e187bb0c3a4c2430d861f0c66180c2bb8e5725fa2904549808d166a2ccc11d941d1ede3e6c42285cd0b9e282c608891f1a4652f445588f911914bf62bb86030c6618749848e570f760a5c337867725fa47f69fe953123fa4f04a968af2aa634f24577952daa6221129fecb2d23fa2cea97ec5770c0618cc30e93091cae186c30f92fca75715b417b87fea5fb19dc337866d052e4bf49d593fd0e561cfc7cd8b38a7fb15b443d87ff09ba332c3d886b5001e08b40e68186a75719bc5958a8f147a478a97ed2b9165a2cec887c73f1995113e3f983d30c3a4c242278b0115be2cd4271827d101a235c488827d160241e619a8b96889f1fcc1e9861d2612186c30f860320f24c8c8eb8ae715ae15dc227910f15aa45dc946c6dd15b9113e11d8a7b14522b9495d92fd15aa10042a0946f251a3f444be88c704fe30945068b751d52010c5ae89611106113c1e483b0a5fb15b457292bb10f6332c39587ff1df227e4600942b05ee1cfc55490c38dbe2b7283cc7f307a6187430190c320f1443e43b856d1939430e43b85db10620a5c416823706ca043c13e930922ee1d049a890c3221e138c47e893f1212282ca378af92c260dcc425510f8ada443a861d5fd15fd41e63f983d30c3e186c30e8603261218cc2bb8e5709c609f498493fd100e23f446b893f121227e4505946f1b66503c3959079199721ec26e8ccaa0f33d0c57c4f8384ea1ea272bc27d150628c45848b07066a20347b783731f363d0c23f8a0b1822247c86143d38fe6180c2bb83d30f761ed43e087c31cae2c6c5808a4115be14fc83c833527562cd4a0e8f432016283450588c7123e14ec188830f075a03340a38f82a0f3395c5808adf20f22cca72bd2fd0cde0a5c72b8add22ee59227ebc3cb0e45395e97e866f0f6a1eec14b8e5722ee21d48ef94f89caf0a5c61982972ba654b4afc4c3398662b5a4a6c7c10f6a1eec14b853f0b8a50cc72b8fd713fe008c72a88c7129a14ea97ed2fd0c4e18949d587c32cdd39ce3d78e730f514eae43787e50cda45dc987877517f61d049d58860acdf1f94b379673aa8630a46b052fd8c4e1894337866d264a)) (q (ReplayFast.packedGroup 6 0x2d049ad86850e7e3e7c73587210e46543c6b045a395a654144ff8948836306c450689ff1376141c4518ac70fe207842d18b230fca55b22d1ca8b14721fc40f0831d0fc6210442190d90c060dbc1ba8b5d0fd20a348bb8b21237a44d477c8bf50b5e11fc3958b81041a1cd4a538b1d13b2322451785a328b9269e883820491471fc40f088a32a5a1fc40f085071146374c0d889ff137626e4ab548a3836228343f185070fe207844518ad30c1a396c8f9884915a22b341b786850e8e1fa4146909925fe36eca8a89a692932d041a585c506461fa4146916f103a1cac59d8c89241628bc22f85a3275e5172451c9bb0362141c3f881e1114628344ff87e3129226fe5a089b98696171461487bf103925263068e5b1082212498e836f0d0a1cfc7cf8e6b2a623582451d1770a0d06f670484b6836339544dd84e30a0e1fc40f0956703622b1c569853f22ee2b442e28e5b100235c4724809d0f9e1f44343868918da269a0d8d5671376141c4dc81b1137e141c4dd89490dca1f8c34b9177118e14fc72a8c5b05be245446293152ba24fbc78380a3025e170c1ed80c5128606f45be827f1b5506c64da89151caa0d2ca828a3915162c8c55882df014645b44518b97055a17342e7868504fe059c0d88b1d114e56844f149b9aace26ec28387f103c206bc4dc8949929226fe8bb8b2092931a5c3f891770a7e231c72a87e309c64c54ae893ef241e3c1c2e186f307b625244df49b98fc6541417b87e90ffa14f451c834b035e231c48a8e550d2e1fc4925856f24e245b45cb84190d0e1a242d7827f0de627644dc920716fa180c78355679376141c3f881e10fca374cab595672adb51ac43794b32a3a550aab5c7e528d621bca598d610c4e56445d455679caa47dca96c7e52a5954c60708d8aaa5b51ac43794b320aa54763138e858706218a4ddc7f103c2141c4dd8b009ba721a4742956724ad26ee3f18ac315fa45dc5838dd31612200430689bb13fe283489a8ef91cb616bc395960f23721fa4342947b213254424ddcdd313761d84b0786850e7e3e7c73587210e46377ca87ce5709ee4d5a4ddc9b5118e2bf46e98b090c1a45dc583880106961f8c5418a311cb6282c5088a131822382444c91351df23b3c2e489bb155a0b7c20f812f13fa191c4bf826d036656f4a87849d0d8d26ee8bb8b071ba62c2472d8a0b182244d42e485af10023b3c77c869713761cac39a8b030d0a46e43f490990d6a05dc00c49bb835e26d45418a310fe22e0445589bb139a1bcc39d84012a3a278a938c2f724e24d5a6e9c7e528d621bca598dd31bbe189c7c6551d832226ae3f4828d1355312e3f48c4aa5fb372c84c5221aad620b28bed17d052a038c8c2521d81c2517490e4dcf93fe39546e7521d80ee189ca5191fd88c2524a8bec78d03fe55b434884610e51374e1c0957a998f0bdc16a45078fe20784283888f90ea56d489745078fe207846638507111e29dc5128acb15862b1c5648ad115a642344008ca51cb60dbc87587e9051a117ca6a91f901c63bc4195488f8a0e01ec03c8cc70fe207844478b41160e2cac8be931d08be1ddc5ef920b1ba616bc9c085ab00ea036c34895aca2fb2c1c59093152016138c599866f0a7e2a7c5268b41093201ec03c93090fe207842bb87e9051a374c2d785c3270253549ad8b39108233ac5068a0b04fe231c4e2921c911f331c97e85072442223c58c9303260236a2447c801093201ec03c93090fe207844478b1b0cde1fa4146943b0b5e4e04a6a917d0dbe2ac430182f724e247f2a6ac45f0eee36ec5ef8074911f138c40085c51a1e27fc4fc90f31802223a910ccc725fa200428387f103c22c0457e8aff2442117c3bb87e9051a2f7c6dd807523f2038c2d78ef11a1e0cac4fc836f1699141e66387f103c2141c3179347024604946c553fd852a3b648838d9b0135362e3f4828d05aa362c16d463d85aa0b6c17b81ac8a0f331c3f881e10a0e29dc5128acb15862b1c5648ad115a642344008ca51cb60dbc3b090eb0fd20a348de8d891b76269a283ccc70fe2078431e8b41160e2cac283931d0fd20a346e98dbb0b5e481c4ed93af1b125354a2e4507960e2c8498a900b16662d0498487f103c21fa41468dd30b5e481c2838a0d23e62ce4a3d8dbb13b5141e2d79207160e170c14687e90a7e138c54f8a4d1caa245446390f30a7610145be8d2f041a529c4ed93af05aa0b748e5850727dd374eb268b208c7b4ff466392fd09c618f458c93032602370231ec4e310024c243f881e10c7a2c6ca1f853f1a1e27fc4fc90f318020e44447cca506ea374a31ec8010c7a0d2c3f4828d111e2c746dd943b0b5e481ca888201275e0cc46c494d581c25472a3dc84510820dbc3b08d88a877581c687488f851a20043b186a5179e27e40ee8c010dbe210c558836f066203849e7463d8c1a14fc2e284e31002343c4ff89f91406395446390f31802382444789550c8218f432153fd998e4bf440087f103c22c0457e8aff24421fa41468dbb27fa282c6088b611a1e1cac2d792072a22548c100837d28bd4ff64008ca51cb60dbc3b091bd1b1200626ddc6911b754bf65848b2325fa4ede3df8c28a5fb2c2459192c98b8a59446874cc78fe207843f2946b10de52cc964862728f641540068cc71bbd4b26437926386fe3e3290ec53b080a221c4ae88a70896) (q (ReplayFast.packedGroup 6 0x450c43d87e9051a0dec16d825b04aa0ca419887a901b638ba6e5d5cf016a06c49a692a09a8b0a1c3f4961f05ea592c6a2935702a2372a9a6c61b0c3e53dcad286df01194a860d8887b18b206c48a180b52b9e51fc43d93092542578c1b795f909aa4ad43b084bd269a16bcb0787032a99583e1a5963cabfb1bac55d47f38fe62ccaafcd4f72b4a1bac4de55e3a5420a343f4887b05b6362c0d6805101b6055426a8e2f06da08bc3d8470390021c0aaf0c279044a08bc19455cf8362572e43d91deab6b005c7c755b18e7e1a14735559184ee3b9a05ac1b110f61fa48ee8c592b22186c30f957b06f6508c05a8d2cab2306c443d87e923ba4a84ac8807b09aa4ad425e934d0bb217749d18a190f6208b435d8be507720fcaac8c1b122864a8443d87e923ba56441bd957aab231fa48de94231a5955ee4de808d0dca53da23bc6e515750f4e1e98476aadf1a140fc8ed70e4d55b6404947caad70a343f482f7135601ac16a5567a6f6555ea8786b3091201825cdc8011735553659a953195f21b74596552da6f6543aa8ac04f0d6934b6786828d26ae1a1c696550f8d6e08d43595453a3fa03848de945d00e147f603b807923f94a86070807706fa362a910c8770bb63644910835f24ae123c5e9866728a604ca6e5ca550faa372c950550bac1e2c0205ac29501c6003404d80b5294d54165228a971705535651e8a8f1705509e1c4942683b309d40cf81d8a95b572c599544f8b8a04bca2754ab96661b7459553f98b8a4fe2786c6891e19529eaa6832ea9471ec43d3825904f151263968acca1270a4c8494b5b96b61aa29fcce4f226a522c3968ac8a0f32b6c57e9079158d4c5e5f9806b189149fe102832c9ca716b472985a697a3155c5e8527182ae0b6a69fc43b077234fa813c835092e495a649c64719263aa205ac11301693fde2f38b951872395e0c086b49c5f08dc1b64dd3aade48826a4c02f05ad141e28393b09a730f9c35948b5a04e20723f9d64316550f7e69c8abc838f060c98b41b19ba6071c0d88b012c462bfa0d8c7f103c206c43f2946b10de52cc141d51d18d906c60d896330fe64ccc98484e3038e374c98787f103c20a1c17e82f505062c6c59a8b33287e14fc1ef4283a6120bd472b857705061b7c5584283a612395c999930f052e14fc45a8d490b8a38bc40c89ff1caa316c4c28d71079e027452a81390505395e58c853f1cad071e6e981b12c661fcc98787f103c20a1c67993092666071c5808a3115062bf457f8b092c1e2c0c583860d1cb61cb46f28a0d141617242e589ad1822271436e881b29d23fdc19988a7262e251c0ae924793be1aa2679c7e510de22ba0e3c4e303620be4b198dd30fe64c3c3f491df184621bc29e93092666071c58d8b35166650fc1efcdef14160efe65d8ca4838f06c46e987f32c660be48ef886f0fd2308c29e93091cae1fc40f08287248e1b7457692711b9633cc0ba817f13b23a741ef83bf09b210e40e38bf2a48f15dc3f881e105fa06c46e987f32c660be48ef886f0fd2308c29e88b526124ccc271930f052e35242e28e2f1bde20644ce89ff1caa59546b8809d26ce05d4b259271025e1a5432183c30c0616b418d8c489a934ccc98484e3149a2d0498a8b3926b633ac8f98a0d1416231c4e2853b0e0e10140a28282916b4c2472b88b5163a1cb459048b5a612395c99984e3261e0a5c45a8f110e5a1cdc39c85c50c1a291454b8def211a25f44ce89552a1614ea45ad3332612138c5268b41262a2a7c59c935b1fa2210467587310e5e28345058a11118e2714704853b1fd610144538d2f116a34140a28d489caf4ccc271930f16322cb459596110b8a395c72d521d8fd222ba888c2f523b1288ea248b348fe71fc40f081b114461fcc3f2917d10de2dc4a59862718d9288e1438693040248748888777001e03841979557239d1fce0d88a230f921f3c3f9961a985b09e43d547f3944606c46e986910f9e1f24b1987f103c20a1c616924706f61fca923d24b248e0a1c006938108be49fc98b804f0e4a0c64624527fa496003407187cf08be16b425a924724fe387438a87ab03862fca93fc0e3050e52aa925c37d189130b698494d513a201cc0388c2c8a6b138c29a521d8ef207fc8884a238fe207840d882870fd242646dd8a22a31321bc62c51778c4e528a89bc7531d35374e6e981b0a023016c7f6c18517c93a768e7806101b6526272bcdef1415374e3f881e1050e0bd43f4910b0ffa15bcb1a8dcfa3a21d4c76f4d3d85f248aa4ddc6850e8e52b435a45078b360cb20d8c5070fe207844dd81b1159634f43f28dd3166650fc1a58e57165e373c8b74e578d0a45f472b8383011a18943c58a0908be217c3948bdf24fe462272bd17d236e48740464d3d96362cd48bb89491665168e5c38d0e8363141c3f881e103621d848bb85a31a7a2c8c3f2946b10de2ea4a5986272a8534f63b0876320222c7439f8f9f0d6a39ac39087232a86089c0708e5725f213dc14a8e9d27f23b62451d4b31ac1168e3f881e10a0e06c48bb87611376168c451952d0b8a3fb45d84c6d80a20a3469e48a38fca1d84a35886f175252cc3138d608b4726ec3f881e10a0e06c48bb88a30b461d844a490eb0d0a1cfc7cf86371cd61c84391905516b2395c89b84f70fd232224a4c60d0b8a36a2451c7f103c2141c0d891770ec2) (ReplayFast.packedGroup 6 0x2d0e277885b2d0e1f94b4582f705ea2d0c34190992cc6591a5a1d68b10b613bc9048e392a3a2d0c312862726ba58ec02e85df241a51349dd87f52d1958ee1fa91f52d061e448404b438fca5a049e3868d16861f52a8ece3909de216cb4387e526ae1a348fa93c70bbe189431391f929c301cc636520985ea0bdc42d94e12a3a1fd4b3d968d2412189cafc520990b65a34b3d87e509de530c431805f00b64822a8ec4ef10b61f94293852d2596177c83e82912a3a1894313800d070a454aa8ed63b1751538617a885b0fca0dfc14694e10fea59eca8e968d18d9538627794e10a4e4b2ca4e91bcad1b0e1492d568b8fca5a2643787f8ad0f0a3c98854799c3651e4ae1952490b721bc42d5685851a52724d1c66d0cee42644d154c389de530a5e2c28f17893fee31286271ff55a0e312862700215a061d993c6acff16bc68a567d801a00440164e178ad6308a21bce39086e1c9250aca1529b201ca42dd1df0fca385c5b886272966216ca358c6c90b7385c5b8861d24de216c66e44379c7210dc394535f85f2549a70bce170fca52ca70bd26f2a8e59f49af87e523be0a0c3f28e1710c6189cabd4e17a6960dbc1c392cd265a023400695431ac226f48eb8e1729ee0bac3f189cb125e260c2a79067025e0cec82a8677126a24cc49c827d122a23ec6088e091b663b242758895205d59f69af926f0fca1e0cb3682571ce5510ea218adea6bf13bc2eb96250c3a4d7aa04c4ef281245aab3dc6251931598e1f48f8eac931254b1a85acaad31044b1e4be397c63e3c0c3805f07e552de0d182f72429505e43b87f6a7ef21dca0b5347ac6a0eecb1e527f8b5a169408595eca23f02d43f382a1223e01e4313838301c25474756913d10d245dc149832b2ce60d649fb517781c20e0c313807700f245dc4d384f5050e169cb398e0b24fd447e15080b50fce21bca3594b314db1dec920488f802e003c208879114d91e263c88073081631e236cc381223d0da63c7840f0d9d0a8605a82a10f121a34347868b06d2038409293fc86d30da444780b50f121a2c347868d0fa21b6415049d98d1e1a344ec802f13a2006403989db17e6252482a46d98c5e4d1c36c84bf096a130c07193810bf6269c70581a304f2460402787aa86d302d43c486830d1a0a8430d956b06d20c9c208877f1de306ac2fd464b9dde3bc4a5b4369816a1f9c15087890ca2192c30d86830d161a3c34687d10ada1fdc3fe887706d21b24018924101c647e4a538f0f08ca10fc8dd8eee86d310f421a802d06d247e29fec07700e20a544d352f999ee003a6f4c8011bd221023c4c2a1016a1f9c24a878919ee003c09289e0a4431cac7e44789816a1f9c1508495111e5954b2493fd0ee63eeca2f92f901b61e2430f92208f1359343c49240a7fb02d415092db0fce1254b2693fd2c8e00344cc83d2a7fb1f9c24a80110c5e1dfc32b887b0ca21eba2d0c5a10789488609292212c8e11843778ef11755488609293fc934f269c19847898f1207fc39483d308c200c2702c00d2c8d195e12c82550da1194632886570fed266612d825f0da1192e325864f0fed125625f84c30d9d0a8605a84952ad221ec3f387f70ada1fe4910868b26661a0c347868d0fa21f3cb318e0508220a8401789db13a226642fd87e10ec252945058d351085598e43d922100f601d43be84d5237a4ad416589aaaad359ec05a95690fce598ab3dd56926a64d5ab3cc5451a3959de8b68b08aad3125405a87e710f655a400b87f70ada10446cb5569816a1f9cb2a8d4aa8bf07e43a287229c3b0a4c9884495816a223c24a87cf0d1e1a2ca2f80e3240e38142d68e0b00f6114470e4e0581c638149034495816a1f9cab49663092959ce7788e5f1ddf0174777566f8a7e2c82ab4c0b50fce595424a877d2c6a1b3c2d6840f2ad1125624a80b50fce0df4b264e1d8c02081408b8e1cacc706a420b55c3897a12e46cc41f583ea0cba702d5c31c09595627a84f72c8d5936b1e806b17921b42a66c8090e0a53347264495911e46f405a87e728be12543be84170d9e103c0d48074a8bf1a343478683054227444ec8019005e00c44ed89990b8a18342fd87e10ec2379224ac0b50fce12541498cf728be003c3b980e106564fdc02e81171cbd4fde09b8126892b223c8de80b50fce4fdcb2384f52caa59341dd94930b5a1dfc06d86d10c02095424a848d0f5559562d285a701c258f41dd8030a7ef46f4a2993f70ee633fc03f8a5d01b64d24472564d911e382c05a87e70daa1b3c017877f1a6e13d410280e12c923bc41965649850e2f6ab23c02f00621b52b22c07b00f213d4a3c85a4a7ef46f4a2980270022003c01892bfa57e4fdaa2fc6d1034e054ca2f92408a0f179492b8b950bce2d9c0fc8506ac7f0bdc77a563d8daa34dc36756378fce4772b1ac4bd09721b3a20bc6d109821b5205ac0b50362187420b837f2279584eb098af0ac6712e421a40b5836202d464fc56d193d588e7178328ac3f00dc21f560f8cee1c1aaf1c455092d573e36f8abaa51b1a1c34480729b971a1c3448074981b1fa46ad43d3852a303205ac1b10fe202d41e94d4595be4a3456a4cdd99ba372c57743278c36187cafc40b5816a573c6a28326a543046c3334dcbac7e2c92193cdcb254209941318326aa9b20044228b871d794d363e687c903fe3402950cdcb0362))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc91d806b2b1a4d0aadcc89f0b4a169c22c80d519fe4f62ac4c20b0eea5384ac486850e7e3e7c7ba86b50e461eac1e5827513ed5626ad49588ab1b082c3ba8a2d2b1a219c3e493e8aafb13bc44f93c72af95636277938904ae4f1cadd85e30bbe33fcb4b558980d655de57895538dce2c927ebcfd70d6953861058a2d17671dd49438bb328bd51e636e8b18816302c48b553778cf256e282cc7c5062128b642d820b0c4a18743ba806b145a39845988af50dca1b7455c8b2904ea1a1439f8f750f5528b61058a2d20b2432ead486e10dc61a1439f8c5115554166516820b00d62bc437686e7156a30dc5924f5da2fa31b63f68c6c945b082c312861d00d6216cae68da32642189c3018f5d20b24ce4a3c86f50aee08ec3708a2d14fe2bb45608ad51df6201c4f48c752b123a346088c81123e55dc69d85c9043e22ac44688f911a2432c06693dea0b315dc5208a9315e22c6c5658b3315be41649bb8efb100e27a44f389f118ea3a34640891f049a382469d8df51f46087c6978c732aa62df29bbcb1b15962cccac48efa9ebb189c3128f5ca5431c9411287aaa45f094c3d54f5da2fa538242cd1d72b1a4152105c4ef10b2082c2eb85a5245e21cc95084d51b9a56ec7ae52a190e6238c2eb92a0a45f13bc42c820b0bae238c2d280e10fda0a345d8837f097a48ba9b0c1850eaa1aea5a1cacf26ee4de2105c06b10b65aac57a8b312d3e082c9b085e32476502450c81850d76511c9cb86e51571082e42d96ab2d3e01acb068da326422cdc59e8b310cee2bd442c84ef06ce2d0c2d785e324765ac406385ad0dba2ca450c96810dca2ae413b81810d7608e46e6807b04155ac65718acf04fa200c58f8a9b14924ea467489f9140613ac6048e0927be07940f3888320d22d742648640ad5f5a7491d560d90b221acb06569d86fe5a72b55d6ab00d62164b4f885b1b462d0c91d85e32d5e5ac44ff8c7511da0b7414280392d663d5450c81850d76511c16056b384ee05fc0ed56b18bc24d2c2ef923b0bc616bc2778f1f103a40440c286890d0e0ccc6ed9626ad5f01ac5a185e126795ab62638d9cad572d0c2f0969f00d6216c6d185af2d534d2c99e943313fe31d447695650dc20b8c560569f968648ec1bf88592d3b1fb41468bb1220e1e0c3c080e118d95a6e36e8b2696872d0c9b0c85b09de4d82b49d69d102e0e62a30d69b15a13fbe590969b1fde3bea5a1c4ef10b2169c2d280db168613bc71c938328c22864b40c68902f61ad2ad4c6db0dc22bba9b0d361168555a661c8061106a08cc35a552184e65a5a42cc61d0c4a21642ef84df2476178c42d806b0c4e548482d8af516621e0c13987ab14324f3aa90c06b0c3a189442c85df09be48ec2f195210f0609cc73987ab10ae28641158267033e3d52a90c6270c4a538299cc6e115ed216642c885b0c3a13bc9b091ea90b301ac42d93392812189c42d86252672416c30e84ef10b23c34a908f0f07d247e4039540995ea2cc49e7c6dd16514ce69e7956910b3216442787cd0f92187431284ef1eea1e9c3a98a1901b64ce4a0455698c4a187403593cf109e2164739862719ba09d4a70c08d28f31b844de53cf8c4e189427796931e1e47e49e783e91e1a53829e7c06b0c4e18941bf828d279e33726a3cd47165d4d0ead286db01194ce631280db022616aca53968308c9483613b81db046a1eaa901c293001e07ec99c8328a24b270c4ff505995960d045994b4390b65482447c6270c4a5a0c00786948e13037c72945298f761c22035c4ef111e14a42eb861d11c62d9444f8ead024210440358a268a53223c3c2868b16861fac27785291d5a4e24a6290588a53223c3c2868b16861fac42d862714b214a4ab4488f8fd613bc44792030d061f543f5877b224a219a901c88f16861fac27792030bae169471c95bb10e6218a901c88f0fd613bc9019681278e1dec63c52038ef65a7c2f085df0b5e216c6d1888f16861fac2778867241a480c9a195a9070a51e49205343a79a4d0c7a58c3aa40713bc447920d2d4e480a906c7eb00f24832b53c7eb10ce0e140d19241097217ea901c88f0fd6219c5a1885b09de16b40909202ad4b1a343478070ad471a94570569f89de223c2d28e3910b647aa447c88f0ef61874313862524825a7c91d85df04e6137c73987ab10ae08acb50c1ab04cd5a7e31386250ef6490442d861d0fd62d0c29484110bf60954a9083f51486122c3d5452989de1a349a38c7927b60ecc29453439902304478f934316553d466d98f50a4131ba45544be18fd61e440d086d1241217ea447c7eb0c4a189c447868317c20fa4ab45361a88e4d82b4ecc11123e2d84b4dd37515c956ce1c095b300e55a6614980eeaa131a0c1f48f0d2d321f525a1cb432a110da63f5868d06d1542636c87eb17620dfc146878f2a1231b2b4cc2952c8d5a5e26f87aaad2b2cdc594872d1679501637386e915552f8630e86270c4a1fac42d86832a1e1adcab4963d280a061cb418be103424ba25a1c6270c4a1fac636879103562d0c368569390b61874a9056918dd22ac242dd26f10b555a631286272ad15a3e0d085faac7704b41cd551d850e4e1c1ab8227065d483643381211ca616b41dd8c78a4131a342084b438bf61a3499b4a5d8ef62ea242dc85b0fca13bcb438b430d161e145d2909926ae297423096711e41) (ReplayFast.packedGroup 6 0x1fac6cc92a924864f9414282cb14a935f627780b10b4a56345a1c4ef034e02c42d385a529b252fc5a1877b0f061e049f095bb1afa555c34486872bba54926bec7ed050a4e9c16d83c302ae1a525a1c0b11afa56ec70141a780d6069c1f583e107de02c442d84ef1bfa2d0c3bd93e30f061e042d285ad0bc64eec11587092716589c3f692d91a8f066c16d4b439bfa01ac0d383eb07de216cae680b109de2d0c2d785e30fda57bc433836f27164d825a1c1a71bfa511cae6934b00d60f841f7885b016213bc2d285a71b9a031c03c807b09a629843f68e4527ca0dbc7f78b431ea252144f489f322ae304444c8d472722016c88e80d90f5601d4134827903360b5c16e969327e14e461f793909ea30fbc8408f510a552d0e5a18b1e9ea33d2c44789e913e6455c60888991ea21cac40b8db11e613fbe7f78b3c9bfb069c05884ef1afa4f8cb5785a49afb02c45d841a79bfa35f4058806b09de069c2f1923b0bbe4ea450c96812a1e1aec343822d2c4e1c243c084d30f551c263848d86a753069c91d820d0b5e37f405895cd10b613bc3f6956310ce1d843bd822b035e298499096b714922cdc58f8acf15c62ca459e949127525294170812f13f224cc0158d692ab223fab5bd48513d2304478f96339656562636d8b32a90b521447655639bfa069c2d785df0bc635f442d95cd016201ac277836f070e4d866c38a6122ae4d84476888f21025216ab2944d99a24fc636d8ac8a6c32c7c5678ae3167a4ea48d7830aa2af27a44f98c1111323c7c9da50818346490a793d60d0b592d0ea488b429bfb02c4b5781a69bb7134cb194d7d8162099e3c195ee84573d546be42098fd631e20d3cdfd016301ac05886250c4e003410487831e1e069c11583eb25e247e4a2680d900c209cc6ed8f30845748ec139806b07de1e0c3f6838525fa06ac2fd8267084e08ac3d54de18db6558a6becb29166228b636f8ab8911f3d2c4764209816213bc0d3828b29b202b49f841a78c4a189c058800d10b61fb41488b7a8163189c312806b10b602c41f783e1034e3984028800f2b4a00c436d842f0119069e10480b18162189c312806b297e069cb418051001e00c4b3e842f087213640309361111d27760c286ba911f13bc44793a6885f1dec2fd41a7816252fc03581a7251a286465a41a7816201ac42d8a610c4a180cae684ef085e16bc2c981a713ba1fb414293a7070a0b549678d5105ba00dc21c84c7145a23b458f8b3d0c82378478f4a2d93d227c46088e091e3e455a4eec3812b1110be058916b09de10bc9ed93a703de0f0c039442f87020a1c3f682d505b60adc12d83288163189c312806b10b602c41f7842f1cc2569436d8a6d011906960d28266885f02c4104c06b07c201cc0f7c7ed070a069414782da8163189c312860300d6216c27781ef1cc25a0caa1800f20aa2994018967d0872131c26c846519a227c470486410b5e16ac058810722d507be312806b09de07bc94686b7226e543c91d916b20fa3c9c2d58465002e061c312923b09de45ac83e85ab08ca005c21782090f060e14a38442fa0fa2ed20f7c4ef00d628b42c9885b247616bcae68603210207bc58f8acf15c62cf45308d7c83df069c13987831eaa1fb41c2819f28e227740f7822b259e075403987ab0fa210bc1e241a78416069a840ca2d247609cc2c985950f0601ac277838103e25274a42832d0fa20f1402787ab085a4b2a0d3cfd71c22069c0394a2d8f061894ae6806b10b613bc0588a2d22d6016c04e8f27020e16ac232801707860eec5da820921025adc5678ae3167a5a5417087daad6f1e0c1c28f5528e309d4a384ddb846e08d46ed4d559aaa2b6a52cc6270c4a1a4c007878d14b15ad61b79282a46b013c91a56b18fda4252b55c07908be386ab4fcb33159634a456f4fef9fde2b42b4bc6832a1d583625c83bb1ca5577602e845500e203928b0c17d22c156ce3e48862ab1b4f8c5d84d7d825e412a385c6831af914a6294870a97cf277c5f3915ea407473c9015589850e5272a42c59524765214ad9558585165612aacc6712ab2552aabed4f31e0a48d2a90c3bb1e2d538623d84750c814b3e1c292cea8032ce4572954b15a149fe59c86711655455e3208b209faf102c1e24b7b870a0b5496782fa945b01741f580b084171a34347807280d72dec105877529c201ac516885b09de175c471915710e62d9444f95b910be577482d87c9278e1cfca004b7b84161dd4a708b7b0d0a1cfc7cf8f750e461ad43d5825307952dee42d806b041628b4ad78b3d0eea538457184ef16523f5c03c95b916f616bc2f1923b0bbe2b3c9d48cff09be27fc3d5891504ee42e651b8ab89faf216c035820b145a56bc59e877529c22b8c2778fd70b5e178c91d85df19fe548422f94c524fe1c943e48acf03ba46dc1b790b8aa43548482d4fd7841628b4a70957c80d728b410584ef00d6175c4718b65113e169422c877510e656e442f87c9291255f439f94011fad5226a2f9286a7c30384636406b945a082c3ba94e12b122dec03586850e7e3e7c31b90111dba1ad43919489297250041e54b7b89de01e4adc85e32476177c67f8fdf09be1eac112822f045a2dec6ed807080d75624a70820b0eea28b4abe85e3247633fc035927f9fbe13bc03d845f24fe01d43928f21015a0f2c9f0406b841628b4a70957d0bc6)) (q (ReplayFast.packedGroup 6 0x2cc454d8a492642343c4ff88c72bfe41ec7c9478985c6449468740b1801610bc058818b16f5192e36d8b2a8b432c0436d8afe83172ecc3138625251a44dc80892031d3902c602c95b7085e4c845a286270c4a180c058818b111e45c416e8ffb2461062e02c8603168a10bc99095b70162002c20c823b13d2279c4f88c25049a382462d8f9329da1e240c585c5130a1904a7094ee831710bc99095b700b2180c5a280b113ce09347c983f900162ccc36d8b2b0c4a361c1c0818b0fda0a340f7864b05b601cc12d83e30b420cc23c4cc1109c62c6c58e8ac7063a2c842028b6123422ee439a873304fe2dda058ca3115062bf4581932516022b0c583834b05c63bec40189fb13d2279c4f98c750e6a1ccc640824d11323a344558d2f120e02c446b853b04fe10762028b7c81631f146b582a502be5662005c0590c0610bc0058c270162078434a83d3083a1b8456a8f7315ed10765998f7315bd0f4e58d86e115d902c602c800b184e10bc5a2823b0c061e240588a49166e2c7c5988af5167a1714a37880312fa231c608899f103a0d347c540b18f12002c143838100b2309c2179321168a18943018be1016245c416e910b083a0f4c1948331251a01cc8e785951eea1d4c1f395e2883b096c71040b189c627a44f389f1184a30441268e09268a02c47c993d50b8a261440188190c8235c4a70841d0e6a286a5f0d5a92aed1e2602c842f0f11002e217932100b22d14301800b03c21a545f0933d26965aa4a5a959d27ea171427184010cee54ec6af4be18f0618944358e7304ae1fb45e1400b885e180c02c87892b6e002c59b8b1f16622bd459e949128de171475f916e801701645a28be10016223a5f0c62517c2361c02c95b70c0610bc3c48b4513d2279c126934519ee02c26c3c7c90c964a3267bc60309c64f5440181fc97c310bca04842f16f73d54005c28d033e002a3c4cb050d2b2c043708ae8885f10bc3c187eb0b3d10be3f580590c061a546138b7b19ee1e241458bb3168a2f842178b1f167a3dcc571442f8fba06ac94a842f05ba0fe485d88ec97c32b5c583833b14b20b7494a4bb38f060e0407183d318d6094c8e784d90f56013c24491f896f718945f08b7b16522e9e7d48ab296f750149e54a59960a2c0c57f8b0710064d8a34ac7eb0d2a33dc3c481ab070a5082325c01500b20e0407182951786192ca53469580b21fac5a2862517c21a5452c838517864f343ee888f13d2279c2718c111e1249fca004b43866a4532532cadd0dce2b5252ccb05142b2bfc42dc6e915591a563f58381051a454a2cfc1ab25d108e6aa589e683171f4c2cf8ba7269102c658d8afd28de2bb2035cd7115f9016603580590c3a21cca6d4059831648ec05887750bc633fc7ef951b00d653fc2778059047201c49ec958484731a5402c806b01621dd442d818b2476178c67f8a151fbe546c2d782392b9a416c0068d612cfa475c44889ff14ca31d447682dd05da5acca7b405981621dd402c8a590fda0e1c4334a598162216c03580590472062c5d995cd0eea48ec2f18cff142a3f7c2d7885920b52856269845f2541216682a95431a42467242bc7eb0d16022a0c5c4ef016201643ba95b904722d940358eed001e227c42d905b00622994ae68d61130624bcaa182ef031604bc47689e913e6304444c869523ae46746d98aa520ce17244bf870997020dc48344695816201645d9423980b202c40d3c7752bdd016631386250c06216c03580b10eea0164730968324820034aa1800f1e2e29940c5c00f2cfa490404682ef025e23b44f88e090c8e131c21c83ef0db6569202cc0b1031602c46b784ef00b201ac05894ff0eea213c31681a707c201cc14580ad0a56502c67f806104e63cc20d3c4ef0c5a45f4035852f29b228549ed87892a4101660588059034e062e91d85931e750166035818b07c20fbc42d86270c4a02c4730800d001e0164ad241a78162069c6b741f38f42094c39141a78c4e01ac058818b07c204d4ae681a706ce213c27781f31b0e1c220f9c85b00d602c4a7f8cff00c24fa43e88b7a8317189c312885b01621dd40d3818b0bc648ec52c8fcd0b2633fca8d8f3b0e4a3984028967d079608940ea905c8317069c42d86270c4a13bc0f9818b1ade02c20c5c1a710b6189c31284ef031607ce42c8e608317215cae681a706ce189c03580b129fe1dd434a8b4319fe0184a9181f327d208e434294710315361e06c906e968702c40d384ef0a5e4f6c05584610e135ac4039469589de1e8413995232372018403980ab0a5d069e31386251eba02c2072c0150e1102c60d380b100d613bc5a185e32476177c07283ef07c21494b4e87ed050a4e9c91a94291b0e1dec3c08695265a49c26c3c7ed00d613bcaf788670f564e2c2698d8681cb2d0c91d85e3034e039450c89dc81cb375c03581a71686177c91d85e3016213bc3f693a701ca1dec3c187811b0e0e1c431879b1aa210d421c8521006e05fc9cb40e5850a1fb42ef85e300d613bcaf78867070e361c07292fd015a490c84082cb2b3d03962f184ef2bda134c2ef923b1c360394b13960d1bb605e421c8521272e00da6ebcb43247602c4b4e4d7d845a1eaa5a1c1a7016201ac27785a50b4e2d0c1f78dcd00f235f4a238dfd0fda375c9b48a07050a4e9c0a882c29bfb511c277806b0b4a373425c93e307de) (q (ReplayFast.packedGroup 6 0x3ea491f4709801602c4300836f00b22d140448b1f160a2cf42e28267166e200c2718a9b14922b3c68789ff13f2395460495eb03fa2b8c1c394bd20b607940f381e309323fc2300c7eb0ef6219a0fec00b03171dec5d840898e12022441540df8fda0e1c966800d1a91022638484e3011235040058cf701621f7402c8b4513d227bc0c58c11136e0a14a568f0901be01e40fe85af0b8a2044228c6e3156107f602c8c111e120a14612934b04ce002c53c8d1d103255cc3c0809d078e1cac0fe95f308a21f3c6e58e0b013609e406c87ab09a2180206fcc2518b63044271934b0fda099c005805901be56742e291a10cee2a2caa183871bae219c20287611f8a1b1a06fc05918223c249a58267001655cc0fe87cf0d0e1a24729957f01be4672044c70910561fb4005857704ce02c402c870919ee350457280890f02219c24c807916722ccc33b84e326961f745a289e9031630944e2893f050221342d7864b102211444ee87cf0b4a12e4258937b0ae24a924eec285274e40449a9820702fa442c165815a88a338843e78dcb0b4e169406c8451143227740304e21a74e1adc0be935290230a14179922b2be61f3c408484d949a2a7c53c8d1d013a213459595f31c4121361e78005110625845ae915f03ca1d9c42640898e1220ac0058267016201643848cf71a821fb46b0838710c6219c3ca84e316661f745a289e90316309404483c71b9a34742d785a52c960bcc710c6e315750226b1986bb0d6605f40c1868713b606b40444cf78e1202c46a0934b0fda01645a28267001633dc3bd886706de0e1c92083691cc216bcace85c5283e3884558833b05da23b44fd89f30e561cb444c8b1907321a0c97182691d161b3a730c2670ef61fb40058867070e49049a58e611e764ba40d493531b7e50cc60b888e9cc3099c3bd87ed0016219c1c3924106d24e3c02c8f0913fe395463a8a7911da027416e8e61111e3ea491f940505da2aca7d4c68f14a939861b4938f072533de38480b11a824d2c3f68059168a099c005877b10ce0dbc1c38d6105de23b44f4891f19ee1a0c97481a926a636fcb2480c728c133de3f6805904ce002c3bd8867070e358417788ed13e622644f7849906de2ce45728b21149a2a7c9a5927f165633dc2d78e211576088c7da90651c6538863f68867070e3984b53935499ef2b945908a4d153e138c476914f13d227bc4f98281184a304444c8f691a3a45241ea83cf2a2e2df48408d2f04462aea384c0b11a824d2c02c8b450aee28c45418afd160e2c0c56b8e2116024c947d485c90b960bbc19d87dd11da27ec67b87350e1218ea7d4c89113fe3d7663a8df69c4301645838ad706762bf43f6800b0ef65ad44334d4180b202c4133800b17620dfc146877b0f0231b48bb80e104720cc4b398359029a054c0ac8be51c420bcc7aa4c2783061aea11cc0e107060caa058c0b100163502058c267001602c43f68bcd177e0e1c99692cd001a272a058cf5d2642002c3f68bbf016219dc02c800b04ce3ea427187ed1f9a3f7c6139373179a0e1c8eb82391df53f7e3f69543070e2f327e6c7ed06fe2f327d4c7ed179a2efc1c38dde8163002c02c8b0116362cbcad184e310d6309c9b980b11df53e2e11382049ddb101c7764f5d8016389a7a8c33325053cee0d192e89ddb182c7c94ebf81c227844d34e618d1e067420b4e4595ea0f545944e0395ae155456d4dfd86763fd2133c00b04cd376e36d8b0090234cac2d346bf97ca06040304337866e2e02312c8110ce2357a005c0590c4a189c00586bf14da02d244dc6832c791afe31386250016550c02c8ddf0c061afc6b08c6d1ee6475a35fc00b0c4a189c73080591bbe31b48eb8c2720aa09f45a1444f82ba27aa217d055186253da005c00b089e016405a87e5085d09862e28260889f01645a2889b001645f40f08ddb10560164301800b22fa2d1444d932103c2113c31286271bb61fb41c28dfd1c06138c4f490bb1822508c36d86e30d7e3afc82f8b2b238e391275fc7ed164243e4558893f04f64b3a722d66915a1380e56d941f188d37f658d943f188d376e02c8603001645f40f083850fda2bf458086db0dc62bfc556873f1b6e4a4456184c719a204bc95e444f8016561c2274d3f806e34fa6c3d53b20f110be345842e889f1e34435844e976736cc56b489b80161a2c3f5842f8f1a4212130c9e913e23094811400b8c4a01643c1800b016a1f94b36886f04c2095c71b85fb1ce610b4676400b885e016400581e126422d1430185771766361c415934b13d227c485d8c111c1252b4a76889b163a2b847b98b38913710146128c5b1822138c33b893f1bae376c2e2889a9bb708ecb028ae49baf2b6c59095731b660a045fa85cd293d361e9a58a3115062bf4581932516022b5c5838df719ef0cec4f489e718ea304448f824d1d1a36cc39a87331a5e33dc49f853b083b0a0420e4cf798e61f146b581e71f9d062e4f489e7182252b40c58b1d15c22b348c98b3883174d2c33b940103161714a194bb38f0621ac5bdc7ed2b252dae36d8adc83172b1caa58ada8163279c4f48acb15be09f4aa588112c7219b4aec400b80161064217932100b22d1411d86032b6e02c454d8b37163e2cc45828b3d0cee1714271880316f62b3c0c58b29243627fc5018e55118e38247b48f930c82101c5b54b7b8b8a) (ReplayFast.packedGroup 6 0x35644234b4b96822c5c83c8abc922721ec43a86830fce591c537828b0faa13dc04c80951226419436691b30bee1a0c3f3813502320ad4718929b0add244e1fc887b10ea1a0c3f3964714de0a2c3ea84f710de3cf490584e10d2e0a5c35e80790822107c60e924b189210a41b78b4b0fc2244c4224b4b96822c8c58b8b4b20f32b9c17592a6a0df01ec13c50658da2105c3bf800c91371f9c975877d113501f603e80c49e071a0c35987e71e06307282fc7e725d61df434186d51a6e1dec3b08fbb1646417c17a8c590352358c3ca86b327c63c0c1e38b210a7a1f849258c492832283472a906515fa34742d7932f1b8d419628a85231f953c0e78183e30add417e3f38c1ca0bb0d2c8ba504da20e366c1954295a4ae0a5419550239012202c58841f5852607d27fdc18500c13fd6ac58b3e852b0a54b4c4ff18a5a10fc3e784f30f3643ec79a4fef87de15ac5a885310f9e027435b8fdf82ba0ab27ecc9151caa2c245cb827d0fd22b9c1508b1725a22c8c2b69417168216ecb3b4fcf99c209bc04f8b809f9b371c58a8b210b622c1a7e2cac9161a2c6427285b11b813dce417882d06ba3462775c2ad16fa0d246974ead8696413274dc7e70ff13a46b1a84649ccf0e641cd826d297539863128b3a8873102c1f184389cbf018461c8e9a9c8b1364722877d09261eaa662cb07162a16c4662462b8c56002c3174e2189c638842854e45881a133c21c4e219b8e16c458a4e1b82ea066c0eb4dd784da0dc4719481f815e207c2b583ef19a629c40be89d0903f1fa440f8c1c93a313c427989d0903f0a14057805d0a7a15a4591812f2be60bd455e82bf103e0bac78291cf162e3cf45a08ae70b6a190c4d288991976419a40fc285297e15a459180af05821ac440f8dd69bbf15ac9144dd79bbe2cd46eb82f50fa21f3c05792ed057e1abc9494ddf996a15ac1f787cf14e1207e57c8561015e1a0c40f86b30d6a0fa40be928f13a213cc17a82bf0212026a40fc12f0c6602bc39587510e7e2d049998ddf0d6252fc58b8f3d0b6a190c4ce82f5050a304415f8333103d377e02e8ce307d24a3c17a91c29baf2be462886e51579374e13c825304ae0ca26d3cdcb0d6601ec12c8da70f4d372e3598ee70f62369e2198f749b230bdc71880b49ac71f9c6b14d41850e0afc8e880af046a018267bc2af0a192f266728795106921661a58297054650d43c8c00b15b1189e170834b0c3b16ec7fe426790f2448a12ec5e10bd62b643048ada820b46ac50640599c8a2c12005c1050fca002c30e887110be016405a967b0f22447c12e913d0c4e099c69b8bc90f9e1b52082c10510b2002c30e87ed0eea217a62dc74514ce1ea25a1c1850d6929e600d8b42940f27fc4d1cc75105510be028842e80ff3ab41c2807e846327a48b8410590b2002c30e936d10b2041442c8a790462189c451428383022f92133c00b0c3a0044007826684630a0c40a82312696216402c8a790016187450387ed0c4e475c6ef801100a2003c046826713461f4c16b82dd229e09f482a82f30dc653da503c859001618746d3423190b2281a082c00b0c3a1354a5987810f4e1ebc3e582312746199c2d285a7020a5712504c7330e6a229a503c00b0c3a272e3f6837f10c5228e008800d001e272a141ca7910b20a0c3f6862711450a0e62d8a0914f2002c1418c4f29964d0a141cc5b0016176c53c861d2cf60a0c0068d91140e16a45e98e5e98b7002c30e8a0910c6176c090932f17a6533a141d67b141229e41414b6582fa1ad253cc00b0c3a21643f6838510c51e463f5879110bd28263e5800b0c3a176c748485990e6002a428c7ed2c15189e3f686271ccd21363c18b7a8e1310b42fd40898a7a38da005c0590112002c52e80b48c030eec2084267801a394c70d800d2bba1192101c0e11ca507863aa87aa811301640448601040607843f587850d16099c22f884c84cf0224300800b00b2080c0f0826700fd080e300808900b22d14133800b0e1221643c5845f040646dc9c4938f1f3e282453c87cf25023bac428872b16ca316c47689e9182258cc6d98b6a98b70b747ec4b65aaca5a7a53cc45f0f160164b558b650b5a382c06c8cff2315214622f878b00f21ca4a6295ad079613dc9cc88509413117c345884c93bb19b46f7420388be1f243e58a090e525aac009820290b3002c13380890fda01643848601119e0dbc9c4932d070e35848eb8ddf001a550c403951106763dcc42c863b050a0b746a448cf8eea219a428d3d7263d213650487290a2e1b42408cafd06162b0a384c089001656ba03fc7ed1d5a1e14345838700fd18060448267001618043f6837f236e514c63646018112099c005860106fe0a348db8ed525fe31b45ca845901c216a2300c7cb0f9a374c94288511da90ebe0fc8724867b09ec16d4239914e19f41d741fd96fa221c69788cf03c60cf47e740b189c224fa044c0b104ce002c02c808903fa2cc40f08bb1051a1e0482d860101c259cc11c4601850e2cf459b880300b22c1458f85c504ce002c82d917701c20e0c11c801706620ccc1ac8e5303ba05340ac916f0f96280443389c90ec2583c5f2969483fb002c1338059168a02c40448b1f167a2c142e286010e1207f4571889113fe39546b88d1d013a0f1c1c3905b109a391440882cb248921363418e2090230a141c38e452102)))) (q (q (ReplayFast.packedGroup 6 0x2642283c60d0a0e283463a889b20b620dc3a69427051a0e4c04686db2b4a3bec82a92a786b651023a6c89b20b6492c6b645079136416c41b87dd0022003c028800d281e2104424880b10120dbc4c388a3051a4bfca0382db00ba1d342f284590f92519c28392a196ce20d2615c5b109ca30aa94dc7eb0cda381600780111c094a3e34187eb0da9473644d905b24962642240c8430902460a4eccb812399226e44d89d9248721ec686c56919392766006800f0022226c0288bf320aa492caa1862b13b22dc40058a6d10de48c400d926f11462a240469273137a19dc27486050fc634324ecd543025e003400780110fd2226c0288bf320aa0b8492592b924860bdc947860d13b2276c077954705b62a241b7838910163294897957914214a3e92182f72a864ae4097805117e6415417087e90022003c00688751ac2276640087e10332262c14682db06de329424092c2913701445f990550022003c0068019251e4ae444d887510f635844a495429137003c008800d00324a3c92182f7257201445f990550fd200c4016929b113657e495f92930fa2550c4ec82db0c1a0e246d485af225d4a6e95c800f0022003400c808d016a2a24309929b0fc2138c051924b001e00440068031005a14d420089bd25263704aa1529b816a2a240078011001a0064018802d0b62550cabd92938ada444a947c05117e64154170924b0022003c006800b14da21bc918801b151202344c584e5102632cc19a89db172e24443f18ffd11ae16bc33b8bfb11454a362f58bfaa497003400780110a7a00c4016854f0a9626f48899542a4870044007800d0fd235241469426a47f377c62a49918022003c006802d00a223b416e923f05da0b8c046899120aa1b6c0eb81832b4948fe47682ed05c61fbc21752298ea22e32911cc7524371524476520b80b607e490c520389d619f449f462f900220dc3198011001e01440068bf3050a416c652836f06e60b6c4c587c90fde18bc046860d0716396c3b18c4700321d84531c8a32912298a8fccb090b8a2d028ebc285245539ce78190511629358e7398d632569474627285b1238f18246e051b78142142a806c80b201a2102163c2cb058e247c640836f1a760cd413e815d061e0a9c0ee809d1f961a3c0ad51278f9a1f2c0579126a367124416193990a4a17e279bd1e100f23cdc3308669022204ca3b2c4470eca1c128d5c04f022e1a4435c8491076a521c030519d950e002c55150b38ad242ca8a9c2f5005d358e26f805f04f1295e788800b20bd0efe02d85fc805f2324b4583bf005e3cf219bc339066d222e0d486d0805f0a2c464894d1c625a2c6b18a57077e454c017888b0c1a2c22445cd632d1623241df9315051625347188a5722a600bc3068ae7112227fc72a894d1c62358c52b83bf22a6180c29e8d71013a0a149b3964b11160afc11992230b4d00be30187e70a7a2c8c590957315b627fc4fc8e5518023cf403587e1013a23343b0828526ce222c15f823324460e4c2d48a551f52004c0175153877e295cb4588c9223e3cf2542cb410c122c52527d1790e410efe1458d6314ae38c429e968b129a23242b78a4f077e2c8c14287e11ede2b6c542915313fe3954035809d255229528a9d68b11922c8c1458b190fce25347278d150e562c74013868b0ee6492c04543bf851623244a6968b1ac638c429e8a57149e0efc6434a85835248521dfc285119238c452b856f051614f4b45894d133e267472a8c1111220efc5968b0915ce34546b88b3b013a1a2c3b98a8528be4d9ca5b93b8877f266c6008801077d293e5908b07168204bc14287e10c86267c72a88c71ae23e4c04e83f926ce0afc9548d97149d295e8bb8e311ac65a2c4a688c90516454c9028f3d233a2c8c5908b0b0fc213a47b78adb14ae25f44638c11127a283440e858914ea0ccc063836f18d5295e27487e1050a295c29e87e70a760fe46248d9706fa352452a868d09e24d1c29183c4a33b0a2c464894d1c625a2c6b18f8922a63cf4902853d0a26321c3f0899b1802401a8a9c28b22a61a34142917ca2a7295c3f391530fa21a3c6a4515389de295c3f391532c8d082e34796a5041601d4920517d89de2f6a017c6d10d9e06a41dd802e9aff50645068a0b142623144e28899285e35fc5eb8b191566428456e4d7f95762c846bf8af6929b0bd4145894d22ee295c8be96a5050a48540d4802f09e22f6a8c9cf2f168145f617a828b129a45dc52b87e7050a4c5c16b877d035200bc2078c78a2ef0a14a5b51578f9e13d4b2a81a91f29253646482f51ac63f3488f968b129a23242d782f5050a358c7e6911f1116571a8a9c289262144f62718afca1f718346528bfd1f2542eea0d800b169529c6208929900f629c283dcca715b941e656e96a315c93c467888b40a0cb184c425505f961a2c543968b109e072bdc1ea8b2a9d3f136ca514a718efa4ad2145c28b05ea442a145c6830fce0a2c00a8c5910f629c460e8e9f21f615ba74fcc5910f60a2c3ca8f029697138c74f4a7198b20a2c341901115420fa427880610d6629c405787f50a5e013c14282be85170a2c62c49138cae33b2145c6830fce591c808887b14de0a2c50c80610d660fb43f3965e851721ec43a86830fce591c537828b0faa13dc7e6886f1e7a482c69e891325d6417c44d87612496312420f836f1696) (ReplayFast.packedGroup 6 0x1ec1c45343a23e58c42fb533d883e2d2c5638ac5025e1f84321828d133a266c49e8c0122d14cbe5fe8e2892bf1904065849b12bd4c962728dc0a63f2b146e08b0aa62f178c05a40ab815601c2903c89f240e01c2988c7e92c314bfe885828523b24bf63418ce30d6a124c8e148e589ea2392971c2012a9d0dde3b7837717b14b662da90bd1d61427e43987cb213d49a627984f100e21f3c3a6c3ef24d105ce0b9874d27d910d620583e108694b36a468b3ca57f1544a955003a806154495f84f309e201c42a7817d20062bd295fc551280614f496e952aa57b1ad4359818507e2018294dc0af0bda14aa947c23503114a1624a963c9e4b1f4c792525d8d1612248bc925ca4bf182457e522b965a2c643048b0c9b0b466c2dd8d8489ef13dc27a807080eb3d0442040738d0648aa038c07100ea01cc006525d8e221b3a925c5750a6148de3b9868b0e861eac905c4830e4147fe06a85aaa39b1fbc0d18680a3932c142dd8b12a1c71dfc3be800c8ccb199c33284dd0ae51a0634590e2828f1eec23d8311061e03d40a38f57000a221c68b88a703c61a02889c54f0a8a2ba2854c68b1b01429659e8de9167d42062b39030a0b7279c60089e9127a47fa82ac4e51c59139e44184e7074a143275ec385070e42040064e3f924a27e2702c6fd0b0d36c63f191c89b0748ecab84d619082093c4224c6d8a92190a53cc00d0c42360a2f8cf73187217c41af883093b7154447649d3905a1acc4dec4911955264613b87b093170e1c0064983906217c47494951a176235c48888a3852e0cd415288a32c1251d2497d0a5155d228e5cb8afe8a37347c28d925e909332e428548479caa35c241cc5270a56124c3694507850e0d6c283462f90921ecc4234507a4ba476a217c28706b620bc418830918721d74085939902fa52620eacf95077a1b52077c12f0ac21922046c6091e8501561b0882e801b226c82d8011011a0034a7b86e92b4a1fbc008808d0d063812028c73506a23af2018c5cd0e66393a00dd4e10a1100662b3911280230034a7b889b0dc6416a007c80f215100360078011001a00c4028805525720064ad2928f011a10bc07781d500aa4ae4008800f001a006c44d905b249623b44f9889913d232048cb829700162a240d787dd09d231b44c595e510265322217c055257206bc28341d580aa4ae40d7889b20b60b8c283401981de015495c800b151206bc44d905b24960044007800d003235844c8850713e622644f48c81182220143ee8983125e0b8c00d91970f120d2c5b090ab0b7e0a9482388a7005b05948a2893e8033003c008800d085e006402a92b90d2e00b4028886b24da339491b862f1a3e08bc0ea462f80aa4ae4008800f001a10bc00c886b24da415444d905b05c6339419980ef249649345c68e7f189a363c087862f2a8623b44a889f28c5f226c82d869713a6159c37389bc885f015495c889b20b606bc008800f001a31b43f6898b14f210ba077c055257206bc07785078fda10ba077c0552572003c008800d01de31b44c540ef80aa4ae4008800f001a006c44d905b0a0e276c1b78051066a1fb416d80ef229a0062283c0552572002c54484e9035e226c82d87dd24960044007800d00a220144c889e918223204283898b1b661fb4618842f2bca006c10f893f253621fc046450780aa31b495c4055835e226c82d87dd24960044007800d130624bc0288507239a27a44f389f31822320449e8c01049a22643178d6110020154451836f06e60dd44c5828d05a20b6c16e82f30fde41540468d0f06963be486c847f11022d7447f8941130e298c023883894c7263c23f8d2f0ba2087c699498789d2184c7a7853b07561132451c011001e003449789831136416c8e68c750c5e35846a487dd1002279c60088450c0620dc4c383891146298a6a4c7dd05c641c2451c0551146141caa181af20aa10bca8687cb2941261e3178d61239a31d444d905b0fba0044007800d130624bc02882d105ba0bcc838905480ab47344f38c01130e2a0402a808c930f18bc6b08801239a27cc44c89e7180227a460881af0022003c0068983125e01441b7837306ea262c14682d105b60b7417987ef20aa02341a58ef921b21ccc39a88811a5e23fc41cc12b1ad118be8e689e71802141caa18011001e003431789870ec220e2317c3730c5d261e2839543239a27cc44c89e71802226c82d8055011a2a044518741203a4154171898714c729d4544498790f2176c41987a9066636c241cc89b20b61f74008800f001a2334317d143131501568e689e71802226c82d87dd001e0044006803100a2015445185fb0ec23932283c89b20b6492c4c88a631012228c006800f0022202c4c385071072279c600889b20b61f7441b860d281e18bc4f9889913e238243b0863324960a343a08e3f1a920b74097839f22aa191a71fc7c90f96482c315928494c7279c600889b20b61f7441b860d281e141c31789f11c120934319924b0022003c006898300a22114146836f06ea0b6ca0387ef0c5602348f990d9025e228c44090830c8e3b544b384cd250a48e4544474d844a0752317cd610c1a200444d905b13ce30044f48c110ec218cc41b87dd0022003c0068983125e0144a078845051a0dbc16d862f0f9241543158d0f114a298ca8845079136416c3ee924b0c1a141c6b088011c7e)) (q (ReplayFast.packedGroup 6 0x17bc6514799922a05ac6cf8ca68caf0b7450988990cae1e6465396670dd6128c55847999632128c56e4657958e2e8c55f409b813601c2105d0e3199a00320accbc305fe2f32088c0e50eb221d4088879902b21f94430825723be09e20acc87523be0564072875902221e64626811502161f9c13c86570f9e1f44346820a8cb3406c564411190ea1fa43fc82f702210f7e430812510bd04463f4865910ea1fe40e680e50e821d6463e811107be1c24549800d0c561e0c5d44a938eb2347c41b90bb0e824c3c16e8c4d02162e5402785af0e562ed41c385ef179a218430187611526315c4a8cac915ba1f8c4a84c578bde59ac5ffc7e312a21b7c553495184fa2542549d30f14822a4c5878b2f15be510c63889108e133ba45df43df822205663f480e50e82073432c87591a3e2e5463e804f0b5e3cf4511815915964cf4755415982b23cf41ef86df156236a455643df960236a458d4159a4563f1457f411187be1ee43e280e50e821d645ca804f189a042c3f488750ff205642f78659039a1fdc08a81111a3e31f43ab856f13a63cf43148cab18ae15bc29e836f05961c243b08797109628344638bff0a7532ae573827d15a50f7e07287410eb2013c626810b0fd221d43fc81590cb21fdc08a81111a3e2e540e68c7d0b5e1d5c2b783df13a721343bd8e2719ae0034092886087bf15bc5a585ef05ba3cf43148b6f07be274c62bccab085a315c3d74cab9e46315c3678c790f9e082e04d820a98af049c87149d38a7a0dbc16587090ec21e5c4e98bff87f246a48fd86d487bf0f7c3f08b2287bf3e143f083df15a5274e4e98e6115cd274e4e98faa96df3e04a7c47098e121eba0acc28d06560df419791810596438c0ac86d093a71eec5ff465990ea315a2f7d27315c2204c588443385f20afa072c7e901ca21d4416882f022e1fe43fb843300c208bc3d886592cae15ac2168cc903621b5416487d51b2e5952072c875105a20bc08b87c90f9e1fdc21980611e0a495c11787b10f523b9c32c96570ad62dbc2168cc903623eec871877f2d4a4224072443390ea045c02f85ef0be61234a519343115e0d920e6c8750ea210cc4e987c90ff220b44178117045e0184248848d0d760734a5149d38ea221d44e949bd937a20b2219c75110ea1ec4655875110ea1ec43e487f7105a20bc32c9641022e595c03084331e1532ae67c8caa9b97098c12a87a89b4f372c6d386b4820f0a1c1ad91a5065e02440838506a5f72014608893d103a162419980c706594b2e55b872d15654a663f782d49dd700248e58eeaa3db1a2c8f642c7862e0b1c2c642d985b218340058ad2a3670fe48d95167a2ce1622941c0170d1259728d9c76114bd46be092862a999320b4664882e9b4f369c7fcc22d04f10fee7fc836106c630e41fd4ff990da3fe21fdcd1907f5468e8d98834a21f02cc8d24ff9905e20c43ae8d18815302a40384fcb8eba2d0a793c42725f50bfe31082fe9a534b6c3154c9b89f23c324e8c4c30c551f363f4858385ea443a257c609192510c63e487cd1a7910ae3f288710fed0bfe311800c858f2434491420788224a6464d41738fde068c8d78ff905b646bc7fc92a907260bdc59f82dd165a2b4c8e68b3b0ce2068c3f7836f1a521b54368841714fa59343b08e8923460484573935104fa0cd405882c713a20bfc69d82a7172e057404e8b091f96026c0ad820702e600e4218842b25950bfe1fc8b3b0ce22a8c5288917122227246048311061e079c0f181e505fe3c9c58b42ff85fe13b42c18585095e4b9c23c870493a30cd413e836f0fba23ec46b892112220c3c69d82a703ba057404e815b1f950b1e19a827d0fba138447d88d7124224441878d3b172e07740ae8b0902b62742058c27d0fba0b7405882c69a530dbc8d78ff925520e4c17b8b3f0fba0b745968ad3239a2cec33881a30f9e1a3c9c092452722438c006827506f62b9c2a8833525062c8c26e8ced0f5621e43958d2916814e4659d8fcb06fa0484092809d15ce394c13e8335162e0a9c48884e92a954e068d78ff907260bdc59f91bd965a1b9c57c51af8fde068c34686d508162be459691af03461fbc34686d10daa102c8ef82f70f3a00e467d51af8dce2cfa7cac28d1e5f3a2416d4d2d802e1a3c7ca451f85c258c48ef927705ee2d0443d8af900722c8c1a5812f0a3e2cb469686dd166934b68e68cfb167609a435291af0741147e8ef887b164604bcb188b4106961fa417b87fd0a7a49dc01c81d915f20b8469690e503b6075c59a82690f4209dc0cd83a10d761ad449a851f07e20fa434288c700c201c491c8b1701b24bc2696cb23025e2d041a5927715f206040bb89d11e5e172c2e48d2c9e5f057459187e900562b9c1468c89167645bc4ff8a03122a38243218f3d24764e42696c9d1164604bc5a0834b154629442d78f2f2722246464089151c1224cc4ff8c151de60e841b782411a5a2b9c546888112fe34ba696c7e9051a34b48de8c8925b64e029c8c15d09de2fbc1568ae7013a4d5c9c7c6af0a5d4e2e51f84bd0e45029e05380c4a713105c36a8f9526ba56d29b9c0170026587435a536d8eee1de40065369a39600241568349203d4d9e3728b34a6c7047416d5361a17a20629aac287065d4d4e36d8b3ca6971b6c59a53498f9e4d1e39184bd0e4d4d161a58d32a31f0dec8c7438980f2) (q (ReplayFast.packedGroup 6 0x45c44f48c110b9a450423e8e4ea7b72fd40188d2f29c645cc5ec53d9825e320a9a8c00b26a135be4368a791ade4f5e17f8862a79b034404d53cb83523f9e07387d480fb01f428549878fc2261a749c01f1d25399e1758e669f8f3f1c7f34dfd900e37f29ddc83727f149ce40a9272973b02845ce505b9012416a710c4fb1c413c2640a8f08a72f02b416d538381ce4e5a87dc53f21f5360e2778d82a6ef13ec20f53458fc64dda629c7dd18a521d600b887486ef20341bb4eed85c24d123b2c6770ec9215e29f8eec8f0b1e1442b41f384b207ca044c08916894cc606e93fca65b13dc9c1474f85124cb2279c4f30e9d42a63b990a884cf17ac1334a4b8fc2292a963c00b26612d3e3c28b4e89e7580c27b4291a58e02b2073c4f1052102b614780e680e302b403840d781ae01c2068c0d100e1037606e807081c7038c0384093812601c204cc09900e1025604a8070852313cc0384091812201c2073c29100e1005600a80e68027004c07353b9955e16ec55641a780f601dc31581a6a7532c543028b20a73327fc72a91b49fb33f644ff539797c60edc7c7539182520e829c0c12f16414d0e148966300e14cf6069945c94f335bc1c38a78a65b05f40ad478d90e21f947c688610f1a0bfa537ca6f1c0201c297bc2f521d14ade97b8b00a4e736cca0f525fa3f22c8a84cc7ef2132425403846578cae2b5206cc0d900e1275e4eb8eb715c949565e1943113f5494e3f786d098a7138c2a18c5322e148ae006918f851a463a8fdd45d256e2f7a8f2c45f275d460627185430721458e1a589e91902220453151418a86138c65fccbf22e13f7e41a86bb06663f7a872c00d0f0e022a283c1151a3e178405682270a0d42263e285550a15408e84191e4a0371f243e882d702ae4762130c54904c103e607c810118d91d3e27885f31a3e1d3c9ee81f72692118a749c5890b0e03c41d38b7697333a4c1ae8b991a3e20b2749c8310bea3a4a022c0450549403e838834b1dc13ffe092964c9f8b057487246d389de48ec293852b25e20fac3694f9196363c8e8078b229dd304b43234eaba2ee0a861508e61999a15ac01c8c338fce30ca723d0e30bf5063617b818c9b232b4c7888b6099b3206440e948b1e22379499f418da1ca063467d42a199b202d43f382a1007230ce17b81a321ca33ec696818d845a0632150c0e519b2364405a800b0542315c6198e318ada4662619d5d32c5a3c244ff89f918024f4c3388c331802395427187e111f654ec8fb8e2b8c1a54d26c8c00b054236442b6949499b34aa405a4cd78ada00e2666c2f71c6133260d185fa9947044c11982bb06c9315e62b800b01ca4cca63ecacd10122b4a62bc0e512a33c544a88b388ebb495468f875d2281313e8118b3b101e2c5a621cdc71857391c68749bf9f2226fa5ffc7d3296d2e7680c85bd173a230a5e1c2e105d62a9a5b7c5bb0055274e534943292a3203c58a492d81a60cc2451c2f923ad21d6344892c8f3318247544709888e494a32bc56115b519463f18b24894709f447e40dfa65a037a23dc7410e45073692f8afa836f2aac68b8ab4828f3f3c5ae4111946e321425140e5839a21d40728741022244bc9328831066658c43f487f90fee0b7429e8657028e46b40db883726a22dbc19387e1106e094455f932315ae38ac53d8a2915b6183405182ad12222464600824d11ae0e446178d611f2609fc2738b5c864f1ed419341fd80f201dc3c941b7ac6221d408892650fd21fe40728c4d10621fdc0a391ad0cae14f416e8333225e03b43ac8741039a06dc005884d0bde09e44e9930f03fa254459241fda61e17bc0fe8c5715bd07f698781fd17fe2b2a0fec27d1146246461781fd155e2ac49688aac83fb09f436f816b16362c3c6158b00836f4d445288aa315a62cb45918b3b15ce32ac55e8b0919b22e5c0b586711c263f64051812f08f616c44888919079e24840fe8c7b03ce03140db8148828f195c43a87e90fee58c40a381cd10ea15bc2898159989e0564426898a864f1964338819915c1051e5e188750fd21fe416e811110620ccc932963101ca1d040e686572ada20dc3fb853d225e51f41938b4b0ca228f45478ac915fe2b7486b8aef1f0209f445191151ffa24441e48c09049a051caa5465196960b74338879915822ba456a87e12c1209f462143278cae21d43f487f70ade58c408880e5225e1d040e693f7016a1c24193865104ae33b25e1c65710ea1fa43fc82dd2c620444418833324ca44bc0e6942d27921e663cc86eb12272aa413e8aa68f331bac5569163154d1c2643a87e90cae58c40728c4d022220c4084912f0eae1d040e693f70c3e02d419386510c36508c48985ab0d1a119232bc8750fd21fdc29e87f905ba58c40728c4d022220c41999265225e03b43a081cd2a8e15ac2b48709106e195c79e93c915264f04a1687e106e62afc53d8a2915522b6c3cc8935133e283452589fd1f4a45cc7ff4a9386e62b62384d63110ea04443f487f901ca20c43fb85690ad60b746c787590e821cac0e68a930e122cb2549ca9317862af4384c84d04f21c246b1877b19b92f0e9328bc318431bac5604bc3a25e329c0b588310666367c6108bc2952719b49878671167621343bd8a931c4d2f0e36f816b0d521bac1e38af915e214bc426877b1c4e1f3c549c4951ac5195e41b8f3d0cae) (ReplayFast.packedGroup 6 0x2b5c244889300720a844648abf22da25e448d83271f8a41ea193c8930542232455f848901de2b5c8b68e5513fe25e448d80e528022b94a188eed1042057491042a181de15ba0a3cadb01ca500457280ef15ae122444991532ca62afa077c489112628a453d8b5b157e0b841938aa901ca2b94a18875f15b604bc42c89ff140628144628e091132355413680ef0a7a15ac324864315aa132c7e7849e81df0c9c5548b5b157e0b84449875f15b6039457294310912216450288991aaa09b45018e0913fe23140978037054228a453d8e5d15ce1e4456a865701de1ab426581468f2338dc1f7903f0f3e10fa193c0e511262d6c55f848915ca0c9c56d812f10b2280c7048ccd0a7a190c30686050f212d8e934917a864f2d8c44942a191260c9c1508b638ad23332150cb5b01ca2b941938abf0912224c56d885924ee2b941508adc864f35fc5b18ad909de002c5ad9365006e2b7455f82e11126246c0728ae528620ab404e90b3194e15ac9f68ff1078e0f841938d838d1642625b1cb5b26ca2aa455f8add05c2224c6bf891b11320394572940116c650c48c389f9054a285c3e28d8327da329a6c1c92516b62afc170848911261af45148a7b10f621bc6aa8adb15ce09b413786090b0e1c247944d7f940a03945b1cb5b157e1224572913510b22b9c56d85691cb92d6e8a9889289134b5c56b848911261d7e2b491988c5b18b40384489a5ae2b5c4498adb01ca2b942da8ad900162b9c4a685af0fc21d7c244489f81b2026a193cae115ca50c45738add064e41e49b2872d16b51d7e56d80e515ca16d456c800b15ce4b5c56b84ef1126253455f85af0cda1a0c3458add1d562b8439693651df24d444ff856b135a149c1e386a8891313bc07287e70faa227c056875f00b6360c2448441076a0eec359916b0a4e2d8c367809d0a7a15ac3b08d7e8ebf50f41da897322d512263f384ef0faa02b4b438d83076a0eec2448b631f1e1d7a6c1c4ef0dde360c2d283b325094fb62b58e36913f426444f8461092a4fe29f4c14b030d4b5e27d92d70c660394a0f5377852252da96bcadb11922b6c9bb8d6f25ae039457252d7957e0b8401c8ad50a82138c44987e7145229ec2dd85cf0b9a2b640058ae70fc2455c96b89ff141a41c477c93e929c622ac697861707222734420896f22e60ea41ea873aa7d3002c5738ef90e560834a74805115ba2b8434192ad21314b5e55f8893122a4b5c7e2cfc51dd94dde7188892a5af2afc72a891507523bb41e3815d19c64d92449c893016a2b6456b80e515ca16ec96b93e909ca4ddc56d85571b824fb455f5377993e4b5e44980b515b22b5c0728ae5280216ec96b8adb10f63164a1d8abea5af224c05a8ad915ae039457285bb28022b5456f8553281231644378ae70fbe182496b896f184a3954600899d13fe21149bb8642a8132b544498ad70aa618cc05a8ad901ca2b94a008abf2733028c6215377871a467a751c56917e1224e7518aa911262b543728ade91273a8c449856b180a0fbc01b8ddf887e10ec259879f1aa232d2602cddf18093a8e4498adf181a0bdc93b91df0ad22b5401c8adb08023f84573860d26ee1f4405683e90d661cfc5708ea9141a26d43d08ea313c54dde2b48adb15ce183456f8ad508021fa44498c6515c21cfc34286b30a2a1f52632cea9141a26d463289e2a187475caf9910b1be31a1c0384d458b6a25ae3028df12471224e56f889315ba25ac2b5962e92d71fa44b590c315bd25ae6ad8aa891272b5c05a8ad909ca25ac5738d4511262b6c2d88609025e37043218abf133e395496b48939a8a02d44b58adf15b22b5c56e962f0ada039443d8ae5112616eca1a9399157d35162a28ad692d71f94b448d450fca25ac56d8871235925ae0728add05ea2b9431980b515b22b5c2dd940115be274c9bb896aa80f48e456a42a195aa1b9c57186330d2e0a8456c8657280d0a868e682a0a80f280c7049408a6a32b6c56a854715ca1a0c56e868b15c21cb42f79351280e2afc5b089ff140631d47048efb15c63aac56c94098c0a16d4643540795aa1a0c56e91770dce2b8a9a8c68320f521b643681589adf50046b785efa6a217baa00cae513ae002c5344d6fa80235bc573540190f21d047a085db105935be3f68d6ea7fb068c3f7829105b51e463c88ae6895b12b41218880a7f31bbc31553f7850a0b0a9f6c4fb22a602d49f68ad8a5af13ec2728a2914f60394572915327da2b545ba9595100a16c4272897d118e304449e8e8d103a20642c4822125ad4fb631984e501ca2b9420c8adb0b6a20145148a7b22a62b7c9f6896f184a3954492899d13fe3a342c38641103a2064239849b04423c6a9f6c0e515ca139456d85b50a12106440293ed27ee27e450189251c12161c32094e1074e126c75cc3db1d7213329fbcae509ca2b6c2da8509233610644028a2914f6207440c822101fa11f4026894b07b6000ca278e651d254fb60728ae509ca2b6c2da84fb100a28a453d8f6912d62fd48908d2f18e64fb449e899d289d4fb627288051cd3032c2c4496b95ae16ec27289ff13f2280c72a88c7124a38248cd8509078e0f541eb8ad527d216242c380f11cd22b6c32080cb093613344b588d09cd339a41fc87e30a754fa63028adb0ada39743098ae6a4a349440be80e682b31fb40ac53e58b9e4f860508d10a7bb))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc81091349cb7454c84c83f7102a34a478887e1261a02c420c87ef07f2103c25f84b914e221ec8e3928504a2151c4f680ef20be455c2d68e1d01c50fde6948cd9016210643958ca919921f443468e8b082252dc1fb4d2999b202c43f7872b102a002c82f8d29070e0e140068a6d2d2a153472d8cc905de0fe425f88ed10be279c439824d25de471a72dc6ed259534a63958a6d1a52180c40a800b20be5a5461a8873238e16d46234d2999b21fbc4334cd99d7e34a48a99099102a1dec78887e1261a1dfc8718761016210643f791c7250a194472d80ef14160a341be8c1119b216d482f915701c238744d34ebf9a52454c84c88150ef63c443f08761016221ec3af834b2c6e105a694c8150ef63c44871877f0ec202c4b4a854d0dce3afa20bd1af2596106440a86eb1f0241ec88f905f21ae16ec6f443f7902a5a54177877d00f61f7478880b10fde153447689e718020fdc65484170d9e4b2c0d4840f20f202b496f43f781622054b4a854d05de23b44f9889913ce3004134807b0fba1f44347868d07ee4b2c96f907887ef1f440d187ef25520b6c84c836f230502c63f7872b102a46640588fc507ee01ec3be8d7f19aa10342698d9918f21eac694969523de21cc91292f4a77731d44ed52f5902a3c443ee87d11f8a4b2c96f907913b54b7e13c822f044a5784197836f01c629d482f51ef902a5a547e291c70a9223b44f48c1123de3c44005905f04f216d4112822f11963c7a8f7c815106e21f2694c3f70efa4664269840d0e5635fc058881522a647bc4379099238e3c4401b8949087a15ac8d743f7a33202c43f7881507ee102c63c87610ef63c44694915323de471c9428e5b141628446088e092776152c09791af0c8e15ac2638434a3df00dc9494ef18a9230fc72d4d29902a102c3f78c790ef63c44b4a87e1261a1dfc3b0868d2c7a02c47e28ffd13b600dc82f89e71802396c42091c70c0600a46e6949323dd0fde8cc83f71a52438c778800c9a5302c401b8815259634a484c92df25ea5a549fc8019235e1ba47c08adca7f31f748e391ef1df54bd694980ef0ca2471a96fcd9725930df49984ffd93b6306c5254d299b2e20540588fc522a65a543ee8d2913b6279c6008ffd266247be4f48c11102a02c47e292cb1e3e205c83c8f1100161dec82f82a325be471a83cc9e918223c7c23f88170bde27cc44c89e71802205483c8f4306e6185c855839904da4b5a7fec36f06fa0e1c16585ef1e2247bc2fd4d29902a454cb4a8d97015a02c47e287ef05aa0dbc092838702423c44913905f09ee394a677c37d1c8d0fde1fc9199102a02c47e292cb07ee471c2a58cef2d2a276c4f389f118ea30041268e0925de417c0058f11250a1ba47fe4cefa38e152c40a8c5722a6426432880ef19de49bc78887e1250a27b482f84ef1c3a038c6948e5293db13a42da89ed0a7533be62b92c9235d0fde0588037015a1cac40a84dd19de4fe4b4a8ccb0ada21ec3af800d087e047c97a83f6a7f3180c26e83f9102a02c47e287ef0e561f742a893f90f4e21cc4ed8f11261a279c600824d108a14ec1b784e905b6417c0d5861f001933be26e80b1006e0fe405688151f8a1fbc3958cef2d2a4fe43d387ab10e609a44ed8f1113e62264a0491af0ace502c1b789e105aa0b6c17d81ab00e250a413c540ba44e0e7c82f81290bae198aa04c9db13e622642a884e318a64f9430b93dd25ae0dd41cf8399016e205c68853f9902a02c47e287ef0ec21dec3668f11261a0b6c1b794c713b533be26e856d10f61d7c21f8cef0cc102c6058877b261a2054788876126ca0bdcb4a82dd13b6279c6008bd924d70dbc9fe40b1902a1cac935936505e642641a582f72d2a0b7414881a30fde32a4336868d13b60b6c4f48ebd06fa304498680b120f149ae9b282f70346491400690e304ea1eac3d484dd10fa18ac935536585220e4a75fcdf70fc220044f38c0117b221041b790d727920a3475f50c1ab52554a674c7a91dce1e4a328c81519d23f1496582970c664d9400590c10ca2417a9bbcb250e5a2cba9b2c8151e2233a414b8633290533a640a8fe11e2218cc94287e11ede20542da905f1d560bf42f78f5b285519468e385b521320d0413e82fd09d24c3c84c85ef008a33a40b58650a1831cac53680e521814d4634192cb0fce4d4443d88c90ebe46b484c91af23321bac7c053518e561a0c072915314da4306a418f1094db21bcb46877b14ba30d43d38387096a29b283bc6f90b0d40e612880ee9a0f1834683800b1e213ff63ee8b270e661cd44018a8f147a2054746804d1a5e25b47fe84cd093a12849778a569ffb2a3c59388150c8216d482f800b1e2245cc72d4f81a59620547e284e30a8a2c9c399873510062a3c51e8cb3068209f482f90391ffa002c48889150b9e3c447c08b81072241dc86051c7a38e2c6296bd28d164e1ce4a82528d8e6a1cb4a6a52858c1a4c0c8e3c72d163946be581872d15fd4666579872d15dd3f167e282eb25954266a248ac89f8b0bac55d4f3385fe21926bfc4d30f4d35564ff89f918ea300447688451626182458f4d538f923cca653c6410c8611e46a94b5b86ea2f62449c8792519216660d8a7489130d2c8cf432789ca471a150d4b726ee0a3c14280390319051e25d91ae81df03bc4499199028d03be077856d028d03be0728ae501de) (ReplayFast.packedGroup 6 0x3e4c9d0897ca24715ac96e83ef01ce052c67150db8d06314286bc071057d3ea63e8868f0d1a01c47d44f5b9eb60232860c68d0d1e01c284cc3f91465392e3f4828d1b7613bc3f49357212a481c071918f0b56405c00693851c95424604e833319b141ee3b98722a0f302a404d4faf8d2e3cb436d91cd16692ef65de94a70b4e16ac7bec4bb00192ef60708bbc9e930d447a4910289030b7c13683750ed6120279bc88122e6436a78dc44911053b162a78e289d7f41f48264e85a2fa447a6f8c9991fba1eaa683cf8f0d6e1acc0a587950da133661428fae98833104661cd1f06c2330a620d251188230e405783630a5e1ac49fb4c419a0e33646208d778d1237c2683d2510a5e33661f894f29987347c0c28cc327ed332e1f486b89987347c0c285f5187214946614c338eba0a1c6198d1f0bc220940c291a30586330e35c95331be130ce1439251214e30e43ad80af224e4e1c9c787d49857181405b8c6c97b70bfc742800c96f717044534a55813235da471c54f1a2d1e3642f8b7b05fd10ae3c6842a91b32f6c52a8f25012a4a7c8ea4871a6ba338a3c6c78d070a0e1c00682ff10e21f94848478d91b21e323ffd0851e651e36077878d0ad214f443887e5001603943ff8b3916222c0c3fc82dd1966316456647ff985603bc2b4800b0ffe2c3c4718c491595238e072827d11c530ae4388c3491c72ccc3138b008fff039407788370ad242ec2b6800b0fc619dc3ff88e305ba0bd4615827d2a960cd448882a719861b946198af69987028c57d4c338c4e2ba2615c6e51581238e4388f7c8fff0394077856d007220dc2b490bb10e2002c4718c2b03b21ffa615c0e515762ab49dc8c2b2a965522615cc49154d238e17a82f7154e2aec4898aaf0c4e2ab246cc87128d61ffe17f8f8c8cd3077419746518d164d5c0738a2f2b86181e9d789e083a3454c61940b18ca2466440a86072d2a07440588f1124de15148d740b1906e074429e865123322054303969501621cac33491af0aae471c43d84dd19961ffc3d392790f2613049494669902a181cb4a81d10cd221ec2a591c683a32054303969503a246bc334887b238e04bc328919924de3c44762907924ee4b2c46c84c719261b7c59348d9902a181cb4a8651233207448d7926f0cd221ec8e38f1124ee15ac65e8ec50fbe42641a58037259641e40978c5701621cac21e91e107f213044f687ab20be09a427789fd18f255e449c4669902a181cb4a8651233215ac64e41d1902a19a47888ec50fbe181cb4a80b109f602d482f84e50b76315c987861303a221ec8e39399025e4264321899d05ea37ba0e8c8150c0e5a5405884fb016a417c328919918ae1cac0e893991d7d074626e856d0f621ffc0e88f368cd320543039695016213ec05a905f0b76315c33480a3185519a640a86072d2a21bc75f460781623d5446c91c70ac623648e3881511c63c44005905f0b6a19a43288cc319b20bbc0978c4711da181c4f889f325ae382444c80630c9225fc78d48d98ca2466440a88e31e22002c82f895101624c3c39584dd10e639b44c887a705fe1e047e2800d235e16ec272855d0f124264177882b1a22453c4f4809d04f6304440e8f1f06660e0c19488d9058519a640a88e31e22002c82f89510ca24664058872b069e170440e89ff140a31d444c8f5505de23b429e8d0709ba21cc7368f8105fe09a49c886689a0f20544718f11001625441a7905f0b8220744ff8c7505de23b476286db168d238e76288011a0e279c6008b5b13de26dc4f489c50fba02c49878cc319b21b6c5938a8f26361cd475488cd11c634bc96b90e711e21294a6e89e291c719448cc8cd919863b1436d8b270e6a2a3c4008d0713ce30045ad89e918223aa4a7391c709ba180c40a834f17ea20748d785af0b82159c331905f0236238a683c5511bed2d6e3b78b5a8ca3106405888150ca24304b4a4a57a3d22072328cec5102a153c68391c70ca2417c0978d448ca3205468391c714ae194484c82f5050a1fa4762840100163c44632969a94af18343028a569a0f1064058887b23be3372328d07b0ca2572c8e346519d8a1b74593907b05ee1fa420088150c66194486b8d0701de3c441468c64a1af3b1420087e318ae2054005905f0c0a3a2a83dc4190162337283cc81510de21ec9428f10a043048c6c540f98c0a16d44f489f11822382440e8221127a1f742a484e901f254dc49f85891a5e0c0496a4fc5a422448a7c0c4dd0f613b362e08ecc9d8b02c49bb4ebf98b2426272dc8731a5339bc17f885e92770d3c3ee8ef70e06284c07d893a882f03ec07f8ce08163205405883f72596105c376969499b31cdc3998b2698f312fc25c85a494671f847624417902a0fdc7e292cb1a523c443f0930d19b202c4395915321320d2c51980ef06e6094413e887b0ebe1ea48d7826909c6460c93e8417126a05ac47d86f7164d28ce5198cd90fde02c420c83f71cb61a3463c83bd27653a2e2a389ec9cb71fbc2088d990d9e17ec9a881ab01de4b240064a33a2a642641fb8d29261a20547888cd901621fbc39584991cb636643678c790cda1f449a880ef1d16417c75f91c710f628ca75fc61309d21f842a385b513da44d41fe89ff13f2280c47d8c011c1209fc6b0953700022d7a745c07b22a6426440a8d291e224c3488f80e30ebe405c4d391c70b5e)) (q (ReplayFast.packedGroup 6 0x1ae211cc3e112e614b2113c00b044e08e416491df181a196c005859105922e542c98ad2972b0bdc14590c30169164e16482970a3e52522c8c00b05920bdc88f90c3058b147c56942838d061fbc6548b5503463cba11cc59104724e8c0c087550d760f1c00585d716122cfc16285af228108e62c8822700162cfc16285af1646342c11c923b0506060434186bb166a0fbc3708af88473002c5a08b090aaa3fa44f48c1104723b4ca1c81830666503211ccc11184a002c5848b41051a164c40e83330471164e0058b410f7a4c3428486851aad1646113800b167e2d0416285af157a2e545918d0b1d3a27a46128fed0f7a3adc986828d0d0a56c47cf92b906fa0384a29945d0c0616442c99685258e2c249858d1118a60f1c04e83f9078a026a7f6c00b058a089c5a08b3f157a2e545918d0b1d3a27a460885af103a0ccc7f68ff7051a08e611c95b11f3e4ae41be91fe9fef2d044488ae69fdb002c5ca8b3f157a342c772c6e30dda40a274ec8ed1fd2157c37190291611342e113800b16462cfc5a082c50b5e28647fb85e313fe342c5844b958bba286400585d7157a089c5a08b951d3a002c59f87dd26d53a760058e9d167d2e560058b3f172a2b4c74ecfed19412e560058b3f172a32863718b34972b002c2eb8b09167e089c5a085af172a4ccc2a18788972b17749d18ee5004e55bc006859306fa514a113cca1172a54cc2f385db00163a7484481850302089c11987d10d0e039459f958b247f038c19752258dc62af2844cb951942543a141d23b0bc60a0a7fbc00b1fed3fb634193a30bba3fb27fbc72b0e7e4ccc40c4f11851a0cba74ecca118721aea705c2e9167d0b1600582c519f30b84569443185922af41738b3e858b0b740058431058a060c1648abd05e22cfa162d2ed2a2a0b12218c2dd00160bbc59f82c908621fe4611865b0a4200bc0d84ca189220f1c2d7800b0bb617845918b0919f21f4434186af03622cfc2aa8ca128224502650cf05057a0b0c16e809d194223b267ccb950016178458483c70b5e3fdc7e582c9157a2b4c59f82e722812d9627b932d1e1e16aa11cc00b266618cc11c8ad3168247e460888190e563c4467c868916c933e688f800b10fa13dc67c868701c62ef4705949899f3314480894a319f23a7211cc00b1682447c59f8b090aaa3bec4f491bb00162d0488f8b3f23f22c246128c11103a08e414e90888473002c88f8b3f16122d0459d91f91822206439a8a510aee46742aa87dd21763094284893f08fa08e28ffced928a546ee6128c1117721ef4af551938cea45f614088d69fb348148c9881d16813dae27b8117022647fc230809a804b009496d89ca9da748945734ddf802e1a4c8ea4dc58466044c0304953815a254a6c8d205223e275a5c3cb87222d339e3098f6e9447151458349d989ae0fb421f4957879601ec51f481f8d664e2c3934791a9060b22289d48301dd109634289eb0e8e59643598a3f07da0f8c03d83cb23a90b2621285130f222b4c164856b07de48fc40f91bb143210fc35d84d91ff50b2616485130f222b4c14580e51646497c05a8cbd0a7a04bc79e90911b891e460728b410a261094164834b0f22497c8be8fd88f2348fc1f78c050ad649e43c88dde8a272af459685131ed5242e1468ff1087e41f4269904d231e23be1be800c8a730fe421d4513957a2cb42898ad302d60b2459182df01ca2d041a585391612497c8be80450f8a26fa29cc51315a603945a0834b157a0b7c2128b2d02d615ac7c493ed0a72315c59d8f111b2219c44ff89ad122a1aa415683c7013a49e47f845398fce1a0429c81a901cd14e621287e71f76102c34582c901ca2d042898ad3157a0b7c596816b1a9603bc0158d832325144e8a98a22884b109456982c916462be42a3812f01ca2d04289828b166a351458b87e905ea02d4277881f14324bfc95e81850d5e35dca544425957a2be401982c91646151c1728425161242ec051812f00fa039492f4425957a339c96580e518ae2be416488ef084a1cac50c80ed16822af417282971646151c5518a51025e0d2c5b08a03140a382444c8c15258627f4120826f1102242c69782510a723e8a477d2cb01ca2d0459d8c57157a0b9457c82c916462a8c52888e911de31146088e09126e04bc1a58b611d9e305496189fd0e661cd44ec4425a59603945a08b3b18ae2af4172829715f200cc1648b231546294496a8a0512ae1b9459a87e70d063de49c48fc9078e06440a5815d084a061c0e0820d1d9e2d841368ed2a5ab246c0728b41157a0b9414b92d50fce1a0c7bc93891f92052c0ae938317de542407752d5957a4d9c57c52cb8a261a1414b8abd15f21cfc60f89f70dca41ec59a52c99be21c8a485c34b12163bca94fd11f0e7e596c7bc517da2fa3ada949cf7f271142460728b411612309460891f711222b4c077911f162e467c848919aa50b027466c52259bda2b4a164cc9f15f22af49b38c9f10f61f9c8a985130d063a6c9c481a905924e0c3ea51c78e5620826c6c7e926ae0a3470080e7040247549a491c691b30bd41428d8d11b1481e34593b2a3df2e3c9714fd99fb2343a8f4c28d1d0947563918727097a118a8e3ceef235f0ca41be91a386f600328ccc07b00ee18c28bed11f240925164a283daa2471f9c89192e88db301ec03b862b0db1455e75e8e96a24f) (q (ReplayFast.packedGroup 6 0x2af452d8b2d068209f45c8815f1f661f74010815d055630444038d2f03d6208439586b50cda563a0f5cb910042320413583fd0b262cfc2808abd1f660aac44688d1115623e414b87dd04a218cc1a0827d08620a9c0af891f100e2d4c2be81ea8a0309ac1fe8593167e0a5c0d7869d0a3e5044280451f8d3a06bc135859317220084155891f1822201c1a0827d05fa2c8c1518a8d103a087c23f888d11a2147a4e6c3c70a611a76640900504d6164c1fe8e0a8a3f554428f45939722304454688070682207423f891f06e652f410f82ab0042317c07a88ab139a164c44688d104fa3dec0664593843e1a7437f873a8a3f2e446088a8d043e201c1a0881d08fe0aac01088ab11f2229c46e888d11a2247c13e81710d4a07aa280c7dd100e09f41558b91004230441a0881d151a11fc2c9893f043e18cc64082a70a022d4c5c88c11151a087c4038341103a11fc01082ab0a3e2dea2bec01f0b9a14042be88a69bd702b404d4b91990209f41a090c91b3d147e6088807068220742e08a8d08fe0aac48f827d0a3e164c49f457da09e24fa135c2e11822002c1fe826b151a2e440588b370e56320413e8bef02ba3f242be4b91805a2de6439833f8eea1e32135cb791822201c1a0881d151a11fc1558c8104fa1f741718d3b127e09ac19f8f49208e04fc453904f21c10c56403867f0e6a0c525bccc11100e0d0440e8a8d08fe00b4319800b07fa0aac48f8c8104fa2de48e482e31a7609ac153833f043e14045a9851f114d2de627d802d0c66002c1fe8b791822201c1a0881d151a11fc1558c8104fa0b8c69d826b067e087c2748b5296f313a4589457da64215f2548ca4916bd15f6598857d16251e363f6878c8fcb1a145c846a38f021e9a2bec4e9234100b6016800b07fa320460888070682205413e8a8d103a1cac2d78fcd14d63ce43ee857d0d460ba45f782a702ba3f2458791a1013a13846f58bba8d473044403800b0afa2c2c76783fd0682207479c802d14d620547e68b1105d21a1451a8c11100e0d0440e8a8d08fe1cac155891f190209f45f78b79043e0fc41f48d2f23aa31cc81a457d80160ff460888070682207479c802d14d60ba41a082fd18220a8c51c8807103a17043ee8a8d08fe1cac155891f190209f45f7815d043e229c28f9053127d0c5648f8a910dfe0c5228fc57d228a04f49ef402d80160ff46408c11005a1a8c5894315a5ce0c52016c00b07fa0aac608880706820bf4546881d21e20a8c23f8f390b8228e445387dd1902201c1a0827d05c634ec823802c87fb147c1fe8c11151a02c448f872b0fc9164e10f92b30b251f963f2842b10de3a8a28fc51f172f2e5c4978c11068237b458b919f161137b65cb8c11102a10ac6f64ea396e21dd4430836f024a52f431581dd09761c9228fc92f0a3d0ff61fe8b97801624bc640834104fa2e5c005851f8a3e0b225cbcb971611301624a8ffe87fb3a8c4978c11068220541fe8b171fb2467c2b48b088a2b0fa428a895287fb10ac3f48ea3055632046088807068209f414b82fd10de3f843fc82dd04d62fbc0ae8c1f1d6e361c5858ab1163a30148028aed09d23aec39588210b7e40bc54884490cfa0ff43f183b1210e2c6a75dcda71f9219b458d87e3127d3ade6408bef02ba307c1a0827d04d60aac60888071f86343c5578b11151a3b3c23f872b205e3f2490187e3161d3a8e4978c0d1cba0b226fec40118c937b67e68dec9a1730942dd916c925f247c608880704fa3be41b991350e5652f462f81dd1da61a5c0588d0b1fda24bc58080b50fbe19bc75b8afa925f0dcc48f8c111df23b4c34b80b1125e09f42778dfd0c0644d42d7872b297a07747f68c8106820a5c17e8f2f1d2a3d0c50988991d7615a47514ebb8ffa14ac16e8eba9e5f180c2778373068209f414b87c90fae1c8c7a1936d1426187c44c8f611e5e14aa7b0c2fd1d4715ac7fb492f84fa304489a8ef90e56247c1b994bd03ba3b4c34b80b11fda16bc62f8c81068224bc75187c90f961c8c3938777147e3cbc297492f8d2e3204403827d052e0bf449794430afa1f7c7b04ea39d46304477c872b123e0dcca5e81dd1da61a5c0588fed106e0a5c17e8e951e7a3d0c509889924ee3fde99486dd2ccd3fb6345907a9da7304489a891f06e6317c07a8ef908fe1cac13e8d23055632041a0881505c209ac5f782a7115605744e6873b0dea02c47e48ed309f6140405a889d256d3b4e6088ef904fa247c1b98d23226a11fc1558c5f01ea3204170826b1156273439d86f501621cac5f7815d1f9252f437f88df027a05c40d7804d132a20dc9848c11226a247c1b98c5f01ea3be423f880704fa066449f86330afa1742155cc1105562a6c7698aa3233a10ac7e18a8a9da7342c54182ab153602140418c81100e0d0413e8373073a24c46008ed31e5f027417082a69da7329453a8a8b21662a1a75bc57d127d3a763388f9c855700fc01d806300ca00f415594d519023044351ca8d05d21a8c5f742ab9a162a0c0328063007e00ec01e8c811822201c1a0827d05fa3a7454384ef151a207439585af055614bc17483ef17de29fc0ae8eb70d690aae04e82ab02ba1ad435d8685288d3ade34186e1191d3a762748c11151a1f74403827d127e19b439582e9190243145f74d0b990257a22c9c69d218d16461f785670a5a14c43e785af238e) (ReplayFast.packedGroup 6 0xd2c689409785d6025c53b818f197653ea0c7c09714ee018c01e8065007600fc0428c8f127238243728a7f193e32f454588150106021c29e82350ad619240058fcc829f1fa417a92fe812f018c01e8065007600fc0428c8f012e1b7ca6a4097829e2a5c1a582df1a2624cc6088935122a2054031803d00ca00ec01f8085191e307c0ae82a50dca1efc53f80971a1d053e1a582df1a2624cc6088935122a2054031803d00ca00ec01f8085191e200c72f928d1a1e025c3728a7e812f16bc64f8fef016a3f32042c06500c600fc01d803d031e5414042827b012e0b9453b814f1536315c0728a9f0696397c6898c07126a0574770414f85ca29dc04b803d00ca00fc031803b031e54140e0814f1da63f2454f872b10060d2c6f6414f85ca29dc04b808504f605740a78a9f069649ec689414f85ca06bc042814f030e08cc0e087d11f1e1ac404b89bd178e21e4551830515150b96142808485570f842934097810a0b941428a76810b021404b8a9b038300f401f806300ca00ec4dd4097831e00f401f806300ca00ec042950501ca2a7c94680e5153e063c62b91531cbe29da042c9c3153603941458a9f14ee070415589c31536070449b815d188a0a2c53b80970d0623a404241c185160b7c53b408585161f9c34181af010a02040e08191271123a65458aa301ca2a7c4748c11125e29ec7428a870b6a44d2622c0e5153e1f9c34180850102020c043883708561decb458e5d233a2a2c36882dd0a7a16d40c88c450c91270e81b80978fde025a182c083010e152430682e78c8e270c4cf409785ce063c49b80970d061b54367876102961dec551803d00ca00fc031803b2a0a20240c88a9b02ba0c143098a8709ee1f5254ecc7515390c163ee808501022104506830505da070204bcc571c62039434f8a5f15162a7c04b8a82988b37740e042e78fde102c49b8683031e06bc1738a9b18ae38c4072828b15162a7c34f8a83012e1b447bf814b0d623c9c6be8186812f171429f84e30d061d843bd809715451a7e9f691230f2a40fa173cc45207e286434183ef081624dc0d782e7154638440a58f8f0152039c29782f18216026a173c2e70a7a159c545860d0d3e0bc464589da85cf4b7427780e7150e05f40a58a7725d20b9c3b08ffc988b063c205840d0d0624dc89b846507f206bc5418c45153e1d4435983c71e4e34d453b82e71d46018411682330f622f1c43c8aa329fa314a751c40d07f2016c0c392f9029638445518c532282180c30985af2bb62a1a69ac751242e40245e38a8705da2a8c3098c52988b1a0c49b91370816057404280811a6a29dc0c2817d00c202a4176917113de279c6228c0103820644205868325d238443b090e315460344525809b09ee2a1a69ac683126e0574042808105ce4a244f789e7188a30040e0819125d238443b08aa31a6a3bda49bcea315361ba4547803d00ca00fc031803b031e54147518a9b126e29dc7728a9f10063f24671872b0dda29fc1f78a83251227a46088b609dcb3a8c54d8ed3807a019401f806300763d1c4dd4ea39d463aee0728a9e9d4724dc53b818f18ae00f4032803f00c600eca828c071cbd0aae04080831c621d7c53f8a830146156c06288c3184a0aac8cd8a7b223e2a1a72fc34b05be37b68d88d12980f0194031803f00761cac7e4928c926f24dc8a98a9a926f00f4032803f00c600ec49b89bb8dd2535249bc937013a1544040808325fa0b746034937926e2a7c161836106c61ba43768a8f14fe1a0c72f493785e215440c7803d00ca00fc031803b2a0a200c161833313f61cac7e480b0846b14f45458aa30c1a4fea0c7c9bb031e2a7c345823515360bb449b8a8f0e7e18dc7e483c702fa1bb453f83e3196a2a0c8a085bb150e13dc6c149379bda08d68a9818f831e08d44cb8a8e846b29dc11a89bb153e1a040c88ea30696311449b82df1a253a8e0b5808501020b940e042358fce37b20c7c68b035e27dc751818f046a41ea751c1af13ee382e345873f20f526ee7058a8f0d161d1c35983c701ca2a6c1768ea3084a429c2d78cc322822a0a212c9eb13763f2c3a386b32cb21094242937b1a3e53ca4ddc9bb29ad3a8e0d78e0b151e1a2c3a389eb13ee41ea705c0e51bdb1ba454d4c778452346262fca3316292e4617489da913f13dc44f4b438d0a2d0a5bdc227137d2a368d3864294b72c8c2aa8b08937f2cb434ec2c51f5e2cfa2c9c1f9065d1646348846123724ec49d1457d9f5e2cb228fc51f0b8216fc455451f903a20641a7873711550b26030921118ed0b16162887b23be0b22280d243058b0b2460682c90a020b1416491770a020b2416280e50a022c8c29e856b15f204bc59a8b411a8a2c5c1648b950a0215aca9845018a7a2c8c1648b092c6242ec92f89bf15a6454c05a8f3d1b6a42444ce443192a60c563ca83b31e0107ae640826b0b261404218900519020d0413e826b0b26140421882a7013a0ff459f8abd14b62cb45c8815f1f660a5c3ee8251004205741558c11100e07ac28f88a7228a24fc18a88210b76164218ac31521c1147e14b85bf10421cac28f8ee5157907ae640834104fa09ac2c9850108620a9c04e83fd167e2af452d8b2d052e1f741288b9102ba304440381eb0afa20842e6859196121644831457d8e66307c59d451fa74a2c220f5c26b0b2632041fe8b3f0a02)))) (q (q (ReplayFast.packedGroup 6 0xcec135827d1852230c499899d025e2bec6eb89fd2106191c6e48ee109922d720a3c42b0fd21a1439f8b710eea21840a38720a33b2054902837f14d1463603d80770c550d8e08a8363057d45ee9f588b29f2f1a0c7cb86b4a2e71d5c419516381ae026a384c1e503c61c2289fcf772569428e5998b1b21462ad2891c94f11653cd614782d69ac7406c3ea4d5187de10ec21f84b31aa23cd48bd4ba990de2ea46b184b5256925863f4828704023f9a226c961089934166828c0696a30fbc5a88f3524d200da88cc3710e11439e2f98d1f10525982539c5f5187229ca870c98b05a9146e28d80e6a1a701ec3c08c2c877f017c1df50c985121a3c3ea50c780e214aa862c68b0f0e1ca2861ca0d118e483a85fc7e90c5600349ca8f8c9faf1a347eb50918be61d5c1f594f49acb2c7c30186091aca2c4a837c7ef01ce06a40ea44dfa946595c83784de9a5b1f2c69680e6a0530fc4814508d8ec23cea78ccf1908da126c762508995da1b9458d4d2d833a34b2843c05b03c208b45f24d078d061fa4683507b87f24baa4c5c385131541c605687d4a0d3328c35c5057957a023455450538dc62aaa827c6851969411ea9a8ad2a07f06a416b4c8796322d1c64350379bda1c1a81ac219125140c63498726a05f551c869502d958a476c56c4b6581c62d9279dc7ef1e750ac693482b09b9f060c1798dcea0531d4c35d501f94a229043b18a44a01f473ca53500d82022d4a101d00d040613bc8fe84610d221bbc91d81f9276208dc89f500d8406005c070900980ee0a341be89a69fff02c440c420381c2080ca5c828d06fa441a101c203051a13bc092949d1fe61bba101c4ef051a01e41018125293a1bbc232805d01c20cc4998815325e23b642978e0d056e0b427fbcb3d0d4a2ca27f9c0e10656441c22c945d1ed601827f7cf0d1b5a4cc27ecc4ef1b5a4bc27e7c6870d1248fa7e5c2012ab53f1e27b80e30b553f0e39a8733180d3ed658f93070c0a002c5894fb38b1e162c8a285b7114d258602189609f5f42fc6034f678c6e2ce201fc04d007d3d865878d1715d53d4e1a4963a9d8b2204603451f958a3b14560403b8076147a548c03b15213d3e01d90e096bf00ec5af4ca78076329a79bc03b1e6d3cbe01d91628e1300ec38444ad807612b2749c03b1d253ca601d900e9e2700ec9ed433780760cda775c03b1dd53c0601d902c9dcb00ec9b44ee3807640326a4c03b1a91261e01d89869dc300ec7e74ed38076407a67bc03b19ed3ab601d8eac94c700ec5314e678076399a504c03b14112dde01d8b769d7700ec8f14ea3807655825e8c03b17a13a1601d95029cdf00eca714e5f8076539a6aec03b1ab91f6601d87d89cb700ec9734e21807641c26f6c03b22e5377601d908c9afb00ec7944929807624a26b9c03b246534d601d8f4e98e300ec63842af80760aba697c03b2231344e01d90e69a1300ec7da4ced80763f1a65ec03b1fe532ee01d8f5296a700ec5a943cd80760f32645c03b20d1311601d8f1296bb00ec5ae48b3807622ca440c03b1101010e01d8042915300ec4544069807601a2446c03b111922ae01d88aa809b00ec02648a78076229a5c0c03b1701301e01d8d2e914b00ec4524ba7807634225c7d36d1b012e0e3b0862e954702ac04d45358076184c2dd8a4b0d8214d47c9912712fa0f3c8064a9f8802150429a4a9b954e0ff4ae44a97a4e62062545d405174d2a1e5718c5315ad021e0439400950713942d885551a21034605580d1023129fe35b86bb0fa21a243438a1901520b0a53dcb8f0402575253bc183000e1aea539cfd30302347a3f3c3c70c6d0b964db86c685b333b412b8c34831f415c57d40d3a63e2bea043ca6910262c52042c2d9158d020e49e90d4810308040fc80dd01a6115c030406580f246ba031c0e5162500fe4b0844c807b17347b3401d807600745c1403b980e020454d818f14ee2a1c05a87e7153e467440084ef00c600f4032803b007e323c0428a730106021c54582e50a96324c5518a9706e629ec3f49277051a29fc64486dd29a929de3f38a9f00c600f4032803b007e063c6478081153602145398083010e15dc4028c0715160b942da86450a96267c4ce896b1caa304453f9277150620749688e2106664a1453b4c0781022a6c04295cb14e508d62a38d44831f020454d808514e6063c8bb8a76831f0214539808115360bdc74d887b01022a6c0428a73199a14f40c787e7153e200441b8a8b046a2a8c4ce836f125e58fc53d4aa38106021c1728ee319491f9e04080e51535063e0428a7301022a6c3f38aa3031e2a7c43491dc831f2a8c0408a9b08562a2c8ce88050b6a5a2c0408a9b010a29cc16e82f914ee46340c74bdb8fd626ea547cc3f108107563e781d49387330c29783f11e0a4fda4dec9bd1ef126ee4398e5b1cde1e045ed4937a4d240c2474cd770a5d0c160c18d7285cf035c0304081810229dc177855111da27cc44c8d13066a29ec0c78a9f22862a2c2b182e505de020c04382e685cb1814306919c81030c145418551010a29cc177808101060b9454795f3013a031463d89f122e10b960428a7300ca018c01f803b007a0b92182c08514e60194031803f007600f40e094d505cb4aa436d8c8e83830bcc861409790122112042c063007a019401d803f010a323c04b86e31535025e04b8eba831f) (ReplayFast.packedGroup 6 0x16b4a5c84b124192dc627782030c064a1c9b690930e8a07e4a8d86118e4a038c22f922a8a271fa430185131a0e2dc479e861101de447c3fb856b193918462898d070c062dc41628c5923be520a2bdc7e919c1144e8ef8d290fd2316428987f70ad602142bd850180161404a9c861119e6361a6e4c68701c6541a6c3c00b0a0213bc69487e90fc20944077828d0faa1a0c84446118dd64c0a2bdcc590c063cf44e5943101de00948ef8bc310060ff413e80010c22361c6cf8045122224542bd85c1181227fc1888db306e222047e14d879a5224cc79e8c591786361c1b78fa09b0f180c7c6451398b2477c40186030a263cf46e389cb286627fc48a8cf31b0d144e005911f0a260b126d3ccf3163534a66798ab09a0f2c74679c60d0c0a0b14005802499c3218c42f83830f0242fa64ec20309de4a1c849936d0e8a07e4a8d828d0e4a48fc835960099372bb4a3c8b1a98533dc47a08ae6982b1fc45304b758b5e02744e64a7b8bea3132075c5f31a3e178492b80eb03e907de2f98d1f0bc207dc6ef49598f9e14aa461c4d9087d21de1b98f7a90d31034269843c860b0b8c476878913e617242e5863911322e0417cc34d12fe27ea137d17113ce27a46088bf509c6150c1c88c750f12352477c83751e5d075e3bd82d92569051e90289511a524674044d34d1e65018e3498a7a804b051c5578025161a1b7c587806322a62b12031c025028e053c5578b0d0dd62bac43786df161e49bc21580890fe2018c7e68afb03ae2c520a7c0d3029e2c2a0e8c7e10589053e0a38aaf004a2c3437586df15d638c458740d38fe2034c031920481a718cc162814701a603bc0a7948281a71fc40318b15004a2c340698afb028e2abc0a78ac502d60b7c1a581d11622417c33886a5006e27fc37589ad122a2bac6e486a9055a32741e3809d1fe107463f88063162a053c562834b058a009458680d315f6051c55787e9051a2e2c1b786df161e1dcc3458d891fcd053e8a98b0f028e2abc01286df1619034e0a38aaf004a2c3406986df161d034e31984fb0fe2018c79e8b4b1f9a454c069414784de0be4587814f028e3f3401283050ada00e40e84305860a0be60a781471f9a21ec17c93ab15d50be601286dd1619053e43b8ac522ee21dc56282f9029e00944348b0c90ef009414b88771cc22c3a43bc025161a0bdc36e814e860b333458741478fd247740a38ac50fd20394437887b162a0b145859135140638240978d5b0a7a3cf4321414f8fd21fc46e487fc828f1fa40a38afb1c2e21dc57541478fe2051c0a78ac519e6053c562830522ee2c3a182c14f158a1fa44618aeb18460b143f0856d1e7a205490284fb16962c2c18282f9004a2c343378def133a36d2461c14f158a21de0128b0d22ee21a636e8b0e860b1fa429e8c2283af028c170834b03ae27fc89a82c508562c2c9db8d0e83af395448a850b0f8a0a9a0a7c14f162a0a5c27d8b4b23be21a443b8f3d263d053e8b68e5513fe44d47f082c4804b00940a7886f0589053e012887b03ae00940a783050d060a2c34f8d070a2b0fa428a47cd8156458a355c6830d3e14568378952860b053c0728837161604bc0eb8aaf05d62c5458787df060a2b141a5825101de0a342658b111af60dbc3e686890d5622c47e98514916327dc7d346ab8d0e1a243e78a190d5602ac06b852f009e0caa3e6c0e503ae0c1441b8b0f0fbe09440778b15158a132c5888b0b0f9a1cac451cef913f230048f947cd961e075c5578cb50a2b1b9457544cb8d0a1cfc6c6430583ae1f320a7c0e51616075c55782eb162a1fa457d8fcd1292324456280ef22a60a1c0a7817d2221053e0a781d781ca2c540128305099621d428a8ac505f2060c01c81d703b6095443d9153183e5acc7e68b0f11462c443ef95f3050a50343438763016602a4199836b0e060dbc4d3451589962bec0728b15004a252443d8b0a89970c1457580e5162a20dc90287e905ee30340e08569158a2c2c79e834b17160dbc5498e51051a039c6448b111dea37f45874305860a2b143f480e5162a0bdc93b8b8915f6252458543058fd2039458a8837240a0be46118e1717120c1429e8b0b1f9a3cf419983c9825e378a137c7f100c500963f88025028f018c58a4025804a0b148ef8aaf0fd228d43fc87f718b20b7429e8ac5028e2c2c64f924315d62bec5a580330fc23aec077826f13fe3954462891507522dd480c8eed07923c02137c025058a1f845a58afb158a1fa43fb853d10022abc51a8ef9226a2fd423f826f09023f0c1358617110109be34b87e9146a2c447a78c1f041a326c0c3426b8fc220042408fc31bda256444041478fd21fdc29e8aaf004a0b143f88a350c66252457d8dc91e7a051c77c872b1b4e1a0c3728b0e828f20041a5812f1bc6172c2e487e113fe27e45018915118e30047048df51ac230546b98b5c804b039458a802504d60cec2158b0b025e1fa43fc82dd1cba14f40a38b110fe228d48ef9189155e2b1413e8c291d6e2bec4618933133a372467089fd1bae305404f826f1102301c7e185c9099644ea135d26301dd00961358e9b05ba1a0c3f48c051c6e10ac8ef8c59158a21844e889e1004a3e3c07783c70a2a09f419a911515f509ae301826b01de13261bf88b1098659c4810923084d7477c557842b16161fc451a80e51cba462458a853d158a)) (q (ReplayFast.packedGroup 6 0x181e1458af7165657f43038ae5051a0bdc1c9861185161fca303c28b15ee2cac30391530dba2cca303caf700122c1c2a08b9516821f84303828b24fe2ce40a784e51e062b44aa5896f27dd181e145800928fe0a8615080b489971fa462b92bb24020a34725820309de36ec98b923b26da4254201ccff03f21842088c45f001900261458b2b00122ccc088856b2c8504461458b2b00122ccc3f48d5b2b9d00261458b2b172a2d043f4875f16422fc455d80370dd62bdc2b588691f124e0416e82f515a24ef498a81110a962b94146894d00120274265852b080616bc82489b08997181c073440397e200dc1458b2b15761bac57b856b0fd24fb45ca8b410ebe2c8443493811f120b7417a8ad1277a4c540888ae5051a2534004809d1fe20f1c04f854b0fc22934265852b0b5e1aa4321872b133626943288c0111322ce4420897f0e5e06fe6f68c0680131bac2a588c102222b9414687e1149a03140df84032106267c4cd8915118e30041548009194a35843e2836f072214ec4f082db16be0fe40d583a31f764cc400644038a962304062811115ca1f845268403141a28445098915118e382444c82a9055a472c71987c506920dd474095bc88070a343f08a4d194a35841b786ab05b6191c0d5899f001a24544638203055a472c7758c5f0692100c00e48c18fc223044628c01133e2e225f8c28b22ee39825c4cd610c8e420c355494d98ae480427791ec8d5712842c1c88129e1132e336935688ef1fa462a428b8996490c1458af7160e150423b868309962e545a087e91192160c1b793c52c7e47a49c4814f03523dfc5f183c707664fbc52f8bf112dd160e23b84cb10f63a6c16e88c915a22c1c341828b0fd2160c88f80ef066a09f488a83c723be4a4a2c1c4cb08ee232443d828b15ee2c1c2a08b951b221a0c5a087e10fd2053c8ef938903523dfc5f183c707664fbc52f896f0ec2300483244779666132c1458af710f6477c23b44cb85162bdc5ca8b410fd24c5462c84cb09de1aac59994b10b060a346448b3918ca0bdc23b45838d5631645ca931516821f843f480ef278a3d0c5098899276a07042c146ab89964e045ca828b15ee2c842a3931516821f8434191e901de4f147a18a111426382444c8643129a4ed2265d38105162bdc5908547172a4c545a0814f099625ac3218b891665132e62c87e90996070417a8285221625348ec44cb972a053c62c828b16422d043f087e915a23d6c572828d09961a0ca5b83e9a7123dfc1f486aa89972e540a78b410fc22c845688f5b15ca13a462c828b15ee151c98a8b3327aa231c50691f309962ce262ccb95262a2c8414587e9160e15bc60e8ad11b522d447e64bf18ec2300452543158d0652dc6548b55062a02b25c4c99f1336231c6008a332366292a5a8cb9516822fc4583428b96a21a7c14582f515a20bdc5ca8b410fc22c1c64f8b21262a36a41288fcd223e2b92145cb9516a22d043f48f8917122c1c590931505162b446d48fcd17e3447cb1580ee96a31fa45a8856d17e12d465998b9516822c849c0854b18b215ac05a8b07198a2d444cf899b1caa300468e91f3078e3d9a62ccb95262a2c843f487fd183a49e45688d51016a2c1c6d48b518b5e3f342b58b5097ff15ac93b80371aa12e565ca842b1642002c41b8e5d0ad64ea47e68b07217637048c48ad08af715ac60e44c9885613242bd436b829606b2160c7cf050a002c6ba82c102264d04aea836b23861e2c1148e250e4d2ea61bf8d88972b3f8455d8af714ba1b945994a5d88561dec52e918d17512dc603b8383134d28763438e1485130a248f849538ea64272289c7d11b911406289819910de3cf21fec8f316b90f2e0528b768333002c162850101de0f2c1fe8d070332002c9848251086302d4277962087fb0f2c00582c50a0203bc1b9833b0fd20ff49898a81141630440f586a5010a160c98143fd8796002c162850101de06668a980850fc206621e5c00b058a140407783730a261fa41e581b117fe47340d18eab172a44e421886d487970bdc289881500160b1428080ef06e60cec3f4860309de49dc01c81d916e242548e6930912a61f443428691278e0f2c04296b3297e01c41b58a1c879700e4077800b058a200414b83fd2986282c3a282771086076c3b083cb241a41ac39249538fd24254077800b058a180c3ea8953050a23942308085018e3c843b08fb896e349dc01c84ef00160b146838b9518b24c4c5408a0b182207ac3528b7098b30bdc67d879d19512e56683800b058a2e5498986831d552e5600582c50c061d8c5408a0b03d652945b8c085172a4c0a280c00b058a1fa4301911f040613bc5b88d07051a4d5c62c90e30a0226ac17b92772ad6055c16a84bd06de16b42d2935901c616bc4fc86871a2a4c0a280c51300160b1488f8c590406438c27793571a5200dc80d87f505ea33842804c598a26002c3f482c5223e2dc462c8d2909de180c01b8c9d0fea0bd428086d300b608e46708e1d10d2038c7294ce1a626354436f93028a0314046944c9d8fd2447c5b88c5909de4d5c3fe8c9d02ae3cd264ec28d09de180c64e8d030b5a14841e1809a993b0a34071868d23b1316688f84ef26ae0a34683820300160b143f4860305ee49dcab5803918b226ac1c982d502ae0dbc18d832501c64d647e7964513f259fc9814c5989de) (q (ReplayFast.packedGroup 6 0x245460489ff16c243c4058888d1c96234456f941d019a4dd25f1cb2501ca2ccc5e58b1b0b6a00949fa8b0109de0d2c0b582df035e16bc156809d0a5615ac66e4bcb8aae0a2a5e0c5010c852e5e3028c6c972b01a44834b658d121f444fb81871f9e0efa5acc52f013a3f7a5a8c3ef0ace137454d843f030200da54dc3ef0ace137490889372c3d16e65998b1b1a423ac2210c4430b72161a069c801108a2104a12828d06de0a5c40a87e90aae3e4421085af0b6a034c05a84ef26ae3afc29783b924e22d92210c8011082155c7c88f43153610840124a9b8aae1fa4400884510825094146836f016a13bc5a88cc715352d4689a89ff135a20044208f91108a5094146836f06960a5c40a8ebf16b21d8c0978de30a7a15842968af1078e2d425acd135140638244ff89ad100221047c88d61069657d46f186450ac214f435596130a5a11d45a8c3ef16a12a6e55a8ea9156d10861629135140a22645018e0913fe26b440088410ec235841a5901f1536220447f8163008e0124076812d1ad2378c32283a1098e1aac2108269255e2d46b0880b1261e05ac35441639002181c6339135140638244fc892513fe24546b0834b14da09fc06582a50b16058c78c4a9b9baa1da45974a6da26a27e449288011ac2181c4598c67228a39a2529cebf0a56294c2964a5f83023f4a529c4910bfa042c5e04403851a080c27787e921264db47258e01262e100c91d411182221c924d2ca0b14e918065fe8a328aaf490c2ab455b8ad21fa42eb962509de3f648158f0d01c5155e0298b012b96014c5568c9f0dca2ba2264c615110111beb1a860083a3017c74f405383a2232402941d183a2155c26441d180a621ec8ef81d108de156a2abc05310f6477c0e8846f09f61fa405a911f01de155ca1880b11b6627fc48a95810ab72b246108aa68aaf1a2c3b986811f76316c28b8e8317b9074602995cb03a200942dd84e508de205427d8053085636441628bc309922b04553855b00661f843098b9d1ede154c4b789f92cf2393c1e3872b1ef21b9456545538c261f8460089250722181c2c48c670195132601285bb0991074623784fb00a610ac16287e9016a447c2a9868301de155c0e89431271206a47bf8be3078e0ecc52f87611536269413e8e12934b28945608acd06e62334a1b8fb109c6153c5068a130b9a1cd4463889917da399a0e8c053085607422abd5cb00a51326b03848888df327c02942a190de30d2035c97d1f25014e26482a100d61714029800b004a201440c872b14d9014e237853d0a0201ac2e2805289930a84280806b0b8a0c9c07789b1112111be72e82a0871b17141e4432790de1322150c2c50fc2205427d8d91058a01ac1508025064e0bd44d285570c1217144ee884510821d84529899d0c860e342374a538c1213942e28c11127a37bc7278fff0b0e19b452949dd8b8a35624d2c2f509ca17143f48c1d0a7a269450589dd1c912696304900688df26c48cf432780d6171416282a1004a18247b784e5102a13ec6c889a5064e1a5c5a89135069627fc4fc8de91caa30044928d610b0e162425388b31152251c468894d188611bc2874b518b8a18247b780ef20022a1614687e9108a21041b7876121d6362439f86370d0a32243918b59013207fc6c54327934a01ac16282a1004a182440a84fb1b2217141938a2515922b2c4d88bf52a5e53a45c082c50c12205427d8d91150a2d445c4c76d0c0d26c67f28a02864f01ac2e282c505420c9c01249a580d6171416282a1004a18247b780ef051a205427d8d91134a26c435e806b0b8a0b1415080250c1213945648db5133a266c6088d151af92d4616286090b8a4002542c2c50c12205427d8d910b8a40ea4d8c06b0b8a0b1415080250c123dbc077828d09ca205427d8d910d0652dc4d887611082155c72449b18d060b1403584fb0fd24bac97483f903523dfc1d98f27210e061c7e4872b1c850a8603582c50b8a13ec05a911f22a603bc1289437211a0a824d2c60909ca171440a9135069627e46f48c01124a21146b085870b1245a41b784a7018e3bbc5ae910718ce018407680ca8aa702d4341929e88df0e9c237855307b5253607880ca91b3033444bcc6716b9189e600892522d101ae0358b2310de13ec44b80b5004a1fa43fc82f509922b1ca9d862680d720dc44b8b1b00d63c8c3f184fb016a371c012913d0a0243e420f8f6f273203bc563828705ea236429a8a7528f62c641b786850e7e34f48b28f4491b31f8c5068a0b118e37bc3628f9280d7225c58d87e309f602d420f84fb1b8e009428090f9273237a45258ac70666283472a928500d5225e2a288d9004a13ec87c9153112d236627d85010016447c162915301de1f845638b972ce9225e9cc8ac6821b043409b428b81ca00220c6cbcb11ae1c143838281029f112422181e316ed00260c6828b1c622e5459080090516454c5688b0716a2053c7e68a8526490a2e1458c9f03190a2e1458b2b1666573c0048b072cde02d45ca8b21150a3f346c88b41112e32941b78b9516821fa417b82d5051a4f1244bca111c1228340048897160d23063f0897d118e30945068d1d0a160f3c77147f381ba0caa3afc3d70b723472303cd6116b906361458af70072181ca3f818d295518460cd8fca831b52dc147818c8c0f0a143038611296e0a2c345800911b1) (ReplayFast.packedGroup 6 0x1f744ed89e718023d0c56c8dcf1b15236655783f71526051c5b180251626188c58b86030c6628d41378afb0ace1b6c5868e2511b2279c5888c011d510fde0128b1315d60fdc64b413b827645ea1fbc623162e2a4c0128b1316c62bac2a688ed13d2304473e8ac51df201d47298aaf239a3cec1fb4e7d95d61b5c73e8e971ca62aba73ecaeb004a2c4c64bc6e1161d2a4e0128b1305de08f458a8a9313ce30040128b130fba188c58b86031e86450c56c4a93804a2c4c3118c97162d188e439862305fe188436b80750c06009458981590fda48c419f8b1512a22b645b1833b1c2a2b146db8aaf1d362bec5a5854322e2314c4fd89e707f21cac058824d25d634147b0493ba21e318247bc02513b62c4a36bc6d7070a1b5c03d81250c611b5e1b7860305fe39f436b8b1690a7009458986e90db62abc6648b0e8daf009458987dd2286480447b8e2480eb3b8c0128b1310a61d8430186330fba28d47818ad900ea2a4c5068a0b142631d460888991e1a2c545b1893b067622447d883990e56087423f826916a61b5c7c08aea9e1b3c0c56c8e15203a2b12781c02516261d8430187dd228648044208a0d18ea389270bc7ef1a61214e4298e1710f2481270bc853162e1d84301802516261f744208a0d18ea385a780c9cb15b13bd6a7291d48127039c02e83f10a5e25cc83e809306553b8e58b878305fd3b061328eb7824a130c0064eab804a1b9c5894e9f8dc62c3a682c4dd0f4d0b9e1238528810307fc0fc8081001a114c8ae82e68a531c1c294867d08e21294682844a891f123c9054e9b804a2c4c37686e30dd22bac587829116193a0e39b8b809cbb56844534e53804a1bb45894e518dda2baa725c19b05a130f60738c3d19c1390e3738b0c9c6f1b6c5874e25804a2c4c70bc9db16c700941778b12920b4044a5148d98d0a2d8a124c33504fa24d44998915123e0a9c1879375049203c446c423d804a154458940f7866a09f41718a0d1416284c48a891f113234ec153830f26ea0e6c8cb8399037603dc11e89049c2b0bf40128b1305c6276c6ebcad913d207ac58a8dd70c06377c7024e1391fe09c2702c02516260b8c56c827d066a27a464082a713e622644f38c01123e1f7458b8c2915260e641cd937501ee3db488d4dd795b227a40f58b15004a2c4c4f38c010fba3d0c58b885d95b221ac0128b13146a056460a8b0b10ba30d45878e05158a09f417183351df627a44f889f31bae32047048899080e34ec1538c69025e0c2c6a6908306e256f2702c86b02b22c2c0128e05162521760128b1310d60564585885d158a38169328def8b5e311a42ecddf131612d442e836f004a2c4c435815916162b6417183351df627cc44c839904d21eba6efc7ed179a565c4c54dd78fda27a46408025162634ec0ae833513e62264319802d162a279c1268dd70a921f7429d8b4b1bbe28ac4304ddf804a2c4c3bd8b0f0dc21b6c5758b0d205e3f4a6ebc633004a2c4c4358b151df600b44f44dd586fe375c5d886031ba9375e1bf87ed051a009458985490c660a5c3bd8c5f161e272c5e684010f2a2c544a88aeb06961e2417189fb0b5e3b0405883ef196a1f3c75f852e9bab1fb46ea4c5f86fe1fb414689d10246317a6eac02516263bec4f88e0913d2304463a83f90a922c4451a886110d62c544a887891d1a2d842e480b10e6a0134975896d161e10042038305899a2212172c37f0fda0094589854916221f7451a86030c162ec45e687610ef62c544a88b0f06960c1433b82e31df618ec5ae89ef04960b926e4c6a51b772c446c8c02516261ba436d8aaf239a2c3a0a3c14714d1362e36d8b0c81e7150c2e682e3228223b423e80f29b0f150c5894d75966a002c5874d3d91da279c400839127ba3b12681c2932abd1a7e583878916090a463f786831a061a7c14887d49a5341f46e2832e9a43180ca618f3c9a071a0c1f78d03050a0a3c7c74d038fde1a0c34f87d493332664102469fa4d2340c3e98d210d3e0bea690d21507de5a5c67181a303524fa4683c0e71b7d340e1f780e702fa338a3a6c6890e9933ee3b987aa99e7039c293852b07d602ac0304ce181ce431a663d2511386148c6bb86b886f301a41bc418d901e0632662d25b05fd32766368ce494db27a449e8c11101e16d47588e0501f125ae3f592e8894f15844b5402b9016343c657802a808b161c22484431e0100ae1a5804500560ab43e287b904fe16242c38de901e2129c5364a7b850a47b2251d26d18da2b8c0058b1306662c7c2d785f51a3e08341148a7b186a18145988c9d166e19dc99084e9159e09f44098a49094623ec4868c45153244642c34c9fa8da565a64ec77523a6486253dcd1f045e29ec5dfc7ed131651b45df4c6da49e49321c0c383070200343c08741193a2efc25d8c6d0e4932763a087c90e4631b618c882e98bf479c96d4c599316218a621c2f303593086713877b186a332425f898a86d34a541b4800c983b206440e8bf5044211f47a74bf197e216fc2dd8a3117012fc651a8afb0b9a2e025f1cc811dd9051e40a92051e2a21cc3ba8146848309041d041298252199231fc6831c161dcc6f846358c7218d48bf44cb941a284c63a889911da18fc1cd40cd8996033459844cb835e3d52066cb250b5e29045e580e516362ccc9fa85b50b92172c580802500162cd42658be31222))))) (q (q (q (ReplayFast.packedGroup 6 0x229442044b980fe2c5a23dcea7051a0cac19480dd03fe2a221d2c08117250d0e63a8d6d05a90b9e8278b0c851f0a1c6444241a24610220fbc735068627ea0acc159162204e403a8b0b004a2c4c3ee8a3509c230540fb8b1512a22d8c47689e913ce304412682e70b961724120853b051e206c5b0834d180e229c46e83a508f62c321d2cc7f146a19c45be83a50d523a6c0b7447b804a2c4c03a8c1503ee2c545b188ed13d230440ac8951051e2d84562881b06661f3c144817d0a3a1ada147ca35004a2c4c03a8b0b027205645888c1503ee2c544a88b6305ce090447689e7049a1f2c27087cf002e1cac82f8cb51f2e3d82120c8ed13d23044305828f04810b9e0128b1300ea30540fb8b1516c623b44f48c1102b225443e78b111ffe20648b78d0f0e560ccc562828902fa147435c424191da27cc44c89e9138a172c2e4863905f2301c47888810482205c173839f095a2fac29442e7849e0b9a120c2410c750a3e552833b112236cc31d85c90e6a0dc45c08c8a83ef00945898075182a0564588828f162e409423d89e703ed11ee0128b1300ea2c2c3ee8c0123e6025c85b8b0e867f01fc58740eb8bea03aa147c28f25ca21ac5628ce518da375a147c025162601d458592e51df62b120fbcb6311d905660ac828f067e2b1470a837f15b10566147836f00ea2c2c0128b13162e05649028b63182a2e120acc15904020a3c349837d26da11ea0acc159161e00945898ad903ee362a147c159161e00945898d8b0d26005c0fb8ad91d4e51740848ed71dea0fc431b41f7851e2c5439f84b903ee05f4a7983f1202912e670a8ac4851f01d4585802516262d8c14781eb158a0cfe0ac8b0f004a2c4c74d86db21962abc3a68b0c851f27a490d426f8212004a0acc07f00ea009458987dd162e27841b78159240a2d8c11e88ed2066279a0acc025162601d460a89e106de00945898075162e1a4c0ac88ed13ce300412680170fba4b8427090250a7618bc1fc87611b31056616e812b8fde0a3c81f412982462dc203fc025162601d460a812b00fe2b140ac8b15069604a456c837f051a2d8c47689e918222784073870b1b922c320acc02500ea2c545898b6311da27a46128b0b23ee2bea03fc025162601d403f812b0c062c2c0ac8fcd188d05660948ad906fe3a5c3114129804a2c4c03a8c1502562c545b188ed13e62264585812906de419a094c07502562c540128b1300fe30545b188ed13d200b456282851822463474b89e1025104ae095814790d630d2095c07f0c060dfc42e407f96c6389c03f81a3155e01d45858025162604ac4f48fe91d362bea095c075162a01fc0d581a90346062c56c8c11005a2b14142812980ea2c543f588911b663f3439580e7174a417c148877b15423f2497581851eee30b203fc18b15b21dec713896b162a2c345b1833b11ee27a460886a51b662c44395807f144e12e45a74075804a2c4c09584fb00ea05645b1814704de2c5c43987ed13760cfc56c8b11067638942a189e913e627ec60888990e6a2fd44488bf1120204a46b4839b06de21943bd8e9e82530564012812b1c4a27a460884fb04de2c5c3f689bb15b2224443985af00ea04a2137c26f162205640a38025162604ac51a8e2513d2279c6088c0123023c4c1a68c0a84df1d54586873f0d0a05640a38b63004a04ac3198b13146a214c628826f1589214e0128755161a214c5878b130dc62aba429c73f0d0a1fbc3b991cd25d618fc26d8a4e8eab05640a38b63004a2c4c0958a350eaa23b44f489e7182230044298b1729d246047898dba90a70094589815916c61d5447689e918221a5c03a88730fda26ec4298ad911b702c46d948538fda29e44314755804a361c0954159962a2d8c0ac42678a8642bc2864159804a2c4c43c8159025645c480e8ac522863812095c07516c604ac58b8267158a385456c88731395099e7128b6302562c5c43980751e0227c463d89e91822236c5b1812b162e40744298b0d004a2c4c58a887304ce2bac03a8633146a0cec4488db30eaa1cac23f836f10ca56cc3ba8c5116222abc39a893716a5236e1338aeb004a2c4c7218b6302562c5c1fd8147162904ae41b812b1852450c90245658d0641bc9d9412b95f6214c5868a93155e070456280251626385456c9143162a0d2c1338aeb0c6628d42b288ed0f1227ec4f489f308fe3044640889902562d4c0288b11239a325a095c34b008e04ac8c38ec91ad209fc48088db02e12a4e0128b1304ce394249bc12b01fe23662b28cde90a7099c7558aea8eab27a44f987551822226410e881a8eab27a48558c1128ee2d4a155c0e7055633ca133cafb0ace099c5868e9b155e24dc9088b510daf1d547e94267804a2c4c71b8afb00ea0094589829104ce2c545b181470dae473482f8853277627fa429cb6125522b1236bcafb0c473a6c55743f789ba21cc0eb4075804a2c4c5b189db0c0601d43118b171526051c1fb88d9161e388c58684dd004a2c4c8cc86d70fba27a44f38c11180253a47a18d6115b20a343f78e5315f6159c21a8853097e00344f082d527fa048c73e80e71bd539f603882fa90a7214c5864e5396c600945898a3509c6150c5fa8d3c9c472d8c0128b1305222bec62983f91c4523660128b130dc62362670c0e70556338246cc8d9158a0fdc5578b63004a2c4c3118b170c06) (ReplayFast.packedGroup 6 0x63c3de809d01be30a462782870e82429c2d781151a2217e416e82ed09222abc74c83951619037e04e82e70b5e041c0ac8b15031e0a143f6807f0c721f5406f85070d630a1416b8efd23b1037e3f682f31862037c0cd83c1012918e604e802516260bbc03a8b0b025e041c57d882b13e622643f6828505ce16bc0ac8b15031e18e41798c3105aa066c1b7837f073617bc19992a10d2202a231cc09d00fe0b9c2d78159162a406c283c2b716d9037e3f6828518624b3c16a837f01be17bc3c5928085cf009458980751616041c57d8555031e0a3e3de817f85de3442083c159162a4b940bf8159162a0a3c68f818f1852313c28381f9020d05fe0ac8b15051e347c6618b0d031e009458982e7185246940bf8f5e85cf05649728b14851f056458a818f051e429c9728c28851f056458a818f25ca1d04627423d8a5e270c1f886b129e505660c78815240a1fb40c78815240a3c543ba863905ce2c3c0c78a69047a2b1478a881500ea00945898fcd02b20a3c6c546398c72180c03a8b0b004a311c589433f97023652191c603188d0b9e0c7881500fe481211ec18f102a481403f8075102a0b9c7e685af031e0d2c5b187bf004a2c4c11e88ed13d23204153809d161e009458986e11d361b6c5758aaf05622c32173c23d06460094589807516162d8c0c788ed05ce2bac4f3824d10021ef431c8603241e0cfa31cc18f102a48145d88a688647063c40a92050eea3c52173c34b16c600945898075161608f447689f3113228ac0c78f15004a2c4c03a8b0b16c608f447689e918220c8c20c834b0d86087c3df8c81054e27c470489e7049a205490287bd0fba1fb446786030c8214ec23c8a1a831f063c58886391b222c3210cc68b239a009ca2f82790f51063e10c8ac5031e2c540128b1305ce01d45858a35047a14761a582e30fba1e2447689fb0b96172463a87351c422e041ba851c8c730864562818f162a009458982e305ce01d45858ef104322b140c78b150c720b9c41b8075004a21f43e3c7610c6b1cfc3428cb50c471c8483587a689971a4c820418f804a2c4c0c78b0f0db601d41738837161a3cf40c78b0f04322b1435c89e71802132c56c802516260b9c3ee884510823aa41b7876116220a34a3d87410d0a1c8c5c9808106560d5676e9256831f086456286b913ce093460084cb15b20b9c41b8025162601d458587dd0fde3cf4420876106aa2c3434193b309c20564759818e8973028c1334355804a2c4c1aa836f0dce2bac37493fd155d0e9626686411dd217521aac07516160b9c10c8ac50f8e1ae210cc025162601d4585856305de306403a8b0b025e009458982ef0ac60b9c51a8c0104320dd41d28b1511da27a44f889f318ea3044704889919060be444083551d1a420c60343a585ce300410c836f052e132c56c802516261f748168c61097221043b086230f921fbc5878ea9162251ec1d2462386de132c56c8c61052e40b41ad828705aa0b6c179815504b606b431180b3218205649d9462398c24694a3990ed040a1a0c1d244b989720b9a10cc02516261f7417384cb108a2f64637862304322c52311c075161604bc0128b1305de158c17387dd146a23b431d8d5513e227cc1a68e0911320e7c12183559cbe2254aae421980ea2c2c097802516260bbc2b18297102a23b44f889f318f6382444c839f0736090c256821911fe249c4b38355009203f40808649099a23641384395804a0e5458944cb804a2c4c17784ca872b1b6c9548b0e841f0dcc88d839518ce2e04107906c89970094589807516160b9c1b987dd097221149118a0c897301d479f442f86e61f7426586351e850b9e03a8b1705ce2b1425c8b0d085e2c5471289e9182224044488fcd02b2188c6bb93a68c4701d42178b1505ce2b1425c8b0d1c4a27a4608890111223f34af9862292030b9c56284b9161a10bc58a8b171c4a27a460887ed004a2c4c03a8b0b15b20dfc4808fcd103a311c199860311962ed45d888cf016651cc1448e8692032b6458b837f05ce2b1425c8b0d085e2c5471289e918221fb41428025162601d45858159274e1abc6bb852f28e616bc40e8c470666180c9098eb48d5f35dc357945a885f009458980751616158c09782ef085e23b242ec7cf19860fc4474442f93e6226458b84b9161a10bc480833307360dbc42e49019b7a2c5a217c2e7158a12e45868b1710d610ba430c94516b921763f6885d0c062f3225cc025162612e471b415982b2039a3aac83506662eea173c2e7162a2c5c3aa86f510c123de3438cca90c301d470a8ad910a70dfc3f6886b179a317c430482590d632723aacb171c2a2b641738b1507022c4235bcb99104a1ada3a6c8350d6f33040fc8d1e88f721845e98b9e87031dd44358741178e0e04430925706be1f245e98d8085cf00945898b170d6e0b9c370833f867e2c5a173cb11102a385456c829715d61ae44f48c1116c21cac3ba82e7161e1fac3458cd5169e009c87286cf0706102c8bc8eef08f50b9e31c8b1115d61ae44f48c1116c21cac0128b130db60b9a35cc025162601d477d8b0a8d6f0094589807516163bec1a58b1700fe2c3c0128b1305c601d45858a3513d227cc60888991a1e2d8476785c90e6a22ac48386e32b3118e640a8025162601d45858afb1f9a14a62aa87888a3b14743078b5c8a3b27a44f38c111802)) (q (ReplayFast.packedGroup 6 0xca40ff87e90c790efe1be837b077d02e6178815f0866205428f8d8d0f9e1fa41468e010542071c2ab80b90a4e294c246848706fa0dec3148413077d02e640a81c70866155c1788eef02be147c6c686930f9e1fa41468e0101a60a843148413007202e4297907d1d7e463c197837d001a1c7c38d84d08173057c02f87e9051a380424684870a42026c05c82f70fea528a05cc28d0fd2476416a91df01720c943ce8724877f4db41d7c4c500190bc60af8433102a147c6c686930f9e1fa41468e01038e0a841d78557077e00e42b1852f05e217f22b1c15f0fd20a3470080ab00c247640fc82771a52076a1dfc15f16ae1fa41468e0105ee1fd4b2b84df045e0efc0fc832f012214ba2abc15f0fd231542b5927912161fda1d7c15f0866205428f8d8d0f9e1fa41468e0101a6071c1fa8c5524ee15ac93c8a5306fa0dec9b6800d09a610f43d59179075e09e228fc433038e0b14150802510161cac67f84f913f230040af87e9051a380416293090a0251ec4228fe701ae0dbc38a83308867057c17a84330a3e1d0c8e78d408867057c3f4828d1c020a843e786930c5a586c2ab843289a313442624557851a312418d809a8a3f057c14687e91fce1f544b09349275e3122069c81502be0a343f480d30e7e1a146c68fe702fa307a069c1c7058a0a84012815f17fe034c58e8aed1636147c29e8501265e3aa228fc7e91ab60fa68448ab081a70b1401286090b6a071c150880b02be1fa428f81c105ee1ff429e930907d2343c1a589f91bc630049ac838f01a5147e3f482a1051a4bdc1509309058a009430485b510162f0c1f485a301a50fa6012880b15962a145fe851e8543057c14687e905420a4434194b722a60fa2150c15f051a1fa415086810d164f2a150c025058a202c0e382a122a613e45018e0913f2249460089ff122a26b40af8e6117860bf42808a4b0a9e2b1c51c8b1915622c740b584e90fc21da4338876b00561aa48c386071a6a16fc1d38d728a9f16d46fc44f99d62206c1a58ac6864f184c3f08de88543057c39586510161071e43d8d0d02bd061e6be89f882bf447c17e80e50012014c13582c502be071c0c38ac2838f057c3f481c70c01061e004805316023b2c51880250aae3f3457e841f02c5057e13582c501ca00243f4911f02be13e40298f851d962d2c37a81c7155a009440286bd0d16454c3b9945f15864214367818704f2307c91b8aff22f21c843958b6113f21bac6be8ae91c623f320afc15f04d70dfc150832682bf0a3488f81c701ca158c004805302be2324561415fa23e00940e380e500122d2c16280531d960a342b1815f1f0a2c0c072800900a61fa443d91ad15d2153c88f8025001217042df81c700a62ab4518880504d62d844ff89f9122a231c60083911bea35cc303415f80a63e141628b03155a28c440287e910f646b4574854f05d623245618481226a27fc4fc88c7180224941c88df50056057c5af460185ea1ac22b1c00900a63e141628ecb16962c0c5568a31004a1fa47e6856315860bd48a9950b1bca43a457f4563900a44d41a582df13f237a460089250ed2161c01586070892353a27cc4f9212907363008a74838f039417b828d0726002402995cb15fa447c7e681c715fe28c4012880505ee1fa41938b01058a07343fe853d1b4a54bc40e9121069e2e046ac844f8fbe185430341638fbe20141a58d0f1bd2378c4fc876d025a30040b1838f1089071e3f482f7051a1fc40e38d7905cd071e00480532b96447c0e68c0d0a7a0a340048053038e447c01288051f9a0f2457e41c780a60ccc1a581c71585008600f802105590ee63f4801709e23f9c1dc89730a5d110e0778ae2847b35dc11e42e7858a2cfa0c7c44908862dda0accc1511d901fe47689e7180200843ee816d02ca05ac82b807f13ce30043ee815911ae19bc59a941d111105664f9889913ce30048a284ed1206220c0ac8ae7066a56620acc7dd0c1222244208b89283901fe4f38c0113d21a5c3ee91cd02e6222474e93c080eb347c1554025804a2c4c03a8b0b0ac6063c0838c4f004a2c4c03f8ac505ce2c340ac8b150d7227a464082e30f7e18e4199844f054918e60c78107189e01fc5628e1515b20b9c586863903f2056458a87470d0a1ae44f48c250f7a3b1c2d78d1f1bf62bea31cc159162a063c0838c4f0e8e1a1440f4507947e1aca173c0251626063c3df807f158a056458a86b913d232041ca8107189e385456c874105ce11ac92b88350b5e041c03a8b0b004a2c4c79e8c46872b0b8c73a42e79d5601d458580251626063c03f8ac505c6056435c89e9190227c470489f31132041c58b82e518f6309451a804d0dd225b44ca812f17a2175454642e58f7e0d247a982a7107631a2083c107004a2c4c03a8b0b00fe2b1470a8ad9031e056458a882515f615541c086b913ce09343de87dd05ca14ea083c075161601fc5628e1515b2056458a83811ba9037e8418643180e03fc1a482a680ff037c55780251626041c03f8e9e81bf0094589810700fe2c3c06f95f31b15041e0c787bd004a2c4c03a8b0b020e2bec2aa8159162a30a46278b170e82429c2d780df06b60a1c15f82dd1fd227a4612850913e622644f88e091a223dc414b8a3505e62abc09780a1188e192441d84751c6640d41cd40df804a2c4c03a8b0b020e2bec2aa8159162a) (q (ReplayFast.packedGroup 6 0xbc3f48d5b24ee14f4280831b144a2b2c560904706e604bc4958a0b142235143e28c11123e38245528d2306223e8c7d7431b811e0c6c07742f59d2a0b12135c0b7046a0b1407280090362023c07782f50fbe50741358aca85eb02dc11a81b1011e40e211ac0b524de06c411a802e836f18243ef8f6e83630bd40d881b722a602dc04780ef0fd24624162930907d2039461180090ade07040588f9a87d3183401743b98016041a17ad18901ca002405b9153036214040db8c57005e023c07787e9058a4c24a1582f521460a145098899285e319420090a1155506c60d883b9004906c68a980b70fd215ec0d843b98fd215dc2bd83b8836f454c0db80b5816a0ee605b80e500123f34160c0b7011e03bc4488a031c1200bc097841f178106de3f4857b01ca0ee48a9808f036e487417a962126222fcc0a582c0836f0ee43f488af036d0ee604780ef00120cec403886f058a454c98480b70a0200e40db81c105ea401c5058c112d6600bc70d88911f360a8c2d7872b004a4ab4038916b19b24d041fa41b7a2a64c24162808f01de00bc2188025011a0024017802522a60b1404780ef016e14042a58a131132283446384e9214206da19bc33b07910a2e7d985b30b1503d638387090e0900be01782f5016e0394004805315fa140419b8a0d077249bc07a8a5d05150ee604780ef058a1f847a14337816e0394004805315fa023c077833b005e03d455882eb122a0bd4a9d8ac7146e0a9c5f78b19013a057466983370d0614546714337816e00240298afd01ea2ac41758915011e03bc01782f5158e2fbc0ae8a37163254ec19d82a7013a334c0f58a0b0a022c6c14587e31e860b12017c0f5016e023c07787e9005e5a2c16287e101ca002412880530a02454c57e90a31e8631545068aed118e238a17bc33716b900be05b80e50012014c57e802f01ea2ac43f48c55211100be3db80f5016e023c077802f2d160942150c00b09d2041a07ac0b7011e03bc3f482a116361f8c072800900a6140457e82f70ff203d443781c1058a2b1c18dcf4303d6282a07ac0b716320394004805315fa140404780ef0676201c1508b1b0fc628e43f487f90ffa11dc437853d15da0b1420083732a9a3d0c7b781cd0e6e1ce45068a0b16a6231c48f80f520b2345a150cfe1016e023c07782c50fc2039400485011e86282c0f59153158d0a2e05b83e9046b002c08380b7011e03bc11a8da715e22b2c2a3812f01ca00242da904a846b002c08382a10016041c097823505150a86302808f01de204c56080e5066a152c09780090b6a378a135d32903d624ca05bc28b00a610ac162808f01de490c1b980b704d62b0c8a9828b00a610ac16280b516020094150853d0ada2ba4178c40103990a863f48c2284d702dc5e5828b011e03bc21582c5125e24cc19d837305c20e641348ccd19ae346a05bc28b00a6490c04780ef155a09ac561842b058a24bc499837306760b7c1cd827d14623e1405b8eac84d7454c92182f50fd21ac20a6c14d1f1508e61fe81e883b718241df8f98833305940c7415f8e5611049b040b9851a37446a5408f8fd20a340af80b909de023c7008d830805023e05c815f051a03940ed82f504d63afc047910724765512047c0b9051a057c3f484ef0faa023c11c826b03320b6c0ab80e30d1a3372135c1db05ea02e407280090472023c0cc8c57051a057c277800b058a080c1b7837b001a09ac06d907d2166140417883b918f2038c6cb8cdc84d703940048c5700160b1480b85af0bae1404150423981720a340af87e909de1f542ad82390d0e1a2407189a7231a144a11cc0b900160394004815f0ab60a343f484ef0faa1a0c0cc808f03b60bd4343868901c6315c162820306de0dec9ac800d013627e480b8525015616bc50c881d0d760ccc5b2408f83b649e405c828d02be1fa427787d50ad6023c3418d50811f08e405c815f011e0a343f484ef24e21f5211cc0b901ca002400581db02be0bd42b586d300b6023c70690b318ae0a343f484ef0faa25642d78fff13f2300470e82c506de4c242808844811f076c17a815f0ad602e427786d300b608e493c828d0406038c883837b1136026c80b8525011d076e0af80b9051a1fa427787d518ba06640ed86832035076e05c80e50012140462b828d02be1fa427787d500160b1410181db0d1e1a34071826b06de0dec44d901705e316bc150d03d1ffd09ae146944b134d076e0cc80b9051a057c3f484ef1ac5066605c80e50012002c162815f051a1fa493b82f718960dbc3fe80390ad206641c9935913f209ac2d7923b26be09dca4581db1a2a06041788aee84d7312c1b7815f24ee1fa417b80b90ffa15a400582c5051a080cab5839326b2266c4d484ef0faa26ac0ab930901ca00240cc853d093219b42bb84fb202e036c071831b0d0e0ee4058940d02ba09ac15082f1964a37f459342a18d521b742118885163509aeb098aef15e653345f386a8838f045c1b640b984d602e2069c6931a0502e614580d3038e0a840af80b905e10efe6088eb085e302c4162802510161fa41788a0b18223ac464d857b09f10bc62809309058a0094405884506de140498480b1058a202c62484f913f2280c6008e091082153c7c840b981a60a840e3881502be0a343f48e010866147c6c6869305e23bbc05c83eb1c72122c3148413077e) (ReplayFast.packedGroup 6 0xdfc16a82dd05b6002c0838837009e269c0d68ed1018e04a43bd8c3506521f545d887a11c5e0ccc30192db0c560adc8e790ff006e48b472290bb1f9a29642c48989121a3954501881b1ce5055e3f6828d06fe0b6c0c587d502ae06b434686cb26622ec492084b5040b57843d5418b8012018c1158129851a0dfc00589e1134e02640c5820506520424094418b86fe2784146800b00b604a600a81290315018e146837f0fda0b6c03181551196096c768820500be016c112828d06fe1fb416d82350d7e1f3c3438fef001a1e045d88209896a1eaa031c28d06fe1fb416d806302a6096c18f89a680c70a341bf83310212018c50c82090fda26ec146837f05b609ac11a8263231a2ec2135c7ed051a0dfc16d868926e508d63f681ad0ef64bac5d884bf25b64902104c009021228643f689bb018e0ccc146837f05aa0b6c005804f05e6066c0e286bb06da0f1c530820901ce297c2ba8a528413002c08388371b8e42ec40e89ff13f2395449285091eb21622031c37f051a1fb40058063046a0dfc14687ed05b608244d3825b06610826004828d06fe1fb416d8b3d04d64b3c0d5820884d71fb4146837f04d62ec4031800d097e12d4137832902124bac50c828e84df09ac5d88063001a12d43f6828d06fe002c1028ed100b60a3c00a80990e1509ae031837f051a1fb416d87811a6d08d68828227865209bc198406386fe0a343f682db00c62ec496d81232199018e00487ed051a0dfc16d8b3d00c64cc40cd89e10413422c55d40638ef60a3400b87ed06fe0b6c03b80110359013e027895100164cca027c04f240a1dd403141df8f921f3c349869101ba02e20d8c28d0fe5021e004935280c700240278025100a2cf490281b1044e2cac03186910e420eec36d82091665018e160804f0362018c0439205051a077c39087c90f9e026c1bf8bb505aa0adc82641df809e481404381b104d60b0414682f5004a20148c282ff063a018c38f84bb08c618ac247838303be213c11a89e7049a0a3c0048b3d004a3acc97742358012013c0128805167a089c59586db046a1b9c8ac8b3305ba4d9457b41df810e077c90242f5a30a0cc439283831ef90b06027808700c606c416287c905810b1639180810e410b061358123009e021c90282c1137618aa160c063009e021c146826b0362481403d84bb096a2d3c3928325051f0b5416d81ad03921eaa135c04f010e2ec49024235801200944028b3d240a23b4439938c844f013c04392051762013c0d8868504071c8425d850683631cfc0d841df8fda37ca0d8c04f004a201490281958022052600491591679044602189d4811321cc04489ba80c7013c0438ba92409013e00589d7009e018c14680e304021a4c088872923ca3402088c00b13ae080c02740638016275c02780db03be33fc8dc404f8016013c0a4880105ce13d423082270b55013e00589d7051a0654027832b065e4b8c0fc84f7177a044403181b0822313dc09285ad2a26026a031c00b13ae0a3402792e309ee2ef44008b7a809f00240ca800b13ae04441ab91cf06b211640318fc7009e4e8c246887d0f4d04460ca800b13ae0a348c7823509ee026c089904d1c5e0c641be8110846b2f7c8f2945c832b002c4eb828d032a117c38c871d0e220cc499a88ee844f089c2be41958016275c0ca85ad0b5213dc1009031009e4b8a0cac0090016275c14682350ec21ef43d9860323f613dc7e385af274648ec760832b0666429460a809b013a0654400817f161108d60fc9107065e099411b87270f9e3adc2d6414988c213d40a485aa83bf002c4eb80db0b36077c07186911b02002c4eb820381c24db20efc59b0016275c070936d17bd06c60a4800b13ae06c4071859b17bd06c600589d702920a340d88117022a4b8c44f41b18016275c0d882010d2647ba0d8c0090b5e2cf427b81df08be16b4301861b0361077e005922b13ad052600589d70d2211840a480db01c22e3a0a4c0090b5e2cf447286030292187c0d8cc4716410526472800b13ae06c4a8d93a3029218aa0d8c9d1274652042c881f9046e09941964149801605220cac009160e2cf404e95a7051d0526004920516824c7459e8f9f22b22d0498e80090f76275c902814926da03bc0068b3d239a2ccc7cf864a829300248e68b33051a2cf43ee837d04060384a298b070656517488386030c3e13dc60a8ff31ed61bbc67f8061092212340a48c531f260b744c082d11aa626dc0c887210ec21b1a0a4c00907f2437ca5840ef83fe0deca38403596424e04811401180122cf40d782ef0aa21f74526800b020e13a40088b2127024ea44768c4713ce27c44f985b70b6616c41268c7b1c12226474092ef0c8e0fe40778b331a2e101419f84cd1a9a259c4b4896d11022df445e88a10cf606540ef8149006a09fc05340ef8ef63322008c009167a21cc0728b3326721374077878d1cda1e0400840ef90e60e1c3f6915081cb1dec3c640b7801229245718b370192063a05acabf15ca1e24221408f82b20b9a029c80d06e62e2a017ce5b05150026047805301ca0024017800b020e16d4160408f816a014c9378fe114b9014e0d880b7011e03bc3c880b7058a03940048053011e03bc0d88235158607ac1b98933102108d605a81b11cc20c548ef40b581ca02d411a826b05ea02dc16281b1011e0024a1880ef100e)))) (q (q (ReplayFast.packedGroup 6 0x10ce00492be88630024801442b80123fd202cc00900b1100e0048a5887fb0024b4a43f5801254021f4c0092bfd0f260049490870700248f5438180124d3a1bcc00926f10d0e0049402866f0024a2b432d80124daa192c00926090c86004932080db0024036431d8012368a18dc00919f90bee00482fa8633002455c431580122c7a188c00914910bd600485708543002459b4235801221f2104c009167908160048af4839700242ba41c980123bfa0d3c0091609055e0048ace820f0024598408180122ca201fc009163e2cf458285c500160b9c524804f0dea4d3c5a28fb509c60b047b78443007e00941c6834d010201742358459180e42a45988fd101d228345058ddd1caa304460e898481d335844404081801217145249491069a53ac1b7884521f628345088e551c122614a7086410836127419f403f89c6171400582e70dea2774422803f1afa27e44cd8dd9103900fe00485c500160b9c7b7844313ba0a34422836f14961d84a3d8535165226c4342873f103a0b148ca400b8dea02045bc81c9039603a401f800b1f9a041c1378208807f00245a288372176002c7e6804f020e292458f8b3d16522cc47da8b0505460b044f281571a3a0f3c6da899f133a231c608893d17f2448401f818a82af25bc6128e55049a26744ff8bf90c82448419f40e98eea02045bc81c902ae072c07481a70d2213c4102800b2c6629ac08385b502bd0816b198c15009e1e2410286db274e2b2a102cc150f124e9c56441a780121a443908441002e4c84027800b020e2cf45948b31031608d479c866f09d2262448682c506fe23ec501827b22b503a600481cb02ae07245bc80810eea002c07482a11eaa2cf479c820509961fb40d3837f035a4e5a150c0e90016041c0408b790392072c150831500220bd41884315801229840278b1f167a3ed4a488f3907910bd600586db14d50b8e1718ac881d32de40e4808103960bd4142800b0fda0bcc16b82d503360dfc1c380e700e2026c07482be862309bc36d8b1885eb0024005810705423d545168b2885830d3c0968de285471cdc1df92d9133a11b432042a180122c6c5988b33051f16d4137c605188d089e58d8b330b6a5462102c009040a3d545674205801205244e989ff122a3d5459490b915c5072e0ab87750d162d3c3f5826b0012055c11380270eea132c5a7868b0fd607245bc800b19aa3844367878508160dfc51f9179051a06c491b8eef090608140e58a6f0ae2230a135c46f0d9d089e0ab8b4f0eea1a2c39187eb0016089c28b805f22f23eea016cc110016041ca1882a315b600b456342358012002c59e8ae31e72062c71f8890844f1a2c708415780161d140ab82270fd64974340851717b9089e0ab872b03922de4040800b020e089c11a9633044e08d410189ff04b731d41154235801229840278b3d15c63ce47da833684570bbc90d422780122c7c104c15f1631080e6d98eb115b5055e67f81570fa21a4c348871501ae0dfc198415f8db62c6a0abc15716f2305439581c90eea002c08387ed051a0dfc5d4820302be0d0c4ff4203839202040ca415f809e206427c8a6f1f99055e00487450e5607245bc80810016041c58f8b3d16523ac44ff88c70542080c33687b50cde2cc4004800b020e1dd40e4804f167a2de479c8fb502ae1fac367815f07f20a1c5378b450a75080e00481c9167a002c08380810e562de458f8eb113f224944ff89151e722ca43a1804f04064c8410491cd0666473c55c8a17159d0826004800b020e3ed49698588840700240e48b3d0e562de4027800b1e7238b413d8107163e3ac45018e0913f224944ff88c705fa33fc07687450e861dd437a8fb50316055c2c480c70fda0dfc5da8331239e1c540af8b3103de190429d846d080a257a0f7c00914c1057e0048acf1f6a2cf458f804f0016041c36783f91d1627b457a815f168907263a08bc710d62fec0e4874107021dd4005811706ca08bc1148c9f24321a4467a923c83931d0443583810eea4bcc41791291e0a11ec243918a82bf039c3f58cd50d9e1b641bf9241081603740d8828d1b36026a0abcbdf02be132a09ac0c9180d02560048572811300249e78af48103020443986850eea1cfc390800b0f4e135451f80892c9e00341c195be811302043ba873f02ae1a14390800b01120722040c7ed0eea1cfc0f784cb0102039c6d640818eea1a1439f872103de0e040ab84cb010207fc00585f70406219c1c183190642003409a8c8908ba114c04a81191de9080e00586850eea1cfc10141ef8d0a1dd439f872102ae002c0e4c73f0d0a1ad44ab863683170024005810709d23ed40278b3d1e72161a0abc73f0fc9054e05884f8810f018c1bf828d0fda002c043807705b607bc12d81ab06520cc452a8109002904a60048b3d166e2f3c594408782520a341bf80630fda0b5417982db0336054c0e489bb010e4b6c62f82090c55054e88e8ed12c45021e00487ed13760a341bf82d505e60b6c0d182dd00c60bf40058107009e2ec43b08087016213e44ff8c7502ae52440a9415791da37845a340879656021c59941538012002c0838837009e2cf459b8b292d2a2cc458f8f3910362f3c0978a0114ae2724123876506f104a6146837f0fda0b6c00581570252054c113833102462ec43ca89ca825300243f6806302ae26ec88e872b051a) (ReplayFast.packedGroup 6 0xb9c3b580090ed21d8434b83fd005e110c18a860910121cc43978311018e0c0c1b78c611bda055c14588ff180e16dc096834901e213a42c38989131a245444c8daf1ad10c0e18a82e70c121cac1c088451416284c49e88990606429c2d7913286070c440ab828b1ea63b12145c15705ba0b7c1c98318805f0c541ef82e70c120a8440487310e5e0c441b9802f1416023431787b70f721da43b586fb097e063e17b830e805f0f7c173831506220a843978731005e24f430487690ed614fc05bc5b71d8900be4e2893d07be0b9c1b983150c120a8440487310e5e19c4188862f1426226405b870f005e07940f385b7051622ac1818907174604bc17593c2816f24f448f83df05ce0dcc18a860905422024398867106221c042768a99016e15fc18b8281031d02de18a82e70c120a844048373123e13b449e82fd0b1202dc7bd44ed8f8a161418b402f8e1e161c0f384ed005d14fe40487690ed61be42c580c91d8912fe491890d15323b1224ac93d123e2a640649058882309f443b43df8d2e0ff4395886b07be069c67284a317190f7e34b83fd092a21ac39587ed10be0f7c8c68410892b0c541dc85b10a7e0a84398872f0ce213143c1877b0f020c8400684bf092917de36f8318897f0ee427482a1101e0c44612893d127e0e146b8850921aa09ec2218e93018e04e45b844958f061e04006877b06420c541dc85b10a7e13a4150880f0e6219c42628311133a1a8468e90b512de09ec492858721aa031c05b8b7102723fac0c740b788860a0405b4411801a12d43d34385901e24f41c284490b0d0ef620283cf224d0e1649e893f21aa0a0472d411f8e560c8c08f83bd13160e1402ac63110d6199402a8278877b051c08f42b99a3a065665c8db4823f002c08f8c350fda262c3c78c99097e4bac0ca411f80160c8c08f88550572262c39587ed032a1b3c25990db2022434a15cc683032b02c40ca411f80160c8c74b811f0d060ae208fc3231d2e002c39587ed077221440d581a90ef621cc433811f1f920ae60588148823f180c14286cf092a0fe400682d50246047c16e82b9056a1f5407383bd0bee1e542088119016244dc7fd47958412314c58343238f2a0c8c56380e590e603923c5c7eb198a218a191c1570f2a0ee43c58ac30b621e741918e268f3b055c31982ef0f3a27a40058ad1010e00b23c5c1570c660bbc3ce800b159a0ee43c5879502ae21ac61a8ce506de3d423cec1570c661e723d0c7dd1f3a0ee23cac15715964fc456581570f2a1e843d987b515861b5c3dec6e115811b5e5a886d715351ed6568943102ae0ee4503919e8f6721b43d0c157158e0bbc1dc87a10ea236f49148c031cfe045c47680610bf2279c119824d1fa648e456047a182ae0bbc568802d13d21e7660188ec8f2b2b2c3ca869702ae450c914882505de2b1c60185af158602144768c53080e10048a089f1080a382423a86408f2b002c0314791831a279a3c5cad1158e055c51280850ee91e1647681568eeb13a44f48a6d0e660efa3b2c4e5225a467a3a7c27d2c2d011640780448e23184c388403b900a00ea384c8050e110b062e582c084c31834130474b8bde4f4a394c05f2af90b1626582c48c6321ac6104421901e1082314c05b2add15de2bb86308bfb15dc2fe45ff8aee17fa2fcc5770bf1004e2bb8012802b15dc00a45f78aee17da233c57708cd118e2bb846288d315dc23445ab8aee18a2012c5ab004916962d280248b4f169c012471fa7ce0092071c0e30049036606c802488b7116c01245df8bbe00922f1c5e30049179e2f3802481ab035401245958b2a009206dc0db0049038607080248b3b167401245998b3200922cbc597004917862f0802488ab115401245e58bca009230fc61f0049186e30d80248bbb177401245db8bb600922ecc5d90049175e2eb802488bf117c012446188c2009222cc459004913de27b802489df13bc012471d902a013c767471b902a013c40e4719902a013c68747159016261a022c01f00890a8e2e482a28e2313a446040f9900a03e2010c02114c503d640780f48e1318144f6451d9006147231fc73f0c7d181e40586068ddf005c7cb46d9990e0202369c7bb1e911b2e4048f368d871fbc3ff46b989ca2e72011c0231dc91ac653884128d3f17bca1540b5809e02d20dbc5b5036d076e40281da889f202c227466590d6327a0fbc80303ed134602784d08ca31f8c54f464b8fc243ea324c55d27c90b262b382c888eb11d475c442189ca10821e5c01f079518f605693cc8c7300045af461186b630ca300c68b21c916b60118ed28b53017ca8e45a380463d5a2cdd5fb05410a4e1498610884b1a1421241d58f9607522c8c28d235d15f63be8d7e8af71a0c7d445758fde42122b9c77d19a915c617991d68adf203c3b2456d8b6236822b5c7e310ad15a63bd896a8ac7154404040eb852603aa2adc551020d155e3a58b4289e713cc073454f8d121d3a1e9c3d3062914d670184428a3f514408345159e5a0b9a289c3b31e4d047608e92aa8a0f333c18845018b52009227cc5ad00490e4e65487d1072513d6406884489e304bc177864722aa0e82004c0092085128e00484a289a3002434f44c580123ed224ec0091ac9123e0048ff6891b0024925448380122a4223dc009150d11de004909688df0024966446d8012199222ec0092149)) (q (ReplayFast.packedGroup 6 0xccc92b83f115422d6408389111af630041b783e78f32151a10dc013041208f41738315025e1f1404083110e56069c20f821b02ae09f417080a308860f9c0ae8181090a20d41999257055a11ac48c8c81185e24ccaf5897f0b3112162d78dc10c1210ee2f387b487cf055c0d3831507ce495c41a85af08750f9e18a83e7087713146e043e78b5e16c435d86b507ce12143e7868905a3038c012421b883e069c0098209047a0b9c18a812f0f721f1404083110e56436c0c1800905a2110c1b988cd2be650345068a13013a0ccc7828e5511320e74235850b0436171c2cc42d186b6503211ec3b90f721f140098081062a13140f7823d034e0bd416885b11b6a0274051899f02ae395446395f3023e39ec29d8037020e0f1c1fc84010876081211ec3150f7e13140f787e5104a110c13e87ed02ae4944661823d1c691f961dc812f041216d46f1833b0f1d1f8e86191f289bf061426f47b383ba495c19440b785ce1ee43e28315062209f405b8599141a3954af5478f810e110a396c47908fe11f425b8cb91cf517f6600839101d1166602689cf0e79162e08580c70b5e004c0408315010e17f41738aa1001201021efc5e709ee5504144428b898a3aa20bcc4ef20fa04f6297852b07de072a081c4410b49033e492907680831ee43e287bf0c12459c420402f81c6166434387d48027162c3dc87c5027a00bc15083df05ce1a5c1fe87310e5e0c54020801304fe02dc5068e55014613ec18a80cf0b8e16b420f850c819f349418a40b7852e20241888a811c9a31bc42282b302f2041c3b580b70c12301c6338d09051602941a480cf020624ca009c72b05421cbc398869707fa0f7c017813d0b16010427d87c508860b9c404872d062a055c85385af0f66004c8d2809d083e142c5a6896e82f32024726876b0f1d004e16e85af0886055c1ad84fb04f61a5c15082e7062a0c44032879d0216004c1798189083e199402f812f059a17e42cc80e30faa1a340838a811af6283449480fd108d004e085801302f21ed62f280608f6704f4221869707fa0d6c017858b09f609ec15e82bf01661e769aa94a702991e3e6378b5c80cb01dc0a6806480830b9c150837506de13ec3dc87c504f6110c34b8809062a0c4420f866502ae028c13f801d1a12171c5ae85ad0ed2183c020850c803b0dd46e0801d0c12183c44b80ce803b028c170812f06ea3704692807d0c1e25e400e8349115919961ad91db18c202cc15f82c305e643b22c5c02f09f60a841ef82e710121cc43978671062a0c44262841f0702138c47d899f141a3fac2bfc1bf10810de61468a7d06f606ac17d82d28517055c4048311108631bc15987610ed602dc603828b29bd0ace4048ded108504f6262872b05421cbc398869707fa0f7c017813d0ce20aca168c4e50b6221246da42b385ce0e042718373101223ec50684f4827b04f4173800905021ee44668a111c12131415942b78b8e46da159c2e706e6041c150880903cb13ec18a8311083e192c7f58e5c827b1ee41738315027a28445098e0911321314173827d02ae36d42d7883506662e8c17592a9063104f62628f42805f1a5c1fe81a705420f7c17388090e5600bc27785e1106a0ccc09e844306e6014c0838a811416247c0f2852f0a5615fc01280c706f23c141f5830304090796173844306e60a840838a811416271448f8a0d136a002419984ef101219c42c284410af61c3c29381e503ce0acc2d384bb0c0614f417383730542041c5408a1311320c548c68793025e0e748aa8c9285670ccc4048311018e4cac1bc8121056e0b440c88d2f13c5014e173844306e6178441a84ef0542202434b8315093a161415985a72656048402942b3897618ac173844306e60c540928053994a284c44c833300a62e8c0ab82dd05664a622c2c5a527a200922bdcf0f1b9a51142d3449d85ce178441a833309de0a84297852b0afe169401281230212349c1c085e109de0094063849d08860dcc4048315012e282c50992e1123e22641bc92a90af60b745d1457f9e1e121471c93e30b4e53cc79881091cc504f62f088350666429c09e925686071b74083413d85ce04f41b783028a8f178427784ed851a0c5415091f3099a041a181c28d0bc213bc18a8303099b4ecc347868d01c60e4e4d3918d0b4d0c0e15088090ce2041c00491f30dba282c10289c521220fac220852f0e1e41f4750413d82ae0c5415082e7008720245c5402f8d2e0ff41ef82e7062a1cac304802f0606010c1ba862f1422382409e8392897f0c541c9c12f03de190a09ec2e70c120dd43178a131132110c2d78835214e0ccc779815680870c0c34b83fd005e110c18a83df05ce182415088090e621cbc33883110e56010c2238381108228345058915138a1c3c1c985af0b6e20d485388ab0666055c47c81e904fe04f417082a487270a84223860910122104505893d2265010e1818042816f04b47624043862a0f7c173860905422024398872f062202dc1c9812d008625b425f8ca7133630041c08840897f0c5417383810a8e133464a439386223b1205bc311016d0c0e18a83df05ce182415088090e621cbc18887690ed61be41818393097e02dc2c544bf927a26921c9c6f905ce1dac3b483150c122024188883d1bda301c2db812d0b1624f44ce8a0b194e1914355841906390c0e15086f907be) (q (ReplayFast.packedGroup 6 0x13e42f385e5143a1194afb8061096209dc0f04215898a518a0dcc2a1000600740d38179820e19dc40483e9141a0a2a07fc6891ce103161238238814f1a1c6ff40438d064eca017c6831cad0076017820900260204001831505421cac00e81570c22330c22181ef0086041c55094f2808702040628373025e20246bd8a81067228440538e091129007618a812f005e082415088090006004c040831105c202dc221804312fe0074779836f01fe0a3403e8a0d1416041c0048915138a19dc09e8d430b3104f623587b31fa900760178209016e110c1508013062a04bc40483110e560d2415b801d09d21782021c0b708860a840098081005e082418a812f062224c449c8c011c1203fc5408043020e0d24148831d112903fe18a82a106de01f41f38106816f379c18a40a78622029c1108598814f0dcc0408311018a16645d1821520e900be0098081106e000c18a872b102a08d401785af102e16d427780a702ae02dc08381c106321b9410283ef11d232d2053c4ef014e027409e40a785c20c5415389111902300449990731de6110c1b784ec805f20dc40a823505421ccc39a801301022024001831506221cac09781ef005e02dc08393090012029c199834f08de01344b680ff0dca024c18c40ff850e0a841028a8d07de32d47e9899b22c21a1c3ce8c010f32038a062c2eb03820c6205bc29121b606e2053c31522de280c7048178805f04bc188815707920b846f18a57116a183c1ba809f1d89000e00982a1047a0b9c0178319000602dc06281ef062a04bc3dc87c50f7e020418880a706e60dd42218611003a082439a80ff02f22674608916f1cbe0d3c2bf4179825e183432140ff941628446088e091cbe190a053c29709f60bac18a812f0f721f143df8081062203fc2218611003a082439a8a57069e229c603804d117e0acc4b68a0d1422231470480a700662a3207fc2eb062a04bc04083111922082492881791422284c7048899112a03fa0bcca811b7e041a062c0b7052e000c27d802f06320bac11e82e70f72004c040831505420c4423f81ef02f2110c1b980ff12620314600803315020814148810681ff0bac097897f20ce0e6c19c8598818b04bc49a8931118a300406282b301fe22ec0534179802602040f7847f016e000c017831905d608f43e287bf062a0a84188872b0c22082411a8735102e172c6038179020e0a440dccfc91542137a0bcc2e7025e35ec1ba8fd1110102de0098081000600bc18c823d05ce0c5409787b90f8a1f0c3df82a106221cac0ab825104fe110c00e80b70b5e07bc10d8107056e06e43018609204a05e42d342b786660d2c41a820884371ee4017823d04a2110c009808100fa000a0f4c4ef276506e617587631d5235ec5068a0b14260dd44628915138a22644bf83a10372027c4538c07110e23c444081e9088a1c3a0dcc0c503720ab205bc2a1062a1efc3e2812f047a0b9c00187b9005e0944221801d02ae00dc18c801301020c4405b84c7043601f40838349056e14f4186831c86930d1c1a48598856f0bac0978d7b06ea0adc4cd89310c8625fc24f89630e790ade60086e50d55086e0ab82eb025e0c441e484810e3227fc4fc8a05118a300444c84a10d560e845ae85611dc102de1288443062a04bc173831500fa00242628c9480fb0a442b2401d8e5611ac23c847f08e61ccc1049257106a178430486451cca161a001c02f06320bac11e8315025e1ee400982a1034e107c001815704a2028c03e801d08f211fc23e8c8c80fb087c110897f190a0ab200ec2e7062a25243e283110b32171c00e80b68007004c040841f034e1cac2a3817d00061a0c35983c70f8a0c54262807d0b62065627b8dbe80fb06542844003883e069c017831905d608f41738315025e1f1400982a10622041c0018d7b150208845068a0b1422284c72a8c111c12226444a839f04da01f415b859880fb171472f8db4800708f41738009020e004c0408547030a05f414b841f034e00bc18c8315025e1ee43e2827b0f7e0a84188872b06de0dcc221807d041208d410d8003078e00cc10294a30d66131c26c8687095e473c071879c80fb429c63085af018e042c02087b480070dcc175812f0f721f143df87330b8a086c03e80a11f86282445b894700061b941ed45478026020420f802f047a0c543dc87c50f7e0a843958fc9020e069c18c82eb05ce04bc188872b0d760f1c10d8209094e35ec5408333141a3eb441a44a785ce0dbc1b9893b0885086e39a87330b8a129a017c23d05ce1ee43e287bf0026020418a82a106221cac10d87350e6600bc0d3841f129217140ab90db0306041c35d83c7094f14244b78c251caa30044ce89ff11d612167378a80805f004c040872b090a00bc049c18318a21abc35d402f8026020410d8485047a205411a82e7062a04bc13d82a10e56055c1e4827f05c2129c0bb81810a8e0db403083f115421acc08387c91af60dbc19580930b1600ba2a3c0e7062203b47e18b7d07461f32253c2a111ee3f4c7e486b52052041c34496571af609dc13a836f00c2035c4d34485888609f40e08156843708f400980810e56082410d8485088609f40ab818324a2330ca068cc725463c12242c2e7062a04bc30884851fa63d1c8148205020e495c41a85af094e1782242c15705c20c5409782a102ee06040738d1f106a) (ReplayFast.packedGroup 6 0x1fbc36b80a720de41c2163ca3712220e04aa5422585b60b540d182fa83e31cac09a8d67000504d6001872b026a13540f888791a320b1c3be82250afa1eb4040820504ee151e3758318858f000c0f885db0bd6069c68c82a1058e0b9c2d78107261200243098677041a0c442769143088513b6272880906e6212c505893d08420e121f3c0c7065d07c6001813509aa1cac1fe81f1044b01ec3be86831e761eac843827883e30b1c1fe82e7026a000c150810726120024112865b03e20f9c27685d687cf000c1508135058e0ff4083930905ce0024112865b03e2081410487330e6a126418881a7090a231c1f384c18c2651ba1f3c311054204d424c82c705ce082439a8733020e069c2428e550b5e4c24004846f07fa000c2ec84b109820824173831102ae0f2438183751102150484d8fc283e30a840838677058e0b9c004930904121ccc39a83fd000604d426a84990b5e0c4439586d7034e11bc2428e5503e2176425883e7098316bc0c2835714fe4e1c1e3809d273907c62d7846f034e0b9c404849900f607c427288fb0a8e373c13c87ab09824a922a3c20905ce50dc4048157079244d413f870314020dd44e480c509061124387422584121ccc39a82e709aa126403d85af06221cac2a381a708de0a3424288c70ac208146828ee7098208940f883272946373c1e442258b5e12c44c88225045e57848d4832f06de0f8c07187030d1240441e445618a821b9471483192b2212c2242c9ff141a12122a3c5d70dae13b610284c389d2292c3098a0d118e10cc68b42c7800604d426a872b10e61a8a09ac0030e5604d4327864d058e175c2f5921107fa130c2a3908f05fd130eae08fc8858f04d400185610fde0b1c43682ff0ef6167c1fe42c78542000c09a86030986203c0d384e30c9a193c2d783110e560b9c1c083131a320b1c106808108ee1cbc276844306e60e14505884b0ec21e9a189c2a1101e069c1898208898716bc1dc85db09620b9c1c084c28ac3000c09a864d0c9e180c2d783210ac20ee42ed84b109860b9a2b0c10706421cac29f85478aee07f43d3453f854219dc0d384e30c06000c188872b10da021c17f820908861e0c39a87331a0a0e14102897d0a82345a09ac003026a0b9c43987ed18b112868be8b7c83e3017c02d85fe826b128409a82c70412013c0d385af00060a8418985d9096207c489a889102ae0a14221818507ea4e1c059910683e31f84150804f04120c4c2618617106e138c4ff89f91caa07c4221846f0dee0024aa586832022055a0f8c4e306221cac14683f5220e0384006823b03e222042c88fc30466473c0ab80a513ea143a261c209106e3dbc221828d07ea441c070800d03e209cc2c8833308ba1d84b50800886271f8427183110c263dbc067834f1f8631cc17b8a0b127a39a217bcd610d95033e309832722de033c4fc42c78d2e069c27185af00060a84188881510da21e42ed8d190be20b9c1c0880f041a110c3098373203a055c19a827d058e130c21086ff131a243c18741358942069c27185af00060a8418883fd010211dc43685db0e5e1cc41738381101e184c276844306e60e14505884b0df61dac3b4853f131a243c17b83131bda04d2276d1430005130e40788fb131216242c380c70df23eac1b7837308860a3488344a18b5e000c39585d70bd617b42f4921107fa1b5c15084ed040a0824407843309420b9c1c086131082283450588c7182238a489a810702ae06147e444a190e6262c26195b30ef61afc25044ed8ec2137c00482e71316130a26fc7ef1ef24d7497544c390e62192259d01d02ad12c62ec85dd00c110f621e84c123c1128618c86e5020d127e37283188923135426187a6890f0c64240c6e5040911e626a861b0ccd106e070861f06561f4c2d343e7a2da055a06ac0d50a010eee1dd8b48862f180c2d342c789ca16642de80c9058e24844c483170e021632163c4e51fc623ec33f86ff0dfa396c16343db82ae110c0d384e30e9d08f641a801d994614ba009cdb50629000e150823d020e19dc00e82e70772203c001801301020c54395828b073e08242da84c5064213a446b88fd13f224244868719112245bc91c858902ae110c1998205018e0a1c3ce8fd28743161c7328642873f21ac91484a31b790a2e150823d020e19dc00e82e70772203c0018013062a069c2d884e5020e13141f48321083e0a2c9a2899f1abe26bc200840708e90a2e190841f216908f600980810d06007417387eb0e560a2c7e485690ef61acc975830d096608f2186d0870f56070c9f4428b803a0b9c14b811e847b109c7ba41b9878e3de200ec01300060a8400e81a7037208f40ab830d0e56020420f86830d660f1c26288370702138c68e828b12dd0c3604083150e5616c47e4817d0329042e143835b214e1e744a9810b0bf108f6009823d06320074150800306190d2627c85a7090e3a42186c837034e202418a8311098a0e0420f84e30e5a0a2c4b7899b122257ac1868e7b134219044208d610d56106c37b8d5e861b0c442e28b690b310a2e4048c0111ae1bdc420423d8372004c040872b0d060074654808121b6055c0d3877d062a1fbc0d1912b08860a341fa82da83431a0c3bf81a104ea17ec3d585130d6508e62ca80e3106a1a1c69c9256843703fc10d80db01c61a1c50e86b30d7e12442d2421b8b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c04a887305ce002408d8319032205340d341918dae12020a6c319020e1204027820905ce0c640a6844306421ccc39a81070cee0c4426e819107f2101420391a9090a0f1c1f18e5503262a045058c1117ea282444384e30272052c2dd8e588327110c17382090e661cd418883751cde22044fc8fc3180206945258139029506461888107009e082439a873305ce06d4190867713c6064c0d9848503220fa20d9c2e70622013c10487350e6606d44f1819309c6185c6758191836606420dac9b7136a283c86c848483670b9c1ba84e304121cd40278677062206947e188b711022df41a590d90c2e3f442228a0b1bd2140c1d841a585ce082402785cf069e2fd4193845d1402185c4e485a5018a52ba0c8ca81141a282c50989b5182222644f18bf5036606d40c98fc3230622da0a6c321020e19dc188833b06e623345068a0b142626d460888990dca081436b81a707d22fd41408fc316fa10144f18133836606d41cc411b85ce0824188872b02361b5c0d384e30266110c237837301a2173c44e84052aaa3f0a099cdcf079205ec2d280ff143a052a08dc209040a10040688443041203fc08d83c90266029c50e81a702f61692099c2050986052a08dc0ff18a20704a208687034e0ccc0bd814a81a323345068a0b136a07ac4f1815703221c5c618409580de1cac001813500f6022c6b3820901a20254221811b023a0b9a08dc321020e20dc00488cd141607ac0ab944106321b9410284dd1a0a199ca5181fd00b604ca04ac0d10642359c1048107010e0b9c00481a5040a1004146814d08da025408d866109aa0fd419541a585ce002436b84dd1a0a069c33387b103fa096408d8133001a016c25e94a30a02373c1e4817a81a30c846b3810701a2110c04382e700120694200820509ba341433381fd255506962218333041205340d3817b0b4a169c08481a502961a240e1806106da31440e841c380be08bc7738464834b11541da8f0b00c105ee2dd8326829b1b5c05382050dca0c6407f814b0c26292c508843312123b0a0a5c0e30b4d03466b3810705fa0d9c06881a70dae0704243411d8fda218c3c68781131503466b382fd06ce041c27d80d118a2033c24340d1850a1f24344846d2556047403b93631886354a067cc5109ba241204cc205086638a2045c06f00060ff443681352612041c150808b203a1cac43c88330666450c33b8157034e028c17083da8117000c1fe872b147501ee09a80030e56359c1fe80cf0e5604d4001806f00f6022c6b3820905ce002415088090f9e1ad40a687cf0d6a01ec045930905ce1f4c3e5810701320dac0a581c518a2039c27b82d502ae069c1b788d281331f3c35983b70d6a022c17387d30f960b6c16b836f0712210c5058c1101a20c6437282050dae069c04c817d05f502663e984f70132381c8cf40d18f9e31440bb815701ce13dc24481a6819f01bc001808b05ce002415088092612041c39580cf10f208240bd800d0f260694104808b05ce1f4c3e587cf0d6a0534068844300ca08cc2bb857c81a31f3c06888cc834b022c17387cf06de0fd4421844301a3282c06881eb040a055c26e8c51202230b20bdc8790412022c98482e7020e05ec1bd825704ca110c068820509ba1eaa0bdc8790412022c1739309020e05ec10280d1088621e43e987cb0f9e1ad40d2825f04c6070c2c841a58f9e1acc1db887903e2136c3d283f301ce07ec0d241f18f9e1ad43e987cb0f56421c13a825304aa374c0e1c33105a60ad4884417b8fa61f2c26e817b0f56095416d417b8fa61f2c85640cf80de000c09a872b019e05ec3e987cb1b960b6a068c7cf01a223320bdc25704ca1ea2067c08b105a082417380090542202498487cf020e1e4c6828205019e0dbc1fa88430886034650581eb02ae314424f40cf81161f4c3e587cf19d21ad4116827903860b6a045c7cb10e6427c426898b27ad01be00182a10e5607c402783fd04121a0c2bf806f00be40440c0817b0792022c27080e709ee3de40d383b70b76033c1f983f705cd022e0f883fd0e56022c34183b31ef1022e0f883fd0afe1a0c39580030b1608243f792eb0ef60b9c06881a70b1a1cac001813503e20ff42bf86830b1601bc80881810412022c03b814d00f23de46e680d1034e0c640ab82df02ba16442d28b6f0885034634187ef014e41c2037c57f0e56000c0f883fd0d06162c04581351ef201bc36b8aa120de01841d981311b2e0342037c72b03e20ff400186830afe162c26f877b1ef2165417380790fde04d42cc87d306261b349b1935d085201bc60286628627069c0f882091b2e0c4c27b45998e5607c41fe86830afe3de43f783b316aa1b546df93e887671fbc1d990708b2b1cac00181f107fa1a0c2bf858b09b6018409884df0f3613743bd82e7011608243f781350dde03440d3846d0b1b0c4c30f40d1814e034226fc6830b1601dc03c8ca904f21eac26e84de8b17438c6548575001a13547fc87aa8aff07c491083fc811707c41fe872b01163f22037c7ef00dd158634187ef19524bacaf085130f55022e0f883fd0e5608cc2b0808b1ef11586395800303e20ff41198561034e082403b814d0afa0a5c6df817d023e13dc17383138b760c4a2bec07906ce0db414683f5125915de15a82d481171a0c3f790e319524bac2ba808b26ba103c94b45618d06) (ReplayFast.packedGroup 6 0x347caef8f54898705443a088348313570c8624151a5ca054468f85e10b5e062480e8c4100a602ec0f782852bbe48d4a148f2d11da279c6008a75095e1d2c9e48671101607bc3ee89e913ce27c449e8c011c1229d4525883f09d207f42c488d7060e2b6a25ecc3f149505460c48c4100a620d45e48759050a0b0c15f82f3251e38f40a892531ea912a60128f0f0b4d06260c48053017640740f78c410952178468f85250a42577c01b8f2d11da07bc4f3824d0a7228ca257c9e913ce24f460084e9101629d4309836f0b12031c63544a9815e124a24ec7dd092b1a7ca0a8a748927313441a449189de12362c2857b0a4d116e57686e7163106260c48d1f1986014caef8a8a876f072c29643a195de48e459242418fde43220e1c45b0385062680e83b680a702ec029824125ca0d6c221833305ce0624449831483130dcc406818886c341bc083424180a61d0462088350102347c27995df14f60c6436f810680a7014c2f583151a3e0d8409795df0632330c04082a10bc2203c2d792e505ce1824233841903de0e0427486430742267c4cd8449088e231c6008a330f32358412044678dd608121e1cf0506b649443ad83f110ba41a42974053a03a0c5415080bb25ca0b9c404805306660d6c2218373031351a45d1405380a63104040841925ca0b9c18a812f05420a1418888350eb231343ab80ed015e0b0c15f82f306320624876801702720e0426281ef08ce110c8978bc90f3e0f0a233cf43141a283c50888c7044638248418647180e0cfc6b58e80878716449aa91db01b60dbc23385ab175e0732029c2a125ca0b9c4048315025e0c4405d8205063a0edc199835b1e0a110c235875706e62e8c6bd8933126224e4083891f1802382455086ad0102014c3048495011a18bc3dc876b061e22040f18c06876f31040e58835189a02bc246852b076e290a178c4590b09048e700862d058502ee177828505ba0bac18c95f101763c1403080af057d02ee16e82eb063211b4af88d1f050a02ec15f84910a5e14ac1ad84930886048c93081ca81770bac18c95f11a3e02ec41a805d189902fe36e820481770bac18c95f11a3e0a1416e835b0886363c05d852307d630f4091819b0fda0b5a05dc2eb063257c468f82dd08da149c1ad92a9020e02ec05f828505e21f246a982d7105a066c0388e0107860a842c28497098e197c18a84af05ce262c267838285e30d6c2218ca30666017416e82eb063211b495495f11a3e02ec05f82f105ce048c406837305920c542628ca51422284c70488990c8e0e742638269092e074c3d5819f033612f403884570f2511b63e5846c85e30a143f6846d1759048e173837305ce081424e82eb06324aa408380bf05e2048a24ec2eb063257cc0c194411aee02bc7958f0489230afc29783eb1e0911b6073819b1e69048e16e812305d60c6480e84ef0bc2072c1c18e390b0a0094a938839214d048e27785e1040a020414282dd057e1ca4295852f06b63c1471c8493004a169441681230ca627448c6928b093a0c0a222c7c5060e16220a7c80f0dea000c1888705029e1c1a214c1a709ca203c37a80030622235447d89c913121c1c07a85bd174d0ff61b98809109613b450581e3138a583a08dc6f507fa11dc21484430bb617ac0d384e51a321d642d7887900060c4408d84dd088a081402c831904ee1ea430985410ec231c44b7850882371bd41fe84770852110c68c8759041a17ac0d385db0b5e21e43d38761106e0c441c0811a888b13741c443fd8852110c1fe81070bb617ac0d384e51a321d642d783111e8e00bc0ae81850632055c13e82df06e60cd430982a5122a3112214cd190eb221e47b943fda2861d8c3ef86770bb617ac0d38d19041a16bc188811b08850f6e1f08fd6876b17544468992846f20b441882370b4a169c5e995e68767072c29543b188be16921c4c2050dd602021b5c44709050c6e336831b0e450c9e142926700e10c4e3e886930d22435a169c4590e4d09d62dd905484cb036c1318e7901c5098e23086910e41097e3478e1e82ef05dc0ce80d284b34fcc517800d09ee187c2d2425788be18a451781d083e31a2c3c381f084ab180c2d2422f845e1c82122c72128be08be22c8060845b13bc05380ff029507f642096ad0c8107ee43a84f683e3117c39041d1896213dc0e2c45f0387186c2d241b588b216920d9c0db00490696274880b0a921f745258d612382404c891419399422af20a6c5d709de42020a0c9e913b504d60438ae4826744344ff411b8c2613b2068d257065502563418b5526ba1aca03dc5af2296176a037c0670cee12a425289e30e1e09140a0833b06e604cc0cb40038e56000c09a806f00f6022c04a811b034e03441738873109a0bfa068c1070dae081420086030642359c10482a100123aa450688c70dca0c640e080ff01a2029c2198443015a38a430d80e307ea413404d411b829a046c173414d89f6025403783210e56000c09a8d670412041c1dc88730b7614fa08dc72b000604d4037808b1ace082404a86030542013c34b8107062220dc7548a0d1416231c608946f17ea081450484dd029a046c3298d050f6212447ed414d92ca1bca08dc1071d522834463946f040a1374190811b07f215147c9411b835e3aa450688c728de4a94102409580de0c84150872b000604d403d808b1ace)) (q (ReplayFast.packedGroup 6 0x24f48778f1b1a690d86127883f049a300449e880b0fba13a451983911166253c1ae91c10d7a4c6c80f90ef1a5d0d761d58d348397093c41f8acd23e61da440584e90396069214ac80b1802292c127883f049a24f451c8b19158e13a451990ef072222cc4a78295240e34bc58d4295849e0bf458e8f230812072e2248d3481fb0c1c06681fd00a60bbc3ee84fb102a305407e88ed13d2279c4f889f319023004704889903960a54000828d04520dbc422809726320b94afa831b868e0432114c1fd0bc2014c114925706be0fac297907d1c1a0e4a114c5e10926036c19540e981d2259c4c78dc30749072e18380fd052a07f40298c7d039507f62f0874103fa20d20e5c5e1194a21041b78761039608a4b0a42958bc20c1c87b884510820dbc3b081cb1f2208a63a0874d03fb15dc92b41cb851a481c266415581c646344d340fd8bc2014c30185a701b6124c1ae925707d63482066c053060e03f4277831d019a08a41c084ef09c2202c0aa820508860c541b98251125634b4083415589de0c7407382ef11da279c600824d149629d45198761285a0fe42008d992839033614a8307019a03f4102831d070240942708155141a231c68b836082ab13bc40580e7149629d4a3d836f13c20022066c30701fa039c81284ef10160c7402982ef11da279c600838128f629d41b7824d03961f2c51983f914961d844f88e0901d61f4c9df82db1b3244bc0aa819b0a060e84b09882728ca578436e80cd03f9072e4f08c9a80ff204c03f410d8c86420c1da40fd80a60c1c18e810d039603f4114cad305ce33e46558ae7165a2c8c77d8335102627a403f839681fb072c086838100a60c1c40582290e8203f40ab80810886131413e833506e63d0c7bd8a0b12f60c6a07ec2290e82072c405810d060e0c741c0805305de148c47689e913ce27c46408c01049a38246078a4b14ea50b49e4824f107e02ec7d2836500fe0a94154833301fa20d42d78d1f11d60834762436584f61f1413e91ed27fd08a60e5810d060e0c74029841105de148c47689e913ce30041268613149629d43a58769285a4f241c0880b1ac213a46fa849c8397072c2f0810d060e014c3a088351cfe12ac1b2822907860e0a0e5c5e1021a0c1c0e58490875f178468f835d05de30fc5258a750ec20dbc35b410d821a0a568de82e6821b04342f985f50bc216bc183831d00a6202c1d7820501020c542628303276647d41db8295025e0dbc70743af821a178468f835d0b5e0c1c18e82ef187e29d41b7880b149620fc47689e9127a13a42c480c717550a5683e89730529043618380530a921d0441a925706be04340408205051a47b4181410d8aee16ac18e82ef11da279c126810d16462be491c92071669043618e82ef11da279c600857714ea292c1b78761021a0eca0ffc69108ae1c82086c1cb021a41f44b98527024e38e42458437215207fc20983ae8aef1164012826584ca03849b6454980a60c1c2a4820505ce055c040831506060ecc048d3b30d1e1a343f7828d054220240558091189a0adc5c5836f05b606ac4d34549a37a0c1c1d9830700a60c7417788ed13ce30042a48a7506de292c3b0912f039641f4293828d06560cc492b835f104e122c706922f134d152618383b3060e014c2a2c1cb20fa14fe25485268a73036c2548382860f21b4183452395920c5e3738ac0860f0c1c18b87511475146e309869e8a072b04278c6e115950c1e43c85eb0ace0c1a18bc0532286224c18b84ef09e210461738157088611dc20844f1862e13bc21982ef0a0513b66b08638862f014c1c09143112617bc2f584ed05ce055c221847704fa0cd41b983171ef614bc71c84f089db10cc17784ed1c7213c4281d1bd11da279c60083812286224c2f78613108a50b437393c889e70e04309904689e3450c2f58053004a434451d81090eb20d92276c5eb0a5e17ac8688d8f1475133e2b188ec862f055c04e907d05c20a9c4888c0114ea0c5c42244ab822604242978e390049114e41a925720fa148c8c7902708a600341be8126893b43bc31c43c39c7247d4393430789ba4404335810f21a1016e405805b0a56039c309947a80b741f402d811306ba383403a405ba5424b8c02d807485e313bc0898109048312a4297415189de169c25492c481772c8c1b98ada80a74b94120901d02a23c1417881ef083217cc1e1846b06b60ccc02987dd017623b44f489e713e227cc267893d180209347048899060e1bd42558ae716460dc42748605025e3a042c18646860f30043ee85ef093a2cb45738b3b164619c427490910c0a235c22083070b1d127652583730ec220fc56d875709e1090680e81511e0a0bc41f585f307860d6c1998053017613bc297858508b21154038824103de1f7447689e7093a300426d8b2d0db635d226dc3730987504c34f449d93ce27cc6008899073657d496083ffa75a1a7a178d01d063a054478285f308d60d6c19980530176072c61e813905e223b424e86f513ce093460089e9127a0c743ee84cf07fe12ae52584c3095628ca24ec9e7049a300409c831d0fba133c24e83ff95ce2be459183710c0a4bbc6fa83ff0c7112761b789e10939133e4f389f31802226453a92c107350bc62f984ef09220bc429544c386ea0dcc5ae89410e29124627784910a55054602984c319860544142851b23da) (q (ReplayFast.packedGroup 6 0x530200ec01d00b61d440178053060e0bbc03f83ef196a3f4c3e487cf0fa21a2460a88ed13d232045ac8a7305f622c452382d6819b305425e407f819a0074017830705de016c06f87510fba305430288ed13ce3004126807f025a04fc3a8880b00eb292c03a876106a904b603f8c1511da279c1268c010c0a1d743ee8b3514822bc44058a4b00ea51ec27490131bea358492b882901ce22cc1f880f50ea901fe60a88ed13ce0934600860500fe04b43cc813fa4722be2096caf309d2345a03fcc1511da27c470489e7049a30044f48c810c0a1f7459a8a41165e2bc44058a4b0ed23e9403f8df51ac2323c459820d068e347c41a925707e203d41528bbb02ba496207ac27f110d037e017830707a5033600e805b0ea2014c18382ef0bc213bc0fe88350666495c1f8852f0a4e027429e8c6302ba3f4c2a2401d80a60c1c17787dd15a62b1c60180cd157e007461f808c803b033402d80530ea200bc2f084ef106a140c1f7801d1fa50336183805b00a61d446018ac715a600bc17787dd019a202c30484f1158232d43429615151d0336183805b00a61d440178acb158e2b4c17785e109de07f441a8acd06661b845608cb50fa204bc114836f1af500be029830705de1f7402d82910d061d445508f47014e057406f807d019a03d469d8251190200bc07f86bf1a5a27a468f80ab1f8223b207ac68305de1f745738adb0cae202c30488ed13ce300442087610fde494c3678f77061901f603e805a81bf016c1488751014e2a84341805315821bb455380ff0d7e34b40558ca90c7a438a066c751014e3d1c55086830522178427788352ad208cc17881091fda1dcc2d393370a2e17ea047c25b1419016e183805300b60ee4191808f01be0c440408443102609f406681070cde21ac0058ddf19ca000c15086030642128c2748b8d127e23ec62681ef12fa271c0768ec30d8203d206fc05b0016014c02d8323025a023c18382ef01be0ee2096c0cd00a60c1c047805b001617bc987815f027e27a4096810c827f3bec191412d864609f43d0410d8db62b7a06fcc1511da27a46408c0f13e622644f88e0913ce17bc3ee8b1915ba2c9c30284e904fa34ecaa59203027e2df40978d4d01bd033602d886b1bbe18c461a898b096a075a047c82500b501fe09685b7172d016e02d80cd165a014c6558cf915a62b9c183808f13d2320417383951a7627cc44c89f11c1210ac0d78b23064a01fc19a8a5109f62054097830b200a04346b483710c162e52066c05b00a60c1c06684ef0702056c0ab84431eb60c520adc38109de202c81280e70fa61f2c1778c15052a23b412889e7180221141b78d46819b014c066815700b6110c074c33506e620341838b8b06290336029830705de016c0668419182a23b44f489e71902300412680e909e629d45258c0f279202ec127883f101624f43ee8f4325de13a480990ef06ba34bc0d240e980a60c1c1778c1511da27cc44c89f11c12279c60089e9123e32043ee805b09f620542f080eb208e303c07487bf21ee203456e82e5072a04bc08640e980a60c1c1778c1511da27a402d87dd13ce300448f85e101d603344f88e0901d221149e4815b0db650720add1ed015a04e623083da81d7504c40680ea81d3178420c830700a613ec40a85ef0e9603ac422884101761da407440eb8c060214a0985a706e654fa02dc1cb00b60e04183902501ce13bc27087cf101603aca3d820114161d0449e8a2f268e11049d7858f018e5172075c307019a106417e805b204a0e0414a8081062213bc40580e702721f4c3e784fb00060a8423b80eb020e00247548a0d141626b44e286df0e0e1c1418c81dd0892066c0ad8b7d02ba250c92340eb819a016c27780e701d6005c3e587cf035215cc23486d12122495c5e4429589de202c073813909c20bbc60a88ed13d2279c49e8c01049a0e446b08a3316ba0d74000888280b7016c0e5c2e7165a4d2c048c1730a2901d6422884106de1d843a6405b860e016c18a808100a6055c18880cd0702131404881fd101616ac274874100ea28345058a13118e43cc49e8899051a481c08381cb056e07bc7798a3306ea34ba0e5cb990b5e347c414858903f20f9a03ac30717321d040fe880b00a62114420947b06de1d84146874d1daa495c1af882906c201d2048c05b060e13141c0808100a6055c17e80cd00060a8423b880903962834505893d138a0a5427490f301220dd414c844906d50a664048d350ed21c12048c05302ae072c50682a110120e0414a84e911f609ec8798a131132282c4e289ad00060c4417e841909f6024400487070e0a11244438b7d11ea250c5f589df0d520a6c14c839881230e040e58a0d00a6055c1508809052a13a48798a0b127a231c18384c5062a10640f793b30d1e1a3435e84e9054220241888a33152a161c2c785af018e024404d4295942622645088e09060e131418a805302ae0c4427d881503de0b84097828d04520dbc7798f530635072e1508809060e13141c0805302ae0c4417e8d61108a21041b7876100121da45ae828d045213a41b2897d03de1fbc51980fd87f2332417d82d480b703f4029830705de1f740668419182a16ac47689e913ce300453a8a4b052a072c1d7805b0e8220d492b835f06c30fac26c813708a614ba0e5c8ed13ce093460089e9127a0bf41b081ca86cb) (ReplayFast.packedGroup 6 0x21147c98adb06de0fe416a8cc90cca0bea09ec6130c1a00bc58e8b1902be00bc58c867121ee007457e813d04160bbca9d914e84674994979843a827b00bc30b801d227a2c6433890f715fa28e43ee88150466082c1778ac70392453c4f489e704f609fc61289c51802210c1b78375027a22a4459899301ea099c1e780a50ba64502105c02f04162c62119c02f0c2e007489e867121ee2bf451c87dd0ed622cc11982ef158e07248a789e904fe309425c4233805e082e37492a9156106d62f281b4840f00bc262411194223824009407b9f7a57aa017c01d00f60b9c0d3802f041602041859309228640740ab844304fa0dcc08881070cde1d0443c83e909c628347a6897d068e0c1a017c02f023700741a1402f80f60b9c00e81a72286110c0179309020e002408d8613029f1394150867706e62024001831107fa3eac42585bd0502282c4e2814e82370a84004811b000640740ab827d020e19dc1b9880907d2138c49089c71f564dd43828603018e1104280402f80f6450c22182a1040e0adc03d833504fa00740d384e505ce0dcc404811b10f20e04309802f01021d447a38f79106608cc1e384df0ec210a4425867f0cfa28345058e55123e24f4286830f0842078c1e5402f84fa0b9c1b988090ce20a7c3128fab005e0c6215bc07b0965081e03d844300f621e417382a1023643740408477203a055c00e81a7040e138c1638318853f19c4163410f98fe309449f829f0d51008e051802280f7043c03d820b137d01ee08782b70aba043c17b914302220adc105901d0dea1f74a4289e913ce27cc640891f18022264183831b16b618545ae88f300f60dcc279827d066a433c69d407b89ca309480e887915ba2afc5fd90ef0ebe01ea18dd41d15be2b2c3ec8bd9048654f2184c0a319ee318a17bc30b021d0ade105801d15fe376c00e820b15fe473442d420b8e8221e4184831a821f00740878b090a8600740878b0910f2082c3a8831b09ca450c57385ef16761f7480e8cab15a60cd415b8b350cee56aa15bc10f0416450c573901d15a60cd46558cf9003a2c2443c8751063613947bc83c712ed082e0878b2d26960244087c879021e1d4418d82f722860adc105433d9eba283218dc5db1059082e08782f722861d443ee8879003a2b5c580950b06e6534c5098899203a2b0ca9e82690dc23e04574410fa286043c105801d0b420ade3ee81d70a350a66b088a4a846f13942de95d680f716bc68c807b0a1208341e783ca821f450c80e820b0fba007408783432909043e43c85db203a0c6c4f38c010d3e180c11b84f71ace434400b8c4d0212043c280847908c90a562f787dd15ae2b0ca85837301ee534a105d01d0416450c14a82991e9608a49e4837306ba2afa14cc5ef0fde068c177822906de4f049e48671067a453a14ac01d15ae0dcc17782948417450c10385ef056e40747a585db21a20ccc105835f2791082e2f787dd04160d7c14c8adc86bf17bc1af867128a90d7e3748913229d082e56486e9154d081e0d185db10f220b410584dd0f2e1e8c65485fb0d1a081a15bd01d0fba21e400e8aff15ae2b0c1b980f71e861ba4a698603155a1d8415b435d866e1ba41ba84e510161f74510861322e227a44f38c0123020d943034355851a385a14ac29514e90d1e40586130982212c10287611a090c2e3a087730d160d1c3914309a03a1d0443c91430d0a0c2441683471cfe0c2c68c434790f22fec63b8982864b19c434d859b15c10c6e73f9172861b43f4564430b84664d1c39391ab08c50c1e43c85db17f50bde3a888790d0626f2105c8790bb620c44168c4d021e11e4333861f04150b96070861f0b4d0ade2ed82370f96097c27b429babe6060ca2081132c5230e453b4299a2e203dc4f484f5119a320448f8cec847b135c1f6823c852b283412ecc7501d70d0c476405f96ce03ac02f94f284b70b840ab423d88b2125a0a1c143032d08be1b7814a845321648b84105820a23320fecced1199075e4d18a0c839720246038ea30c260bda0d8c3cf01ea22ca0d2c9e92aea46920adc28d294d052e1468664827f187c006412d86fa06c2088c80d1add03ae5b3822e81d304443b840b78b7a4f8203ec4f71c6901d619593af0c36570c280405b89ee052a029c1471d7a262c26981d6805f1d841fc8cc8803b00bc00e8307073e016a017c05b005e014c3a3904e80a70074150801d00b600bc148810707de0b9c183831500a6055c3a88cb70f9e0b8409784c503de47cc5068a11122a38247578b58805f014c00e802f060e0b9c22180b702ad00be183801d062a0b9c01780e90c12202c02d807d020e4c243a382052472231c506807481d313bc0fe40df86e60cd413e82a524fa24441348c0117061eaa017c01d05ce00bc221805301d2055a017c01d05ce0814183805b0ea201f40838009054219dc4048003062a13148f987e31416138427489c50bc21b9438283190882029c07f82d0803b007402d802f245236f43a88d1f04663f4a017c307003a016c9148dbd0ea2439a00ec7dd00b60c1c0298751003a00bc1f78cb51fa61f3c11e85af14e610ac128825d00ff311c56d402f803a00bc03f937f060e0bbc06f89e702b1037e18383d30fba3004126808d280e2b7a03fc02f26fe014c183802f003a178427782ef0fba305447689e913ce247c60080eb1e86)))) (q (q (ReplayFast.packedGroup 6 0x79400dc5c3003501f63f78f470d0601f2042c00f05420b9c404802f003a0a2c0d383150622024434b808502ae081c9848107001219dc262821523e6138c5068a0b0fc63f4472a88c7138a14ec382840517d203d473d895d0b86112a042c00f054200bc00e828b034e0b9c18a80910ea21a5c1ad90a70b5e179c2f2806107be061402191a51276129c9848107001202741fa8677299a1314328849917d20ae2007c02f003a107c042802f003a003c5848b230b6209ba007c00f010a1f740488751005e0074041808f0b6237dc27289e913ce3094600850903721252047c01d005e02140078083105600bc00780bb10b20212041c7dd15fa2b5c047808c801f37dc041810f166a021400e8b09005e2c8c2d884e51676294417e87dd012227a400782c715a6181449e880f09ca161c0a584491f0d043e042801d01062c240178b230b62139404887511ef20f1c1778cbe81070bf404280910d2e069408781d701062cbc19e81ed8b6218244058889089e319c0a5899d13d2190c1c788ec82971394612814a810716c430484e510160a7c2d8860910161f744208d610ed2082c5ae88ed1506319c4f4894d0105075e0878085005e3e4419e8a4a821f02140d284e501221d44017801d1e8e1a0c7bc810f02160f1c17788ed13d2309499341a5810a202c3ee802f003a2bf4304810f2a160cf4420410f810a1824405828d0fba02443a8801d0d063de417788ed13ce3004444884106de1d842ba8560810b00bc00e841f012200bc0428b3b021e4f043a58ae10bde283407b8c75159a23b411982ed156d043e17e802f010a2c7400e8b03167629140488751040e1834597809705de2b344768c53201627a44f38407080a10046408c0115e625540878b5d11662adc47980f516d207b4a4d8cbc812f37bc8534085834a021433b80970fba024401781d7166a0cf415741d78f8219b43ee8751005e1fbc7a38f7900fa05741e382ef11da27a44f38c251902300428485af106a0ccc8818ad31c562b1a0d2c0850cee02441038b35010a19dc0488207005e19f433f87bb012e1f7498982ef11da279c600918109d9021604280970122075c59a82390bde48940d2823384661d4462894412be6309c3e78829056d08e6042809703ae2cd4017809105de23b44f3824d05be51bc57c9225021f1d4407f810f09ee4b6c11c862b13a2134c25d87ab004a09dc21d42df8c06043c91242c7a54e48920ebc0910fde3d1c341820700fa17bc0d2ccab05de453a042c0970fba02440178085034a0bbc47689e718020abc47689e9184a141c4f38c0110121f740eb8d611d5221045658769229e314c5ae827f0146139a0ebc6032626043c3068450834b024404b8085034a1f7401781d7055d0ade2bd8584855f136c1ff41a5812e02443a890a70b5e179c2f2806105de06140d288ec810b2024017801d0fde3d1c341807d02ba0bbc47689e913ce320460082070fba02144208f4308f6086e3b0907a810b021469d9412840f1a0c3f793b309ee06a46cb8f9524a5043e3a8821b01fe13da04bc01d161200bc04880972a16202457e87dd291e023c4204097803a2c240178afd0fba1fbc7a3868302ba01f41778ac311da27a44f38c81049a34ec56b93b309c213dc6cb860d1c3101f60be807c8123024404b82a1070200740178315034e16c427282e70c12043c09ecdc102ad043e0178315003a069c2d882e70c12044409e4097805e007420f8091003a069c271809105ce025c00481072612020423b82a1005e007414581a701fb202418a8311098a08548f98fd1141a282c72a88c7138a3da47c9960f0e0a10140a28f62812f0074017841f012200740d384e30702081c0488477054200bc00e828b0d7a0b9c4048081003a069c01782b702ae043c4be8a0b10823d0c04b876108860dbc14680fc821f0c5480588090622309464090ef021e3da41e783d5055e00144e086f105be028c77542b785ce2024040801d034e00bc09e8a0d118e23ec7c9827b07f21fbc95483190dd608146cb84f70faa0bd469f42078122081a117cc81184a36ac0518d2a827b3d0c04b822f0885024609e9371027a024214fca0d1416284472a893d1c1214242c38641074e111c2118474841716c4272880b108221147a18769071e181c3218c67133e267472a814b927a142c4a690d4827b052c00e85a11056052c09e89e71802082c5938ea91649082e00e802f027a052c4f38c010392168410586db165d082e4f88e0913ce27a460087dd101235842aa8c2509c60a7a0e4cb1d1d522c6a0a5c1c9045604f40e4820b056e2c9c40487dd003a279c6008f43012e210456e836f0ec2052c3ee89e718023d0c56e828d0aaa0b1a15bc1c9045607241058555027a00bc4f3824d18021f7415b874b1f260fe43738af30dd22adc0d18cef27f90bde8c080e8856f15543ee89e718023d0c00e88090ce2025c420836f0ec20adc17782c704f6453a163c9e7049a03f63f780fd1f250ade74b814b24110a7e7b486e704cf04bc35586468417072409e801d160600bc60a8df7003a2bfc40487dd13ce30047a18ca515ae0dbc14687ef0dd234c455641c9827a1f74017801d15fa43dc0e481d710810726017813d16322c743388761005e00743ee8c15227a082c17781c884171fbc01790f7003a2bf44f489e7127e3004126827b1e86) (ReplayFast.packedGroup 6 0x15b41de897080e705941524053803a1684017c00510d618c40298a8a80270f2c34d82a8801f21b40024007a03a01cc009800f003a069c262800507720c542d8807b050a1fb4435884d0ea24bcc003802e8027004c039407babe60a6c020809d040a19440834073801e020403981070bee003c00e81a7010200141dc901d062a16c42628073020e279410282f3050a00143f683b9003a21ac93283630bf2313426c87a70f024382039c00f000a18c418c838910d6014a02ac7ed0c420bfc4c58db6801f046c0078df6805f458413c81ad177e0b6a007c01d000a0ee441b90bb00e6003c4f88e09005e27a2007c005001e01541fd8b1b08a200141fd829b07a501ce02a800f003a2c0437186e1155a0a6c574405d8dc62ab202ac013001d00be61285b1005d004e3a8801280830a141798072805f30ac285400f800a002c80e80051bbe21ac30192650b5e003c6238b1880270014435884d028e01544c5400fa03a001443592650b5e377c301800f188e2c72007d01d001e001443592650b5e004c2f7800510d649942d7801d106e42ec6ef8603077200bc41586710fba27a44f389f3184a24f449f919311321d7c5fb85090a1616242c38445070a0f3c0788301088e220c398879116ba090c1778398805f001443592650b5e377c301807e802700740028ddf0c06311c57e400f850a001400e837f0cc9001600e802f000a004c007831505ce069c8e88156801f00bc00e841f002600bc002801d001e0bbc47689e9184a2c2459192d115a5003e00e8013005e0bbc47689e718021f74002800f0e821bd4405805d0d0a0104304888910820dbc3b08edd00f6020c03ec5b100f901ee14682c501a10106007801d005e1d04002801300ba1a1417788ed13d230943ee8afd09ca37ec0078685000a202c4f38c010e8200bc2d78ec700822104422876101762e4c76d925680bb0bbc03d8609188e1bd447687dd13ce3004046805d15fe2b0c5188609101627c470489e9190216dc2d980850f8a0e545c093d90c0d02163ee88ed13ce300404686f500ba2bfc4058609108235846ed88ed13ce1bd435e839101d101ee58c8afd05de23b4405861302be1f744f38c011082358437a86bd05ed004e1c08005003a01ec0d382e7005e0c542d886090026110c088808c8027001400e807b034e139401783150b620b9c304828506b6189c4cd801280f70bbc002801d00f62c240178b230b62139452d800f0e823fa44f48c250a120f1c5bf8005003a01ec584802f164616c452d84e51fd227a4612850913e2382449e89e714a21f7400786f5165a3da41e7808515ce204c8c986050b0e190424d8f64810b0074017807b000a2c245918a83013a0a141ad82bf05e63cb203ec60909ca202c4f489e713e2309449e8c011afa382400d85090b0e358430a83a7089901762d8860909ca1f744f38c0100b901ee177802f003a107c3ee8005001e1d0437a802f003a23b44f38c0100fa139403d8005005e23b44f38c01010a02ec53a4085800a23b4007874106b6429c2d784ae80fb279c60087dd15fa1824046809715ad01ee30485b11afa02340f6405d83da35f2020c613000b003c017801d000a01f421280410702094402e8442808301f4342874101fe59944f586b309ee44dcb2c818107c61afc22f85e701b220d40208dc500bf18f4315405d803a003c002807d084a00bc1778c1511da27c470489e7049a30044f48c81184a1f745738adb157e504c0428adf12aa2b5c03d8adf14524c8c23d801b0ad610145ae88b301ea27ac5c0815d143d0016007802f003a017c18a82e7034e01f42218373011e017c007807d08860204173802f003a017498481070cde1314048846b06e613d45088e09141a041c40681a7062a0c4420f83e909c6192c4958fd105021014002896d0609024602f82e7001e0174984807d088600bc1b984f51422382400e81a70e8253cc2d7801280bf003c4df800f00fa1f74017801d00be0dcc9e482ef010a043202fc0c70122017c00782ef0aaa01f447689e71802336c5b540c78122017c2aa800f00fa1f74017801d018e0bbc47689e913ce320448f8c01010a2b2c56f8335101a07f47a1408580fa1d043b9808504c602b48f684f7282611ec1fc8d98818f024402f8555001e01f4017805d15be0bbc3ee88ed13ce30049898f4280bb1d043b9868b14f61c842ce859700b9017e0178b19005e003c3ee807d15b602140af405da9e601740da87cf00bd0246007807d0fba00bc00e8aff15ae376c042c7410ee61a2c8e6872104a2116453d859729e501f63a0826500fa179422c8577145e13da03ed18f051a495c971832b065e13dc1be81f9001a018422f85e7036501060da85a70bce0182007c02f003a107c007802f062a00740d3807d0b621394173860901220a2c09e81a709ca0c542d882e70c120a844048285010a4c2408380090cee1e640a78ceb0082282c22180c7138a0d6c3348706810b069c27283150b621824150880906221d447a386831ef2042c1e384430a120dcc4b78c0118122494046862f08422e9c3dc876b0ed2063a03ec00f05ce00bc00e828b034e0c54048808508860dcc03e808f87ba055a03ec2e708860dcc1508809034e01f408380090cee2a045068a0b14222714704870703ce078c04787c502f1023e2628e5500fa041c1b981a7062a)) (q (ReplayFast.packedGroup 6 0x51c0a480b10e6e1ba454586990fde3eec20580ad13b628843f787730d161cac3ee89e918ea03e40f58e2115622aa41b781391a0105260028148805f13740174147800a013c5698ac9144a2b4437486e7154e2b048e681a3248a2b3432c80b1028e052c563815f13d23044a7488db1ffe1a94a978abf02020ccc603814f03ba16420afc22b158d053e02789e9138a40da0a5c005009e2b448e680b10cb22b340d19245144a004c27d86330aa2276c4fd89e906660d34a188c11138a3ffc2c8900d03ba11c43864147a4d6489a068cc0101a237b4525413989ba37c2096c4dd259103461268c010a9a13a453a8a4b17da093c0744023883e0342009c0050026008c18a820902ae069c2e296510e310346002804f062a0824262838c8027034457f80130dce2ba2068c0d105c6034400982e9062d0346002804f0046004c2ac80d1147a2cac9808b1915922bbc47689e9184a30448dd8fff103a206437a83511e9e0f44a8f40d18046004c2ac831711da27a460880d11372116a068c00500af1b9c57b401385de008c20f8005009e004c583802315fa2bfc5618a3111da03444f489e718ea002c6088c011612015ca97871d170213442da8d4906ea042c72f8b5d19622c02009c005009e008c096801316564c042948b188027008c20f804f000a008c09687dd11da27a460880130772002c272815324fe24fc04381468027013c01188ed13d232046088c25025a04e45b080570162052c009914e8297013c47689e9184a30445dc80570f8a09fc2d6869d0a1a46445db4139804604b409c8005164223b44f88e0913d230944f384190f8a3da4002804f16422d0460087dd262a35841334147800a013c13e953b15ca2a0c058829d13f5004e3e08675002504f6027914e827300140278b4111da279c60089e90fba4c549cf87951ac243bc49f9181075a18e2009c673007a004a096cac71fd20014568832304c22b4a08dc005009e082482286a88147013c28284fd225a1c62042c04f054e32bc41040238686001404281a702ae082401183b90016000c04384430682028c0244097800a09f43c74023810a055c17080228093013c6c24023800a013c0119309010a0204083866f034e055c1048049012e1ce41a8816d054a245c48889151742235c4ff86a909fe208204bc049010a008c04081a702ae00140278209025a0b9c98481070cde0c441f484e31fa2283449f88d7136625bc01e8b8116ba1dbc6b08843049614dc3634049800a013c0428081034e055c104804906a205b487889ff122a34ca024c08502ae008c002804f0622082404081a700921f1417381071fa204e2024c04f04fe1f140248bb90b9e029404b811a8273001413f87c505ce4c2404081a704120c442d681390a1a39544ff8e850b9a44d209cc0a3034d04b602783530b9e029445a4097809e0d4c2e780970a15046e6568d5c812f25e472a891b13fe0ab43538820810b021401185a0810b0014027808516561f7404b83b9001602c4011930f04ea0446002832304fa021c56e40978046025c5f0410d81b633fc1324097804604340428b2d1eaa10645928633000a150c5958cd105d227a44f393dd184a09341d480970cf219ec2d14097800a013c59581eb15ba30941d4854305d2138c0518d110b7616bc64093dd0fba24fc13f85a307463c1c301805b012e0a4c0ae8eec810b0434011804f0686043c17489db09c627a46128c11045e0ea48788084821f0014ac4410d80460c32085c7ef0ee61a2c3678681081606a405684f723d9008e072802281e34be407140d1800a03c2047c5a508c2016a011c00507020d0c3198023062208240408157034e0b9c1a58ebb05c2028c221808f0e56000c8e68773240e0c642658daf09ee2464617919a811f013c05182e106963be48ba89ff04fe395448a916d0752472c2e785ac8047023c8e68a15009e023c06891cd06860bbc47689e91902304461280231772042c59690bb06960c22085c34305de23b44f48c251902473401182fb000231d454587730d161fbc367840b015a0b541b78d48804700140118b2a81a3001402787730d1647341a182ef11da00044f9889913d230444f387ef15a22b245698ac31c822a9c54594e917ea46049ee8d3d0d9e39bc11d86810816399c30081a9066604b4a18408f800a0bbc1c08343011e034404b80f1960e0d2c20140d182e63cb204bc34305de23b44f48c11012e031e0588ef8812f0014027834305de23b44f48c11012200044f9889913ce30046408c25167249fc9cf95d127de460449f80a323960f5c0d881cb06ea4522048c005009e2cac0588b60804700141a193bd00464fba047c005009e0d0c17788ed0002279c60089e918222b445648acd15a62b0ca7491811e250216324827f0b59013e002804e81072aa43718ade80ff094455f407bad222c62029c60d18a645c41fc89e71b261b3a017c567087d00761dd81b2801f0ec42d380e10019001e2778138800b003c0028dbd2452045c00580070772007443685f910a639fa007c005001e00bc00e800706460ee418a81a70b6213146d4402f801e007420f8005001e001c1778053064600bc1dc88ed13d230949688b18805f014c00782ef005e23b44f3824d13d21f740028007064630941dc823717ee13940058ddf1c76214c30185ef127e09f4a9d8adf0b62) (q (ReplayFast.packedGroup 6 0x3ffa1afc00529610d760278a9686b7013c8a34353809e2d6a1a8c00524bd0d1e0279180867b013c789432f800a11ba192c00508b90c6e027905c862f013c6b0430f800a4132186c005273d0c2e00291f88613013c9014307809e1e22182c04f2c1d0c06027947a85ef001451142f5809e0fa2176c0052ba10ba6027892a85c7013c85542e1809e2ee216fc00524e90b6e002931485a300149ad42c7800a4fd2162c00527dd0ae60029418856f013ca1942af800a4f12156c00526810a7e02787d8853b013c716429b809e34d214cc04f17e90a2e027839084eb013c7244271809e18ea137c04f2235099602790d884c7013c879425f809e43c212ac04f13f5094e02790d4849f013c5b0424b809e3f42122c04f19d908e60278c6e846f013c4754235809e23ea119c04f11ad08be0278bd88457013c6524215800a2932105c04f108108260278842840f013c2c441fd809e1c320f8c04f0b0d07b60028b3883cf013c42241e5800a08d20ebc0050411072e0028ad08377001458341a5800a2cca0d1c0051641061e0028b4082e7001457b4165809e1c3a0acc00506cd054e002836c828f00145954135809e2062099c04f0e0d0446027870481bf013c40d40c7809e2082056c005157502460028ae480af1ce47414027800a013c013805715922cac3ee80910772002c088930f016204cc5b04091800a013c0138057164a2b245958013165a02b40639611261e2c9c0588091140227e44e48c010e0a0a64754844109de175c12a40c780ae031c4f484ce818f001437a8057015a18cc5958b2d004e2c94564801309f6133c023c04f18221c6477c847f03d624f44f38c01049a43645ad8b5d1282256c4b1873b008e17442a88714815b0014027805716564cfc58c8b2d004e2c945648a3d182a4c0ca26851d0f1227ec16089f30b923d3c44c812f12fd015e0028027015a015c1dc83230db62ccc00580b10b71015e36d80568183177c3a1857680af015c0568027002613ec5658b35009e290458d87dd2626305447689e913ce27c463a8c7f182232046008e091d1a54bc8788d61114e301c4a380c10f821f142758d6b02ca0a9437395bd07b223ac40b86a88183013ca4b40ad804e02b419186db000a013c599800b01620d2c2ad89fa815b1b6c0138057166a03044f480ac8183013c0138acb06962904319801309f630440f586a521e23be489a8adf165e1cac39b85af018213bc5a982e5021a15dc076936d0b4e0914030861b0fa2468c88340c1804e2b2c608834b0d4a1f742a889db01d2279a056c55b11d9015e00280272b1100d600280571671009e01a80c1004e053c05640c181ca009a056c04f0772002c0a94035800a009c19183b90fba002c93f8b39006a3a3c27488ed00af279caa58134806b00140058b3924fe0ee43ee8bdb15ca13a4aa589e713b5009e01381731e5a009e06f8147030e00d40138b1902b23bea013c005009e2cac99f81470026175c02b8aef0a9a23b44fd89e90e5602c40f5802715b9015e00980c100ad00d60c380df028e00d405691cd018d001e00387730d1613bc12282c509962a8a063cc1511da27a460880c6831f305456d8c0f0a3a47343a540ad802602b406084ef0bae0b94871818e8183069400940ad8026051ca188057239a013c058881b13f6281444c86e715aa50b43ed80c12585015e2b384dd086a175c27787ef03464734056805721c632a4246895880af187c9b18662806b00140c381470376015c027800516421f7420c93151d1e3bec4f389f1239a30047048b3910821da46f68967006906ee0a380df030e06bc02581b9802613bc2eb82e521c6063c0d2d1cd0ace137421a84ef0bae0b9487187ef04be038c29f404b800a013c52687dd15ca4f1413e833501ee23347a18c6f049254f41cd8243095a23fc13880470096465c830820e831f1fbc6548cc904be1a3485882d0830f001402780df028e004c0c78b2b15664cfc0c38b6113f627fc502853d122a226454581b9182a057e27784dd086a481c2eb84ef0fde06940af41b995ba4f24a9e81bb1a75061e0028b2b030e08d40da4187800a061c595418f800a037c0a3818f046a05240da8c1511da27a46088ef8836b1cac058868b03631dcc0d6c72318b61ea41298278831f051c0098149030e2a2c2eb84ef09ba159c21a815f02161fbc0c781a58952038407190e30d1e222a0c7c04f0fba4954a18881b13fe27e448a8c010dd20cdc1928aa92a9614cc7a141878e5602c454581798d161dcc39184dd1a0a1eac0f98fdc8233046432a85a6804f1dcc0f88263004e132c09f805a82bf00dc017415993d230448e6809081bf037c0b989db02b2037c0a3815f13d1059e1b7835482bf30440278b61239a02c2074c04f180213a43098a4b07223584074415981be276c4f38005180229d41b78355278903e64f384e90c26416c6be40df828e03e45968ab301be00145958ef9153a27fa0a7c9ff18ea056206fc005009e2cac51e86bd0fba1cac05886f5151613a4309814f09ba037c0af847f08e642f438c40df99f62acc106816704f2037c0138adc82bf013c30984e91e9e3b342e08186829f001430984e916561f7458c8c150b6a23b46be89e681f314540a380f902923be44ff8c751721052e106816d23964844881809d139a1aa209cc7dd0d9637b41ba8ef681f3) (ReplayFast.packedGroup 6 0x3c0c9800f003602f2042c6e30159017602e8b00801f009c00781d702ae0b9c18a8949034d003e013800f030e2c8c03ec30b15a6296c183400f835e009c03e801b16362b1c57e81a314720d2c20f88ed060e09544f489ef13ce31d42e685cf182227144db8c011a920d4c1b7800f1f222c740e4867700a23f0c19e8d1311c212944f1952902c9003e0d18afd158e0c1c2dd88ed13ce09344f48c811822173c2e685af0696095451c80070d2e1bd40868f4f28ba463c36984f7001e44f409e86030a7609fc697401b800e009c34b841f11da27a44f389f1180209347048085014606941a98c2505b60c34a37801b04cd028e13088ec810b23b44f9889913d2304456181bb14620db4127871d0a3a17247a7812f05f101f60d7807d16362b1c57e81a3147202ec56d953b1d5a07ac794893313d2085c43f80a311d901f60d7807d029623b44f489e7182230040398495010a017a0a5c5550a6a06ec58081b7052901f60d786f5083e23b44f48c1100e6017c03e80858096171415b405f837607ac56b4027800e02140eb815705ce0c54083802704a2110c0f2814b062a055c0eb86850e7e32d431a8205063a1ddc3bc840107ea1c24086945d00bd0556342873f196a1202013c107062a0b9c0eb81e5013e110c013814b8542000c45140278d0a1cfc65a8026813f075c0f58373141608aa042c0850326021412880070106305447689e7017a300460a80b9013e052c5208acb0a3a2cba05cc1e50172039c8128300817318d43b08779041608bc301860906de003c060810d237e02e20a5c6e323e62ada092c5e300c102f62288b1a810b001c0f2808515a6072c5638ef10ec218d48754085982a23b44f48c11000e02140c38b2303d61c641278ae70b5e16d4395822d09de03fc053828d01c6009425d862b024a0c3c04d4085982a23b44f3824d180207940d78007010a02f40d181a506be027c6d88027009502f60428c1511da279c60089e91822079400381eb017a0794146802726b20f4c1b79135049e16bc2da872b045a03fc0538154804f0a34342873f0c6e009c35a862301fe029c1f887cb03024db403080ab0c7902f615c87c70985021660a88ed13ce30044f4800707de18dc042809f834a0b6c75481ec810b0fbc31b8c1103d6093c261872b051a0fbc0f28cb514be348410581e70ec20dbc7c1836b1d6a071c1584073958e072c55f9431085e0ada015c6e102e5009e39f8c8901fe039a009c0db0bc612a2003c0070026009c0728320804f0e04009c0070056039401381d7079200ac005808b0542055c04b800710e60ee404083110026041c36f83190dba081426e85671cda0bfc3308fc50b5e083413b87af0ec20212029c087088500ae039802705ce001c0ab808103ae0c4400983c900a6110c04f831902d61bac102856702be184c05e800308ee093c4ff89f9135a245460089250d5236bc5ba802a817b159c3f7868b0ee61a04a2f81a924220aaa04fc0270622075c04081570792014c2218007239a06e4001861302ce5532042c0c7010a27fc500809f122a2724152819917ad01ce0038013004e020408386dd040a159c36f82e702ae075c0c583c9017a000c15080090252093c5ea89ff13f226b448a8c010296082c54084a5018a09fc03940bd83ae0f240ab82e70632159c0c58443020e0c4408b84e90c2605b40b1824f2a9a27fc4fc8a0506ea26b448a88c704c6300444c84c9029623fc6978d69017a28ca0c5c1d70622014a0b6c44305ce075c2d792110e360c943a281f913f21d843b6876f0e4a2494220829a82c7045c146872b02c601e41be836b0a620f841f58463145e039c06ec0dd0135058e26e872b26da132c3d582770555045e27785d701df0b9408681c52455014e13e81eb06e624cc50584f52306082479484ad048605ac0b68e12800f009c18a81d7000e0ee42da81570102014c005836113fe27e448a892505421edc18a81d7077216d418884c50316081c043844317de03240b6819880a7009c18a81d7000e0ee42da81570016000c23b809709d20a72003c38103ca009c0eb83c905ce0c540ab8081002603bc0038013004e020417381e501de075c1e4831502ae13ec2628f4303ce0c5c105844306de1d8410c824f13fe28044fc8a05135a24544e4889900a60a8423b87691bda2d744a188f306aa0c640b586eb0d520a944ef827f03fa2fac4fe405384161d840f3836f0d7a1bd434583010aea014c02f40ef83ae0f2418a81570622041c36f80ef1416284c608889904be0e34acd40ef820e1b7c18c81d7062a055c18884c51e86079c105844306de1d840048d8901de017c2da854b02c5017e073828d0182043418791070656018408b800f004a118422f805e800f282c60881eb06ca037c38c844305421cac2da838f051a001a10cc72b0432000a1c7c7730d16188a1c6c25f2a5e1c745c040538b6a13a46be404f809e014a133c04f04cd0e1602784a08707013c2fe406f809e01ba1bfc04f0ec900160028794807f001401f4011800a0042160c04f05810a8e02782a2844f0014113418b800a062a043c005010d04a6002812880c7001403140b5800a02d20e3c005038d083e027820e86e3013c3554249809e092207bc04f01ed0db600284d086d7001475f4367809e154a17cc04f05f10d96002848e86c7013c6f14361809e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c31980072862028c21988ed04aa27a44f38c750e56304464081eb049a50d46078ad51a923f241ba815d1b720a9401087c517da2202051d431000e0a441a188ed13d207ac0858a2915ae2b849ee854322e209544f38c750e6a0d1c742407d8dda02b2028d37d11d9004e0078007002601f417e805103ae055c1738107034e0a3403782a10006002433b824f13fe28044fc82f51392300413f830504ca082406281dd06de0834194833101b6054a037c28d0d0a1cfc08682571cd60fd4006910728ba12c427b82e480d330444e28135022216bc081405180fa004c00780070d2e014459a8b09030e2944569834b217603cc2a19171060e09544f489f30b5e173c640889900d22cec39a8a092342237413f8eed0dc605c2034c72b0d2e1bd4342825704b239ac7a7845908c20034106821d0c3e01841b7933d00b5014603e8013001e01445128ac303962b2c720854322e227a44f389f3184a3044600889906b60d4c69e820d069a12c412a8735043a2b341b7810d014a03ba028c013001e001c0518051148206945978b0106964f742a1917104aa27a44f38c750e6a30441a38e6f1a910146028821503760c3417b81ed22e2092c33b89ef13ce04f44db8c0104fe0d4c69780690dc6278c473814280a31a5c055917113d227bc4f389f318ea30946088c81138a26dc60088990a0e0b84127871908fe029c3b180511d5228247e18485182623c403740ab8c6628c458180eb069627a44f389f31822300444c824f0e320144132835308fe01a45a9890701f61b8c6b440a79e9e087c77640a380fa004c00780070d0a1cfc08682571cd600340518a41034a2c042a19171060e31d42d78d4905ca0dbc052d45d09ed028e00780070026028c0dd917113d2309417b80070e7e1a146ab82c481471a5c37a80a5014645c2052c633008e03aa051c9e9184a1f9c1d44047808e27a203ec01300fa0cb40c3407d802601f40ab81a7088602360eb83111d7501f6009807d039606ec04882af22e20cd407b89e91e862334640891f048901f6a18807d144a2b0c5658abf1c820dcc2a1917105c609544f389f3180222641bb821d1a7901f604681eb00f90236a18932315be28a456b93dd0a8645c4125825513d231d4742821f17c501f64f480ea808707ac61d4013801e001c36b801303ae055c1738107040a0f2402181170542000c20080df13fe27e45028915136a300444c89e30dca099411f813a8087075c00381570622110c13e837303d63ca4505815d119a307c0044013801e001c36b937f001e001c36b801300e6140c08b86d700fa010c4f88c7b13d2304427d863308660004046809f8dc61b84555408d95e22cbc55a80510e32093c23f841716a501f62eb84ef05ca1b5c21988ed13ce300408b807d1432036c17885a70c36056c006407d8bae13bc172822d01fe029c301861b01c6082c00681510ec23e0a009c00f000e1b5c03e804313d2279c4f98c11123e300444c8013144a072c55f8ac1286250d406f83730a9a45fc23f82e300ff083c1cc4013802601ca03ec159000e1b5c0d7807d086623b44f38c0100fe43aca68407f8026012a03ec5d709de1a1439f863701fe029c1f886bf0156036408c852a80e700ac0d2404391da147c2a69052804f10cc476801393d207aca60400f8702004c0eb804300260c5417380270c12075c2da8007001e1a0c55082910792079403f8324804f004c0eb802700870f24011c023034d009e009831505ce055c003800f09de027c02184428027004c56381a3004e01cc57e85bb083e0c1a039c013001e001c1488aed00e61bb45584073800e003c01380131646423406640278026068c563834b164628e4013841f15fa23b4183825513d2279c63a85cf190238841ba834711020082013c0131646003c00384ef004e09440218ada804f001c14881a30aca052a009c00f002601cc013807d030d009e3048027039606ec7f48555150616c44f489e713e2029449e8c011c12094c04682370196319c30340738026003c003829100e6061c5698af90b6a157c1834073800e003c1488aa100260794341860900e605cc2af88ed13ce3004105807f8ec21fbc79d8575227e4baa039c00f0026009e35e85b5182a23b44f480f9077d004e013841f0172003c01380070d06028c0078027083e23b400981e5000e1a0c03989e91822093c39581b100fe1714a2c8a310a3901fe130836c804f004c003800f0d0613bc03f802727664dba03fc4ef04a21a0c9d98090804f001c0078013003613bc3418c152766094403f8a290a3a2b82009c013083e009c05cc18706160c1c56940278026001c0078683004e028e05181ba804f009c039c38b1585009e20f88ed13d201cc00391cd083e23b44f48c110d0632a41468b55004e438c744871b01c24652039cc11056e01cc2e2805e8027001c007868315420a4427786bf0172061c56991cd15f20d2c2af825511da1cac4f48f7903d6004c57340b9800e003c14881af0172072c2b2804a8173001c0078aa10d061afc2f184ef0522305447689e71802052c05c85388297305447689e7180227a46408c1100e607ac0c740bb9f86301c2df8134802f1fbc0709009002e0d22051c7ef009d009e2e2945914622294778401b9c1627dc4cb400f804e003c0eb82e7062a069c2e283c9007e00242628de8801f) (ReplayFast.packedGroup 6 0x31c4ff89f9122a249415282a71532011200bc3210027001419183b9000e004c00b877b0fd61a0c97583f9005a075c18a80330e11005e00981d707920014005800305420c8c04b83b9020e19dc274823313f2037a009c005000e004c00b80358d0600b6439877b0fd61e2c602885e804f1dec43983f709ba3af416c8f32802f001400b81a50dc600440564017800a0c8c00583b9000e009c1a18063002d009e00980050646001c36b800b010e009a00bc043002d004e002800b0772001c009877b0fd64bac1fc8c1511da279c126802d25de068a016cc1511da27a4031802c80270014191800b0772001c60a88ed006a018c0094035877207b40d284e90cee00d2025ca191dbe0182019c41f05220c7200dc09f156a1bb4578401393d232040f58c0f15b62b84007c6050ee900161c0800f000a004c003801b05fa0a341a1804b05f6017c019818705ce2b4c0538b0880671fbc274807303ae055c1028319034e00cc24485bb0d720d9c4fc40738ff6489a02fc28d0fde1a0c010837d05a9012e14682828057292c10d8a328043438c025401b801e004c1a1801b141a017c63a808d11da008200dc343003613cc03c802b00e502360098005000e2d541fc800f0686006c9fe836f039901e61578a7480370b9c00d8ad280bf28345058c751822017c03c81d705ee223a03cc5bb2869017e02f8ac280e7110c0ab8cb3034d003e00287ef00e60a34007837d0449003e00380050d06003c3f7807306f20a44837828d1542438c006925325d613540d4840f210e1f340304073800e0014148800f086641bc3f78aa10d0601cc35f8ca916aa17b43b0877d21c602549ae81310faa1cac4ba852f19c609ec301809d02ba01e4506904704160c6c0c34079922a31d4154878480e70a4434187ef20de2f149a187d48043055c0108442808f449438d402b808623b40468ad6800b004c0078007005600140eb815705ce041c1e480470d0a1cfc30984e900e6069c2dd817b09121d844fc8721124a11040f8407385ce13a4309873f0d0a0bf436b8205080210cc714824b039a25f44638375127a2834525829b0ec241fa023c1070622075c1508003001219dc1278a0113f2272460083050ade04447548a81048e11242bc88b301ea160200ecb8704150016009800f0c66001c34b800500e6140c00e937d11da0c1c4f485bb0132011c584401da6fe0d2c00e8a4115e2147c476830704aa279c2e080e901a23f0a00ec4fb0c661a5c2198046800b004c00780070d2e106436b84e9000a2b4c0e58acb158616ec30993dd0452150c8a08c5306ea0072002c6d7000a061c0518b08800b1b5c27480ab042a069417b81bb0c2608a4125800500f20dd420286c5116603d409e40ab8dae02ac0518b0081571b5c05585bb06860c1a055c6d70c661a5c1a1804791da3ff43b18046811b02344f440a78b760c1a052c47d069a3d3a051c5bb0aba0c1a04ccd0b1601023661291b480f345c460d820a805700ac22181d702ae07ac4be810705ce004c00780990886075c0ab834104fa001c36b861d034d00ae007800700562cd40c386e115f21b5c196402b811a0694015808d039601e419a827d001e001c36b914d0375023603c8013001e50c40468acb0f7a0dcc00384dd0dae2b0c2dd919f286e28143b090eb11321cfc8988398811b01e400981eb141601ba03cc013001e530400386d7002d01be1b98a748043069c0eb911319650076125840510c1006e0c38ae7161207ac118401781222b5c2dd855d0169004e007800700261a0c010808d003601e430f80e1051a01bc1fa8017220e0294258801c811b004c01081d702ae110c0f582e701461fbc003808d00f2282c13e83110d060dcc4668f290ec2057443886ce811b110c14881a7011a0b9a051c02103ae055c22182e70622001c009800f0146029c2eb8ebb034d029e00990e3000e1a0c0078575014a003400386830c361fbc13585a48147438c341804b8fde4a72010c00700261a0c00780210036187c070804b014a0b9427c85d72a5a12c2025c0e10c3e01e400384dd05220d0c47689e9184a304400e85af0bb2177425882ed0e36286419981f509ee13e4025803702f210e4232404b84ee060467d8dcd0d750076070861f0d060b9428087cb09ee0f0489b8e910e7e05dc0bc401ba1c6006c052801d0bae17742588a1901560334006401d8036438c05c868309aa186c05185a71542036c84380608037438c34184dd003a029c00d401d8f9615cc062401b89ba438c341801d006e10e489b801b210e018406d81b30096169a00ec29121c6036400681a12d1e1cfc50c875300390366922861b0386067402d40cd84e61ea432e87aa818b1f2c97c84f68173438c3418575001902ae34184d50c36029405180a7a10e12c2052c4f703520752051c6830b4e169406d95668097186c23240218042061c5698ae703d60502010c013001e18cc0038697004228940e58abf28620dcc02584fb052210cc476825513d227cc1718c11113250d410e847f16a5012e1b981cb144a2b0c9ee854322e209544f489e713e60b8c6128c111132012c10e8f4e809730040e581f7144a2b0c72093dd068e0d6c69e8cbb0ed63bda010c0130d7a008410a8091055e012c19a80f7119a09f411c82492a7a09b4137829f0aa223b44f48c810612353c6cf4021801e)) (q (ReplayFast.packedGroup 6 0xeec033408380a2003c037c0430291017e6038cbb05650146022805f001e01bc1dc80c500a227a4608811f010501be062805f01564df447689e9182201bc041c083026901be007808d0e563de41e3800f00be023405580c50d06029c270937d00dd02ae002808d00be0314055800e818f010400240c5800a023400780951542018405780c7018a001406f83330512341a063c005001e02343958fc902fa341a062c9ff18ea10c447640b9a0c62af205ac00501574a0c0ca40a988620012053c0050fde38d2046c08d0162017c053843304a9029e19d8a64805b170401640a38fba03a2046c05f15164734007406f91da02344f38c0100dd027e00286830fde026c27b81a902fa4ba4389854e813729ec0024077800a13dc0ba8f2480bf0014007805f00ee455c1fb4095800a1a0c808408d91da27a46128c110a1250e419d8ad6810716ec5d94077800a017c26e800f0fba1fbc0218019068600dc47689e913ce30946088c0101061a0c31f9011226e10e4010857300c2119403b8279010a13a403781350e563de43d583c70ec21424a698b0880df16ec584806f15ad0216258861f01a9020e007805f00320d0c47689e91822020c05882551cee02146d98ae6810b23b44f48c25012a279c6088db318022b5c56e94e9068e0cf2041c01900861fbc345877300fe020c09a872b0259020e2dd8a1480ff00143f7868103521a2c0108fbb0816010c14284f70c3e1c7c0bc85a70136045467f4019800a010c14287ef09ba159c01b802f003221a403c92110a321494a1492350faa1b243d54079800a159c14287ef09ba01b434781a925f24d8c3318c0513c1018e00284dd0ace10d414287ef0d161a0401081a900da039c038863d242233fca148cfa80bf0114007805f0772047c0a7820280bf00140f2800f0fba1fbc02f8c1511da27a44f38c25182230041ae872b00c63c2434180411ef240441e394a32616109c15c80678ec24baa031c68b0ee647342ba87a914ce09e202fc1e5001e1f741488c1511da27a44f389f118223004704800100be3c7c05880df1cee04046d98ae715b6504c56e94e90572172418b87692b79017e00287ef0d161dcc8e686811f7615d40d4840b256a039c038842d084e14b2021d2a90009004606485bd06724712007c00f034a021400780110085003e021800f00be015400d405f801e017c02183b90dae0d0c03180670dc62b7c58088ed06764ac2033caad155216ec7df882a80c7010c02a800f800a017c007801b030607042b8944105be1a1c15683f3184d003e02f804300160ee40318c1511da27a4608822700021b8c558800f156d018e00285712be6510417982ad0226354c030898b04ee1e0426981e080bf010c00580b100be1b6c56f833b0ab6095202fc00b01622b7419d856304a90156002805510e60472021c0430122017c0318187034a021400287dd186e0d0c16880b880c7010c02f8005034a070404240438086017c0318b3515ce0cec0558b09233e09744ff40638086017c031941d014e019c1148b0080cf00140e086d70035018e021806300f201fc03380ea80ff001402f804300f22b5c04185bb28820ccc2ae804680f30014021805f0382020c0db86e3013e1b5c558406786e627a44f389f300f2304460088991b66224430a8a8106ee087423f950480c70014021805f0d2e1bd461b80630106019c37191711559019e1b9833b13d227cc03c8c111132467c6d9889114620232031c00500be1cfc3428cb52195010e02f80a3016a010c573833b1612294459a86330fba01fc59d8677217645c42a1813d13d227bc4f38255050230444db824d00c63f0c47088b9070a1014629861900ce404c36386e3032d01fe0028b35186e001c04f404381461f740218a4115be5074580833b22e24f742a1917f13d2279c4f98079123e300444c807e8087001405187dd0dc2010c9be94c121960312021c6e3016a028c02f87dd000e010c5568aa928ca0412021c005000e060c17994412be63c9416f86bb06860ccc05980470b5e12a2003c00509ba1a1439f80430c6e155c06786b507c601840be80a909ee074431e800d03e6001a062d6130173492447640b5814602d45738b2306a22c247df8fe8816b0794051805f014e00143ee8c1511da27a44f38c1118020d7415c872b0ec21d8c3a58685186e06b2051c0050146017c0a681c10035028e02f80a3166a02ae00281c12449028e05180a78fba2b7ca0e8b1b067610bc1388f6e8147017c0f287dd182a23b44f38c0105721d843b186350e9502666138004812f4af400240958a0e28c202fc07326e2017c59284cf279228f456e89e913ce27cc03c8c11180222649c98db31502023610e847f1e9d017e3ee86db14822b7ca0e833b00be2c042a1917104aa279c4f9807900ae300444c826f0731017e19d8a4109f6017c2ad863313b6489c023825500f21ce439b8b5280f30dcc1714073821e051a036c0050ace3382031c5cf068a1c6a02fc33b163610bc6484045852e0012021c5d90e9208f2019c60300d100b62df8b76802f1a0c0f4401385ca07140064005800a0bbc12d40078e7e4db43d54005800e00141dc800b0646004c3eb87b70f721f741508003002e1af43bd86830ad24bac0438f3b00da110c01688730d860e1c16582cf07ee0da4358402d83ae0d0418a84c50b6a) (q (ReplayFast.packedGroup 6 0xbc43483c707d601e408985af0a4a393c04f810313fe158c0ae89ad066e19c4354401f803e0054177801b004f305404f85b500f5007e00d8005001e029c00d82ef0b5e175c60a809e8037005428a801b06862854177806511da013c4f886e91c124c0498186d88037034c002401580860016007812b002a003c00281a50dc61b84056815302e5001603880150d2e0264177801b00ba001427285bb004e064c02588ed1a22011c4f489e7003e0d3c6128c1118020292025c55d00b9009e0078685029e1cfc89b8ea51cd61ad413c811300c203a401380d7001a0df45d54005813201c402e801b05de005400780fb015e020c046804b068623b44f48c251822024409a810302ae1cac002807301c5012e00781130bb2012a046c00f00ba006c00a80fb017a107c7f489e9184a304438d813506661cac039808d0123003c07d809d0166144400283c702a1020e00780fb0d0a053c39f810d012244dc75284f701060182057c00f00ba006c177801501f616bc2e280bd00260d0c47689e9184a02bc025810302ae001406d80e3143201ca025c4dd006e003c08980f700961d4c4ec80e900e6528c329805a815f003c1a1801301f6027405980af01de00142708fb702a102be079804a8133026403880af0d2a16ec27280152226050c04e817e815f00540a9800e8133005403880988097003c07b80f500950266007814902861f3c04bc68701660262046c1570206038c075811e80e71a1c7524071802a003c049801b07de1b5c05e8025051e00ce2778158804b02bc0a68a19012d005603980150b420bbc01280330772002c2dd809e806700941778073002a16849b888ed13d2279c6088c01000200cc03280b104aa0d1c03886db164e0d3419e4071804a01cc17788ed13ce4dc400a85a1006627a460880650002033a032c8ed000227a46088c25001e1bd400985bb20a2467c88b80b708fa1a841108f4e80670094177807311da00044f48c11184a4dc400a85a1011a0d8402381350dea08849ee8d1d06b61a847a74015801e04ac00a40258ac61b6c2ad401597c2003c7aa80d1025a03ec01280b105de05dc60a8255066603fc057806108d623b44f48c1106c2040408c80d500e2279c600846d0fba0014032801501b24dc401986030c560c5c36d849929d2323a012c0251eaa2f84007813101f6034404d846d02ee07942d580bb023203fc057807119fe01841f081ff08ae136424b87b10a42073c21e40bb801e03ec08980f50e86136409b87a726da0df40ef80bb00e2037205dc00f0226115c393831f024d00ae3f781bb0aba061c007802b021d02660b580f51432058c04c40a58176029458140a3812a2a8403080ed01521af460080a3017704e405d8fc30199043e34180fb021e13dc07481a9028e365c5f2812324a603d4744832a822f031c3f786830ee618fc31b85130d9d02962dd919f222e029482840d98bbe11542d2409982a6026467884a8812703640499029143202bc08b415982ea14ba05bc4e50aba02da095c00b010d004e00980f701f604342c9801280eb03ec03a40ef81f6529c02085a681a7003c07d868b0fde059410081a90256062406980ef0b2104568af8110814f13bc3f780a702b6057c34680e30481009600780250229048e07092451c8e4cec20580e280674c3c0588b25165a2c9c98d80331d51045607d84ef018204340898f11065643b408a82cd0245023e27780fb01a2026c0ac80ff02da023c05781671db201841f284571e3a0f14315806d082905de9088050804b13bc00780fb004a04c4060810d0226018419580af0bc643d20bac5df0bc6045c075806082e303ec27787d4800b1e74002416fa2c20012049c0930009048e091800482db0c4c002416ba88200120b3c32700090596537800482c730dc002415fa18200120add0c900090566aef800482af0a2400241539b9e00120a8ca7f0009053e2ab8004829b35dc002414b83820012038c071000905262b88004828f4a0c0024143abe600120a0d429000904fe91a8004827b16a4002413bab060012098d50d000904b6a938004823f5264002411da8e6001208cd40d0009045e9c38004822b0af40024113a39e0012022c045116d043e6df8004815f02bc002410b850a0012082c04502dd040e161800481ff0afc00240fb850e001207bc357000903d61ac800481e70aec00240ef856a0012075c185000903a60be800481b3060c00240d582ea0012068c2f30009033e6008b01165e138c145833d0e6a03361a680de8193001439f86851cd6155c6164013896200141438012818b1cac0bc80b08027043404880128157126c19f4025800a0a1ca86810d012212c4009c4f7004a004c22c900e813f23b460b8360812300140868090813700140ba8292812308049718693239e1d0c169408da6021b6c1634083a0f20012028c00508da159c670929b033605d4164827703a5013e558838b1559003e177800e8083186c09f402789a61ddc3d5400f80a2009c007808300820012013c04f00a2020c007829105ee23b44f3824d0d061fac1dc877b0d9e0fe497780270345019e277809a809f00140078083009e0144020c173008201f2027c00f010601440c3829103760abc11480510106003c0c38091052206ec04a8683226e01843ee87ef013e00848b8804f13ce068c6008085119a) (ReplayFast.packedGroup 6 0x140078001062a004c1738081000e04bc262838103de0b0400a85b509d200241b182a313360d341c18c06802b1fbc277806702e2056c053815f0d1a177c2f180e3027a0182009c00500220c64009800700320e22009c005001e110c1738007062a004418c81e505d606d490f40118086001e0028107000e0ee400582a100060c84008834300a6003c0008005034e16ec27486770676037c02489ff140227e40508e55118e08d44e4818d17f20a043b383cd0906078c22481fc80230014008801302960c640c881068027001404081070bee001c02a8011800a003c003800b00060ee418a85b5077e2674004c005098a12fa003c005001e041c98482e70022001c00a8013034e005c3098009000a058c18c8481001e00040b186850dea184c2dd84e50d2e137489b814f019201843b080ed02f6292c00e834d14163d3c49e847303e1005e002800f0026069c00382e726120c5401f86090013000c004801c8027003c0028015000e00441739309020e024c18c8013000a00540088093063205540834013800600240094015800a003c00382e72612110c00b81a70b76339a009c1db03220c52003c0050022041c003801b0026081424f814303f6025c0a44013800a003c0089309000e006c00982a100060b9c00481070cee00540a9801f004a0dbc1bd8209299a2e6c0208a0b088216bc03485010f9e13dc06d80e917c900960898bab01b602cc08e8060803f13743a985d907da01cc0b791a91e2e016a00ac00505ce0c5401183330029006e00280070022041c049831909020fbc0128032800f003c0028011020e110c19d80170036008c0b18319000e120200bc00508860044083801b000a1a1439f8163196a121a00ac005001e03ec0d385c504262e6c500836f13920ca40ee81328023003c0008005002a020417380170c26069c2dd801105fa4c2400f817b149600741a6834f14161cdc446893d11a2032c129401f800a003c04082e7002e00540d385bb020e0d0c38886c114650056002800f00020b9c00b861309d2004408380810cde4c2427d801f0542000c00480151d5233ac2e085bf141a282c4d68c11138a0c0ca74803b0266044402688df028a11244a583d90dbe0414354401f800a02042fb800505ce04c400f92110dba081404d806c803f001400780010c2613a418a81ef054616d412582c1003e0dd43b789550e060ba4508834d067e06f200fc00f09d2092c2da86130546007c1df897d133a282c91c8371096d007e00780010e72329c60383831335005e0028107010217dc002800f020e4c241738081003e004400982a10006002401381a709c603ec3378343049600ac5ae823b06ea005c0208a811736533427b8a0b0b5e110406a8c110a02037c0598333020500ae002800f034e138c1258003054202043378941005600b41b089ff140239544e481151a3900b600780010b9a173c5c0402b801e001400182a1010219bca74834d140227e409489c9180208440888ea92736046a00bc00f04760dd40208016804f00140d384e30cde107c07e4013800a004c01f401f800a041c04085f7000a041c040801f0bae00140688051017d007e007800505ce00442778081062a13140f7812f058203440968027002a0304092801e804f00140078001020e19bc2d785c9003e0a840018009060647cc6498a0b18222714a7480ab0221007e27780c10226023a00bca8100d2282a008c005020e02042fb8005001e041c9848081035e007c00881a7002e110c00d80d100ee0d0c0138603005a016401c802b0b5e22446569678805703440e285a50b4e118401581d9001900b600284dd005a16bc258832f0e8a09dc6ce402d89ba034403b810b038a16942d38461016600ac006819f25220b5c67f8109027500ae06881211c961c7a013c00f000a0004083866f05ce4c247a18f9b1ede283439c87370b9e231c17a8c07083a3e4a008c00f000200140d382e708860dcc19d866f06fe16ec272919f05020cbc4ff8a050eda1dbc72a8899002222cc5ae848311ba015c1e7811b0a12143c08280c3042d007e000800f000a005c22182e706e6041c040866f2612007c3098f7b14ea3e6c7b78281141a1ce42d780d1118e01440168205086637d200fc005002e041c2eb801f01a2014200fc0050111005e98480168037001400782e72612000c0048fb0802f0014007844305ce0c540f28373067604bc26281ef04563e6c5088a130e56382444c8647073a131c13487b0802b001400782e726120a840048de4801f075c002c00f025600541778005002e02a400d88ed13ce3004126802a80370054002800f0522024c03e8172802f001403780158036001400b80a9002a1af400787dd022e043c177808711da27a4608801f0172009c07c8e4e804f0bbc002801b015223b400089e7180227a46088c25002e1a5c2e080a4803f006c002800f012a1a0c07d91370042044c030837d16e5005e00780fb000a006c00a82911542044c012815701fe0b7405480e70e1602e4476800113d230444f380a3002d006e00a8005001e006c1dc8bdb00160bbc013401b802a2a2c28a801b0162007c1a18a1505de208c12a809f00f60ccc2d785bb000a003c017868f00ea0384010402f800a003c27b82e501de008434680e2803f0054177801b016214545458037000a003c07d801f0ace)))) (q (q (ReplayFast.packedGroup 4 0xa8427183b907020d0c1738375001a27fc50089f9118e08d44e4828b0a7620fc31c814502650066002800f0002002c1dc82e706860e040d384e300220c641758015002e11dc00182a10102006400d801d13fe281472a8899229200f448e8c06803b003c00094e9053200c4603401b9bda082450689ad046a1aa40b080448033001400a84770006004418c83b905ce002c1a181a709c602041ba800d13fe27e44d68e5505161aa468e8b5d02d200b2006c005001e00041b7800b07720b9c00383430702069c009801106320bac00a80170886000c150808129d2037c1b080311cde0ccc2d784990b222eac20d90ed024606ac0064017800a003c00080030542069c271808111b60dcc7d889ff140227e450287691caa088c6008899229200f402f4015800a004c0088319000e020403f84668027003c00283b90016069c18a803f0b8a0d844fc8a03180238240078005034e0c542e282e7098a008c20f8dd90455002e003800b0d061fbc148906f02161f52005c005001e004c1dc800b010e110c00388db140638240728005001e0c542da8008802700140038081002608140218546802700140078015002e004c07d82e70102001c02184dd0ace018c01b838110d210fc150861300f216bc90885251bca050409f8d9c802b001c00a8012802f) (ReplayFast.packedGroup 3 0x1642a090511caa27fc09a4011801a00040088013801e001400380430016069c2dd813513fe280c72a88c71c1234741e3800909ba0fdc8d4909905cd00460058342801b003c002800b000e022c8e6803f063203141c44001800a004418c8389000a003c00080150542004418c82eb07720b9c0058343034e0e04040801907ae003400989ff13f2281472a8c0111324524104891d037d004e002800f00160ee4173800706860e04009801106320bac00a80170886137400c83c7235210341fa840b00061fbc06f8361066616bc5d5841b01e1003600280130022137400c83c723520fe4040800b034e0f3c00a84770006)) (q (ReplayFast.packedGroup 2 0x1aa001c0050016003400880030686004a006c00b001a000405a80068023002400080070e7e058c0bc400d8002001c04a8683226e0184004800b018e1fbc08b80210ae602141dd8dcd006e00a2004c00f000a002c0d38315007e17140018135140638240044001801e001400581a7000216ec0068011040a) (q (ReplayFast.packedGroup 1 0xe002800f0002001c04a86830016069c173838109c600342dd86131ede110c0018205028e150413a81e714960dbc3b087ef022e266497592fb07f2) (ReplayFast.packedGroup 0 0xe000c00080350011))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458747 : (runProg 6 (evenMask 217) (s2458747,get4 s2458747 0) p2458747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h52 h58 h64 h91 h120 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458747 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3106 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1048,Z3877,Z1048,Z1048⟩,(R u43 Z1754 43),Z2381⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1234 57),Z3992,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1926,Z2511⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1434,Z4117,Z1434,Z1434⟩,Z2124,Z2710⟩,⟨⟨Z884,Z3721,Z884,Z884⟩,Z1575,Z2287,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1810,Z2416⟩,⟨⟨(R u12 Z434 12),Z3359,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1286,Z4012,Z1286,Z1286⟩,(R u7 Z1968 7),(R u52 Z2553 52)⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1465,Z4145,Z1465,Z1465⟩,Z2156,(R Z2747 u125 125)⟩,⟨⟨Z931,Z3762,Z931,Z931⟩,(R (R u32 Z1613 32) u64 64),Z2317,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3232 u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1118 7),Z3927,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R Z2456 u64 64)⟩,⟨⟨(R u12 Z540 12),Z3432,(R u12 Z540 12),(R u12 Z540 12)⟩,⟨(R Z1319 u122 122),Z4051,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2003 71),(R u52 Z2600 52)⟩,⟨⟨(R u1 Z804 1),Z3629,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1488,Z4167,Z1488,Z1488⟩,(R u43 Z2225 43),(R u120 Z2781 120)⟩,⟨⟨Z972,Z3800,Z972,Z972⟩,(R u65 Z1684 65),Z2339,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3259 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),Z3958,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2482⟩,⟨⟨Z622,Z3498,Z622,Z622⟩,⟨(R u32 (R u12 Z1387 12) 32),Z4085,(R u32 (R u12 Z1387 12) 32),(R u32 (R u12 Z1387 12) 32)⟩,Z2064,(R u52 Z2655 52)⟩,⟨⟨Z849,Z3670,Z849,Z849⟩,Z1525,(R u12 Z2241 12),Z2806⟩,⟨⟨Z1006,Z3840,Z1006,Z1006⟩,Z1721,Z2361,(R u57 (R u43 Z3011 43) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3116 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1055 u69 69),Z3881,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1769 u3 3),Z2385⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3322,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1251 121),Z3998,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3553,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1442,Z4122,Z1442,Z1442⟩,(R Z2138 u58 58),Z2723⟩,⟨⟨Z894,Z3737,Z894,Z894⟩,(R Z1584 u96 96),Z2299,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1091 70),Z3911,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R Z2429 u107 107)⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R Z1293 u58 58),Z4034,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),(R Z2566 u58 58)⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨(R Z1476 u125 125),Z4150,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2165,(R Z2752 u125 125)⟩,⟨⟨(R u91 Z939 91),Z3775,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1649 1),(R Z2326 u125 125),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3236 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1126 7),Z3933,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,(R Z2461 u64 64)⟩,⟨⟨Z590,Z3439,Z590,Z590⟩,⟨(R u91 Z1350 91),Z4056,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2016,Z2632⟩,⟨⟨Z814,Z3639,Z814,Z814⟩,(R u32 Z1493 32),(R u43 Z2229 43),Z2785⟩,⟨⟨Z982,Z3806,Z982,Z982⟩,Z1695,Z2343,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3291,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1163,Z3968,Z1163,Z1163⟩,(R Z1904 u69 69),Z2486⟩,⟨⟨(R Z630 u69 69),Z3509,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u12 Z1391 12),Z4102,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u57 (R u43 Z2076 43) 57),(R u52 Z2662 52)⟩,⟨⟨Z858,Z3690,Z858,Z858⟩,(R Z1530 u96 96),Z2261,Z2820⟩,⟨⟨(R Z1025 u5 5),Z3859,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2366,(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3123 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1063 6),Z3885,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1794 u107 107),(R u43 Z2393 43)⟩,⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4002,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1949 70),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z674 70),Z3563,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1451,Z4135,Z1451,Z1451⟩,(R Z2143 u58 58),Z2729⟩,⟨⟨Z898,Z3743,Z898,Z898⟩,(R u32 Z1595 32),Z2303,Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1099 70),Z3917,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,(R Z2434 u107 107)⟩,⟨⟨(R Z468 u76 76),Z3384,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1297,Z4040,Z1297,Z1297⟩,(R u71 Z1988 71),Z2586⟩,⟨⟨Z769,Z3614,Z769,Z769⟩,⟨(R Z1480 u125 125),Z4155,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2169 u122 122),Z2760⟩,⟨⟨(R u52 Z955 52),Z3782,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1661,Z2330,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3244,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1132,Z3937,Z1132,Z1132⟩,Z1880,Z2466⟩,⟨⟨Z607,Z3446,Z607,Z607⟩,⟨(R u91 (R Z1369 u75 75) 91),Z4061,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,(R u120 Z2040 120),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z828 65),Z3651,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,(R u43 (R u12 Z2233 12) 43),(R u120 Z2790 120)⟩,⟨⟨Z994,Z3823,Z994,Z994⟩,Z1704,Z2351,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1186 u56 56),Z3978,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1914 6),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u12 Z1395 12),Z4107,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u121 Z2098 121),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨Z868,Z3708,Z868,Z868⟩,(R u32 Z1536 32),(R (R Z2272 u76 76) u107 107),(R Z2829 u56 56)⟩,⟨⟨Z1032,Z3863,Z1032,Z1032⟩,Z1736,Z2371,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3179 u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1071 6),Z3899,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R Z2406 u15 15)⟩,⟨⟨(R u65 Z412 65),Z3339,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1271,Z4006,Z1271,Z1271⟩,Z1958,(R u52 Z2542 52)⟩,⟨⟨Z682,Z3569,Z682,Z682⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,Z2148,Z2738⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3756,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R u32 Z1609 32) u64 64),Z2309,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3226,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z3923,Z1105,Z1105⟩,(R Z1848 u116 116),Z2439⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3390,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1309,Z4045,Z1309,Z1309⟩,(R u71 Z1997 71),(R Z2592 u122 122)⟩,⟨⟨Z792,Z3618,Z792,Z792⟩,⟨(R u32 Z1484 32),Z4160,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R u43 (R u11 Z2189 11) 43),Z2771⟩,⟨⟨Z963,Z3793,Z963,Z963⟩,(R u65 Z1676 65),Z2334,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3254,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),Z3946,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2472⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,⟨(R u91 (R Z1373 u75 75) 91),Z4081,(R u91 (R Z1373 u75 75) 91),(R u91 (R Z1373 u75 75) 91)⟩,(R u120 Z2049 120),Z2646⟩,⟨⟨(R u65 Z837 65),Z3661,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2237,(R u120 Z2794 120)⟩,⟨⟨(R Z1002 u116 116),Z3833,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1715,Z2357,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u120 Z3304 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1210 u96 96),Z3984,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1921 6),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1416,Z4112,Z1416,Z1416⟩,(R Z2112 u107 107),Z2703⟩,⟨⟨Z876,Z3715,Z876,Z876⟩,(R (R Z1560 u15 15) u27 27),Z2278,(R u120 Z2836 120)⟩,⟨⟨Z1039,Z3873,Z1039,Z1039⟩,Z1746,Z2377,(R (R Z3100 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3110 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1051 u69 69),Z3878,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1757 43),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1237 u9 9) u27 27),Z3993,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u70 Z1935 70),(R u121 Z2516 121)⟩,⟨⟨Z656,Z3547,Z656,Z656⟩,⟨Z1436,Z4118,Z1436,Z1436⟩,Z2128,Z2712⟩,⟨⟨Z886,Z3722,Z886,Z886⟩,Z1576,Z2289,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1079,Z3906,Z1079,Z1079⟩,(R u52 Z1811 52),Z2418⟩,⟨⟨(R u12 Z437 12),Z3372,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1290,Z4013,Z1290,Z1290⟩,(R u7 Z1971 7),(R u52 Z2554 52)⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1466,Z4146,Z1466,Z1466⟩,Z2158,(R Z2748 u125 125)⟩,⟨⟨(R u91 Z933 91),Z3763,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1640,Z2320,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3233 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1120 7),Z3928,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R Z2458 u64 64)⟩,⟨⟨(R u12 Z543 12),Z3433,(R u12 Z543 12),(R u12 Z543 12)⟩,⟨(R Z1320 u122 122),Z4052,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2004 71),(R u52 Z2601 52)⟩,⟨⟨(R u1 Z806 1),Z3632,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R u43 Z2226 43),(R u120 Z2782 120)⟩,⟨⟨Z978,Z3801,Z978,Z978⟩,(R u65 Z1685 65),Z2340,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3260 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1155 71),Z3962,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨Z625,Z3500,Z625,Z625⟩,⟨(R u32 Z1388 32),Z4087,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 (R u43 Z2067 43) 57),(R u52 Z2656 52)⟩,⟨⟨Z850,Z3677,Z850,Z850⟩,Z1526,(R u12 Z2242 12),Z2817⟩,⟨⟨Z1013,Z3841,Z1013,Z1013⟩,Z1722,Z2362,(R u57 (R u43 Z3013 43) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3117 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1056 u69 69),Z3882,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R u43 Z2387 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 Z1252 121),Z3999,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z668 70),Z3555,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1445,Z4132,Z1445,Z1445⟩,(R Z2140 u58 58),Z2724⟩,⟨⟨Z895,Z3739,Z895,Z895⟩,(R u32 Z1588 32),Z2300,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1093 70),Z3912,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,(R Z2430 u107 107)⟩,⟨⟨Z454,Z3378,Z454,Z454⟩,⟨(R Z1294 u58 58),Z4036,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2573⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z3610,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,⟨(R Z1477 u125 125),Z4151,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2166 u122 122),Z2753⟩,⟨⟨(R u91 Z942 91),Z3776,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1653 1),(R Z2327 u125 125),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3237,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1127 7),Z3934,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2462⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3441,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1353 91),Z4057,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2022,Z2633⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),(R u43 (R u12 Z2230 12) 43),Z2786⟩,⟨⟨Z983,Z3811,Z983,Z983⟩,Z1696,Z2345,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z3292 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1164,Z3970,Z1164,Z1164⟩,Z1905,Z2487⟩,⟨⟨(R Z631 u69 69),Z3510,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u32 (R u12 Z1392 12) 32),Z4104,(R u32 (R u12 Z1392 12) 32),(R u32 (R u12 Z1392 12) 32)⟩,(R u57 (R u43 Z2078 43) 57),(R u52 Z2663 52)⟩,⟨⟨Z860,Z3692,Z860,Z860⟩,(R Z1531 u96 96),Z2263,Z2821⟩,⟨⟨(R Z1027 u5 5),Z3860,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2367,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1065 6),Z3886,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1796 u107 107),(R u43 Z2394 43)⟩,⟨⟨(R u65 Z402 65),Z3333,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1260 121),Z4003,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z676 70),Z3564,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1452,Z4137,Z1452,Z1452⟩,Z2144,Z2730⟩,⟨⟨Z902,Z3746,Z902,Z902⟩,(R u32 Z1599 32),Z2304,Z2858⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3208 u125 125),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u70 Z1100 70),Z3918,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,Z2435⟩,⟨⟨(R Z469 u76 76),Z3385,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1301,Z4041,Z1301,Z1301⟩,(R u71 Z1991 71),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3615,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,⟨Z1481,Z4156,Z1481,Z1481⟩,(R u43 Z2171 43),Z2761⟩,⟨⟨(R u52 Z958 52),Z3786,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u65 Z1670 65),Z2331,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3245,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,Z2467⟩,⟨⟨Z609,Z3452,Z609,Z609⟩,⟨(R u91 Z1370 91),Z4062,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u120 Z2043 120),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z830 65),Z3654,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2234,(R u120 Z2791 120)⟩,⟨⟨(R Z999 u116 116),Z3824,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1705,Z2353,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u120 Z3298 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u120 Z1193 120),Z3981,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1915 6),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1403 91),Z4108,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 Z2100 121),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z872,Z3710,Z872,Z872⟩,(R u32 Z1538 32),(R (R Z2273 u76 76) u107 107),(R u120 Z2833 120)⟩,⟨⟨Z1034,Z3864,Z1034,Z1034⟩,Z1741,Z2372,(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3180 u58 58) u64 64),Z35,Z35⟩,⟨(R u6 Z1073 6),Z3900,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2410⟩,⟨⟨(R Z417 u75 75),Z3341,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1274,Z4009,Z1274,Z1274⟩,(R u7 Z1962 7),(R u52 Z2545 52)⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2150,Z2739⟩,⟨⟨(R u91 Z926 91),Z3758,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1610 32) u64 64),Z2311,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3227,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1110,Z3924,Z1110,Z1110⟩,(R Z1849 u116 116),Z2442⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3412,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1312,Z4046,Z1312,Z1312⟩,(R u71 Z1999 71),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u32 Z1485 32),Z4161,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R u43 Z2191 43),(R Z2776 u56 56)⟩,⟨⟨(R u52 Z964 52),Z3794,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1679 65),Z2335,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3255,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),Z3948,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2473⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,⟨(R u91 (R Z1374 u75 75) 91),Z4082,(R u91 (R Z1374 u75 75) 91),(R u91 (R Z1374 u75 75) 91)⟩,(R u120 Z2051 120),(R u52 Z2649 52)⟩,⟨⟨Z840,Z3663,Z840,Z840⟩,Z1514,(R u12 Z2238 12),Z2796⟩,⟨⟨(R Z1003 u116 116),Z3835,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1716,Z2358,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u120 Z3307 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1216,Z3987,Z1216,Z1216⟩,(R u6 Z1923 6),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z648 6),Z3531,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4114,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,Z2117,Z2704⟩,⟨⟨Z878,Z3716,Z878,Z878⟩,(R u91 Z1571 91),Z2280,(R u120 Z2837 120)⟩,⟨⟨Z1041,Z3874,Z1041,Z1041⟩,Z1747,Z2378,(R Z3101 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u57 Z3111 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R Z1053 u69 69),Z3879,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1760 43),(R u43 Z2383 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3994,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1938 70),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z661 70),Z3548,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1438,Z4120,Z1438,Z1438⟩,Z2130,Z2721⟩,⟨⟨Z889,Z3733,Z889,Z889⟩,(R u91 Z1578 91),Z2294,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1086 70),Z3907,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1821,Z2422⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R Z1291 u58 58),Z4014,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),(R u52 Z2557 52)⟩,⟨⟨(R u71 Z732 71),Z3596,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,Z4147,Z1468,Z1468⟩,Z2161,(R Z2750 u125 125)⟩,⟨⟨(R u91 Z935 91),Z3764,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1644 1),(R Z2323 u125 125),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3234 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1122 7),Z3929,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1864,(R Z2459 u64 64)⟩,⟨⟨(R u12 Z553 12),Z3434,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,Z2606⟩,⟨⟨(R u1 Z809 1),Z3633,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,(R u43 (R u12 Z2227 12) 43),(R u120 Z2783 120)⟩,⟨⟨Z979,Z3803,Z979,Z979⟩,Z1687,Z2341,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3261 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1156 71),Z3964,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨(R Z627 u69 69),Z3501,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u12 Z1389 12),Z4088,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u57 Z2070 57),(R u52 Z2657 52)⟩,⟨⟨Z854,Z3682,Z854,Z854⟩,(R Z1528 u96 96),(R u12 Z2243 12),Z2818⟩,⟨⟨Z1019,Z3854,Z1019,Z1019⟩,Z1724,Z2363,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3118 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,Z1778,(R u43 Z2388 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4000,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1946 70),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z670 70),Z3557,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1448,Z4133,Z1448,Z1448⟩,(R Z2141 u58 58),Z2725⟩,⟨⟨Z896,Z3741,Z896,Z896⟩,(R u32 Z1590 32),Z2301,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z3915,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,(R Z2431 u107 107)⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R Z1295 u58 58),Z4037,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2574⟩,⟨⟨(R u32 Z755 32),Z3611,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R Z1478 u125 125),Z4152,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2167 u122 122),Z2758⟩,⟨⟨Z947,Z3778,Z947,Z947⟩,(R u1 Z1656 1),(R Z2328 u125 125),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3242,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1129 7),Z3935,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2463⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3443,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1355 91),Z4058,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R Z2034 u56 56),Z2639⟩,⟨⟨(R u65 Z824 65),Z3642,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),(R u43 Z2231 43),Z2787⟩,⟨⟨Z988,Z3816,Z988,Z988⟩,Z1698,Z2346,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3293,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u32 Z1168 32),Z3974,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1909 6),Z2488⟩,⟨⟨Z633,Z3512,Z633,Z633⟩,⟨(R u32 Z1393 32),Z4105,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2081 57),(R u52 Z2667 52)⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,(R Z1533 u96 96),Z2266,Z2823⟩,⟨⟨(R Z1028 u5 5),Z3861,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1731,Z2368,(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1067 6),Z3896,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1797 u107 107),Z2396⟩,⟨⟨(R u65 Z403 65),Z3335,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1261 121),Z4004,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2537⟩,⟨⟨(R u70 Z677 70),Z3566,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1453,Z4138,Z1453,Z1453⟩,Z2145,Z2733⟩,⟨⟨Z911,Z3749,Z911,Z911⟩,(R u32 Z1601 32),Z2306,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3209 u122 122) u125 125),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u70 Z1102 70),Z3921,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1846 u116 116),Z2436⟩,⟨⟨(R Z473 u76 76),Z3386,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1306,Z4042,Z1306,Z1306⟩,(R u71 Z1993 71),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3616,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,⟨(R u32 Z1482 32),Z4157,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R u43 (R u11 Z2183 11) 43),Z2762⟩,⟨⟨(R u52 Z960 52),Z3787,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u65 Z1673 65),Z2332,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3246,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1142 71),Z3941,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2468⟩,⟨⟨Z610,Z3458,Z610,Z610⟩,⟨(R u91 (R Z1371 u75 75) 91),Z4078,(R u91 (R Z1371 u75 75) 91),(R u91 (R Z1371 u75 75) 91)⟩,(R u120 Z2045 120),(R Z2644 u116 116)⟩,⟨⟨(R u65 Z832 65),Z3656,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2235,(R u120 Z2792 120)⟩,⟨⟨(R Z1000 u116 116),Z3825,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1707,Z2354,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u120 Z3301 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u120 Z1196 120),Z3982,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1918 6),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z642 6),Z3521,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1405 91),Z4110,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2107 121),Z2700⟩,⟨⟨Z873,Z3712,Z873,Z873⟩,(R u32 Z1543 32),(R (R Z2274 u76 76) u107 107),(R u120 Z2834 120)⟩,⟨⟨Z1035,Z3866,Z1035,Z1035⟩,Z1742,Z2374,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3181 u58 58) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1074 6),Z3901,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1801,Z2411⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨Z1275,Z4010,Z1275,Z1275⟩,(R u7 Z1965 7),Z2548⟩,⟨⟨(R u71 Z720 71),Z3589,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1460,Z4142,Z1460,Z1460⟩,Z2152,Z2742⟩,⟨⟨Z928,Z3759,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2313,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3229,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1113 7),Z3925,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1850 u116 116),Z2444⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3413,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨(R Z1317 u122 122),Z4047,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),Z2594⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1486,Z4165,Z1486,Z1486⟩,Z2223,(R Z2779 u56 56)⟩,⟨⟨(R u52 Z967 52),Z3795,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u65 Z1681 65),Z2336,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),Z3952,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2475⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,(R u120 Z2054 120),(R u52 Z2650 52)⟩,⟨⟨Z845,Z3665,Z845,Z845⟩,Z1516,(R u12 Z2239 12),Z2797⟩,⟨⟨Z1004,Z3837,Z1004,Z1004⟩,Z1718,Z2359,(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3313 u96 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3542,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,Z2121,Z2706⟩,⟨⟨Z880,Z3718,Z880,Z880⟩,(R u91 Z1572 91),Z2283,(R u120 Z2838 120)⟩,⟨⟨Z1043,Z3875,Z1043,Z1043⟩,(R u43 Z1748 43),Z2379,(R (R Z3102 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3112 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1054 u69 69),Z3880,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1763 43),Z2384⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1249 121),Z3997,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3550,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1440,Z4121,Z1440,Z1440⟩,Z2135,Z2722⟩,⟨⟨Z892,Z3735,Z892,Z892⟩,(R u91 Z1579 91),Z2297,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),Z3908,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2424⟩,⟨⟨(R Z446 u9 9),Z3375,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R Z1292 u58 58),Z4032,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2560⟩,⟨⟨(R Z735 u75 75),Z3598,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1471,Z4148,Z1471,Z1471⟩,(R Z2164 u122 122),(R Z2751 u125 125)⟩,⟨⟨Z937,Z3774,Z937,Z937⟩,(R u1 Z1647 1),(R Z2325 u125 125),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3235 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1124 7),Z3930,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,(R Z2460 u64 64)⟩,⟨⟨Z580,Z3437,Z580,Z580⟩,⟨(R u91 Z1349 91),Z4055,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2011,Z2620⟩,⟨⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1492 32),(R u43 Z2228 43),Z2784⟩,⟨⟨Z980,Z3805,Z980,Z980⟩,Z1693,Z2342,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3263 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1158,Z3966,Z1158,Z1158⟩,(R Z1903 u69 69),Z2485⟩,⟨⟨(R Z628 u69 69),Z3505,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1390,Z4089,Z1390,Z1390⟩,(R u57 Z2072 57),(R u52 Z2661 52)⟩,⟨⟨Z856,Z3689,Z856,Z856⟩,(R Z1529 u96 96),Z2260,Z2819⟩,⟨⟨Z1022,Z3858,Z1022,Z1022⟩,Z1725,Z2365,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3122 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1060 6),Z3884,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4001,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1947 70),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z673 70),Z3559,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1450,Z4134,Z1450,Z1450⟩,(R Z2142 u58 58),Z2726⟩,⟨⟨Z897,Z3742,Z897,Z897⟩,(R u32 Z1593 32),Z2302,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),Z3916,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,(R Z2433 u107 107)⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨Z1296,Z4039,Z1296,Z1296⟩,Z1979,Z2577⟩,⟨⟨(R u32 (R u12 Z758 12) 32),Z3613,(R u32 (R u12 Z758 12) 32),(R u32 (R u12 Z758 12) 32)⟩,⟨(R Z1479 u125 125),Z4153,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2168 u122 122),Z2759⟩,⟨⟨Z951,Z3780,Z951,Z951⟩,(R u1 Z1659 1),Z2329,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3243,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1130 7),Z3936,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1876 u5 5),Z2464⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),Z3445,(R (R (R Z606 u5 5) u9 9) u15 15),(R (R (R Z606 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1359 91),Z4060,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2038,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z826 65),Z3645,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),(R u43 (R u12 Z2232 12) 43),Z2788⟩,⟨⟨Z989,Z3817,Z989,Z989⟩,Z1701,Z2348,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u120 Z3295 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u32 Z1174 32),Z3976,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1912 6),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z635 6),Z3514,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 (R u12 Z1394 12) 32),Z4106,(R u32 (R u12 Z1394 12) 32),(R u32 (R u12 Z1394 12) 32)⟩,(R u121 Z2096 121),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z866,Z3707,Z866,Z866⟩,Z1534,(R (R Z2271 u76 76) u107 107),Z2824⟩,⟨⟨Z1031,Z3862,Z1031,Z1031⟩,Z1733,Z2369,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1069 6),Z3898,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u107 107),(R u43 Z2399 43)⟩,⟨⟨(R u65 Z411 65),Z3337,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,Z1952,Z2541⟩,⟨⟨(R u70 Z679 70),Z3568,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1454,Z4139,Z1454,Z1454⟩,Z2147,Z2736⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3750,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u32 Z1608 32),Z2307,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3211,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1103 70),Z3922,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2437⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3388,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,(R u71 Z1994 71),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3617,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,⟨(R u32 Z1483 32),Z4159,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R u43 (R u11 Z2188 11) 43),Z2770⟩,⟨⟨(R u52 Z961 52),Z3789,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u65 Z1675 65),Z2333,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3247,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1144 71),Z3942,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2469⟩,⟨⟨Z612,Z3477,Z612,Z612⟩,⟨(R u91 (R Z1372 u75 75) 91),Z4079,(R u91 (R Z1372 u75 75) 91),(R u91 (R Z1372 u75 75) 91)⟩,Z2048,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z834 65),Z3660,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R u12 Z2236 12),(R u120 Z2793 120)⟩,⟨⟨(R Z1001 u116 116),Z3830,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1710,Z2356,Z2999⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3302,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u120 Z1202 120),Z3983,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1920 6),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z644 6),Z3522,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1410 91),Z4111,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u121 Z2109 121),Z2701⟩,⟨⟨Z875,Z3713,Z875,Z875⟩,Z1549,Z2276,(R u120 Z2835 120)⟩,⟨⟨Z1037,Z3868,Z1037,Z1037⟩,Z1744,Z2376,(R (R Z3099 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3182 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1076 6),Z3902,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u52 Z1802 52),Z2412⟩,⟨⟨(R u12 Z433 12),Z3352,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1277,Z4011,Z1277,Z1277⟩,(R u7 Z1967 7),Z2551⟩,⟨⟨(R u71 Z721 71),Z3591,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,Z2154,Z2745⟩,⟨⟨(R u91 Z929 91),Z3760,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1612 32) u64 64),Z2315,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1116 7),Z3926,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1851 u116 116),Z2448⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3415,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R Z1318 u122 122),Z4049,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),(R u52 Z2597 52)⟩,⟨⟨(R u1 Z802 1),Z3623,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1487,Z4166,Z1487,Z1487⟩,(R u43 Z2224 43),(R u120 Z2780 120)⟩,⟨⟨(R u52 Z970 52),Z3799,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u65 Z1682 65),Z2337,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3258 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z3956,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2478⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,⟨(R u32 Z1386 32),Z4084,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2059,(R u52 Z2651 52)⟩,⟨⟨Z847,Z3666,Z847,Z847⟩,Z1517,Z2240,Z2804⟩,⟨⟨Z1005,Z3839,Z1005,Z1005⟩,Z1720,Z2360,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R u57 Z1225 57),Z3991,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1431,Z4116,Z1431,Z1431⟩,Z2122,Z2707⟩,⟨⟨Z882,Z3719,Z882,Z882⟩,(R u91 Z1573 91),Z2285,(R u120 Z2839 120)⟩,⟨⟨Z1045,Z3876,Z1045,Z1045⟩,(R u43 Z1751 43),Z2380,(R (R Z3104 u116 116) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458747 ok2458747)
