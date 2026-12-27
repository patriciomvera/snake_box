import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 62129856897071) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 3482023) (lf 15235113123) (lf 15235113123)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (lf 1728707)) (node (node (lf 1433745) (lf 1711436585126035516) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 139271) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705567) (lf 51133398294605)) (node (node (lf 10671546515) (lf 3195149) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 16107044881) (lf 16040583343) (lf 16040583343)) (lf 97926681115943859833552900) (lf 12986944728738600517712)) (node (node (lf 10805813403) (lf 3391803) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 138550679928886) (lf 105015642841239) (lf 105015642841239)) (lf 7315529805) (lf 62129453998121))) (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3473789) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 120960574963908)) (node (node (lf 1450129) (lf 141304358756543) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 13422362631) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833775) (lf 139103053766869)) (node (node (lf 84628054252200188107210760) (lf 3211543) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 123155503644696) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 15772459235)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 1117024664621220008))) (node (node (node (lf 1368199) (lf 141303419347121) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 11274616837) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 66526426865737)) (node (node (lf 1220629) (lf 141304358772929) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 106115691421873) (lf 9298167940976408625308)) (node (node (lf 50029859676187) (lf 3391779) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 125355600674856) (lf 12550824099) (lf 12550824099)) (lf 110514274869385) (lf 130307497681093)) (node (node (lf 35736342749213) (lf 3424597) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288719529) (lf 136352864600136) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 1040439) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 15033171973) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 121510733439179)) (node (node (lf 99516339658901) (lf 3227907) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 12885426193) (lf 3288719403) (lf 3288719403)) (lf 15235326147) (lf 140202833862815)) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 15704948788) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 8264866511433774596240) (lf 3514795) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7084382990303170461848) (lf 131956025983066) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573325) (lf 139104127639757)))) (node (node (node (node (lf 548899) (lf 140203907735787) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (node (lf 102816351084699) (lf 16912449638) (lf 102816351084699) (lf 102816351084699)) (lf 1744981)) (node (node (lf 1695879) (lf 141304224653501) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 10200743943) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 16912449553) (lf 62125695688749) (lf 62125695688749)) (lf 117111747289283) (lf 12986944727638820388896)) (node (node (lf 10805813397) (lf 3277119) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530070) (lf 116560715481146) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 132506789388457))) (node (node (node (lf 565253) (lf 13577312605488510992464) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3383707) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 120960574849172)) (node (node (lf 1812111379) (lf 140754602934462) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 14630469639) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548574) (lf 123709890928845)) (node (node (lf 101715094462613) (lf 3424537) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 131951596797976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13490512067) (lf 15772442787)) (node (node (lf 10805829787) (lf 3457353) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 15705047104) (lf 66524816023605) (lf 66524816023605)) (lf 5302214727) (lf 130307900334251))) (node (node (node (lf 79790579942186610048679940) (lf 8892402629997261095088) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 53332287234073)) (node (node (lf 29139004497941) (lf 141304224686305) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 3309861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 136350717116456) (lf 33538930286629) (lf 33538930286629)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 123159530176596) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 68727060930605))) (node (node (node (lf 1679493) (lf 141303956185273) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 835589) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1564735) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 981886983952621714) (lf 3178801) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 1335331) (lf 3457381) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 132507057823917)))) (node (node (node (node (lf 1597573) (lf 140203907735727) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (node (lf 846779546229620890) (lf 16913350780) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456747122756)) (node (node (lf 927837191354318982) (lf 140754468831420) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 12080021511) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 68725718556749)) (node (node (lf 48930482233367) (lf 3260687) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416605737) (lf 92369177608216) (lf 35737416605737) (lf 35737416605737)) (lf 125907840344261) (lf 141302345474257)) (node (node (lf 14832345237) (lf 3440961) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 12483084346) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 136905372803273))) (node (node (node (lf 1613957) (lf 13577312604388730732592) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 1105925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 14899888326)) (node (node (lf 12013707411) (lf 141304359002353) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738222010401) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 3162395) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 98967321215016) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1646665) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 131407411765419))) (node (node (node (lf 6198790635083801870468) (lf 1859795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 12885426181) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 52233044189211)) (node (node (lf 83417800140907063963435012) (lf 141303956250817) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 9445602264933327044768) (lf 69825364451359)) (node (node (lf 120407194837147) (lf 3375401) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674337476628) (lf 102266661453876) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1044949476249747592) (lf 1062977070778040484)) (node (node (lf 87045020344130017658339344) (lf 3539291) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 13429788191944442740780))) (node (node (node (lf 918828892453732484) (lf 16712007864) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 16107044869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956091) (lf 999920078253801626)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 15033171985) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 116560447045686) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 11208532131) (lf 3424615) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455803985946) (lf 136354475212896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855378520966094717072) (lf 139104127590573)))) (node (node (node (node (lf 1335443) (lf 1144046262788145326) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 139654083887216) (lf 35738222026797) (lf 35738222026797)) (lf 12544200349672429617172)) (node (node (lf 401425) (lf 2089087) (lf 401425) (lf 401425)) (node (lf 32438747504683) (lf 12482723847) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309471) (lf 123709890977997)) (node (node (lf 48930482233353) (lf 3195157) (lf 48930482233353) (lf 48930482233353)) (node (lf 91880723694654925561987088) (lf 105563317338136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412634141899923931268) (lf 1153045214564941984)) (node (node (lf 2214846491) (lf 3547567) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 1117024664621449416))) (node (node (node (lf 319495) (lf 132507192074449) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 1089553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714830349899919622172) (lf 122059885166742)) (node (node (lf 14161207443) (lf 141304358969569) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 1916935) (lf 7315234859) (lf 7315234859)) (lf 11806208975238779502624) (lf 8265136760400524181660)) (node (node (lf 828750302635278472) (lf 3490077) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 109962437656616) (lf 12148170899) (lf 12148170899)) (lf 99135754527523827993837576) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3244369) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 125357748158536) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 1071986469458493610))) (node (node (node (lf 368657) (lf 1040505) (lf 368657) (lf 368657)) (node (lf 819747502366670982) (lf 14227767301) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100905971885) (lf 1558296054712582170)) (node (node (lf 117108257235091) (lf 3162371) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 1450199766641705027) (lf 15101321423)) (node (node (lf 102815008776339) (lf 3506473) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 119858847760436) (lf 103916265447603) (lf 103916265447603)) (lf 50032947060803) (lf 61029808136231)) (node (node (lf 106113677893785) (lf 3408225) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 132507057873069))) (node (node (node (lf 385055) (lf 68726792364093) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 16912449541) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 53332555817045)) (node (node (lf 10268893331) (lf 3178761) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 835601) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091763) (lf 12214648886) (lf 105015777091763) (lf 105015777091763)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559979) (lf 15705342052) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 548871) (lf 69826572574799) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 3506545) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276715) (lf 1917030) (lf 105015911276715) (lf 105015911276715)) (lf 1728659)) (node (node (lf 1695889) (lf 1711436585126035516) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 1187847) (lf 128104984289445) (lf 128104984289445)) (lf 96114251522628260181950494) (lf 68725718605909)) (node (node (lf 12282159251) (lf 3244301) (lf 12282159251) (lf 12282159251)) (node (lf 8781505959783715651750) (lf 16107315312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112713432342723) (lf 12986944728738600517664)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (lf 6241755205) (lf 66527500509225))) (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3506557) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 120960574963860)) (node (node (lf 1712273) (lf 140203773386943) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 13422878792) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833759) (lf 121510733455517)) (node (node (lf 84628054252200188107194376) (lf 3227927) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 125354526933016) (lf 106114751766697) (lf 106114751766697)) (lf 56629748359235) (lf 15369789635)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 131407546245347))) (node (node (node (lf 1630343) (lf 141303419314385) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 11275378728) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472891) (lf 48933972287513)) (node (node (lf 29138736029715) (lf 141304224751857) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 141300197744829) (lf 1826911)) (node (node (lf 50031738724379) (lf 3178789) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 11275124776) (lf 12550824083) (lf 12550824083)) (lf 128107132035271) (lf 130307497681061)) (node (node (lf 35736342749209) (lf 3473749) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 843831) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 15033475168) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401632412) (lf 121510733439131)) (node (node (lf 117108525703317) (lf 3260675) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 12886089792) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 14967070927)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 8265006124671624773776) (lf 3539297) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433594024) (lf 136354072559706) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 139104127639725)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192090831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 3424633) (lf 29140078338083) (lf 29140078338083)) (node (lf 855787295844221098) (lf 17046683750) (lf 855787295844221098) (lf 855787295844221098)) (lf 51133264076869)) (node (node (lf 1433759) (lf 141304224522429) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 10201653272) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 16912621692) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 136904835899593))) (node (node (node (lf 1122437) (lf 13577312605488510992432) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 3408255) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 14967005335)) (node (node (lf 1234000593027235859) (lf 1153061708313116862) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129204361715875) (lf 14630838362) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 139103322218709)) (node (node (lf 101715631349911) (lf 3473689) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 136349643374616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893181639) (lf 1053967672365564066)) (node (node (lf 10805829783) (lf 3490121) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (lf 6375989323) (lf 130307900137643))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107209818288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021037) (lf 66526963769369)) (node (node (lf 46731190542357) (lf 141304224686273) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (lf 1044949476249747652) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297241) (lf 125358553464916) (lf 136901614297241) (lf 136901614297241)) (lf 53331750412365) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 17181909224) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 1089638) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244535) (lf 999920078253867210)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 14228267092) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 102266795671606) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 2617548835) (lf 3506533) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 15033221216) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353741) (lf 139104396091597)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (node (lf 855786745484361882) (lf 17047568510) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531274456747122708)) (node (node (lf 1187857) (lf 140754468700348) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 12080701492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 68725718556701)) (node (node (lf 48932092846103) (lf 3326223) (lf 48932092846103) (lf 48932092846103)) (node (lf 62125695672361) (lf 98966247473176) (lf 62125695672361) (lf 62125695672361)) (lf 125908377215173) (lf 141302345474209)) (node (node (lf 14832607389) (lf 3473729) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 15704997946) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 136905372803241))) (node (node (node (lf 1105927) (lf 132507192107241) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1089543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 14899888278)) (node (node (lf 14161191059) (lf 141304359002337) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35737953509409) (lf 139103053717709)) (node (node (lf 720660063086346376) (lf 3244315) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 100066832859176) (lf 12282405043) (lf 12282405043)) (lf 40136939708425) (lf 1603340847951945796)) (node (node (lf 12819095707) (lf 3342667) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 116561655005256) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 129207851638955))) (node (node (node (lf 7379382255801213173892) (lf 1859763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 12885991488) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 1558297154291458122)) (node (node (lf 83418980732527781374738436) (lf 141303956119745) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 9445602263833815416992) (lf 15101321435)) (node (node (lf 102814874558611) (lf 3408169) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387139475112755220) (lf 105565196386356) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1044949476249731208) (lf 1044961022799544484)) (node (node (lf 87046200935750735069642768) (lf 3277149) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 132507057873125))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 16107217008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211759) (lf 990912328639266970)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 15033573472) (lf 12819243183) (lf 12819243183)) (lf 46734412128323) (lf 1843297)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 119858981978166) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 11476967587) (lf 3309933) (lf 11476967587) (lf 11476967587)) (node (lf 1414163272302936090) (lf 138553498501216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855446076609906966672) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 3391869) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026781) (lf 138555109113976) (lf 35738222026781) (lf 35738222026781)) (lf 121510330785941)) (node (node (lf 663569) (lf 1720444884026638398) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 12483354682) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866551) (lf 139103322218715)) (node (node (lf 84626873552489231146975240) (lf 3227925) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494582086001678942224) (lf 109961363914776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412670170696942895236) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3391811) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 1117024664621449384))) (node (node (node (lf 581639) (lf 141303419347177) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1187973) (lf 1368103) (lf 1368103)) (lf 95509714816837451367415836) (lf 53332287332425)) (node (node (lf 12013756563) (lf 141304358969537) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 1917063) (lf 3288703013) (lf 3288703013)) (lf 11806208975238511067168) (lf 9298167940976811344028)) (node (node (lf 828750302635262088) (lf 3211553) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550856883) (lf 116559507521576) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485877768) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 13422608456) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 1062978719843958954))) (node (node (node (lf 630801) (lf 991335) (lf 630801) (lf 630801)) (node (lf 819750800968704134) (lf 14228168788) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100905971869) (lf 122610379350227)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 13356277955) (lf 17114603743)) (node (node (lf 120407194820755) (lf 3522857) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (lf 50033081278531) (lf 13208364209916567142438)) (node (node (lf 123705863938201) (lf 3440993) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184553) (lf 125358956118106) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 139104127639781))) (node (node (node (lf 647199) (lf 208915598770268) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 16912523388) (lf 97318121824393) (lf 97318121824393)) (lf 69823350956063) (lf 53332555817037)) (node (node (lf 100615985504407) (lf 3211529) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 1187942) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 53332555800609)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 101717107957911) (lf 15704965174) (lf 101717107957911) (lf 101717107957911)) (lf 7315497035) (lf 57731139051561)) (node (node (lf 12013854883) (lf 3408241) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (lf 14295916739) (lf 1957999))))) (node (node (node (node (node (lf 286739) (lf 69826572574767) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3539313) (lf 1351717) (lf 1351717)) (node (lf 105015911276699) (lf 16107044966) (lf 105015911276699) (lf 105015911276699)) (lf 14698569923)) (node (node (lf 1302663) (lf 1711436585126035516) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 1105937) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405495) (lf 51133398294557)) (node (node (lf 12282224791) (lf 3260685) (lf 12282224791) (lf 12282224791)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 117111478853827) (lf 12986944728738600452128)) (node (node (lf 12684861595) (lf 3277117) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 136905372803301))) (node (node (node (lf 172037) (lf 62129722499121) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3539325) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 117112082825364)) (node (node (lf 1204243) (lf 140754603065566) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 14227767303) (lf 129204227498147) (lf 129204227498147)) (lf 7084410014100092207262) (lf 139103053766861)) (node (node (lf 88520954929301) (lf 3277079) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 10201382936) (lf 132504104607917) (lf 132504104607917)) (lf 56630151028807) (lf 15369789603)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 125357211287616) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 131407546245323))) (node (node (node (lf 1122313) (lf 9445818464107210014928) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 12080021509) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665325) (lf 66526426865689)) (node (node (lf 46730922074131) (lf 141304224751841) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 16912449543) (lf 7315365933) (lf 7315365933)) (lf 141300197744801) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 3195173) (lf 50031738740763) (lf 50031738740763)) (node (lf 6863008549520194945170) (lf 15704850472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128106595147913) (lf 125909316706469)) (node (node (lf 53328528793625) (lf 3490133) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 139651399532616) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 2039929) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 15301640197) (lf 57727649128485) (lf 57727649128485)) (lf 9298010295745849426076) (lf 121510733373595)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 13422362641) (lf 7449485359) (lf 7449485359)) (lf 15235342531) (lf 17114587355)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 8265006124671624741008) (lf 3391845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405433495704) (lf 138553095848026) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178595529) (lf 139104396091621)))) (node (node (node (node (lf 1204357) (lf 132507192090799) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 3449251) (lf 55528357404707) (lf 55528357404707)) (node (lf 855787295844221082) (lf 16108044400) (lf 855787295844221082) (lf 855787295844221082)) (lf 51133264076821)) (node (node (lf 1695903) (lf 139104127525053) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 11274616839) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 68725987057741)) (node (node (lf 18143619768329) (lf 3211535) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 17046683665) (lf 62125695688745) (lf 62125695688745)) (lf 125908377182403) (lf 141302345490641)) (node (node (lf 14832378013) (lf 3375425) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 136904835899561))) (node (node (node (lf 1220741) (lf 13577312605488510795824) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 3506559) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 14161600663)) (node (node (lf 10134659219) (lf 140203706269886) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 15033171975) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 123709890928797)) (node (node (lf 101715094462601) (lf 3490073) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497320592) (lf 138548666662936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13893165251) (lf 1876069)) (node (node (lf 12819112095) (lf 3539273) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 136352327729216) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 131407411962059))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464106941382832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021021) (lf 66526426767385)) (node (node (lf 46732801155093) (lf 141304224555201) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 10200743953) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 87421711769747) (lf 3211559) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661720085) (lf 139649252048936) (lf 33538661720085) (lf 33538661720085)) (lf 936859236700815496) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703145) (lf 14227914836) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 140754200363192) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 1916933) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244527) (lf 8191345281055680184474)) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 17114587343)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 105565330604086) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3539301) (lf 2885984291) (lf 2885984291)) (node (lf 1414164371881812010) (lf 15705309280) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 139104396091565)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (lf 1531272257522401300)) (node (node (lf 139273) (lf 139104060407996) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 12214255623) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 105180088500219139439820828)) (node (node (lf 48930482233365) (lf 3522835) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446957) (lf 100065759117336) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 1153045214564942032)) (node (node (lf 8117414157133615939732) (lf 3506497) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 73735) (lf 141303419363565) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 1106053) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 14094483606)) (node (node (lf 10403111059) (lf 141304359002305) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 835591) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 139103053717661)) (node (node (lf 828750302635278484) (lf 3277083) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 102265856147496) (lf 12550840499) (lf 12550840499)) (lf 48933703852041) (lf 1603340847951945764)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 1071986469458690250))) (node (node (node (lf 7379454313395251101828) (lf 1728691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 13422362629) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 1558297154291458074)) (node (node (lf 86321931657363) (lf 9482770506746634698944) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 1597507) (lf 140202833862875)) (node (node (lf 120407060603027) (lf 3424553) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387141674136010772) (lf 109963242962996) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 139104396091627))) (node (node (node (lf 385041) (lf 140754200363192) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 16643981317) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 999919527894007962)) (node (node (lf 10256632915856606773254) (lf 3547567) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040468655) (lf 15301640209) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 53332690018385)) (node (node (lf 4093911069) (lf 3473717) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 62129454227497)) (node (node (lf 12013838499) (lf 3342701) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371814563866) (lf 139653010145376) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906933904) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3416479) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311931) (lf 139654620758136) (lf 68723839311931) (lf 68723839311931)) (lf 117112149942421)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 12885426183) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551866543) (lf 123709890977949)) (node (node (lf 84628054252200188107210772) (lf 3277077) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 116558433779736) (lf 106114751783081) (lf 106114751783081)) (lf 8412670172895966150788) (lf 1153045214564843680)) (node (node (lf 6375612447) (lf 3490115) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 1080992018976014504))) (node (node (node (lf 1122439) (lf 132507057856721) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 10200743941) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187765) (lf 66526963769429)) (node (node (lf 14161240211) (lf 141304358904033) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 16107044871) (lf 4094042157) (lf 4094042157)) (lf 11806208974138999439392) (lf 9298167940976811278492)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 119858042454056) (lf 12282388643) (lf 12282388643)) (lf 99135754527527676485861384) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 15705112648) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 1071985919098699946))) (node (node (node (lf 9887797121271134814212) (lf 991287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 14630469637) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084401006900703232156) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 3195139) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624713411) (lf 15101321375)) (node (node (lf 120409073901723) (lf 3162411) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 125356405981236) (lf 101716973740181) (lf 101716973740181)) (lf 1486230763086635074) (lf 1908841)) (node (node (lf 123708011454617) (lf 3473761) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184537) (lf 14630568026) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 130307900350669))) (node (node (node (lf 9961593105864873607174) (lf 208915598770236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 17046683653) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705591) (lf 68725987057755)) (node (node (lf 10671562903) (lf 3227913) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 1916945) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (lf 5436448837) (lf 66528037642313)) (node (node (lf 15235080355) (lf 3441009) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648939) (lf 136354743648356) (lf 103916399648939) (lf 103916399648939)) (lf 14295916691) (lf 69826572574823))))) (node (node (node (node (node (lf 548883) (lf 13503584176538181550126) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911211163) (lf 16643981414) (lf 105015911211163) (lf 105015911211163)) (lf 14698569875)) (node (node (lf 1433735) (lf 141304224653533) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 1187975) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 6715326495144419672198) (lf 3293453) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622125) (lf 16644186232) (lf 35737416622125) (lf 35737416622125)) (lf 125907571876035) (lf 12986944728738332016672)) (node (node (lf 14832345243) (lf 3309885) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530086) (lf 109963645616186) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 132506789388489))) (node (node (node (lf 303109) (lf 62129454063665) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3359103) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 990909030104334484)) (node (node (lf 1543675923) (lf 140754603065534) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 14228185172) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 139103053766813)) (node (node (lf 84122774184073) (lf 3408153) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 15704719384) (lf 132504104607913) (lf 132504104607913)) (lf 56630151012419) (lf 15772442819)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 12885737536) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 131407546245291))) (node (node (node (lf 40134926082057) (lf 9445818464107210014896) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 66526963769417)) (node (node (lf 46732801122323) (lf 141304224751809) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 16912539772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115557171361) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 3227941) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 131952670539816) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 3539285) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 119860995244116) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862) (lf 68727060930637))) (node (node (node (lf 1417349) (lf 1693419987324829752) (lf 1417349) (lf 1417349)) (node (lf 57727649128457) (lf 15301910628) (lf 57727649128457) (lf 57727649128457)) (lf 9298023808193998979228) (lf 122610245066955)) (node (node (lf 117110136348821) (lf 3293443) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 13422960712) (lf 3154468903) (lf 3154468903)) (lf 14161633475) (lf 14967070879)) (node (node (lf 981886983818403986) (lf 3440941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 8265006124671490523280) (lf 3424613) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9150449853405299277976) (lf 139652607492186) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353743) (lf 132507057823949)))) (node (node (node (node (lf 1335429) (lf 140203907735759) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844155546) (lf 16644915320) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972254741)) (node (node (lf 1695919) (lf 140754468831452) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 68725987057693)) (node (node (lf 31338296188951) (lf 3244303) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446959) (lf 17046839422) (lf 62126769446959) (lf 62126769446959)) (lf 117111747322053) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3408193) (lf 12684861589) (lf 12684861589)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 128108474212521))) (node (node (node (lf 1351813) (lf 13577312605488242360368) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3539327) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 14966907031)) (node (node (lf 10403094675) (lf 141304359002361) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 15033491552) (lf 129205167022243) (lf 129205167022243)) (lf 1581121) (lf 139103322218701)) (node (node (lf 101715094446217) (lf 3522841) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 139648178307096) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 927851487757353094) (lf 59930430971973)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 138551351017536) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 131407411962027))) (node (node (node (lf 110512261243017) (lf 9445818463007429755056) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 1794139)) (node (node (lf 46732801187861) (lf 141303956250849) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 10201735192) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595480224) (lf 69825364451407)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674337476644) (lf 100067638165556) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1044945627757707400) (lf 1062977070778040516)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 15705210964) (lf 106115288703129) (lf 106115288703129)) (lf 62127843434569) (lf 13429734148748914294828))) (node (node (node (lf 1679533) (lf 17181909176) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 1917061) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244511) (lf 999920078253867162)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 14630920282) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 17114587295)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 109963377180726) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 1306066984232058915) (lf 3359079) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414164371881811994) (lf 131956428636256) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 139104127590605)))) (node (node (node (node (lf 1597575) (lf 1080995317913600174) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 138554572243056) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456545656852)) (node (node (lf 270353) (lf 1153060608667254972) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 12214919222) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 123709890978005)) (node (node (lf 31338296188937) (lf 3178773) (lf 31338296188937) (lf 31338296188937)) (node (lf 62126769446953) (lf 102264782405656) (lf 62126769446953) (lf 62126769446953)) (lf 7822338331541218279556) (lf 1013431976714698912)) (node (node (lf 1302559) (lf 3522881) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 136904835670185))) (node (node (node (lf 188423) (lf 141303419363561) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 1187845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95507501207548606221221916) (lf 14899789974)) (node (node (lf 12013723795) (lf 141304358969585) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 1106022) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568160) (lf 9298167940976811344076)) (node (node (lf 828746454143238280) (lf 3440925) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 105564391079976) (lf 12148170915) (lf 12148170915)) (lf 99135754527527676485877828) (lf 1603338648727093284)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 1071986469458690218))) (node (node (node (lf 237585) (lf 15168323762) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 13422862408) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472861) (lf 12765570287955624935450)) (node (node (lf 99516071190675) (lf 9482761497348356702400) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 120409073885339) (lf 3457321) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 116560312827956) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50033081294923) (lf 1062977070777794724)) (node (node (lf 123705863954585) (lf 3375457) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 132507057873101))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 16644087928) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956087) (lf 1810525)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 15302008932) (lf 11745452199) (lf 11745452199)) (lf 46734412161093) (lf 53332690018337)) (node (node (lf 6241394717) (lf 3506485) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 125356540198966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 15235063971) (lf 3285391) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559987) (lf 15301656676) (lf 105016045559987) (lf 105016045559987)) (lf 1745107) (lf 9298226494919463764140)))) (node (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3441021) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504365) (lf 139654889193596) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253)) (node (node (lf 1319057) (lf 141304358887615) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 12886007872) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866527) (lf 121510733455565)) (node (node (lf 84628054252196339615170568) (lf 3326229) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 8412670172896167501956) (lf 1153045214430625952)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 1117020815994978472))) (node (node (node (lf 1237127) (lf 141303419347153) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 10201636888) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 53332287332377)) (node (node (lf 7748434236364146507923) (lf 141304358904001) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 106115691421881) (lf 9298154428528259072156)) (node (node (lf 32437673631771) (lf 3359011) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 123156577386536) (lf 12282388627) (lf 12282388627)) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 131954818023496) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 1941613))) (node (node (node (lf 1286289) (lf 1040487) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 122610379350171)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 12483436602) (lf 1433647) (lf 1433647)) (lf 14161584323) (lf 140202833862863)) (node (node (lf 120409073868947) (lf 3195179) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 12080431156) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 7084274890716363292816) (lf 3490145) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614182553) (lf 15705260122) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 130307900350637))) (node (node (node (lf 1302673) (lf 208915598639164) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 17046741118) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705583) (lf 53332555816989)) (node (node (lf 12282175639) (lf 3178765) (lf 12282175639) (lf 12282175639)) (node (lf 16040452263) (lf 1917073) (lf 16040452263) (lf 16040452263)) (lf 97926681079912863791333380) (lf 53332287299617)) (node (node (lf 85837127663781805736280084) (lf 3359035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 12013887651) (lf 3457393) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (lf 1794259) (lf 62129856897103))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c33a41118bfe34ba087c11101e6044c0878957193f0e444374c2f9a7e1862520c9bf143a27624abc029004a255c52888d3118e22ec4688a6114f229f45388a4114b21a2430c89bf11da276438186c30d8e355a520c95714a20e4401480230bee322431a86c310e214843ae8a4114aa176429c87071a7a269a520c79714820e841d58a4919d629124abca37146200841ce83a7076229245228a411a0a325c1298251185e18d431985c103760242089c113022203cc6848a511a6629140148027004a255c65f8a5892af255c4788975193d3426089811101e600a401280231a12296468f84691a6e29f469c8a61039e048c49388ed137e186433c8cd114b9347e6848a591a6e29f469c8d1f14c134e651b8a310db618dc45488a5190206b46744d1f8052009401181cf0246249c49488ed11de26fc4c88619096e19dc3448415112629e2684c0250046255c478892b0246073c5308cdb1a71255e435875d0bee18d429080290046255c4d4853914aa35246848d1f1491044e089811101e600a401280231a6e29f445c88af14c229e40e78123124e24a447688ef137e276c6ae8c8919ee29626aec6c30dca1c0c33e8a5c8227044c5284d23877e21c268dc4db0a5d346622488949a2f057c20947e78fce01c2672c453112504460888d1b14e9256e47a895a822304445288113194a345a089c8bb1a71044608980f319ca29240888d1892ab28344aa4d199a32298469d8109146200846a48a550c8629642fb8c890c6a1b64297801b09b6189431086ad01d134663248d4914a904466728a49022604440798027004a348c2348d05148a34dc53e88b91a32298453c863f085a29641ab8c8912e61b944778a5d143e32b26abcd570c65348e01380251a6e29f46918d191a0a357453c4d6183760bf42554d5f9aa221fa6aeca45085a12dc69a83569ab720fc3ab4d599986323a6abc5ff14b9355601480270e6d354e289874e9a571fac6954cdf8922337a6a8cc3312e5353e19d840c9a9b30cc4e04d0b890a342a6a5c33b093610326a4c029004e008c437886b07920f143ae87910f1629045288a7114ca0c5c13987371a8f34b44a94d45884632b268dc0f31a36216453e4d439a62249a667c8a7199e22a26a0c2fd012134fe4e087091a7b23bc4ed4d3b877e21ba69cca7d1a6f217c5344d359a62263a684c02700461d743cb8d089a670f444374d31943a25c2697c6d30c65327e0138025193e21ba696ca1d13c934ae3f680709a532844496c9e11259349e3c8886a9a3f347c4354d2591de282a498ca151261348e4508d1b0c6629d42fb88b914b218fc5304d21941628344c84d1f94d21e5c1218a409a3b1e5c6594d1b8c8a192c52c8cdb14c1346645988af14c2192c53a4d1799ca292268ac5ff0dca19ba689c335081934463e0875f0e69343e22983b909993436224840c9a170cec1c44d0984de2902683c51500e1341619983bf0711340e20e887e9a0325d41378cff91e2255a67ec6e319f715ac33a4cf98fe201c267bc6890c3133d61ed886c99e70f041c64cf1941233be50e8a1a99db234c4354ceb878a28c41998c9719be0bf412b81f106d6130c4374ce991721b6c38e86330c6e18042da886b0a8614ba673c029004a1852672c86314d1338e1e8886c99c322dc4354cdf86660ee41c44cdd878212441c64cdb8bee336636d863299af22fc2684cd5845a0daa669c5f90d2e19ba4bcc8f512f1334637288a8999f1bbc4088090999b11540384ccb943a25c41a94cc986660eec1c54cc791e62712662c8c710dd330e30a8cc193d228044e14cbf8c2a32f61a98cbb938a32e64f08976996f269465aca1d137d32ce1ea88709963317c4ba4a279452289a657c6e50c712396472814a995b19f443f4cab867e0cf400f494f940e253a654c3c510d925fe47b897e994f009c0128352994b0f144374ca390b629a2650c5130aa5327e1e88353148926ae47989aa993b1f6c4484c9b87a23266468886c98df17dc31a496398de25c2472c93511ca258c14e4c9786660efc1c54c95919e21aa649c423069d27be51489ee9923165c0384c8f89f61cda646c1930d7a16342cd87ba991722e44374c798b1a31e2644c5f70c65321e3a987510b321fa40384c858ea61d442cc85169903170c6404c83855e1ef2640c301012131fe45b88a498fb163c3394c7b93de28a44a84c798b1e223a63bc85507fe19ba63ac49f093a0242639c72510ad31c640788b1114931be50e8a0898db2c840668b5a98d703043094c69869e319e102875498cb127c37788ac98c7064c2064c6182be19ba62fc8f113d1317647689bf0c25316e3aa874f0f1a08c2622c00b042e311262cc6070c0a007a62bc6a500e131562268c4298a70d041a1801e98a31edc3de82db0b1e01c2627c2050405313640a881301212436486890180ba237e46f890091b323640054c4b8e4e15b43dd4c498e4e1ca400f4c478016311602e88d9142a23fa621c7e30fc201c2620c56b0dd219aa61fc335087a103261ec7c1187710b443e4c3989f62eda61bc00b00fa237450b890c986b243403e4c3391de287a618c4e109ba1ed2617c6010c06007a616c0ff0c6930ae10f836e985303943124c2787522db21cfc399073e2d4a612cc2317fa301c3af8c149847308c5fb876717f5308e3b08771180930860b0800d00e1) (ReplayFast.packedGroup 6 0x22ec45c88ad15c61af43608aff0bf22c2c47b8677150e018c0308a3b1cf2102c19d8c53066a2b6c73a8ad707261efc3fc842d0a1a221450f88ef12e60d4406086249cf32a1c51d87af0f4e215c73a8c529c1323dc7048aff1ce720244564e6d92e60d42704c7b111ee020403f806100be22b473c840b081a198c0b18e09003239b442b46638cc6057c73988569cf339bc5834e7590aa15b462584090ce939be19d8da590ba2b6a3d8c8f7150e018c030805f1476222c3d8885518a60cd41ff846711821af462cc6750ada2bfa3d8c88b11ee020c031806100be1ec423388bf11821b0435e85f91ce91ec644584151cde22e445e88f70106018c02f88ad1b4a1afc3d8806300be1afc5438a3b18b2198c20982af15fd3696585867700c6017c43f8a1f11de279c6d288571ce6037c31284ed15fe2c0c3908af7184a39de3e087329cdf222c47b808300c6017c36086bd0bf239bc45b8e75915a1ec642b8e730036057c33a84130f6215c2739c08301022a1c51d8c49102d39be7378adb1ce321745834e6f80be018c44586c10d7a17e421e88f7115a215c7378e5d11ad39be0418081150e28ec45b8d05102e1ebc62480b5082539b63d782b29cd7027c04e83d71c9d39a610287349aab355450d4e6587a23992733c8bb0142027c24883c509a13996050809f099222842694e63884621fa730c7bf1cba212a72fc8ed143621ea72ec80915fd396e03f8a87025202b40834e59944a25e41a74e5790321ed272ace2b15b5393e072813a91ef23dc7104e43839e10b471ac70310fe38ce67789d89c5b027c04e89e581fe0f2c09c48f79c6619dc04f809d00c6017c36d86e50d7a390c7298adb11ee2b3c07f8139079625c247bce5315b623dc4b8cde7160d23de58186e515de1b6c57985f70d86020c04088af1a7621bc56b8391078a0f245718ad3039e0c5c4f288a7102e393c25e898d131e23dc47689c912e2194c1a78555042a38b457b49e5915e21bc1e48ad3078a2b8c435875d072234ec56b806100be11a471a849b09761e2c22e898f15ee224447682150f7e279439a4e5390c62bea728c13d0ca9393e20a841711222b7c3d3833b0815393620a87bf1121392e0608e3a9c9311a44158e478ff6229a722c0df06e1390e02f80630db61b9435e8e419162380a71fc0ff18dd38f64318ada9c7713b43124e399c26215a71bc2150e6938d60418a8706fa0de431a885709ca14ba719c06300be388436d86e50d7138c63d784129a9f2b7c6a78ada9c5f21645834e2d810201843ed87210f76215c19d833d056138ae4308b0e9c531efc3994e278c7e3832712c0cd06a5388e31d85d90e0138865878e1f90be2bea4beca0d12f927c650689f09c3b08541a78cb1191d14d641885350c21386e07f81389c33017c51d80ff020603aa479c9c51bd623cc5014e1780c228ec0fa82309c2b1c8457f4e138032006c3954d779aee26fa701ce0315fd34f66248afe941734f45054e11842a1cda707c31704e138360e787029c170f5c09d4e0980fe017c703c0bd02c5381643784bf010201fc2248d3b0949380e05180a110121f544254e01862e20aa6ffc4fb0c2137f620a834e9bf70f241c54df987aa21b26fbc69b112537d60e78cbe9be715c433a4df1916222424cbc8b1111d23d647a8996986730cc4f34def877e0ccc1b54ded8bb220a26f5c5d9106137a64308ada9bcf216c57d426184c212d26f2c4f90e65378e33b84ed0c4d37863df88949bbf0cdc19c801e9bbb03041b74ddb950628dc04980c50196311a6ecc41506d5375e457888e9bab0724064811c91bb285c46e4dd3839e12f2486c90d00f9374616082bb0979373e0e38475097537361ea82949b9703241a84dc9819a18526e3c417096d371633c861091ff23fc02e44cf8916133a6e1c0cd0c2537063bb8dbf89f61cca46dccc30e65236646d88d89b7b10b443f4dbb819a0d426dcc4fb1b6f1ccc660861099fb17fc67e466190ae139c6ce8661111d36d610a8db119621cd26d9c471113536c6066821507560d4a6d7ca15135d118626e858b0a39117e230806b08bd36b62fc866e9b57224c44886b51a5536a605b8106999b115c6664da78b2a16443a74da58bfe17dc35f4da387820e1a6cfcd9f1b431abc3f7888e9b3f33e444788910d6233326cecc790add366e45288a9092a32026ccc5970a2d365e2cb851c9b07360c6cb8b390eea2ee26cbc7810ee62d026cac09f01461c745794d93807e010c31c4d9180c2018c05187f7109d363e5e2877b1801360e6c18bfa9b1b295c3b78a6a9b17361c3f687eb18ae01c46c4c4571125361e447889108aa315a6c2c3ab008e048a6c1cbbf0ef62d1a6c0cd8117761dec5a14d818ec61d9459c4c578d4e315a6bfc493102222aa6bec491115135ee42886249af311ac25b4d7791da27643814d75849e0a426b9c251071535c642a8388935328044d44d6f8db235b629586369ad71efc3a74d698e1e04e26b3c5130c51359613b836e9ac70b5c0384d5d84760e2a69bc75d0f1634da6abc80918fd355650e895291e327a4478897506a534fe1eb886e9a730c5c1394d379aaa2992697c22d0f121d4268fc7210f6d328e3908856821f043c6518a749a130c742644cf78052009467b4913866a10f41b548eb80fa23ac4894ceb88460fba65fc5d90e0d255e42987b68227)) (q (ReplayFast.packedGroup 6 0x3bbe5e68ce990c62dc24f4c31f10222132419c8b71a4e33a46f887e50faa1efc44986771c0621ac3ae87931066229445386db0dda1bbc77c8efd092612844f48eee9df317dc6d58eed805a00c431249e9968a3bb410a873513d228044e18ef9082e2e7c5d18ef717393be65c48b87171a3bde31d8dfe9ddf2e3c5d284171ddd33a62608811101e202470188b71dee33a437285ff0d4a22a46c98091036606dc33a863909c615c2674cef7032622dc70184c1101e20444048ef900de2aec04886ef115206b40db8ce919121ae277ccef703261304408880f10120d1c701845d1df21bbc77ecabb01213bee3c287569df322dc45484bf10dd3bde45b84c1132e20cc4354ef58f2621aa4e2c9c50c213bce169845c898322dc260886a9de3211c42687eb0bdd130645b8e03114e229437686ef09821b6c20a875d0f0a1e443c98ee91de21284048803f00862a7c5518ab3151e0e9470e8c6f154d3bc620a84a505e6212c3df87d51ddf2fe4776cb451dc20e941ca8b6c9dd717dc3114ee9907a17bc2c9888e8983124c22a84570982024451a8d2b00e2223c2c9884a9c0722dc7014ee5812231d47724ee789463b9637788a89dc7218c58a4ee1842a3b6471b4edf9586024274cce990c713b7600d801d1cb93b6e337867109ce15c26a3cd4704dd242e50a890a9db332c41a74ed789ba15c276ac02d031e34aa769c02d0062189a768c8ad114a122c46b4ecf8c22330439b4ecd89360e3a765c8af11493b2618b88309d8f1d7c3994ec586ca1d4a761c7d315fd279e50684ed13ce1cca6efca3b150e377a760c7c109f621ec75fcd4d0c21270650689c09d7b102442b4eab9052397e72f89fa9a7b1dcc43d8c5398661cd23d8ca0d13cd198e6f38b070f6219842ff88f7010201fc51d8a870106018c31986311a7a22bc45488a510de3af41be84a50cc6215c2028ebf18a5198e04087b11bce2c1c69e88af0cc223dc45485ff0c6621bc1be807f00c6020c54388a51d7a1294318886b10a6139429787910cc6205c3d686749a7b19842ff88f70c6218cc51d8a871caa040c7558d3c925328344944eab9d5632ac75fc4e30ce93af61be83dd097e041c6d488911d661e8c42b47b18f623ada75dc8bb10dd3ade7298ada9b2b23446994c498f6619d23d8cde7160e19842ff88f70cee1ec437986971b2a2bac31986311c5a234c0818e19159e2b8c5858a3b150e3adc56b83bf06660dbc43888571892139439f81f70e553ade21680cd074e39b66de8e11943e283473647b19bce2c1c33085ff11ee017c51d8a8700c619dc3608c890c6238b40818eb71c222c3c3d880e90c4a136c6558d3c8f6319842ff88f71bce2c1c318807f00be28ec543808300c634ec19987b110ae058462484e51be53ae63c288709c232c2c44c8e2d15c617fc02f8a3b150e020c708886f10e223543c8852f1a3613943128ea701d1384657d805f14762a1c04183bf07922b5c0748ad31b7a189450f84ed1a36283465089e715ee1d947084eb79cce38824d3ca0d134d3ad6390874e9d67006c05a8df29d631ecc2094eaf80fe017c756c0bb02c132ae51d8a8719553aae03f805f06760cfc0b04ea78666215a751c7c11b7d3a3619d88569d0f13ec30c4e2f87b2132269ecd3d10ad198647b80a3013e017c03186610d721afc7438e8d1c5e2c3a74fc85b160d198633089709d3314bc00d801d09ca39761a288569c0b112425246619d321aac579866111ee19dc74f8e1f161e229472e88a5115221bc57d87fb00c2017c75187bf112212fc702845d093638f2751cafb160621ac3ae886f15ee3a8c3cb8ad31d4e28344fe882b062e2b8c754ce671c793a9e3cb8ad30eba279c71b8ad71d4b34ec71e4ea396061d74573879d0bb20f6c1ef882915c62b3c4ff81cf0c9228044ee87089d433a3c4c94e9f9d323a764578e209d3734944334e9991ee028c04f805f00c61af438e8de7160e3a4645c8e2099e333c4433466180be018c3308e910d793a5e23483869d2b0cd46514e919d223882749c87106f6215a748c8f70146027c38e88b912e13a26326886699431e2c6504d4f88d211dc2388d4e8cc319844b84ca18146027465046618cc23a2457f4e8f940227fa746c8c50e393a2e2ec85369d1302040308a3b0106018c3ed87210f6e1ed42b7801d09ba139c1588c5b1d070cd442b466191ee02040418e831d12379c5838e8b1d1a2064030805f010622bc448886f115212fc702845d07f20fdc33087ba9d1b020404188169d17020404187db102d3a2604080830e42205a743c8b30e393a1619c88569d072bfc4048e209d031e1c6a94e7f8fca028c05088c31cfb1e144274e7b8bee18c273cca0910cd39c60668cb98c2627164e28cb906a138263ed8afe98b3105c1a84a1b8f0e213a487c90f00f926be50a89af0ab9282e3f28df093bf073c3818a0b10cd23be45a8d7c91db27844ef47b18f62126c56d806300be23b447786bc91db1ec424d8adb11da23be45c8e7091db1ec447b8a8700c6017c51d86c10bf223b442b8c53080a3162476c7b109362b6c245889f08d223dc4768c7f1ce123b6429805f00c61b042fc8af316162b8c47b8677150e018451d8b0311ae2bfc624872102be2bdc33a87c10f66104420a8467110a39ac50d8acf11da0e740e7898f096d1ec647b806300be1ec470488af116e) (ReplayFast.packedGroup 6 0x7a4c0ca85003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f49679462007a044c089003d00fe01f801e80bb262c02e400b9316002a48fc98b123d239e4ea88e680fb27dc03e48e993ee23a2471c9f711c5238650388e0928f281c4a34923940e248a48dca07123523f650388fc92bf285c4af4945942e251248cca171231257650a895c929728544a544d9943a13620f7ca1d03dd250650e89ca927f28744c049099452242249cca29139102ae4cc80aa926f26644c1492f933224ba488c9e1122105fe4f0817e922b27844e744d993361362488c99d09b10b1e4b382c683df25040f74909927e07ba0bfc93902fd241649b817e81572454055407d922201f202ec90900b9240e481805c91d3241402e400b91d2002a473c8e70015238e471800a91c323840054c838e52320a70ec77b1c3934f63e08d3c9b731d8c6dc40bd817602f2759c6071d653a8e3b48ea29b37010c6cd4d8b9196362a7b2c7211ec937561d38dd49b2302846c84f8d87be21ca686c3351a193e2e3b28e369aff22fc6bf431b81320c6a0e8c09703a1074e04b81d281a70094069431981320c6210dc02704350866013821881eb00dc07a424b8072092a124c0390491093601c824c89ff00a427f4501805214022edc09b0bb5012e011804a8093008c02445df8136177a2eec09b0bb90136011804c81a300940684f898f1621c27a4c2cb1e913d364638f4c92270f444894f8381423e0a799c3cd1e65346e0218d1a9b3300c46cc4d978062365a6d4c03f1b5117d605185f48a5f010c297451b8062146a02ac03d00a917be05185ee8be7028c2f945f1814617c2074c02d01d103b601680ec81d700b407540ef805a03ba195c0a106550ca60508328865f0284197433181420cc20efc09f03bd079604f81e480a300f402841e7813e079a029c03d00a5078604f81e09903010c6404107807e041a12dc04104b5145e018851681e300b4078432d81420cb211cc02f0471078e04f81e284b3010412c425d8082097212bc04104ad1476018851c8a3300c428c451f8062147a11bc02f046d08ce0178232846b00bc11a4231805e08c2795c09f1e553d2e0168f4a9daf162c76b4461806211827c3c78d10e13e1610f822905653e0e164832c9f03073c1d384b69eff064c3608f7d80de119a7bdc04f02713de62b5866a9eef15ac3dd4f758b8a16dc4264f3d908e16e44274c4d989a12145b8848b1e793dce2b585c69ee3013c09d4f6f90c62f327b6ce5910f93dae1ed8f268f571eac3394a0d869e25ce50689729ed306042664f6790c22dc27b2c7dd0f6a162c3a74f63836a10327b0c7d70fb201c27afcc4311213d76153840a9217242c03e4f3b859e0aca78ac6db1151313678a8b71189a3cea7adc1bf0e113d66347843510fd3d5e064843506a13d560bd8350920f01744ea8906940319f45e349ff93fe28044ee4c4d9e2a2dc479e8f55154e2bac6264f0f9e1e20a27aacf1516e222ec79e48dd91ba002a7a9c6770cd5237e18c805d11be25aa4abc9570815268650389a09ea30ab42054f4f81820d427a6c44311213d2e057818301dd3d260f982369e8f013c0984f4583f607e42054f4390a61c8439282b308153d0633e887a9e7f0b2c2054f3d90c22f5a79dc85d17a53ce6157840a9e6f14a431a4f35840a0d3a799c22d12253cc62948630989b229c45486ef18993cbe37288ac9e5b17fc42b4f2989da14847944f2b835206040f04f298b921532793c78d10d93c9642f8bd69e2b0cec1e08d0b1e262f4c5758aa7070e094c78a8f2397ae3c8642f8bcc9e3f1f047884f1d91a621ce3cb88729e2b22ec78a4f1b8f2e21c278cc52d0c613c5e2b484ea9e2b229c45485c503720242626cc4d179d3c4e42d8bcc9e2320ac787c87d1e1b33bc4fd4e398a221d3a3f4c4130816061462847e78fd21f9a05ec0bd1c713c2e3ba8e009e1301b403587f29e0f17e435088931b5a3c1633582db030a31e403844a9836e06ec64444a78952022c2534175943e276c347887f02ea1c0a703c33b10ae102c20884991c0d3c0e35a86b300e13c0635786b100e13bf614382850aa53bc6036806f08b93ba61e580ff1de204e42a28ee910dd3bc60c481e3035e06b46b886329dd318d431b885507120e2c4508d609dcb06ec2554e9986de0dac0c780ea9c072e4c20e8ba8990b3214667c0310ea513062608ccf007e010404280871526325c7018e051be21f5455d4e0588a63812701cccf116e229c4048aba9b571e4c6fc4ccf9dfa380c45b8ccf1d320bcc40888b71c06229436d8efd1a4e3bc4774884b0f7e1d742608ee51e0629ac5af8beb177634ac22d88931b5619dc7808bcc9e0722dc7018d271dfa130474c881105e6128445286db1de23b94774884b0f7e1d744318b4f14962dbc5ba8d2b08b6224c6d5867716e23c0627d8db78c7636da772c7851dd2212c3ea8bf89d33380c77e88b71a4e024437781b71d32180429786369d331bbc6c9c1b70c6531d64318b6e937f28744df861089833bf445b8d271c060d1c26086e50bfe22a44528d9318ea204404884a3036e3a62419c78510d5130626088329a8301046a044c19dfa380c45b87d5101237c445384c107f231d43dc80171b3920ce77e88b71c0620cc7728eff902212744534ee595763b9277ec6ed18e1))) (q (q (ReplayFast.packedGroup 6 0x10862108f54a18f1f6c3aa4dcb8842372a862c42510fa0ae41f650c38f9a297a860c471217942fe2c485eea17b10740e784b6a1772b5c0098017002a272a500c689140142e628990b78bee189285ac18d02752a062ae89b300ba2a0400541a38346066c09049d38eca1cda174c2e905391a5634a88e913a542ce00a8998a16300544fb50af944642b64768702a05b1a3481650ab83da0adc14e50a9986621f2853c7851951429607f838918de0e3419e833f0c42136c02050a381823baa087c0250046043c08f50a18a261d5a84fc0ff026d42762898620a1370d3c20f9099840e311a84bc50d0c4142562ff9030a127031c30944f3921613cc61a50918196048a83cc67720f1423e44988910fe2315a846c1cf1625422e290853689e723fc27988dc9bff25dc4968cc712ea26a4066863f008e13ec6ff8d850dfa14f2844c4ed0ea5421e39087508d0f242c61a890f11c223fc34384f2a10b07e41584d8992a609aa6c3cd891886361a841c41720c1420619e833f13c141fe04a809904e541f609e866e89e713cc308507b89da1d5283cc415112541de56d90759c5a2b3a839c4fb0e7141c63fe8ba6a0df2244447845518ae3294525506d8f1621aa835c7550e4229ba6c4c6a71b1141a606690679ff228fa832ca670fb629ba831c82b10520c347ef5061819a3e0482fcd3506a1417639482a50f6d416e20b81c7096d41660678350a0af005c0098040a0ab1c843ef8754a0a7011c29e50518f86175c414504f842a1ce2826c21517f93c16449888f1e0a19ba783c5bd1dad3b4e3508893111e0b6c2fc8ed31e0e412c0c7807118f219cc0578fb8a09717e43508622a0931f6c60946878d161a1c480504799761862822c0cd197a40e2821c687205941063bd8c8ea07f388c594503d8c762e7281dc5d90c921c0281cc63f1b8540de57c8ab5121940d610a8e4b9a5a34c439b8e4b06a540ce2fb903181fe18ca817c241047a30da816c5d30e0140ae1028750a0531d4c3a782d90461409e18b84b4a04b0f0c811c0ff0711107e20f902184220d3a126c27304e207ac126501f862e2a2a80dc7db20363c0c447501d981a17645de501b8fe21c8444882d7059a1d543db87bb0a1a16fc6ce50198f0a40342ec8c04a02f290430850158e421f6c44788910e9e165c809c1930d7128be47a8a2ea0231e143a8500f862e0e9425a500d8f162eea805c3dd10e9402618b8dea88ff120423f890ca00f214c1c448e381a6238c48e500590de0f141e58b18a0071d7439a5001879621ba7ffc147188d3ff65bd8a4b15b62bba7fdc09b012e1c1a577cff70d6a1acc6218ccd112126be5778017002600544c1499f89fe26bc4cf4ff987ba21ba4d8c9b10ab93fde447889308ae310a7fac33d04ad3fce3438ff189fa18427f7c417153d3fb615087b89fd7189426d86349fd32fc433e8be29fcf1bb437780169fcb16dc2e085509fc73f2427286349fc311ac20e84b48fd30abc3f44fdf8bae17444864fdd81ce11441b64fdb90ba2e0a7ecc1b502c53f5e1db804704e53f565fa867d17cd1f9e3f380711fa714543aa4fd185f60bfc1014fcf811e16f47e6c7bd151e0ac27e5c77913bd3f26021803f0c693f1e0e787049f8b2ca47648b109f872fb433e8bde9f8302342e081070c693efe4308fbd90be2de27ddc86116f53ee60da81609f3b3e746064ccf805e333a7dbcc0b1f6b218c5c14fb38b8a1bc47d8c08b10313ebe017802d06dd3eb63948fab866e215a7d4c5fb1f4f1c9c42b4fa59f4a3e9c323864d16413e9e5db864b16353e965f88b2b0c922f027d1c33710ae07dc1b54fa186da0dcc19b823280ab027402a4f9f9f3e2ccc1ce8b109f3f0ec41cd8b149f3b1f045fc4f9b96ee2aec5a74f99803a07fc2b787bc9f2f1c9c394801e9f2b3e4c35e86209f2718940c886209f230ce42fe88569f1f040c1c44f8389ba14245634aaf80320ce45574f499cc621ec3e08b5c9dc3108c3e08abb1b3f354443e4d79868a00fc020838c959701b40b04ac78f6a2a3c3fc4ac396fe27dc0fc8386950f07cc5434abf87220f5c1df8b2916fa073c6bc4abb842a324a55bc75f16852ace5bb83cb16452abe06f8aab86de0db416b8232954f17e42b685650cba2a8e28c8620953f0e9454dc215069d2a5e235839b09692a4e2b684ea951f1ed416787bc9517073c1d884bc950f0b2c1184a7b98621c8428a856f0f69297e109873494731c144ff883094671d947704a31919a367a00fca73003d28a652d8a30943b294c5144a179496287250aca7b142d281e5318a1493ef29dc50349e194fe27da4eaca6f13c1273e52b89d49397291c4e749c9947e272a4ceca6b1391266e533899c9333290c4cd498b949e26624c1ca5f1315024651d8090930328ec4c149679472260201ec02b007900ce5198032804300844b34a85805e3d2251ac2ef1f050156015805480a300ac02840538056014a025c0950095012604a8048809b0254026404b806a012a024c0350091013601a804c812328d40484017802e024200ac0150121004e0098090803f2afc00f4a31954e007a514ca9f003d287654b801e942f2b1c00f4a15955e007a503cac3003d27de565801e93c32aec00f49d59546007a4e7ca93003d272e545801e93932adc00f499d9566007a4cdca8f003d266654d801e93172aac00f4983950e) (ReplayFast.packedGroup 6 0x446c3df875d0bb247dc8eb882923e628743fe88bb14fd47de00891cb14b61a24429802f00d2446c3df8e5ea3e7214c008802f00d2472c88d87bf001e00348eb8829143a1fec3fe8a7f114a229c37786ed092602428eac011001e003427d86191386271c62f897906a608545218793003e3a8c4ce4ccf87220044007800d10de333c51f8d8d14960e4c50e919523d93636016802b213d333e008800f001a0e9c50e88bb23d91c3638688f3872221c2386c853199e299c8e58a5b006200ac008800f001a23cc2a9886b10e2267438680cd147e0f2c54dc86314951c368e58a5b10aa0044007800d1536266410a835310c625cc50b8a1f06760dec52786331cc61c348fb4a9ba396296c42a8011001e00341ef83db0792294c216835112e6287c8f991d491e7214c6678a672396296c52b84fb11e625d44bb8c5f198e2a6c6c68a4323ea21c28fbc68914c547d68e58a5b10aa0044007800d07be0f244e486430c3247ce33b86830d12260c53186d30cde46443194d8d90a6333c53391cb14b6295c27d82151b1a1cda54dca5710a6333c53391cb14b60044007800d019a28fc43883dd07be294c4cc842d1c3923ce4298ccf14ce472c52d8011001e003447980cd147e21c41ee83df14a626642168a9a91e7214c6678a672396296c27d802b0022003c006802f06a20d4c2168215143a290c67683db052a298c18283270d1218ec00f86190f821dcc4794d9f9b3e0d428f8ca1f10f947be3c291db14cd2a5e18b8a96a3db29fc8f5c85f133947a627d88daa3cf08543ba831722da264425a435986b2019c032833b078a1172832d06514cd479609d81370356078a8f1c1cf1aee370a832c72d20ca446a8f0c4fb042a3b3a8efc42d0e1238cc44251dd891622ec45451d790a600c4017875323ae1e1453951db8022003c00687930f22266470e8a56a3b313f427a8c46a3af214c0188011001e01a4006802f22361d4c3c587bf0eba1e3452b8deb062e26628eac011001e0034681898b066a36f44e551d38f7e1f043aa8a66a3a316f433951cf836612928e6c00f001a114c2218344a397215477651c9a24a12da8e3c52f0c7147160d781e2a3871f342178884a3831f7c3ee8070a37f0f5c8dec0e506d946ee3c88552a373116422d807099232244447845908b632426b1c891111e1d440c98d629da73b4c3508893111e112c226859900e146de234840ca36b19e481c51b185ae46c28d9c1570ce546c60c28466a35f10341668412a35b344c20882f91e7546ae1168750a3530c5c3bf882ea34f08548b651a59e16468e69689faa29710c40e484bc8aff21f443d8431085e15fc8a5516d8f621cd2553c5f922c61a5c867866f154e19ca263c6ab111e224c16d916d00e2165438a871f098e46860d781dea2db062c0c7916ca33f126c205519d95e600540098a06988b083c622519b88661f3443e5199877e0e1a8c7c03b1202463a8cbc4230d0632e265dccbb0c25465645d8ff8a327230478a51918362041a8c7c5af034f069c61a518d81860d42506c42d074e28328c5c8d1214d341e31186250326341a7e6c8531f9946262879120a30f005400b803e83bb077409d51858c6a460e2e08d1aa303170c68d517f9962274a41ec83d0e3d45f604d80950a7a2b928bdc0ad01d145e6192884a92c7258c1a8517791a63fe28bac8d3194945ce3e088288f9f241c3e75171943224e43294937926e28928b7c30f096936ee1d38dbaa2db231435586290e3e1c642db859110d6151c2f8516b85b611728b4ceeb0c4a1aa48b3c53f22cb136c28c51638bf21a5c31151618d62224a8a8cff70d6245428afc6dd0db2415a8aec03500722ac410a826ea2b7026c04c882e99f31fbc67c5159a0fe085457a51578e421f6c01780310ea9453e8a7809f014623dc38f51558d563baa8a9c9fb105145467fb8f5f08aa3c028a7c09f01461c728a6c8f90095452e2ed805d1375413e27e87c3209d1a063408610a2930eb41d28baca28f105c81351459fde2f6a8a1c3050991450634b913f8bf2427289ec3b1218144ee89b842711fe1a343e3887a884f1a3c213887ea1a30cf486850fd8bb2192481d902d0e0e1a3c87e51398a0226844815137884a44d63e4887ca26738cc43d51318762073c25d512f89ba44b62c58518a25738cc3845129a15e398a6bdc78b0a2635ec3a9512791fa240a892c8f513c5448e380819d0e1141ee102907aa24317dc310493d927a074a88fc7c7105144762ec8b38a2371d443aa878b0a2d44666a88e62a22f1e444385115875636ea864c3a5072a4322889c5130c4944463908ba8a21f0c4c3e4882aa21b1d74438510b9cc638cc3804fdf81363f7a3e7c9f30f9d44261d39082a20f0f2c43851058bb21ff44145103867e0cf450e51019272275a87fc471201f105c80750fd838a243287dc5b50be53ee67dc8672a1f310541a850f79dd6433c6d650d7a1ae19aa87ac7d30e9d43ce3aa90f1950e1eea877d09309e543b630390eb867e215a874c5d921b5437633f90dca1cf11c4872c4171f01438e19e90e18e52215a86fc33d18e543760a18654a1b71e0482950d9a19e19ca86bc1b50ce507460e8893d80fa24f286ac7070afe1c0a869d0311649434612a8386a19f060c05780e8a19b24fc4c750cb8faa2ea2864cb6d20662c626b8c0ff1ae240c27aac7db1129)) (q (ReplayFast.packedGroup 6 0x22a417f9068a4e349c49318a3ea4e3476c53f800f001a00447d789cb1dda296c52991ed243e2854937c8af10dd49b67198dbca4d7126c4535269916222a2932c8bb24b5498e6c68a4aa4b7217c53f51ed8022003c00691ed001e0034008839123aa29dc7d789cb24b6294c1d283a7148628fc9329262a4cf1e5c4e75265949600b40159265070a04da932c067005600bc14682910f26474a931ca4b06b2408a92dc39123aa29dc525835909220e2407f8a4b07220d642488387071222ec007800d00223ebc4e5806513920eac521925b04fa13440d58c8b03c149560079254a4c322ec436525f8d12184292ec8c710d9496e1c8886d24a722dc92952598d8622a27d7c3591f5d495e20a868910fd492e33585c50f69483640986e91159474e179832ca14f22b441b88a8a0d70f0c07f8d0a9eeb03fc0884a6f893622b2018ca6f006131fe17e82568063003c006801123da292c8ea8a7700ce00c453988b7214e1e1443683c92496128425183290122419c7ba8c7e806300c423491d28063475453b881d006200bc906906aa4ab0bfc12b524d862e10b4788520da41a4954525835900ce01a439d87f510ae49341c3838f10d218ac454524d8022003c0348257011e0bfc17b88ad249a1ef2906c067006201a4017920ca4ab292c1e48f270f1a494e45d8534a3a700340078011142a474c40e91d514ee292c1ac806700ca00b401784910936294c2318a4f06e2272c61d8a2511ea403c52183c90f1a14d2928c317096a21f4927ccef131d4936333856ea497292c1ac800f114e22a483388110372492612b838ea48f292c1ac8387071e03fc1f35157917e124445350c7939219144be4a6fa2ae29ba2efc721218d168e2d185dea48b1c242d285dca48713bc62351d38022003c00691d2a15b42b44ca524188920dc28e9c7c123a627543908a66a0d31b7c834523f8d0621fa91ec6830c2548ee18b92398bb220ba810c429204102ae06380aaa46f1a247315235a4622672919c2ad082548c642d89f6a45f449c024497d9dda28a2130c393143e28944b9897d11ea0d3c1308376a45b263c6778dbca4570bdc3db5229855a1ef2913c30109594896156849d0825488e1598410a133084484c5059885641626e3c39308d6371a8e5c03100561e548e552218d86229290fc42d243b0334344863f1971486e3c983e0a43321bc435878d07c1485e32184fb0c2939b61c980cd1cd9485650f8dbca41f0044007800d1d0e273c90a8a730f22483a90ac7c111093a1e3218e869bff03346ff521391a21e4443a5041842a4102193c793064d48460548148886710cc89a520f806200ac8e5520d8eae1fd43908752a41717e4313498591d22612776c5f71dd94826348887a886f23a44c28436a40f03348cb520588d21b0c456505b88de416a901c8b31149480642a8632a3ff1b5445451fd84a612341c651d3806200bc8e951f9855a1eda1acc011001e00341ac91d793ee475642d8a6aa39b216453f4327805600bc19351cb8bda154a895c1bb036a103a83cc6df18e141a63708090864f0c9c14a50679022203c048506591a634ca525ca4b0022003c0068a9b90c626721acca6b06b2291c1998a9a8e1b03f40f14359801a003c008870d142a0d6445791ec9bff08546ff83528a6b019c015802f05220a54178832c86b321ac006800f00221c3450a91cb10a601a40179065193e0d6452b91cb14b614d48338643019a13ec3ae800d001e00443868a1520d2323c10a8a43138b0f6c4374535a396296c006800f00221c3450a8c9f0a6a29cc8f7841511221f54537453586b2295c8e58a5b09f61d74006800f00221c3450a8535199e2724066864320d21ccc3df888f112219dc20a89c4a0d327ac4f68cc712f20d4483c8618999f0f7c437453594a60d6452b91cb14b613ec3ae800d001e00443868a151332085418b8ccf13d627b46968cc712b625e44fd8273069e105444988910cee1efc29a4ccf842a323a1acc75d001a003c008870d142a1e2c3cb879110de299c4cc899d003e0e4410a8ccf13da3e2c3df8891082a0d641a78a4b239a25d41218a5319fe3f0618b826a999f0e448e58a5b12b625e41a980cd147e419c1e58a5314960c5c121826a8e1b472c52d8011001e0034386875d199e3f044e7878b0f2e1e445338999133a007c10a885f0f821cd453f8a3313da10b44bc8a1d06a622ec8344fc1999e1c348e58a5b00ca00b40158011001e00347e08a6723ae21a48fa8a630d1218ec8ea80cd147e04ec09b81bf0356078c468801f0f821764895887aa3eb22e48f9ca7f23b7217c53551d7a396296c7e08a6709f6333c386875d0022003c006886f23ae10b450e906707b60334321899923aa085443c88f10e71475e8e58a5b1f82299c667870d23b60044007800d003e472c52d8fc114ce13ec298870d133a1e7475183df13d6272466380cd23e93f06298870d0eba472c4298011001e01a4006802f22361e343c287bf133a266400f91d714c647e443791f310aa00446528ff91f8218cc31891fb9b5202342974fc190aa00440068fc10dba14bc6d48634a3e70044007800d13320d1c42a8a3b14a610b418b91f314fe3c5436d83790c6618c445283e101fa32028fcc8d31172294c53f91f7885a0c5c8f9c7fd1e21475e008800f001a1c343c2801f133a214c01780692396) (ReplayFast.packedGroup 6 0x36b24e4cacf002a005c00989c8a23307343458702a18f02cc07650a5831e03a284fcb5f10c62d3a847c85720d30dbc0598d2aa0cf0c544864c91912a105425e400d801a3242769c00d1da5415e00691b8a03700348af4ff7801a461a67cc00d19f13f8e00691c09ebf00347af4aef801a2bba6b1c00d1ac5341e0068d06898f00342634f05801a3c127e4c00d211d3d8600690a49b0f00346c34f1d801a415a3f3c00d0fcd3c0e0068ff69e03003480d47e9801a1fa2043c00d010d02160068084807f003401f4d79801a35e2044c00d0111010600680409ddb00347e44043801a010a74cc00d1fc537f60068f029b1b00347804d8b801a3d82695c00d1d3133d60068d2a946300345184ccd801a3332643c00d1b15315e0068c5698b700346434c55801a316a038c00d00e131460068c50988700346214c45801a315247bc8550ce623dc33a4a9b8326061c2074a7790be2782535c5990a31299e00688551f91298e2c5856e94b70b4c1964a53830a0582525c7c10e69291e16582b09487114c0c68892947f06340f0497d830e058a0d3c5a5034d23c691a800d008200fc64b8a9b142d182e1b6837107aa08ca034c00d00d114d6459888e84fb10b4442411989fa13d4622402f8e6a297c0174069919a4542018c213005f0824623402d819a260a015c105071100461e4800f8f2621d2006ca4b0022003c006802f0056291c01683bf077a431c4fb402d84fa00ae0178031005629dc1c88011001e0034776926314b62724034811907560e9c4e78a6314863c7450e402b8722292c016802b075e427c51f403194d60044007800d246225f40178a4b0022003c006811914c600c452183c9133a01a44e791cb0f2e49cc29a4119949618fc51f83cb24c500c60188cf480d3292c3218d8d147d00c60188a67042a25f40178a4b0022003c00683cb078a27245298643019a273c4ce80690eca254c4c788f11f16274c3df860b06a625dc4b98cc7143e37f49078a15118a349c00f831704e6046425e4dfd8022003c0068415085a2854462889099eb47d44374ccb8f2632524bec00d001e00444be4c21a232324a017c02f14d529fe18b8f0b1d922a2c2d385da94e722c44534a4f8362058a51dc775234d1dc63b88866930713ec661904086b3231443540658852085c1ab402f8022003c0068a4b005e01941e4923081230c44109826a80cb019492d40698062299c033c215199501964c18065149600c45338011001e00344cc87651bfa294c8f6835900ce126c3728cf5115222b43fd906724aa007c1c780ff139228ec5318a4f00d210548cf82fb012248341594a4fa3da00c45338011001e00344c889931a4a3a3c4338f0b14ee1f044578a1494770044007800d117248c2032c98314960044007800d133200bc03291cc80d30044007800d1332073c54584b7062e11a45398cf520ce22b2032cdfd14a6293c2ff8a4b0062299c3b2802f23da28ec03380650022003c034800d1fde25dc6988cc71412219c53b83cb1dda272452d80cd10be184c53f86770dca19bc31981b11841260e008800f001a26646fe802f23da260c8348a4f23ae1efc5278a4b00ce0194008800f001a216c42f8a7714fe0efc1e58eed139611744e48a5b240e28544578890a3b7011c8f951d78062299c6fe8a53005e47b45258011001e00348e691d5882e28ca834ca4b20d2126c92d5069801a0044007802f1496019467a816323aa41a48e6d1cd148d41a6008800f001a26640188a6720d232c47c551d5801a019467a81630022003c4c1803114ce26643b2802f23da292c3df91d5139641a44bb8d31198e28244338a7707963bb44e48a5b019a48f43098a150cee19e444788c514c547560068011001e00bc52591cd877e48c2834c011001e00344cc802f23da00c45338a4b06b20d1c10a906907963bb44e48a5b019a0d5c20a840ca0d337f41ac800f248e3ebe12b82f7082537f60178a4b0022003c00683c5246133d65258359001e022c082924894af04141c7402fa0d20044007800d23b629fc01791d7001e292c1ac8491070e22ec12b836985fe229a017d06923b629fc01791d514ee1e5c9298cf4864f37f412b427d9f5e291a017ca571dda296c8f692750eba0044007800d064e27dc4338a0920d2292c6c691cd0022003400789c914960d64032849107120e1c082922b14c607840178a15116a229c268827d24a900be6778cb50062299c1ac802d0022003c006802f0d12495c7438369019a272a915ca4b20df12448c94dfd85fe48aa193d27514ae41a48f68011001e003493b897d14c600c4533800f001a00447d789cb0eba13ec1938999042a41bc4f589ed198e25e430886770d1228544638dfd112541be018904114cd0c9e0188a6709f61824007800d0022292c1ba8a3b00ca01a4193899d003e499493c8ea30e6628543df888f20de1ae293cc03114ce13ec007800d00223ebc4e589eb198e498c6e489c8a4ef234c4375275a3aa29dc8348011001e00344ce9273a4ca21b2938c469115935760798d5ca4cf073c08e51f38a4614e2834c011001e003491a8011001e00349388a6320d228548f7c8c510dd41a69388a631dda296c52991ed23e6003c00680111f5e272c216803114ce22e48348a4f10ea47bc00f8ee1187a290c50f87b1133a3a8c933506994960d6424d88a7070e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9613f8afb1c3e2c3c45d8e9e84ff2bec13f8e9e899f133c56f427f95f62a8c58587c10ebe1ccc52582050212020403f80830cc63a9485d8f8b04fe2b4a98ece9115e62a0c0498a37074e10b48c68f59188d4c6e1ea886e95472bec3af8e1f161e198c6f38b07115e223c98c87bf15f60424040807f010642ec7c587350e662b4c102827f90de09fc39680a1013a017c031828f0f2e2b9c27d8aeb260a2a8c074427f84fe21aa98cce1f161e22bc752cea515f54c5600c9314993f22bc64f4ce5916a339298bc7c110f54c560f88d2aa627180c3008980a62313ec987c689137123ae84287b6900f23ac403530d911e2c2a985c08100fe020c199833b21763fbc56f53098922368a983c0c1082a0db23b8c64b0ee14c1631486230bf61462551c01b0bfa2a8a981c01b01d14c066528ff9020d4bfe1d59076a5fb1a2443d52fb8ef6011c1d881cf062e176438389db13ba25544d38e8f04e6414c3988deaa5f30afc16284bca5ef161c2c08708a5eb240447d804a9c9717dc72552f3874e487a978c5f9135d4bbe1999198a5db19e438152eb86763cb2974c1f104654b9e3e288fea5cb138c29752e38c06215a970c7d5111d4b7e12e828c98cf1efc63352dd81820d440728ad6a5b7020c03185f90bfa17ec2b78c8313013e0e2868f82a5b320643db52d788621a4c43f52d58d2213dc30852d3813e027402f813b027202b40775067861e419a968c7c9062a20aa7fac3891fea0e32967c7bf0f693b0e7618af6a59b325c25652cb8c0a215a964c20512aa09ca963c0cd06ad4b163b38afa98c3181c63052c3844e0dc2960c7811a73011c1d88d389d23379c7488b069bd30efc6f44d6b89da35aa95fcdbd229f353491e4e919d22453a757c4bf0cde215c19a8eaea57b02ec757834113014aee20e887ca573215430180eb06e14ade21784b4a56b15b433552b3862e392672484b4a5630c5c25e52af89be215a956c0ff02614aae1b780ad1a554aa60e28702a54f139429752a5871e09fc1c452a382be1042950c4fb15cd4a7e3e5887aa53b1f04581529b90a60f041c444bf95f612fc74f4e9d885a0d4270ac9b70bb9353e040807f01061b9436d89af0cfa2bca4dcc7c11c0a1cca3fbc68310f512fe428866313722bac31084e11c2a2bdc3fb8b030c46030427684bf010201fc0418afb0ebe2bfc394898101b2037c56790bb1bb222ec4578ae316160e9c3e0842d0e6627b44bc83508fef214433189b915d6188425f80a30142020404188b70fee2bdc390873d0e824a6a3fbc06310a2198c4dc8aeb0c42138439685190f2221c41c884bf119e2bcc45b8b0f1186234431180a30142020403080831d3a353c4c087290fee4a6e40d88489a9f2c2c571808100fe018402f8083015e036406f8acf2176119c0e7842d1876353c8f3d24f096d3a7642880a3014201fc04187bf10922bfc3d68729130202bc056867314ff1bc431949b9897e2144051809d0106018c3048e15253226e458188b723762c3c57f87290e4e26042978635020637a24dcce1515ee12fc74e89b915ce2bec53f8af31172376642f8b0e94ff1dcc75491e716161ff44578b0e93733a7403186091c2a4a6457b84bf10a6028c04e80610a62154c2a6875d10d21e5c2728ad315f6387c58788bb115e22e45718b0b15e61a2494d898f13f63b242eb8aff0e52260411989b918be2884442827d1bb126e60528ad315ee214c5418093146e1cd43998f8b041213d456b88e1005e2aac4dc843101ae29fc567529b90a634b467787351f1622141028dd8a533138428e4e9d9c2a2bdc25f87c11d3a2c2a94bc15f0ce537666ec8ad6a3cf176427d882923461cca25fce21229e2bcc435866310a2018c25f8b030f0a1e4457d8af715ce4a443108aeb23ce130458551e79cc23aa6344863b1b71398605180a11cc1381662f8a2110f512fe70a886f097e381456b44bf95ee3aa425f8b0b229e2bcc437839110d61d74331885100c6479c56983db07be1e5c5718acf243e2bac310929189c214628f3c7c11dc2085456f873518be28842678c3b15c5133e050809f099d3aa625f886f00c2017c57d8e051d52119a702cafb077e38f225fc81d10de21ac331808100fe01840318893111e1cec3f987a3114e12fc1df8e04897f198c449886f111e018440e806310d61cec3f987a3114e12fc571846915ee1efc20a914f15e60e44428808100fe020c85d91e715a60f7c3cb8acf252641849485295872a28ca949c4e114d54a463108aeaa51f13442458464a51b17e442b528b885a367a944c5fb212d4a1e276874e9c133824585528581ca188a941c41d16d54a062248335081544b6618912ca4ff23d425a527d871631fc1c4527b803603aa93cc2af0f7527e61b7836b031e27e293bc33506d649d6222844700e149ce19b872506de0dac3a88753031e16644fcc2db00e123ae47589f8a4cb0d041a18a16a4c7127492dc8151159495e1ea83d700a14956429840b082606147ec52538e4a1d52924c6070dce056c33752478b36064c0385231866a46f2915c18102c5483e8f986b11b1a33d48fac44b112147ce449888f089a33d28f6cc4308b6224a8ebc7b10e6d47462f687149bcb1f2c6f251cda30e472e37791c1892a22a28dcc493114d461e56d80150026005c50b515f8372041a39cc029004e1ce28a8c5f923a2) (ReplayFast.packedGroup 6 0x269c47688f504e209cc829853b0e121c1c25e84bb22960bac1608583231d28ee51d8a4b917621aa51dc3c51ca9206e13f8af701460284040808319c228ec57188d1109e21343e9881a94772c3c51d8de915ad28ee5678e9115e6073c1c8827f15ee3284573864915a6011c3318c3b143e24a485181228cc3198c13f8af7010201fc0418e6b21761984581878511d62b8c61d842d074a287c4b992dd1dd523ae468900a8cc3020c040807f1cd642ec13f8af719422b9c7488af30bb2198457191951c41198676489fb19de30ea13fc08100fe020c70f8b0f04fe2b3c4b88aa3149622dc58186611cd642ec6c88a1f147636445108e8f143e1ec44b886611c3e2c3c52588af116e2c0c396806100c61fe4551866304fe2b3c7488af3097e028404e808107be21c43ae879715ce176439a8733105208142768aff0ff60a3431092db11d53646041808100fe09fc56789710cc239ac85d8e1f161e292c45d8e6115c5198670f8b0f12e2292c4578b0b154609fc5678e9115e62bac6c883d710e21984569879715ce3aa457d466192e2387c5878a4b115e2c2c7488af315d61a245518e0512e2364470f8b0f149622bc5858e9115e62bac3448aa31cbe25c470f8b0f149622ec57188b716060c5c13f8acf07ae21c43ae809f013a04e455186611d222bcc25f80a31bd62b9c39984ed0a9a18b442b4d919c3e2c3c4b88a4b115e2c2c7488af315d61a2445b8b0311762b8c551827f159e020403f808321764b4c13e83df143e28ee51d8ad2949725c47328afb1c82292c3c88ae716162a8c7488af31b223aa45754d919546020c040807f1b2242ec7208e65149625c43c98ad315f63e2c4f68979042a1e44331872d00c64c1443780c107220d4a732c083010201fc6c890bb1c822c2c55189710cc609fc5678e651ff221bc7758ae3072203049454e659c822c2c58189710106020403f8d9121762a8c13f8acf1d222bcc57592d30d120f741ef8ae315a609f410a877518a5390670f8b0f1c82020c040807f1606364485d89711c3e2c3c3318893082a2a8c13f8acf1cca2b4c10a87751d3e0e441ee916d15c626444fe92b29d3f21bc4b84e6592e209fc6678ace9b2325c413f8d3f159d2a8e33187bf1b222a8c9864d9192e2387c58788af116e4a74585466192e2198c70f8b0f0cc239941af8d910f7e225458587c1154622dc5814d919b22198419b8e6506c23a7c569833515be2b6c70f8b0f12e209fc5678d3f115e22dc45d8b0b16062b8c20e92bb1d5f493c54b4e6584fe2b3c4b8866107ae027c04e813a8cc3387c587897104fe2b3c33088af1cca3fe45714ea587ba4b4a732c66112e2198c70f8b0f115e224c20a888f0f7e020c040807f2176364456d872d00c2017c257839308ba0d0411b8e9f15a628cc57d466192e2387c5878b0b0cc222dc45d8b0315c61f047324661961625c413f8acf1c3e2c3c5518e6515c60f743304e658106020403f90bb1b222b6c3968061072610b47328adf068208dc74f8ad3042a3db274fc97104fe2b3c050809d01020f7c96f4e65885a364456d839312e209fc56780a1013a020495d8a1f12e63fbc1a78ad3040a0f7c14681fb04b936464b8827f159e387c587872d01420274040807f00c2020c73383cb06660cf457190bb046e36441c1828d15a64c2c4b98a1f200225c470f8b0f1cc322bc45b8b0b187a2c0a6c8c27f159e027c04e8138930b07cc119443b930a10ea6a7cd31069d32be15787b6993f17fc657496b885a469c8f846618142027c030805f251e134a267c251070d0c6e00c80ee84ff19844b58b0b15463a445798afb04fe317c42d8b071442387c587808100fe020c64f841510f619f418d89af1a9e42ec2168423099e2b8a6a7c4bf10ae198c8478eaf1cca2b8a64fc66112d62c2c55190a904fd2a8e70f8b0f0f823984581496b95f6216c58393190cc2387c5878afb04fe216c58389ed0cc6224c64f841512f2020403f808321760d3c10a8ad30cc22bec43783c91c79198657d8e1f161e19844578e9e8cc309fc62f8a2115f6387c587808100fe020c585885b160e22dc45d8b0315c61f043308c3d2175198645d8ae3097e423c42b887b06373a44579808100fe020c344867d25e22baa13fcafb1c3e2c3c13f8b031b22198418d8e1f161e39848018a4a8cc3364413f8b0315f6387c587808100fe020c3308ae3117e292c4b590bb042a2b4c3c98e9e92d7387c587866115c609fc58188bf15f634cc74f46619c3e2c3c13f8b03154636445858aff0bee3a4457981cf097e024c040807f146e020c7528857211e42ec10a8217041e0e9c2168661254219dc346868f120225ac1718991131e25cc677931d09aa4af46a7866ea54310b4404827d144a23d425b84691e5d198621686611b3e0304311508f9d222bcc0e7833506662b7c56d841d073a11ac8f3887c9d4b2bec13f8b031c3e2c3c730831b916e3a7a171c4b7097a0b8c18d4ddf8916229a6c8c27f1b222c0a551c27f1606387c5878e411545364670f8e41161d2a8e575827f1606387c5878971116e3984525875d0f224a843994a4b9c3e2c3c39680a3014221344048d9084ff3a4457d875f15462c2c3e08a4b0e6609fc40e8ea511ae198c276820515f604247488af3097e028c04e912115d63aa4573854d0aa614a4434879715a6085456b8ddf211d)) (q (ReplayFast.packedGroup 6 0x9fc57b84bf01261d3a273c4e70add024e57f827f15ee1efc3ed8092946f0cec24d8386813b0274581827f15ee1e144b84465866603fc1de838a873303fc1e18ff484c30064074409f84fe3b0a04ec6630eba09fc57b8e9115e612fc040807f00c2020c2ec8de7160e1e348908ad315f62bac1cc899113fa027c85d809d04c2119457183171d9220bc3df87fb18aa1d5457f81f30f6d119657d824304fe2bdc23287bf00be3822232c083010201fc85d8aeb04fe2bdc25f8755040a0b047528ace8583011c6808e2484c32b4c041808100fe42ec04e8e9115e618ec2ec8adb20ee0b04023892b19fe26a429d8261062e20bc3ac8270813f198c8908afb15a609fc57b808110c62b6c2328333077e38b41d1822704ae49f41c38e1908d20db420a809f204e2b8a1cccde7160e09fc57b8afb0f1a0e64431846595f62b4c56d9077076209821ccc75d1bce2c1c13f8af70f1a198c8908399134e25544948e9115e62bac31d8afb15a617647298adb20ee0ccc1df8e2d008e414c27b84ef07460814113827304de49f4189823d01e6376c08f43a3866634ac955801924f90e664948aeb15f6218c160cad30106020403f90bb1d222bcc31d8adb20ee03346c281cf04c32b8c04fce671bb102761ca92fe81272c2c02fc2c115d63a44579827f15ee0274583839901260f447c48ae70c76017c34484bf04c2287c4e08a3710ad0276049839900be0b045758e9115e61a2431e8261143e2704692846518d60e4413f8af7013e02741b7822d15a60edc1d18acf255a2b6a51bc27f15ee4c4c30982271bb911967488af30c7a028404f886710ba216456d8b0f07724b142488cd71605024e4b8827f15ee0e641608e9115e62bac344805f08ca098450f89c1144623b451288f50126089c25f931310ad024e5518ad315c62bac7488af31506024c51b8ad7082a36941b783d7159e18fc0e78a8b0c2618443848703096e0c2c18880cb0afa24040d34da595d609fc57b8e9115e603041b186130c762b7e7c48ae695af2bac7488af306d60dc41eb80c1159e18fc3094465873225c45718aa315a60ec41cd90768733020c040807f21760b045758e9115e61a246f38b07073240e456792d307963ada1ccc2c115d63a4457986891382287c43d426185822bac74892fd15e5017e1308b0715be020c040807f04c22c1c6d290bb15ae2b3c1608aeb1d222bcc31e868910ee09fc57b84bf00c2017c1f484231476119450f89c112e634941cc834f10ce08143ae90890c210e66041808100fe42ec050809f013a017c1c8839907522b6c571833f099203bc1c0813095af38ac56b8da586663692715c2c115d60ebc0668c9b15bf39bc56f4c9b8846367a130c2c115d63a445798689010201fc041826101620d0c05b8339067e2b7c85d8adb0846220c50f897319362b3c70fc0cd072e0d4264dc09f013a04ca130c2c115d63a44579868904fe2bdc70f8ad304c20cd41998adf15b621ec5108a23144a3a3c47688f519361d743c2878b16062b9c57d8e171c46176457186c310521fec3fe8b0f1176229264dce9115e60b04575868904c20cd456f887b144a23d41998adb1c3e2b4c64d8b031c2e2b8c1e8886d117638aa70bc41d152d326e64d8ae3211e2b3c2c1c3d710e1098670f8ad31d222bcc1608aeb0d1209fc57b84bf010201fc04190bb1c2e0984567863f019a38f42c1875309da411c70f8ad304c22b3c1608aeb0106020403f90bb222a108c56f833b1d6d160e13f8af70eba1e143c58b0315ce160c57d4e3d9d222bcc34485cb938240e2130c083010201fc85d82c115d63a4457986891d4a2b8c13e8a1f12e60b0402f80ef1c3e020c040807f21762b4c5758e9115e61a2403188770d82027c04e8e2d15b60e5496983dd15c610b413e902120b20d3c1a88207018e04cc51188ed15b609fc57b8e9115e62a0c051809d012628dc079826108e611d42358adf0682260426a88dd11b230d447f85cb1c7a1c0431d8ae70a0e14a42a64e3d90aa3a44579808100fe020c36186c50c6226bc271866a9c3f0b045758e9115e61a2402f827f15ee028404e808100fe020c3c68aa3217603bc71e8ae307b60a54102887b143e25cc7208e1f159d39060668e2506aa0e5c2118adb06762b7a71ec083010201fc55190bb04fe2bdc3c682c115d63a44579842d1876287c4b98e3d07220f7c90f8ace9c7b028404f809d052a0a4c1028355069e03341c98acf15b60e0c0984e1f95460f7c96942c18cc63bac6f38b070582387c55184bf00be03a42fe8d909c3f09fc57b8e058f1a206a551c27f15ee1e34050809d154537a607283d306dd37362168e589b2302c442b4aa3845a373251dc42310f9206e1ef887085832b4c1608afb04fe2bdc3b6876f160e328457342c1858225c2330c33b19450b0613f8af715a60b0457d86611d722c0a330ce9115e609fc57b8ca115ce198456786490cc617642c189a720a613b489045839d222bcc2ec89db13fa3b246f5882915c60c3418987fb1d222bcc5418093146e1ff43ff8b0f21fa22ec91042c195a61984567827f15ee328457383910b061e145818afb05822b8c1e28e3c85833a4457985d90c92011c0498a370581160e1c88e9115e609fc57b8ca115ce2b4c3308acf0c92011c0498a3710362c0c2ec8a3b15c60b060e783171d9227f45018a0512aa) (ReplayFast.packedGroup 6 0x302a9a7c05f0d461a7c038534d90aa17ec2fe836f043e00fa9a5c0e5031606348de88550c454d262fb833b19b61b6c0818105115a18c42e1900b25e20bec2099347830a058a9a2c3c720454d0e1d3918ca68322f478a533f80be415c448933d85b20dc2858c05f002e42c276fc05f0dd21bac76f533980be4ce437786ed00254cee6808900a673017c37786ed002a3f9c4fb5337914e394c1c7533590a216642cd8626a667017c11691ab0ea616644fc533196ea090c5f5532f862e09c44aa89911c2d4cb638c871d0b2617c22a1c6db1e2a229418084a5211206b431b85430e394cae02f86db1e2a229424f8c810c6218dc994c603020d4c9e4678d26a4eb017c93a532585ae4c8e0c98462a6430b6c16c8372a63f493c95d531d80be310c3db50b380be005c85953199cfe300a989c5bf262317fc33a8c9f0cd64c360c39046a6174bfc31985f70c0603aa97fc0ad020d4bc624e840b05f622b27b1c1bb1ec5351e6a389d28a4b14942e6853aa5cb017c35486ad00e14b7e34f8672a5bb1eec3da82fb05614b6e02f80150026005c4c552d38f6a1ee439492c585f20ac295ec05f0d4a1a9c82b8f5ea573017c8f6888ea567017c4638d86a55b017c289909d0e9e1d4c7c9859b05b201c2950c85f16d1003e1ed88d1001d4a762dd84e30add4a4e00e856905654a3e02f856500e21a740a8866ea517040c1c750478362411a93cc18903bd499e0dd81b30cdd48860ab8410929714ac31849439296250a90fc4a3094242ea908c6590ca6068490851fd8dbe47c640788a4a3c70404042428b80be0a2c02851d58b6642fa8cfc5f10e29368e1298da2a3231efc6dc50fd8ee626e2864c58d0ae1430e5c890a990c62daa7cdcf9b1665423e1c983a5166542260db84a4a10b19d4335818702c141de03586c0a0eb2e543e08b8ea09f033464d5047816a058272dc05f1152396c452504396a62d3c5898b51206f0e7423590bc9d171dcc27d863b1d1540be3b1875f177d40865b18b5716be3a8c5aa500b80be004c7fb5003842a02727f5cbcd1faf2d7c5f58ba725e62c927e7ca0117921a0c5ec4fcb934e14da7cccf8f0cea19ac0c385930d813e3e2d985890be53e0e23086750cd6061c2cb86c09edb18fc8f14f6184a60e1a78ec0cd074e499a761c1e303ca062402781369d6f063c2334ea59012304274fc3c9082607e412b4e998372394a748cfef1a6a451a73fc4a11cd539f63768e6f90262292735c815114d399e18088169ccb017c00a801700262852730c54f0aa2164428e4e5f8f7e1ed47ce4e5b836e320272cc2152089395602782949ca70bfc03f4e41820a18ca71ecb6d25e62c5203fc05f00fd38b602f86ef1fce00540099187008200fc1c74e2b940221ea710c8151805379e1d58de69bbb0ecc6ee4e198bee4ae24efc64b13bd382619f8f8e8d77017c0c180708d6f1adc03686ba9bff1dcc9884de78ef637fa018c0270061046601381189bbb192c7e54ddb807240ba0e8c09703a137662708f829baf214c7cc4da58bf63faa6aeca69206d277e1da89de9a830e948ea4d01874a408266bc775209d32862fb8f6098d70eac8644b0b8c76410a52fc76514bd2c1e2e28fce96071e0c7eb4af790a23a62579c7652185069e04d81a695d71ca493c4ae7878247f256fc33b233d2b4e17b9084959f16ec97247418e824a4a523c1f3148d25c605a919091ef153c2da85528cc712fc4098c02897f017c00a8013002e267213fcec116dd020e02f80150026005c50e408180be350203fc0151e390186118875480bf09fc57b806115ce017c3c5897080bf2b7c041808100fe23dc85d8eb700be0ea41d39075160d017e7108de7160e017c58588af1d222bcc56f827f15ee017c5858de7160e39fc5818083010201fc47b90bb00c22b9c6508aeb1d6e38b456780cd0cc612fc436889307921054569835715f70c5c698898f151512fe25f827f15ee08146354ae3925e271a02fceb700be1efc57d8aeb15c62b3c716897099570f2c7c44ae395be020c040807f11ee42ec74892f315e52b7e6f38b0715c62b7c1e28eb6961f110c4494adf9bce2c1c13f8af700c22b7a57fc68920892bee0308ae704fe2bdc25f8d5295b70ee4248838691ef23dc75b498186660db41c3841508d212d247bc97104fe2bdc0308ae704df0efc7c440a38032089c69540a1925225540908d5d04dd027e216809d87260d3a030cde7160e018404f80a1116e3882049c4df0bee145a031c34110ad018657f80a304fe2bdc04e8061012602040418063103229ea031c0610bf2028c587827f15ee018404e850d097e218442b8cab15b5018657f807f0102020c7488af3013a13b458185d901462c3c575863b0126018c298851709ba26044d784df003a12fc03087bb0562215c20488f693031b1c33c90170e01028e0498e9115e6028c571809d09da14c425f808100fe0184041806315fe379c583866315f62c2c4c08aeb0a2e18ec344801d09be137442b87bb0562102419a8673217626bc2168ebf247d26062fb827f15ee02742868de7160e2bfc04185311a3612fc42b8cab0cc6020c0318eeb0c6a39ec0588e5b0dca2604437889d1f312bee3318dd681472bec71040a184fe2bdc05180a11cf931ae049875095f725c47338eb695af17dc42b4aa38d8e19f43804a83808e0ec4139409d813a))) (q (q (ReplayFast.packedGroup 6 0x2ad4534810301e6219425781cf0ee211bc23693cb180a4f545ee86e51e5e22a43fd88d7279a4f4c4c889db13fa12f420a841908363f7c384882d0cee37829eac85b03d62fac6b28b250c96073c081907d17221dc4237846d2796301455a8a6901e64f344c889db27a612f420c841b1fbe1c1c38486c50cf635729e9c85b180a41f4081831727a32d0c9e7d3c71fee1bb44a253cd980a0ccc69293cd10ce0eec3bf8b42a797073c42d864b129a3cbc5ee90af972222b445386c31162302420e8d29995a19f4857477190b62e4483e81eb17d6359459281030ee2402c9e38b431a4230144a68f2f17ba4dcc5398c088ee341f442d81eb17d63594592810301e60ccc37693cb180a34845a183bb0ee13486325877f1a424dc23b8cc05039e192c9e68991096e4dc420a8b4306da0dac11680c117ee04746948770a79b30144948d25023a219c0608c230efe0dbc1168b42a7972534456507d90b607ac5f58d65164a040c079833308d2126c250849106fa0e145c88ff7174e1bb41da93cb18e2302420e90bd26e6263c5ee8cef127e17fc68183ef0cee41f29e5cbeb174e073c1da864b180a4f2c1b6836b01820474494892d132228449b88867168608b461153cb980a2e9c1da841514b612dc4c889291a4a048443380450eba1dfc1498b42a6e7107485e9373131d07ae08186db03d622f44a688a4a79349e438e494d9022203c7fb45a38a72168c29e41eb8db63594081833310ca07ac9e4852b0bc618c473d8601011225341be8d2b0146087c3cd80510aa14f2642d86db201644d62508e219c4222b26e0cf0d1055260680584a11ca622b20f5c85b180a359459280f310ca2eec029864d0efa07ac5fb87991302402c2509389278e30245a187c1076e4eec74480c1141234b46778dc110f62f3478cc6771dd5260642d8c050db6040c199913513022d0c1dd838704a200fc3008f18a26b023c42d8c0509220df41c28b0313022d0a581c29305220b4419641eb9aca014c42d8bbb180a1b6c081833303d6023c4c08b43077608b41b592ab1cf614b40448251070e0a342488a5a93031df46b2885b164a193407983b7129a12441be8385174e0c5c9dd8e890182284c47a8980929b1b6c42d89459806093640988ac83d71cb442d8c0517761df46b28b250c9a1b6c0798333068e217480582df09424e2460493c716860edc02393bb1d1203045048a0f142233bc67f892d024206fc99688c1174e0c5c5818271049a08140f5894d06e2251420a913504354f1e19983bb1ec14f1603885150c414f0e03681890be21c5a9e0cfcf10fd4efe69580eb00d608ca9deccef1e814eee1db804710ce34a408f53b985a20caa9dbd2e50c454ed6113836ea76713b44dc53b191ae22929d7c22f13f21d529d6cfe70c0218e26b2cd65251e0ef4199885b2046119407f84690942124425184bf0dda40cc5e693ad0c02010412881f116860dac20a93af1ada01529d7c85b174e0ecc3768637027214ac0df8bbb0c821e0c25b8d219a42219a9d6c85b251e0ef419990230946128425f86ed206135961de8333003203dc06b838b24fa359409b528f90b6216460542e78dae4a3a125c1eb05ce0adc12553ab86720cdc4f053a987b6132c2668323031a01c29d3c7b90f6a080415853a58786342a9d1ceff114e203c80553a181c20db29cfc6830cb14e76228844f00e14e6e7759121031e16640384943928619ba9ccc5f91b5a250e33581570aca01c2125c24b128608629cbc8510f7a2a3c56953958c0a181c4ce53938c7a17dc5e65391896a4e3e69a834ea71b2344693538b87960f240284f5d88963d729c4c8b31e294e1e3cb9385879221c29c1c85b10ba2de28d0c71f23421c529c0ccf90e8e063c314537f8f2233829bec415082e352c5c8537b9122223c3599056a6f3075c25180fb03794dde1108752a6eb231c577537399de32b29b8c31722614dbe10f836a8fd7224c44787eb20ad4db61138754a6d70aac00a5369914a229c0dd86df092600529b1c2510f413f4e9b1845908b63f4a9b1c85506e24d8c30d8cf911294d9e4218718a6cb10440d98162a6c7215407383708883110421f8070a6c311342258070a6bf224c447844d19f13f4e428807119f23f4a9aec58f0ff14d6e458920f1df24d662258dfca41f22c48f948c99192483a9abc485070d491e0b180710366112c3bcc2a308151db606c86228ec31d845a0876d17ed1d863b087791685017e02f9246a4af017c92b49f980be27e293bc05f24ed47b602f91eca41f017c90751f380be47ca939c05f24e501a602f8068801b017c0064ed380be3b4a82bc05f20ad406e02f901a9fef017c7fb4cf980be33e27f1c05f1fc53d7e02f8f5e95df017c5774d6380be358a683c05f1a0d131e02f84c69e0b017c7824fc980be3f226c3c05f1b0d1f9e02f87e69e07017c7814f0180be3c023f4c05f0fd1005602f80148027017c009401780be005a7f3c05f1fcd3ba602f8ee89bfb017c6fe4d8d80be36326c5c05f1b153b5602f8ed49df3017c77c4cf580be33d2518c05f1461366e02f8d9a999b017c6664c8780be321a62bc05f18ad316e02f8c5a80a3017c028405380be014a640c05f190101c602f807098a3017c6284c4380be310a622c05f188910de1628436a6ab104420581b312f9386e1e38e1aa6a71f543dc535190c6) (ReplayFast.packedGroup 6 0x1d7460188ad052209347294f3b819a1b6c37686e517d612fc5ee82530cf2184c82289c7040a24bc78e811f174e01141e08e25863a0a32611c85b01fe2c940668645020a03cc94788ef174e308c5c8841706a225dc663892d0c263c7408e867717d606fc9c492031166128438d85b92015308e42d928f11de2e9c06686450676126c9c4926917d63c74493892d196a34c450890390c2a0d4471288670cee19e42768415040a1d746118bdd25e22b7c3ab8f551e5a080479d4cd5a51e33549e093cd04ce1bbc84853cda51e4f3466a8603003614bc66ec6ed0c65335642d928f19aa1bbc66e899d0c0218ca66ec33d04a2295a66ac85b279a2eec320928f27a21b6c9ea899d067a094466e838f07162e9c234849b09420f1c5c88015164a105c66a80cd06a218e44b7897710a225fc66383ed0c2a0a5c27d820327af08845fb53d590b64a3c36d913527a54f4642d928f17d64f444ce860127a612841298ae7071a2e9c1e38b250c661b0c3728f6d0cf22f729e9c0170a5a4eb29e8c33d04a233741c7838b174e11a424d83c71722442459253cd90b64a3c9a093cd133a0cf41288a57071e128400a93cf8dda35b29e6d28f0c064f049e686ef0c654f36009852b21214f0619f84a104a64a2a9a0c6011e6d49fe33c8f6ca27703ec1c6510f819a2e148cb8baea203005c4ea509184ce1bb4009507d8c8a190458d4a578946295a7fbc42d096d33c642e8cf09f0b0414247838e9ea723b4383471f8e3e1b642f84e9b890a10326b2c2f3109505e642d885902f2302a678c1bb0b8a0c044a3c013002e278242ec5c503760c0400a443b83924242133c1030c0618e210dc48f01020ccc1dc848d20160e2a0bcc85b02f2041466f8ba7066605e4251810507120eec1c8838f0476337c377808b1aca0d1c42d886504ce10ec60488a9115a235c3fd8cdb164a29a457c8b4304ae30145e6877f062e07a432288671412283c6778e8f19fe4b5c887882b04d61f1c3e0821b128e240a21dc333094604141c483bb07220e3c3779389164a10ec5f5426782f2128c199810507120eec42d8b4302f2128c08286ef10b64d04133863327262faa133c85b10ba099c5f5485d82f2128c3779269066604141c483bb07220e3c045885b14de22a441a883704ae30240fe8f4503e207e420a875108262b5c3b0815d19e24f02133cd6510b62c9442d8179094621741338bdc90bb3cbc4048c0284cf05e425186ef24d20ccc08283890722216c604885b10ba099a4a6c1cf076e1dfc18b8d2113be219c236894c987f15b496e4451894622b21dad27f1449070e20e8a09142633bc49f88f51a064aec86283ed096a12dc0bb858705c2070c4864179987e1144250849b02f2337c6b283b49a2b0c5c78843b599b61b6c42d8b25174e2e4425f8bcd076a191466a863699cb062c0ef4cd590b6336c5e686db190214ac5dd92031812107466c85ff114a2f7445e923f180a287c3be8e9a987f1144250849b08d205e466f8d6510b62c945d38beb172212fc1da86ed187e302485e9373131e2f7467785ff193e340c2dd8f52987f1bb466f8ba717d62c941da8c71180a34845a18cc904a230fc296899d0c0618ca61fd3ad0c72180c4ce4451866605e41c7845110b61b6c9e74451866605e41c483bb07220e3c11d8cdf1aca216c22886c3164a2e9c5a18beb0dda1b9403f8e5317ba0b7c17b81cf0c96216c42e88a7187e30241338cd5081530fe0e7864b156a29a44589281180a2e44690877f062e11bc43389df129b283c5088a130cfe33fc47688f504d61c1c6e88fde88a30ccc0bc838907760e441c78cdf1aca216c4328b25174e2fac21d845084cf19f432581cf15f22ad45c8841d26e632b4237846d143e288c51289291a4a23b447a88670e0612f43628267121e048409189230ee3029c07a4451915222b446b880f1ca510ee32581cf16862ad45349269115a30143fd82ff1a421dfc18b825710ce07e45078a1325023a3c47a8b91105646a425e846f08da4be40f5c41b1fbd05e66b2834710b621940798103164a29a457c81eb17d6192c83e845107d21dc45d383b5039e30fc1dd8b4319ca22a453787fb129a301446b877f062e21dc43393cd142226444ed89fd125a12f4415811d02f24bdc97c843a99cb1b0c31586e517ba3354689813d02c6060c0c38ce50cf2188c5e64ce58e06440432a4cd5882a11246948c08987f040c1998387187e1bb4372900b05ee104c9a38ade987f0ccc1c388a914de253472982ff11ae0934940844906d607cc7c282568ee3040c19983b9187e10f41c38f2b08163d1426482f7059200fc7fb82b31fce0932228c85b20fa3594592810308a20edc9e84451a0fa07ac0818d650666216c3b88ba707720e1c66a88bf129a22ac376900b05e2132c268845103c1335642d8d6503d641f43b88ba7077233946048333070e2c945f5864b180a345489d886718461dfc66a8b42a2772e4457c8a69020628245088cef128223b489d8daf279e1b0c37686e520162f7412a867d1e82194c01f87010f8e168426a855ca79f22b44a28e529a2b216c6028d6503d641f43b88ba7077233946048b2517d6192c081841508a205849e78b430efe219c5048cef10fe32b433b8d1517b94f3e42d907d02064f3a672c45319ca22d451f84cc8ee3216c5c8907d1aca2c940f58beb0c96)) (q (ReplayFast.packedGroup 6 0x1e0c3b08c05177618dc81885290a56214442a8603133a12fc52b84a303e222b445488350ea1155e325939321a50f0e0b6885b226a4a3a163c973058d05b60bc885b16be070c5a183ad251e1b0c36d86ef0dda1b945f584bf17ba0b7c250816d181219f422b898f13b228242cf8b2501fe0f0c5d3842d1b7a287c50c8973127234041a8834f0caa194c054816f040e04f42ab8b910676209c209455795f22ad4534905b0ab2156c2ab909a8ab32be455a8a69121e35742ac88e0878703fc33e82df15f22ad45348b5f274a0f0c5c890231c1243442118e63184235e450f8a19040e13544b9893906a2195432990dd0152051484d88e10aae243a2cfc64b0e061c0443381cf0b921d743bf8ba7180a204445f83211099115e677894110fe398c32a8415172204f46a5416da51e216c37686ef097e05b445a931884ef03fc1e1838c82db070c42d8b43251e1bb437784bf09421cbc602877f0dca2f7436d8beb02f22d7c1d68ba704ee2c9407f894502da19dc33c8bcd0bee31bc22b86210a5e13b4289877717ee25d410a82b798be1cda0b6c85b02f22d7c94786ed0dde12fc2508ba704ee2c9407f894503862d0c3978c05062e1b6c5f5877f05be1b945ee86c3075a2be455a8a6910b20adc2cf8bcd18de14bc0b6877d131e27ec25a84bd0eee066c37f896f235224e432985ad100d251620a841717220cec205882785ee0e3a3bec6e517ba1b0c69889410caa04f49be877786a22a7c06090b917ed05b63bf83ad10ce28245088d31128223b468086550e061c040b681991fbd167e1d6885b0c7a167c433472f902229ca15bc85b251e1b6c5f58ba70dda1bbc25f82df0dca2f74361817916be070c5a183ad003a115c5e6863d0b3e219c3ae87830ec22eec28382b68b3f28245088cb51a62250447686111a02416432a86530e061c042bc81990b42357222bc01b10b609dc59280ff251e1b6c5f58ba70dca05e45af81c316860eb46378da50a5203040718bbb1fb2191c3c1937d12c6219a13bc85b251e1b6c5f58ba70dda1bbc25f84a10d86070c5a1817916be219408483e71c1243444ce82771bba3db44ef8bf7179a1d7428682b78e4640a213bd28f10b61bb437784bf09423824868899d0db62fac0e7864b0dca2f74361817916be070c5a183ad156a29a433b8679179a17dc13b833b17220adc1c6823b05fe42bc6028d2108de253215bcb4301e61884311850d0a0a03043b093bb177509de42b84e10c41070e947817910b609dc5af8bcd0bee115c0e186c30db61bbc37686e517d612fc25082532782267419e934526120e1c1c78b25174e0e44079864b039e215c639820124aa2e4420b82b70cee188c06083511a86047215bc86513be4f2c61241c390b609dc5e685f7251e070c15b8bbb129618cc0828e21097d0ade2988457056e14bc42d82771cf62f3215bc1c310b6251494741c390b609dc5e69033164a17dc94784a3094212fc4a58bbb0c9a014c2cf8491174e126c5c8846902f22d7c1d7845715f22ad4534825f0c6218cc64080f302060df41c2899d03d20adc5f5872f1812070c433875d0eee4f5c14842b78c9a105c1d781cf21ca26444c78995125225cc6928cef127e23b46ea834f10ce0fb415b885b15f229a43be8777180a086463889491812241c97b8c3a88af216c13b8bcd251e4d0422b84a11fce39ea22bd28f10b609dc5e69091104e2e9c1e0906f13d2302445a88ef12da1bbc7f38457063a078426849e990b64a3c4138ba720de2fac1e0817916be09dc5e69091164a0ebc00d85f713d21b947f38bdd04a60c7433e8a3717224a6c6108505040a014c14649e990b609dc5e693411cf525b683788b511de224c26686ef147d209e42d928f04ee2f3484893411a524e245f58e7b10b609dc5e69341003617dc0bc8b5f251e1bbc3728fe704a6209c9be90cf02d2058c74686b509c2189a413c85b164a073c32583af104e276c4f1892912e6349447a834f10ce12f4102875d060a0a3c022812101e631ba413c85b0dca2f747f386c3039e192c1d785f704be435438187070cee19fc2e4882712da34c41a8834f0182085c9e8862692db263c50484bd10ce0c543ae8c05116227a2413c3af10b62be453488ff120e25b49ea8d31131e12f417188271cf14f561d784d50bee216c55a8a6906a246341a780c111b2189c10793d18a1a2fda694c85b251e09dc5e69091164a4d040bc8b5f181210b473d86c30db61b945f58bdd0c96073c69453cd84a60e3a9a0d28f0a5a4d049e1c4a10946005a9a0c85b09b6006c13b8bcd0bee05e49479091253718947c980e8a12303fc81983c71e773f9c6cdc2530719335638586208e5f1b7c90143a9a5ca188c9e180e884ef05e442d8b5f0e5e0ebc1d483910c124a3c0bc885b174e2c9424880ff274a38249a2838d15ce4a6c19e8d7920de4d049e993ad09b63f9c5f58bbb03aa366c47781bd117e30247a58c051bfe04c45fb827705021d4a397d28f10b6335407980ff020a2c943228f3b184630243978beb25e62e9c24883c121211cbe42d928f19aa03fc592864501e6041479d8c2318120334081906f174e10b41a88d9f12ee34c43df8cc71412184c30a923d10ce19dc276872f17ba1d745fb85ff0cd61d5c110863109c600fa848c0cd0c8a216c3448613208a271c65a8205125e282408f8867008a) (ReplayFast.packedGroup 6 0x37563448be89af3217c60e4d6b8bfe19aa6a1d3711a5323d44f64d258e4a0d047964d218e662fe268fcc3b10f62e7c648c6891745171e33585f90a3a146c2c8853f0b8d308e607885b180529ce2268070947f05b48584a318f7e21ea509d275244128460db81b1082528263518eea93eb30243418bdc93e704ec7c3805493d3181495a49df845a0f341b9496d919a4584518496390a218d431985c1254d07160e28703034a04824a6c6dd0db2251e00a89468fdb11643f68890928b0cd4920493d8bf2454476b8672926f05b460e48678d4217e47e4888f0fb633e40c2818f22a219cc76b8626908b212c42282ef05921e24194484d8b2e4e7241ac857066e0ce4021482790a60dba3e8c221190914de74789a9105235ac29b478384520dca3bfc1cd039e48ba3bec0e5216d1dde0a18ffe8dfb06140b2416d82da4e0a2abc6ef0dda01fa22bc05d13ea1f421e1c19b127905e625186e1115905de3418dbc82db05b41e1885b251e115c6048177180a05e460141c3926e0fba0bcc677101222b445284a1094622f425f8beb0cfa2f742ff8c4082ef216c22b8c09078619dc0b6817916be070c5a183ad251e155c0bb8ba720de2fac33e8bdd0bfe19ac79785bf0bfe300c3d6856d102a12fc92488570c1b0cf4042417790b64a3c0bc8b5f03862d0c1d684571812155c40e83c302da2be45348865095e10b418b860d1322287c25a84bd187610cc0cd81771806161c1268901115a22a449d881511ae12fc379810503a63fd408483e68c1b05e442d8b5f08ae302421681c316861dfc1e18677075a25cc692835110ce03043068eeb1799155e234849b094212442518b91174e12fc211900f1dc2263c5fb8cef127e30ec1f68c030f7e0a5c4098d1e88af0f0c0b6817910b62d7c0e18b43075a4a3c4778ba708ae30143bf86fd08d2126c5c88417201e26444b98d2506a2219c060860d0aae2f348aa8bea8dfb216c0b6928f11de2e9c0e18b4308ae301418b877f078619dc0bc8b5f075a4e244568beb0ff6155c4338a0f14263a3c47a91a910561bf43df8c90878705b4947885b0f0630241e18c0508af49a4250877c8787209c42d816d251e1e0c60488ef174e115c5f5855707862f742ff817916be070c5a183ad0efe0c5c4338a1311ea1dda413c85b02da4a3c3c18c0911de2e9c1e18bdd0bfe05e45af81c316860eb420a937d082e2e4419d8a6f25e2057425f85c30b7e18e43358c230d422f323c1c85b251e05b422b8beb0aae0f0c5ee817916be070c5a183ad0f062e9c2488d7d117e30143bf8867141233bc731887f17221054601833b081a4bc4126815d097d1e0e42d816d08ae2fac2ab83c317ba17fc0bc8b5f03862d0c1d6842d1b7a287c51289731a4a23d41a7886704ca1dde54590d288af4a3c42d83c317ba05b40bc8b5f03862d0c1d68f7520de2c945d38457181210b46de8a1f12e60d4488a80c122c62f3222bc5ff27121a6c9019267094219ac2df84be8787216c1e18beb02da05e45af81c316860eb4947877718124e2445988ef240611a424d84a1094615645d38b910efa12fc5928417180a16e48a393c91322455422b477790b60f0c5f5817916be4a3c3bb8a0919de36f48378ba68eef216c1e18beb02da05e45af81c316860eb49478777180a1dfc3c18b2501fe156490088c1174e10b46de8317143e28944aa897311ea0d4425a84bd018211a40df838f026608ec02282708f072d7c5a183ad10ce219408486451d122f345dd8cdb1cf614a429581050206267425f8981067a12841c3906f07cd1dde0b6817910b62d7c0e18b43075a4a3c45e906f174e10b46de8a1f12e62a7c5fb8559164a44545e685f719b6040c94d851317761e0c744455981fe18dc78a88a50946320222bc973222a2f321e1c16d02f2216c5af81c316860eb4947855707861b2436284570ab22e9c24887771412219c3bf882718091dde42d928f02da0f0c36486c508ae15645d38491038605e45af8b430aae1ddc1cc8b25196a33bc8da8e631e822f345c885f7067635f445f8c050f82300c6518bf68eef0eb442d82df1afe30143bf8867141233bc7ac8f4108661f1c6ae455990b64a3c0b6855702f22d7c0e18b43075a2be455a8a69085a36f450f8a25138225cc69288f51a020d3c433820704ca12f454581cd164a40cc2ac8bcd05be43ba22bc85b251e05b42ab817916be070c5a183ad156a29a460488ef174e115c16f84a124d222b460287fb0efe0c5c4338a09141e284c6988e8f11ea34048d48fdf0df210ac25e445790b605b49478c0911de2e9c2ab817916be070c5a183ad0efa30143bf8867142623d422b88ad14de1d86234900f1721115e1d6885b180a1dfc4338a091a62340450988f5141e33fc747831715f22ad453487fb235220ac2eb86f9097a12ec2158fdf120e0bac4f9826b042a1f421e1c85b02da155c0bc8b5f03862d0c1d6928f07861d84592877710ce1dfc602877d1812115c4ec8703039e2e9c2488827917e22a23bed26918e2128c25f47779412284422b88ed18121c0c47781cf174d1d861e1885b02da155c0bc8b5f03862d0c1d68af9156a29a49479033179a15644338a09142232d4698894108ae23b430990930c2219543298c090e061c040b7857d027a066426b88ef174e4df4680909b0b3f23fc49881488ab303fc5a1875d0efe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a53bc66b0ce2214420387ba90b32b2c53b850d0abe4f541bc873d277621645838013258a50444f052c594ee4f541bc8acb0e7a157c28686e510b317e49dd8dad0cd63de40b0856b00d64b143db941313c221644fb94158f0a2062a09cf79281b00fc9f3c043193d29de1bc8acb0e7a4eec2af93e703762c1c00b8a770f1606eca0753e98bfe4fea9f3c37915961cf49dd855f13d229dc3c59101246a3de63038f79002544060d980850c0e19ba53bd3f714ee145a565c55f06f22b2c9ea912d2202157c1bc8acb27aa17e49fd521fa5224b72896c5f927ce19ba880c55f06f22b2c2fc830107f630c489680870a7e504a565c46126820fec56593ef0cd62c1c2e2929900de4b4a565c4611596005c339851d10a229de03792dc87f70c047f692d286f3157c53b837907f6143449e815f13a90fee2af8a770e960de41fd940d0e7a487c3c593f7252e44049ed833b27d2215a880d2972201487e2af8a770e960de41fd9415243e12147ed53e598c2500c335521fa82a5034a0c84ac87f7023c17c82f327ca3b5c94b8673010e0fec0ab850b243d506e00985bd252d506639e92eaa82f275494bc607252d5056372849d281a3184a019100a8273bac05686349c8b300c3fe8c0c940f0ce47224379940e0de49ed4c2790fe1a245e7437986f2281ca068a770abe309c24686e3128f251ca08c85f097d309e39e85ff184d503e0098a3ea80b14fc8b053f78b16137428b53ed8c664fdc8b050eb82da306a503c37914ee157c249873d281e503461386e927d90de6a068a770e7a157c1bc84a70956023c9f28ed7140e2254339818521d605829ebc3ef172d487e16e8070940f281ca0683790956023c76b855f27ca29dc611878505fa129c23486d311aa4ad48008c970ce604f49eb4a1d86664aac1c54a07a81a0de4255808f1dae157c9f2866a821f043c51e4379a81a29dc39e855f08d2501428685f9127a04f49338c2711421ba436a886710ae02ec0b08087143a285401e803f1316281c0c084a5083a3a9c1bc83ef243e04c449f89c9131e3e02a02c6e52809503e302860713a950360468ed72681502e20b83eea7af4f5ca04cc1f10be30229ebcc1310be4f5c5af54058abe5014a0486050c0e4f9404284a4a81319bc33581b31dae501e04784a4a80b29dc3a5873d0abe128c61388550c0a181c020803d007e500c1c5867124ce058403681850302145c88d83710f1e04cc1f34c2790ae19bc33580bb280529de53b8c270abe24f40af8405280944069f89100a80b17e442b84e11dd9500e76b84dd01115006199836ea7ff17e49f38670a7fb234465253fb8dc6005c0098eeca7f318cc73d900b27ef040c2968042a7eb1e749f9c3c910dd4f9e9338622a74b2e5c64d8b64a1ab151c2c885ee984f29dc49e81b324ce495253bcc2721aa157c9d29393274a0cec53b860527cd29de3958e8d0c0e29dc9ca51eba3d627829f4c60513a94e96230934127e24fb2613d3df21a90e7e1cf8b7f07262eb21cfc39f184d43562af93e908c24d049d28acb27de43529d2c46127494fc6374866b27df181430380889597005c0098acb0a394fb600b93eb802627529f4c4610abe4f9433586e527d212349ed5267815e499a9f4c46127ca19ac37284a708c219cc6b58635016a0e0401f93e789c2215a9f2c6050c0e021a9f1cf9d10f94f8642f8bcd16862fdc5dd8b5f17d6379c5924fb980da01bc2314d6b8a7e136c28d455f9f72157c6b593d5002a4f7e24e849727b54f765d2842d16b94f6e7df8fb69f4721a47d14fb98abe35ac9ea8fb900294f664318b7aa7af2e4491790cd19d54f560dd81b31b594f4618b8ba4a56b12341be88d510dd3f6e95a8fdb18394ad60b6886116fd3ee67dc872927753ee60458d6b0bf2006495a893c9ad7157c00e8fb91ad61c943a593b1279600540ae81bb0ce23b5c2b282af0a2e1edc3c38818a7970d0417e93c98552080a9d8c49d093e00526b5cfb90abe11845758d6b0376005424e849727254dbe7ce8c10a66339e46094fb9803a006499888510e7a1474230806d1f7219aa998c55f26de14fc9d8874b26623b5c9dd801503764eec00a81b70c6d4eee18082f90f6d4cc699893bb0376217400a80810f6a0be4101833d0dca4e4a9ddc67102a2005404082f90406215433553b1803a1474230934100da00640b093a58bfe19ca9c9cfbf18254e0e4308b78a6fb23d49b8536f803a146c28b87250e9601b42c59331a6624d060dd81b30ce14cc600c80150102058417c867310aa080a98cc4a30942005295ad2670c454a3e1118070a4cf060c0b04d7982da19b66bc8c068abf19b42af808d003245440b0818324ab17e4311466d8cda16ec2de9160a4932d0c5c88ba7201e2d7a920c13702720624077522f97d62e445d38b5f21ca2c92910cb9517562d8c5f79109165148069988b3ea35312449d851618bfe18c2336c55f0dc619b28a3d39d226b0ee41b5466d811a007400c85ff0cda058403685171bab14fc3184d259baa2f2a2afc3411a4a17e4639855ea1df1cdc5b082151689157e371855e879f0f3c8de455f9a4a17e4335855f003a252c28c4d259a4a11842ff90d48b8f1ba440785c6a1ab1b8c33550d387aa4dba857c3d506d5426e6048fff90c62e027ecc25b040539e642f8c029a431ec46904e2195d6308a6eed2f31645) (ReplayFast.packedGroup 6 0x1eeaa31c15102b6518c03854698c6a215c0818729007d519e335945b0ce55196337912d0d7602bca31d05d010951869338370a8bf0fcc1fa9179175e11ac5c0545d87120e1c01f82552015516e0da92668ccf199c6bc54518dc61b9c31a8e0920164344776543b97e22cac31f8bd2a7ff19c438b81a927fd505689785190b2e19aaa09cb9908e22eba333c5ff0ccd4fae10a8b66a56b1a846cb46678cce410e29f94469eef0c844254e5d8dd64faa6a1c6971b2d29de335912d011a3b5a333d12f0a32165c372866a8a8f410c5ad41138cce044c30284dd09c2505472e8e8d28a24f6a1fbce2317390de61e8836c82274ad433383790b2e516453b81130e7a1d2c3c6911b0bf24d3c1fb943a822729dc1bc8597256a516433384ed0eba459c28e85190bf21a5c351861f0d424d3c2a485470f2e0a9c6a1943b0e52044c32e8e7a9ee7126424b894682271ee418094130b8a044c0444d4388d21274245849f1ee6078c7bb8013233a402c73280832166007c4cd81330f821ccc6a189c894ef0de42cb92b528b2199c53b873d0e961e3488d85f9269e0fdca26ce8d27b54fee2fc8e7b289a18d21fbc49d09160cbc1fb4a7786f2165c95a94590cce19dc276875d22ce14742fc86a126de29dc24b93fa94ef29dc84d54598f0a1e4428c545585f20bcc16e54518c0a5154a285223892e0cec91154578cea061c36052b58cce4ad4611941589c2137430287bb277630c4203867503765052a2ac49d0dd2005aa29c2a70f75514633a840510ad0fde1fb88568f2b1e243ca8518a89b1b8c8054e5d83763972a25c73d10ad4ad695a8d78a7f712648b086e3002a4fea95ac379256a1a8434b86670916127ca25944d0f12235ca27c6e5288e3204452544d8cce126c1bc92b5093e512c39e851300aa1a5c24586a303c6187c2cb874b19e20f8c09d85f90dca2b5c6d48632a8970de42cb9449a2ce511a7b9c6e910263dcaa23c6e522c133c619a8cf0a56b4ad46bc544585462752a1dd3bb054e50763db87bb0ad62062a02c1b720154f0e6de8ba8a56b2c1c1bc43f788060fdc16e4b078dca5012333c3790b2e199c39e874b27864eeca0e8b072876446c30f934f27b617e49dd92b510ae3ddca21c33f14cd2c1e00e855f160e06ec00b54418cba1ed42e28818a87735e4a0ed3c30cce1cf41bc943b283950f645d8d32a877197445187b4a8732e5c7318b64a86f0d147568cfb0025157e302855ea83b4f0c333873d27760de42ff88570abe50149a78633036e02dc7bb803e8abf006c2b6855ea787199c3a5873d06f2165ca0e943709b6141c28694392876007400d81bb0cb61b0c37186d310ae005c9e1943ca87f2fd45eb8b6917623db4597543d8f1a015433b8c130d8206440c68193287a0d1442f89e5091a2d845e68b2517d63db45d3543d9d4e0dcc1e884a68d3b1a740385437a83a0de432d86670e7a50dc289861f287250ec0dd86e310ae14bc31a83811b52129c1ee8ff9098a27caa1dcd7928731b94a0e5437a83a0de4333874b0e7a165c88d94358dca35e2a19c33706723bb2a14c087281d50761bc942900361814a0e54319cc62d82a17c19103260dc2a15c3bb280150a61bc94290d46199c28985f90e7a3974a15916093bf4e744ef542d86022292a15c5f9159e2b5c7568674a8530de4a02d4051b31451e1999146a84f080c0435425877a5002a0ac5c5002d4ad687192b49eef0a9400a87291eed4ad60db81b3010a0cfc05f528d9f5a02128bcc423083a2d4a86acb8f1a062e92333c66706f2165c8b390d50376197437183fb002e402c637851ca1ab0de42cb916722c1199ea13941503760de4a1286670d421a5c2fc859722ce1b8c31a900b21aa4ad49ed50d5a82a1b8c0dd83790b2e459c33385f9284e18d480583010d2e4354a12934f0f2245e4948928d0702129aa13d4251af135961808d64a2f323448bc54258dca5052a11c3d50f394fae00b801527d5505633385f906f2505400d941d89ba157aa0ac3790b2e501428c540d867a0cfc044455f8abe19d272ec08d03663b5c33a4acb97fa306c4dc8c148ccf0de42cb84611ad6365c94c801b0c0a157c333867503762b2c9e18e5ca7bf231c65253c38c6a215c1c08da9094e4b164638ff89cbb35e4565c605003a006c45086e92786224482b8e5c8ccf0de42cb851f1b2e118427686670cee1d745658d789a43380c43f4acb8f2230449b78a7790f621666908a1e8ccf006c2af86050dca19d22afc187036605821bcc55f06f22164565873d2776199c28685f927aa4b1453b941b0112503c3c28819281a1eda962c5f914ee228c3db840310ad29de2fc8dad080a328a333cacb0cce29dc3c58d7894ef29dc0dd885906f22b2c39e93bb0cce4fdc96285c5282a503a53bc66706f22b2c39e874b10b227a453b8565223635e2333cacb0e7a21641bc93df11464b143db8667281b100c65153df90b20de42af89e918c25032678d27506e12b2ea118acb27aa2164a0e93df0bf20de42af8cf10a0a506c7764cf1a7aa44bc96285c5282233c2a11cacb27aa2164a0e93df09361ba4a10d187283f218c25f53dfa7be2162a0ec85906f2157ca0cc9e918c24d0601f80430c6d2b2e42c83790abe11849a0929714ee2b2c96288a30b8a005c28d8089147e504e3c88818a58b1ed43dc8851080e19ca565c3011862)) (q (ReplayFast.packedGroup 6 0x50d43ca4e7388021eea2e3c3410b8d327e375834302be4894a0d4795a79217fc1f9811318c219ac33789430b1615ac1538e730f2a5114153815d18c231dc16b9263193e1ca48f5526382ba498c51f4e73a7d64f24089879b1ce635e29f5c3f3279217fc4a182a718c2044c9f5944588160d0491a53eba7920fcc2ff8c77194543be8778bf6a79351e46bc4f77902222fc7bb52df8cd619bc2c5815700e146662258894a0870d0c42b4f3f915e4cc2710c85f182535ae7e888169a874fac5a54a77a9862f423f3cc0d17524ac45a245c7855e104a28dc3f302260cd428d85c70b2e187c9a792751e7e33c22e3c51b0bf2188c06f928507e6171c3f38335022629dc8978519282a4b7c371852f288a25c431a4a7781ce1f9c19a850f24ea01c4205885705460a9c39547e7866a512a2e3c51b0bf2188c06f923507e6146c2fc8113250a188c07380df0fce29dc2c5850f00a61e7c86b8d6b1c42171c6bc4a77866a350a3f3cd6b066a1cf43a585150fce49d453b4d6b866a35ac3cc850f246a49d43bc80709c430cd410f80150552093c18f840b06c60a326b5c3350a2a350e93a807114ef350c205451b87e6044c28d85971b2e366493a8d1302be410a28dc3f3022629dc94b8d1909da1d748cc851d0a3635ac0368e210f224f24a2391eaa7932bac9e4841526de2fe43998c5f14424f8c60853c9866a102c0f991fea61f005412a93c89c430fcc0898a77252e388491a519987e6044c53b92971a321cf43a591990f0a1e2c48994bb297e4c3c46a8d3b29a5514674694d2a88b34141df94a728b9500e2ff8ea6a7934f2400a5199a33235e2987caeb01124ad63da948b103146661f9811314ee4a5ca5f90438e960cd4288927519e2102c68986bb1a870a9ca224a77866a162c23092750e96102c6898cf102be1aec15382a328050fce08983f3208653246a192b5111e225443488c3118e466477891670a3a17e453b946528a24f6a8cccd4329924ad444a90570b1646642fc9467209546666a194c9256a0fcc44a845b20ae162c22c888f10d2410c089851b0f2e4f6c75691989a870fcc98794c929b2350aa6fc0ff27b553663c894590b2e44bca3a4d43a61e53246a194e0a997049426454758bf2537a6a1d30f0bf2410c1f981130a7e350c9ed8dd5078a51426a1c3f30f2e410c6a194c911aa51d4a65940910be21bc5c88c0517ee2d0ca6c8b5ea9e321845c05475a086350ca7583f2a7ff44bca334d43a61e53246a19475225e14642c893fea9df524493e54cb98022e6c60f8c0b183252be5a68b6929962ec2a3ad30f0a7e51d2987d4c920860fcc276875d0a361e44a57930f2812217c6028bf7179a52344dc54afa99252bc28d530f9802307c60c8bd7261e2fd28ccd19925d252e2a76cb7d1666403c5b654eb91aa539e69d93daa7ff1b4c9ff54c9a0861cf4a7394c8a9d304a443754e78bf24f6ca72c85728870cf4a2154d396f6533e4318c029caf522c9258e56a087533ca69904329c1538e3d68856a9c317e489785190b2e537ea338622a9bb2fdc5a18ba71fde2d7a8bfc21522fe3fbaa6dcc330e6553661c88ee0a9af218c5bb54d586660efca00885703ee2aaaa69c3f302261e2ca5f54d1974e11ac5bc54cfa99235aca2354cd96762e7c5ab94cb8f823502a64c3f30f161cf46cc93f70e96446c0368ead1e59531ea468bcca98b218c5ba54c3982e1a245f7548da91a30228ffc37106d60f5c0754ead90aa19cc86b8eac960f22e48ff43f387e635e2333c52f0c6d0fce08983f30cce2c1c28994bea98321fc8bc8b511b7a2e12a5fd4471e5e170c29754bda2f252845a854bb8bfe1b4c33554b98666408c1d154b7870e04a41c754b580fe402c1c654b38c6652c62e0852ea95f17fc3698dd4a95b02d401f54ab972211c45d354a78372529aa54c9a920a5529e0d88670a94b038c311524b8ad6492aa4cd36b193d33ce01f804119e541c68388baaa84f0ccc1dd836a993f1edc729942710310fce6bc86670e7a044c1f98895132e17fc64f94a5294e0614a4c54a78cde19cc3748ed6993f1b942ff8c4107e622543378185208e375464f549d90aa0e3c03f949d0081525e59f8bef25622e8a15fc82f057e20a24efcb1d1676407c5cf43f38bfe277a1f7cba725622d0a174c3f305d20fba4efc9df0dd619bc33381b1011a525c2898c9f8a5e327aa52c6eb01160234a4fc8171159277ea4f89df0daa36b49339162a947004c0aa948100e152862168b8493bf5284a4f85f928f2199c28985150e7a044c42b8cd111ae1b942fc8c411b5a22b493380bb1ca620543d080152016277c6798344a94351e440481131e5d51e6a4f85f9022651e27b4c1851ed151e63729478a93f17fca4b549d90aa09541c74ffb9ff62bc2a4dcc0710c62dfaa14c6e9285152667568856a92f1b943358dd527ed52565d5846b16f9523ea478b70a7a34f445a054938e525246056803ea91f11ac5cf548d8d122faaa45c7b505f61eeaa44c86116ed521e40a8feca90b51b404354658cd615ac311912d1f625192a41cb951cc62d8aa40c81505421edaa3fc15b0109183619f860ca8fb1f0451d547b986628eaa3cc8ad28e619aaa3bc22906d551d63698e7aa8b7217c5d34a7794ee24f4a2d8622a8e716fc76b5471859a0dc2a37c635015a3bb2a36c72926d61edaa35c729054a) (ReplayFast.packedGroup 6 0x546e37382ad00251fa639483410fd154661a186c08bbb30d42ee81c70e095436575815f13ed4bf63e5950d18664bf29ccd34f27315266393856d2931545e02582728bd31f5c2b285e90a1e1a7c2ce5515812e026425d50b3802642ca539d5111eba29caa89d057112911fe213847eaa23103420581572a215176079811c84370ee4199852b0a52086c704945c95271c9c5495511854e01c2a87cc5712854ade2b2859c86230c4495b54618bf25182714c75d09da38a4089498585962612a86c4fd0f961ccaa85c1cd0e1106060d4818103bd474634b91d0aa13040c83ec5290085193683e8b1d0c9a2ecaa83c21b07114ebe03793ae9eeb3dd459f550581be482aa81d503045e315c7aa550385ae1f6c390822720ae159496e55019d1e30345f6901d105153fe5a28e01175153f633a81871fc5345620e8d14a9f303dc01f54ef86661d541b787230e4a53baa0ec7490fba27e29cac0e106e530a62fc8c289d0b0c9ca7c82552839319e6988cef1476319c649499da72a3a144ce54fb8bfe1c843aa8857150e07d419f8c4b13ed06760d2819ca9f307e419354f788460fb21d6c3ad076e2c4a0cec19d0241209e75387230e4a1cfca778826a9eb1d1c08953d7827a4f5a74dc33b1d3553ce9a78daca9c7538c5e14a3f893e12740098a3ea9c72ecc3448bb6947f127424f8a3ea9c31ba48f854d98896315aa64c499092e0052951c3432545530e30294b78ada13ac3da94a78b864ad2a24c33502be512463054998a5213aa360c15f18c246bc2068675269e1a640c9858d0d8142c600990b0a4cb0cec93251f9901a47e234ed3bb1ea11a6634c869ca8f32b3c31c51c7802e402c8e354658ad6202c3da54618d2e1882a2cc2672899515e8d7934e9d130edc7445077840e08f4484464780de41da320c6470c7a1902a28c7230e4a2752a26c51d0c71512633a858d24ea506e689841105f20aca32dc39504860b0228ec7230e4a00fa200c3d115550fce302801702ba19d2089c65b07e610042cb81130a3e14743028dd4a4c72eb42168b648227196c08994c90c0a136c31841138e961cf41f9865b0802165c089926328361e2c88d8b0711524fdc30288af28ad506e39e92eb27c705b4a4d5299979217645d952638e961cf41f984010b2e35e488d8605289936967228c1299e34f0c5b043f38cb610042cb83f325310ff64b9809e87e7369432d84010b2e4a642009263269e17e4089873d0a1a0fcc1fe94508f2b33c419a82cb0f29498e93187850cb610042cb9299a2ce39ea931cd790802165ca248d791b4b044c289850d297d0ff6a2982a70cca15ac93191af07fa103a6cbc2cd0f75196e6cb84010cba165c6d286e50dc6196ca0d878b25324f8aa14c33327b5506e32d86e30dca3694200865d0b2e147c39e93e3a56a4cc2877c33b27b5196e200865f0cb6044c9a790ef0a0a0fcc8d7926327c543be20086e50cba165c87791672522506ca459330a6cf2d1c60b8bfb172a2d8c594821507563082877c401269e1b8c32f865b0226512c2868d1b07e6506c9318343010d382e2168ba89b4b365c200865f0cba196c2cb8677022613b43ae87850f221e4ca2c91672522147c02a801b003a1a8c30f934f0d421a5c9b386e727f6369442b948b285243bca6a8d95020e471470550ef868a5024609837b10de2344a608a1f10be1ec487754299d1a0a7c19a909b081e10545fc887f16c2287c5a2821523ad4d9e45b93669b2f365c61151a7a34e287a6cbcd9708021974270948b2869365e200811307e6365c2cb865b28c21474a258343068235e40429428a8c3197c9a79263235e0d0c4ea526386820a8c2094d978802044c1f9865b24c6365c9f1c3431dd9365e32f865b0826512c153934f1b2d1006200860509ba4f8c3355415a82a2d9a9f1c6e527c55116a04885f1722108c5af54358dc61b9c00b541b8dce4feaa0acbc317aa2d2c5ff8bf31bce2cb29f2cb750d122dc29f1c40109ba138428d9330a793102c17784caa6cf1ba437588a71022005a96fcca527b5294e5299460a4974d9c38b46479766191c5e44fd996ae085459d485996c22f3c5d48bed1e3a2c9a3cad27508151de612983028c8319045db46698b6e1714425451b8c0a435c925948b002d10063ca85ff07e6146c08984ed0eba19a43bc841527923184335866f27ca4b7c63b858b1dae100422582d728b2023ca0d941508c24dbc3cb86231fb242940fe94b7213621649f1541b8e7a1e347ec53c98dca4f22a0bc8b71dfd4f2633493309fb33a347ec47798cd217fc1f9811327924f9496f83410ef14f2678394170682102c96cc20110ad19a63ca85ff07e6044c33492d918c219ac337894318ee057416b93c929c622b29e4c58b28b215ac8f5872929314b6608983f324c64f2433486e502260fcc93192d902260fcc93185ff0b7a3ac41fe8856a79319a43ca85ff07e61e143c8912f0ce610043dc8809279119a62ff83f302263ce43348c61193f00fc02186388cd3044c1f98f390bfe506c64f899d008200fc33486731d7a214c1c78863142d102620487ba8cd319a42068d4b10c64992a0dc11307e63ce4a0d92d89d7b3af43dd541b8cd210341a191eaa7d7202445353c98f2a1e141f98791225e4b6694b91eaa4c72bac33485c69d63214c3348eb09e730d0479c43fd86860ff404392d88f2b))) (q (q (ReplayFast.packedGroup 6 0x55e4a4090b081ef05b460785ff02da03dc6bc8813102a3d1e8588633020a4f8a6c3c9e928fe19ba228c46b221103de0b680f7181d0e06067955281ef35e41c08d870bfe05b46bc80f7188211424b0d463294642c2228d3e308a2258207bc38118ae1f8c0b68d7901ee55e4a4090b108a24f8a07bc38118ae1f8c82e86a702da35e48968bd30e5e1e643cd8727115a27dc23493e3175a480c5f88b972b261144acf8b652162078c884856b165619d41e380f724ce3d1a1c0c5ff02da1cbc6bc838118822b2c9f141c3883a4aec23581c2959746a40bc8961aace22b21c0c16d0e5e2e5c3ae867715960e044b090a79d4e4f8a4b0c4ed0f361e64394872713ee35e485388e527824f8a1c0cc1b17fa301c3978c150f8219dc43d8a1f0f62344450c897f09da1e646bc8b65041e56bca308bd309ea429cace90b105be25846bc8f2f0c66215c1c093e2ab630c3c4008f1eab5f1cbc6bc91a927c525865608a750e521c9c45689f708d20294a7b88e112c242aaad6c7f1044a1d52ad5cb95166a38045c255a1ab422e4aad4c5bf0ae1569e67c88950eaa0b5c22e55a597da073c59355a3845a50aaad0c46b16f5501e0469406ab3f1284456559d9b263cbaacdc08d0036159c0b08674ab333d5433782d72b2f061403848e58c66565c170c1012015066625a84b705c206644725597a932327aacacb7516e22d3c81c8b149b0f22d46c35593a57a563c4568c410942128c040900b19915646041846b230d563e62b888b2b1b08a4a13558b9756105c5b1512d8bf21a84337912d13d219ac0a885651886518aac4cfb90ae1561e046808b102d561646091c09d6702d475986750b1a19baac1c7210bfe52643198857201606c4080803f0cea07d43d28754a9fb17e4a7e87df20aa56061658c4aa86717e4a4c863315ae18947c99433201603f405b80e8aaff55fc8e386470cde06c4319557f9af217fc8e38d93297e53f62b689e929fa30faa93c5f92a4e55f61159054aaf7214c39f836aa94751b4a51808685631c84047856b2af21ef415881ff1e595436797950d0c6555e62b58a8eaaef3f8c45151a9a35222b2989c8a9060217fc6c9863319024c4c805556598a20b342315563835a06dc09c5561a1aa547643d887f20ea1f0420e8baaaa3330145fb94c7262d37ce34f86a30bf218cca2390470a5237caa86c4931b26402a853c5ff12951cbe6bc86e51af255bc0b68d7927c6429c0b6872f1076519460750a7aa1a429c25190b0aa1b128485354e1893e0214a46c6072a3151963909464a89f2f34a469520a7af06b4252532190121f4c4514dad9b5a482c0d992669dbf55946d648a38e424eec3db8a470ea91cbe397816d1af2228c76f8c0f264220ec77f5321855a204424e91f92ac21ee2451cd79214e05b46bc872f093a127c85888a329c14ade2b59320914735e40b6872f093a127c858883b181e5194428856b2a3a5432397c16d1af24adc45193d70e5e3b7a451c16d1af24adc458944f1dbe228c60782f926a61974970544f9af24f5e60788b12ac54ade6bc92b7117e55ba94ac42325294ade6bc92b7117a513a95bc16d1af24f8c372956f214e20ec41b84a3094242c495b9577181d4ade0b68d7927c61b9485384a3094242c4ab785ff12961e7c60786e520662cac25184a1216220ec0898469106e210c5f88bad172e4adc9eb856b19fa4d3c4c787b924ce0b2c872942b16c955dea92856b27de4b4c323866aaacf128485852b78a364adcab353d790122e5c60d8bad083a33bc49f8d030cee4f5aab3d5671b594f5e3728f2f1b5a11a49eb53a38676126c9d19336aaeb005400b899aaae7126c853556f8dca55baa2bc65f28ad51263239448aae33fbc59d556f8bfe557431994e1214e2044a02544f8bfe3c546c9944eaadb12844534d938dca364aab5c49d0fd2021aab4d17910f9559ea319565a4ce482aab1c8091149146e393856d0a353126428815f18924a8aab0ceb1214d557e1ae8fa8aabb1b944524a938c0a2a4aaadc49f2762005c0098a28aab303e401f55579746340c5c6555581c64952891c801103e448c61a5553818e0462a33d4672415554662186a72a9f3114449554d8e6a0464399464ba19e188a322c64b0c8a2f22aa5c2a7254555260af8088aa8f1a94447554585ae0b4c146554398862252509c5bf10311eae0ab87ab142555062f9854caa7f17fc199903108ca408c37186e701014af695e92b8a6432a3c9cc484da6424d3a1e7c77d079e1414a1943cf8efa4a1442683ceaa7b382426791ea9c4b093c712553b855e080aa9cc18903160db2a9bcf31286542fe42590bf0f7154d61a0841099631cdc658809caa670be4206429f853e102a76ac6a11df24b844478cf51daa061449e920aa33b005c8ce55319b1620347f64e139c26410aa97cc570cba197c22582a728a6214c2084cf38782133c7048cf2aa57026c04b8708899f0cf42675511aa4a3bb294fc33b090a1104a88447faa5611fa346c68d253d5436a868674aa5b17e4310552b8f9a109443e5529a5762ea2a93d34f29e619ac2b286bb2415549639494652a4a005261fc01d0e4e30faa92c80d28d9087610e82a505b9548e393856d151d54865c88d03174d547e5c38d0317395476393856d28ca47e41f94a13866a284c03845dd936e1772360c5ff02be0d0c3608cfd0826) (ReplayFast.packedGroup 6 0x217c5fa54fb97ae52065d8926716d150de07b887099333264a19c3c527b5326607b8c98a81b02bc0c180eaa4cf4bcc597525f973a2c640668e86a4430eac597511581ee21aa881cb911812302c5f58ba729562c94a90924f21793e8e3b78b408f5b3d9c5eb411191ea439207bc11101ee1eb4795cecb115e4c4a742c215272102f605e8e849dbf48845e84e858036181cad486749be7040c93e4dad96d22f145a68de7165d1eb63d693da98d72e945c78b5d18022f2c5f48b2308e24422583c85f17222f345af8beb164a2e9ca559108933b13ec2ec80cd039e30ba4cccfa317ed1eb608885ff0c66040c0e1863109c616ec021833d1e5a1ca43d647eb882e53ea3d6c57100da1a94823866e8c1b231469d435d918a2fba198cbf505a321845ba425991861fb462b87ea822303dca8682d1180a3024088825906ba53d43c687ad18062d0c5af83311722108c2fc872110ae319c4c7860d16f2266454b8ba68c1b551c30647ad86ba0b4408894f50f5a300a472c78d077e1cec75347ad8bf23eaca7e872113390d7612c80f705a23024a868c0517222fdc3e0835d16be37cc51d435d8f5a096608885f906ba53d412c8c6a86bb54341688c09172203dc3ae8bf706ba2d7c4728dac86bb3cac168811106ba300a088c0f724ce0442331c31727210cc61ca83a516f2551c5d3411181ee239408880f71d0a2c1c45c88a506021fec1688c092a1a30145fb87c106622d7c3ae8b43249a2e9cac286629d0b0b441988b5f022230245c8950d180a03dca638e631be7287c4b988e51b7f2fdc5af8b4329ba3b84aa3839516f10cc607b92670f5a04461688bcd04b22d7c19882d101ee36fc5fb878b022136fe1688c091722543460280f70eba1f0451d8a1f0f6236b43cb8dbf177536b660287c11476287c3d889ca86630b445c88c0904b22d7c211950d179a301407b94c71cc6287c3d889c112e60cc45fb878d168644549ed909516490cc65f5875d0f820cc45af89cb9c6e2d0a12cc2d1180609649ed43318f2e2eec27d863b24bd096607b950d1d0a0cc412c42d181ee499c16849998bf222ec45488a51b5a124c24a88130d460054a1b460d8bf21c84a7e8857067a0cfc30691031332262c4e58edf074a19dc9a78c21040a4152635d5b319110b4616880f7281a17e46448e7b2b6a56646c98e5b0f2e37544a58529117618843128df32922427c9a780c10e52426ca1990c329021efc64d8c6b211e2cdaadad40d191217e41688d931baa56ce31280ad2536567684a93daa81b0b44a8680f7281a56742ff8d930f2e18cc3188e5b117222ec84d94efa9ae427c86194ef0f8255a450f87b11f1656be4318b32ab3b5664a06499b8026266aaccc0f70bfe364c3198103020a18c429585291cb6402c9a088692a7b128486854ef972a2d1c53b8b63175608541d28c20a99b2f44a668b88a81b4f6ca778e21281a54f2ac9c5ff0cd62b3c318553d93d203dc3cb953d04cf27a42ff866b10ae2b3c394863904ce00faa57c85f281230645cd94af18015036a068e20ab1314ac294857103855036a0693daab070bf412e557f982e1ff460f4fb1811a3ec2abccbf3165a2ebc5b394132211503607b94ef0f2e54341e48111281954f619e833f23d5503632395410bfe30fca9e940d0e5247ac1338acf254e170c969540d90ae4eec306940d238d40868108b5caa83166c3fc54efa7b60b44a86875d2812217c60c8bd718022d345b490950f8236d45974fab8e4a3eaa795c8e501ed157e02180892a810d76a86879d0bf20d74089850f0a0a1fe416d82d9140e3eb48f5435daa1a03dc61485f90c4a037c310934f28c23eb48f587271f52157c2b694c306ba0d7c33a82d510de3cac39fc4c911a91cee39f873b29dd0b4616880f724cf1e2c6c940a3866e028a742c7210f1a53d41df83331d4e507430386050eaa3a14113803f192d0b463d682d09f47217c60047ad81ee1eb4472c7971b251eb62ff80f72a1a1e7431986312a6e070c29585291cb6215c45d88690f5a1ca4ac48fa28f5b524455542d185a23882253c85f18310b46168833127b5100627d8bc4866303dc2ff8fad0f2e0ccc42b872723d6099c0818acf0a5e325c33a808d04f2499ca1542d1aa1a388412cc79d0bfe03dc31885290a5654dc3198dd528fe3eb442b81c311ca0964a4887ad0f661004253830306620b441698370aaeb217c5cd5567802655d2aa9c7c11d51551e45d8d7caa4f08140609400aa1b03dc3c88d92a9f70e9470e4d5989f60db41b580c1040a3562a51c1f10081364e2ff8d930c6551fe1df8fad0666535442b927d0e4e5242986c1cf024544b600d8106822317fc0888d938c622b3c0e14acb8bf21a8478249618fde551a07bc16d01ee303a158c111038719ac986867481ef03dca7a816d180e1c840e187db0eaa540c158886329f62dfa158c7210fb61d54abe822118ae30fc4fb92dd0c0e1594acc41c38bfe03dc3978d790562070c3d08815102653d4ac141c3838635e40b682b110262054858849501ee35e4a7a95270f1e464cabf42b181ee070c6bc82b12a19070e6bc816d0386204c40a90b102da1cbc6bc8d931152235c08881052935070e0b68bad183603dc3908b970e5e35e489689e9188219bc3358acb027a15945bf81c30f7e2582896c0f702da1cbc3908d79114a567446b86990fbe)) (q (ReplayFast.packedGroup 6 0x8c3bf49f39f1227ca99fc06f267d38b63768e2ca3b71dbc8ed51ad866a46b23cac06f0f2944060dd9100a61f0cf4987402d8c8600b2446c88d27013c7631f8f1ca6231b94988534989364d2280acf01202953ee42a9536a9331a8caaa5465877a54faa2cc06b2a610f3e2fb83cea89b2054ab554378dc256129dac60529314e6e4289458a6f32144a2650d3866e434a9b4c6e126f14d464609368a57b0b6c9cd476d8bfa1db294ac5f71295156636d8558a52721849a84a43898a290a55fc4af157d497e3699294a4571c94ad651158d4254b21cfc347073d253636d894c9e570cdc9da4f05811e4a4a72ac1a92455298e26e8a6280bf0b6c02f4c8787b2395238dc097013212f2230c7db210d0a2e0e3870284cf1ffc61a421d8fa65192096c0a905d104460888f2b190e03dc38d8359025a3c1410e93db257a17fc199947f2b1e099a10ec5ff0c6621c40e192571f1e11842a9412d81ee044438d8c871b2617fc1ac92b30c6618c4438886b038614a47c78565222a11842a9938b025a0f844b8828b1dfa19bc62b888b110e087416e93410f6602dc79651158e421f6c88d8f2d016e0dec0fa83449e7b1c843ed874f29f61d426d6cdad17293c1639087db2a061d42643cf2b2b3a321c0889115118a231c7958f050bfe19bc79e8633016a14747538b071825492642f8b9090b324a442c4f05990e3c142ff866f0cd6503479e83bf06665354a008f2d043e13a43954f3d8bfe5662782cc8702224454463871b0bfe19bc3358f0500d6411c3194f059e0a22540c2845c9e0b163c3f94edf9a464f6a76dc6332a1218c2643c1110d4a17fc6434dad975611c476f4c878c6618c4ac48d92909f36b4600471b822203dc461871b25c21a6c69385ee8e37044464382591186213c34d8df7111e3bc467a818b030a1c6c2f38eda909f044446180f70bfe349c78285ef8d4a1a9c62b8cf511220b4c4278f3d0bdd3cae7958110a10722bc435428f96e22d3c5ba90831629044608880f710e217fc319828f06f6040c28e8856851f0a3c94a93da851f50dc14783c527b63b5e07b8a4a851f50dc2ff811101ee0a3c1df9257222a18cc318924911aa497c6c981c30aa654dc2958ca31dad4926a1b9115116e56ec14750c19a06493c860428f851e364a8e9d5b71d662e64abc8bd49d6756f45e7428fa86e17fc08880f710d618cc318852b0a5256d446a81c31d661c8442b837b016e4d040fa81fb0ea61d442a087bf0fbe1e94456846923a60a3c84d909f29da531c6029521249e4922a76d0a92ad2289447a886329d93ace7598ed70ae21474ad455b581ee21ac45b94372b6a4f6c84a885f2b6f56dc5eb55c3ab861dbc3b48b46ab872efc3b58b38ab8349cc116829505220c7412e55bfa0722c9aaded5b72b73217c7f555b797622da460f926717e956ce59392f3175156a62c7874ea4e7089c9395553aaa61c843e9874f0ea24fdc8784abf957e0e7458955538e421f4c3a7875127ee08ac11092dcaa3f256c502551d844e3212a8cc74f29f74fdca78d48b148e1eeaa77c3df10d953361eb8f88a8271c8475352b19fbe1c2292fcf9910a2369c2f985b9280e22b2692c7230e9d26661ef8f88822304444cc92952811266608880f719da044494a85ff0c6218cc92f8d2513314a562ff8f9b8c663e6c318525f972255d47cdc8b91cb534960888d2501ee3e6c6028bcd174e1f0420e92bb143e25cc43588b927b642545928dbb1a462d7a7cdc1111a4a03dc88a88b91f364f6a827cb911e9255d2810c3bf10d93e6e43883c9077e52ba7a4c8b910d5349608888cf222932660d581de957f0e4c1cb8b1882233264088954721363264088954728262afc1c883d107b60f746924ee1980a36fe4318b7c9a4b430c6ee8dbf14ee531c692868927ca1f045ad9295167d36fe86195b71e92287c4b98dbf10c63e6a6eecbcb16ae2f447708b3a957f326408888bb2b710446a09811118122f54a1b8abf16ce0efc7ff4abf982e2ebc5f98b99157e2cb41e5909a957f105c1c881cf221203342358351170234c41e4898f25622d2a088d413022250dc1df83d71bba2afca6b4ddd97222fac5d39519164a2de451288f5206d2afe0889437077e5314a098111286e0efc777925701ee17fc7c18f990aa62afc5c390751d512afe34483d7077e547451288f5157e37fc58d8b6f206e2e7255fcbab083a2afa088d413286e4084088925f1bba2c8c5d28be925e62d726eed25f282650dc8108111072237745c6904f17dd3776a0994372042044434494c1143e270443180f71bba56541e4938b26ce1d7c4dc84ed0bfe56ca827cb5b16421f04827525fa82650dc810909507be53ba810c391172230145fb8b5f1fd63b841ef8b4282232e245e58bc9173e2d5c5e894cd187a0f241ef8a25291e044458e4ddda0422e946ee8b5ca0431a248108a1f2906554ca8f50218d121ec44e0902124be4bcc5948ea31635504e64c80f719c1326664c9437286656d4a19950d29f62e645ea8c1f175e504ca7894af2b522d9aa78c3bf29e153eea19950d2b7652bc1ef885f29f556ee1df93daab7303dc43655b796c62df4594948308460e5c0668e10ab673e642a94c99993250dcada95b329f956d61c894c72b3a440aad9d437193250249ed885f212a0efca7d55a9a2120f7c596559992e218caa86cbeb29fb) (ReplayFast.packedGroup 6 0x4ad65c68bc917462c845ad84171b7536b65cf8b1d073a2dc257dc78d07aa5732360c6c115f623546d692b51a765024abc8feb20da52baabcc5ff01fe0f2c63586350a8a21d295acdad00aa2bec46a8d3b18d656dcadc94089b5b2bec46a93f2999317fc07f83cb10e231ac2a28634960f2c1c64b4c6ba8ca03fc1e58df324812c1e0408d0495f74cc436081110dce1b8c2ff8b071e024e1c95a947f199231ac6d68b9b17ae2ec45fa8c19169a2cbc5b4841715f636c26d6d6390d822c1c9c385ff02221b8c95a947f28b61b9c7808cc91b5a31acb198b572af22e22b19cb070d8204443738f01270e33242ff86e3256a51fcb1b4cc98bfe03fc1e58635199237cc294825500814ad62ff87210fb63cb487692b5067a15b47764b078d8217fcb198b0728fe1e74883884fa7c22f5c4278bf499930e2c1c68853067a0cfc25582f9060257540434b0787921b0408886e30d8617fc78082532c6a2c1c7d6833319924b2c08191b2960f2c1c5cd8bd717622fd460c8b2f178a2da420b81cf0c7e17646dd870711da25dab1cc85f17d558de42f94ab164a2d7c8848b90ac6b03fc6cd863505f20c0456792a70f7958ce08886e30bfe504c39087db1e7a3cb495a94f5067a19743aa8c5505ae3d52b18d5c3180a2d0c3c08bbaa89317fca249592ac5f0f24793562d92e2432633a90c90cdd1b063609330ac57300c5b08c0d234a2d12b14caf703fa0e3ab13c54f09c23982780c6e30dce00547804f618676125c7b0562587260e6c5985623912a16749b0562182be17fc73a8103092e02fc206818f01e158767c3904387924f6a63ec5ff0c6218cc2718c4992e219d2360c5ff18920cd47d68ca310ae4b2c3d591eb0d82057ca208cfd0dce3dcc0099227055a4a8c93a84450aca31f43dc4c49989221dc82187270e5247ac360815f19fa3dcc9ed561985ae08e2933ce7527b543be9338bb0a0873124b0c85ff21de018c2ff904323d543be43b85ff0ada395cae889e90ce650d40ab82ad0f7a0c04a8d90ef0815546e16d84669ae703fc6b94c499892502273ac33b212a03fc1e590230dc6532493e4c498bfe554473a95510bfe214cb10815f2c3a33f4208951b1891588639487271dd9587e3cb886aaaa35544a6c561d91164d842b292969ceb39d442b561b86764bac1e492cb0e5246cc704815f0206126467e952f81020e2a8d9c03f00820e2a73ac5ff06820d0c776856d1cea310c44391b29ceb146ca978e74ac331c8497593daac2f3a3c70046658cca514a268c4d10996062c0f056159c2221fa72ccb4d1cb22cbab09c3dd1f1142be11690ae9b5722dc6d556119982184ab07d24f151558364428a2511ea1f9e5d495a50fcd582e24d84ceaa973c3478554b786ce1042a20c15f10a23124a208674a59b575c00a93b12bb51eae19a84490f56552c7ae8041010e021401f92cc8f57315c68c87e10f5551062b2927498fb1fe4aa08c7c9caf18142b68e57296e522ca208f82ac1301b403587f4ac0f1c8419a82272a75547ea8f826aac070f5cb0156058f1a0f549995603866a49d493b836d045e038403852658bfe504a91cc75502261d42332c665081d461e3b49238897f575c90695db097d3b3603f80172016461c9328eccac03449438455ff88523f7aafed1af056557eeafa8fdea4cf499c60f55f9885a407aafbc42b1fbd57d6239830f097557c62ec95f08bdf17bc8f955f386760e1aaf8d067105d57be6518ba8abdb2f146558b82a1eb1e1487a55eb8dd657a624f88a89f9320ac75084bc92c322bc7e4896126c1579e83388f50975542ea858900abcb0cec6fd51a5a34a3e2aaf1c46924b157867648b44abbf0c3c41554d9911e536444855dd893e576aaebd5d70686057c91255db82ba171ca70499b893a4ec424f80171335538604586eb07e65382aecc79710350fce2b683f2abaf2054156944d0e4e57562b687bcaba71ba4906856b1026320c9f793f10cea191caa084070f71556e24e955aaba3191caa04e9f86760e2474f838ea5971c9c96555cfa706302a8d5c78d2355573611692732b970a5414882f104b943d639090f4ab9322bc95c487387aa21caae3c4a12b39324695d8c9110f5366e1e38d9aab8b0f6c4395049a0923002adec155032956d65d88dbb165d56c65d28dbb164556b624988a7102a2fb2735c4931cd5484e1ee9212ab53124cace55858026005cac2559d916e204445349cf8026005c00a89ceab3320bc6808fdeab1f0e9c58a558987be3c9aac2c0151451238e1c9809d06a2083c4715579973e105c59d89df1a6a3fbaab5c4171b763fbc5885555918620caaa6c8c329df1e4ca77553fa1265532a9bc01b003a0d12416c5950be516962d885a5105954c6237940aaa13033c3458612a88b033c30953e98f8a085c39a52fb98363cf45fe402f8eca00ba95ec899288926060828980a48f0064923528b8c924bea263c8c5098d37ce00c8df28e771cf439d4f018dce4fa23bfc0970efd369640e8da49b43017c95e496d867e4a2a433c8671e012336466896d1b423332017c739005d418e8ad90628aff026c2bf47ab8f5601c2830c3a720c1157e01e855ea8bf21dca2f5247a48e059a997c39b265d0b061d582c09a8f1d946a345ef8d3617ba6f9c33f1be5506e3af95b0a793121c9e453f9866a506a9f6d3ef27d94e062fb93f88eff)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec2b385f910ae0cf4a6945679cd600543748e6e817717e445d86eb0ace215c05d8cfb21da534a67dce6b00261ba467d45678dd617e4aa586e90112159c8ee9084aa9717e442b86eb1176551ca698e6b002e299aaa3c6e52a8d1bae45d86eb238154ce6429029046201bc28b53bfa77e2aaaa88c6750cd6061cacd54e1aa72078aa6ccbc913be2f42a63c08b010a0d0ca4654b5983230043b98bc4a91b57f4209502797f62ca45a3802d177d3df660c8b4d1e163002739d5b1179531de15387d90f6d315e0368f7c961f0a8c2084a739762409c5a646a7918e2c3a352cbd7178a2da45a68b2f005a3002332c6a526c2315c3538c43054e1992338cc7710aa29cc3f08565112a39cc3384c7790ae543c63b941f8fc62252629c49f093a507c7664885a6de314c442525f957e563a323c3d719150446323925f022151962da871c98a7314c5fc52658d36402c9324f73919e53ba34dc3c91ec1044699886470da604442ff869b1ee64f6aa2cc76b1c0151463b5924ca88f30245ff8c17175e2d9c8d28b4a9983330476354418e461c940444fa3ac12546a68bc3431a2d36066c08fa317714fb6a6b8bf69f473e8c5fb53e58f0a32529cdd57517214b7e39082a71fc61eea951cccf24cf1e74435526586760f24af28081071147ae667879ca38f217c59249438d32250a8b0c7c11b713dce19d92cb21c247ac0af948d0cea15ac7b94f999b7a2d827c1c75305b21d3a756cfbd170537de1c9961487e7022c04683f28d37231434d8df729b24d842ca87148c8f17fc10086e50222477432394470c6614ac2948e5b115e22dc7cc8e5720161274aeb8f2f291a1fec7298c9f0682018c9788f8326de105475681072bb22fe46018f7f90c62e045b68b7d16664f94aa588849d5b440c9c38a3700a239d643485528c8f0804372811123ba191c45b8de7aade33824b0c48b1151191e32382010dca04444b08de72ba62fe49b78bcf180630445de8ea917d9379e10086e50222258472b8de70bfe471caeb94d29caf0234632849f2bb6561a6f3c2010dca04444b086470bfe29bc74687fb1bce39d472b95d326de2fe4b158ba89caf4a9ca234de784021b94088849b0792586c2678f61020a4fb480549618dca22bc76588a92bd632048b0464784021b9408885ff12c2018cac986471bce395c7bf8ead29c2471a7bfc2010dca04444b095930c8e395c97582b3288251449338f7f25453ab62ff8ca3241a101467e4e5792c21b9424e95d7291a4baca2894409bcf080437281111bce1e3440d8c489bcf17fc03189610dca126c746948d27361c8c0214321918e4b7a100d33124ca044437386e304024acc190938d1bce50cc72b93da9bcf50cc7c44a93a5422d7a190c32127b513464308b4e86430804959926502221b9c37185ff078a2a4c72b88d1001e3fe4a3f8de7064212342684de7939e4674ac290b3139242ec6f395669caf251c2468e0921a247ac96587270ada395cae88ead289f01b403587f8952708041e2926502221b9c37185ff0e42215c876833d28b253d44a38087091a15b4549862f289d516610083c510e1513e1c682f705fe1ef255cca6d15722bf4486544994ca2ac457a890ca88317fc0318857066a08c43a894f518a94bae2cd87f4a4cb4f6c100848506760f14af98e090bfe3a340fe91b325964cc2881c0ff079654bc8114c6b895652d2100c20127b51b06a278c0884b33024b168bfe84031b04635825904023acc93294651c422e9c5a18b25298e0ec488152658d823acc8e9c5ff24ca51fa759c793196533263c9881a98d74f6c10086c118d651048e994091d6633247f592eb2541474e3c991d2a883510436088c3286a349c800884e98d7510410081110dce1b8c3609459296e50246358cc9289131ae02a8c6b27c256daa5bc7932709516646187d525c2224462b865d059a51643dd84ab00fe402c429838ea883080408886e70d821e14aaa944123a650247598cab289356e4adb4eb3a81201546358eb2a3a7206c8e954418f0a17fc390955321ea1f4c87685072a214bae5e795b317d93af62ff833510ae4384021815f28821b9c3178013017e0d8c70940638e4a018a709d533082117be319863101f214a428e80631dd908069ed8ebd0d821e4443896330bde17fc19d92eb077e4e2ca5b94492c4e384c295852900865324100840b2c523dfc317866b1f0615c42c48552a8930cec2ff87230e4a5122a5bc33b0bfe438496594499db63bb4b108f00a4cf1c94391944900864de275ec5ef1d7a4f6c73ac5ff066a215c73a83bf1be60e8c0fb91b30e4653544c2940d296d3af636096330bde499c5d88b4d16d2307c2168bc5074a2f5c70e8c011d7a304a933d2672b9a1b04b198bcf175230445b08bed25e62c9ab19c8c329b247cc3538cf4ab9b17bc3608ebd27c2499e93385ef8bde4e1c9ed5481820a402a79bceed020e3cda2f7c6c10f2632cc36087930bde573460f8bf517ae206ca4055cdab9a4f6ab16c763191d43861a090e08bdf230c2f7561bac3617fc319561b87923d8478055cdac3639e2abcc68919e1216642c8a1ea86b230c0084c7d8bfe18c43198c7d0a5658b28fcd1f9176618fc58d51f98c76192458e4c498bfe18c43198acf18913af62ff872121ea1f4c9fb91f91d7a19d433994351b3152be2a8854f0b2217ca360c6c127b5) (ReplayFast.packedGroup 6 0xacc56f43e3893e22b218fc4a104aa0cf41c742e1826a04cc02783e282c32b548ac8ad082b70e9c64d4127863e1de2080c1010daa334c09380af22c5049e63e85f902021b5434b80bb27324504a398cd313d231040ad928d024e503a0adcc7d02021b546699399228251cc2fc8697188227a409380bb02b613b40b081010daa51cc2fc8c7d0d2e3104aee9399017645040b682e082c3005491a415ba8c20402093c08b102a561404387292909040663e93990bf2049c289850f02c21b94325833901be1db42af88f112962b2c0ad8101017d2b2e0098f7910263f349a7494ba732049c28781610c9631f4372876d2b1d23c64a587f88edb00642fc86a11b0e1db2325d399024e05842828c7d0bf24a3409381610dca23c49cc8c7d0a0a192c529d00b002a4f9a478cc7d2732141428788f10c96144c2fc808b2bae2054043946d066e1fe416d82d914a60dc430f866e91e302ec2fc86a11596544c82b9285188623c4073833721c60dc41b6821f07c9252e16d82d9140d1db606f86a115de544c82b876d03ca56f462141618dca058463e9399017617e49da894b0c660404a4180128abf575c2af53b58dca05842fc86a10cde02bc82552cd8f822d8a8cccbfb17d22c8c5a093d115162e926e9cb8d162e374c5c2416198fa1b940b0864b8bf21ba4966416181764e64093850518fa17e4325816085c330545fe8c1b0f820b820b0c1610dca4e64093850518fa02ec9a094830029058605d9399024e141463e85f902c2192e04290e327c505862fc86e50d4219bc09393990a1e31f40b0806b2932192a0b0c07123320582170cc1516ca2e5c5fe8c1b180e51ec76341278bf2049c17080df0c494cf602f933c85c3049c3728c7d273217e49da8fad2681049e372952d2b224e642fc812712960b84319455f8dd2577400941278bf24a6c372952d2b2231f4350869f0bf2157c96685f3024d4b36046856b2109157e63e93990dd24b34aee855eab2331f4350958f8176520e40a94831159049e07b93990bf218942a981270c65561604595d702c15216036806b158e1fe42b69484a6ef1e3c9bb53cd89424f32058c0b114cd55be2dd84e321915546ac395509ef70f647bd5253844e494aaaec49d053d157e00b855eaaa7544c82b933ca61b2dd458a930d16d9552e7f78b48aa23124c40a88aaa733552c0b686e518fa02ec9cc95d70dd24664a38d5dd21613f3682e85f9011e15aca8880890f723f3406f8a4728e119ae4f4866b0cde15940a88d8b28c555460d988ac947f28fc4565055845e4152aa5c6e51b251ba6409856b19061ba28ccc6a10fc64662577c8b515dd551e3dc82c9109154061de8388a9db063ca7642258e4a08943a854ed99f201c444a82d70ea12b2e45a8acaa9af0d0400a82a92762102aa5fc4a11b3545ae784916aa907229424988d6a8e722cc5654ed591623b52989cea1152d42565ce8b6f152e2ce2823c34114cd3cbe5ad8b631bd62d52717c1d51c5d31f605d8c228ae305b45f841c3838615c4864806d208d02f605e8b5a896f073425b44bfaa0228820cccbe9177240ec59140bd885a31f205dc0bb0bf212fc45c88af116e0664372909519120414989894b1db64e1c98c89812016437c8718f2f25de434417d936f0ff602f487b839115be511c33b84152c194c4e3728e7b033217e46c9849b1d1a1394a5f52b7975e2d2c5ff8b991d222d9a72bc3a5162106660cc84bf116e22bc3728c891cae534c2fc95d721c21ba48055255885a37da708c42d04fa0e4c7085153980a58c47648b428dd317e437450d58f623442374c6e9102615ac95b86750e4e552276bc1e3031206343114c7d9c2209f20ccc4bf116e22bc05d85f90dca03dc0cc884d10e20f7c84f909b191239ec6c980fd01f204a40e184e31296402c01f9255216e162c2b8881528da19dc2768513115a1efc23494ed22a630120ccc6e501ee12fc45b88af117202ec2fc864f1912364c4b881c318fa19bca798677056a39740cc909a9cbb1c8495641999f1e21c41c88199174e2eac5d287c10ebe26e427686250aa6030492b8ed683330664375d4c517d5066643883912626347472e8a1f143228943758cd10f6225fc47a80c10c4a13b40cc8b91172a41d47638b8e8333151ca39819921aa11ac3e08b76833310b47fb94f719d607340f680a9033151ce594903716f94c4e7c780510aa613b47709153a2a62d0c5fb91dd8eea26e28a9d4d70ebe26e286ac46b21aa2de2876d59125b502f6325806f0bf2561c05e908528e64a6a325c5f929e64d3c3254c29803600741a28fa8909b17e494280e507ae21341eb8c29022621c286ad2bb143e289437587b111ea030431284ed1d8e2c8c81b8b769cbb4354a4187c11cb9334650f8a2512e623d466885469daf3b5c5c28c9b16a53b5e72e86eb943e28944b988f51d3a151a25fc6eb1dae575caa895eb21da483425f88631d9943b6aae881318a53b5e37293131149379e8978de70f713976ab4827d16a1379e89787410f791bae375808d011e1ba445488a519024fea375c6eb1bce205c72e88a49da753745c846eb8dd6229c25094d299f73b4c88a4cd1885a0d3a375c30119a1159e69685d922a502ee05d86e923ba3b5a05dc0bb0dd622ec009849319a102ee05d954729a502ee05d86eb11761ca43938e6b00864fea05dc8bb0dd6)) (q (ReplayFast.packedGroup 6 0x1efc763434d8f6254041a69003183d0d365eb8643165e18ec5fa8c0112e623147b88ff9069a2ec2a80cbd70c762fd4a42c53108023004a808c0aa0072f5c6008c191d46302a7b8c8c520023fe46678b831762400c5a6434d98022f5c0b68c1d0a62100420a842d082e307c5cd9485296a304c1a6863b17ea23147b88de191261f8c6c6434d882a27043d886150c220d3433b8de120e5521620b8b9b085a307c298840117ae2704a42963317ea2f9c31d8dc4a90b52142988bd7180212bc3d8950f1ee62d3410a8d8f191d543e4b995b4aa032f5c4e087b10ec6323c10a8b4d1ee62cbc06686430c2952162168417183e23245cd548381fe4902262c9e5098a408aa3dc22500e151ce1178070a08f0d0c8235471842a1dd43e0916ca8c725cc6dd8bd6a85b153c2a985b50be6369c2c9885121394fc65e58bdb0cf22fa29f7c8550c02528c1b5537b9f9e2f945f9867917a949fe8fc8bb70c862c8279dc8a11e7548d65ae8bdb24fe2fa283ec54500a93dc64628e619122223c2258d8c86bb19dc33c835d111d38e602f937a9c4b46fc072888b20ae143c3144d7580e233e471c44eb90a62154275431d9a9a3d02020c31d07b2013c09b8f7b01ae07540208d751c4a18dc29493409aeb010418e8d6c80830c7402780411fca1e5c6bc8cdf27c5010618e8f7b03aa013c1ec813701ae389483e804f07b20c747bd81d51c4a35d40204e25843e389400a4041809e0f6418e813701ae039402084651cc21e5c91a4e61ab8239826bac6010c69327e2cd86b8990f1bb4318431d863a1e5c07f93e28a0702ec6bc431d81fa140c7b8831d0a56402a18ecf71063a321c10f80f90a5218b43178c9e8a070f6402780e501c204946ba94910a0614a42a74d75803a087c9398d75002a14ac7304503a922140c9ce807106464fbc14984c9070a09729f7c08f01160c74149808109913dc61ec804f1ee215442a781d90b224e743c18070a7cf087c128829086170c2c2369130a75716e42e2871ca7334e649d58fb6a76b17ec2fe89e0a757039c1df8d2328020db43a581930c514e6642a93ab0a1a3e4a9a5ce0500aa4c4607383d7269604ea3bfc9c3196a26a44ec853d0efe1c22946c453118e22427adc9d91eb62792943c8c51122223c93bc6af20ad37de08883d516d22f5c1e48b8307be2cbc06683db17620e445f3927717ea0d6460f842d0d0637da93bc86b245b2da45d88b2f17ae2b2453e86f3039e4bcc33c91b50c7e307ca1f9045138e32d446186c912f223d44ec8c1920b257d46e892b0a41b2f5c89094f510e1482619a836d24ee039c16c8070a3ff1c843ed91ff0b862064567948aa3ff1c8456787b4a3a305b45cb5179867e430a8b5c8631721456642a90969f37215436d8f9aa283336472d8630a19310b418b922d096942c605d8b8aa10b227444f81bc807f18c431a86ed0dde02dc01f900b102a375a82ec8130a5d30fe3908fe30eaa08bc11392dd0b1a01c24a1d581187d1de605d8d7929ea4484088467597da18f45e7456b81763f6a200cbd708023002192c77917a5070e10a8bf881770c9461181c30ad619d405d46d5831e5592158c22f0ea102ee05d86d50bfe0ac233ac56b102602ec36a8c8327de250c33a95232a913f3640a959e9ef317247644f47962e387c5a84ed5893622a2768c7c7241115fe2bf8ec89d5f50b478a4ddda2f22d4210ec8112ad902ee05d81110439364e6ee8b8887fb0ff450f4d8797aa2e245b88bd1167631f620e8e17249e2202372c6e5171d27dea1791fe86ef11ac1c983768dcb3c2c59a43e3872e585210ec21d0dca308c0e1856b262214ac6c941c382da17fc0e186e51e8d08760b681c30dca0f8c4fb8c23043a51c24fbc3e302da070c05d8c2328e2204c2b58cfd241a574c641815702be101c63e89f687c705b40e186e507c6303a68bc15d21910876409821d1da131f66c58c4a98832e9c5dd923b168519163228b1d0c7a2c8261cd48f0ce12b2e07e86328f5f5344917467197922e7c5ab90e516391996121827087c719c485883f3093e19941f1467190262b2c452466582ba171c33280850f5e345a332c6650ce12b2e2b58c8327de4fc4a878887054e1ee251fc333147d294e102826a947f03eca80494b839e2c6a478c77f0a79211e27b890c8ef32f0427d8bfc8e5f2f2461c8be8838702ec088872f0dca17fc045808f27c6567c25088151ca625b484281c309c618c2397c16d0e5d070e04781c3063e021a3b6cb8d16ea11ac5d1472fabae303a374c721250d1a8e20c89008cd70c5ca8b45e9883a3aba192c0bb02210b8694c8bd08203224c8b5888e81774e6408080bb0daa22f48e840bb820231f440480bb0e5e19ac351934f1b160b8445f832485c319ac9a7810118fa20243518d8b20ba548c37293990bd217e41708847010a518c19c80df017e06dc45642e18cd64d3c0808c7d10121a8c6c5905d2a4619dc3bc86e501764e6476a86e9108e02140b688ad08d206b425190890eda0364170484798fa02ec9cc81010e5e1b943bc866b10124d3c3518d8b108e4174a9185f90026327a423c5e50ad6551a374c101101202ec3748a3e8cd717e463e8c410ef21b9408088090cd63de44f48a528ef31b9405d810118fa2024acf93e2864b0c94423476d97e22d945cb8c1b175a2caca1c924f21c9192eab786748abf) (ReplayFast.packedGroup 6 0x78c72a8dc70976062c8db898a806731ac04180150026005c4c1801f062e010c8058637128e1b6c8ce8eed0bfe26bcb108a290cf21b0ca088d3f1392073c38189e311ea4dc425e846921da1054686897d112500866358083002a004c00b8983003e0c5c776886b0eba010c8058637128e1b6c8ce85ff135e588451486790d8650444b38021006646cc85d8d3f1392073c38189db13b2278c4e08cef128223d491e8f411da24b5c68186551b9e031497c859ea3670c5c8648dbd085a11a423a8473143e2884b0a88a712e63a3c06787fb2b3131ae00b8013002a3bb42ff89af2c4228a4021900b0c6e251c36d919d0cf21b0c4c1801f11763fe46998ebb10d6272485d839107b646d482290b3196a08544ec95670f16388c4e74983a842402c03f8983078a0e3424889469307005400b80132c4246cc4e48083201601fc64b90bb002e00540098a291306230c4678e6525e646724c1c015002e004c514962718d60f24805807f192e42ec8d989c9019a04446938015002e004c51490b3201601fc64b90bb2822010c4e789832ace1e1464a95330de24de2b13d00b00fe325c85d8083236627241d39411002e005400980bb116e4e8c4d7898b240e130450a51b3879631ac45b900098d7005c00a801323660cec6355411a822005c00a80132c4317dc7765411802a005c0098a29002e004c00a940f1dda2154a08919d0c7e27248819420a823005c0098015268250444a649978fca265aaffcdcf2bea57fc25e5611ac2221bab0dc3df199e5846438879311a931262e0852b18912a1631285971dd528d65428a35051958365eb8689183d4cce1999332abfb552430854e3973a2d5430486f3163657cc05d88af176a2f0ca7191b51a9a36f2af9cbc516aa2e743048b1b02222ed433c95eb8d8e3db2af2cf09193d57760658612abb7584439a55d78d8e388a386c3d726220394ad981370276231c38655d387ae0ccc4f29023035a5382ae8cbc717b237fc5f250178bb213ec80b8708a63f1c845ef4fe1a63e3f82ae6c22d0e9a01442a955c58e2a1c74ae0c18d03bd42967c492570aa5225e3559155214a225aadec3c91f0d56e646995c49b2f017c0c987271b2d4c3602f81930e4e1d546cbc59709ba365c03851598bf61434313805f0ea916ae57680bb1619001e00380a9273e19542d5855c9d1317dc77586250a2a1af2507c5f71f223eac42b8e831dda143461f9158921b07340b884bc848317fc8908623230a548c97f86e71cf5068e5b78769162a2dd432485d916663e7c0d195b720a619dc33c84ed22422dc20d1cb1516de011c12f8b750c922de43b485d915b2292454a89ad1352269c497895b11ea277450789fd1d122dfc9ed91cd16da0c5c7cf81cf1c1e44c491d88312b6e4c3497c824103461ffc97b817b121947365bd88bb1cd639f48e655b7862e1da42ec8047039e1c244ed89dd12aa269c7478e0f0a761d648c355b5a9ea5182ad9c5f7262221343be92852b4b165c35e46a380d61af220dc41b0d45567e60f86c717c9566ead28ba88143011c38189db12520284a93d5270245564e7ea8c1ea77f2aac05693beab2324bc090558f934e414a2d1c9bb0b4556164308b72ab032f24397927f0c214a0e5b69283170155be91e86152a932f0c27d8bfeaa8f1a0c5e7552f96e611dc5d0552d883a2202571cae30245548e8c28d1b011a4bfaa8bc3cb2066328407f8c2d067a1704254952ea613094c98454a1993652846cf4eb7a35e3adc206550f831606a40f1550182e210daa5acb750d8e2dca62cc5f718b203043118677298252d451250d990c22db262cd0d9132221844b98b4f16da31645b554b591ea436643090d8a5cf521497f505f882e417c6e34383870621c41e48ee5296943665ba8b4f162a2db48738b6a870752d446288c7115e17dc3cb886907063b9407f9033185a46142e08f93222a471437889e509520a041c6508ba11639ea772c8af27b52c3e33b9120945f0d045874383a96a1e5c4578383224239dc6fe888b0452509c9ed4383a96a21a43cb878d230a4b9c1c18333145e37f44459476945f17dca5a88af118e1e343cb8869230a040c0828a2f0c620ccc4628eeb01ce3b9482b9003a8ee01c2772c3330b3214240898d1923661bc4267808f1dc928be8b384db1a36010c3598599011e133c68c84aa87071e5c8c2878d25ce040c1c18e7b22ce01b435980e91dd50e0e2fb878d0f2e44bc86c918525ce0414a5a8869118a231c45790030d863ecc378808f0706188c35988870a324a446188e8d145e304a1c1c10300a603a4036806b0a324a44196801d046e0a341c18856945f39145d4885f164a52ac5f58b5f1722226c51790e4a1b3412c35090d8a30b17dc8c254b58bee587c435886f199e1e341ea83c91cee4b9c8c2d18519114b9e2fb92e7290b02340dc8d1b1cf54b9e97f81070c46006c3598518a0071e4c7b8c8c310d539de2fb8625253602b400d8c89296218d21a6c34d126d37163e192e6869b14c42008bd7180227041a68dc51cee2fd480182151ee1400e4e08c0117ae14c4200834d1b8a39dc5fa87b1191e363c7b8cb4d0c2a18440668689165e553460f4e77a90a37161a68531080230043d88c19296a37145fa8f711cee307a6e2cbd7138204446e28be69ee31ec45eb8c01069a14c420089c1118a184433b888f1816))) (q (q (ReplayFast.packedGroup 6 0x14142a550bba5ca4f12859c7510e9e08bc28a8070a15b039c35686228c8b1914a1d42d985b208ca834c85520d119363268b2b17a6190c5e0507b85b21fe2801c6c717913f766008be90d8e2f6a671c73914c91226244840a8c0b181c3028084879b2dcc33c8b74810f231c6714085810a021a044c3cd1fba4e7480140878112021c010415182a219ca80bc7bf0f823d3460f500b97a61a0c5f14f65917632a27b1cdbd249e57e2783d2d311593b361de90229d8b1ddc32c4ec3ab821c523a0c00d0e823a9a757c9391431386e027903101fe386c0d78ec29ceb1bbc37680209ce74d3ca334e6f90aa143494d4e65882a2454511923e9cab1e349304e4d8bb219f47554df5a86e22e47358de180421b7c73748cd9b9e4e2436d8eaf119a501c9eb932c9b9f398467c86b1089a224a6e4c78b1f12144c83692570aa61c4484e862910a23b126b1c7210fb6223c3a785971ac534965be8b770ebe2de268ccb4507922dea689c8a7183929fe41084bc942f285c53f4c6b96da31864318ba694ff01a44628a07082a2bdc4bb8cc7019a29fa57bcdbb1c3e2db2557c64309f6372253fd21716de28a64318bba942f2314034961f02120d1c1f0886e942b128c0104a0791261ac47af484b868e105c1a78e732ad63f623a1cba1228a2cf230dc7b918a2212c27485e70add1666a0388a70b8a22a2167c16903ca0652159c3d119890a8e2cc862081d70acc30d80ea83e7023c25640eb856607cc51480eb115e231c50a833508921d0ca0680b3015a384c15184ad1ec618ca151c449142a28a446280eb05460acc3a180b3015a0064a0682cf066a0efc64b947f06d609e46594963839e405a3d5c4fb16350ace50a8449066a42bc02882b3054603ac00c8a29118a180c42b8ca3059e054c05a80af19f20db44a28d1910d21d1435c85930aa6258a167c335089210449fc806b00de0b3c35c8d188e870a8c07580191452231419a84490c1601bc03586b92aa5186e0f980eb0c060a8c51488af118e231419a844901be281c1c184a929aa26142568411011e02d453f4595877e0db2159c0eb089217f406f8a07045e37f431142a381d6006c00c8a29115e231c08885f91b9e318494b95050f563c1a0f9c0eb00320cd42248d0d015e1e5430540eb9452230c4578a15066a11240f98d1905460acc2ca836d01d6503478484110f520abc55793db0c023a322caca29115e56ea159c2b303e634643f887db08920a8c51488af142a50349fc95bb01450ace19a81f31a3225141138743155e180442b42a383e634641518cf901ce25143a6862885470a8c0f98d191452230c19a84490c362bdc15980710fe6039c157860a856728a450a85990b2a445415980511cea285a57bca291a32230c6358af70fe531ae62187e101ce4c1230dc2a303e63464224861a95ef166489049f7964a30145f58df51775186e19a84110bee0b2e31086230b321aea151c1f31a3228a4457844900de56ec90441f3945222bc4638a15066a11244438dcf26aa07cc6fe86b505960a8c1b58371155e0efc30d8af710ae3d8c2728e7a83e727dc0f982cb155e344c0c88c6b06da1c8c43492af0e9d344e55780eb00e20db4305859710d23492514c4491126344c5148dcf8d420442689c4491122224c2cd898b066a00646358f5f00e246b4057933e98d701ac0c8860a9453112444888930b36262c19a9355059e37f403889f7032207cc3054a15866a11241eb923106d60db408880e101ae28541658071145222442cd889294530cd422483d706da035c1b592310222038450a81f3059623144578a2895ef0cd40b18e13095a344a557c089010e02140094a29866a0f5c1b680d701c248c40888a2901120214378934094530cd4300885715ee1c9c07e816327f1285619a8449142926be4d78e22942f0cd4224836b06da2abc4c280e7142b4d9494042b3866a11241ea90d328ee0db490480df01ce1f848d68163011606cc159928093ab516c5d849cf9fca52ba4e4c679207626be5208ef693170cd422488911126327467c87f1030e50bc11393f893071d249ca497d917639ac73e8967a396004a4a3c7c11e81167e541907b20a50b8e0e786490e11020e2c195d308ca03fc140907d0c6d01fe36d8eae80871f6c39090f2802f005c730403d83920b8a019c67920890086009940e803f39341a74017988a378200ac9db138246d2009c015002e004cb108a290086402c03f8eed0c6e21544a386db233a31ac0418021003e285c7168ecd192e440c234898b217644244e44021802a005c0098043201618dc4a386db233a31ac0418eed0bfe26bcb108a290cf21b0c42a9411007a21bc4578e6500421c0c0df81cf02722722010c6792822276c4ec89c119de48f491f8dbd018210541b690ba803f005400b80130086402c31b89470db646744c1801f1dda17fc4d79621145219e43618af7282200f401088af10d2227473294af139e388c76089d513b2559c7b28cef0ade4b3c7a04021802a005c0098043201618dc4a386db233a31ac0418eed0bfe26bcb108a290cf21b0c0108ccf07aa27247b690ba80430e441ba8015002e004c021900b0c6e251c36d919d1306007c63580831dda17fc4d79621145219e43618855282200f485983170042285401990bb07c2259c09981bf215a167a4b3c0ef0322063c449459f837e) (ReplayFast.packedGroup 6 0x9aa7fdd36111861acc8f94fd587ba21c24f0c621212e14547f1947b13c13d3633b920d1fa93cce91d8bb09e4f023404784aa9d6b0c5c3c08ec90f7e167a673c67917cd1a9e353838317ad1a9e3cb86091bee3c6a21bd2b924ee281a196cbbb10be2f1218ec9db13b22704677956f260e48fa0bac31d02ea04445488a4515aa2d645b18b5d16d20cb45b38947143e288c51289c111da23d477b8b552bb2587c78d8b1311764e1c1c8863f16a62d3c3098ff31e9a073c06586c50d921c24afa90671fbe10bc25e432d821e22bcb0f9365111e2d548c88b5e863b05d4087831d01d62da4457935e863b1e3440d817502220cb41e483db07aa2d645b38b6916261a9c31f843716160c7404286010a523cdc3778630863b4ddc11084ed0ea218443df831c96170d0c97144378e422d82196c78d103605d40888f1b1e4e014c21b88d50d4e0cd4857822d088a34ac14a8afb27820cb2353d1f916ce4f5c4ed89d9138233bc3088e2b16c213b43df8eb4886f3ccc72a8b6882eb48b41ed8f1b1f0e043c35384af02220fa486592b10c76488c6738e2316163fec5388c171aee270450f817510f610dc91f4ce78c76276c4ec89c119de2504afe8ef719ce4b5443d923f0caa2bd4a8052b191321b1c7ee8be12ba22ed2916c899022248b43638b5917c203ac1ea88d51e363c9c5da95d11fb948b644c906101d60f5446a8f1b1e4e4de2911cbe10b9757445ed410f82221adc075810f115e172c549506190be2d7a7a6ce2316aa57647138b12933b3c6c02945cb8b96044435b810f115e54322e5c99d02221adc08788af11863d340758677286a41842e5939524462eac7b68b28a447044433b86b701d63d3408788c3110e2674a1a88af20c2172c44592b120722c64a338b1b23f2388ca1f861113b21e3427689410e9e1d5c32a922d10a61c84392822b027a488c2065467a70e48b2958ccb513b2388ca71938721b248b64309466a0c32ec45f38c19165e0e9c8da922d196a2e0c4ec83c927523c6ca7145cb8d8e2f8458f80cd0d8e2e841d381cf0c7e2aa452e86cd0b962ed49c394b52a5e418421584290c26271c65a88f513b257d495845cba752172c4ed5435933a044435b810f115e230c7a6867704be0f7caec88711f0e1d74a1a8fdd29aa541636393f8a9ab2ec460c8bc51816100477b863b0bb23b3c6dc821728771f0c3bf5435a6f230645e2834d13b6388a9fcc85f17b94de642f89af980a2eec4d78bf6a197217c5dd4d77977e3bdc5fd499d82221adc08788af1e450cc6208840b036612b2087cf4d02221adc0758677021e0cc44ce47ad9ac6304a198d43509821eb42608ccf286a0cc46bb8b5317422db458c91b5138e25e470f8415219622426bbd3f928cd26760878f4d02221adc0758677133a50ec66793791aee0f245b69467969e3db458a4d77a6f2044435b8ccf133a4d94b0f810f1e9a03ac33b8f27246a35dc5df8b5507ee2c6aa1fd2351aee57ca91acb23246a2e926bbd43f1aee2d8c4e48b589aef13eca1f8d77174227245d5543f935e2ca26bbc0cd039e35dc30c537982221adc667899d26ca587ca1d8f4d01d619dc5d18b5b16ea2edc590962f26f22fa44e38beb1b7225e43df8891082a36eaa1dcccf133a043c7a681110d6e03ac33b961f26ca485ca1d943f16c62d645a98b55139248d43c68d6316c150fe1ba9039138e25e457b841511221efc1fb8bbf180a30346dc8c9d17f50fde81c8cb513b23db41fb543b96422ca458d8e2313b627045938ef716461e3480a54219a5a32d4a9f54119e1222429fcc861287d4e565ac8ba117b23db458f499d979e4fcc5b8886117ae39f4aad88a9114e0af640a8e74821f0444361810f17922f1c3638bd71152556c73e8bce821f1b0c7a681110d6e03ac33b899d114a3b54454830108d2127c0108c711026587c9b28ccf272a271c65a892f11ea27649eb8c0d164e2fb45d4925f1e3a073c9d4810f006e06945b784bb1f021c24afa82bd2bed4f5e5b18b1316b62d4c9d48b54a72b2d84adf9378933b3d3408886b701d64d944ce8be717ea2da46678b2f236a32d44ec89c712f2587c5e28677165e4f14a1a8b831c3e10549ca8890a78b2fd45d88c192753176417153958f7e587c5e287e5180236e4605499d82221adc7a680eb0cee26743639638a6f3184c30880cd0e5e56245905365ac3e333c93f499dac3e2d645d08bd9176a18ec9b28011200258bc5f08b1f133a3f729b2cbd90d9a1b2c5d094b52a5e0e4c9b28be12a9a2c7c830841511221f545ef5365aa5e587c5da863b17422aa45768a5d0bb221bc1ef8b1f019a073c83082e3185e10ac4f184f72bcd3d3608886b708863d34463859b2752121424593da9bab42ec311909701bb037404240ad9912375431280ad25354d56216945aa68304445d88be7165e10b491f933fa8c6287a527c06d18ae293c20653059e963ada551cbd717922f1c1708aa2a59f02ec957c1111af14a5e8a787f6a4870ccc1df927d011606dc12b92eea46354e40f04a83aa1a14c412f80550f022554a1e8ba3062e485c5ba95d306660efc39d8b211506081456b83a2a42f0dd437551fd8c02472e301944d010a096ca9d51b78c8648f430892d50196031492151b3855e54d28d6c67d22e23d028cec495092600828a2c8bd23f943ce2fe85fb010a21442899376a1db)) (q (ReplayFast.packedGroup 6 0x54fe4488ef120251fae5af8bf7174e2d0c3f58b90a0073dc43c89003065954e642f8be6a007400c46194e6aa6b19dc95c8beca00718247b887910f26555446193db20021a94801927990be2fda801c8c327b640047b88793200645565af8b43005a2c92801d5551ee21e443c9860911864f6c800885f0d49225e8018bc6907b1aac8aa889724f220f277ccef910ae3bc49484ffb91863fec77c5525a96a2dca05fc0bf01093d1e5b58f47171148d67b68b249fbb3f7491a8bcaaa3b2e445c38db91711396672c8b68a33f13049ed4f2f87aa0db2706cb5b1c1a2d4a6efc317103a2d543c08f2e9afb22ec6ef4d0fa65a01b40c6919e8f570ccc1c48d0f035648c236fcd7d286e1b7a20cc7ab163907ae236846f083207aa7eac1cf073a3f528b8c33722e127fe4ff923aa8231fec6284c9f9126327c448445b88b650427d0c8c708a63c0c9468f5f0fc63e8236fc6df0041420695c8a0700be4a1a773ce7d1cfe3b9c01048cd915e0d64901878b11991f863f09080aa0322bc83654ed92aa269c7478eb48e1f34fc1eb878d0666279407f8465098a3b34a0e927d03f2574cab180810e1e121c319498393063f8a85ac0e121694ca64e794af0c6218dc046932883472de45b981a316d94e8600e87252a3900369d0845b19f200343aa54d58f1a2fac5c88b2520322e9c5ee8b4329a2073c9b886792c01252e4a58b9ca96b218c5ee547b915e34faa33c78d1bf1404e4479013112150d63928230a8674ac474653d5865221229e0c337067202129dac461179d4e86448889319f21d24a17536581c24d929bbcd8d0a694d961de836c9317262c3ed92b9193a00340c98c3ea617224444987f11b19036e06d80848dc31b7c370523b8f0248ea901c8b91e2a1b6c251886f24060df4983cc810c6d4b8e3c29020a443231c7b551c9a5623a0a8b8c33506724b7426e8084a2770f5c9d050118e421f4c808432b8312133426982f306553e860c883d110e63e82840c7210fb63274447819300e20b5c986911aa0933fb4390811126c215bc7aa85bf021e2a1c3db4fed8e421eeca788a8726c2043c7aa47e18fc2223c63c859700853f568e493a89cdf1e5c1df94011dd20e8a6c8c78b1ae91b8637080208b3b1adc2ce85f5011e16e4669ca470f7129ceac789da93c30f1c89d4879a49e12f2074c5f71cba2f145cd872d10d658745a680e90f7e41243e98fe30fbe307c60c8f93084628ec3c084ed143e25cc4d388790c464b945fa88d50bb23f54597864920a521e606080e324420d42074d61d0e420d1c3a7851501d2307c40686a1209653b47aa40e98e421d44102961d169a17dc5cd80e9165e3f545d883a5184219dc31180e301b22782074cb9b08461c843a882052c3a2d342fb83ab069e30844b98677143e188c43e80e900d636444f041a9919e234c60c92c1176103a639087510e9e0d1c11881a901d22036390874f0ea253c4543880b94c616fc3db4343868e30041a183af0bf24ed437386d72092307a36bc347075e17e49da86e7072250cc36b46e7855e1c843a7848714c62baa36bcbb1085a1efc3e98fe3183230ec51288f514e611a434acf39030a171a1a1c347180238142fb90e119460d0c7378084875f1c848708ca320520d0c286808485cf21c4437879111a9075e405880d004103a63df801d003219dc0898c1305ce01bc03582250a3203a460087c1183254942f681d70dae1c5a173c61d0f7e304c33b83af18021f0460c952505ce435a1d7c61d0c9e1efc0898c130de6161c00c86770c122c3453e851513c21aec0b58cd30d2a1b5c3e49525183106a643c85870cee21dc5fa95930d1e1efc0898bf50c3a03046098729035242040c1818f01c619cc7f68b2f06a234c44c7816d183a215c87181f517061d4481b8c01225e2ec43e0938d183106a660987bf022618741a38391035219bc37380e3165e0ebc4388c1c8dcf1efc08980190c3a278460087c118321b9ca9241a998261efc08980190c3a060c86789e118021f0460c952521ae06c40d481b5225e04e42a08636a1031efc08981e9003218740608b0d14fa278460087c10f9a306447f952512ba4f548408b9b02ba171a840c35112de25fc174813d0dce19ba7f6cb9b236624f2033c3a500cd3df611d824317060f2c07f838b10aa42042948c2c9ac30ccc1e5902308ca35840414eed918a400275ec8c5111d384e8b8887a99bb1cb440e8f7d169a169c3ba8ec883e702340f94c49a56218ca371c335082112b61a68bc4890f2144198c7b70b7e1eea119c331066a023c1568e130816125c1808971090e0dc41b682330913214430085ff05b31edc3de858f0add08ce047833521c2215c31a823305b21c9c75e806f0ade3fb2243c3351c2602bca0685f71f5243847764331866a0cc41b5836d130a102c20881b309120082198c487066a0efc1988985055e0dc495888570e4e0214a4880af081a12b401081bb0c6512b60468cdd09590cc62058411066206cc4b880210dda204c319863710a216ec3de4489815e060ca0681630bee1b8ca3f930a890f0cd4489843d07a226141b6840b091210442428487004202bc0c1940d12e2058c2fb8c490c694b1e0168bc8a563180c3008084a4ef349c93f5233885a4b1a916c3c11a15488e428920da4ea0d8c54251f3892e48ca8c8c0e30326188a84bc3170eea) (ReplayFast.packedGroup 6 0x4dec5854ce7965a2fcc81c8bd4987f270445c8f2492e32e7c5d190391631196e3ae87692b8640bc3e88bb8820f124c2fb85ff020e1bb4454824d115e22dc45c8f2d08a34dec4ed8a1f27ae4f0c1b4cc17175e2cb45f993a91785041e1b484930bee17fc3018601256214bc32d88a9115a22bc45b88b926f60a1431b810712e2561c2e384512982287c4e08b0b90c65652228cbaf165a2e045b38bf317aa11445cc4a13973e2c645a9910f174121665b18b3116262d6cadb8b54907b2f445cf8b3b163a2ecc6d695b68cb70da424992b110aa214437780212b3a196c453886b10de3f4414383e08cb71b6c2fb84930bfe1bbc36188af113a4dec244883d16c22f3c32d8ba316422dd42168e6c907b305c5968b6717e60fdc5ea465b964e3db45d44489a5624dac24443698c0618041b486ef0dda18aca4e4369892617dc2ff885510a222a445688af116e22e43fd937b0cb60e3c1c38a5701e60e4443483c92c620da441e871f902620540104369982e2ebc5968b6717e62f54a0a8bc30c7e03341b4465b915222dc2fb84930bfe22e414288af26f622b4958885504a2196c40985c30e3e0e24079883d182e2ebc5968b6717e62f545a58bc30c7e0e9cadb483d96c221645cf8bc923f220f242cd27f175220f642c8dbc8e3f0dfc31b465b8c0214bc72981050c6d125608095e52a7d124e2cf8275117617dc2ff92b110aa21441ad84950dde1bb44358ebb00421d741c883db1cd6124c4538fd1040a196c5e78b2700662d8232dcb1f17ba2f1c5da8b5916e6196c59e449584ea22ec45484950926008473e8b7b117622a424a8493004239f4a67459f9176180c958943723261b6c9a89301260d0d6e45d835b2b5a39d21adc8bb1152467473e8bec84eb22ec652400d864209d43f88cf90fde0d6c0218bed0982010c3ae885110aa4ac42fb800d04ea1efc3f88cf90fde0d6c2cf85ff050a217c357cce717ad167e2fb85ff17da0d74593859f17c22eac5e88c192bd62d8a2cfc85510a236942ec8829140623b481d82e310790d6e26088c51b1a224c0c582c18e3e1c6213ac85110aa4ac42fb800d0c0209d44628ebd11221abc6c682d722350036051822710d2003213ac5f70bfe1804428875d008609741ad888f10de19dc6cc83910eaa081413a83c505822f3c593904516c10b065908bc9176e2d6c59f9201058109d63ae84c104ea2fbc5908ba317922edc5ad8b3f24fe033469c85338c26331c4ac4275898247e41ae8b2704ea2eac5cf8b5317422ec436383f686b717dc2ff88510eba010c12e88c717da47e41ae8b27175209d613a835a86bb57cc5d9435b89822f845e88c1916c60d74af542759b4a2d142ec8317247627f44aa89a70b3d010e12e84c10e421f6c1ad811104ea1f8445788c7118a14cc28592b10c02180c02193f70bbe2a1c24387b70ade2064036858d01160c040b185c72b4d010e30092b10fb6010c57580931b323bc47aa45338fb61c84567804323021ed2285c6310c6a06e47d986f10b7a1ed213ac35b04ea1c84260898b115e21a48ff80a32562328c75386310c6a0ce48af435b8fb613042fb8867194622bc1ad91211cee3e4c0758c3e86b71c842869185016e299c19e81ff020e1eec3db808b142509d63ed825d06b2118413a850b0bee21c4651835b03ea02c4823904b1019142e39087db0e9e118479e93f701d643c213ac7210fb61d3c230850d0a16137479e80eb1fd909761c1878d06b2206c12e87230a6e014c29982750fb611843a7850b09ba3fb229bc601003a006c78d8529079218c431a81b91e6d14ce1c18bcf07061e341ac881b2442044412e872300a609d47fd4369839e17649d48c2f13b6277449485370a66048a142cba7164a2f746028bcd17d62eec77c8679187109d63c68afb07aa4cca12ec25d050a1e341c1872108c209d4a518f1b16163cf212ec36904b91f4639287d086d356f47df425dab7a0a141c1878d2006304c457886d04ea3214392825d2b060da2581c0c12b450a4e36381cf25d90a16910878d050a206c26083c91e36014c1498b0305e643444b68084987329049d442858f1a206c910899d1ee230e41c1811106b20a1479e8ffa850b267461c838309820444910878d10360d6478d90e70e421f6c230874f050a53c4288929d2651439e1c181111ff526763c6881b15f60f544ce4c398f1a206c1c192211b5a0d6461c820527693dc61c192210f1a206c1ac8f710e422f3c1c1811101d63fea801d61f115e1a9a7fdc4c11752566c5f68b2717be2d8431f8679236a3db465a86c713b2304c38488af2c3e40727b8c3830f1a2c2c0428221190a587c78d88af1bee0f247df4f2d93823c965e78bed164e2f7c8da8b609df32c945ee8beb236a2d7a61ccb9f16ae2e2420b938f1871230e5c58b89162e46d45a8483d97462ec43638f2d1741131e26084c710dd13068cf84c111863292260d19f118634ec461919f200213048018f710f221e4caaa8ffb1df22f345928ba7172253745af8c0b1a6239dc4c7918521ce040c082883d17d53be67fd88c3233e400426090031ee21e44aaa8f250bee21bc73b918506f63be2aadcb170c922e32aa9c85f1699553649481209ff7230c8cf90010982400c7b887910f2655544648ffb27c22f5a557caaf162145565fb9155177503ee01080fb091e3fd2801c4c12005)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0415f88030ab90056427800d020e17dc95881e90bfe214400a8b5316c62c4c5ac8b5b16ae2d545b489d50bb218fc33c8615275209744ed89dd29da2cc200ac84f001a041c2fb85ff094e0d7400a893390be0a1200acbd717ce2cbc35780152789185633c86c7287d129e00681070bee17fc5d18b2117922f645db80cd24fe225c5f984a7167e00b47ee8043001a2fb2253c4a7001a17fc2fb884f020e2e8c5e48bd917ea2c84066927f112e2fcc5f78bb700a64ac442a885104ba4fc439787730c2a270c4308c5f16ea1cdc1e48251040a28d410144a7801a17fc2fb884f020e2e8c5e48bd917ea2c84066927f112e2fcc5f78bb7256221544288613187e270c62f84a710c209745ba8fdd0e5e2fb412887730e6e0abc62744a78bee00345e4927f164203342ff8ba317b2225c5f984a700862fb244bcfcf257d213e00681070bee4ac40f485ff0c022144260937b109e275444b8ba316422f245ec8bf31b7a033493f914e912f07a426089d526f647e44998b9f163a2f5c44b8e4317a924ce0f484c113aa4dec8778933175e2cb4acf8f6c926707a426089d512661b1c5d092f3163d24ce260835d23f207a44ea937b272a293c4b882a9236a424c308950919ee36f43c287d1190a2a242778a191446179c10288e1127223b461089330caa1c0c0e38148949f13049bd89bd138224e450f86532982347c2aa87bf15d655e24ead37b15aa2a445228b5316262d645ad8b5716aa2da45b3863f0d8e38344ed89d9138233bc8db842f10fd213e083884f23164f6a427c00f001a041c2fb884e894f2c845db8b3f258e2fa2154d1f92072184420c8b22801b00348ba8a4e849f104c9a3840a801b041c2fb85ff0c06180495889d50c561b7436c800d06b221c41278cbb0ccd093e1e48a4e801b275436c86dd004218ac9588855001a093c6fd8a4e801b275436c86dd0c56041c2fb86030c024ac40068785119e1a94518949d2992129a006c9d50db21b74083879d001a041c010862b0bee17fc301860125622154428879d0cce31741548cbb87c25324a4e4c5d8bfe180c958848910ba171c9a38f388553199c1548cbb040631749e58f449977528c1c5939298bb315c7d1911a949f041c9ed49d5820e06049ed45b9851e4eac2dc8ec28e2b0a3c0d6932c84b3263c87f4181820e014c2fb85ff256221544288181119e231438a83c904a256f451a82031e462a4c10281df019a27545e195490c86330c12c49d595263c8c0ef80cd2682516c8659355074e190c1ab8977198e185491e84fb17b51c562ff81070bee58c433389d516322ca45898b25165e2cb4588842d0ffa0c5c78887bf0e2a2c9a4eac5ff020e17dc33389d52811284e21d868518ba249a38ac5ff0c061804958885510a21c524ead6310bfe4ac42fb86030c0221544288a9313aa2f445cf8bd7179a2cec3fe924d0f7e1c545e749d593aa17fc9588a932c62180c300885510a20cb434189f517c22f9c59e87fd249a1efc5ef8715855e2bac3db8487159e15bc40c8301149e18da196c0cd1b7a287c4e086130c860cb2333c5e728123c8c24981df0cce530450f897315261afe2168dba8bcf178458c8e57162517862f083ab074e2cda2f0cb5307622cc20efcb2510be2cba0c0c60110de0f240b48cbb0c6e04140c0828f0982041c2fb886f079221ac30081690c6e041465d8181051e1e1435285ff256221440ef806b04724c3c253c85f0fd5077e0ef924b0e3a17ac35f428fa65a343c0ef418190de0e44435875d020e17dc2ff860110aa214425387150e3217242f385b30bc216e40c08ce503be1e7428b8893081a5024249828f1e46199e341953913e9129e437839110d6041c2fb85ff0c0221544288d99094e077c38e85e70b261e7400686be894f19dc3ae86b1031a061c0c9871d275610342e485e70b661e741478493973e2c645ce864314250a3ea0494c114423a3c14787b50f7e454c2538eab1d921ff45a6428fa81258243aa8205172630845b041698a5e16d404695c4820f17dc86385ff0c06180495888510926041c0b4828f0db601fc45286671e7a4c62333c6db26564224a038666851f214495886030bfe17dc8638493020e05a414793190dda229479ec5c319753cdea2c911d2bc133a6872900f162132ee31b837d10dd30fe5d18b21171a105c0668cbb1b752c2eaf28100851f07942fb84930bfe130414288512562180c863810702d20a3c9d88e7d27b10a3e2fb84930bfe0794260828510a24ac430190c7020e05a4234953f0f7e2c2c674828f157f31ac55f925f169d0a3e142828f18d52c2e42892b10c0617fc2fb90c70926041c0b49218851f49fc5858863051d2c2e5c58b8d171e2e1c33c8db883cb214495886030bfe17dc8638493020e05a40f28671263228c23f5cbcd0fd62eea518c86b243621ba338c6ed23e107962ff85f726f621449588603218e124c083816903ca126c7738f2d08a3276c50f94c106d107962fb85ff050a4dec9588b0b08a2276c50f8e7d06d24ec4a604169915e22dc45c889f26f605a44ed8a1f06d2530422882af14621eda0b4c8b9116e0a1445786b726f6227c23489c1187e2c2c24d84a308be05a40f281951bba339ca608a2511ea3cdc3388b889e6f49fc3098611019a13b420c9577164537769bd8b5916ae4f5c5b38ddd1cdb38cc91f4b0b9382) (ReplayFast.packedGroup 6 0x2fec6bb84fb13823b3c50f8205247e36f420a8def16c537ce07f83cb00aa37ccae992409b6f30146db8dbe9bf74c44038470d80aa17dc3868d3e9b6f37ec80083cb015a17dc07f9031185a36dc7c985c10a5e339475d8f3b238a01544f24e0d81ca50926fdc0ad1b9b03fc8c24db78bee33548184d99a25e36626dac1131bb229aa6cccdd914d61ed2285c6bd0b1a166c3da94a70a15357e1ca87652069311e05d88b917c219f45f7471387361c4a0b7c6550ca605bc26b8c469aa30cec1e580ff1d9a49f424d94c91ade0b9a62ec5f701fe0f2c19d8c2d18ba41f44384d2b9a3e112c6228dfd111d347e44986b51ebd31761c48139026e558c07181e28e2708544b6470d87ae4a1438687131c9d313e6af834e94ef19dc851496d9b9a36f2056cce502da3054602886316fa4e1c0568c4f14ee1efc5b1943d1a4634ec1df878b115e22e46f9936f1f2e51fc300896d2972126c737496d930a528c3db889f25dd02b60b68c15180a218c5be85f712da22e436d8f49200234ec056496d980a17dc0b68c1510c62df49c38b4701762f845f78c5d10d640048368d3b194a02b45fd8b6317561bb437782150042128473f8cbb182e02d4ab68b951ca63fbc4b689752536317c661c4ed13a532ee33e8a9e98bb2fbc60285f702da30544318b7d270e2d1c05d8be1115e22ec60b8bab0cfa31743c58bfb153e2d8ca3f8c0c953f10b46de8d51153d31765f780bb17c205b460a88af182e19f445d8bab180a17dc4318b7d270e2d1c691887116c60e441e5842d1b7a585450f8a25018225cc47a8625153e144c8cc4a7782da30545e88c4f18ba22bc45d88b9182e29dc5d58bef085a36f49798a1f165225cc0b68c15180a218caec8b7d168e32ac54f8bfa98bb02ec5f0816d182a3014431886b10de587c5be878b07222d1c8008bfb165208540198bef24063b9c9b74c4f81762f840b68c15189e21acb0f875d0f16330c5a34c4f82da30545e888af117622e468f8c1717562fbc50f8973189e2d1c62e92f3085a2ca454f8bfb19563b8262ec16d182a2d8c65d80bb17c205b460a8f8918b9313e298816d189e3052661cbfb17a2272460c8d2b1a3e287c3d88cc29a5705b460a8c0510c621bc5be83bf07962d8c6da8b289a3f05b460a88af1172305c53b887a99872fec71b8cc319cb272460c4cc396c605b460a8c5d19770efc7704c5d98ba2d1c5fd8b6317a2322c5f7867919622efca1e887110de1d744578c05182e218c43d8b7d143e37cc19987b10e6a0814a5c836f1a56126c7744cb18cf213ec3bd8db698bb2fec5b18bd107aa3c6c6458bbf17de19e431d8db91809293e1c18a4e989f2efc3cb887107923b8261fc863180930ae05d93da956703948f24a4f90d621c41ed88d4947b2c841cb8b7493ab1b0c94548cd87aa30aa427c0bb26610d9e0c782d706ce1172423ccfb0221205e24f80208fe34d7c6fe87f123e902d619d849b1daa229c2e29587102e4cdc17d8adf0826113405a81628cb713046064615918a373a291cbbd24762d120ccc2fd04b50056083800d002a46549ed4015802a218c0cc435d8f0a33820ccc199020e0034084835d16da2dbc5a78b7d19922ccc5ba85f716e217fc5b98b810d063254467875d0f0a21bc55984fb042a475c90a4107801a4ac442a83cb020e35cc02a435d89822fbc7768b7c833300340cc852300aa041c5ba8b330c2a0d749ed461596da2d3c1d285ff16e617dc5b88b810d06432423493db11723c52291d2b110aa333c1ef8d7316ea22e4756419990c6005600692b110aa00541ef8beb191635cc9ed401597d600540cc835d86b21304466879c8333003402a81072b9d00565f5801516be2d0c0068055020e2de40068055020e06646028861072a17dc2ff8bcd174e30244fa8c0b21921b6c45c82bf88d222a20ccc5f7192a1d743c28bcd174e2eec6048bf716f210b427d82151961043636d88a4820f17dc30183cb290502ae61e9471143d00560068ff911a62faa006c00d002a2fac0068015020e53f200ac1070bee06645eb92b10c0217fc427861517ce2cbc8da8cb513b22f1460c85d90d5e47e400a87010e121b14364835d1816072c5eb91b5138626a474789c7178a30642ec8b0d159229f40f4865b230e20a415f830d169a129c6008401202e41447458dc50a7a2e6c29188d9021a1ddc055430d861a211c829435d820e066459785ff0bee1abc8fc8bd725621804427861517ce46d465a89d9178a30642ec870903961c0436486c51382287c5868ac914fa302c6d28801186a242c1ae8c01008655fc768843312010d766e28db8833317dc790819906b91f464638f0317bd0d762ff93f883334ac430085ff0bee041c4278615001a21443e886c70cf247e40f4819913aa2a245668a3d16522c4471185d913b627644ee89c112823a3ca8486112126194c27784f7001623644d9835d11fd27563638679236a32d44ec8e231393217c60241998cf21b1c0cc91f916362ce48da83ab196a2764380885f208a40641028c8483330aa44e38cb512f227648138e2303322c6c6d88b388fa317dc30092b1094e1b1c33c93788c2b47e40f48ad5152229145b18b1316b22d5c5aa8b690bb219e4363903b1392276c4ec89dd16ba27044a08e8f0c22184c32984ef09ee032c062800b11b226cc47f835d1662129e3c687d086bb)) (q (ReplayFast.packedGroup 6 0x3dc21bdc2cf01da1f6c0aa833914ce04ec7f1816b0fa61efc4be878b0eba4dec0c5909b297a260c51288f50dd60dec6bb883d0c763eaa167c0ed0fb6055419c8a6702763f8c0b587d30f7e1c84167874912fa25c482384d50f161d749bd837b1aee426c41e8d8710b21a5481e8b9e9b0f2ab45ad8a6115e22fac5ba8b3f17462f246c38395085a384486487ff1002313c0638475040e30da41ecd770eba20f45568b5b14c22bc45f58b75167e2e8c5e48d8710f60e542168e1121921ffc4008a1f189e031c23a89c1040e0844279483d9aee1e2c3ae883d10b125c68fe885690b31e2c5af8ba7203209f47869152907b375c34acddf14423a3c431869486f74dec90c85e7050a1b041bd8c1716962fcc5e18baf2b6e2cb2360d1f924fe2f221bdc2850bce4dec41e80bd06f636fa05ecb5b16422e8c06680bc86f7179ca7185d906f62e845a983fd9e8235344b8437b90b209f49798a211d1e3f12167c0ed067204ec39082cf06f60ff43a985070d81377e13e8f4116b11b068e5885687fb1f7c7f187d30e9a08c41fe88130a56320c7c7854a87fb006400e944d00264ec46ef437b8e420b3c42b87d3027603b4438886b11760f846bb87db02aa0ce4533937b0f7e58c41bd801d190a005410286c116b22f945b98ba107fa09f2360c6c118d5375e4318b6c8d83426c7a08a1f144225cc7478695013e1b0234acb3320122dba1bdd53309be40a2167c13b01da299c39088550682411c81484db0a0e0b3c19fcfe70c610b3e0aa87dd0e42023c40a8dd72a6640a4a9b84dd2451045673a95e9002503b613a8a67067204ec0aa8fe30fba1f6c3e9833f020e4ac4655878b01da126c34a40ed8c0603b4028885526f61adc3df845f059e023452b882d09ce4e5c2a987fb09da0dec7cd94bd1306287c51289c111ea3faca6c86110c2e04545898b291622514458c4f9b97e62ebc0e78b2c86f7179c9bd837b182e2d9c6048b4b175e2e6418b876b082e3f221bdc5e7297a260c50f8a21144a270474788f51fd65364a4b86110c7e2ca4588945916310cfe77382750fb6055419c8a670d6e04ec7f187211d1a215c871845f067e02141bd90290f1621a46f980ed059e022c25181051fe90dee3a384db10e20dec31a4de1943e25547074ddf829e171a6eacded1c022e726c3cbef16b62cfc9268ba29a1f2d6464d8b8a94cf299c3c585f71cb9299e0aa8fe30fba1c8456b85f71f26461428680b714ce00fc0ff929d20ba1ef24c1d4bd11011b066ef8b308b6f038c09943399172390c19c84cd9cfe128c6f043399f2237d445c8fe30fa6166483686db1a1d04ee26686c11f3604ea0d1c6ad1ba904ee3608333133a1b0419b8339010a21547f1813b01ce1434312413b8346533402a813a8317361c5cf413b87ae3f8c07088710276062c4c141a38fb6055436083370672021419a8333099a1f743e987bf00a225f42db8fdb14123f747f681a31fc231827f6c5070aa53f867ed8fed21360c5c7f0916a9fdb3fb459a4ffb88d64dca7eecfdb14124dec3c581a318c23f746c34fed96962cfc59e846b26e62c427eecfdb14121e2c93f886329a93f6e7cf8b19166e0e845b64a09982e2fbc5ca8b29175652549b98be0907b2f3441e8bc88d8313343ee87212c0a215c50486c124ea3f6c9588721044e581c3f493cb04b53f6e40a88130f4e004c24f840a9f2322e4721849f093a3782360ca090e42581426686c1283a21a41e887dd02aa1c8442b859909ce3e447d188a7114a1ef40dd936a8d831c8442b86c11f4617dc9d04faba12a2e1a7d1d2b110ad3e463908857102a1e9c12d92b11ebf089c1014e43917222a445388150dc11b062668f491ebe0f441c887212c0a390c50484cd02aa1f743ed87d30b6e3e4423480510f7e57342a98ad709da4dec3608f970c2e18440608371082a426c43e8a2511ea1bac31f8b17162a2c645948e1716213e5e5ea8bc717122c745cf937317911b069bd89c1143e1b0443d8ffe9f231f4c3ee84cd14123d7c1e885b70e425814721805110ae3e444358fe5113a1bbc2444f918e4258147218a09099a215c45688150f4e573412d8f7184064ac27afc72110ae49cc95845b78be616dca03824c9e7b3e447d480849c870f5ca0e887094130efca0e8d2293d31dac7648eab20e22ec2369c76b1d91181e2fb886b0e8e3e4a266d429099915ae59086c7163d1336add941d1dbd09060d48b2e840327d45e6415789a6390c26641558fbe02ec0ab8155048215ac30382008ad7090439094030ad519beb068bf48c0f1c842fc86071f2219ba120c0bb1fc60904a4c92ae8483090496746bbaab62e1a34cce09099e0212120c7df269e090478090f684831f7c0ab8607269e17e47f1808f213a14bc2fc8a090482438ca37466f9f5602120aac0bb0d7605542ff90e31fb5181e2fc856d0a1a39ca0aac7df0d32055404286d313d105563ef86990c0e3f8c0aa866e8d773cf43ef87dd0d76458c0884f3d9e7a17e40884f3d8fbe1a64337c6d30cdd3b0e0748b6882af140c0888fe302ae1f7c2fc934f0ce615b472bd0471945393e429838b03fa49f2721c2f3277135de6bb8c0510c633945be88af200135de6028d7710c6441c5be4d779aee3b826dbcf39256135de67283cb191633948ca8bab0eba36dc0888be117a2305c34180ad177e2fbc31d8df32b7a) (ReplayFast.packedGroup 6 0x4d2228ec33b23e5145e1998ecc82cf4acc42740df8bf6059a042c0df0109054e0a98084829b0534042415982b20212081c1030109035606a808481b3036404240d781ae02120afc15f010902de05b8084816702cc04241678bfa0212057c0af010902e605c8084814b0294042401b8036059a0b1c01b02c5006600c816687fb00640b1434396862c945dd8c051a722e9a040c33301de0d0c37786ed0102145a1a1c33301de0d0c1fe85178712382428e8ea6894b0ec47e0445f876256da1fec4a301010d0e07783430206510475343c3963a2c7c91f8b2c87532cf43418b3a868703bc319424fa29e48fa077c85110aa17dc30192b10c02093c1c58389063e0944a51849109364c642ab80ef20d24fbc9398d6d00aa0d0c64595d286870ff49b18c711f7103be9588855049e0e2c0fc838926320f0c22f84a30c06126c24884690bee0ea4077834303c604d425243438c061804a5192b10bee21448a28d6f068512965e78bed164e2e4c5b091091751117e7f184868787215412783890c060e2c958831f0aae4c6430094a30bee214403683c306d60ea46b683fd990a145c9b18755107619c21e1c855049e0e2c958831f0aae0e2498c849b0922180c30094a30bee21440c7836f08be31c41d48d6d06874d8c642424f82da4ac42fb80ff01460ea4316862b020a03cc300860310aa21445958bd316ca093c0668b9707861934322906f175a0e9c20b835112de25fc1a18469070a4c641f685e3052e080c11080510aa21d2c2a64343915a0d0c60743c3819a02ec5f183c3175a23bc2488c1b099e465c1d58b48849f02ec1ba849b1586093a1e1c3a7019a02ec5f18417240e0d4460d8977198e24b48da8613023a2fc433b81bf11661c621d4cf89020d0dee79384ab060212221a2c6370c6a1bbc376848886872054409940e8673089c958428b8cf20a2a160c6ad1dd6062416042cf918239fc36f41a581c61ab46b3417597ce2e0c5eb8bb10d060e4c4b640bd81f200043c6813b02aa3f8c0b587db0fa6206c16781752b7a02f20cac195165d05d69bd8a79182e2b145848b6717ca2f545f98b2d0c7e46d44e38cb5125e23d44ec940912fa2ebc7cd8369074e3c747b68709270e069436285d71702419caff40bd8fb6055407c82cf26f600043c6881b02761f4c3df93db12fa2afc19c80bd06862d640ba8f41249e151a1a1cabf017a0d141a18fd6868b0ff45d04343a5e63b8a19cc0f91ddd0b3e000878d1e92587207cc0010f1a04ec0aa8fe30fba1f4c39080f90bee206c73b95bd0a1a46141678a4f0d5a3baca9192ff0dba39ea167cad723f600fa0ecc3431d8503e63c68093a1e63972000cfe30126000435680f90bee427207cc7d31fc6000c049800102761f7c2fb81a301f2006435685f71dd6545c73d83a9031216d438b40f980060cf43908fe30126000435680f922421b7436c874d230a4dac1bf8202800307643e987db1fc6000404988d50c0d07667f1800301260f1407cc5f71f261d1c43840938fb60004a0480e9027641840748003027605543ed87bf0e42024c655878b01f2217c5ee8b4304022c943fb80cd0756287c4e089730c2e3be427691750ea62e9c102923281f30004791409380023c8c3e9963100aa03a400187db02aa00047f187bf012603e442f81d883b735dc59441d9964a076c4f240f98f7e1f4c3ed8fe302aa000400180e900aa58c4049813b0e4203340ec929701f10766b18864322ea2efc5dd8b3923ee2e7207ccb3d0756041c7468d0e81274dec43d8a1f1442270474780f902120334360923d01262f8207cd37b10f6288c47680f90329024e5ee809317b1065658d8b210ad640fa07cd00111aa07644f240e980061f6c0aa800102763f8c0b587d30f7e2da407480f917ae2f9c60f8683178a2da460c887b143e288c4e088ed032a2fd471191b5020e1b0c8188b2e832b307c43d8a2511ea28847478c1918162d343b58b0d15921bcc8ba8bb113d210b492683a5062e43242d38801065a0f0c25e40f996d203a47f180f90e8e041c7c940f990e22da43ed8c1f0dae3b0a074c15517ce1f6c60f87bf0f1603e47c486d701d103e66558b2f183e2f5c34180ed176221ec216933e81db0f147c44093a20a2ed2001d3db000304ec0aa87dd0fb61f4c3df87210672299c9bd80ed059e0dec438886b072222ec84f83e1213635dca5e8983189e289410288f5094a000c000876b2b5d000e3a98c8501263b72000c0ed059e0dec43588bb0fa604ec43883e11aee0ce43ed909f213652f43df815514ce4dec4c1839103161bac3908c4f040a1d4c51188ed143224e44bf8a211d1e528406380c108be1adc7f187dd0a0e0654047808b102a15bc24487bd10ae0aac17c803f068a22b42a080f90d8604cc0df870300060002252cb7916862e9c54b8b9080071feca5e87bf02aa260c51288f50c763eac2838a2311da28644bf94a1018200947f1816b0fba1c84047808b05be15bc24487bd10ae0a5c15582f9007e0d14456854101f245e4361813329ee517c0df819f0e0a208c25e8a9d166e08447ef4001a97a313c10287bf294203040128d7702d63c3cad5915b1056175c2e886f5057624044748907126a25940ca82df215653dca2f819f029630d4329800100062a020cac25b1cea1a5445684a5239e06b40ca469590261e9c0098acb10aa))) (q (q (ReplayFast.packedGroup 6 0x14ce32185332581191e86183bf11ca2e5446d8b85170e01ec0178a1f12aa49245cd88b90c8e519c58b83a3166a081496042c1a186236c5c2807b171200bc5c88b511a722e646de8a1f12e61afc58b82c120012396017878511ca32545c648e5805e1e148618b9111ca35cc81048e5970e01ec5c4863b0de604445c584c1173200bc3c290c311b62e145a88897019a441c58b407b9722430c03d82752ae91d063c58d52858322e4aba407b80f60b0445c939a86ff133472142c180f600bc861886b20da40044378d3b27ca2e4c3908e770a2a14343a59185058201c43ab837f054a510c101407b970a430c0178dd300f61e14691407ba18600bc03d85f90d77504c427407b972a2e3403d87411732343c02a8b87166a2e445c5867d2b662c5c35d845e8e83430c0178a8124922e6c45790210e8223926e9cd0f170a01ec02a90c3166a00bc5a883a5105a2e5418b85f7273602ec5c58dd3173222bc80090df1cee14343ab4dd3970a2e34a5e8cad144a23d46e984bd1bbf06fc4f2482d805e1e145c88ce12ae91d5e081918480f7430c687802f1956144c3c580511a46154c2a785b500f617ce289882d0be6354c3ab806f286935ce45b95749a1f2e4485495bd005d322e99995a324e62e3e3918084805f2e3c9cd80bb171600bc86183c9270e322c5c38b8d0daa2e549f988bb115e2e146b98b99162e19f4668c9471c664ea236ac8b7002100be9cd86d5171a00bc45c8c598db6336c72d8e7a8dab2cd49cd80bb17162e3c46d8b850daa130445b8b990cfa31648008d3f16d61c4c5a84c59a73602ec5c586d509822e6433e802f26fe2e1c46d8b850de62cd458b86bb0762073c02385f718b21b0c38189db1252048409180f3018246143124c599aae322469080f32a9a287a36ac8db170a2e4459a939b18b21b548544c5997224e6c5c98ee721512a5e68f8e392571236e6ef939a8d9713b473b44a5879258420a4ccc91d66003c3c98abf192a3162018c8c5098d00be5c895751bbe04445c58b89005e2e643418a9717222e3c5c28031094a21bc45b8b9520ea55843af8a211d1e347459a95ab029242a2018c02f152e2e3c5c88031094b2e140888b5126fe3342018c3bf215100be5c98b8f005e25f45a88b8902222e2c5c88e09171a19e42608b950ebe22bc5268add15322e14a9f8d0f0f7e310c58b88c302d618fc06683a7039e3db44e088db0d921b2c70884fd20cd00be5c4811117162e445c78a971c122e3433c84c1172a1d7c4578a4d15ba2a647d088731a7e2e1459a8b17039e0ec418b863f1c221ec44e089551fe6184c30880cb018a13d4018802f094a1f1411e91d89c2326444ed84bb2bc61c0a704cb93142642a254bc11117162e245c78b91170e2a5c5ca8e091c362e644578e11162e387433b8679111e2e345c98a1323da285c5a84e1d962e22bc5c484fb1b7218443df89c7196a22445c9897913b2105470e8b8d275225f45c24e1d94264a1c7a34e1b97122e3c83a86832a39384654b91951ace1e747a48df3218538265c3863b0c862e3458b8f49117247aa54bcb8717122e3c6ef8a970c862c5c2608b99116e3384437879307220f5c59a8b51297a387254bc11117162e242608b990d0622dc5c384fb172236e430887bf137a2e4c49c8d5710121b0c45386530aaa0fec54b4ddf92fa2e4a6dfd4f1247135ce6b38b912aea1e4c1ef88b710d9359e6b3939b115e333a6b3cd73171a359c5c58b990cfa377c50f8dbe9bbf359c5c58d73171a2e6433e8b95170a2e443d889c11c0a2e3c83a8cd116a257647638b8709da3bdc3be8b889b7f530443d8d212ac208b43df87211b0f1e343a84d73972255d41ef8c8a9acf2e4405d95749a732e44aba88af2c5e1f845c94d0f972255d44579001215133465c88b95173202ac59a8cd1270e42a2668cb910e5a2e6483a8b95187a287c3d88ec709da288c4768a211d1e55d43af8b871d462e246688b8d19160f248544cd197322e2c3798ded0cfa1fec5c993a9162e17dc89090b71f261af4060806f0b36163492a87b51e0e2dac42986ed0dde440a642c6db0c611b2e36586c521622e6a571c63b0ee613ec3e28315137e27ec6f54ac38ee61f1410990728dcb4ac4232903104a6406a36acb8f172a1d7c12f83170daa2b8c5a88ac3173241d43728f1113fa10543d88d1102da08146f78b9695c72e545c791a520ea2e64561c8af23a11b565ca91d102932e4c3fd825f01762e2c2578b8f117222bc5c68b99128e287c05587b116a23444a3f83bf040a21446f786d52801001e6d789310ca6135c003407ba1ea2e4a003c6550ca6001c0a4807b0ab92a5e37686ef25b52a067e9822701bd1b3636692a894cf0f1c70d4353818e0d4a509c8b3099a39fc37088a88be317c42da86d91cf527a645788a69307037c42b497195c6184a466cbf30bb2305a442d01917d50c36321830c82df00940b7485990ee2212425cabf19a102d605d80b4907b032c509403f817600fa41dc4af10951ebe3d78b90868758c41a147f78176530a3a6d44328d11d1e2fc8e728e33182493b46df874a432236bc39320bd1ade0da9550867f180419f41a381be068a253c01d094d1a561d392328c5b1804798462b867a35ca303c159298d180e3af93e88bfb4ac4a3745a7866e3d7a2b5c3371199155e19993648a8f4ac476d45418176) (ReplayFast.packedGroup 6 0x4bfc5c448aba7ea21aa2fed30304c217f244dc86f10d622ac44d83c90f3922ae2fb916891370dfca91825106fe39da128c25110d6508c43747178bee18c431a86dd0e2b4bfc89685190c4909462fb90ad06fe014c12886310c6a1b6436e870b19aa008477592ff077e348c3ce859184a64f1c179828d0452087c0388509020509460958edf0bee0dfc02988690b22335431092e50302147c3ce833328ee55141298251270116462fb837f22ce136c354859127821c3c36c92a710ad1c3e2fb90ad20ca322464c871686ff0a3c1bf8e0500aa160c09593db0e1e4cc2372d54717bd150e9588fa701ad12b660f8c0108022f9c1c6c68313710dfe147858307ae04ac3ce93db0c561b92147c28f06fe2314951437f82561c54379801506fe4f6c28f90310db249921bfc12b281200bc147812b0a8645dc38a8a9307be333c379801525263ab428f80ff185a40c41bf8acf0d861b641408d1b254e00841c68cd508d2320417c8e5f0f7a55a47088a1f145612b441cce4511351c562a1828f0f39060e0c181b08b7302ac5a6428f851e150e8838180851f381402a86f3002a0a3c434837f01fe06021bfcd690c650a3e8008181a7b604ae37988b90a864f947a4886f0f16060469f801519b204ac36d863128ca4cb20c0c18104ea37d4a6941818a863d243c588b927ca06047c88e4306fe02f4390940727761b8438a41818a863d243c588b927ca1b6c41c81811156561c2dc41818db6150c7a4878b117221bc9f283bf0302147c318828f0b6a571241cc8b91c3a4caa133c80104cd167e18094048a8738cc45c86db10de20e42a1808d0a56178c6b793ab0c6204ac2cf95c48a8720e436d8f491172396c66c8c491152167c9d893190a85396e7a488b91c661c7472d807f004139ce4318b429cb7561c0db8e42907322e47198f490e3a21bc36d86f30f3a0f5400a91408e3b1b6c408880f1072008438e81ad1e2938e63e092ba915722aca0387149c6722e40864e1d9172126c78a4e1b90c62fda708ccef2a51262e3418d028fc3262c3f04e0996622cf459d92071621374e5da8b551766481c58d4d7397be2f3c5938b61168a0eac9034d6782da2d9240bc81711512c3e6968cef0e6621ec2768b0e9ac7233c43a4d3996f60f2c9fe8871222e1e4c02a8b5116c22ea40508bf9079621c43ae896b16890286998816d181e3e7445b80a11a4e2ef2611c3d31565259e29490ec8bd71b6494a451f8dba3902050c0a11845070e2cb929083130ef48de4169a3ce21fa08ac8b7282e19c408a40a198064f6429880a10312041c0b49031230630b20b4c9670a6206246018f9d164e070c5f688cf0766147c0b486db1c410ece03685eb0b2e46820b4ce7b09b605a20e1c0a116c2213c5ef896717523e7433e81cf0c92070c6de802f144623b438186c30d8e304cab98ce0831314c44b38f9d0142041c1d98cc920620f2c07f8055027204dc0d7818903c6233c43743b381422d844278bdf0a62259c5d48b271cee2f3c06686830c864afa050c877109e2f7c298896717523e7419983bf1a763acc45b88cf168a0ecc02a8d8118262fb4ae986c70cfa2c9c0e786490141343e1e583bf1ced32f64388d23079639da4b3c16d181e39e46098f9d11a2259a5cacd951ced259ead4867112cd2e4e45e8eff0dc222925c5c6d90dba00820e1c87717160ecc5a28423109e2f7c33e81c3189d2e2e7ce83e90f262e4c6098b9517522e2c5ef811102934e140a44b95801e3e725c9cf9d1726003c5d44b9381762f7c5c5cb9317160e9c5934b8b9f3a1e4c1f48b8b177a2e4c5938649240e2f3c670887118260f240a44b9399923e725c5c67d08460fa4b0a8b8b179e0334aec8b2697173e749bf93870292304a5c4c6a91dd52e1e49a9210876f03344b843b398460ecc1db936f11a23fe25c2c48d091e008259ac3332a0d0ece5a283b707224dbc5d483b307360e946078b7b16c2445c02a8b3496a303948009311119e479259ad36f1a7e233cae943b7968a2c9c1d88ba9166a2dec5938b45076e303c9fe936e966b2d141d08b26962f1b8445541b1962e06c41fe4b17a95a06c40b14b038ffe207ca859122953300bc8e84a4d820a086a472d19d1cea22a246dc0cd1979230e0668896905b03046278647840a35ea0d1c751216608bc11381a28a673eb404242c18f023b2203dc1f1046100be017807b171204445c582c10f1614cc341867917322e344628d63172514ce03d8647105a2e34088853313b627044618b91005e0b043c58d23215114ce5c8807b02222e2c29988db105a2e345c48647162e18fc5c281cf10be2e6c01782c10f16293454c87030e1221c443586c9072222bc5cc88e5138e270447a8a1f29824b5c91f8d23085e57ec5b548e580f604444168b8d11b62e143238b17039e2e2431f87090b9200bc160878b1186184427690a4905b00bc160878b209d191e160802f1956430a299c82d17290b06861807b02222e2c5c4802f05821a0c33c8b99171a183469c42c191ca2e5486188db170a2e1c03d8111005e2e441608b8d0a66359c6f94533971218ec58b93a908be276c59a89c111862c0c30942c1a18601ec0888b8b17120b041df86470a66105491f91ef173114ce86182c106660efc4728b9511b62e145c3807b171200bc6f7836d215e081411380c1166a49f429980ff162d)) (q (ReplayFast.packedGroup 6 0x35f45d4812b17da02ec7e1800716c237d459387170b7257645de45b98ff630346d28d7d175202ec0038b610e2e2f3c0958bed1f8637d45938dff1c0a2fe2003c2c5000e160c5934007866a1fec6068da51afa2ea405d812b17da3f0c1628109000e4ea45de881f1a3a348c438805118ca2b5c99485b9244614ac9788020903f073c05d87fb179e18fc38487031046207c3618e2b14de22b45128b7b08d223d41ce84ba8f570b143d58b611a46534a3d5cc0d164e1eac0178da5017604ac7e1800717da2ea49d48bbd17be0e9c7b19373168a4e1cad047ab981a36941628a4a800f30346d2812b01763f0c16287fb13b233bc0038d7d0f5650c40174007981a36940958bed01762f7c4ec8cef128e2fe44f188f5164e3f0c1628ba92b3638745b0887b1042001c0178e03206e309c53f8a8b16f60e446458b44800f30341628da502562fb405d8fc310022c9c4ed89d919de2f7c4a38bf9175238745b0887b0f921f1c4a089c115fa29b43ff83e90e8a2f3c31f92d7247a184455c88ff0d92001a2dcc2c50b7221c41c886ed10a6303405d812b0ff6226c4578c111f862fb46be8ba918ca300c64c8e1100a22c9c4e78df50c5e2c1c9ec4e11968a300c60682c50b06440c5b08b7b085a1c5c3899255105a2fe2323c0c10c8d32663fd8d7d10360f546fa8b268b731bb43fd889b11421b0c4298851181a02ec09588af18223f0c5f68d7d1752319416285b9254e21c431a8e1124462d8460185231036326270ecfc31b793846429885101761034a6b81b1295a13847c945b9977a30340958bed175202ec5008bcf1c4637fc4ec8bf919de300c6de887f0b722d8420a90ae9ae70e9c6b94df596c22ea46de83a71446289447688f51ae71fec21681cf1fee12f42348823115a1b0c3824745866a21c42fb8ad724462e24312874506e11eae1e8926086271e0418987c91bd50b1672282c529a5123e76b80d902650b163fd8c13058a22bc765956d1ce9055e19987ab02ae123c9184d0789f6190c3084cd1974219f45d74ab387ae4c4455942c59a0e30446068bbd19a21e346d280bb02560b145f68c030b7301545a28ba91f8635a4593852316c235cc2dc4523968a0c5c6de842d074a28845128e8f11ea12f40e681c70a4535ce1eb934b156535a6324845e858b33446838c0d18221e345de87fb1b4a04ac6be8bed1f8600bc1628bcf0c764654a1e8d72858b36940958bed0ff635f40178bbd232a2c9c324943d16c239dc73184ed058933466838c0d0eba1e744278cd107b63aec6d24cd1977a30446688da517f22ea4593812b07be2fb47e18dff13722f3c276886f216e1df40608b6124aa2dec31580ff20663cec06c4cd19b4a04ac5f68bf91f862f7c6688ba89aa317dc73b91211f2608146f78fb90d791cf65c4873d0c49341e606878b26de304472287970eba304c5fc8c03168a02ec0958bdf17da251c50f8a250f6223d439a8f8b040a2d84a698275077e50046f784150f2e2d145d4831715162c9c6a88ee88ce70cec965867299b355fc60446738bf23a34871941902be1474339915100424404758485d867603fc811927d1c9e0abca648d6d10ba16f43de4017918a005a36ecba7180a4e1c5a183171dda0d64462860d0f162d7c2f38bf7042a300c5038017082a52ac9c845a98c0218c431a86dd22590b1650f89a7168a40745de90db164d05c681d89db13b227044d38cef128221fc43d82c5082a00a432a865302e2135c2d48ae9227116a62ec91b5247a03042ca8ad5166201740238781136614ec2d4855c9547030466c4a739a0e2c741708bd116762a8c3c08a729a0f18444e18cb5135227640ca8d07169a43a460c4d078d8e40ec6724cf9a78a2f1266cc4150b29055e229815706d5099605d8ce484c7433c75b40c999ca02ec0ed802f175633940958bef25e62f440e7842d068e21dc5808a711aee0e445f08a09195a19f49b983c9143e288c5128c212c2a11b45a393670bee269c47688f5040a084406080c9151635ec312826304ca2efc276864905c614e489485d3231d33563c58e7699332c9c5f68bbd16c249b49d44a3591be08bc683862506da14349e048df86de28d41b9412d905220c415d82e511bd00160698005025917ce289878b0aa6153c2da85f28d77348c35d879c990308144e94595866616525c7c72322b128d64299159278111666fe845914692e263928b8e946b1ad46fe8cf9045e22ac1b88853278222e62868754915737f411786b519f2187c3aa922b171d1fbe5998b6f24762db2030c06f0fde018244dc8a5114e127473a46e18dc2205a3fccbe103b646d45b147179c422f3c5a2842d095e2f7c91f816d181e287c4e0834701562fe409585b91e49148e5a2876b062e2ef42918deb0ffe20043e387c9157116e64318b7b195637ca11bc7230205056e2fb837f04a21c5c0ad870b0d521ab46448e7b22f64594312415b84a20dfc8908eeb02b6136c28c806d04c252448c2415b86fe09447759121225e1c5c46288d30bee04ac31886350bfa1b6436e806d00d6008497f87f90a324a4400e823702b63a4a17ac85f01562d0a146cc1f176230042dc8c1882b7030402988690f3a3d84129828d1526077c0178a35060a0bd43dc936f1136307c0ad8bb09137516c20b8471074e0d4469a84b48e2f17dc1bf889b0c6218d436e88ab0e2e) (ReplayFast.packedGroup 6 0x19dc2fb8f930c4a148402380f117ea19245868a7d15921e1439e88ab275e306460986bb183e01c42ec80e917ce15d429d87551352269c11389dd13fa490c93e903b0e120c4c31786c90d8a072c480938105be30d209fc5f71cf618d40dc871481e304fc60c88cf03462d345b4813f183206a464a8785180208542608c1f1816233c0788bc50bee21bc1c881c1165e39dc02384ed1a8e274c12189ed170625e48ba8abb076600bc9488e8c838304fc60c88cf20023eda0d4c1a9027e306446780f127ca1a9480093da835304fc60c88cf034734ec7db413f982604fc60080e9048206a40d1801d065a234c40e8c13027e30040e0872104aa04441a082af15d61edc64c85bf18ae1a7440c425583522074609813f18020704120832d11a603c4088837f0ccd090640e8c13027e30040e08c1f065a234c5d881a916d210b45a683a503460c5c39080e90482081454381f103ea09547db8ec3272221a474b425583ea2bac3db85bf10320c0434e91b10b8d09060d1801d182604fc600872124721d5428a8241055e3262120c13f1802304c39087550a2a0cb43a888692472068c00e88d31f6e0cf464c82ab03f20e1c1c581b7095506a60d1832d11a62074609813f1802070439080f1125a089c19b87510eaa21a4795836b031e06a430e851501ca187c85d8fb7054a169c12a85f1129a1c3a0d4c7210eaa007488d93f715d63ee20d1c32d182604fc6008721035224b40d181110481068e06f9399034642ec434822f146a1d54286808484832f9c609813f180207040d48b4d065a234c5d88317183e1c840788bc50f022f5c341824110d20fc4597804707624ac4741802f1f6e262c1d192c9143d09065eb892d065a2074609813f18021c840788bc5169a1d3c3a884ed040a0dfc59782410c8626fc4a9492d982604fc0748c008353304c09f8c0101d206a22bfc0d90c4506a640e80f106fe304c09f8c010382307c19688d317622da42168b4d074a1c840788bc5165e15fc3aa82050352353c4a9457f965e304c09f8c010382307c19688d317622da421680f1178a15fc12780df0a1a395a127cbd702220334321824f17cd15fe609813f1802070460f832d11a62ec45b4842d169a0e940788bc5005e15fc5eb93f7019a190c8cb961517ce19dca5d457f81e204fc600850d0eae4f6a2bece8d06763ea406f82af1932121c6a4432d827e30041968c1301e24f6c43785f71a1e14348718756865b304c09f8c010382307c0788bd707e22cbc0888be70d064f6c8ba8d3b17620cb45b443f1903a03c41bf41c1918a219c3f0413f903a304c0788bc5169a04fc60f88c5002e01a4840802f17622da410a8fef12ea33fc960837f165d058e16687b8827f03c45e28b4d0f0221dc396813f17ae0444256413f903a03c4396815a81e303c44678c191b4a30044628c1f0f82234c5d88c0b169a1d9429886f314fa04fc62f8d2d144227ec66e857e827f302c6d280f1119e2314469828d16d22b2453e8b0d169a1bcc2988c01183e2ec460c8c13027e0cd43e087651a222bcc399820502c621f420a836b07ae08ca0b1c335169a30645d88317183e1f046098c0b0eca2c3453e8ac91442289474788f5125a20c466e87fb100215f42ed89b5136e242c480819702d6070421884bd09720e441d8839b08d20dbc5978b8325de1fa407280d704ae04440b1851c827f0c5c3e08765005e107495d8d152836287c5108a190ffe1ec4747897f1a222bcc3998831041215f42ed89b5136e25744858901053a11bc09f83f081e303c4a738b689b6306cc1fe49cd866a1ca4911808506e11ac619a8f3d055e31448d940f1a7b6302c6d2886b0f2236c41468c1318022d345d88017005e35043df8ebd0d62211c1a38eed098e21bc4e6885110a61ca439380f10a3e040c0b280be9b6345d47db4da58f1621ac46288d3183e2ec4609872101d21d040888bd717ce1a0c7db878b1a4632ac5b48b2f085a4cfc6de4c998f6e1eec2df856e939b21ac3c59327025627346d28a9319320a326d2c6ab1d7932660958c9928b5352662b8a6c939b2734095932710d61e2c549828d28b6217c6028c0905ea2fda64cca9328122724519c2f524f1273643583910f161d74993812b1cc200bc9ed90011a9202b436e8ac9161a304c5d88b4d18162da45f38c0117ae2cbc50383171b62105ca318a33042a223c4ba89cd0f861f1433b8d8d18be33fc16689d304d61eec27a823d0aaa3b1236ed32702564f6c42f86dc984f3f4440c4a6d8816126424b80208c8f4f94909878b19c22ec4323878b19c22fd42608393085a304c87a90110a260814b068c4e905b20b433b913f2b2520b62168393105a4952525ce17005d290e6098cab1f751eae83687ab2c262352496cc191c022ec240fc3d51f0d1eae8368f8911aa0f441ed84d380a217ca265c78b0a2621c409790b6835b231c1e884530996134c0d68a4303c1148e32185228c8f53345b445b98762011c3c081cf0c92176449689ab11da048c82993a90182378a0e1c5f71dd6070c3124523819a47a2003cc0d0ff636940038c11115e3b2c6018e752ada4f62003cc03000e0b143d588710796534a003cc0d1b4a04ac5f680bb1f860b143fd8d7d1752001c5b08df5085a36f45938a1f12e616e443883df07962d142918b7b0156495404e864717f116e63fd8c0d1b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x10542ca93da81d3068c0748c1286af1c843c587ab0fb6354a0d4c00d034606a45b4832d84de4f6a0d4c00d03524e345d841a98982307c0d1800d0a6203c45a683a5085a06a43378dbd143e518c59786472bd906a62608c1f17ea06a44168b8283533e24289906d0982307c216878b19564e2c59790b70aa603042e4883f0e823bec4288725040a42742a383570cee1b0c4bb88ed1f8d068e0068b4d180206a45b4821518160cb41c38bb1074a068c2608791183e3edc883805118260fc40178c93184225d433b8c5f198644821f8c791220e2da45d884c1183e10b41d28215051a13b476c89d2851b0cec85b8553219e179475b851d093200820d1c38717620cb46008c0b169a06a45b482151832304c1468317034610ec4f68f8b13a61efc27683f1005e3ed419d848f112a1884b0c844d10a2037c1578c51090e309a247c6b51bfa112c24743f183522da45a6838717620e94078800d1816300410a8bf5082e3fbc4ba8d3119fe263c84b901f07e1123e19d82a71f5229b47038411090e1ca4057862488772d3460081a916d2302c196800d070e2ec4609828d18320c5c0d183a50eca08540788bf512b625e447a909704e63fbc11d8243008a00bc5c18d2b06763ea421d86b51bfa222c44382a71eba29b4703841108d212642438729295a4dc42478b2e887710ec20a936106ae143c060862888770cec7d488952a861f8c11c843b10a254ec06f443ba1c6037431141a38eca085435085f9222a068c2768b8313a619cc4f6802f12f23fba1c3c32d18260e1c9ba8c1e870f00340d48b69065a4e346098c1918162d34600821501e22fd43e08d1104aa317c5f38a21147600bc7db929f0d3e19ca196c0f118022d340d48b69001a0cb460f8387074a0eac5d892c5165d0fc67be8b2e870f2d3460081a916d22f5c08880f1001a0cb460f84c118324f6c6098bf50d5e302c3b282151cb20f2c9628bb1062e3df442e826b005e254c6988fee865b2fd40888be71816085412a832d1831095612a8946865b2f5c5fa81110d5e2a7c5d8821524262cbc1d58afe85d7411c42b421b8bee483411941a98352003407893db077e0ccc17380eb18263584a3f85f725624c5464b92ef020a0dea0d4cc01181600340788bf5169a0f449c682b31a66306460f93db066606a45f39593128e477450f84ed0f623444102836b228e130c68285172972041402885f70c42086c155c5930a99095686a8a1e84834c549df41a9822217e40d441c18cee1a7c75587fb158d02460728a34801b0154078800d01222f5c2fb8fb72002441c6e683cb1c7e279407f90311f262b3c0d78e4f0b8247142978b850de22344685801d04ee1d1c609879d0fbe0c9a0d1c243072a08546af8d88814f04a48c24091801a03c43048091001a0f743048ff911a203c45fa8bc518321764053866f183e18ec02a860902222f9c0d1923d0182537c09b41a3996a3d6c9ed417182221aba053c00d258a03c430480919be64f6a006cbc501e22fd45a68b2f0c92068c5eb8091001a13040b388c71832304c35787e10f02176460084011dee32dc829400da7b6068c078866f183e02445eb8bf5178a2cbc3248b4d078a029c276840109f613dc8c58c1918261c840068b69066604440518be7256205c44388e8d0d8650741d1924324fa18c49188103159e14b42ce8021170a4e7497782f10991003660f8b2f068e0eac066800d1d1a0676017811f8846585207ac2051d9d029e0d180f10cde307c0488bd7169a2f14597804717ea19244df892701ea029c5b440f5878a0eac066811f0c3203cc4e08d0b143e398c01740a781220f140d180f10cde307c5eb8bf5178a2cbc3248b4d02222f9c53986112316270c6008c0b0746317c640409183462f5c0788bf5178a2cbc3248b4d161a29f45648bb1014e130460f866f27b60dd407a8c011b1e10040e0809081eb03c45a683b117ea073c5eb8bc5008e19243c281c1124e048409180f3019a2da41df8333274249f2053cb2f17620ec45fa81cf17ae2f140238649161a29f45648c1918261e042ec80f500863004200928b20a626944d689a71a5a32d4497895b11ea27f4561843b0242048c0ce8e0f25824dc479980a705d608242d8868681eb2fd4324866f08be302a048c3b1039e011c324892712a6263c4d289d90876048409181c50a72414c38180a701ea16bc2e98921124a240403e809105d60c420e0c4c1183e2f5c65a8cef25e62da40888be7247e2a8c91e41a3969a2f14597804701e22fd43248b0d14fa2b242fb8fb7034618d473d80f30d8607045d881cf07620484493892b125234c44d489db0482130460f902d0e06302c33b95930d1e448477584ed0182476c12a87851a462da421683572686426212ad12f182619cca3a424197ea32fc60c41c19cf617dc31a81050c1232941e293fd118e21c460f80f117ea2f1460c85d90eba304c3618649169a1e7407487211e9a3a34380802f13b6442c4d38b6920a61aec27686f11f661d5404785bd19a5068e7db85f70c122d345e28b2f008e03c45fa86490a42068c27684db181646143b780f30a7226944d68cef125e04845d88ca5078a4ff446388711826307c3ce8e571e9a14543a5802f228e398c5b44121839e0ec409041a38bee3edc5978e77034606a6a3f8c128347343c1998bc5169a302c3b78cbd2242) (ReplayFast.packedGroup 6 0x28ec211887f0b0e3d6465682650292034c34e919b00f229745d0890711d223444b2891d014a08540078b3c814b182449f8d3108460d3c1aa8005072e0eac5b98011167901e66778a3b0142108c43f867704ca0524698807921460d5203cccef14761efc211887f0cee146c0a485f92336161c7ac8cad01a61a7449f8027042a083c48388e912ca24d417488610752438c052814b00f2120414e94f687532db40078b3284cb33bc21183a928fa2fbc656826517c10ea6b1c92791f7e108c6778cad10fe19dc51d87bf0292217c5ee8c030bf21b3a0a4c111029107b69bd8e6282e7226442f8ce527b62fdc8c58ba6829333bc211885f179a48fc5ee40d381a605cc39681ed02923c8210cc8710c460e447a7414982e612bc0a4872d1a620d1c1f4885f1da5052606983e90f2605220f6c4af1a6233bc2118609246e36ec91f81111a6233bc21188770e862f647b983c282e7034c40e8cef1b7a24fc2388ceb02e630ec2c390c50d3a34c40f68ca70f9d07b60698391074a07b475c8b4083db034c1c8879310e1034e6778dbd127e11c467581731876161ca7b90c5095e1a746988423068e179401280a9120e240c47f894912ca246c49886a50e2e30f40f6834f07220e941d380d3131648dc10c83a9211e3dd42f342199f0e04445ed41ed83da1c5410c471797a236ec0ed47159b7a05cc23889c9201e42ac4c68079100a289c0a586511b651a966778c3b1b7a161c49f847119d605cc862869d084634c4a7b8a770bcb0d441aa83a5074e009c0f681db120e30f42f2469d9a6233bc211869d15d205b458286a515c21c5c61d8dbd0e2a1efc33b8b01187a2bd457e8eeb0e4203041a88355074a08146c38ad08e2f2c342d5812b1a8a2bc238ac6a515c21a74574816d160a025c6988cef084621dc44c8dbd0cee1c5456887931dd603041a886d707222b646b184a48e2b01dc03a807300b6015c02c8fef074a2bd464982050e1f404455c46a58d4a030434e8ae919de108c368cf1910fd1a9634e8ae902da2c1403b807500e6016c02b80591a6233bc21183510d4a2c043688ad9072e2b348ca86bb1ab91b46211917515e232b451d887f15da1efc3e0867715fa17e457a86cf8e42146ca7246a580ee01d4039805b00ae01646ae86a50d77217c58646a5a32a003c56683ab15a11a766778e630c121a0c576816d02222c12347c8f911f624c4480857b0b0a484430b46879da24bd470746678666119463f9022838302ec0e093da864714149818624838302ec00694b7017600343338c011832213c191875d0f2e04445e286a10d2e307c5fa87c10bb21a1c42994430ada0702343c0bb0cce003419181110f2e213c2fc8fa910ae070c05d800d0792213c1918111269e17e4871868716d230643cb8bc50d2e2fd42ec86a1183e1a7c33b80d92c222cbc94f8649173603dc361910a8d0f08a4199836f0cdf3ea404243238222199c05d800d18320f2460086770d424d3c34b9107270e307c4368bc500a623541918295040a34f2333c0bb1856199cade800c8a0702ec281800d0f1a140a335c61f1469199e05d89368c8f174436287008c3b215496192b08557037c3be91210c4a3e4c028808500e214a4155461989ae1572302c4d709fd0a2e364828a8be3188c3128d970a3117964a482188ba7214c63445b1aa9e223a2d7c8e9120624d447084d7242110e64838903130e23f433584388b3b564c43f8c1e82a318140c9818f02a215b405f457581b21892255c01d0e52326222dc7212472250c2fc80bb10ae07d4058904b0c4a2354089886a8427084ca7586f3042603b4298800d0222516c791845b19ca12ac42f940916862fdc18b87750f8237041c344ab9e46336440187fd13ea2d0c5ee8bf70eea1f041c38e1314423a3c76485770bb626d44dc8daf0955116e67280ed1e460034109945b02221bcc298940908b627d45a18bdd15f22ad45fb87750da21b3c3e0838714423a3c7008ec9100a242c4da85db09fa477222dc85f00190dee98a837b25dd084e8328212870f217c3e089f510f5084e076800d070e1d74088845b1e4654349bd848f2812339493c811110be1f045a18bdd14d22be455a887b143e28643d889390caa4bf44dc873509ea0814104821312261ddc01744ab89ea1572247d5052a19116e22988c71f4210ee22d8c9e870f0f4443840ed865a00340768fbe865b1e2c196838700020444149438783460cb40888b6118220e1c60643f197421c5c5ee438797521c5c60143578f1602f4149c7210ea21d3c54385110a0e32620d1c78b001a0cb408881a303520a4c65594d285271e2c0d48bcf0f1603c40d48bed1e5a276c42f8b2517ba2e9c31f829283531c8423087db150e1d3c40587ba8347231c83640f18f160d62074c72108c21f6ca78874f14c61444283808f148e3262006c0f1001a068c3c581a918261c84074874f0ea21444283838706ae5334075822f044e540c82b805129e2364406d929d0b2a4ca21abc1a9001a068c3c58c13070e1c8407487510e9e141c28880f106ae4124088880c870f068c006878b0352304c39080e90ea21d3c283851101e20d5c1c38a87022232621c3c00d03460e1c6558fb6870f03c400681a30352304c1ab8bd717ea2cbc31f87210f1603a43a785070a221d441178071044e036c60f866f09da18444e08a1f10fe)) (q (ReplayFast.packedGroup 6 0x478402a8acd13d618ec1ee8cc715e2185c06081dc84d309a41a68ae0873f01cc03a805900ee015c02d8d5d013202541ca8664869b01cc03a805900ee015c02d8d5d27fa0c664318ad884db0814136426984be026404b84af06322b54134839107620e6c5668ad9222e01545a88ae902222bb41a6923f144a23d425c84690a2d0d361cd8ad907622b341c8825f082a37bc33381f108c909a618c8ad504be09a438d9515082a10742348add069a2b6423b811516190d3619a8def25de07c412b808f05ee29b2134c31915aa01cc03a805900ee015c02d8d5d013202544c88955069a1d743b28af5073e348c1028ad9048609a21cfc07300ea016403b805700b61c3a1a6c95512522b54039807500b201dc02b805b1aba026404a809720fe09c4102823b04862b6419983bf192e0dbc07980c102361194566431980e601d402c807700ae016c6ae825f068e0e94216871b1322255418c94490eca058218ccafd085a0e9438d899112e63cd480842b18a0a1882127c05900ee016c03a805700e62ae20ecc41508a61c6c57041c19ed206c20bdcaf10c76192457495b3159905d64628a0682e3141431241418e420ac204fd2450e050036006809f0f2e070204fc00d02e2304c390809f16d204ec8d5409f82e205040bd8c130e42234c04f800d0f1a076460f824f165e441c0888175017a40aa127c14102f6234c5d8817103b2307c216809f049e2f120bdc171001a1e3404f817a83b300343c68141118a1eb20b8cc01013e2f14605876308663064609817110de027c5eb8bc5028200341ea83df07922da45978523142e1f0460f417b82f600320b8cc01178a302c3b1809f02222f5c0a088c50959027e0a0834d11a62ec44628c1f0752304c60c800d063232cc4388b69013e30f40ec8c00813f00340a0831910e20f245c18cb316d20d344698bb1118a307c1d48c1302e2287c4b9809f040a421c0a083a902b50c660a083a9063200321a6c1410752003443583198f1a056a0b8c1710e5a056c0a042bb90aa18920e0c00d208621c20b8cc01017a304a0a0cc0b02e20ea46098c1917ea003452785f707061d743c68797183e30045e287c1028207043108db51c521fec2b34141875230645fa800d02e2293c3cb8bc50bb21e346008383183e1f043ae825f14fa2b245868be72b26251c12a8e4d13722c3c50c88010ffe13e427889d913f624e46f5812d095e4ea41cf412d857604b418c89691b5e242c2ae81410d92195a0b8c3a918322fd4006825f17ae0444357817107be302c7028c010ebe0d343538cc5178a10045d8863b0bb23bdc6dc8ae328750d361d48c19181600340b88e0518021d7c1ef811117ae3c6c2564171965e2fd4210817106991086210800c869b11f41d48c1917ea00343c6879718022f14088834d17ce276c50f8cf9128e0f6c6628c1e88fb2fd45eb863f075230640068b6907aa32cc68e881f02221d7420086af095a18446628cb513b233e2219c00d0f2610866fb887087870f7c07291bd250a213431291912b490ea600694b727b50e7eb0d8b2e84cb1e34645414980f235e40b68149073e11a4132439f99de108c03c887f017634c41a880c10751099603c83c3175a05242358b7f19de108c43f80bb201619dc1c883a719422caa0a4ccef04ca01e41e180bb147630543e08bfd181e1c845d687bf029224fca7b8ceb052e04f43db87bb10262054531802118ce0e9c1cf936916550a764608e6b05390f0e03c816d0292230436d8c0f2a220a721d4c6771dd6402a14ec8c11cfa50dc010426580f205b46078149043322f4404810c83db2b0453a8c3682e71c8440487b6829705b45f14149817601e4677842310fe05b47f4407980f200146778a3b0142052c095893f02e6108c43f8677033e05243e08be91a8a2f6a0cfc8b726fe2024453846929ee0a5c6f3912080f3052c002807919de108c43b8c01001a28ec2ce87c1199630620b9c14b00f233bc211817317ce48fc5eb417b9bee21d20b9c14b19de21dc09581ec8297001403c80bb180207046988d2d084604442fc86211c5208620a4cbef1a8a2f82002c00519de108c03c95bd001a21fc33b812b10ee02ec9bd928928863f0c064c72115ad00166988cef084600144388391147621fc64983510f7e19dc10280c10ea22144390862302221b92002c14900f21a7449f8d3119de108c43b87850f1a00342818a3b10fe04ac3df8587000a311c21980c906a2423c6688ba2819321fc7e1872110ee4dec33b928907d20094060817b0c52188c48388e90a2a037c4b28935193207a4174829701520fb43b6819f195a052a002c0790a0621dc3c6800d025633bc21181490f0a21fc9bd86091476161c34e893f1a620d1c1f4886f24320e440648109194e0d442108433120e23a44b2891d00090526698842300f2034c0068ebb07220d44060812b017633bc43b887f0cee3bac9bd40d387b63e1a03cc0d328b601e4052d1751f7d01e60698d310846099403c8ba311a202945f48149069e05cc59f8793002223ac51e417387560e54590900116e9052610a800f167d029613280d300f22e8c468883280f3099440e80d300f21cb40b9407999de108c43f86771476161c3df8f59195a099440e814901a61a7449f8d3100f22e945ed8a6511a21f3c16190c506aa11f40608b772416044c654407999de) (ReplayFast.packedGroup 6 0x4a7456340739366157202dcb8104fe2dda02cc7c117d1015e430800c809b1a447f84023805a008c893804c805b01cc03a805900ee015c02d816d160a00b4568809701f62b8404c839107aa0f7c1e48ad5159a2b6404d8b0907062ba408880cd15da1b5c0b08add15e2005c55c409b805a2b440b68b0501320f5456a83df159a0e4407d8ae1085a0ea44c8898f12e633bc1a88dbb01821b44574409981f605b4582802d15a2026403b807500e6016c02b805903b22bc404d887107063c6c3ae878d0f262c24b088ae528922c0444c87c10b5637ac7868f408137076457880fb15c205b4582802d15a22ba40888aed0cf20e84572863b013654ac57a89db13b209744e08cef161248f4681923f1b7a030456e841515aa0cd479743a182da2c140168f1b15a107660b681d91609026e27d807300ea016403b805700b635743b1802d013619e431d877f1ded03ee0b68b05005a2b441ed80fb1d762c321cfd54d13b50d3645e8b931dfe203c370431997121d4a149c15300e109b67c9832284d314ac9558631043e4ac20f1c3bb0f1e322a0eec1e303b9093e3c7933283c737a410f80de83bb03946f48229276d06be3938e82812b0cec9ab40838666114c89a406986662b6a016c02d160a01cc03a805900ee015c02d885b1ab900b6039807500b201dc02b805b1aba097c0418b0909822c043b5806915ca0254574811115da00b457080fb161a04ac4578af10c7619e46b4952b159a276c6f98d3f12aa2b641cf8ad4805b06bc0418b09118e0254574811115da01a4572807300ea016403b805700b6097c095943d15e22b5433c802d15ea1f8455c4095812a2bc40ecc12b035f03ec586409580d22b94039807500b201dc02b805b1aba020c58484c116021dac12f8099013602543868acd035e17dc1598ae11ad216e433b8a03132a3bac41781d901ce550c00341af81062c241d083b115b24f7c570409595aa06bc56683ab012906be379825f00d20154039807500b201dc02b805b1aba020c58492c5063205ee2fb903313ca06bc76b409580d22b94039807500b201dc02b805b1aba020c58484c116021dac04a8097159a192473b8401230a26b4079959082c3025404b8ae90cf218fc1db406981062c2407d8b0d115e02ec2d5806915e201cc03a805900ee015c02d8d5d09822c043b58099012e026c0b087fb000e27a476586c302f62ba433c8a390f7e2244809806f18f21ee41fc92d282f7020c58480fb161a05843fd89e908d2130400388af013201dc03a807300b6015c02c906d15de2a5c68f886f28922b8456a841507223a120b0c083161203ec58688af00e601d402c807700ae016c6ae84c116021dac12f915b13fa2554836886315b240045668d3b04ea17840b040fb80e601d402c807700ae016c42f8d5c80d3020c584812b161a093c03486dc810701cc03a805900ee015c02d8d5d084201cc03a805900ee015c02d8d5d0d762bc407d8ad504d22c04039807500b201dc02b805b1aba1dac43b825f0132026c44c85ab0cfa020c0bd952b13ba3a3c417800703c60772041caf1113216ac33e808312aa09b407d8ad504d22c04039807500b201dc02b805b1aba1dac04d8f89287a512457087c103c63aaa136c0fb15aa01cc03a805900ee015c02d8d5d04d22c043b58099012a0e441df827104862b620f1c8990b562bc404189a712aa03ec56a8269160201cc03a805900ee015c02d8d5d0ed621dc12f8099012a026c3fd800703c627644ee8cef1d1e251c4188af50f7e1c841498ae502f645f429d84ed0eb209b43aa4293810625541348b0100e601d402c807700ae016c6ae876b1f121e2c1c8834d040a41fa0f1caf1113216ac33e88770132025c04d87090e0a1b0c456846902f6078c41889fb140a33bc47a894709762bd41c88f8883c71efc3e08af50e4253343a08acd0c7e2ba20bdcae500aa05ea041c0fb15aa09a4580807300ea016403b805700b635743b58099012e026c4c889db13fa20bc3fd80070ffa2c342d5812b12fa2bc4570867d0e0a1b0c456846926e212ec566839b01062b6207dc269160201cc03a805900ee015c02d8d5d0ed6026404d80fb13fa287c41780070ffa2c342d5812b15e219f46de81dd92fa2b8207dc25f03ba01541348b01068e01cc03a805900ee015c02d8d5d0ed625541cf8ad9052603ec088810720620dfc4f28c2d0b8237cc0d782750de103ee039807500b201dc02b805b1aba09a4580876b12aa0e7c56c82930796077412f8055068e026404b809b020e38fc6e6903106fe279407f8acf0c423e4c36185c115e206bc727867703c628e407d87bf29162bf2149c07300ea016403b805700b635741348b010ed607744d3892915ca0d1c04b8acd05262ba4200864915e2108609586ba88031b2c8be4293819a190c6c241dd84d22c040ee8af50f1601cc03a805900ee015c02d8d5d0ed60a4c102834d13fa28144aa88f5073e2b647c48391078a2b841d4c42d0e350d365808099013620c441787bf210e001a149c2691602077457a878b068e01cc03a805900ee015c02d8d5d0ed6097c04c809b069a25544fe8831105e1efc00387fd161a02ec149434d91e641fa0eec07300ea016403b805700b635743b58099013608543e08d11234620c2016c07300ea016403b805700b635743b2821504be14c427d802d191e))) (q (q (ReplayFast.packedGroup 6 0x32acade805502f637ca388c72511b10bc6467832d0f16144c2a987112241000639080010af90a46116878d07aa0a4414a82f114b637bcae5495984ba1304078832c89a732ac269494f90be00324a6c931129324f45ef41b98936229c2e295c7274606e44a1c1b51d3d24f67739524926f24c44be8bde92634fe40064771911e22440c98ef108ba404c1668c2919311d0e433874289d713ac82342498bc2253c1244123839e0ec40908771024524b64c092ee835b0f6c72a4157916e4b8a041c4c1077e020c46381ad0506055a492d2e72309248602e89a29227233c69d490f81be23a4ade890b0e4614347538e769217510c081927c920f52148c249038b2e459c09f49019dd64484060945d230923fe19a82af130502461eb809091e70f5c438850f0a9237ea0b1c16325a5223669f803b1c491aae35588c506b24c2c4468ebc906703c42fb8e771066512c8c294851b5103c61c184c101e217cc265805091d323a42868d0e91d317dc68790df0ead239e3f78b7c91c7510c1c7478381ca37f4445878291c31bb494a48dd8bee3a9a46cc72329f2393a465c08f101e4f52351c06f0d45230639081551b7d22ae10f942a8f070f4c3c14875810a188a048c0e501223cac06f483f83e20dba419c86b070621c446383e0905b221ca528c42853f515414f44cb899617ca405c0e507a6013c942934d026d17762ee8775156d17765a38765180915de0e78fc70e0615dc2d086490ace1772403c5130b36164c77e90a0900b51cc8a347fd894228523efc85126da037a325c72129e21d52303c1b91b5115b60e386ba8acb1ca43dd43f39d4e401c1c783bb04ad057604783c1170a3422046c08b02ba02342fc8f010c9639ea046c08d0bf20fcc2b6872721ae4d3c153945305b644aa0ddc1290c490546050887a811b057404694f3208e12a48d7408d811a411c2fc81bb0372515c0a890d6811b17e4823808d1a2e06ec0ae841325b2181a0a8c15d081a46bc2b285c702a201c23e7c5f90a1a395c49e47ad81fe52fc99c47779002577a3acc05d00e51d1e3d580ec896f10ac25b4743a02a1e343f0471b8c5614e2096cbfb09822ffa01ac5ab0a7100b601a802d025907b601681ec8d1f00b43474687805a1a1a2d7c035005a16ba21cc02d08711c5601680351605099e01a802d04cd0c360168035061905be01a802d02dd106e016841a83d700d40f5470f805a3712372c035005a5082370c02d006a426236bc02d006a201a368c035005a4762367c035005a57c2365c03511c5115e01684568d7700d4016906688ff00b401a847e870300b401a83808bbb00d401685dc8d5f00d401687768d4f00b499d4119806a00b408c41a7806a069a352c03520c5074601a81d089e700d401684f28d3b00d47ef4691806a239a005c0350015199e01a88dc8ccb00d4470462b806a23622f2c035005a30d22f0c035005a243a2d5c02d006a242a03ec035005a01f22cec02d11d10176016805c8b0f00b44814567805a240229cc02d11fd148e0168dda8a37217c5a144cd95d61634255447788ee1882256c8091cfe133458b447da5ca3baa23bc3b30a3110ee5b98b7716ea2ccc6588b6e88671ef42de82d8848f02ec22988b5087500e645f8671007108fe0d88634826b035caac8134840355643194171847e091c5a1403ba78221540728170807335fc0104035806a2ad201bc5b912b100d601c820110de080401c843320da2a844318a952c5e2a343b7885f159204ac55690011512192405d8aa9006a00dc01d83bf078a2a4454e8121124e24ac65a89a9236a14e455284ed19aa21aa219c2010072217c5648863152a4004544812b155a02ec5548ab108662a343b2847707220efc548821522ba00cc4a98e4b154911de100803910dd10ce100803910c64fcc54a4421914e22949dd8e748803202473e919d114d0ede21e833512c24f2473a43a1878e18aa01cc039040305b4560411b8a262e2431240398402046c5588039007602ec457812b116e22ec5548ac5155a2af454e867d0ebe251c12a8a1f144608144d389f111da1d6c43187fb000e2a541d08a911bde0efc1999401031e0edca3f885125620f0e62882af2ac90ede556803b1e362a8474593a9154a2a241d4c5f707850e8645b803902362ac455e875f007604ac55688af158a02ec5548947143e27c43ad8863152a289447a8a2311da1ec43e0867d11762a741a38f8b1ae62a3454483c92bb203fc08386350c6609fe2e08f3b0a5d046e01c803502362a3413f8a9110be2b2405d88af025622dc45d8aa9158a2ab455e8a9d0cfa1dac1d28de11b7909fe13f8ac5115e080213fc27f040202ec0958aa90cfa2ab213fc11b151a217c4318ac9152a04ac45b88bb04fe0efc5568abd153a2a247c48d69154109fe08d88bb0256533402a95d310c62a5208dc11b0403217c564411b8f1a206c544825d158a00d401b80bb1e9222dc45d8aa9155a2af454e867d039e07645488dbd074e287c51189c1125223b48da811b27522a9406090b9154107663c6881b133a0f541168265010228720b0c755029f214439287230ae903ee60482012a41026e24f840d1e7205643938fa281330abc1538159029e158c03840978faa232c4488097199a232c2c98f02812f13046bc8455199a110c46587d510123ddc63c93a680ef2f842608be280eb) (ReplayFast.packedGroup 6 0x9f4366859110ca000c5ed8251178e13ec03b8ba100ca19dc5ef92b916b2223c44987bf082a3b1c4f68ccf12f2172a366c59100ca19dc3e845918b222f722e5cdbb163d164612880650a164dea128cbdd04a22f64285c12b129d09465ee894f04a22c7c40d879317c2000c5ed875d07be142c66780650cee22bc5f287c10b2237b44fe89e7224116461288b1f10361e4c0018ccf115e0194aec86770ff6001c283d1211dd646146cc8dd92925094612893f32a4909462e5850704a22d641ea850b0c92042468e805300062f6c1ea850b17ba1d8c68e80650cee0e0c75991211dd646145f28be109da039c2ec87c110be3b1c2c8800d13d639d44d5908a8b9709445ac8d1d021201942dcc6770b6f44844928eea84fb22bc4a742518a0e1bcc0328677070644845f284ed17ba09445f088d1116e0034252958484a3000c5ed87c110be3b1c0068c5f1176288461e8ba080cb000c0328bc704fa587c2db825102b62f62128c27d04a227145d0425180ca2f1c13e8ccf163e587c5da86490b7216dc5f0825116b2000c1d393a9039e276c4948ccf2c3e21bc73b89010792240a2dcc27d10d516de77a827d84a22d6413e84c10f26234445b88cf17ca2e840068bd9085a36f451288f510362c7c7c093852a5d09f60328bc704fa0e0c5f2427d97ba2f840018bdb0f8209445ac8065178e217c00688bb174209f450f8a2114461ec474788ed1d8e13b42db8bb5270e11d22dbcbe100062f6c42f800d02562f643af87c110ee37b49d48bdf0ff62c7c2fb912104ca1a8caa0858d0f6a1ca439385748a173c6c5da42658bee3e52128c065178e000c5ed83d51a3a2ed498d83831d6617dc128887117ca2f845ec8bdd10be003445d8ba104ca4ea458f8ab30efa039494282890b2e1af40c9837284cb1f0489941758ff62292032c17517b2019458f850b1f1a2ed431d826517ca000c5ed94ef0b6d142e2858be111a22e843c9826517ca05d45ec8065163e000c5ed85b9176a18ec2e5858316b1172e27d8ebf1b7916e62858be100ca2c7c1ef91168a17019458f850b2bb22ed2285c17504ca182400185ca84cb0994457893084cb01946678b1e80cb01945ac83d504ca2f9428591ef17b1142e5ee894f00ca2d641ea8f1b176a09945f2886500ee142ca1e800317b6258c5d0426580ca2d64132806516b2142c0018bdb1d6616de5f0916117b9142e321826480cb019431f850797b205d6095893080cb03340018bdb10ca01945da8e87138e32d44bc89d9126e2e841d3850717ca01dc9d48bdf17b243e40ba40658f2e142c5f2806507b64972032c50b17ca03340018bdb17420e9c6e189c7196a25e447a89d900ca2e841d3886500ee1e5c52e835920063c6c5ec86cd0792073c5b9952f2bea1c2425b869c8a17033430985079382287c283800f1b7a2e82283c00317b64c5c5f04003929a000c5d088bb126100de39085f71cae4a24286850b032242da001c00316b200dc1df952489e73e0c3a7855309e6369c3fa44f38e9e154c2a787dd21f500de01b8f891769099668e8bb4806f000c5ac853109e60244029803707aa099457d4037929a4fe400688b717c22f740958bd900062d642798091163e2cf42838869006e2dcc2d2c73b11b900de1d88047062e1da412182710bee00da283c00316b213cc0488b1f167a011c4a693f9001a22dc5f08bdd0ed222bc5f28d2316e6090c9978745005d13ce0018b59129a4fe400688b717c204ac5ec88af178e4dec31d881f167a13cc58f845f17b913ce9fc800d095e2f7423a812b11b111d64318b7284431c843c680f90ea21d3c110850d208e260a1f8c3af01be03e43734003929a4fe400688af17ca10b41a388b717c204ac2dc8b730726257458f8e05167a0c5c0018961143e28944b988f51d3a385c25e80c1005e06fc2db4003800625349fc800d116e2f844ae8b1f1c0a2cf418b85b916e60e4c4578be5085a04ac5ec8a5d178e4dec6de8c4f24aa1b7c50f8a211446289410282070422030406780c708e611d44e08e8f11da23d4279869d097a1c040df85a513e61efc434931f0ea1000e4a693f9001a22dc5f0895d163e381459e83170b722dcc1c988af17ca10b41a3812b17b212bc37d8dbd189e495436f8a25040a030423588f5005e12f40df89f310d216dc00187530e420fc2001d3f9001a04ac5ec894d115e22dc1a3895d163e16e45b98be517c20e4c7028b3d062e1bec92a80c10dbe11ac017842d1b7a289447a84bd037e16dc5e3863b176a313c10284af0a0e14444c088510006446a4c0d3f9001a04ac5ec894d115e22dc1a3895d163e16e45b98be517c20e4c7028b3d062e1bec92a80c10dbe11ac017842d1b7a289447a84bd037e16dc2578e5707e116de70285f7099642dc744806300aa1434aac85b68df710b4095937b0df621e44b0400380060fc24aed3f9001a04ac5ec894d115e2f942dc8b7325e62f1c1c9842d116e2f842fb895d11da258450f89731d3a027406082050c4635ec33b93a9176925862fb842d025621fc70e8c3b0cee1c843df86211dd64a2456b8515193207fc058495d872610b4511897710fe29dc74e45b9a7f200340958bd9129a22bc5f284af11b22c7c2dc92f3178d16e625793f9001a04ac46c8b1f068e253445b8be117b222bc5f285f72b7a2cf402895f90be626542dc8bb491b3)) (q (ReplayFast.packedGroup 6 0x4dfc11041af84424dfc6088bff18120664110853102562fcc05d8c170ebe06bc3fd87ff1002426c1ba8f6510e20f249c583bf0efe2e6424d833b105229bc7168fe5139e0ab4912852915be054c62b951b044715bc3dc4203825602ec29b85f711c2319482390e1004212741569225081602bc0a98c570d7a3baa0d7d09b03323d945d78bff1812305c3af8c11044204ac05d887107220f2c1e483bf165a2d2c5b38d43062e06bc9bd8bd511b6339a0d7c87127160e4409585f711c2438c3fe94af0a8e1484294862f28860e3c11d826b18f61d6a0cccc0904463ffa09ac0bb18ca0cd4a708135003a1ca415787e919060b643db81990ac2513c9478202826b4ac40d78134844709d4111458f81760ccca3f858f1bde0dbc1b4818f093628dc68282570362171a2c7d47f10a2261427392ef113e1ef43db858f20f5139e0f8825686d3214419980bb1bde0dbc0c78fb92aca118c4fc8813059a139c3dd422398220da443482210f2e1e2c2dc947f256217dc1118815113a227c409892d1fe9088e3cb878b28fe21443c8812b105239bc4c282230f7a4d743db482989361fa22dcc36910d208843c88c1718121e5c3c5875d0a6204ac5f985b90ff61ffc400877f1732126c19d87e925623e9c485477f975e2d2c5b383a517fe350c18b83e9082e3fbc95b89751a6211bc67f898f0b5609cc80f914c8b732ebc110879716962d9c1d2878b17fe350c1b488690f22305c18b8c090eba04ac5f98a79288e1f142dc802f256e105c7f7846f08da25d46988e8f131e20bc25e81cd0d3916e618b885d146e014411d909712a625444aa8d2d13de27f439b875b1e5220ba1b4cee7182104860238120844308847528221181222dc33888a70ffa3ffa110c5b904420da445d886f10d60f6c3ce4369817604ac2dc822106d23e6c5d78c1717862ffc3b98bf3165a192446685f7126e141c4148a0311da4ea438386770d8630442db91211cf6438c26d87568a0f17dc09580bb0f7e4dbc2838813102a008473a89071cf6448473b8acf254e1a8c7d68e8325b9141e9b787bf025602ec283877f0bee24f21b4cbf317862cb4324937b17aa0da452095fc926f04ac00387fb017617dc28386a32a8224dc49ec5970b1a39dc31287b51f5a1c9c04249378256001c3fd80bb0eff09949488d988b7316e48ca8bae8b73305c5e1812b17e602ec53c8c09126e4dec5ea863b0efe16e45ff95fd1b722b8c65a87c313b21c523bfcc09178604ac5f98c17017624dc5ea937b119a24f45e1863b0ed22ffcafe95491b722b8c4e187c31d1e48ec3bf493d895e04ac49e4937926e304249ec8d91ffd24de2dc892b9256070c393872901b124ae4958d99120e1c7a495c12b01760994890806f0b1a55043da948b102639d401080fd191116e6257812b11b2426a110c221169604ac59685b9175e3e6c1d8812b17e62f0c3248c170f02233405d8c0908be19dc9bd8901224224ac27694a88b7325f460842218f1a206c596822117aa04ac05d937b035a2ebc5f9800303b22d9c8da89c7196a25e44ec83690daa04545c0802f082e387a110c12b0f1a206c0d6887110d60f2445b82210b720da2110c12b0f1a21c41ea8b6707922e040d6881b1f362ebc4f188f51b8e2e641108c109263022c24f948c924b1c8c3008e8292471c8c26e874e8feb0cdc96147dd8a9218a23e8c18503611d4639080bd0ea1060e20a841d0b2a00bc24d8d4b0306341238dc46907d9116e06380cf0e3507de0aa845a8247011c18581f70245170e6ea8ded167114be94e852f0b861ed23a2c52d1e2d1bee35a8cf48d431acc6fe86a126c2491c51746cd8e6e13b42ba44758d6637f435082a509550f4e428862284a3013c1e990b5184507de49185e08297052c001c00317bd067e8b6899113fa3922001c93100062f94457893c80cb22447848c9e80072f7c498897d033e2f840328b3d17420c5c0018bdb0f8224c4095887704a22f6452e81f7178e4dec7158a211446289474788ed11ea380476485d70a8611d458f45438762389c366914b226210bc2b382ed034d11d6498812b17b2067c5f0800317b61f040fb8e2b144a23d450f87b100ca2cf45d080ab16b20f5c5ee8d11040a11d46f7836b16e60cd4525447580ca2cf40018bdb1742067c5f080ab16b22f742a1833308e9150e498812b17b2067c5f0800317b61f040fb8e2b143e1ec40328b3d174202ac5ac83d710ee2f74688820504a228847478e010ff62f7c1b780e10a860f0e39483c283ef019459e800317b62e840cf8be101562d644988bdf10ee04ac37d8ab301ca0f5c02a8871007615248df836f155618a44c281f719191bee0328b3d00062f6c0cf8be101562d6418b893117be1f040958bd9163e1b3420a841d046600ba366d60f10f91ac619a8fa9082a1cd4102836b06e2273407380850d6236c479c43b787a222ec1db419f97be019459e86cd16b224dc5d0800317b613045f28931116e04ac5ec8809114e067c017849b2a49067e1d28215157630844b78677140225fc0cf46cd926222dca5a8d3b16e5172e3e091a728f912160c2851c83830f14685848503823a6a2c8c7c124a109f620a844728223c42128c065167a000c5ed876517b901de19d8fa90bee1d34871852b0a8e040c378808b0932250a032cbdd0b2201945da894f1132400a032c59117ba) (ReplayFast.packedGroup 6 0x2a7c59288d917ed0e7e07a81410d1200349ed819527fa1e4c42f860902222e9c5ee8b5f10361b1c91a40f5832a3acc0a0800d10be18249ed819502222f74363868927fa2e9c1df8333168603d43c288d91f1249cc8fc8b25177649f471381cf0762011c079839e81eb0504006885f27b6065434493fd17ee348c1df86090eba1e445dd8df30c7613ec07a83a28153287c50c8a23138224e447686130caa389c88c80a901a106569ed8141001a18243448195077e044400186c707863c6c40f937887870efc1998877042601546918d3b0f3a235426280a30e763e8a168d2b1282509f65aa80cd1635065613e8a2311da287c4e087b1032a4f6c0a0800d0c121a2408880030ff21b1c71182d1001a0f2c438875d10be2d0c5af900d17ee1f0471b427da7b6050400688770d1221fc13e900111aa41ac95e427d8282003434488770c1221fc20a93db0222000c3638a9303be4af46de91b528b626f474d89391ca106569ed8141001a1a241e48f1b032a09f48658141001a182408880030d8e1a2467283879c46276c4e082d190be3be213ec8770c1200346bb8111070e381493c4195801a182451188ed032a35dc08890cb091e388a0caca2311da287c4e0800d0c12044400187f9032a1b1c8da8e2316a909065b78ef716ed055e5a78dbd16d905060a0800d05a209040ab86810c120504076899910ee09f4b17414182822d6c12081570c1202ec7e783c3035a26645d18c6d24aa4e1c5ba43c38282055c1208bed06af02ec1ab414182ae09043c58bed017a1c843a881410e9e089c8b88fa284fb198c46a42418d022fbc0ab860910ee2fa43e086dd0eba1e5c59f811117d654347e786ab242e2dd41df82411746060c18b887b1e3e287c3fd8bed0f6251fc6888851040a37bc1b4844704fa0f0c51b871785ee095a120c3bf066622ec66f806920020902355c60902222fa45f58fcf2a1a1aaca6246dd97d218240888beb2a1a53143048fcf1a461aae3408bef0f82055c5ad86dd143e30f44418ba308461aaa36ecb5b0f623e2c9c38b3e8d57025401746818c1204440ab879119c221dc9c68681094a2cfc43883bf16b60f2c6368b2127162e8c435860900063f3c0bb8a1f138225cc30b869509da081410a91bb1ab62fa2340c1570f223384168800c8c2b182408845a38222000a0abc1572c720d6c5fa40959afa22ec1e28ed5012a342c2e28e9882af18245d1815716b6168c3608c6d0222182444b80028b4718240ab861517de168c45b94ef1be61baa2d1c60910ee00344308b75094a37ca0abc5a30c1204445f580030d022fbc34f81572989168e5d1860902222fac0018fcf0d02253c5db8be917de1d8c304872f14c222dc6d58b3f1a7e2c843609581008e0ec46dc89c3107a1f2c3e689a900ba168a30acba3176e18245ad861517d21cbc3b98c3d0f82536a30acbeb0c2a2364a6246818d062edc304868117d21cbc87e46818c2a1a0c5db881f167e0f5c2c18a83143e21fcaab8415066a55ec1b5822723911856b1c8bf50c122c843608681167e18545f54663ac722fd4355943d0cc51aae45d906c8d3f58e400646638c121b04331468181762f643048fcf176e3b045f4816d17e206b45d1881f11862d6a30ac571017618243608fcf176e3b045f486630c2a5312331cb2101762f643048b5b11860d6c5d1461584be2c8405d8fcf077e02041d18069146e08145d195571aaa4b02306c97d29a50cae93d806b06550e76235839d26e6047430a825d0c1918561ce846b26e604742608c3e8c1f2d8cac58e708c1b28a433c93a913b6270477b8e1a8b7344949b844c7818219e4681923f005e105419a8f2f06e20814431834286b32d6c5b18b1316aa2d5c5ae82218cf230e477b4031a56a2cfcb0b8974802f0474110801700622314437812b20860d64260879c806316e4018804316c100c630688c521021a0200bc0170c1e0474110812b098200c467285b90d5604ac006802f082e11c412e8f2310be2c945a18dbb1a6a403a018c60f002e047411085b9118a00c4263812b001a00bc20b84af0b72231430a8bcb2b6234c44c790ff16824fcca4446158256003473c802f0256003420b834708e2231443783910c2a3d9c1e48fd90cc62cea30ac8c510de0e442dc812b0c2a410c41d4615918a21bc2dc812b001a25dc6988cc7131e218487f86150792285c58a4615955e2ce2018c60f002e00bc20b811d044216e446284c117f6076c5df865b00622f4438b8a1712ea317c82093f3168d005e08e812b001a005c7dd811d118a088430a84c127e61e741ac4443908e110c0e0468196f604ac02b460f8c1e45d40c0460f8256176ea2d800c8b7313041bf42218442047219ec12b05b339e4006422183024f7c09586dd001907864e9860f00cd06be27e868082bb176c02e89ba811317e44278a4f094a438c04487570226241c28491671b42513c0f0815d27f502268908e770d3e0ccc0444155ab6a33b208ec11d281100de2fb8857208e143401b81550fed034e3c58ced271a034c3a3411d981204747ff4199866a1c9411393b10ea235ac456411d835e0664110812b17e602ec0018cab1eca2cb45d78f9b05b2305c438839107924e2c1df8b4b16ce17cc9bd8bd50c7e3db48da80cd0d86271c2a3892f11ea0cf408e9371203e03cc2348415082e0e3c7a28b9885b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c1875d07ae03d405d81410c1238ac50f89c1068e04dc34481e50c2e034448b891d123216ac2ce8309084a3c440398267177502a6005814101ea02ec00191ad0b42175c01786890c1238ac50c89390caa051c86e8a1f0f6218fc39c80a90a7236bc30c89b8815303d405d81410c1238ac50f87b10e72270400783470d1202a448b80d10c2e135c39a820d0cca26c2054c73913721cd426b820d0c5501ce7c493ec8017003c07a943d005e050408a800f068e03d405d80030d1206e471187010c8e175c07d8a1f1432270449c86110ca607943448a191272194c50f89c10c22135c86e8cf70eb21a2450c89390caa051c3298a1f1382184426b80730e5a1a2450c89390ca6287c4e0861109ae33dc48f800b015208341e140fb805e04dc07a80bb0006182443b898b1bae03ea0dcc9db13b2270467789410c2221ec69095610ca613b43df85550c95045607a88b71a4e03d40078dab116e04dc05d80030282045469f802f0e3206e44be8d57101239f47ed8e75114e11a417982f9217e1efc2398863091e2c920dcc00f01ea36ac09b80bb000605040dc80a10876218c5fb8b4319622eea247d373174d11ce09b8fdb005e03d405d800302821a2443b8b6d16662c545b792831922073c9b98e35143e289423786c5125223d409142a996223fec59b400f891e003c09b80f50176000c44c81410d120aa45bc84c5174e36f4216839325e628845118a25164a3a3c47688f506ba38146bb8b4307de1b7c0e3847309fe0d5c60144ff8d122eecb188c410c76191c36b44c581ea25f460142a9826e03d443191cd026e292400780f502821a2471e815716da287c5108a23085a0d7470289c112e63a3c4768b7d211e2ccc1a7876b062e08445bd835716de1fbc31d92d50e2a37aa007c13701ea0504247800f055222ec9f684c510c62df471e8b6d1bfe02ac5b795d9166513160a08c05174e37fc05592f317762d0caec8b248553003c24780f50176000c0a082a917ee30144a38dff0f82287c5dd87b12c3e17744e542a981ea04dc05d80030282218c5bb8b7d1bfe09545b782152c3e2cca007c13701ea02ec45b8d27055246544be800f01424554431843a855303d408a88b7091e050434481371a4e0aa44e08a1f1b7a31840ab42a98c120904154886319921faa253ceff0ce239d440b448f826e427a228ced10ca6135c49084fe888f2c6c6ff8b2286b3170c3e08bb924762d02103c6891cda388a0f2c4d7133d05be20a80bb0006060c6f78205078504de1ba80f50176000c0a0813704ea079436a88b719c206543c887191a7605bc01741e581ea09d409b81e50176000c0a086890c1221dc103938706b20efc6918d3b07461d7410283c303062164a3f858f2a7a4ac21e1cbab174a09545d3435981ea02ec001814106b22eac5d28ba716a62cdc10a825486b303d405d800302821a241ac8a1f1442288c51289c11d1e23b447a87f91df20f0c21692f3233251c458843c38d122c4c5988a4516ba18fc0e7876b062e1f0402687090a8620aa1accf4110fe36f496693dc840f03d413a813703ca02ec00181410d1218248fc839f040e0f0c1ac82a91a9a05da1e1c3c910e203d405d800302821a240c1923f143e270430980c1285622ac13c8c9725de040c3fe84a10a5a0cfa103c0f504ea04dc0f2879d1a46081a1cfcbab174a37fc5ce420781ea02ec0018609040e0d645a9420782821a2430482a9040e409c4e387c111ea4f748cc416f8bce05ba103c0f50176050434486090552270450f8e2a826f03d48ca80ff0796182480081371be60e849588c2d04fe40c209bc0f5200222dc6bb83cb10e2465407f81e52bb2081c42e8ee9026e41f41a2889d0c6d081e07a88b70eba0504344800702a202845108e8f29fd079607a81e5232a23620f2c0f5040e07943c58f891eca0efc1e483571751079610380f50c1221dc1cf83c30676328c0f283bf01dd0f0e22387211dce25f405d83c310d203bc75385e709250f0e39080bd0785111e39080bd0f1a08dc1e1d5190ea10e7e10380f504ea2ea2103c0f50c12081c1c880ef073e076405183c2873f0504304820707223e248fc84af037203d405d80030d1221dc2f3839f0f1a377422888c313822c9c30880bd0dd1081e07a81410c12111c103863f0d8256f41ab8b26888f03d430481d9077e028c07783c392161c8c7534207828212bc0dc80f50d12182443b82070676126c982823700a20e7c3c583570786214427984ed0c22270450f8f98878703d424d833b0176000c0a0868900c63a342a387230d8639d408180bf071e04f417b86551cca2b7a1cfc33b01ea02ec0018609020e328c5b088c3164d08de24d833b07923c6c25380ef071208dc7464207828212bc0dc837501ea02ec3448609005e530450f8a23138223b410383c90f1a3c6c9eb8c211e4a08143a84207895e050434480f50176530450f89c10c1200bc001816f06ae3c920dcc35d01e905be3048e091ba621dc24994bd0d12530450f8a23144a270449488ed11ea05bc67b861125aa0a2c36284ef02462c4c61090932a121b820b7c68902de423471a4195916e06e476a416f8d1218240bb842d1eda225c50f8a19189e2c4458d80c7138224e4108820725aa05bc30840f582821a24304800d27b6065442f93fd01ea0e7c0888ba717ba2d7c5a186c71eda) (ReplayFast.packedGroup 6 0x3401786bf21fe2c4202dc61500061a0c005800902560034379805b002a325443895bd072202a45988b5316c60c5c5b087211d1a00bca6094bd08e20ed2068c0cd175205dc50f89c1247a190c5de40a98012016c09588710722441c341800d10be2c94066819d2c2a0cec6518e0a80b7234c654400b8c12168c43b80090256002c06993e50c12016c07695d90f16193c34185370152530443d87bf19e2035c72b40a9801204ac00688770c12002c9f280ed01a64e1c02d95d909a2287c4b9886116da2c542168af680e700240958a9280b73474109400b80124c9c43b86090012002c08880030d0604ac006805b2b722a4ca2d8dbd085a287c4b993872bb23ab470f81de80b721dc304800900160444001868302560034549800f22ea516c6de8a1f12e628cc6bb8b2917f62d1c10a8694801f0604004400b825634749938212801304dc08a8ee1001e04dc07a81410d1221dc004800b03b201cc31d8dff1c36016a039cbb916de37fc514400b81ea01cc4be800900161b0c0a08115001e04dc05d80030d12182443b80a9073e1e742c18fdb0d82111c02d81cf1ff600bc119841510fe034451288f5233102a64be80bd0e4202a409a92b110ae4f043188acf09b6192a09ac721003a089c19b8fad223601b47dc8e1907ae0daa054c72123920abcb0387b705fe096a039c13729a50026007813701ea50f4635800f01ea50f400586c329f634740a08115026e1a24004887f144a23d403994cd0f163f6c3f387210ea20ce442b407382821a2407a800910fe287c4e08a2511ea2554007943d00161b0ca7d8d1d022a04dc0548613018201cc8cc8bf716ee4f445a083d70ed60e6c1218a5306dd01ce344887f143e288474787b10f82177403986f901a20e44734836e81a31a2443f8a211d1e01cc3e08a2511ea182443b84bd07de208c7bf40a98d1221fc51288f514423a3c37b86f500e62ddc9e88b41073612f2039c7c10bba3b241724009801e002c36194fb1a3a050407a80bb00061b243628115026e21dc20a841d086210bc01792f100e600244a387c10bba287c5108a250f62270474788f519c602a431f86f522e604d47e240a98f821a24309804d018214e435d836d0b5620c441583910df20bb425d400981ea04dc007811500161b0c20e802f29f6105497880731a3a050443b8b7716820e6c0548a65001102a636194fb25e201cc5bb8bf71a3a2d04121876b287a4f4431f86f5164604d41eb836b105e0814a8f40739a3a5334492878b00a24ca429580210332478c6244009801e002c36194fb082a03d420e802f25e204540a0868910ee002403986130c220304276837106da0f5c92b8b230f161fd411784f311ee3124a028f4280e700242178431001e03d4a1e8d1d0a62050405d800300161b2436281371386271c4e08cff11ea287c76885390b5601cc25893ed299a2c545928b1102e21dac343407381520f5c03940a9962a3f6cafa4009883a00bc2178431082a003c07a943d00161b0ca7d8d1d028202ec00186c9026e1a2408481cf1fb600244e38cb5138223d44ec8a1f0e1221ec34e88252bea12ec5bb8b7b08d236dc6514009801e347407a943d026e04247ed80510282073c2178431083a14c405d800300161b2436286890c26184406284ed001227444a088f513b21c242e4869d0aa657d43c58b7680131a240048a2311da1c242eb859d03ca2e1a004c6891da2167429c85af126a36bc004855d2421002e0a080f50176000c34480d10c7e002c29880a91c4e073c4ed89d91c6a27046778941086210bc67b8611128e1142005c0d10212003c005833501ea0edc0a081150176000c30481b9173a0e7c5d4820719461054958861d281a46ca0dcc14101a218fc084800f00160cd407a83b7022a04dc05d80030d12389c0e789db13b238d44e0895519de105430980c1098e3cbc5bc8b331ad22dba068c0d1026e074206bc6e725610346007800b066a050408a813701ea02ec001887707ae02a406881b901ae251c3e08a211d1e09c4aec81351e160b967398b32826b0f5c1db87fb026a001a138c68918ea26ba0dcc68910ee14c431d831d1c45035e06880a9001e160c3ae83d71a7e002c19a80f5076e045409b80bb000605045dc95d901ae105489d836b130a102c37188a1133606c46b640d796ee2fdc5a0824307364f4453283e90d1221dc43f8bf9143e288450c8a25026a27044aa8e8f127223d43fd82710caa20ac968804b121a1a3a068c00f07ae002c19a80f5076e050409b80bb00061a244ce94cd2c06249402a806d23ca035c113836b082a081c43f8a1912722ef432980bd0aaa2baa054c00f001603d41db813718d5002e0a08115001e0d1c09b80f50176000c344802f001618ec31f943d01521f043e487c703a2160c068898b2ac253345ce40d1943e28643d889c1127206e4329865521ba051c2ce8587123a268406886050c2d074658a80fb90c62c92054c00f01ea002ca1e81410c7e00bc09b86890c1202a48fc8b151632347463e8b10815303d405d8003005e050434486091c56286449c8655028a051c86e8a2311da28847478a1f13821ec48d6800b0c7e18ec00783470b061d740dc8309084a03ec05491730e0a20c435d82e503a1109634483090af2175c30b8eab10620344172891b0bc10c262d085ad1d5506e669b8a5481f7)) (q (ReplayFast.packedGroup 6 0x7445998d1d0f2e2d3c216820f16f6028c3fd881510263c3c01085c90ba2065c2a582490a421d6a051c00916e2347455f8b4f10ee17dc10180a30c49074605d8b7302562dd40048b7126fe2df44a38a2511ea28847478a1f0f621f045b6887701563c2c80f8b4f0ff6001c358928283834654756416382c64fac60741639bfa0b3416986fb0d6a070405d81d1280e303c4048163263a13a46ce41d18ffa07263348c7083834d6490741b9893e1274010880f0faa31c42de87b907f222420cec82104ce066e25a819b0979066628b8b5680b7016c00b409d979a002460488af021205c45fb8ba7180a34fc667900110de2d7c5a185dd16f2420c1c8879d0a6202744c889fd03321fec723889b0ec106665d38317179a002460488af025602ec6018f0b0f7e224480984151de212d444d82bd057d02765af8b4317ee08545d38a690f6225544b98cd729ba02746809059087105c65d38c0502562fac05d8bdd14d206645e680090cf230244578743000e067459295892a022d0cb188bbb062e48ec31d89fd140627044aa897311da236469f86130c220a2c3238b7916be031c06784f709de0e4c35386e10bca05c4135419d801202ec0958c09115e1d0c0038bdd17d619e4602906d04ba2eec5a189ff275106665d38c0502562fac0ce8b25033222bc433906d000e2eec0dc93a913ba3a3c91d825d168506e64578677111e3684449419982562fac05d8bdd181219f40cc419d974e30140958beb01762f7444c80911c0a2d7c5a181c1181206740dc867d1b7a1b7c5dd8a211446176474788ed0e0248ec32386c905da1b5a0e0ce05168602445af8ba7180a04ac5f59501115e1fc4433963120022e440038b79082e4c4c62041b9974e02445af8e0516860e94602812b17d602ec5ee8c090cfa36f42168a1f144228944b98e8f11ea0fbc37f819d1776454c91d87bf000e1c8408a85d315ad067609580911c0a132a0ccc12b17d602ec6048009179a06643248bbb201a17dc438909d0a26397488992ad1f261a8c35e872517124bac4038231214106660958beb039e30140048bcd03321c0c38493a90d8617244428bbb0bee32244b39113255a1c94a484199980a00245e689db13b227744aa89a719de3a3c6de8b5f180604ac5f58721017a1d048d58bbb1686176475a415197ee00245e6886f199e34e41eb8b430e262d7a0a0ca67026f0e84958406384c6188c0318624826b03d443b84a527b5018e2cb86bd030e318a016c0030bb62ea445b8ba71dce375a001cba714a203d45d188771756516c5d880bb000633440318ba50786251c3e0875f137208545108a19166e3a3c49c8135173a17647268deb09f213c440087ff005904d69c38dd680c703d40048b9f068e018cade84d301ea516c5d8806300122e7c1a3813511b239da031cb6d026e516c5d880f5026a018a09bc391072a3e1c59b413580122e7c5d481158a2a143428985f7017603e439088570a5e00fa031c009173e17dc05d8877174633441a386210c4a444413286a30182166c62a961500c652f207ac12b001a016ca2d40d7ab7a04ac7c4906d27160bc2068c2af1e72315c25540a38182528202dc12b001a3efc02d850b17ee04ac00680a3270e0bd49938c048147142c02d8bf7007a0d1c051815b192a233c008875d10de3b4c5a18d0f12ea085427682b6814700f402d80a31996056a051c03d00b60cf4051850b17ee04ac006834710ee2d0c17a8d8112d630143df80d110a215f2068c33b1f52028c46790011d1a11dc35486ad25ca4a446c582a70c4a433c209841109320b4c0eb861a81471a5ca3091630bf219cc9ff405b82565874095800d10be060401e93e5025600341a38877180a2d0c002802f00b600046014005800a096202dc69728c217e43e7928900c6057a01ec12b002b0034007c0091e41002e2168a1f12e64d0c1d387b11f16289447a87630e6628346f284f1042e083c3158969007a14e2004c00b0012016c1bf80d700b60054005800f0eba32cc6c1400f801204ac00680d70016432c8e386430c120444001800f0d06028c50f89c101a249e2051c6090222000c00a83bf001204ac006800b2196028c429923f082a356493c40d7802a207c05187230e4a003c1df890a814700540049065014502a61b9836b06564f02051c6090b46002c02d800906fe028c095800d0152287c4e0927900160024095800d0d0603468e38d07219502a634180150016016c004837f014648fc0a89561082a3a0c11990d32561028e007800b00b600241bf800902560034a2d86090222000c00a83bf014602a4677898b286600ba054c0150c120efc005805b103e0e8c1028009025600344a9885f068501ce01086d92b89016e00a8009119e34ec00740158016016c0078015001204ac006860910ee044400191c721962a4c34180cd0c8655bc4e08a1f1cc636f491f802f28b6105446981c080b7003c00580092002233c1bf4015801204ac9ed805b0f1a1e1430a800300160024379860910ee00548ba837f0bce01cc0548493067657ba054c7850d06002c0bb8a1f138202a45948bbf019a190c30940a982ee289447a8a211d1e287c4b9842d0f1a1e143ae868300160024095800d01520cec65182c525a2034436f8317249a11e423d882f097a1f1c5de8b270b9e072455c40d181a22c42054c0090256) (ReplayFast.packedGroup 6 0x1c2022c0df10e900de56b88ad0f6e100c2fb87b70f6a228c0ff8acf0a1a02dc31c401f826a2e040518fbd170604ac5ba80bb16e62de45bb80371666007c45d943d169e085412a8b7d08022dea00fcfbd170602ec5b9812b16ea04d45c0867d01462de401b8b3316ee1d94022801f162a2db40e88197039e2dbc5be8649116e2dec518886f1aae086c36192831c6904d67de8b83006e011400f88af10de04d41f08a9716f504d60a780448147028c9ed411b90e217dc73b862506ca0c62076c0510f163e2428980d30a9e0f842fb8529023620d2051c045003e00dc028812b01462dbc3c5851326fe50b2051c0a306ba00dc5998b79170204ac5ba80bb16e619f400f8b1516fa35a48e68b6c8147011400f803700a2019c2db84591065019e43b8017098217cc289845915021882022c045006e2dc40048b8101462db44638066814701145b8801f162a002400b8b750c7e2e042608b7d02220f345bc80371666117c5b7878b2106068a022cb7716f62de401b8b3316e200245c084c116fa1dac00f8b15002e2dd431f8111079a2dcc52480a3095e03b4075885f1706011445786c30d921b1492c88a502ea11a4180908926e218dc4c88521138227c430886130eb613d4062852281db00dc00f8f9f16662dc40048b15002e04441e68b4f2b2a085446d40a396da25f49ed404596e62dd401b8b33003e2c541e68f6d1c4e2d3c4ec89e301d6250447a8b6b0caa4dc41f5901e806f00dc5ba812b1d5900de01b80450cee1bcc076801f0706028c2db40458de605fc5c0803701462dbc0ab8b4f008a04d20abc6f302fe00dc0518b81133a3acc5bb819716f9028e07685f71702007c78d87971a3a2d3c09a80bb01464274289880704c901165b6817f1702007c58a8b4f02ae01145118ce111da4ea45be417f870603b20a7c8c71ff903b600f8b1516e204440048b731702005c5ba83cd01da2db40a78b6f02fe2d3c7b686c7200505fe5b881110012005c1e680ed16da04bc659414f96e204440048017079a03b45b6812f170213045be8b75003e2c549ed93a9115e276c6fc89c12b2904be0048b8109822df400b8b75003e2c543c6879716de30e412040eda39a4f6a022c79716de1e4c5be878d16ee007c58a8b6d00b62dd40cb81cf0c9217645c093db01760e0c5b880cd09f60f34617403787b63aec756401f803e2d3c07681c116d9007e01b804510d2007c072884d01222dcc5bb812f0e1a2de43c8803b111a2df41b78b811d5a0814095825516e904be00f809116ee039401b80450eba1e4c2b58b7d01be4a1431286770f0613b44dc8b8081db12bc01b804510d203b43c687931e362ddc5be8b7900b62dd40cb8b81115e217c5c140ed895e00dc022886901da3e243c28b7900b63b945be8b6f16ea17648478b33095e29245c088d5085a02ec5b9867d1b7a28845128e8f11ea239c18986d314fe06743e381cd0acd03b6599803716ee03b45c080ab16fa22dc9ed4045803e011443840ed9dca00de00f8ff9199e34fc4358b6d16662d3c01b8b6f0f2241b45be8b7716f602ac5c08d2b003e33ec01b8b6f16f241b45bb8d3f169e333c59982151ff22db443580ed0eba2dac5bd8d411fde30a43df8975111e1dc462f847510a21b3201bc01f199e21ac01b8b81098214c43ce886716f500de29880ed16ea007c69f8b4f199e2ccc7fc8b6d10d621dc097878516fa2dec390814f1132001401b802e829f1e145be8b3316da2e0c28189490cfa36f436f8a2108d23a3c72388e6825f03b45ba8d3f169e333c5998ff916da2ddc7df8b83017632ec5b940ed9a7e2d3c7fc805b16d9007e00f886f16e200247728b8080cf1f845bd401f96e200245c084c116fa005c5ba8a4907220f5c1ee83df169e2db4599831702222dcc1e693db115e007c5bb906d0fc22dbc00387810c76239c4fe8a0316f227044aa88ed21261844a84828b0c8e13dc27786e10a4609aa00fcb7100122e049ed88af02220f745b684c116fa0f7c5998317002e0f5c5a78391042a1dd400f8b6b082e067c3df953e803f1cb45b8800917024f6c45783df0982499c5b88009170213045be83df16661dd41eb8b4f042a4f6c4578111002e0f341ee8b6d062e0e445ba8109149214c45bc801f00ce1cdc4f589ed1a5a331c4ad89fb1136185c13987fb019e012c415905111f61f142b340678eea085418b84f509fa019c4a9898f04e6012c47c88fd0c560d4c063897512ee317c3018587121a0734215817e80cf13f427a8d2d00ce180c22d401f8eea085411e909712a634b4698801f0e690116615814f17020f7c59983dd16da0f5c5a781d716fa02ac5bb80451e9204bc0768a43034a3f8a097c3d703ae0a3c022c3df16660f5c5a783dd16da053c5c081d716fa02ac5bb831716e610b41c88b750cfa21fc50f8a2112aa3a3c0ec85f3008a04bc6bd820516f21dac13941d996da2ccc5be831716de1fbc3c08deb000e1efc1f8880c829f420c9ed40ed81da354c289814e83af13045c08cc916662dcc475887110d62db41c883d7119e2d3c5ba867d12da075c10a8b7683af08148088b7a832f1cb45b78b6d00122dc443b881d0f821dcc75680bb16e619f44a38e4d1446001c47693a912562c52051c0bb16e604ac5ba8b7726fe2df44a38a211d1e287c4f887b10f822db458a8b791a4a1ddc12a8ec709da))) (q (q (ReplayFast.packedGroup 6 0x14ca075c5f7066a3ea400090e11d063a5429980bf036e03ac07880f9054e0fe430540f98dc61ee499a927481e31c7c91340eb8f661b8c93a858d0b16189a068c0f51525025605d808d801a0004007c861003d000619d800f000217e404680951f52438c0af851d19fa008204ac84f00030cec000849b012a0f2434d960b07120344a4681b100d606142af40d18002126c19d809507920e24031800e812b000424d800f067603440758095115e27a40cb8dfd1a5617140eb844b2aba004a04ac0eb01a2000424d809502560cec35180f1032603e49778d0503623eba078c49b06762b7c6a5818703621c5c1c740eb81a200040ca849b012a04ac007833b03b21a8c07880eb01f2352c35b818707f903e60c9846681d7000424d833b25de03ac68240f19e721ca41578c8c81a3000424d8095067608dc07c80f110523ce42e382af0e3e06145088d052a360342078c00f00020cec07c8fa9046e126c04a80df01ba328ca3f80f081f3003c19d812d130603e408184e1224103e6000800f067608dc24d80951a0a03e41c4412d8002065424d833b025a0e3c18f8f451d3e061435b83fc825b000411b849b012a003c19d80eb146e4bbc07cc3cb01e3098c77540eb83f2068c7a240dd81be15fa000c00f01ba00041c1811c81bb000408e801701ba03c407c84c10f3a441c15b800f0676260c075872b09c239da07cc00f0676260c06f82b101d613049c3823504b601ac07c872b18ba0c8a07cc44b0fc60a9c16e829f065d03c6000811d001e03ac0788001023a003c06e82b1002e236448740dd801e0cec06e85f718e503760078001023a0e0c07c800f0676000408e81d901d60b6406e9619283e08e206ec72901b903e6007833b03fa2b5a05bc11d098217740968bf70ed62d0203bc58d1f29000600083c51a1600340078e7900c717dc19d8fa921c2040a000c00f0676000405b887700ee235480082d91f5217dc435874d21c2129469d879d0a56151c03184990de101de16c8877001e0cec7d480f9033215f43948077034a143c3ab41a5801e03e443b81990afa1ca4428833b1f5200040d285751ced01de00780f910ee06642be872900ed069600782e70f220f2c9c5828c80ef003c19d8fa9000221dc03b875704c9066605b800f06763ea443b80010fae01dc535826481f302dc0008877001e0efc173819901f21f5c93a92088333003c19d8fa910a214cc0e140f9801e0cec4c1885711fe121ca6481a51a0902de43b800f06760b6407c87210afa260c05b82272021060e5a98b3116262d54090c649024102d65ad8be9167e25ac5d14001801e45d443b80f5016a56f40c1800116c1060eade83bf1a461cec46e800e816f003c19d80f911fe260c05b85a6816b003c8ba80f5016a2d740c185f728fe2fe20c1cb5d12264e1c0ad40b5816a1cb400785f71d1a060c8ba8913119e4c9c8008e7707664a420c1c00f0bee147c8ba815b0bd6004c24b805b15264bbc58382f7034902d68ba85da801f003c05a8014801f02d408e80090222003c095809509364dec5cf819517a20b1451288f505ca2d5c0cc818329b10b960048b9f17922cec055842d179623644ef42c5801236f443f818316ad005600a811c835304740048bce832f22bc76a40b590ee005c15880eb001e04440cb88d9016a06a43c58042816b02d41588877002e065c46c80eb09820444006895912650afe5cf8b3b17a22f245d9845f1639065e0cb80b505b1065e15f8877002e03ac260800f02220b140cb8e8d21c21c9c2a381030e9a14ac172808b0932056474f42e590ee005c00986f1115e39fa0cbc4c103fe4ac41578241299213340cb823710310b163f18c4504720b1442892b10c020abc06e8f3929922b7c1c2852b0c6e3ecc21942c5988a310c19d8e8d21c21c9c3d4815308210afe15b800f10ee005c1588df301d602d49f0800c821f1c9c485400f801e21dc00b810f046e0b649c382b781d6041c74690e10e4e040ca59874c846f22bc2d880b4801f0474004800f032a253c5e6400f823a0024007812b1e45003e08e8009001e2f2c5e887c102224dec43d8a1f14461ec44768f23023a00245e4811126f6003c5e587c1189a2e7c1e4833b09362f347638f1b268a2ecc9d48418801f2194007823704e1003e007811c8563231c22140b5898222bc05a426184c24c0c3958982852700bc5cb428f88d6371c866940a84e3003460e425b9bfa028a099d07d02650966199838b262a49f2128c5671c2909263e98d2e84871f4c39087b71d021ed48ea884484831ca4657423daab231ba119c5170ffa03fc9e74231866a0ef424d85571a9606c41c4422f8a56008210dc723117106e640488b10372229a109c8b51cfa39ac47242078c5a5562101c5d7223d00e645f80391cea20448dc4039917e470401c41ffa5620abc24341e595be29bc1568e7483b31ad435041d7836a24c209bc1372061074608286388147037c15880a2808b037c158804483830ef4686940d1289069619d8a6d03471f44209419fa95a0e3a04cc2ad054e026401085611e0a0a4a020c04104a2202a0cec735069221f2049c78f0125065e19d82fb05fe147420587d1071d05fe417882b058616042b34157a4d231c43fe414f8176052a09acc0b01762f7206ec3412a7502de3dd87b71f6216fc72940a381be1884311850f01ba) (ReplayFast.packedGroup 6 0x2c92068c00109820474068878501ea0d7400694ab27b60014000802f11b2348c5af811ba45e05244c740f581a20d744a740d780120014000802f173e2f2459d8111176628043b78d03143e288c5128929134e23b447a8863003e37cc58e86c10762011c29281c502450346260811d001201540028001005e03445cf8bc9167604445e68bb3179628046818a1f125225cc7f7886316ae007cae983bf04b22c74079812081a3130408e8055000a0004017886501a256cc06b8ba717d62d0c5928bbb0762192407a8271026a22dc7fd8d3b003d03d60e783b1000200bc89e90c1132219dc494890081af035c43788b7129d035e06883bf01450346260811d000a0004a5e80d116b62d7c95080bb0296218c45b8cad003e21bc50f83cb1a1e24a48c280f303050346260811d00aa0014000802f005a05244c780d110de22dc006847110be3efc0bd922e81a3130408e802d10ca034400f83e1014e218433b827110c622dc058815081a3000401784c1023a0524493802d000a0f2c68784ed230a03cc02d80d701a22d0c59281211775035e5a08b2302422ee2068c375000200bc8bf95531a3222dc773405b97d62cfc8bf8be8800b001401ec03d002d0016095800501a2244c9ed4005800a034468e881f02b5001607a811b02563394002805b16610016000802f002e046c095800d01ae001483040f581ae03d40c0411b81ae04ac006800f002e03d40168b5281eb17dc1998d23077e209a06bc15b002e21dc095800d0002034406b945b0a360e6c1d8801f03be0ccc706818901ca4c9416b88f30c51035e06b8001005e005c095800d28b6339420e84710a36164493c40d1802e04ac06840d7802e372407a80d7213d02c609580bb000225f42fb815301620e0c05e85b70d46046c09495410322187c35e8e770b1a3eb4299872725b9046e3c68115023502f61c18e051255029e2fb86232242029c2db40b1800217dc0ac8721017a045456b8f930c4a1d540fa8a0f185202c20acc5f702a61e748418871125604a41f0955f0a65054e0958d57116e202473e8243114e17dc73a82f905e6379c85f8f931b15038e5e68bf70012038c0b8401390c60272000c013000204fea67801e825b1b0408e937b00120afc5e641298bee2a14312851909b604fa075c7010e0617644a540e38982047203ac7bf0aaa384a009c075002604740048001011b3dbc00f4013811a22bc44d8013057a22a2059cb9f0cf22e8a051c863003d004e4098012812b188c31285090d7901d603a8095000217dc87080a30166038c0a9812c81c717dc7c9806b00da1c9c282850d09ba136c09f948b0c6a18c4a4c80e3276e0cfc07e85c50de102ce05185f721c201d404a80b300e22a140758129025b411c71882ea825317dc05180b300e22a1403a8001003e3ea439385090ac60cd43a2948b2606008407e8c89057a4a4a075c0af1f521c9c2b184088167028c2fb90e1012a0a9c05986211dd603ac429904709ba514a059c0950bee028c092844b054e01bc00080b3235e214c82394531896365c27186bd0c6a18c42d481bb0e1621ba059c0950bee028c092843f08961114153806f21c201d41ff8fa90166056435e871f02590496153840b081e214c82394531896138c11f40a38bee438403a80950002007c3d1815f0f4e1e946d089831d060bac20780a300e2310c6c58fe305aa04740928677025213ac31285290182433c0ad892b0d462a4c32f8c89032a06eca6541298bee141426d815b0c62197c35141258bee1884775850509b6433c0ad86350c6204a409282bd0e7e21ba051c06b15360b2a03ac09500021fa406f8075054e0ab40518853208e03c40af80711f26136c19f8187801e00320afc59b054503c63da8c310ac63e4c03840dd8c423e542cd858d0f69028e04a87e900ea0a9c0008fa901e2037405185b681e30254078840d0fd2037c03a82a7032601c45428075012a1fa41538dfd023a03c42068677082a037c7d48001003e030429980d91d6e35f454983e303bd03c603a80950fd2037c7d482a702a602bc542807080eb02543f480750166214caea904681673ea40af841280eb02543f480b300ea03ae7d480af082501d603a80950fd2037c42990470f7a137431040758166025454d80eb00e203c416d8c431b163f8c205840f10a606c403a8c6e81e31fa44ab87b724ea4d8422088530e4e02bc75b40b381e202cc075c59b0b1a1ee2059c09501e22a6c3f480df01664dd4220840b12ae411c6c580ea81e302543f480df0c4502ce04a87e901be01c405982eb263a31dc075cdd90c4902ce04a80710f2a214c7ae83d30d7a04ac096409580020254202840703663ea4059815f015e260c0a980eb01e20f4c0cb818718861acc0f98222832f025420380b3080a3ea40578983000206cc07580f107a6054c0af819703e604ac35e8561266a1ee20cbc00100264f6a07cc56f14c616343134095812a02ce2fb90e0812b02cc04a800101be03ac07c8fa90e4e100c25480f10f7a1374271856922423e4c3128e7b0c6a17f400986f10e1653a2009c49f093a004a07cc0df05d6395c046849f093a008407c88a1032e5244644419791c2070a07cc08d01f2226a0cad2550059061e4578d2a825b034408e40f981d6000425480f081d7000400f848b00ad02ce19a8fa901d610f41bc91b30166)) (q (ReplayFast.packedGroup 6 0xefc042833300023c6c7c4812304b251fc082837b277d02160028001005e04749bd8009173e10746818a2511ea3c6c438879129b101de03b8d1d0bee02ac0588085022a4f6a058c07701563474a3f40ab8f163972042c09100ee02149e094fb0a52181c637408580ee17dc7d68045000a3ea42998625010a02c4351933d0176044c05540b180024c8c30540859dca2a5a03bc09100ee13041c185f700863eb43ce947f025221c4aaf808480ef01dc0008091000a21bc4358d3b07aa02c4068800d0f3a43640fb80f3029501de002807711aa56ec07580d080ef01dc1df80b080ef22dc0028121000221c403b879d0452087c06f813b0c4a188c89785972a82487a09dc3610cdd01de05d800102761c84113874b29e2037c03b86208243000409081511bde02c20a9d0850e3d054607380bb00023ee41af84631f5227e416684ab0109048646f836f06e621540a94091800a00041eb812102a22acc43880e5012221bc457803b00aa0a242b5837301be054e7dc85f0807703941eb8871000a2acc000803b0a9246f41b793250c51054609080bb02960f5c02c80050002054488b8f892bb235dc69f88af013a04749bd800917961f0412a818b040a0da4a3f4151824251ec000802f0176052c02c8005023a4dec0048bcd173e29645d9841d1a06287c5108a1914461ec4747897f11da160c06b875d0f26207c6bb82e117963444a0d91730f8237943fd87ff1bd6054438286c30d9222b42f286bb08d2257c0a190ab07e905460e6856c825f0394667856b0f06037c9424121800200340028d611f7d04264278bcf177a052c33c95d681e7047402c867d1fb6007c0028001005e282415485e91a0502d608e8009000a0004017948f1f2d02ae00288d510d501664328005174604bc5ad80b5167e04845f78beb10be09c4079805902120f841d8803102a204740558bed06ae2fa20a8c0f3016a0164084812f07c200144328beb10be09c44578ee717d904be07983bf000a1baa090c005016a1a7c08ad37f01a103ce002869f00b200145d180b5167e0ec4000802f022a21bc2fb88b7115e2fbc08e841d01e62fa4055859117da2d6ca3f876c81e7045400285f7016a01640848f8917d6016c431801f01e62fb208ac0051792042e004926f023903ce43885a528fd02d600280b50d3d03ae00283832c2102d607580b500b200145d180f3017603ac00280b517d201640848ba3000200bc08e8009083a2f244388f1b0eba1e4c5f5850717de218c43e801f143e1ec43998d1109da3542079c89917d204241c188af20062f244368bb70d822fac3ae80f323d236e4a9a8c6c81e70e0c5e488af0f7e223c5f686771dce218c09740eb800a0f2490b801e816b097c02c8109000a2e8c000802f10ca1cb412e878d023a002420e8bc910e256f46598391003e1db45ad814912f6263c4308dc704e202ec4b08a1f1432212c4b9897f06a20fb4085837710c6092a02cc005164201644328beb10be09c44579001014502ce18b8e8480b301640028b21023a00245e48ba3000200bc1ef8e05199258445f481db17d638e43e08a1f0f623b1c27680b301ca0aec1d440b3800a00245e495d9176e38145f487c117d600040178ba31c72287c3d88ec709e213b440d875d1bca344450c897f0176052c66783df14c22d6c301820f0d5e502c234876d099e4ac42ba903301fe3cea02cc005164204740048bc90dd60f2c88380b300b201540bd40598eba00143c88f8903b6016405a40b3a20e00140008ab301ca383402a8595264a1f7202dc5e7000a03d473b8863230a007c079805b005a2e8a02dc0f510c6007c0688005006200040178bef168e076c5df8b630242249c0a4811d115e0542023c0d1000a0e442f388d90f3a21c2018c0bb029603d402a8005006205ec05988af023a016c5988b5b16aa2c4c33e8d68806302ec07a80d12c6200140008df3025a1b044578ee7000e01e43df80311e6e3a840234079800a0004a9f405b800200bc08e841d1cee13b40689631000a01e44c789fb01d6045449b835900b503ae00287e6816703440a84047826a00b405d814b01ea03440028df3025a22bc7738007008e2cc45aa8b1316ae19e422f40478176052c000802f082e33a44ef84690cf232e492c80cd04fa03ac4ff8b10805b02ec0a580f501a258c40028a5117562cdc5ce8b530bb200b408e88af20023b9c0a890050bce001c3608b9f0166011c8da80cd00660fdc4b889c304221b1436481cb1d1e26a4186918682a321bc43588e90f3904d607a894f00aa0014ae983bf01a202ec091812d0bee21c43ce873d1d4d048e1df926e81eb034402a8005000200bc5d38beb168630145dd85d9062e03d40a8815316be574c0918b2513b627f41d89371039e19241718a8b06160b04237847125f24bdc4fb817d026a1b146ae4153800a2d0c5f58ba7000200bc20b83a5203e0fbc6ef8b2482a303d400280d1180a2facb188001005e26444c7899312e63a3c620800702462d7c769814911b2010c08e412392aa24a407a8bbb168600145f58ba701a20154ae983bf164a0d0c1d881cf0c92011ca9340f5977600140688c0516862fac5d39631000200bc43294d1001e09c40b8879d17ee03d44c8898f132625cc6778e8f29ba38e46208583023a1fec59289d51d9503d618b8001005e403c8988b5f0b06) (ReplayFast.packedGroup 6 0x18946758519028e13543658bf68017001c0008003003e0044017802d006211acb12800b10de41b41f08d7700262d7c5fb8e911685004e00180a28017001c0168003003e002c00980312c4a0004017846b0bee02ec0a5801100b20014457811d01e6427ca5e867d2c2a35dc26586df01822d0431285dd276500c60018c61003d004e001801f18c200b400580bb0296000c00f8011000e00c408e88af10de004c1f040318006007c000802f08d600440038059001219f45e88b570dbe2cea016c0590002002c44c9003000e0474a5e80bb029632b451288f50f2e000c00f80051036218c3d7400b830e000e0088007000200bc0018009023a002c9c3802d001a25644e4885f16be2e9c5fb8b432956105c1d280b2805b002c00186090222002408e8011000e001400088af20da3b9c24a400b80b2001c432804301ea011c005885f04e200c4016400b8006182402c8005008637cc8fc8007008e04440a5867900220004005802e8087000c004811d04ba0f2430481110022001c0028001016222bc033400b8c1e076a001c003179a016c00580030022001c02c8001005e2d7c5d38171082e010c59281cf074e01dc1e4938710e22eec3ae807880ef0fbc69a8ed2808717dc008910700ee010c3ce405b800600440028001001a52ac01d910711b20f2c03b80eb0f3900ee0038b5f00220014000802f245e26444c78973029204741c1805101ea17cc769400b8006004460240038022001c02c8001005e000c29881070076253c05d814b0086016c5d581db16c6562c5388bd1070656f408e850717f6002c656405b929e00ec00180070ed201e45ab805b173d01e62988007020e010c05d814b002201641c195bd023a141c49b8e4c80b7016400185d90a62001c083803b129e010c05d8005000200bc58e805b115e04749bd814913b20b8a02dc059000614c400381070076253c0218b1d039e47e42ec80bb00220014000962f1796016c033c0791dce2c2a02dc059000a04749bd87c123bd010e1e480ff185a40c413f886e8077253c0018531000e011c0088059005a00c46bb805b17a1000e008886510be09c40428067015a001c02180770bce00ec5a98003023a22bc7738ba88087219442f8271010a010c033403b8176052c0088007000a000401785f700ee01442f9803b023a22bc77381010d6a0c8ca2182610c4a13b45fc8b6122fe2d1201dc011000e01640028001005e52f433e8cad144a23d48cc875f0f8226e427686250182326c01d408590ca217c13880bb02960044003805907923c6c5d98bbf070621c4ade811d0eba2ee433e89b909da39dc05e8bbc80ef0014883817b0a8a38fa033c011000e2e745df80470061010e02188af1dce2f3a021c00716ae2e7c59d83a50022000408e8bcf06ae364a01dcb31203e2c4a008c0110076010c9ed83c901d5010e002803b001a130408e8007000200bc021885f27b652ac5af91070235010e3c880d080774dfc670879301a10046260811d0012001c0028001005e21945ab811126f62f345cf8d03143e25cc42f8271116e00ec0428b1d074e0d74008883a807722dc260811d00120004017835d29de55c45e5400780ce0f5c003911719920342003c067000e010c446803a8087019c69f804300ee002479f811c800f019c2c1808d008606a4003808d00ce001469f8df31dc9001e3ae878d00ce35dc02c8043011a04440a58091000e00040178ba9012a00343638db3145a23b40844095a8f6019a048c007023a4dbc0048e4d1765023603383d7000a2acc43880e5109a0154144856b025e0ea41b980df2782464404a4067808601640028001005e019c04683d50156001c048884f029602c405a838310e20474283875d175219f425f952c816b010c5e7808d0156024403383d5021602c607580b081573acc0464091811a0f5403380530f1a49cc148408d80ce03d403381350145019e0468d1d04de023403384c126fe03b4088808480cf014404680430122019ca80832c8123024405d814b01e62ea2048c0050f560cb2046c043180602440a5808d001204740518123129d0246021884e811b010c02c80050002193c0518d1d00ee34ec691875d0f22253c457811d26de19f40b78881143e28943d888f523321cd4399820509da37bc7dc826480ef2f3c021c0770086007c7b780910086007c02c808d0c7e03ea046c077022202340488043010a02ac77288730222021443b80b702963b942608001003e4f6c2cc80b50d864964452817508d2167c43186c30222052c02c8679174e2d0c53480e3180a2c94624937103d226444c989c11d1e184c3088e01019603143e286d0816b016433c8001005e028c5d38b43180a2c94a6885b91c4d0236021801f18c2024403b81110296010c00f80fb011a007c000802f00b20e7443180f4811b01dc021808c810b047405a80091b59010e000802f00ee04440a5809100b2001404291f90086130408e937b00122f345cf8b1d01ae10740e78dab1c6a03a6363800c8087021400080770222024402c8005008602c40748ee7115e04740049561173e2c745e88bb32532288c47682e281d319dcae4937a816304440a58059001a03a40584043810a0ccc03b8111012200143909605008604b2074c6791e4102c602c81110296003436393791e4102ae000878b01d1021604880770222)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac01c8421175a22c40e78c1b1fd200c401288490f0e1e247d28b49076200ec5b280370dde1bb424490a6806f00044048bf100722eb40178b2b039e1f4c39084211162306c05d8fe90f6a00c401288490f0e2b3c456803727ee4c84318849f03fe122201dc42d02d2481471a402580021f4c4048721084222c460d8039175a009417782c91cea0ca4456824908d22d9493183a702d100c605d85890b66210c01d402f8e4220243e987b5004a00bc3c380bb007200c42c485b30077248c2b7403190920bbc1648329009e15442a9852b14c500be0008bf10e4220243e987b501762f048ea8031005e18ec5e985f701ba29ec2dd8c86806300943e988091162025c422402f803e00b6000949a804b1f4c0b9401f800200e45d6880901762f045f88ee71162306c7f4801f115a29bc8198b9717a6107443f8a1f1382184427693210649007e0008ee71162306c1ba8039175a226453a86c31cea22843d682df0a2e2d245b2926310fe38d41d2801f143e07340e3898f13b225cc81687010b9a16ac03e85391312107c2418310802f00044049157175a00945f8801717823b9c07f863b068a2f4c8198e750dda22843d68c07254e2b3c28b8b4929162d943df87d31a822ff200bc001004a20248ab80bb1dce03fc0a088b1068a2d2460d852b0a523fa43fe9443115a145c1c790231cea2d9417b839108663084390904c800b00045b288b11012455c60d9263017600947f4887f143224e450f8973003e27644c78bad17e229d440e814b1656005c00283a7039e372c361846d189e37442bb8652804b22f4256401f800202ec677814905260d347f4887e802f00048ab80bb029622b453788a508d22e5c45e8004802b1c8c26f8754802705b4004401184f20a1c51b400f8f6e02643da400d855a125c093400b800243aa004c001181d001e54c814b02da00160008bf1175a2cac5b28c1b074e4dca001c8510b3e4a9c31c40018022000c005800920ca0f44002853110e250f4159800d00022134003879d0112003a000c01f00223014001800b001241945f582b3023a50f400683d110e217dc0098005029619f4601801500021df41328b2502be40ec4ec8cef128e4e0c5fb873d0eaa089c16840158006002c00482b307a221c42fb801120ca0014298806f00d6113c35192850b6e2014ac6879c8003007c001800b00120acc008800507a221c460185f70a62000400a866b0c3e1e7489781c30ad6550496e40158006002c00482b3023a419400f8beb0cfa004460285f7002600149428eeb164a039c81d807113b21454677894717ed004e001800b07a20004361801310e250f400686c701ee052a008c0031b2a002a004c00900064b140048003232a0052004c00300160f440088009023a1304463808708a6005c91080a90e924a3200bc03d0006002c0088009023a130400b897d048d005e005803d00060044004811d010e020c0c34011979a253c01680028017002c0088111000623447fc80050a622e54437886b27fa53d448180a68023002c0008017002203dc01288c10cba1de2012c017005e002c00080bb001a044400880f71e02000c0b380050a6200947df808901fe2b9a017c00b02220014298800302aa45dc5534017909e002a008c00b017600340018871078a3efa005c00b0022000c00b802d92fa2f3a00bc00b1e46004600986f3029600142988003000200bc008800d0d8e005c1e293df27fa21c408e867d003e2d7c60281490bb2276481d8705164a06fc07f8e3f206604e42e0805505022e144f086f0803f00444a74017803e004402b4013800621940098beb2c7209c44318275003d004e095800d014a000a005c009002e002c5f5894f0012005c1ad80028017002408e800b000a18ec0a586790006231c26080170c12004c4be9195194a019400f841510c603ec5af80cd072e32e2009c009023a1824001800b035a231c3f08ca5027d002e0a586790006002408e88c7002e1824002800d0d8e002c93c8f6b0fc2004c7fc83868027002432d811c8017003436380050cf2002408e84c11dee32d44ec8e2319c90016002800b003e09d4001400b800a002c0014005800a00347df800327be0052002c0050022003442f8013030e00b400182b3271a41943d5950d001a29a46028bf7168600ec000802f0902000c159811d0f820f44438875d161e00c44fd8c5f14421a3489b842708fe200c352403b80064e3460280130566047483287ab17ee1f040c383d110e21d74a86802d001a00045878a2b0062317c5108947029603dc8e986c3107100c600183d110e21d7401683cf00a234cc39a8733040a13b48a38def2242164c261854d149a3412009c02d00064e34009800301a60092016c00307b63c6a012ca93023a00340018001005e27247df885f0a360f145fb910d0b95004e19080028023000c13a860c801725f4a674005800600144be8bbc800f17dc00183d1146a039c438873d141e213a002d0cb0019000e001801f10c6004c0058011000e01640028111179a03d4142814b0cf2381404e80e9135d004e0188003003e218c001801f000200bc235800b002603d4702803a8027001c5af800b01ea0164001801f07260004017841708d617dc304800b10ca0e0c08e8149131e218485e84b704e202ec0a5867d195a495450f8a19004a03044b9897f150a) (ReplayFast.packedGroup 6 0x438c06d40a1800a04840508c10823719ec08d4123829e238405b87fd04b622b43f18e75290e0a8407a87270f6d04864588157043a39d208ed2b103fe314c79c411b8cfe1aea08ac16d0085044e73a8105020618c42968020822320ac2c0882e82172e2c13480208213119417e851681db1c9c076400f8482003a083c06b25bd040632786bc81f7193c35c401b8c9e006a00cc64f003103e632783fc81ef193c2b940f58c9e15ba079c64f02c903c62ff814a81db17ec0784027804e05fa075c77b23c100fe42a803e81d317ec19140e382da00ba05dc0bb0461038606f857481bb20dc38e402980521b4206dcb8b2701035e2468da281ab1c9c3a240d38776093a068c3b91669032e1dd93e6817b19e477b4099855e026205bc6b3231102d60b6806e816705b403c40b181fe0e849589031185a2e2c1298d9b01620be418088532886138c3de40b181fe0f1c1c540af80b201dc01b9187008d02b607f8d9a800300040b140ab80021eb2054c00103d9029e000864c814b000432240a380024e9204fc0011a2502760008324812f000497d4095800246a2048c00124c502360008d78811300043364087800250e2042c0012291020e0008fa480fb00041f3407980022d2203bc00117e101be0008a7480cf00045d6405b80022dfa02cc0011829015e0008c1a809b000446b404780022f02022c00117a5010e0008b6480830004595403b80021e8201bc001180d00c60008798805f00045fe402580021e6a00fc0011849005e42d8bea801b470c6198af2800b05b40024007800219140a08640800b0004003802f043200c401280bb0296207460d8bfd1fd200dc01e8ee7001a2e5c02080050076005c00f400d800e2024537800d1ce901060008037000e2e5c01e8ee7000a1eb48194037800202ec10c802f18363fa40128bfd17e2001c01888090296207401b8b971a06107450f8a19144a27044bf88f500822f0477b8bd300862dfc235903707da2cac14b8de70ef9010e2fb8fad01760eec1998fa9020614cc05f838906da06cc37e40418002306c7f48bf1172e340c51288f5095e00ec2fb80411f5a2cac02290370d464c8c5bf83bb0666509c09d836c807700042988bf1172e340c51188ed143e270450c8c0714ea12bc5e993e302821914595828b009a184491e81cf1c4e13d406580c5013e1c2436289b504a216ac3158299041a091448440378002202401b86c3008500de0008809006e0cd425380bb043200bc60d8fe9008602ec0a58e7500720ab491284150f7204f443f85551d5e195a003c001006e00bc10c88090176052c01d808f01161224a368007115a1b0c02382ad12ae1edc3dc841510a61c9c2aa9225027a02bc07c937b0cae2454511816d10fe306a023c001043215c40008007017620240128219005e00c401d88ad0d8600f402380590a2e229c0478037011651b4244816d18362e5c5a48b2b1a0610740e78a23144a38d447688f50c8a3e9402b8fc71516011439385c9060a1d3435188490a7e0aaa02cc0011ace0004257800b2982287c4b9816d17fa552c5cb4047800202ec0a58219005e016c33e90ea800f000401d808f006e2024045946d091200c4257802f043202ec234849d277612841fd88530e4e15bc7dc85891aca2284319955929220f941b680068077202473a88ad0076011c3fe803c808f000401b8031095e0094404852b0b7616d43cf87b910920b24465403b8002202473a803b008729bc9f1403b8076202473a8031095e010c40488ad005e086401880bb02961ff402c80470c71016601b8031095e202442892b1090e1ed415285b31195011e23480ff02da011a01dc001101239d44568469006e00bc10c8031095e009405d879f00761ca412087b7148e010c3fe929500b203fc1be83a3000d011e0008b4916560ec40234059915a35b43fe40439cea22b48448344807739d49588630806f0004021803b02da301c9f18001006e2e5c0128bfd0fb21f5c6c587bf006212bc10c880900b2005c5b2801f1a8205045a440658a5614a43fe88e280b303fc77380bb0a2e0ef407084650666228456987bd253a18e441f92b08077000401790eb000202ec0a58025043200c43df803700b6016401e8ee70086362c0b5881d007619f450f8a23144a270447688f502da29d45fe8b97180e2cac002841d039e0ccc25c8ad70c8a2f4c38187091d520a2c02686c5013e09444da83070b55016e000857080b300dc54c880908d222b437786ed091200f4773804302da015e7538004808f00045f88c1b172e4dcc59540438002010c77393e28087202410c802f006212bc6c5803710a2214c3948727008e010c37688ad280e01560818632808f02ec8f186ef029a22b405f846901aa036c0034043800200bc8758001004221043d487270e52214c42887d91b161efc0188025101200f42508103024e0c0c974816d17fa301c5a4876512d62d9406d8371030a02fa01ec00127c500ee95d8f41171900de0008d8b101200dc9f140399cea22847a8403794de07942428e74806300040b68039175900be40481b911621f549708df1006211540178ccc806322c497080310faa06e440480bb0326117416982cd03924c743938d9d26a500c63ea88b1037220243f688912572415c017c8a70b1a4b4a012c21902da000439088090fa61ed405d8bf1005e)) (q (ReplayFast.packedGroup 6 0x16400f802d018a008c04283a70166010401489a513b2050402385d901421c22014c16d011a006408a806700460e9c0208085016600040a7802f011e01dc0168045196a02f40a0804680470004046814f003204540b68067005e023c03b801f005a011433c802912a6263c4ec89fb014e01dc02c814f0cf2191c033828b006e031403786bb0132008c2c38567008223f413386cf015e012c0a08079042a09ca062c7c309fa33040d740998c06085c2148ed8804719e40e780cd006608844b88dd1042a008a014c08d0002053c00c811502da019c017808f00ee016400f802d006e011433c8d2d196a34c4301808b21261844372811900521efc004834f03d2105420b82930676126c6a58adf0136026414b871f0f6a07bc393823b033d029e067842b1971028627d80eb0bb22b8c478408f811a05b401e807f9426002202ad0790119006600c800102da0114046803d00fe029403b80ff0a2e042431d87fd1cea35b40234019811a015401e80130fb6006202ac08d029e00040b6804500ce01bc1a3802f00fe01dc33c803d024201540508059003e00dc14980091dce0064621888902d6155c053804100f203144ed89d90f6227044df8a5f0e6a184c104808e818b0ec418b81cf0cf20a2c38480c51c023f2450281eb26f903162eb880104ce1a7420d8a5f1a52407a05dc9c11209029e1dd833306da029ca1340b79162129a053c0c1040a576a03fc16d011a02dc0044073811a000445993890ab204ec03f84a3014e178c03940b7916610da040c3bb045a02042328a1c81430ccc04680010892126c05d80c4811f028404740718fb6223c64e81930e421edc3da82cd18f201c2045c6852889018e3dd80f505ae4c32030c72126c21134288806101f2171a02dc21503c100fe088815d105d0006046816d0002002409a811b00b500060b68063011a000400987db0e422b5c070806300261c840468ad70bee022c0b8816d00ce000402c80b7029e0a4c3ed804300b630a407680d90d6611d401f9559296503660b8816d00ce022c021808d029e018c0008059002602dc149805b01da30a43908ad70bee1f6c7aa8eeb1de203640ad803f159e51aa05bc7210fb617dc175850d01e6035401d85f5016e588c7aa856326c103b6235841700ee011c2ec80410106043a070d4430a1a03cc096803a816f1c843ed814f1bfa1acc15381072afa0cc428680f480c702340b68157007a05b4045808d022a019c03183a5074e01e4095804080c705b402c803d0116023408a806700c60a4c20b817100ee053c00985f71dce02dc4c789d920b6046c07090331c7e04a441682bd09ca2b3c54780ec823717dc8718123057a390438f40e180ee01040e7806f008e020c0b781cf2752046c25e40b7807a023400981710116053c08a816d00ce00bc0318293003e17dc8718037082e34b4698893f1fde0d441a78079018204ac020918d1b9603844ca8125016e0b7c73a81130c6504960a29530816f00bc107805900de02dc398870f0b5618ac293855b1221038669880411b96105c8c68077039e00bc1a7820f06a2030402c8d2d00de416c25e80b70f861cc438786bb0c56149c2ad84d8816f00bc2fb8e3b0e6501f6236916e80d70a5c38d40638bee023403180b711c201f49b08c5321c2096c03587e30249018e04680131a564384031882d01c204bc68d84db0dda0802097c23d0c620af461840f7806a1c24383867f01ed0386695882d21c244840708f931bfa222c06a8c530249018e04680130116018c01e40f78ace058a03ec0b726c223849ad814f02be03dc0b490470a0a14a4275406389363a3419d90e100c63ea4803838f00fa094c0978e7520ba29ba0b8c171011905ce2c5936082e322cc62c416f8b9a1b14383408b82da00f40048a970116222400c808c811700f40048a97011a05bc4438019811600620b7d54301ce3baa0b4c8e12aba314c73a949e82cf17dc942416580a600c414a41638d9217920afc7f302b701c46fe8623031e2252049c0930011052e0ea814a82b30ab440a87b682af00140044155a77a27620a8c213001105366968cef0339052e07e8f7a828f075471780fd05b6565c0de404f809e1e3c2a9413f8ed61d9c03c413b8ffa4e2209cc5ed143504d64318036825f510c08193cd1cea18e2096c5f70eaa3a341158dfd112a0d9c313412b815640ca094ce3f296240ca000c8b1132e0004505410f839e43947ea828f132a19447a940f38e4614343a740e3a562081c31940c588924a04686940d06da0dc41dd8984817f0eac02040a18d16577201ac1cd038e00d2034c1430069015605087bf022a0154034808b0025023e0628028811712849e3808b011e0ccc0a7881528da122442b87270206242c1c782f725021ee407a806d0b1a03cc44a8363017d01a625093c70116023c3df936f102a3b9c7e6946d0db6013403483b9021e0c9a02ac0a1022a015400580e30f82049e0b6805880ab1efc00980199cea0ccc0a78ee7003217dc7d490e30a66040c05f83f30c7206cc3fe849b113e16ec079806b1e0d00665098ee71cea23bc199814f00aa204c38f889f14ae28fc08283890776139c12b81c1003a1ca40fc87bb01ea01b40f3801902a5015673a8333115a29bc3fe805510a2121c95887b5148e0a942b08071285e544a02ac33321c6215c393805481b7) (ReplayFast.packedGroup 6 0xcec79c803925e2093412b8f850041006e046814f02da006403b867d000a003c01e804300360a4c0a48c21023e27ec10280c1009d01560a7816d003201dc33e8491000609dc812839905ee07ec7e68815064e1b0c03a87bc809f1c8401b80590bee2b5c85c80470ed2013a026c3051bd5006e0b6800902da010c04685f7029e006403b867d001e00dc02c8e570a1a006c02683af007642e4890819101d1013602085f71cae143406a84d50e42122c304814f003201dc33e872d00de024c02385d90ed2020c02a87fb0e3e0af4726804d0f7e1f2410d874f040a0a0c1438c4f082a10d4264805d037e06ac4d187090c7214044ed85211f9501560a7867d18ca22b401086c302b240ec3df8154803717dc72b850d216e3e4c0608fe32c2a105400d404f8e421244a21850d04362e3c31387530f7e3f8c01d8deb031a0f048a1404d8f8e1754755404b8cc2004a016c3c11ec2004c248802d1cea093200dc72102b2122c08e8e75115a2b2c38f40038922053c1ec800f000603fc8358277015a33cc9e98e7521224eb426d81d5037a1adc00a8acf1e96006c325813100da09ec0a34049875a02fc021401180320a4c0218041240e0112002c16d011a00440048005003d00460b6808d00220024002801700673b9c01e401182da01dc046802f002a002400c814f0cfa010c00280590f82251c4dc8a1f144228643d8897300223a3c4bf89391c6e1cd403c820f0bee13b400280590032053c33e804300de00dc01e812b092233cc02084d501aa3d5c01682930146108c061862b0cce1a4429c8965040615e417482670342194a016c33b245a035ca40400180020402011c0010129002e000800a8033000402b40178002013200ac00f02da00bc02180590112007c00a803d00020e4402b8045029e1a0c01780370f8226e443d809d143e1ec44e08d111f160d2c03c923d002e019c1d38041015604da00bc4910006133c34c80a5256214a4642401580b2000402b8045029e1a0c01b87c1008626e443d8a1f0f6227046888f8b070201e4051803d002a02446cf40158002122c02b814f008a48f41e080131ec20b3c0528e751ae1004610b916c801f05b40ab808c800f10d434980cf2c2900060b6800102a20232001c0ff0006052c573822e80070e849588c2c8003000c011808d000e282c4cb81930032053c00080fb016e3bc2001c023011a001c505899703261f9445880191192363402a8ef305ae04e436d9389021a000c06e8c5a800f003c011808d029e00040088007008a005403b80a50c7603fc0238141002e1f6c390802c802f0024003c011001e008c046814f0002005c50987db0e420294320800701fe00b6025852900ca14ac19381f903e215942ef80298b1603d200bc00f000219d400ac01100e6003a008c02d001e000400880170c7a3c4a008c01100460064046814f11664c2c7788029002202344599389021a166473340118032003c011808d029e000400880a50c8219d43ed872102b239d407185ef003a090457581ff023a1c7c7c78c5301ea112c22680fd0b8e162c6ba831b0c6e543c02781328023008c04688b31b9d003e046816d02ae00040b6804500ce008c396808d0032045443b8059007a016c00987db0e42003c0088953131e26944ec89fb002a0ad403082c3057201c40338315056a01dc0a786790c8e0a4c0318417006e32e403e84b500660d3c0638469008225bc024907700f20f1c035406182da019c02c88770002023400c80230e5a00f402d80130fb61c8403b800f0022263c4d289d913f6005415a814f008a254c08a8293006e0184038c391010a0e9c059804100d71c8407f80ef07420504055947925b9018618a86790c8e018c20b8cb900fa12d406680c708d20104024829b04160b1c1a74049862a02a426a944301fe4d141c78079027e08ec108826a802b053c08a8067008a01dc1498061082e19e402c806f002a115c2eb85850af64bdc3808611037e073c36189bd00823b9c07f897f1272196409e81530f6e01ac456401580ce011403b829300c2018c01b867900b201bc0248085074e02cc02080150d3a1c24259814110621d7404b404980ee19e4323806700c6105c0378cb900fa033434e85ab008203dc36988f900f20504024804709ee1da429e4061882e19e40e6808b019e050c05d4015806e0164033830f100205040574011811a006408a816d00ce00f402d80770026003c1498417029e008c3ed8001008a19e465a8d31128218448da84ed0082192c2ef85551f1e0814329834f0d860e4404280b301fe013c0779478801f008c39087db011a000419d849b19463d74007844d00221d3c6ba93f715d64ac2008c08d00461f6c390800f09360cec7ae80150032053c008803b00c201ec52b400f8676352c04d871f001d018e145812512fe275a02dc08d02da01fa00ac02308c2177c39087db011a0cec24d8857002a016c79c817315d5016e05c838f254a0c9a014c7db0e4201c429a937710260b340314023811a0064000808f02da008c0ab8077008a18ec02380a5005e019c08a8059003e00a44a9803d028203fc03c8085042a0c5c135800904760194025c345057a18da014c03700ee011431d8047014a019c08a8d2d007a050402d8078804705b4046815702da00bc01b808d029e023c03b8001008a19e40338019022a))) (q (q (ReplayFast.packedGroup 5 0x12840274005801e05b4002800782da002401e808d0096008c39080ef000d008e016800f02da002c046814f059e01dc33e8491009a00bc00f8947144626e447684ed00460094005802d02da053c33e80ff020a0104028871f115a1b0c317903b0a9e011a011c02d0016003c0b6801f005e02340a782cf00ee19f44dc84ed009a124402580432612133c08180232562035201ccfe325ca0124314402d801e049a014c0330059009e0138020803b00e424d8ed524d6018438f81b50b8d004639080111d1a4ac40ff801d00ca00a4575400181020002032d2530001018e3ef800080c33cf4000405fa0aa000202ec0d30001016e0f1800080b3077400040578196000202ad3a10001013e9e38000809b337c000404b87720002024c0e70001010e199800080730cd4000403387760002016c0010bee0ccc47087fd099e4f1c0898388804f00040858d6e80470004a4080d08037000436d80e519b61df40b38e7b08fa136c35493c12ab214640ee933d0076089200cc0010a260394889862901be1f7c02f87f4802b08cc000401181e21c84003cea7000300f40b68037001e016400c80010122019c0468115029e006c00a804502ee287c4b980110db6008c0038391074e03bc818804080471b6c09f81371b760102003c16d0012023400886db0de6003c000816d00320454033814f003601140bb8a2511ea28847478a1f12e61a0c02c8091000e36ec6278041016201e418b86df097a066c23481d3115a24ec3fd8026803705b4046801100121b6c66d81050bee3f3406d401182da003c0008005811a005c7738008800305b4000803d01120b3c00440038db6147c9c040018022001401e808d072205b400080450036000c38880550011006e0b680770032053c33e8005007a010c0208049236a01e44e0802d143e021a000c005007a0044046839101de05b403b8019029e19f401b800f00b2010c0258293029226944ec8001008e17643b480090e42328c86f94430a1a006c0018041010640ec38486c3022e008c29d871f0a42074200dc00f007640a2000c16d003201dc046814f0cfa001401e8011072203bc0258087143e25cc0218293084642e42898093018244847c9807906aa000402482050b360582008c16d00ee0064046814f0cfa003c0028059008600bc00f87c11372053427689fb02da010c017800f00b2053c00c803704aa085403c82050f82007c00a8005007a0e440018011008e01340b24011800a00f424883910d32133c06f826c800b05b40468005053a0022002c16d001200140b68077011a00f4248814f00860064019872100aa010400d8045014a48740088415005a) (ReplayFast.packedGroup 4 0x1bcc003806700060024390805d00f20c5c01b813f0086023465187c70f921efc0a7800d008a1a0c4c58a2114322894747893911ea004c0b6800b016a00b44178067083a053c29880ef002a0e44020914b00fa12d42b3803f034e16843294013805a002c05a86830ff61ffc40087b50aaa4e7c32981a100d10036016816d011a000c021800700ce016c00c851300f2010418b83b1001a004c0048ca300be00e40314013801e002c0b6814f00ce01dc00b867d039e006c14980130e42007200dc16d0016019c20e88792a5900360b687bf0012018c6514003801e002c016816d000e007c0178089029e0034010800300f200143e080670db6150400d82930082107468a83b10b221fec938402182da002c016802f008a02741c64003801e05b40448023000a0034018804300b217dc029805700050036007816d001600b40138079004a02240a7802f0f82007c0038067002a014400680450d0621ec4dc8a2109da3a3c7bc8552801b05b40138079001a022436d85f70bd6147c3fe802124b60022006c00f005a02d40b6800b000e019c18b8089029e00dc017885f0f82007c03b80170cfa251c0068a21144a3a3c47a94590eee3b243fd87ff0bae027c935803508d20a4c20e84b8804f05b40448005004600cc02180150052009c251802a8047)) (q (ReplayFast.packedGroup 2 0xc0218ca3001e0234002800300024ac401d8054800f05b4004800300860322002c16d0012002c016816d000a001c033808d029e00340228683002221ec5108e8f000600dc390805d00f251643fd81790086328c36d80ef091222b41be8d6e802305b400187bf0012004c00882928027002c016816d000a) (ReplayFast.packedGroup 0 0xf40b68009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h107 h108 h115 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3830,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1462,Z4152,Z1462,Z1462⟩,(R u121 (R u107 Z2104 107) 121)⟩,⟨⟨(R u71 Z302 71),(R (R Z3182 u61 61) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z3939,Z987,Z987⟩,Z1550,Z2334⟩,⟨⟨(R u107 Z513 107),Z3373,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1156 71),Z4007,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1718,(R Z2456 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3591,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,Z4075,Z1360,Z1360⟩,(R u6 Z1921 6),Z2666⟩⟩,⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z875,Z3877,Z875,Z875⟩,Z1487,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3247,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3955,Z1034,Z1034⟩,Z1578,Z2361⟩,⟨⟨Z552,Z3424,Z552,Z552⟩,⟨Z1198,Z4024,Z1198,Z1198⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,(R u7 Z1962 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3905,Z905,Z905⟩,Z1510,Z2237⟩,⟨⟨Z421,Z3300,Z421,Z421⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1615,Z2381⟩,⟨⟨Z584,Z3479,Z584,Z584⟩,⟨(R u121 Z1260 121),Z4041,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1829,Z2573⟩,⟨⟨Z742,Z3710,Z742,Z742⟩,⟨Z1406,Z4110,Z1406,Z1406⟩,(R u71 Z2002 71),Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u59 (R u57 Z3012 57) 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3923,Z952,Z952⟩,Z1530,Z2307⟩,⟨⟨Z459,Z3321,Z459,Z459⟩,⟨(R u7 Z1113 7),Z3989,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1676 65),Z2418⟩,⟨⟨(R Z627 u69 69),Z3521,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,(R Z4058 u53 53),Z1303,Z1303⟩,Z1881,Z2649⟩,⟨⟨Z787,Z3763,Z787,Z787⟩,⟨Z1422,Z4136,Z1422,Z1422⟩,Z2039,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2834,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3859,Z849,Z849⟩,⟨Z1471,(R Z4156 u115 115),Z1471,Z1471⟩,Z2117⟩,⟨⟨(R u71 Z310 71),Z3199,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3943,Z993,Z993⟩,Z1563,Z2341⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨Z1167,Z4011,Z1167,Z1167⟩,Z1724,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3610,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1371 u123 123),Z4079,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3881,Z882,Z882⟩,Z1492,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z373 1),(R (R Z3260 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3961,Z1041,Z1041⟩,Z1583,Z2366⟩,⟨⟨Z556,Z3434,Z556,Z556⟩,⟨Z1210,Z4028,Z1210,Z1210⟩,(R u107 Z1774 107),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3656,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,(R Z4097 u53 53),Z1388,Z1388⟩,(R u7 Z1971 7),Z2733⟩⟩,⟨⟨⟨Z162,Z2908,Z162,Z162⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1514,Z2241⟩,⟨⟨Z433,Z3304,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,Z2386⟩,⟨⟨(R Z601 u5 5),Z3495,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4045,Z1280,Z1280⟩,Z1841,Z2580⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨Z1410,Z4115,Z1410,Z1410⟩,Z2011,Z2768⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3096,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,(R Z3927 u115 115),Z972,Z972⟩,Z1534,Z2317⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨(R Z632 u69 69),Z3545,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1316,Z4062,Z1316,Z1316⟩,Z1890,Z2653⟩,⟨⟨Z792,Z3780,Z792,Z792⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,Z2049,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3863,Z856,Z856⟩,⟨(R Z1479 u125 125),(R Z4160 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3947,Z1001,Z1001⟩,Z1567,Z2346⟩,⟨⟨Z534,Z3386,Z534,Z534⟩,⟨Z1174,Z4015,Z1174,Z1174⟩,Z1731,Z2475⟩,⟨⟨(R u70 Z677 70),Z3616,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,(R Z4084 u115 115),Z1375,Z1375⟩,(R u70 Z1944 70),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3896,Z892,Z892⟩,Z1497,(R (R (R u107 Z2217 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z402 65),Z3292,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1599,Z2371⟩,⟨⟨Z574,Z3441,Z574,Z574⟩,⟨Z1215,Z4032,Z1215,Z1215⟩,Z1799,Z2560⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,(R u7 Z1978 7),Z2742⟩⟩,⟨⟨⟨Z188,(R u121 Z2942 121),Z188,Z188⟩,⟨Z926,Z3913,Z926,Z926⟩,Z1519,Z2280⟩,⟨⟨Z442,Z3308,Z442,Z442⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1638,Z2398⟩,⟨⟨Z610,Z3508,Z610,Z610⟩,⟨(R (R Z1292 u25 25) u58 58),Z4049,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1850 u108 108),(R Z2589 u122 122)⟩,⟨⟨Z760,Z3741,Z760,Z760⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,Z2019,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3931,Z976,Z976⟩,Z1538,(R Z2326 u125 125)⟩,⟨⟨Z473,Z3335,Z473,Z473⟩,⟨(R u71 Z1142 71),Z3999,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,Z2432⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4066,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨(R u65 Z821 65),Z3787,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1452 u61 61),Z4144,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2060,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2857 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3873,Z868,Z868⟩,⟨Z1483,Z4164,Z1483,Z1483⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3211,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1006,Z3951,Z1006,Z1006⟩,Z1572,Z2357⟩,⟨⟨Z545,Z3413,Z545,Z545⟩,⟨Z1184,Z4019,Z1184,Z1184⟩,Z1742,(R Z2484 u108 108)⟩,⟨⟨(R u7 Z688 7),Z3620,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u70 Z1950 70),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2891,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3901,Z897,Z897⟩,Z1505,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u65 Z409 65),Z3296,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),(R Z3969 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1611 u64 64),Z2377⟩,⟨⟨(R Z578 u108 108),Z3456,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1252 121),Z4036,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1823,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3691,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4106,Z1402,Z1402⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u59 (R u57 Z3000 57) 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u115 115),Z3917,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1525,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z451,Z3317,Z451,Z451⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1661 u41 41) u49 49),(R u107 Z2413 107)⟩,⟨⟨Z618,Z3514,Z618,Z618⟩,⟨Z1296,Z4054,Z1296,Z1296⟩,Z1857,Z2613⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,Z2028,Z2783⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3178,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3935,Z981,Z981⟩,Z1543,Z2330⟩,⟨⟨(R u107 Z504 107),Z3351,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1150 71),(R Z4003 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,Z2444⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1349,(R Z4071 u115 115),Z1349,Z1349⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1456,(R Z4148 u53 53),Z1456,Z1456⟩,(R u121 Z2096 121),Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2814,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z840,Z3831,Z840,Z840⟩,⟨Z1465,(R (R Z4153 u53 53) u115 115),Z1465,Z1465⟩,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u71 Z303 71),(R (R Z3183 u58 58) u61 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3940,Z990,Z990⟩,Z1560,Z2335⟩,⟨⟨(R u107 Z516 107),Z3375,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1158,Z4008,Z1158,Z1158⟩,Z1720,(R Z2458 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1362,Z4076,Z1362,Z1362⟩,(R u6 Z1923 6),Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3878,Z876,Z876⟩,Z1488,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3257,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3956,Z1035,Z1035⟩,Z1579,Z2362⟩,⟨⟨Z553,Z3425,Z553,Z553⟩,⟨Z1200,Z4025,Z1200,Z1200⟩,Z1749,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,(R u7 Z1965 7),Z2727⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3906,Z907,Z907⟩,Z1511,Z2238⟩,⟨⟨Z424,Z3301,Z424,Z424⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1617,Z2382⟩,⟨⟨Z590,Z3488,Z590,Z590⟩,⟨(R u121 Z1261 121),(R Z4042 u115 115),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1831,Z2574⟩,⟨⟨Z745,Z3712,Z745,Z745⟩,⟨Z1407,Z4111,Z1407,Z1407⟩,(R u71 Z2003 71),Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u59 (R u57 Z3014 57) 59),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3924,Z963,Z963⟩,Z1531,Z2309⟩,⟨⟨Z460,Z3323,Z460,Z460⟩,⟨(R u7 Z1118 7),Z3990,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),(R u107 Z2419 107)⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,Z1884,Z2650⟩,⟨⟨Z789,Z3764,Z789,Z789⟩,⟨Z1423,Z4137,Z1423,Z1423⟩,Z2042,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3860,Z850,Z850⟩,⟨(R Z1476 u125 125),(R Z4157 u115 115),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2128⟩,⟨⟨(R u71 Z311 71),Z3200,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3944,Z994,Z994⟩,Z1564,Z2342⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨Z1168,Z4012,Z1168,Z1168⟩,Z1725,Z2464⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1372 u123 123),Z4081,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2881 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3882,Z884,Z884⟩,Z1493,(R u107 Z2209 107)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3262 u123 123),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1043,Z3962,Z1043,Z1043⟩,Z1584,Z2367⟩,⟨⟨Z559,Z3436,Z559,Z559⟩,⟨Z1212,Z4029,Z1212,Z1212⟩,(R u107 Z1777 107),(R Z2537 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3658,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4098,Z1389,Z1389⟩,(R u7 Z1973 7),Z2736⟩⟩,⟨⟨⟨Z163,Z2909,Z163,Z163⟩,⟨Z921,Z3910,Z921,Z921⟩,Z1516,Z2242⟩,⟨⟨Z434,Z3305,Z434,Z434⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1635,Z2390⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,Z4046,Z1283,Z1283⟩,(R Z1846 u108 108),Z2583⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨Z1411,Z4116,Z1411,Z1411⟩,Z2013,Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,(R Z3928 u115 115),Z973,Z973⟩,Z1535,(R Z2323 u125 125)⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3994,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,Z2424⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4063,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,Z2654⟩,⟨⟨(R u1 Z795 1),Z3782,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,(R Z4141 u115 115),Z1431,Z1431⟩,Z2051,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3864,Z858,Z858⟩,⟨(R Z1480 u125 125),(R Z4161 u53 53),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z315,(R (R Z3207 u122 122) u125 125),Z315,Z315⟩,⟨Z1002,Z3948,Z1002,Z1002⟩,Z1569,Z2348⟩,⟨⟨Z537,Z3390,Z537,Z537⟩,⟨Z1176,Z4016,Z1176,Z1176⟩,Z1733,Z2477⟩,⟨⟨(R u70 Z679 70),Z3617,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,(R Z4085 u53 53),Z1376,Z1376⟩,(R u70 Z1946 70),Z2691⟩⟩,⟨⟨⟨Z88,Z2886,Z88,Z88⟩,⟨Z894,Z3897,Z894,Z894⟩,Z1499,(R (R (R u107 Z2219 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z403 65),Z3293,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1604,Z2372⟩,⟨⟨(R Z575 u108 108),Z3445,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1246 121),Z4033,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1803,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3670,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,Z4102,Z1393,Z1393⟩,(R u71 Z1988 71),Z2745⟩⟩,⟨⟨⟨Z189,(R u121 Z2943 121),Z189,Z189⟩,⟨Z929,Z3914,Z929,Z929⟩,Z1520,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z443,Z3309,Z443,Z443⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1639,(R u107 Z2409 107)⟩,⟨⟨Z612,Z3509,Z612,Z612⟩,⟨(R (R Z1293 u25 25) u58 58),Z4050,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1851 u108 108),(R Z2591 u122 122)⟩,⟨⟨Z761,Z3746,Z761,Z761⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,Z2022,Z2780⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3103 u108 108) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3932,Z977,Z977⟩,Z1539,(R Z2327 u125 125)⟩,⟨⟨Z474,Z3337,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4000,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1698,Z2435⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4068,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),Z2659⟩,⟨⟨(R u65 Z824 65),Z3816,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4145,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2061,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2858 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3874,Z870,Z870⟩,⟨Z1484,Z4165,Z1484,Z1484⟩,Z2150⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,Z3952,Z1009,Z1009⟩,Z1573,Z2358⟩,⟨⟨Z548,Z3415,Z548,Z548⟩,⟨Z1186,Z4020,Z1186,Z1186⟩,Z1743,Z2485⟩,⟨⟨(R u7 Z694 7),Z3623,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u70 Z1951 70),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3902,Z898,Z898⟩,Z1506,Z2234⟩,⟨⟨(R u65 Z411 65),Z3297,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),(R Z3970 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1612 u64 64),Z2378⟩,⟨⟨(R Z579 u108 108),Z3470,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1255 121),Z4037,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1824,Z2568⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,(R Z4107 u115 115),Z1403,Z1403⟩,(R u71 Z1997 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3001 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u115 115),Z3918,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1526,Z2303⟩,⟨⟨Z453,Z3318,Z453,Z453⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1670 65),(R u107 Z2414 107)⟩,⟨⟨Z619,Z3515,Z619,Z619⟩,⟨Z1297,Z4055,Z1297,Z1297⟩,Z1863,(R Z2617 u49 49)⟩,⟨⟨Z778,Z3760,Z778,Z778⟩,⟨Z1419,Z4133,Z1419,Z1419⟩,Z2033,Z2784⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,Z3936,Z983,Z983⟩,Z1544,Z2331⟩,⟨⟨Z506,Z3352,Z506,Z506⟩,⟨(R u71 Z1152 71),(R Z4004 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,Z2448⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1351,(R Z4072 u53 53),Z1351,Z1351⟩,(R u6 Z1915 6),Z2663⟩,⟨⟨(R u65 Z832 65),Z3827,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1457,Z4149,Z1457,Z1457⟩,(R u121 Z2098 121),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2815,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3832,Z845,Z845⟩,⟨Z1466,(R Z4154 u115 115),Z1466,Z1466⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z308 71),(R (R Z3184 u58 58) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z3941,Z991,Z991⟩,Z1561,Z2336⟩,⟨⟨(R u107 Z519 107),Z3376,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1721,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3602,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u6 Z1924 6),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3879,Z878,Z878⟩,Z1490,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨Z368,(R (R Z3258 u123 123) u125 125),Z368,Z368⟩,⟨Z1037,Z3957,Z1037,Z1037⟩,Z1581,Z2363⟩,⟨⟨Z554,Z3427,Z554,Z554⟩,⟨Z1204,(R Z4026 u115 115),Z1204,Z1204⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z704 7),Z3653,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4095,Z1386,Z1386⟩,(R u7 Z1967 7),Z2729⟩⟩,⟨⟨⟨Z141,Z2906,Z141,Z141⟩,⟨Z911,Z3907,Z911,Z911⟩,Z1512,Z2239⟩,⟨⟨Z425,Z3302,Z425,Z425⟩,⟨(R u6 Z1077 6),Z3975,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1623,Z2384⟩,⟨⟨Z596,Z3489,Z596,Z596⟩,⟨Z1263,(R Z4043 u53 53),Z1263,Z1263⟩,Z1835,Z2577⟩,⟨⟨Z746,Z3713,Z746,Z746⟩,⟨Z1408,Z4112,Z1408,Z1408⟩,(R u71 Z2004 71),Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3052,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,Z3925,Z964,Z964⟩,Z1532,Z2311⟩,⟨⟨Z463,Z3324,Z463,Z463⟩,⟨(R u7 Z1120 7),Z3991,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1682 65),(R u107 Z2420 107)⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4060,Z1309,Z1309⟩,Z1886,Z2651⟩,⟨⟨Z790,Z3776,Z790,Z790⟩,⟨Z1426,Z4138,Z1426,Z1426⟩,Z2043,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,Z3861,Z852,Z852⟩,⟨(R Z1477 u125 125),(R Z4158 u53 53),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2130⟩,⟨⟨(R u71 Z312 71),Z3204,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3945,Z998,Z998⟩,Z1565,Z2343⟩,⟨⟨Z532,Z3384,Z532,Z532⟩,⟨Z1170,Z4013,Z1170,Z1170⟩,Z1727,Z2469⟩,⟨⟨(R u70 Z674 70),Z3614,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3885,Z886,Z886⟩,Z1494,(R u107 Z2211 107)⟩,⟨⟨(R u65 Z396 65),(R (R Z3263 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3963,Z1045,Z1045⟩,Z1585,Z2368⟩,⟨⟨Z561,Z3437,Z561,Z561⟩,⟨Z1213,Z4030,Z1213,Z1213⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨(R u71 Z720 71),Z3660,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4099,Z1390,Z1390⟩,(R u7 Z1974 7),Z2738⟩⟩,⟨⟨⟨Z164,Z2910,Z164,Z164⟩,⟨Z924,Z3911,Z924,Z924⟩,Z1517,Z2243⟩,⟨⟨Z437,Z3306,Z437,Z437⟩,⟨(R u70 Z1091 70),Z3979,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1636,Z2392⟩,⟨⟨Z607,Z3500,Z607,Z607⟩,⟨Z1286,Z4047,Z1286,Z1286⟩,(R Z1847 u108 108),Z2586⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨Z1412,(R Z4117 u115 115),Z1412,Z1412⟩,Z2016,Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3100 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,(R Z3929 u53 53),Z974,Z974⟩,Z1536,Z2324⟩,⟨⟨Z471,Z3331,Z471,Z471⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,(R u107 Z2425 107)⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4064,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2656⟩,⟨⟨(R u1 Z798 1),Z3783,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4142 u53 53),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3866,Z860,Z860⟩,⟨Z1481,Z4162,Z1481,Z1481⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3949,Z1003,Z1003⟩,Z1570,Z2351⟩,⟨⟨Z540,Z3410,Z540,Z540⟩,⟨Z1178,Z4017,Z1178,Z1178⟩,Z1736,(R Z2482 u108 108)⟩,⟨⟨Z682,Z3618,Z682,Z682⟩,⟨Z1377,Z4086,Z1377,Z1377⟩,(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2887,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3898,Z895,Z895⟩,Z1500,(R (R (R u107 Z2220 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3294,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,(R Z3967 u115 115),Z1057,Z1057⟩,(R Z1609 u64 64),Z2374⟩,⟨⟨(R Z576 u108 108),Z3446,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1249 121),Z4034,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1817,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,Z4104,Z1394,Z1394⟩,(R u71 Z1991 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z190,(R u121 Z2944 121),Z190,Z190⟩,⟨Z935,Z3915,Z935,Z935⟩,Z1522,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z448,Z3314,Z448,Z448⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1640,Z2411⟩,⟨⟨Z613,Z3510,Z613,Z613⟩,⟨(R (R Z1294 u25 25) u58 58),Z4051,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,Z2023,Z2781⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3104 u108 108) u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3933,Z979,Z979⟩,Z1540,(R Z2328 u125 125)⟩,⟨⟨(R Z500 u43 43),Z3339,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1146 71),Z4001,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,Z2440⟩,⟨⟨(R u6 Z647 6),Z3568,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4069,Z1322,Z1322⟩,Z1905,Z2660⟩,⟨⟨(R u65 Z826 65),Z3817,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4146,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2062,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3875,Z872,Z872⟩,⟨Z1485,Z4166,Z1485,Z1485⟩,Z2152⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3953,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1575,Z2359⟩,⟨⟨Z550,Z3417,Z550,Z550⟩,⟨Z1194,Z4021,Z1194,Z1194⟩,Z1744,(R Z2486 u108 108)⟩,⟨⟨(R u7 Z695 7),Z3629,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,Z1952,(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3903,Z902,Z902⟩,Z1508,Z2235⟩,⟨⟨(R u65 Z412 65),Z3298,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z3971,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1613 u64 64),Z2379⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,⟨(R u121 Z1257 121),Z4039,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1825,Z2570⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨Z1404,(R Z4108 u53 53),Z1404,Z1404⟩,(R u71 Z1999 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 (R u57 Z3003 57) 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u115 115),Z3921,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1528,Z2304⟩,⟨⟨Z454,Z3319,Z454,Z454⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,(R u65 Z1673 65),(R u107 Z2415 107)⟩,⟨⟨Z622,Z3517,Z622,Z622⟩,⟨Z1298,Z4056,Z1298,Z1298⟩,(R (R Z1875 u5 5) u53 53),Z2647⟩,⟨⟨Z784,Z3761,Z784,Z784⟩,⟨Z1420,(R Z4134 u115 115),Z1420,Z1420⟩,Z2034,Z2785⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3937,Z984,Z984⟩,Z1547,Z2332⟩,⟨⟨(R u107 Z507 107),Z3353,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1153 71),(R Z4005 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,Z2450⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4073,Z1354,Z1354⟩,(R u6 Z1918 6),Z2664⟩,⟨⟨(R u65 Z834 65),Z3828,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1459,Z4150,Z1459,Z1459⟩,(R u121 Z2100 121),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2832 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3854,Z847,Z847⟩,⟨Z1468,(R Z4155 u115 115),Z1468,Z1468⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z309 71),Z3198,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3942,Z992,Z992⟩,Z1562,Z2340⟩,⟨⟨Z521,Z3378,Z521,Z521⟩,⟨Z1165,Z4010,Z1165,Z1165⟩,Z1722,(R Z2460 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3603,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1370 u123 123),Z4078,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2878,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3880,Z880,Z880⟩,Z1491,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z370 1),(R (R Z3259 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3958,Z1039,Z1039⟩,Z1582,Z2365⟩,⟨⟨Z555,Z3433,Z555,Z555⟩,⟨Z1207,(R Z4027 u53 53),Z1207,Z1207⟩,Z1758,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z706 7),Z3654,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,(R Z4096 u115 115),Z1387,Z1387⟩,(R u7 Z1968 7),Z2730⟩⟩,⟨⟨⟨Z161,Z2907,Z161,Z161⟩,⟨Z916,Z3908,Z916,Z916⟩,Z1513,Z2240⟩,⟨⟨Z431,Z3303,Z431,Z431⟩,⟨Z1079,Z3976,Z1079,Z1079⟩,Z1625,Z2385⟩,⟨⟨Z599,Z3491,Z599,Z599⟩,⟨Z1269,Z4044,Z1269,Z1269⟩,Z1837,Z2579⟩,⟨⟨Z749,Z3715,Z749,Z749⟩,⟨Z1409,Z4114,Z1409,Z1409⟩,Z2005,Z2767⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3078 u58 58) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z970,Z3926,Z970,Z970⟩,Z1533,Z2313⟩,⟨⟨Z466,Z3325,Z466,Z466⟩,⟨(R u7 Z1122 7),Z3992,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1684 65),(R u107 Z2421 107)⟩,⟨⟨(R Z631 u69 69),Z3530,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,Z1889,Z2652⟩,⟨⟨Z791,Z3778,Z791,Z791⟩,⟨Z1427,Z4139,Z1427,Z1427⟩,Z2045,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3862,Z854,Z854⟩,⟨(R Z1478 u125 125),(R Z4159 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2132⟩,⟨⟨(R u71 Z313 71),(R (R Z3205 u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,Z1566,Z2345⟩,⟨⟨Z533,Z3385,Z533,Z533⟩,⟨Z1172,Z4014,Z1172,Z1172⟩,Z1730,Z2471⟩,⟨⟨(R u70 Z676 70),Z3615,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1374 u123 123),Z4083,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3886,Z889,Z889⟩,Z1496,(R u107 Z2214 107)⟩,⟨⟨(R u65 Z399 65),Z3291,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3964,Z1048,Z1048⟩,Z1587,Z2369⟩,⟨⟨Z567,Z3439,Z567,Z567⟩,⟨Z1214,Z4031,Z1214,Z1214⟩,(R Z1795 u115 115),Z2553⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4100,Z1391,Z1391⟩,(R u7 Z1976 7),Z2739⟩⟩,⟨⟨⟨Z187,Z2911,Z187,Z187⟩,⟨Z925,Z3912,Z925,Z925⟩,Z1518,Z2276⟩,⟨⟨Z440,Z3307,Z440,Z440⟩,⟨(R u70 Z1093 70),Z3980,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1637,Z2396⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨(R (R Z1291 u25 25) u58 58),Z4048,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1849 u108 108),(R Z2588 u122 122)⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,⟨Z1413,(R Z4118 u53 53),Z1413,Z1413⟩,Z2017,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,(R Z3930 u53 53),Z975,Z975⟩,Z1537,(R Z2325 u125 125)⟩,⟨⟨Z472,Z3333,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3998,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,(R u107 Z2427 107)⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4065,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3784,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4143,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2855 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3868,Z863,Z863⟩,⟨Z1482,Z4163,Z1482,Z1482⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3950,Z1004,Z1004⟩,Z1571,Z2356⟩,⟨⟨Z544,Z3412,Z544,Z544⟩,⟨Z1181,Z4018,Z1181,Z1181⟩,Z1741,(R Z2483 u108 108)⟩,⟨⟨Z686,Z3619,Z686,Z686⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u70 Z1949 70),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2890,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3900,Z896,Z896⟩,Z1502,(R (R (R u107 Z2221 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z408 65),Z3295,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),(R Z3968 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1610 u64 64),Z2376⟩,⟨⟨(R Z577 u108 108),Z3454,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1251 121),Z4035,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1820,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,(R u71 Z1993 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z947 u115 115),Z3916,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1523,(R Z2300 u61 61)⟩,⟨⟨Z450,Z3316,Z450,Z450⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨Z616,Z3512,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4052,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1854,(R Z2593 u122 122)⟩,⟨⟨Z772,Z3758,Z772,Z772⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,Z2025,Z2782⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3934,Z980,Z980⟩,Z1541,Z2329⟩,⟨⟨Z503,Z3341,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4002,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1704,Z2442⟩,⟨⟨(R u6 Z648 6),Z3569,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1343 u25 25),Z4070,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨(R u65 Z828 65),Z3823,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1455,(R Z4147 u115 115),Z1455,Z1455⟩,(R u121 (R u107 Z2093 107) 121),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3876,Z873,Z873⟩,⟨Z1486,Z4167,Z1486,Z1486⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3246,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3954,Z1032,Z1032⟩,Z1576,Z2360⟩,⟨⟨Z551,Z3420,Z551,Z551⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1745,(R Z2487 u108 108)⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,Z1958,(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3904,Z903,Z903⟩,Z1509,Z2236⟩,⟨⟨Z417,Z3299,Z417,Z417⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1614,Z2380⟩,⟨⟨Z583,Z3477,Z583,Z583⟩,⟨(R u121 Z1258 121),Z4040,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1828,Z2571⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨Z1405,Z4109,Z1405,Z1405⟩,(R u71 Z2000 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 (R u57 Z3010 57) 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3922,Z951,Z951⟩,Z1529,Z2306⟩,⟨⟨Z457,Z3320,Z457,Z457⟩,⟨Z1110,Z3988,Z1110,Z1110⟩,(R u65 Z1675 65),Z2416⟩,⟨⟨Z625,Z3519,Z625,Z625⟩,⟨Z1301,(R Z4057 u115 115),Z1301,Z1301⟩,Z1880,Z2648⟩,⟨⟨Z786,Z3762,Z786,Z786⟩,⟨Z1421,(R Z4135 u53 53),Z1421,Z1421⟩,Z2035,Z2786⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3938,Z986,Z986⟩,Z1549,Z2333⟩,⟨⟨(R u107 Z510 107),Z3372,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1155 71),(R Z4006 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1716,Z2453⟩,⟨⟨Z656,Z3589,Z656,Z656⟩,⟨Z1356,Z4074,Z1356,Z1356⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨(R u65 Z835 65),Z3829,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1460,Z4151,Z1460,Z1460⟩,(R u121 (R u107 Z2102 107) 121),Z2812⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
