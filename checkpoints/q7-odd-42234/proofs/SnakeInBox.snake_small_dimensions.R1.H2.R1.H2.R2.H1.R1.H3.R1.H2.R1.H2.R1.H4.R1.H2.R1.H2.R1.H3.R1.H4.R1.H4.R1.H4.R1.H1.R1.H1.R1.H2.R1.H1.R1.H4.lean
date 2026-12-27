import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478987 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 131956831289446) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 4353927054535982366758)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 14832738501) (lf 68726792429645)) (node (node (lf 119307280507017) (lf 13422362641) (lf 119307280507017) (lf 119307280507017)) (lf 12416622745) (lf 122609976533143) (lf 62129856946281)) (node (node (lf 106113677893785) (lf 105565599039546) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 17114587355) (lf 16712007864))) (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (lf 7315365933) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 16040714443) (lf 139104396091597)) (node (node (lf 87421711769747) (lf 16643981329) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 66526426767385) (lf 8892402629997261095088)) (node (node (lf 10773348923200854310916) (lf 125357211287616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9371810785588751483038) (lf 14967054497) (lf 2072701))) (node (node (node (lf 9740205138888510980100) (lf 3211601) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 47830836387863) (lf 13422362631) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091735) (lf 16174948557) (lf 69826572574767)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 423388948615217178) (lf 8121131109)) (node (node (lf 12282290339) (lf 139651399532616) (lf 12282290339) (lf 12282290339)) (lf 106115288670369) (lf 7181492323) (lf 70927023595583))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 132503030849709) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 118209782210711) (lf 16643981319) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 4280059004650550607940) (lf 140203907735759)) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (lf 9298023808193998979228) (lf 14832853149) (lf 7986798679)) (node (node (lf 15637815463) (lf 138552827412566) (lf 15637815463) (lf 15637815463)) (lf 55531042021443) (lf 130307766132933) (lf 70927023743041)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 129204361715875) (lf 131957099724906) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 130857454854342)) (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 31339638579221) (lf 1695823) (lf 132507057873125)) (node (node (lf 119309428072601) (lf 14362001425) (lf 119309428072601) (lf 119309428072601)) (lf 16711688377) (lf 999917878962077846) (lf 4722875450107926216752)) (node (node (lf 7084274890716363292816) (lf 119859250413626) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117047) (lf 14967038111) (lf 136904768684216))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 44535120453701) (lf 66528037642313)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 14564384921) (lf 974965)) (node (node (lf 125906229436579) (lf 136352327729216) (lf 125906229436579) (lf 125906229436579)) (lf 70922862583869) (lf 14832771233) (lf 70926889361469))) (node (node (node (lf 368657) (lf 3277149) (lf 368657) (lf 368657)) (lf 16040468655) (lf 128107132035269) (lf 15638241481)) (node (node (lf 84022336846697872777953286) (lf 14362001415) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 6107603027) (lf 69826438324303)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 999920078253801626) (lf 8389566549)) (node (node (lf 15503646887) (lf 15435874388) (lf 15503646887) (lf 15503646887)) (lf 869299194305052832) (lf 1876069) (lf 4722938504900890050622))) (node (node (node (lf 385041) (lf 1187973) (lf 385041) (lf 385041)) (lf 12953460909) (lf 1053962173398221003) (lf 62129722712141)) (node (node (lf 7896026205551489900678) (lf 17046683655) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639157) (lf 4280059003001081724948) (lf 131407411994799)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 1135028616763637916) (lf 70926621139033)) (node (node (lf 15637815461) (lf 128657491050586) (lf 15637815461) (lf 15637815461)) (lf 55531042086981) (lf 129757943210180) (lf 70926621089857)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 1053944579064430763) (lf 136355548954736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 15301910628) (lf 1712273) (lf 1712273)) (lf 33538930286629) (lf 6375989319) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 15301640209) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 66526426882133) (lf 132507192107185)) (node (node (lf 3615787041520735256611) (lf 131953878499386) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911309471) (lf 122610245099679) (lf 2072763))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (lf 15906349229) (lf 3837319128084159971396) (lf 15638257893)) (node (node (lf 99516339626131) (lf 12080021511) (lf 99516339626131) (lf 99516339626131)) (lf 34638441930775) (lf 12396716465226540220432) (lf 9298226494919463764140)) (node (node (lf 4093878299) (lf 102264782405656) (lf 4093878299) (lf 4093878299)) (lf 68723839311925) (lf 16711885001) (lf 974947)) (node (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (lf 4722659249834531618848) (lf 122060556402848) (lf 563013732344234044))) (node (node (node (lf 9887797121271134814212) (lf 3285391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 100615582834835) (lf 15301640199) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558581) (lf 5839151171) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 51133398294557) (lf 7852433461)) (node (node (lf 127005875364007) (lf 16912449620) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 57731139018789) (lf 17114587327))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 7315497029) (lf 59930565189677)) (node (node (lf 48930482233367) (lf 12080021521) (lf 48930482233367) (lf 48930482233367)) (lf 106115288719513) (lf 52232775721031) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 119858981978166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 52232909938719) (lf 4722911483303528562776)) (node (node (lf 15637881009) (lf 139652607492186) (lf 15637881009) (lf 15637881009)) (lf 125907840344261) (lf 1062977070777794724) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020251173) (lf 139654620758136) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 66527500755045)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 4279914871868140961812) (lf 14966989007) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 15704342545) (lf 50031738724379) (lf 50031738724379)) (lf 279255615845777434) (lf 66526426882073) (lf 132507057660081)) (node (node (lf 93469629776035) (lf 109964048269376) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833759) (lf 14967087321) (lf 1925339))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 3837319128084159954952) (lf 136904835915977)) (node (node (lf 810733704834072708) (lf 12482723847) (lf 810733704834072708) (lf 810733704834072708)) (lf 4353710855362368126998) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 10805813403) (lf 117657945423896) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 1117012018962432152) (lf 811059)) (node (node (lf 56628540203047) (lf 128656283091016) (lf 56628540203047) (lf 56628540203047)) (lf 106115691389089) (lf 6913040483) (lf 139104127525053))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 8560262142083443753096) (lf 61030211084363)) (node (node (lf 118209782161559) (lf 15704342535) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 51133264076869) (lf 132507192090799)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 68725718556701) (lf 8121147447)) (node (node (lf 11208532105) (lf 126458199326806) (lf 11208532105) (lf 11208532105)) (lf 1613893) (lf 3984965149814424109092) (lf 70927023841393))) (node (node (node (lf 1695879) (lf 12483338298) (lf 1695879) (lf 1695879)) (lf 3557187603) (lf 15906480331) (lf 62129722662989)) (node (node (lf 3246879176145877762056) (lf 12482723857) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 136901614297241) (lf 4353854988144777674774) (lf 9372026984762365821102)) (node (node (lf 10805829789) (lf 131953610063926) (lf 10805829789) (lf 10805829789)) (lf 69823216672799) (lf 69825364418591) (lf 4722911483302723125304)) (node (node (lf 1044936279761125512) (lf 136354743648356) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1026932878649892996) (lf 61029808365607) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 56630151028807) (lf 4353927053985891008550)) (node (node (lf 139273) (lf 688133) (lf 139273) (lf 139273)) (lf 3959840787) (lf 15906480325) (lf 68726792429613)) (node (node (lf 119309428007063) (lf 13422960712) (lf 119309428007063) (lf 119309428007063)) (lf 16711622837) (lf 122060287959238) (lf 62129856946257)) (node (node (lf 10805813401) (lf 109963645616186) (lf 10805813401) (lf 10805813401)) (lf 140200686117051) (lf 14967070879) (lf 16711876792))) (node (node (node (lf 565253) (lf 3211553) (lf 565253) (lf 565253)) (lf 11611234469) (lf 8486430125394151096454) (lf 66528037642341)) (node (node (lf 46730922074131) (lf 16912449541) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 14966972615) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 16644186232) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 12691760790363645214744) (lf 1085498367919390896)) (node (node (lf 12148056227) (lf 126456722931776) (lf 12148056227) (lf 12148056227)) (lf 9371810785588483047582) (lf 14966988961) (lf 70926889558125))) (node (node (node (lf 13490135177) (lf 3342673) (lf 13490135177) (lf 13490135177)) (lf 11879702699) (lf 128107132035271) (lf 16175145189)) (node (node (lf 47832447000599) (lf 13422878792) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 16174948553) (lf 69826438324327)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 414381199000682522) (lf 8121131093)) (node (node (lf 15503515811) (lf 14362001492) (lf 15503515811) (lf 15503515811)) (lf 7121298999747529801888) (lf 6913024035) (lf 576530579211534430))) (node (node (node (lf 1679533) (lf 1106053) (lf 1679533) (lf 1679533)) (lf 12953460911) (lf 129206375243971) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 16644104312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023577) (lf 3394597273064513765396) (lf 140203907735727)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 139103053766813) (lf 7986798647)) (node (node (lf 12416508041) (lf 139652339056726) (lf 12416508041) (lf 12416508041)) (lf 46734412161093) (lf 130307766132901) (lf 70926889590897)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 136355146301546) (lf 129205167055019) (lf 129205167055019)) (lf 98530627489893313900199942) (lf 130857454854310)) (node (node (lf 1187977) (lf 14630469637) (lf 1187977) (lf 1187977)) (lf 33538661834789) (lf 5436465223) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 14362484822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 122060220711062) (lf 4722875450107926020144)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 17114587343) (lf 2089213))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 57729259987013) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 1187975) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 981886983952629915) (lf 17046839422) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 136903762043081) (lf 958563)) (node (node (lf 12148121765) (lf 138551351017536) (lf 12148121765) (lf 12148121765)) (lf 4722659250934311747632) (lf 14564335777) (lf 576529479565672540))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (lf 11745452199) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 84023517438318590189256710) (lf 14362402902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552431766) (lf 5704933443) (lf 69826438324271)) (node (node (lf 14832607389) (lf 100067638165556) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 1810525) (lf 8389566517)) (node (node (lf 100617059360931) (lf 15704342612) (lf 100617059360931) (lf 100617059360931)) (lf 869299194036617376) (lf 57731139264549) (lf 572022031244836926))) (node (node (node (lf 647185) (lf 10200743941) (lf 647185) (lf 647185)) (lf 16174686381) (lf 5436448837) (lf 62129722712109)) (node (node (lf 7896026205551422750854) (lf 17046757502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 4280059004650550493204) (lf 140203773485263)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 1826911) (lf 70926621024345)) (node (node (lf 15637880997) (lf 131956025983066) (lf 15637880997) (lf 15637880997)) (lf 112713432342723) (lf 129757943210148) (lf 14167680482238421401664)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 138554572243056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 130857387475110)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 31339638464533) (lf 7449862223) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 15302008932) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 48934106603545) (lf 132507192074449)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 140202699579599) (lf 2089195))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 3246987285079943315464) (lf 136905372803303)) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 114912858317001) (lf 9298240007367613317292)) (node (node (lf 2214830101) (lf 105563317338136) (lf 2214830101) (lf 2214830101)) (lf 68723839311917) (lf 14564270233) (lf 974931)) (node (node (lf 8412526040113556504708) (lf 119860189937736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 122060556337312) (lf 16980484317))) (node (node (node (lf 1286289) (lf 3342703) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 8560226109437932765320) (lf 9150666052579048063176)) (node (node (lf 118207768879251) (lf 15301927012) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 6107586627) (lf 132507192090855)) (node (node (lf 4228128799) (lf 12080283700) (lf 4228128799) (lf 4228128799)) (lf 139101174472877) (lf 68725718605901) (lf 8523817079)) (node (node (lf 8486322024707295297670) (lf 17046683732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 59930162274341) (lf 140203773386943))) (node (node (node (lf 1695889) (lf 12214255621) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 7315628109) (lf 68726792478797)) (node (node (lf 48930482233365) (lf 12080783412) (lf 48930482233365) (lf 48930482233365)) (lf 136902151184567) (lf 4353854988144777773126) (lf 9372026984762366017742)) (node (node (lf 1318945) (lf 125356540198966) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 69825364451407) (lf 4722911483303528562744)) (node (node (lf 828759099600830600) (lf 126459138850916) (lf 828759099600830600) (lf 828759099600830600)) (lf 918844288368394372) (lf 1892455) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 57731273498697)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 4279896855820162596884) (lf 16040730831) (lf 139104396091621)) (node (node (lf 50031738740763) (lf 15704662122) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 66526426865737) (lf 132506789224625)) (node (node (lf 1351717) (lf 12885590080) (lf 1351717) (lf 1351717)) (lf 7084410014100092207262) (lf 14967087313) (lf 1925307))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 114912455614661) (lf 16712016103)) (node (node (lf 810733705035423876) (lf 12483354682) (lf 810733705035423876) (lf 810733705035423876)) (lf 4353683833214512447510) (lf 16174948559) (lf 69826572574823)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (lf 106115557187765) (lf 1794139) (lf 679987)) (node (node (lf 10846928735012479320070) (lf 131954818023496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691323553) (lf 7181475939) (lf 139104060407996))) (node (node (node (lf 1417349) (lf 3178881) (lf 1417349) (lf 1417349)) (lf 11215908654132681342992) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 100615985488019) (lf 15704580202) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 51133264076821) (lf 140203907735783)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 12839352759550854397980) (lf 8523800679)) (node (node (lf 15637733541) (lf 128657222615126) (lf 15637733541) (lf 15637733541)) (lf 46734143692867) (lf 4280113054993776934948) (lf 70927023841345))) (node (node (node (lf 1433759) (lf 12885426181) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 14027432133) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 12483436602) (lf 88520954929301) (lf 88520954929301)) (lf 12953526453) (lf 4353854987594686316566) (lf 9372026984762097385646)) (node (node (lf 106113677910169) (lf 136351656640566) (lf 106113677910169) (lf 106113677910169)) (lf 96111964126363120197550110) (lf 12913148743045081579550) (lf 4722911482203211497528)) (node (node (lf 1044936280432230536) (lf 138553766936676) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1630279) (lf 4353927054535982596166) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218878664867) (lf 138553901154406) (lf 96218878664867) (lf 96218878664867)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 270353) (lf 1089620) (lf 270353) (lf 270353)) (lf 1482805) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 119307280490633) (lf 688145) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280857) (lf 122060287959190) (lf 62129856913457)) (node (node (lf 12953329821) (lf 12482936890) (lf 12953329821) (lf 12953329821)) (lf 106115691372719) (lf 14967038159) (lf 136904768684216))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 8486466157489704943750) (lf 62129454227529)) (node (node (lf 46732801122323) (lf 16912523388) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524836) (lf 16040714439) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 16912449553) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 14564384969) (lf 1085498367650955440)) (node (node (lf 15369281699) (lf 128655746220096) (lf 15369281699) (lf 15369281699)) (lf 9371806279240076607646) (lf 14832836817) (lf 70926889492573))) (node (node (node (lf 7379382255801213173892) (lf 3178841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 114912455614601) (lf 136904835899593)) (node (node (lf 47832446984211) (lf 688135) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168998) (lf 8855378520966094717072) (lf 61030076833871)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 14967087323) (lf 8121131061)) (node (node (lf 12282355879) (lf 14630469716) (lf 12282355879) (lf 12282355879)) (lf 869299194305118384) (lf 7181459523) (lf 576530579211534398))) (node (node (node (lf 918828892453732484) (lf 139269) (lf 918828892453732484) (lf 918828892453732484)) (lf 16174686383) (lf 981897982156300482) (lf 62129722712165)) (node (node (lf 7895918115861830975622) (lf 16912449543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11511308769138242404376) (lf 4280059004650550607892) (lf 140203773485287)) (node (node (lf 14966595743) (lf 139650057355316) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 16980353229) (lf 7986667575)) (node (node (lf 15637880999) (lf 125358956118106) (lf 15637880999) (lf 15637880999)) (lf 55530505183301) (lf 128108474179749) (lf 70926889590849)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 138554169589866) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 33538661834773) (lf 6376005711) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 1777753) (lf 4722875450107657584688)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 140200686117023) (lf 17114587295) (lf 2072811))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (lf 12684992677) (lf 48933703852103) (lf 136904835916005)) (node (node (lf 86321931657363) (lf 10200743943) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 62127843434569) (lf 8855504637150434525356)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 119311441666201) (lf 958547)) (node (node (lf 15369347237) (lf 139650862661696) (lf 15369347237) (lf 15369347237)) (lf 4722659250934311747616) (lf 122060556402896) (lf 576529479565672508))) (node (node (node (lf 237573) (lf 3342687) (lf 237573) (lf 237573)) (lf 12819226795) (lf 128106595131529) (lf 16712081641)) (node (node (lf 84023517546408279781031942) (lf 14630469639) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465886920854) (lf 5704933395) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 51133398294605) (lf 7852564565)) (node (node (lf 127005338427555) (lf 16107044948) (lf 127005338427555) (lf 127005338427555)) (lf 869298094524989600) (lf 59930430971973) (lf 17114718431))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607917) (lf 6241787981) (lf 68726792478821)) (node (node (lf 1253401) (lf 10200743953) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 1761367) (lf 140203773485231)) (node (node (lf 14966579351) (lf 12214501430) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 52232909938767) (lf 70926621024313)) (node (node (lf 15637717129) (lf 136354072559706) (lf 15637717129) (lf 15637717129)) (lf 125907571876035) (lf 127558718357668) (lf 14167680481138641338432)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 139654083887216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 1908841)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (lf 2213861519564692815892) (lf 14027448523) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 15435874321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279256166205636650) (lf 66526426882121) (lf 132507191877809)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 140202699579551) (lf 2089179))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 3837319124235667931144) (lf 132506789404873)) (node (node (lf 702645114753925252) (lf 12214255623) (lf 702645114753925252) (lf 702645114753925252)) (lf 30239992635415) (lf 14027448525) (lf 1957999)) (node (node (lf 4093911069) (lf 109961363914776) (lf 4093911069) (lf 4093911069)) (lf 68723839311901) (lf 16711884953) (lf 974899)) (node (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 122060287901856) (lf 16980484285))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 100615985504407) (lf 15435874311) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136309) (lf 6107586579) (lf 140203907735787)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 139101174472861) (lf 68725718605853) (lf 8121147495)) (node (node (lf 11879637157) (lf 119861129461846) (lf 11879637157) (lf 11879637157)) (lf 13624729795) (lf 4280131071041755430980) (lf 140203706269886))) (node (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 14027432139) (lf 68726792478765)) (node (node (lf 3246879172297385738248) (lf 12214255633) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12416639129) (lf 4353854988144777773078) (lf 9372026984762366017710)) (node (node (lf 10625473221738958618640) (lf 126456051843126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705567) (lf 69825364451359) (lf 4722911483303528431672)) (node (node (lf 1044936280432230564) (lf 128658162139236) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1026930679425286276) (lf 61029942616103) (lf 3219847)))) (node (node (node (node (lf 73733) (lf 3277079) (lf 73733) (lf 73733)) (lf 7315267629) (lf 127008023044291) (lf 66528037642343)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 4279914870218672078868) (lf 13893198023) (lf 132507057823949)) (node (node (lf 50031738707987) (lf 16107044881) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 48933972287513) (lf 1085498367919587536)) (node (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588751548590) (lf 14967087265) (lf 1794235))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 119310502125765) (lf 15638257865)) (node (node (lf 1237015) (lf 12885426183) (lf 1237015) (lf 1237015)) (lf 4353710855362368028694) (lf 14027432137) (lf 62129856897103)) (node (node (lf 12684861595) (lf 125354526933016) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 52233044189267) (lf 531488534281470002)) (node (node (lf 10847144907794593103878) (lf 136352864600136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115557171377) (lf 6778806339) (lf 2089087))) (node (node (node (lf 1679493) (lf 3211649) (lf 1679493) (lf 1679493)) (lf 11216124826914795126800) (lf 58829979607107) (lf 16040960235)) (node (node (lf 118208171532435) (lf 16107044871) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 48933972254741) (lf 132507192058063)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 14832853197) (lf 8523800663)) (node (node (lf 12416589991) (lf 131955757547606) (lf 12416589991) (lf 12416589991)) (lf 55530236715075) (lf 4280131069392286416932) (lf 70927023808625))) (node (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 14832771277) (lf 68727060930637)) (node (node (lf 101715631349911) (lf 12885426193) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 122610110881991) (lf 9372022478413690945710)) (node (node (lf 10805829785) (lf 138550679928886) (lf 10805829785) (lf 10805829785)) (lf 106115691405495) (lf 14967070935) (lf 136904835801273)) (node (node (lf 1044936280432214152) (lf 139653278580836) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 47833655337027) (lf 4353927054535982596134) (lf 3178761))))) (node (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 31339638579237) (lf 8707854109071898132676) (lf 110016824881924623227781164)) (node (node (lf 119309428007061) (lf 1187924) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 118761685827734) (lf 4722875450107926216784)) (node (node (lf 12953329817) (lf 117660227125306) (lf 12953329817) (lf 12953329817)) (lf 106115691372703) (lf 17114587351) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 1646665) (lf 66527500738633)) (node (node (lf 46731190542357) (lf 17046683653) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 16040845519) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 16912621692) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 16711885015) (lf 1085497268139327664)) (node (node (lf 125905692565667) (lf 131954281152576) (lf 125905692565667) (lf 125905692565667)) (lf 1581121) (lf 14832836769) (lf 70926889492541))) (node (node (node (lf 237585) (lf 3277145) (lf 237585) (lf 237585)) (lf 12819243183) (lf 119311039013061) (lf 16712016101)) (node (node (lf 47832447049751) (lf 1106004) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168982) (lf 5839167571) (lf 61030076833839)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 139100906021045) (lf 14967070875) (lf 8389566565)) (node (node (lf 15503581351) (lf 15301640276) (lf 15503581351) (lf 15503581351)) (lf 869299194305118368) (lf 7181459491) (lf 576530579211403326))) (node (node (node (lf 253969) (lf 1187845) (lf 253969) (lf 253969)) (lf 132504104607919) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 7896026202252887867526) (lf 16912539772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719541) (lf 4280040988602572242964) (lf 131407411994831)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 16980353181) (lf 2039929)) (node (node (lf 12416589989) (lf 126458467762266) (lf 12416589989) (lf 12416589989)) (lf 55531042054213) (lf 130307497435301) (lf 70926889525313)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 139653681234026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 127558852591782)) (node (node (lf 1450129) (lf 15301640197) (lf 1450129) (lf 1450129)) (lf 29140480991253) (lf 7449747535) (lf 132507057873069)) (node (node (lf 7969822190145161576596) (lf 14630920282) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405433594008) (lf 48934106603593) (lf 132507192107217)) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 122610245099727) (lf 2072795))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (lf 15906218149) (lf 48933703852101) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 12396576851988690042896) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 136903762043033) (lf 958515)) (node (node (lf 15369412773) (lf 13422461000) (lf 15369412773) (lf 15369412773)) (lf 4722659250934043246624) (lf 999920078052524192) (lf 576529479565541436))) (node (node (node (lf 368669) (lf 3342701) (lf 368669) (lf 368669)) (lf 16040452267) (lf 8560262142083443769540) (lf 16175145161)) (node (node (lf 87421443301523) (lf 14630838362) (lf 87421443301523) (lf 87421443301523)) (lf 1515577) (lf 6107619411) (lf 69826438291503)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 68725718605909) (lf 7852564533)) (node (node (lf 127005875298467) (lf 16643981396) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 59930430971941) (lf 17114718399))) (node (node (node (lf 1302673) (lf 12080021509) (lf 1302673) (lf 1302673)) (lf 16174817457) (lf 7315529805) (lf 59930565189709)) (node (node (lf 18143619768341) (lf 10201735192) (lf 18143619768341) (lf 18143619768341)) (lf 12953526455) (lf 52232775721043) (lf 140203773452495)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 69825364451415) (lf 66527500640313)) (node (node (lf 12416589961) (lf 138553095848026) (lf 12416589961) (lf 12416589961)) (lf 125907840311491) (lf 129757741613220) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 62129454243941)) (node (node (lf 3422740499) (lf 15704342533) (lf 3422740499) (lf 3422740499)) (lf 4279914871868140961828) (lf 14027448519) (lf 139104127639757)) (node (node (lf 1269787) (lf 15436226662) (lf 1269787) (lf 1269787)) (lf 279256166205636634) (lf 48934106505241) (lf 132507057856721)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 9371950412022486253726) (lf 2089147))) (node (node (node (lf 1237127) (lf 3211577) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 3837319128084159971336) (lf 16175145191)) (node (node (lf 810731505810817156) (lf 12214919222) (lf 810731505810817156) (lf 810731505810817156)) (lf 4353710855362368127014) (lf 14027448521) (lf 62129856929895)) (node (node (lf 6241624093) (lf 10201235480) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 136903761928345) (lf 811091)) (node (node (lf 56628540137507) (lf 126457259802696) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421857) (lf 120960776274080) (lf 16980353213))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 61030211084387)) (node (node (lf 118208171548823) (lf 15436144742) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 48933972369429) (lf 132507192090831)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 68725718556749) (lf 8121147479)) (node (node (lf 12416508069) (lf 125358687682646) (lf 12416508069) (lf 12416508069)) (lf 111063963566275) (lf 4280131071041755430948) (lf 70927023841401))) (node (node (node (lf 1433735) (lf 12482723845) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 13758980293) (lf 68727060930661)) (node (node (lf 3246879176145877778440) (lf 12215001142) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 16711622839) (lf 4353827965996922093590) (lf 8855513644349823500462)) (node (node (lf 10625612834976808796176) (lf 128655075131446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823216672815) (lf 69825364418639) (lf 4464643554372395663416)) (node (node (lf 1044931881714614408) (lf 131956697071716) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1026932878448541828) (lf 57731273252903) (lf 3227907)))) (node (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (lf 4094009381) (lf 127008023109831) (lf 62129454243913)) (node (node (lf 84672462880915) (lf 16643981317) (lf 84672462880915) (lf 84672462880915)) (lf 4279914871868140847124) (lf 14966972619) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 16107315312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 66526426865689) (lf 1085498367919587504)) (node (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548574) (lf 14967054545) (lf 1144052859522465978))) (node (node (node (lf 9739988966106397196292) (lf 3178833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 30238650343447) (lf 12886007872) (lf 30238650343447) (lf 30238650343447)) (lf 4353710854812276670486) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 423388948615282762) (lf 8389599349)) (node (node (lf 11745419427) (lf 138551887888456) (lf 11745419427) (lf 11745419427)) (lf 106115557105825) (lf 6778806307) (lf 70927023726687))) (node (node (node (lf 1417373) (lf 57349) (lf 1417373) (lf 1417373)) (lf 11216124835161333661712) (lf 113813212455107) (lf 15906726059)) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 16980353243) (lf 8523800631)) (node (node (lf 11879637129) (lf 136353804124246) (lf 11879637129) (lf 11879637129)) (lf 46734412128323) (lf 4280131071041755185188) (lf 70927023808577))) (node (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 15906513101) (lf 68727060930605)) (node (node (lf 119307817394327) (lf 12886089792) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184565) (lf 119311441649815) (lf 1974385)) (node (node (lf 12953329823) (lf 139650191573046) (lf 12953329823) (lf 12953329823)) (lf 106115691405487) (lf 14967070927) (lf 16712007896)) (node (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 4353900032388126785574) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2478987 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d636f8a7496d318d43054b67830e2b42570c51515c12d9613783c496c31c9c124871c96b306fc0fc4b5783820b225aac6210ee12c2e2c284130a112bd636e860895bb198c2f44adb8c1618543b94acd8d6a1f0a565c7590ee52b260da82b69573225c336888e955714343ba488786d61f12439c1b50591219e297878490731d7c41c4865880a17fa41cc36b0f8d0dee036837b1026214441c4861835e190c2f5400195ba227c55c800090bf15bc0a8c3690f8d00060008b0b15e903361ac835716ad01363ab85c10c3a006e20285fa80032c2c56e889f0036218443382e1009a219400f801d0002217c07c81510199219e170874510ce229c4398acb10dd21ce010801f155521be1708b0290cf0b843a28b5490c32b7444f82e10e8a2b6a00dcadd113e2ae456e889f159221cc566887b017a21bc4438ad70712229c4338861070e0e1404082e705922c2c0e4889300362d643ee87d71136228c25d826f06a21614152850b03b629bc3924b598ea61dc240bc1af0c861a242f540cd819a05dc40b885710412b3656e889f15722b7444f82e31616008c00f8b59114e220c566873309cd2d6656e889f05c62c2c5aac753158d2b3e3a98774891f12342474ac995ba227c55c80bd16162b7444f8b59114e2b245aa887b05b61d64443801f003a03e42c387750eee1f8c30a889b159e2d844494b6385f62bf2567c6db0faa0e2c567860a96c305cc16d87590eea1ddc3f18621113621fc2618a9496b32c2c56e889f10de2d5443d82db003e007407c817316b21f743eb889b11462d7e1a88b5a96bb105c22b4b5b85f62b425accadd113e0b6c585884c96af1a840324b5595722d544518b570f16229a5abc2db0eb22b1a5aac2db16112d4e19d82a496a318a43bc4af985b621363ac8774902b21343fdc06d0ff62052577c327062d2b7656e80c310e62c2c4418af910de1d445774a898e962a22556c893155a223a56ec8870a4e2b725a7c73b09cd2b7605e8b0b110e220c3c18add0ea20c0c4374b4987a2108a588c75b16912c2e5888b0a969b1a740324b4b8ea61f1a5a4c6cd0f852d1e3ef87530ee52d1635d87c296871f6c3e34b4186620eb2556c02300422ab259fc6a10e4d2b863ab87708037219c00d86150c42187430c8ae110fe226c447834d069e0ed425c8065167b1a743934b1f8d422c7a59dc38915ad2ce635d8b378b7217ea2efc5b90bfd17662ec872b0bbd2cd61be82c6966707243054af995f22bd2598c2f70f052cbe20b8608965b1b3c3e24ae18c322b82595c25101012ca61768782891f123c3e14b2785fe1e0a592c56b0f852c8e292850495bb2b744458b218afa1412585cb0b113d2c7e3518064963b0c243c14b1b8e7e28e258cc6bb0f892c5e325877e962b1b0c3014b1384f60ada588c50d1106147443f8b0f8ca21dfa40fc857103d2c363288aba9617147c4414b098eb22c1e3f28b0489d71f1c24987c489c7138c39684ea960b1cfc3ba4b038e8a1dd2580c6bf0f852bfe1a882e7078d2bf613783ca95f71d5c3ba4af985da1e04441874d0c8e223a57bc56f0f8d2bbe011801f15dd2bd6011801f15de220a579c6e109761c8a578c6490bd52bbe26384e695db0bb41634aeb86461eba574c6a700c92b9e31d8ae586121e02571c195041d2b86559888e95bf10742854add8046007c54c4adb8042007c139829a95b315ac2824ad785ce0b1a56ac5870a092b4e2c8850a95a309bc1e64acf90ce218456785930b2a0202567c86710c2142c20f860701020e343ea4acd95962ae43ba4acb8fca2b263c588a2958f1f7c3ba4ac586122b0e13781fa958315ac3e54abf86a6019255ec2e905912aee181878495731d0c4414ab785f606bc0fa4ab58fba1de2559c1af05492ac63a085da955f100c2fd4aad8b72176a417c855105d0a7e1798780852b0a54397829e95571cd414d4aa98db61842553c62d0efd2a9620484f3092617ea551c2ff0f012a86293877e953f105c3074a9d8ec2133c2b6840909e52a6e1738a92953313242734a978db61c9254ac5250b0e16d2549c35107992a4617682c8951f18cc3bf4a8d8e8a1dda545c6c50bf52a2613a8327052d2a1e3eb8772950b1d341f385da950716e42eb4a818a6a1e0a53fc4c90e7929f62f685eb09061a7c0324a7b8bda17ac24183f294df12945374a798de212940404a778e861dc253ac6dd010129ce3eb8a718ea61f12537c255010129b63a583310fb61eb2535c6650ba929a60db81b91487290c0024a6785b21dca532c0c30571298e06184f494c3143c2704a59800a067c52c480f901e201602887f58fea201252fc6b70bf91fbe3f7800494bb02940558a5b800a296602887ef10ae200a52bc6230bad2956286877094a71a6434b806494a31d1414b4a4f8c3a1dc2526c75f06e21f12525c67714930cc43d64a47882e140a522c7610bf5290e03687f310b2203a520c80f00d928fe08b80a1013d28f613d873c8ef70bd408947798ef61ca43bc4a3b81b2141a51cc61d0eaa1dca51bc1c90c1d28d63a086230ee528ce3a1877494631d0c4cd4a2f835e17b2516c95b0c3a257a513ca27144928ae16f89689453272430e89cc944f06bc16782a5144b288c4b482df1295288e16a82d9129d288650f89f91406185c5084a1f943e27cc30e89f6943f18643118a00943b1dc43a08743138d) (ReplayFast.packedGroup 6 0x3640894bad8e86147c5d64c2d8e860b3c1758c2b8eea147c4774a9b811e023454d4c29974a015c029857d0ad12eae3b08baa984f131c6074c25982a245a5d3c615174d305e1ec84e0982b1d84609c4c717552e96483890b0b32305460b8ba5124623fc3a1851118462bec3ef87e51256304c4934c23811a022c16782e3022623ba609c7570122023c3bb8afb0c2a1fa448f87250e4e1b6c34d89170c32244a5d2c9071216305c49185110e8630542a5805700a6304c4778ba50b0215a4611808f011a0d4417d83cc974b242c28887570e86023c045807300de24ac2cb855f124e1f5c5d287750c2a0b3c17088f3176a07f448b81af17ea244a5d4c08f011a0b3c16d8ba8982714443a1808d0116304a60bcc170f05308e5d988f29843298c47b4c1f86760e9260bc90b120e15ac2a58c17061a23ba60ec6451206143c5ff4c17982e30444794a638eca298a60bc4c71652305c18288f711de030c28984f4982b02f4483890b098e15ac60a89070a9615ac60e88f30ea2242c60f88ef0a262eca60fc08d0116014c4348c1f01a20be405c8114983f0234045806f115603ac04c830d02293076046808b00de22ac60e8c1f12462ca407483050229307e05e8c1b1215307605e890b00de22ac04c80eb1652248c60dc511098e1d5c27a4c139826043260cc0a101520a9c4794c178eae1d9449182ed11ed30462898c10982b248c3ab851109e9304e0508bfe98231d445d94c0f87ce1382601c91b174e21942dd8c02981b19b42eb4ba790ca246c2dd85d70cca247c3258ba71205302e26384e098131ad42fd4c07811e022c602c2f7171d2f6635c87c2977316ec33285d6974f219448d85bb1772175c48d8091011e01cc0388663174e18cc37e8722977330145ec88651236024404787810c66245c2028a830cc61c8c35a8bb8980b219448d85bb0efa300e5d385d698030c0c3c04bff898e13925dac08f01160b3c16d8bb497fb188c3bc4bfb898e1cf25fcc1cf0c252fde0e7860e97bb152c2724bbb8992139252bc74114ad2ebe3a08bae952f1b0c2fd4865923616ec0cd886512462a5c5ee8bba97e3131c1f384e697bb21944918a9717ba23fc5f8830311e52fc63be82cf0336023c04582f703ee23dc0da8273056e0d941b588fb0f2e24aa5eec86512460c2454b88651246066c48d85bb17752f6e3ec87c4978f09ec15c4bbb811e022c0f981fd036a1854326863b123e297c48b4a97952e2194491819b123616ec5ed891f0cca2f1c5dd4bd385da0a925ddc729177623dc3b2890b17a617525e3c63b122e1d845e34bdb90ca248c5ec8bc78a4e242a5ddc08f01160bdc0fe4a9790ca248c0cd808f011618545dd891f17b2242c29589030c36245c0fe8a9705ee24ac3af88f697771854047808b0c4a240c0fe852b05ee2f6c48548658336246c2dd85c90a1a015c02a8bc711fe219449386b10fca2fd448b8bbb0ea62fc45ee892a97eb1d045f5c7550c321dc2432c50d178e23fc3a0819b123616ec047808b17ea2fac48b86190eee0b3c17188ef03e614a429981b5121621944814beb8e822fdc3bb82cf05b22fac47b4bf78e82023c04586150c46247c0fe8a97059e2b1c4954bf58ea62fce3c5892a97bb1de430a862317b92fc63ac88f70eaa245c1678beb811e022c0e481f2978f066c48d808f011a2fac5e387530eb224ac47b82ef17452f1e3a085bb011e02340458bc7059e0bec177877711e623dc30a86190c4609cc0fb8917123e06d454b82b712560d8c1b883c9068223ea5e3c08f011a022c0f981fd036a18543bb83cd06a223cc16a8bc711ee24ac0e4891717df1b0c2fe4bed85ce0f325f5c19b123616ec2e4805700aa249c358808f01162eec3aa8759122e23dc0e482ef03e52eee3a08bbb0122023c04587770ee20b3c3f181f303fa247c0da86370e46245c35a85fc97c71d045f14be987ca17525f3c36505712f963c7859697c71f945f0c66d0f592f7e3198780974f024404786630cca2e9a5eeca97123d2f6e3b288f697b31d743b0892b122e2f5e3198a9697ab0c7c1524bd38a56240c1f3890697a31d042dd86650c4617523f9c8590fe5203e407806c979f0fec27b4bcd81860aea5e5c27305712f26361836b14e12f1e047808d05be0b545d488fe978b0c841d64bc38eaa1dda5e0c1b50bf92efe16f82750642294254bc091011e2a5a5dec1c90599200e40180509777024404786150c462e9a5dcc5bb0122023c3318665123e1c9c36d86150bf6245a5dbc3270f5d2ed60fd81c911ed2ece2638bb1815213925d7c62717312eb617187748fe30b8454647ef8fe21fba5d5c40509e52e96047808d14ee1ddc3f287d7059e0b6c5d24ba9974623da5d3c727123d2e9647f88f712562e8e1c483ca97430cc43f287ae973f02a414c4b9d8cda2e625cdc6670f552e661f385d4972f19b42ea4b9587a611dc1fb4b938b7216ec50186d314152cf62608b3c97230bbc5c7c1c903f52afe1aa8abe971b11fc23d85e897171b7c0e6860a97130bbc1624b87830a159c2d84af5883e2bd25c2c48500ca159c3584b8389020fca5c0c52713ad2dfe24083f696fb1b7c3924b7b811a024448585270b692de62f6889088831414220850a96ef05840b583c896eb0e2c37187d496e71b8425c872496e30c1c0c3811296df14cc2da4b6d86a20a9a5b5c4150c11)) (q (ReplayFast.packedGroup 6 0x73c1664cf380c2017c3564cf1882a183a1cfc72d0e5233a21cec39f00f60e72677c37919db15e43e34ceb8fba1dca674c0c30a2e13da673c39114dd33962b2856700c9338e030806306b533860b783a099bf199c3834cdd8eaa1d045d24cdb85520a940a380b499b30e1c06a82c699af1e543ce899699ab27c43cb898899a71d8c668c5c10e79333e4c78323134929ee53d802b0bd933362dc8b98999717042fe4cc984f6331e1b282b6998b19346004cc3834a17aa660c74d09c132fe2648bf2997b2e9c4db4cbb8c7e2a82595c039165532e63b1873c996f09943718724962f14ac58b4cb58c9a2a82659c22906b532c613a827312cd32be3a8874f138d32b630d85d4995705ac2854ca9899e1cf2653c5b90b7627fa652c7651479203642b880c994709d439e4ca187a6119a066c891019a256264fc51114ed20763a08770819301b4064881310a2207264ec275052d326605e84f680ab1d84279405380a6157c02a4c958c7e2a8a627c27314c901564938b7b00aa245c3b080530b320244046854b120e16d428685350a6223bc4818405189e247c30f8c990bf6170464a4c9b8fce2baa64cc6b7192b1e6448d4c4f922e1d842638405189e244c31f878109ee030c17b88f6989f1d24607405580aa1e640294c038e92314202ac91b00aa185431686330c72244c48f89030b7619944838ba78e9a2e6202ac0550efd015e3a487aa80ab2dec641892700aa18b44898747174d01566418053189e1e5402b805519061abc48f892700e201cc37c860916f613b445580730a62241c48184210e920f442f489130c4a300a627c781124e14345bd8091011e152c39286db125614d448388ef0e922ecc62788f30fb60bfc47f4c938cda1eaa5bdcc93124616645bd4c939216324449587531906249c39f87d7192632543b88615192224ac3a985990122023c046808b120e16d42928529120623bc3108bad122e2e4447f4c978fae1cfc5674c958b32143428280d911de147c4834c93992224ac49387d70e7e1d4c2cc8091011a324c3ba850d0b69324e47b85990122023416d88ef0a5216d2648c79500a5323e47780d911ed32360d781f299171d543b84c898b72321e33b8b98990b0c1c1e14c838abe014a640c6170eb62ce263fc1c30c1531f6290877098f71ad43e24c6586c60b1260ec5210ef1014e02985991527024404685b48f7318a428d8a7680a7243c2cc805300ae1ee44858b7b124615a42a5850d120e1494481852911de31942648a9312261e2c60e4c79835e31a631885ec983b2a6c4958753183a247c3ee8774983b1d4c54d8091011e1a6c620872698330da43e24a938a1a303a3dcc50d121e152c26787b9124614c448389031526244c5f9c74d181d2a4e3dc892300ae014c2b4853511de241c286890f18321ca43a888f3152623fc5f984cf0ade298c47b82ed0f0218fc316891f122e1f845a24c198f72248c02b80530ad214d44778907121e133c286854b18d224ac2b78bb311e63084477854b05da1e0460e87b718312a4e047808d05fe2a4a63bc27505311ee6487805300ae1ee42b7892b0f1615a263ac6410e4d31ce2dd85d698e318c42f44811902201b2637c40509ed31b63148770984b2d5448b47b998ca1434634892b184a2bec63287570a1a1f743ef87d7123e23fc49387b9188318543bb47b98122023c046872718821ee435a83c906c61f2a633c62b0bd13096634892b18ca14344878091011e02342a582cf18ce241c54d88ef0a66240c63687dd0fbe247c47f83cd0f721c9c31b8c2498db133c3ab84e109e610ac53b4a9b85c60b6c17088ff11ee2a6c4794c6b975223fa634c78b18cf014c02b856898cb1d0c4834c639756245a630c6c30f85317e1b887c698bb1cfc5cd4c5b8336175a62cc08f011a0e2417983ca96130b645844c57864e1ec262ac73f18a7146457d46d58db61b5448b85c11235313e048808f189d314633b87aa989f1c9c626c6630f55312e1988c498e961eba623c6b7188b17042fd4c4384e60a5a604c3fb18112e9630c87728b332e942c38598988302440478724987b198c2ea4c358a561e12614c0a9053516664958ba5120e15ac2a585990afa243c61489230f061dfc18188f3186a244c186865111de240c61dc0a9187314741f384e2986f09cc39e4c358ea21324322863f1206247c61a88f705f230da61ac751099230d447f830b186f23bc054851d09c930d63f08838985b18ec3bf4c2b87ce1762614c54b120e30a44958ba50afa243c2648c2d11e6166461588ff186a23dc16a8273186e23bc3a987431872146c4818c3b0ee61f7448f8c3d0c6a190448b8913187f16e439e4c3d8122023c045807300e2115c3938725082e1a2c37e4c3b8122022c30a84570a022dc261cc7530122023c04687770eea18543ee891f0e4e1ee418383cc986f1d0c61b4c358e86152c61a88ef186f147c5d84c35811a022c619c0d905e2044a618c743186530ae3a98ba50afa243c48384c90b32152c3ef82df185530b65d2857d121e241c2cc8c290a9624ac264808d185a23dc61887df0fba23fc5af891e9867147c3bb4c3198661d4c615c743186230aa619c08f011a0b3c16c8a9311fd30c63a18091011a022c3b987750c2a146c481845708b214041ec810d185f02842744c2d8ea602340458a9b11fe1f7c6168bad11de) (ReplayFast.packedGroup 6 0x49c4d78c7d13922b9c4e786290c4e27344e3826f0e3e1a7c19f8d4498fb20d430a8907110a187c310861b139a273c4e3826f0e3e0c2434f833f0789049e09388350c2a1e1c4b68907110a1e743cb89c513a61d7c57289cf18fa0cfc19e80651a1a2cbc4e18d1d8ade1f0a686ca2904de35da63ec8350c2a2b944e788c7120e31f413782631452182c30481dd082a35d41e34c7d8f0e25b441a8615078a0c2418382fb139e24dc4a98d0d18f934561848d1d1a2935f641a86151452273c6bdc3091a5135e64e185190ee931f630a8c7c9a130b3c16a8d089aef18544838885139228a430c84bf138e1a7c3904d7582fe02026b9c56f138935c60d685ea824f049c13789cd0f2e274c35c879b139535be09c83c69a8f187c31489c90e032b9c4e74127906a1ad430a8127067e241c442833d00ca355c4e687010676254c1a089d10e9634b618f87ac9a2b270c6918d331a59049e3c3896d078a0b3c184830705f6273c49b89530eb21d1409389af0a421dd2686c60b0c1206d420b8d471385049e41a86150d6a049c68889cc824f20d41e28309139e0c1c3cb89d305f6254c3a28937059e18540938c53138531f66888a2896730fc42f848358f0e25b441a89af1672273c3ac8d1518fa3434167830705f624dc4a98521151935b626789c29acb13042d94d318d1a1a3c032480d901a01b263ec78712da2ce44e78759106a26bc6b2878712da2ce44e787591a1631f46984d6b8b161f52622c405188931f659c89cf1a161e1c4b68759106a26bc19d8c7d078d35a6120823f056d359e04d82a69acb0c1c17d893712a614844374d638a06141420f80d70101049e4638907110a1ad435d89c90c12182c20f841d038e070c04080190b1205fc09380dd02e135862b78d5f899e13ca63ec18718fa24da6aec1490b5d356e33387ac9ab316ac3934d578e3e11fc3924b3995ca1e1c4b68d5513861d9441a89af0c8e18ec32689c71392273420287971672274a6a3c2730eca030c6a34d558612354e29387829aa30fec2814d4d8cee1c1a61acae7139120d63c3896d186a0b3c18489cf05f6254c41a89cd04de193c3a287971a9a274a69cc907110a34e26a6c759120e221426187271a9a2a1c4e84d4d86822c7c6a2c185079120d63c3896d186a0b3c18489cf05f6254c3cb89d30e8a1d6467547f38fe600123fac25b00a21fd441a4c358f0e25b461a87651a9a24dc69e8d449a5314c43c44d1b8086346c6944d4f85aa1dda6a2c9cf1a16146416d87769a7b19443c04d2d8f0e25b449b83c50676254c1698caf079605cc18f80c30ca234b469e8d449a9b34a402188851a3714cc0c381151a360f1a699c6511a65352e0c383ca9a93026c09d80b89a8f0b4c15d4d4584e607f469fc19b052d34f601e80f69a6f066c0da81f49a37026468d4d338a6e1e12696c50d0f0930d63c3896d138634b44e4863d1a662d3461a8953139e0b5468587591a6d34ce4e18d2d1392105c3c3896d1a3a1e5c4e789d31a161d646868d3f138634744e78907118e34b44e4863d0f2e274c686878712da1d646858417110a34f41318d329a871ad43044d3d882e18f41e283cb1a7a0cec19e816101c6004c29281b30a0607d42c281c7010134fe52a85069a6734fc6994d418c1e06d415d4d3f918e241c296804301ae115c04084990a0534f631e84170a5a010c0fd8457038e141c28180d7093202022e1c763036e170c2fe4d3b8cc617c2696c78712da1d8c4e18d2d126e34744e78d0b05b634de3cb8d3713a534e618f8341067e0cf44e88065097e1eb433187269a5b34a43c3896d0ec6270c6968649169a254c3cb89d3186a273c68582d51a6f34343b94a5183362942697c3ed0bd134b63c3896d1a5e273c3cb89d31a1a342c3b18d33138e34bc4e78d0b0b72270c46388850a5a010c0698d2d139a09bc32781fd03f6066c0c98019081e11541ec85da9a5b271c3cb89d30f0e25b469789cf1a1a34b269ac79113a134b64e989c30a5a1d8c6964d33926e0b6c3b94d3192a60b543b94d2f9a3a270a696c6bb0f8615ac28183fb167134ae26181851a1d34a602181871a4f14cc0894d1f939e270c2868519126e322e0218b7096ab14545aa478785de0b140e489c91916273c68f86151a461e1c4e3861b0a6226ba68fc2ef1916273c6918d1f139a349632687809a47191c3c04d1f85de0b140da81c913921e5c68f89d29a4319dc3d64d1f9a0a271a68ec65118693466328878699170bbc16281c1038a2cd44638907110a322c2868d191386145428c89af126e03440218cd9030e006408a8081081a12dc22b81e10786346e19d833f0171346628688c7120e221407080df0102006420c8d178b0a140a645cc8b1a2b1e5c4e94d13899e2712645c2ef1a1a322a688c4c30e4934363ee87d7139a274413783410789322e1778d0b058a07244e487550382071459a88c7120e221464586151452186431089c7135e34344a9886f126e03440218cd90032020420683ed0972114a687c69f0e4d34361778b4c9a171d043a289c71a13254c5a6c1af16a51aae1f885e88d3f1a7c5a646a98d52018c3554d0785be0b544cd837d12d934162dc875b0d7617f2681c1c90589340613d8371062d33fe52687c519fb0da44b44cfb99f61d7c3b289e299f725bc3ae897e99f31d5c3ac896e99ef281c3ae89d899eb))) (q (q (ReplayFast.packedGroup 6 0x21a44144035804a00d2022c025008900fe041803e8083020c020403f805a00fa020c02d00810206431808080230044040400f801e0202006c00d0101006646f80189187232c00c48bf918e006245dc8bf003122de45b80189167239c00c48af91c60062455c8eb0031216646d801890af230c00c485591660062428c8af0031212e46b80189077234c00c482d91760062415c8cf003120a6455801880ef01dc00c407580ea006201dc03b003100e601c8018806b00d400c407980f2006201bc0370031014641d8050800b212c002406d90a201b23fcc8510ff11fde42a87f690372154415481390aa206a400c8551001202e42c88289013215c416406d902601b2028c80b00a1201e40380508ff3202402840058ff200123fbc7f7000935d62dd8a7e999b186c6664aa58ec22a92534c03114d1322630f8c889ac71f8c51a4c3185c230c2525c747149533be3af8cee99d71d4c6754ce98eca33a2066c69b01992e863a58ba097c31d1c5f04bc98fbe2f22026c6b700992c562e08b14950f1d4c5434d33861a34ca682c6171a09339e01d8ce699b30bc466c4d498e962eda53cc03b14f1032e01780ca84bb021c12e425f810e097a0bbc08502ed05d6042817484b7021c12d41a1804206820dec031037906ee01881ba881700cc20544af811212ba01fc01d007d12c604484b0808300740204b5385fe2d4a5a6c2fb16992d2601d8b48970700ac5c14c078c76301a5bfc02b16fd109601d8424884300ec21044238076108a1fac02b07e9131604884c4816f009c05b40b5804e02d205cc027017106260468188808b00d40224a6f807629ba071c03701c5039601b80e481cf00dc07340eb806e03aa1f9c02b07e502ee01380ba84e3023c13841d38072074a1fbc02b07ed0fe601583f8836700a40d94d0b804e3522650c4771941335666b8cd4972b00ac5ca4d078c8e1e125e7c2bd057206d439d8bcf0c2130d628c8a6286c3018c1b04ac98086044a53aca3913911c063118770824f12cc22840e981d2231c483837f07020204093870104de29d431b84bb0e491c0609380e90706274c4e68ac90fba1c02564c9cd01d20df44b6838313a61d7c463890706fe0e04040836315920b3c184830707720bec4e7893712a609cc3a28d630ee612dc31489ae95932734683879115912dde20f86129593273c074838313a60d8c4e88a7301d20e0c4e989d1139e342c093837d12da1d7c1b18b7712a609cc16a8ac90c2a2a1a5bbc12701d20e0c4e989cf1a160df44b6875f118e241c1bf838101020d8c5a689c716ee30d44d74d158b6616b40c385389a0f2b9c093cd071a2a03a41c189d31a72049c4e74d3f880a15bc26780549a0f34544e480e906fa25b41c189d30ebe231c483837f070202041b184bb1a72273c6838d3f060e0ee417d893712a609cc3a28d6385721dd4061850d138616142da4d3f9a0e231c48380e906fe0e04040826f06fa25b41c189d30ebe342c69f8773120e221430a86191a3e1a7c4e34d0781d20df44b68d0705b6254c49b8d478676061c5ad4d3f867e06141e64d398612349269ac181079934a625384990e49347e38f849b0e4d3456074838313a6273468a87d91a6934564e48d151399346e3a28a389a2b03a41c189d30d760df44b6875f1a130d8c3e24ac98ebe1ad4564860a986b188c4638907146a1dc416d850d0a2a24dc4e185851ac52dde20a863d1a8629c241ac04308ad03a607488350c2a2b944e7879713a6049e3eb8d3481d320d407489af024e09bc6a389cc8f0f0f44307412781d226bc41a878712da30d44e787590c4e271c6848127060e0bec49b89530a422c0a093c12701d226bc5bb89c9106a30d44e78629139a241c4638a751a1b05fc1e54c3581d226bc61a8b77906a188430d89cf138e0ef61848d2281d32ddc07483bd04c609bc19d8953068227443a5878712da09cc19e8907110a0cfc032831f1a1a049c41a86151a2a271c69183f1139e1e5c16a8d1b094a1be43498d3f0be1346e1f8860f03be075468d4d1581d209bc4e68b77077a20d430a86231a52273a074cb770676254c1a089d10e9620d430a8d15139e03a44e386231a722732074cd0d1a2a2ddc19e8907110a0cfc032834113a20cec4a988350c2a1e1c1f880e9060e24dc4b689cf05aa1d643a58d1f082e35e268fc3f10c1e075c0f18d1b8be211fc22940e99a2a0f2c5bb834113a20cec4a9878712da273c16a874b067a241c442833f00ca343441a86151a3605fc25e80e919e3105c292844e96ef343409388350c2a35dc5bb826f04c607743cb8cf10f361be25bbc1271a1a0f243cb88350c2a2b9c4e7878712da35dc16782fb12a62ddc3a2879b1ae92dde4e78745118e241c53a8b7702ca347c6bec4170a1535de48388350c2a343457389cf0f0e25b44638885078a0f1c685826f04c609a44e68623138e342468d818502fe019404083f1097a1054227852501d135d61838d750df201f420a84a701d214942814d75860e01ec1298a9f01d325b446380e91a3f273c3ac8d1f0ee934ae02181149a1f06d41fd860e9a1b20d430a8907110a2724686833f067a019469589cf1452186413784bf1a1e271a695c3090c2a34a2686c9c9106a185448388851a1a273c514861904de271c69583c89a1b0c241e2826f1af931f60d681fc824f20d430a8907110a) (ReplayFast.packedGroup 6 0x29c2078c173017a009c012850d01e204344364ef388b2221428d88809de31b4c6fd4ee7804a00a47734eef89861162776c58d01013bae70588b69dd305cc1d6484d85b22132773c26f03f93b962a587ae9dc729944284ee18dc61b840404edf8a4e2c9a76ec5bd0b7e1fba76dc1f903fa09141384ed98a5e3b5e18687829dab194442b4ed38d761c22705c027004a382a764cec900313b4619882989d9f22041f38e9e9d9b191c31d8ecb91223b26214884a9d8f16e42ea4ec581523b0e3a882989d5310142e08ea89d83131c75fc51314c53af62b78a629d7714c45874eb98ea21cf275bc61b1d6b16e4522c40514893ace704819f033a02ac758c3e907c2296a757c0d502153ab616b8eab8eca2992754c6b7148931ce0cf8c728d2b1a5434980649d4f018402f86b094931d2c5244ea58ec213da751c64b08b13a862028ce88813101c2048a4286b30d5c1ac8064873f10141cf4e9f898e144c71c4e959d2a0a6274ec4c308ad3a6e1e884249d33130c2db4e9786620a5a74ac0a913a53a4e0d785ea9d23175c747c739052d3a362df82770e7929660ce8a5898cb1d6c68287c5036a3192745c747066e1a0c3d644298b72185c3ad86bb085217ea744c2ed058910a63ec86bb0eb61f0c248842900661f14744815d0c2e16e433b87471c9a1c1c406883f0baa124423584ae88531aec30b85b90fb219dc3a3870708521752744c23d1a093a1e3a8832705313a160b380e29d0705745204e8183920bdc0fc4e7f8c92010c22a4a5f8b82297a73ec00f002200da73dc187022939e630a88ba9cef15cc5884e758a4226ba739c6d30c1539c64f98c6113e939be290851713bd39b62908b0497e322245f888809cd713246684e698ae61f0a733c56f13ad399626085b69cc7061c17881149cc30f441f94e5f84da1c8a72ec187078d396e28f886e9cb31aec72640f5815203d2706c1871c1a16c26e4c18705e2372272bc1870b61395616e8b9e902b0dc458c457b902a15ea729c5b10b6e12642624bf181522fc26eec5311bb939460ff83149c9f16242c28dd69c9b0224043870c9c9702340488b7b0b6539261b98e3695d31a945744e47830e0bc41e34e458f1a1e3c4f44a9397b2282a2ccca93011a02442cc85b69867061c2948c329c8700cc01784f69c8301444214e3f8b7629aa71ec54d09c138ee28889cc9c7302a42734a478a4a291a71bc6c10f8938d6194867f8cfe1eb2719c6b514e538c60a8894e9c5f14b46e24e2d880a10c2715c801100d134626484e087fb0ff4268483d8126032a29bc53711c513ce2f585ef0c8a0fca268c4d109e5102e41e840a9c5312742334e278d1217a2712c62b0d3617aa711ca0b0b7627e2710c0bd0571387e0e886129c3b072c1624e1b8c5e2cba6dbc321062d212613d8db68ff323cc0068011001e21520abc27b1bed047e1788dbe812b055c04a811e8ab7156c3fc88489c33003c4464e1791da03de05e80f69c2b18fc14f4e1384da1c9a708c6c31405383e17987829c1b152c6a44001803e007400080f49c1703640884e09899a02942724e078aee2c421efc80d07be2902702c95f0d76256a701c95d0d72257a700c6b5149937fe35c87c49bfb0f9c21a4dfb8c6a2cba1efc80307be1fca6fcc5bf0b7a1fca0cbc197041937de15c87c715b302f456c4df5898e278a6f9c9ad06ca25fa6f8c321053137be06c8dea9bdb0a4c5424deb8a5a105c2834de9839e107c6eb43df89960f7c2704d9f857235a46cf80ca9bcf14ac6d44de58d76268a6f1c9f70d7227d26f0c9a50d72269a6efc5bb13b53776322877e9bb706d45f745c58996171439e432584ea0c946ecc0ab053105960b283c89baf004400680389bab18ac2f54dd382a2266a6e8c6d30c11373e35c8a4c9b9b1aec5264dcb899613343f74dc981b2043a6e3c91511aa203a6e2c0d90a09370e0cd8bbe9b831a6c38e4dbf81b20b1a6dec4e705360f640cd85ec9b77131c2794db986161e226dbc371057136d625284209b6718b43044db186ea0dcc4074daf85f21e0a6d6c0bd058d36ae08e8a5a9b5318e43bf4da78b761cf2487c90f00220034007882a9b4b274c3ae89c29b4727f43ae89d69b430be43c04d9f902620426cec3e909c135de4ed86e513b133f667e8d769b37164c2ca80109b33126425184569b2f0d9419183aa9b2b25dc33689729b271dc43a9875912fd36461278253033107360e686129b1f18d43044d8d99f21dc26c5c03b006e141a6c4c51714c5361e251842497df17043ad8bee9b0b35dc67e8c890eb625d26c1c36906e225a267ec7c7191233f26bccd791b03283c33689fc9aff32244bc8bd912ed35e65078ccd13f92e5e6538b969aef260441c89669aeb216441d8ccd8b7617525aacb55141219b44fb4c898ebe317a62ec029004e0aa25aac6670cee27d258ac93b018625c255ac0df058d23ae030812891cf00ec01c861291c719143c248df8e9a35d246dc75516a9235e3f18c5c91a71d3466648cf8c3a2ad2465c7491911231e2878c1491871f9c52548bf8eb62c5245dc73f150d006644e8018916f222446148b3910a22fa457c87d117522ae43a88b6914b2294459488d914222ba431c8a91155216644c885890af220442b485590e22152428c86d10a1212e44a884a9077224441d482d90f220b2415c88d1055020643480809053)) (q (ReplayFast.packedGroup 6 0x21f443a800b0012001c1b2879710593d3e78b886d000e002c0048f37116e3d344548ee98b0e3d1a710c87504e6039c43e82d1000e00240058f49114a3c5c4368f37116e38841988529004e00947744f4d81ce21f4003800900163d2445283311e2e21b479b88b70a5221d413982d1004e00943af836b0fb60ae405e8ee89e931e2c45480070016002479b88b71e2e21b4073887d0a523d243ef8ed711413d263c588a91e9215ac073887d107221d27a4c0e710fa21d43c588a906d61d7c13982d11c423d227a5c7df0a361dd27a4cf1710da001c00580091e6e22dc7a3c5290a093d0e7a188a09e730c345404f379e2e21b42768f390a6a0c3479b4f4582fa16d27a1c89d1e8319343bf4ee99dd2043279fc7db1e7b153c6254dd986621f6c1d5432f8ea20cbc6ec4b79910200ac01486150c4e2de279dc259036a0094014861503ed3ce6073800b0012001c446887d1e5a3ce25e2c2d106ca2f1279cc8850a221d4443a80e710fa0b4457d4f37804e00940038111022a05840754f358c761e12799c3e10fed3cc63e384eb0af53cbe43e800b0012001c796c7df0fca3cae78a88a89e531e3c4524f258fca396a78ec3310e962e7a78bc88501521d4443a827301ce21f41688f1705313c6e323877e9e2f002c004800706620c844528d3b8f2220b2096c64b1e49039e0058009000e04b478d8d3b1142039c1de88909dc71f645a240e79a7622840738f16979b14d47714b538c961e22073c8750012001c0058029025a34ec4508b5310aa039c4548f1d112a0b4c139875f004a00a4184863b03f206d43c48527179a2222793c74b0f593c76214889d06123bbe3268ee69a7704b401380291a7621c419d82aa9d971b244064e6d8ebe0de415c815b0f8d34ee07388a91e3a1f5c43a82d50ebe3c9c69d88810fae0b543af800b0012001c3e88e6d10a119fe19b867e817f1d7c1bc80bf057134ee3eb875f001600240038eef00323ca43e888511a7618f43248eca9a771f5c16a875f005600940058009000e00a422c845509563cac45b8417109610a435d861d112234ec3834f2b8a322c123e8c3070fa13ca616a8f278a1a2c12777c2d50c9e3bba792c02b004a130c29284589ddf00ac0128b050a1a3bba791c62711753c8601580291e3d3c76096800b0012001c78dc791114939ee3a284e705361744546412d90ea039c43c812d1cf63c6c43688a900160024003888d114a061c004800700163c2c42a82d506e209ec3af8027004a0ae405e830702153c6e0058009000e22cc45480070012002c452888d05b63c2c42a837104f61d7c28f82b71e3a3c6a78fc6430be13c6e0058009000e223442a88a900321f7478d4f1d836a0094014826f03ee18545464f1b8a3e1d7c4374e7b800e0024005812d114a039c4548e7b10e93c461b88f0984f63aaa73dc009000e002c785885510f20dc413d875f1e3a39ec58e4ee386161f42767c00b0012001c29385350a6222247678850986b002c0048007116504b643c80e710ea30d44388ee3025a2282771c87501ce30d443888a91e121f5c39f875f1dc61dd277fc5570f553b8e013800b0012001c01482a905fa3b3677f8884986b22a413d800b0012001c3a583271e3a30d444687d71d9a0a646a4800b0012001c26d88b29d9b1f5c3a5875f0ee930d678e88a906e209ec3af800b0012001c61a8e7b8a4e14d47718888986b0c243c4864d1152002c00480071d9a00623e8c027004a39ea073c0e70fa230d21d9c2a907660aaa61ac8750016002400380e71e2222342b5802700521e544158f1b10e20aa417e88510b0e22242678c349e371e5c02d80590f160a141af80070012002c45288750f2a20ac3c9889901ce3c44446856b0b16161c2c68081111222142a78ec110da061c1e482671e353c460038009001615ac2c38f131112214476088b281cf039c43a800b0012001c7888f158f162292788c009000e002c78888551e3a3c54442854f0f2a20aa78ec2d505a6228478bcf1310d93c563d087d507160e34040838310f20024003800b1e222154139805900ba1e4c3ca88991e2e223478a886d030e15a40058009000e16cc25d8f1b91ae006278ac2731e293c6653288889e2f001c0058009070621e478988511e2b1bb44424f1386162a02788c02700520aa415583b30fa93c3e30a802b0052188c5bc4f078e8a0b543ac87769e03144445946ed81523a1a096c02700523c1a073c79500b2001c3cb812d0f9a1e2c376838d00fa01740bf81711e02039c2b485b30b6214cc08184c50e2a0f2a780c007001600243ca879311321e2c45287cd00b200ac02e8029110a15a42d985b10a4e14944468881098a1b6c387884b0bde170431088910cda2e9a376c8750dda3c02786c7e31e071cfc3b94eff8a3e2142376c00b000e0024378884b0dda2264371805b00560174014878b0d5e17bc77f4f0180b600ac02e802901021b843758f010f163c0a785c02700520d441554f09859e0b5462e88709e0f0bfc1544f058e0e1dc421685fa9e071abc2f74f0181021bac44c80090dde002c003884b10ea3bfe4488eff0ec617040058009000e1e2c3cb88a510f21d1c51e4eff801600240038795105613244594efd8e862ffa09ac3af026a0eaa77dc52d0a092c062bb8b009df3098c12b4ef78a3e22ca77ac1c5070a0b2a6b4c3771ad2) (ReplayFast.packedGroup 6 0x2c004800710e23c044464871825a21b42868daf00b904b6286805d0016002400388850a26147428f88b710ae228409688711c1e22ba438c00b0012001c00c802b0fce1f84795402b801600240038871111a00ac61a851f10da01742868511116e0bd47054871986a00ac286805d0016002400382f710e2346442b48718a1a01740058009000e14742878eeb10d900ae02e802b11120ba4438485f8eae217a444c0070016002444488b29eab059c0724f4f8ade2f627a6c70f0b653b2631b8b32912b14c43bf4889819a22443a7800b0012001c02e802b05ee223476488950392222406688910ef2062c3ba86150c46189c45b8753113a215c20b8aa911513b2601580cd112201740058009000e0bdc7644f17817a0b32764cbf51119319607082cc97fb193c7734bf1819a22440058009000e3d3c7778ec8979b14c45a94acf848a0f2a040c4cf1ea900ae44480cd1122002c004800717e222340158bfd003100ae004800700162fc44468c6510ae00ac5e68009000e002c5f8888d019a2244442874d11122b3c040805c80573d340058009000e2fc444680cd112222143a688890056009425c845308263c5a7aac56f09e93d4e25d871c959f2b3c4544c65801600240038bf1111a0334448888918c93d4624784b09e9b002c004800717e222344448ed58c2a1de23fec7fd007d2fc60668891110a1d340058009000e317442a87830a6a14c42938bf110a131963138778979b0334448805d17ea340c44a48898016002400388b3059e0334448805d001600240038f4d1142317442a8ed51152222442882dd115e3d3c777884b00321aec63248899daa22a47a688a111122f341678f5491130024003800b059e01740668891058e0b1405e80d9036a22247a7884b1ea63414326889c9dab0024003800b059e3d344508c5d10aa3d5c43e82dd10da3d3c4258f551ea23d6476a4f5580ba009c0128f5500b6009401481f303f219347874f5980ba0b1c05e80d91112131c2028ea49eaf3d344508bcd00ba0b3c1c482c5058e001c7a881e1079605846a980e49eab0b0c29a81109ea7131c3ad802b004a002c004800709ee0fec20288570a6211527a8c2cf0f013d3e02e802500523a0631d8e809e9b0b3c066889100ba016c012802917ea22547a681c903e607e412386150c6e09c47978a769e9b0174066889117ea22541678d029e5f01743aa8753112a22a4790c3891a05055626384f682a7054c0aa87c69e2f062c4444f0f848e09c277bc3270f5921e617880d9166921d606c85291641062e2888afa819b002c004800710ea2234066818b114a1f8c44e87e510f222ba0c5c00b0012001c43a888d019a3bcc0c5889c81030e5c1cc80809de71f74766c78b115135d63c185270a6a0392634c51d01e92de63318a6c960f0bdc3c040cd819a228443ac05d10d30bdc69147d180ba009c01482e7055103360058009000e033442588690eaa21543a28875115e1f4443c80191e1e1dc243cc05d05de190c77347d180ba0bbc0058009000e14343e88e0b1d991f4628688890a321f4443648758012001c005886910aa1d14066884b0eaa017416f877510ea0bd477b885090eb0024003800b10d221543a280cd10961d5416f87750a1a00ac012802910ea3c8432181fd0e323bca43ac009000e002c43488550e8a033442582df14720062434c05d004e00a411bc2e90551062e34d8f2081cf08f407340f1831a062c14b40e7846e0eaa066c02b005231a202ec869004e002c0048007005221d4073887d00ba21c47a680f10a1a3c5c44687591aea227443c889105563c840668b07114921e643a800b0012001c78b888d0eb203c42868f4d0e8221e4436853316f21dda43cc875000e00240058f17111a3cbc3a0875901e214347a6887911023c66313877690f33c5c02e887101ce21d400380090016223443e87e5114a3d3c43c827b1ea21d640788f4d0a4a3c62797c00b0012001c78b888d0e8221d43ac80f10a1a3d343ba4eed891612c252dc3db14b535d60058009000e3c5c44680e710fa1fa4078850d1e9a3c3c3bc4bcf9dda1f5244cc765179d03c6078872910ea1d644508763112a1d7c454888500160024003877f151e36a455387930c2a0064440889111320f9c3328d7481e3017443880e710fa21d40058009000e03c413d882d1e9e22947a987db1e5d3d4e02e8871004e00a4155831f10ea001c004800b01e209ec4168f4f114a1cbc3d7805d10e221d40038009001603c413d882d1e9e2294442854f1056002c003800910ea09ec3ce882c9e9f009c0148347055503c60058009000e3d3c0784f51800e002c0048f4f90ea039c43e8365105a0dac797c797115103c602e8871004e00a415480f106062282776c58b1dd903c67a680f101ce3cba7a6c05d10e20b3c62e4f498e8622ca7a1c7491e77153c3d740f181e23c5c45040f190ea0ae415b805d10e2039c43e802700520aac18f83ad075603c479d87789e6f13242a784e49e2f01744388e21804e00a418182a8865b0cb414b821b84360eaa5f3c6370c15124613982d117cd03f624885fa80bb3c5c43680e710fa002c00480071e6e22dc2948f49114a01743f287e71e85017602c8f491e9a22a4003800b00123cdc45b85871e2e21b47a8852910ea01747a78e210eb222843ca8a810ad203f42d84f5181ce)))) (q (q (q (ReplayFast.packedGroup 6 0x16642868f770cc63dec491878b1256246c54d88ef0a66240c483874317ca247c34d868b122621941f386270bb12f963a987dd18d9246e7bd89230f1624ac3a985990a1a246c4898be50e82242c2928f191205246e7bd89230f1624ac3a98f770122023464185b30ad61a6c348891f12361f745ec4be58122023464185b30f1601cc03784ed17c928de3188a369ef71e2c7bd4c07922e3b0460388f69ef716642938091011a320c2d9806f00e62f927bcc91307ce1d34331891b10ca16ec2ee4f778122023464185b30b3201bc0398f771246149c3c58be49eef01cc038806f19061eec3c58f7712561f7c47f83510ff2023c04887dd123e1c9c30a878f120e24ac3a98091011a320c2d9859900de01cc2cb85290a4a23bc4818a9b1bd13dde6418091011a16cc2cc850d00de01cc49587530f1e165c29488ef120e2a6c5194f75904205d2647c6291839308e16c8c2305c6323a7b9c62710393dc61548099163d3dbe10e83aa9edb0b843b941e5859a07941634f6b80e201bc039854f0b02243a7b4c5151755015e33380569ecf153c3d54f658cc6234a7b1c1b50bfd2e5e3a38b969ec31d343128e4e9ebf149c2cc4e4b9216161c7254f5d8eaa3d6e31087769eb3023c04581c905ea07ea7abc115022602640754f2f8cc61c82571c4571d361162121c37d05ce017c796813b02820c741e1879b04862b8c1524f2d85ce0a9a795c26f0e3d3c2e3268b069dfb1f743e14ef38eb61f12777c14917063bae00a80b49d9b0aa415281471d993b9e1528ee186860d140324ecf85520a942f585ed028e120c766c23100c9364e3118d92847308e471b4eb38c762aea747c7ab0f5e19f419588029d0709541d2807d0df1393e3328b989c8f12140a580649c4315243ce815f027204a2308c4c30c6a23dc20b852519e2391c7278e2107ee2e5424186111d0636a42c485af02c21422741c6dd1cfb161425446118dbe184412287209c9f391c47b8635082e14942618cf11c422dfa723c8f70c6a105c29284c31c42115c70d8af50c1e1b7c6d485890a1203740e180349c43005c30485030c1e1b7c66d4de98a362a321acc3590bb5375e31b8daf838e182a5f4c7470d022fa26d4c8f7001e003400888aa9b1709bc3934d3b9a6226ac3ef8a1a9a631f5c3f289ac998f26ac4ca8cc712f91a16028884f0d092146477800f002200344284ce584e60b4415b43598e563a3a003c00706b1336e0038e4e991b001c73e4ae9800e2ba234ac0070d2931760038de897fb001c6eb4077800e01da03ac00700e900de003803680f3001c03c4039800e00e25f8c0071b1500ee003803a91cf001c473469f800e1a7a5e7c00719c92e160038d30963f001c66d4abf800e2e1253ec007163d29660038abe94a7001c53e4065800e0192454c00714a522863a08eb31df9227630f8ea8912308a4138488d827a04a2438c623035e20ea414c22304191fc617d889106a21fc40038829054a089c67247f1912221c41a887bb0f1a1e2c152886303d22b940d7888d10761d043f84891800e00e401b82fb0592001c448807500ee22063c5888090fb0d441dc887c91230d44442c2fb078921c617d887091031e441d24871800e01d401c803700ee09bc1a8879110e20f1243ec141054d21c63c582c9074921b617d8c8c90ab123474147f18032172431186a919d6001c42c86b90fba29c41b18039006e0b3c16588ab06e234ea066c6b90fba1f1202ec57906de1f2202cc3e907c22962015c6d30c19009e177837d1a0500960ce82770535002e1c4800985de0b2a003c0070012002c02e802b00b2009401388a9019a223477987df113a22bc1778bfc819b009402e800b0012001c06688af025b14c470740cd804e22a4012802b0fc2227402dc64b112900a62988da8804f1e2c02c40258012001c00588b311020334448800b0012001c02d888d0c4e21c43ab874d025a00941678776804b00ac02c800b0012001c02d888d004a21f43ef8ecc804b002c004800700b6223406688910c4e21c43ab8059025a3c2c42a80250fe22142012c009000e002c02c802b00b62234779889d004e00940c3810b00ba0094014826f03e60b0c1e5405b80ba016c43687d18a6a36ba02dc009000e002c7108855019a22441f38871098e1d340968e3880b3002c004800700ba00ac452805910fa1f9445082f70012001c005802b114a016443e87e51142317442a88850fce227406688910e8e1934767878880b3001c004800b114a00ac02e805911521f5c45082f317e1016602e87d105de01741c4887109da016c02c8007058e1e5c1af83c71c8e058407248718016002400388b70012001c005805d10e200645e788a11c17149c5984bcf8056002c00480070fc63bcc4524871825a00ac02e8025001600240038871115e30cc42882ef1dde3b9c44686151e5e2f3c1c488a90fae3bac4524bcf8012002c0038871115e01741778e0b004a00a413781f3038a3bbc446802b1e5622943eb88a91dc22f3a795c0090016001c43888af00ba0bbc0128eef111a3cbc7738615186621440968eeb9e161fc442a4e0b80ba0e1c444c0e1058d21c6015800b0012001c44488a50fca21c265ac2f7186b19343c4488980561e2c45487df10e332d4450412d805601740058009000e1434096886d10e2223444488b71c160bc4796887c9113) (ReplayFast.packedGroup 6 0x3eee3618b369f73143c5d54fb78ad62f627dacbab12b53ece2a78c0a9f63143c3ae84c70b72101430d8bab0f7e17ea7d7c405166d3eb6298830916a53eae30d8b369f532e6c4ae4fa7929a09ec4a54fa582d60e6a7d1c9910cee262a7d0c09d02513e7e30d861713753e76029800d19193e6e06980b902293e6646989ba9f2f035c2824f95838a0b127c9c5b917f53e460da867a9f1f014c0078011001a2292212c4251f1b115422b847b07ed3e2e0b58a6e9f13010c0fe4f87808607ea7c2c25317f93e0e070850497fb014c5fe47018e8e1c027a5c75b18c1246e16b891a98e71d4c7a54b978caa2e5a627c2d3189d2a5e3388c728deb1d6c54b46f38de601fc37a47018fc61c0248bc625122d3e063ef885e80b31d5c582402180420162204c03308113b4e3ec8ed29d0f09d47434f738a363dca48dc75d12353d2e3a18f4a8ddb09d43764e918e9e3a4274fc7511d3d371e4498dc69dfb1d4c77e40c18eba0302627c765189d3dfe16e8f1c8cff1d2c33f4e8d8e9e3a32639c74f18e52a5e2e08a9699271d1c6494f618b763d82779c6c31de5375e36f8dd695ef1d7457b4f378e923cda7bec75d0101062e3a1818a804b1d3c0124855811221527bcc7db189538263a88e08864b1d441924ef58dca184a125c2ef1de9065e1258196811f12740474829832a20a2742c09d1d09212e029800f001a00444254f6b8cee1f9c78c4f5f80a6003c0068011115d2dae5b588e69eab02747aa48e780a60034008800f11cd3d660b682cc9e2f07245014b2b80a62caa5fec00f17f914de17c85369def0cc416e8f5e9d47066c1ec85f09c970b9c1c482c499230dc45894c879e2e13da635c01303522c7a631c74b0662310e1688c428f0f1e1c1f94c5986623cea620c6b70e0d30a63a287f8984f0e4c1624c2581b20bac1644c238ea230a2610c52d08b12f5e0cd8a88978f09d46684bb986020aa25dac74b1ded2ece0d78ba985f60a925bdc73f0f552da61b58ce496bb02841564afb83820b12495c0130171249e1b28bc69247030c48fc2730575245e3a38c8692270b8c60e490787122e22481c6230e822ee247fc6db16d123de7518e9b08ad219605080f88cf716e42fe45998cf6200a048c1fd03f6064c0d9408f87aa108a029c053120d023639f877081171d2c039c33104e60a62037c56f1755014e432892700a60234495806f0fae166429a892280df247c04888ff011a24ac0298865124e1d242cc85350a66248c481875300dd01c63e3815909e901be047808b00e201bc0398771160a18543108627059e245c4898b9103fa23dc0d782d50ff1247e286859892171d2419a88f38ab21eba048c0530b3214cc481850d011a24ac47989230ea6219449387db0e92024461243e38e92155c1f184e091e7014c29a859881230234495875310ca249c3ed80530e92024448585110ee22c2430a8f5911ed0246046892b0ea6219449387db00a61d24048808b0a52308c7a58773120618545ae48ef85b20af2046c05310ca249c2cc8e4b0a6a14cc49189030eae023448f87e30f711b562f481eb0bdd02360468e4b00a6166429989030a1a2194493874911de1b5448b862b184e244a36ac8ef00a6166429989030daa23ca046c865124e0244046854b1ed616ca479c08f01221c8c33188d30c86244a36ac0530b3214cc4818e4b080a23bc30a853512461d5c35a86d50bf523be72580530b3214d449187570a66240c048808f0e4a1ad436d86d5122e101431085fa80a723bc4798865124e014c49187d712561f9447f8ba916f61d5c2898749188223cc432892700a6248c3eb892b0122023457d8c910b652bee432892711e6014c49187e3123e1f5c495808f0b322dec27685390fca23fc68880910e4e198c3a4808d1ed61f4c1e488fb863e1ec2029c8f30b322dec26388ef0a2621944938091011a014c29885b3120615ac47d892b0fb21f6c48f88ff0c9a318c04780910e4a1c9c26385130da63de470a8c2091f715ac26385131842131c2898c5911fe1f9c48f8bd718c523ce5bd88ef10ca249c3a48091011a16645da892b11f61d5c3b087651246245c47b80530a6216cc4818f6b098e144c47948fb976a24ac4778b7b0a262194493874911f6248c5d68c6b15f523ee5da892b16f6131c477851310ca249c3a48091011a014c2d9856b1ed6298c27a88f7017a23ea479c4e117660f9c479891305da18b43c048fb98b223fc6258aeb11e623ec1c98aec976b2dec048808f011a1d745da891f1efe16cc2b587c30d6a1c943268f7c9eff014c7bec59916f613b429c8923176a247c43289270eba23bc2898749011e02345d68afb0ee223fc1678615079634441b18c078d6a29c25dac865124e2dec3ae88ef0a261d2460389230ee218545da4c0796f61d744778091011a014c2d9856b168a301a7bbc2d704e6246a7afc0a905290306060857909e9320e1778d02976b2bec3b88bb50c3a245a5bdc90b16f63d7c4914add87b22b725bdc8ef10ca249c3a4851f16f6244c7bb8e4b12561f5c3a9877117ea18545da891696f723bc5bd8c831eef147c4328f77124d2dee5bd890b10ca249c3a48091011a01c40378073063e16cc725857d1256243c7bdc7d71e753dde7258c9712553c6619187ac990723bc16782e1156623ca54dc48d09261c1a532c6b91831246e1b58a6490cb)) (q (ReplayFast.packedGroup 6 0x1d4c48987551ad6281a840c6e90dce3e7283fc6dd0dbe3e7283cc9ad0fd22852489c913073241e407082e9058d41f62ca80e10c0e142a83dc69f0e4141e648983990eae1d546b589d8a01f1b6c3ea4d6b85d2340a489c7550eae244c6b5906f13b135ae6b583970726244c59d822520de403a83bc41d083e003401d5075839e003c3778b76a01f161c3aa893f1346263442589c905c6147c807850aa0e7050c0c4500f86c629bc24b87550b0e1e2c50287e50a0a1d5419183ab0ef2403c12c86150e4a280245bc011001a003c45b506f85d2411a6b5c91316761d54166906f1ad6268c3c590718fca2812837c913059a2cec8378d6b83a22ff43778d6aa0df1d544d1878b140a1d544e487290f2e1e544c689e71e770c8c79d50618dc23e1222fc45f095211ec1eb49139226037c112858720c23bb43cb87d5072e0e241608c8d09763dc43c5906f054e08b41ae8143029616ca837cfff20c616ca776c6e30dc2323221cc4351dda10e2830c75520c22804489822501be1e2c50287e313920ba458f81af13e6300c2a7879513cd41b62a78b9aa0d73e143ea427183f607e41138270a0d30ba47ca5061922641948308613083e14047ce83970fa9418e0a480b4a0c3419448980df0586074464685930fa9415e30581d116d5244e3ab9057133a244c3c589e120c21f943ab87290f2e2bac4c350618b0227542a789c2a0af244c3ab875513b20b9c81e858b1f39244e3ab875513b2419482b8913133a41761c487d4a0af419430a905d13623f0482b84151f39417630a862713ae4166174901a9227089407280151226417424e9059084141763ab875513b2415e83281c90c25244e3ab875513b2419448989b120ae41642548e1f1f3941663ab875513b241a43cb89870e5210547ce81d10f161e4c47f89e113b627741918d5aa0af1d5c48989b10eaa27648329057082a110c7e08f9ca0af1d5c48989b10eaa27648328e1f096e3e72489c75720d208944898938844b1d5c175905920ae417483080d501b2419481e8c8d20c601e40e7860b058a184c30a8389082a26744d8822520d2270c28d8778a0d31f94833c78b13c1418e83080d520ae0bac82c905d207a323420d905d20b2418406a906320cb1bbc3788f9ca0c7417483080d520ae416430982c303a235ac6465061a0ba0bac823505f83623b342f74d9b9b36142a82ec7550eae276482c82eb1b7e0e641cb884b0b26416e2948dc4a0af416482b82eb01a202bc16482c70732027c82d81d90551416e08581390f2a04aa82cc7550ea61d5c4f18a070392309282bc2eb0eaa1d4c3ab879713c6281c6df8c250722074462e905581b214a428350538db241461328720a09f0c1c0c3810e9a9f18646a7504d898e1d7439e4ecb8d963b2a825c6371b15412605982a6a08f072416445438a9e150a822c34f069a0192413c33101ce1d2c14b832d037a209c0d045f98fb60dac3af85f90f89410e3aa875912e941061748ecca07f40fc49982d9125d40fe17182db12d1309e4a082e313490896167903d184e0b141648793071203944ce82251502277a112c2cf05be25540d18199054a0894108503d872e40ee0e882c4a07305f41cc80d502e136d63058db50c1d40de51c89d89edf0824007433d867e0cf4032434b8c5e2daa1a4c34b06920192563c56f1ed108863a982e3158d087e1108f6e8437087c10d5035859e1dca723c7470e962562029c0531c8d3b360298ecc9dcf014c7734ecf80a63b3a003c053000d336e0298cda991b014c6464ae980a62ba234ac0530d2931760298c5c801f014c007400d80a60032008c0530021366e0298d9a8d3f014c34f4ce780a6339a5e7c053179d2e160298b84957f014c55f4a7d80a629f252cc05314b129e60298a7894a7014c529404580a60112537c05314dd019602980649153014c45450338c6a1b74818c4150c1940be4f78af7143540b636d88ff0c121054595502b8552068c01b50298a2a31ba813c7e90e8a0b7c51c50258f161e3c4f84c0d8b763032811c22d036540861a882a701321fc41eb83f900c202d280fc05303e62a7c022501d85ea36fa70cc0530022386280dc053035e3b3a636c51b18d9406650a836b134d2b2e16c8acaa02f16c42da847d09892b2e3f3873f1595405622185b49dc3014c770501382960d72808c5030a1614b40714f8b80a60b243078f8b0c15403e28685250a5226dc49f862905c61de2527c755149d40363f187e5134d2b562938ad48f931d6c3e4482d80a6003c00680111059402e69d8a16a01326043ef8992986b0c2461a5007893a0f5423250058c76182a54fc63d153d400e06f82cc9b2306946c8500180f601fc210801501c93e860b38fa09fff05040c44ffd8cce25727fdc62b0c153fe630c895a9fef104c2814ff58a3e254a7f9c6c312b93e1e3278f869fe30b6c4a54fef898616ba7f6ca7312c53fae1378d28904f20244134fe98eb2299a7f3c6771e313f960c385b49fc7062c4aa4fe18c9e1c9a7efc38d07161fe27eec26d07993f6e2b787ca9fb305bc2d94fd78b762eba7eac0530e3e1c7413684c1179e29643dd4fd381ba01d247bc1ef11ed3f461b8827b057d3f3e06780749f9b13142d64fcb8852257a7e4c0530b4606145c287229f8f07145c44fc5838607e27e1c5270a053f060e8860a9f7f128c5954fbd880a) (ReplayFast.packedGroup 6 0x30763158b51835e29ea431c6670fc62ed23abc1d1059a307428081cc8eab036417882ca816f02dc3aa8863139108960e282ca816f218c05b8757044a2d444e14be385ea3bd25a8c1c909fe2d4483a83970de240f4641860b03d618c40cc879704121e2c4cd89d1138e272c4c2832117c52d460e484ff183a0e5c83b8613072e41dc62e86ef002222ca112c22512a6218e05b8757044a218c4aa875512b6393c16781c92112253c84189510a362f9c4af87e916a1393e0e484ff208e40f4727907520ee184a431c0b70eae218c16782df05c2421c0e4908f120e2672847c1c9211224cc06c82c8a1130724483508790c60b8416f80b70eaa1d5c4ec89a3127e0e2480e48638eaa02dc431875713b2422406c893f211e421a84ac26303e5423e3c580b6a1131d5443180b70eae27642c385050a5224fc3c590878f2e2814376898ca10b1bb449f5065838a0b326cdc0110832366a6bbc321173d218e05b875710c6420c0e4863d2062421c37888b707321b6c4ee87551aee41945c4899d210a419a843c1c910c618f430550858cce2922818c6ef2061420e0e48a9e90c7072405b875710c6419484190850faa184c28082cca10b072472782cca10707241cb8389073241d483b8c5d17ce184c37780111ebe1fa400c5065839241945f389dca0cb1f8c833486390c61d5c4d8851b039202dc5f38b5113b93bd61cc8ed581aa0b2a5f3c6db17cd31963338bb490c7218c6324e878152260474389aa9d2b107401d4e4f81c24192632c1c9016e1cc439484ff183a0e5c83b8a371dea317430786130c2a18dc377801110ae20ec42c8e4f0031317684585930019307627f82cd200641943b4803690c7072405b84ff20ea0e5c80e86f10c1618543bc87358a3e146c49a44ff8732319205bc7530eaa281c3ab89e309fe1cd407080b703a2317468b8bfc816f1cd43a98755140e1d5c4f180d9129202dc4e0841710c628fe28f89d2816f1cd43a98755140e1d5c4f180d9129203841128965183a26b416f80b70a42218c20f8f9d1bae2d4450a48638ea61d54503822512ca02dc60e89ad05be3b5239ac7570ea6278c27f85050eaa281c283841d1d2a0b340b7841f044a259460e89ad05be28fc39a8862947f003c1c7824d132e370c0cc473586c61cd4394800d071e265c1908299147e0c5a74ac7530eaa281c3ab89e309fe14140e881cf19b513fe3a98755140e1d5c4f1908309fe08944b28c1d135a0b7c39a87290392411c16682f5129242144cb83211d29421620f8ce7071e0e4447350838a1a08943a98965183a26b416f80b70eaa281c0e48ed4a10318c43074def99b6142a60ec7530eaa281c0e480b71bde42043a98755140e1d5c4f19083210e307481086df0c2530763a98755140e42043ab89e3210a0bc44a482cf0dba40cc60e860ca10f184c36e86df001d420e0708387059942063a98755140e1d5c4f18c83083e0e1c1c290889bdf1d4c50a89d31bde420260ec9c10c2a3072840c7530eaa281c3ab89e3210603840e482ef19062a7c1c28f8b13823234318841f13fa420430950838ea61d545ee8a069bdf1d4c3aa8a070eae420c4f14769883a184a05bc7530eaa281c3ab89e3044a42543b48a150fd226b484180b7017203646f78529030e01840a485050b6e16142624769a12a1d4c3aa8a070eae278c11287691a76420c05b80b905e2061c0a38ad0a107037c5eec2ef208d1da63a989d3212a02843b487330e522f743a989d3212a1d54503875713c608940e48637210e423c431909920060bd405d8141028e1eec30590831e99421616482c501c20e14842841f1f39425e0e482ef0c6e425a84cc2c901be218a84bcf8b190542563a98755140e072411289650eae278c39a89d3210e423c43180df013e400c823811706c60bbc4d68d3b0f2236dc4cb508f8ea6274c3aa8a0703921d5c4f18a9f211e27f4849c6312123069453d508f8ea61d54503875713c6072454f89c10ed208944b287330e520f9c84880d9211d42463a98755140e1da411289650e661ca482382f5211f38e44a450878ea61d5450381c90eae278c00b841d153e184c30789c10c6218dc4fe8a150fd226b4840850b21060022840c0e121023d84507501f8fc62852489c2470e4508963aa87530eae244c4f18a07044a407c280906ea03f1d4c3aa8913140e35ac3a989130eae278c112816f203e1614595501f8ea6244c112901f21061d543098a06a10705bc2538255204300340088862a03f08943a987551226281c3ab89e3039e41bc6b585010c26129c0b78255001d08963a987551226281c3ab89e3044a420c810841f210e073c174906f034605ac7ce8247203d421e3a989130eae278c3aa8a072042107443180df20dd408681090830ea61d544898a070eae278c1128949210e26b4171850b0a060b0c2868ed59daa183a845c0df0a15421e48987530eae278c3aa8a0721060b9c1c39087142a0df48468385044a072483780df1f16184c31890810942283c84580790346407c0cc82690421422e3a989fd07ae0f645e85021a1061d4c3aa8913140e1d5c4f1822521160ba40e4906f153e3e2c3188637142a1fa44d68351211a0a9420f81a30c261284810508d870e2cac17383851f3a0b22845ca1b1a761f8c1c38385142a421c20f9089801e41da843c50b210b0b0c83f8612a107))) (q (q (ReplayFast.packedGroup 6 0x28343618a04a28722744eb51418ca20fd289fc00d003128ae3f28c9e889b1e742264a23944625ec16889a89447288c515513993360b644b64547993e146c4d8444da25611340b488eb0896151c2d6444d889a2e5489c8548a27b15fc008491793fa274c50789c1143628542dd8916a27709d482651398f2a05bc1d083a5225615fc0088b2b1f3a0fd4164844b221144de3a6874313f144d63e3913393fa283c50a8bd11431430e05b90c31431440605b8a030eb6286280fd01f14321f6450850e381364402861c75d13bd35d64eb881d9d5624f2226c25104aa01ec895912506c61e543c78613089a44cc40e8385218635d42b5857d21c6112c3c19109877216da871c61521b23eec3ec90d393a6270450388c713c5430e88e90cb07b218546ba856b221135d68958b950a92430c475481d8f1e1e541ec8615073a20746ba844b1652434a6bac25100f60fd400a82f71aea0b2240ec795224a094412a86130f1e432c895836307b2185424f90e3089620742d650e38c2a0f643c790cb093e1e54892825104aa184c03d8b9506c623ac2a4881d8ad6438a24fc78f0f2a35e2226c78f2196449412882550c261e54123912b06c60f6430a91330ca6112c226849f070a447489a910b103a066c81a81f2a26b433480f89f914062864890c429142120761b1881d0b59127e12882550c261e3c3ca824706c618541ce900b221602dc24f85ad0ad64484866449f8c2a402c17481f30336127c40ec57d1039127e281849ea2670954123912b0e4544c64e88c9f13c144be4dc912d8a36272a475c3f507f20054475512b889211ec1fc5129993e272a893c06100c60d72892c43f07a20fd2869d0d32247286c50987e11355434e88790d2a2431f1c869511f93420cc44ac511da21a25fc3b18a06a03f1f5c80f5119a232446e39f874b12c113f627e8420a233285c3a28962a22f26fc5068a0513c2013450950e38afa438a88ac9fd14361d1c6bc51138e9e176a883cb55220e27ea888c0b70ebe25ea094c79d0251081e1038198a21f1f6486a51098f8e35e2883ca0d0cca284a881d03f0ee535e66bc8a1a893f1854805881c8253127c09485e522061e6465041cd8e7e1d244e74129893e441c21f801707b20fdc5ca910500c2440c00981290a921e64884800f04aa0d8c3c78651039944363ad875f12e9073600781cd194e432c0cd86150afa20742ed89fb13fa1f5c4fc481d994e432c40e50afa15e274a885d0dd143120762ed8cf7138e275c4fe881d0a224372884c013025216042a450cba19627ec3a689d094d727ec5098a6b1419441e00b83f507e6179423b9103a20644160b781690a91440e0078b2b049a0662880c13b025143fe05b8770a1fb09d457750e792b625544ae889d12a1127e00b90e708c2125424f90c307e51c263338708a1f704440898141017143c68138954a1d702dc87589dea1d3273426389dca1cf1e74874807d00fe1e541d290e70afe43c287cd04521ef0b9c15250f5930e131c4c24211802e0fcc0e08210a1e343c403e801700261e642a486f3025201841f9843f089212a2879c44b087e140a878c5e500fe005c3cc862f039e0fcc108c19900c60842873c79d21d2005c32083f300fa004c87350ef87e643b622584490b5d43ae05b8761140543a63ce807d172a004c00b83f721cf0184094857f0a9143964fa89d713e626d420286f4a1a7391c6bc4cf7a1a633dc4f150e399ee1f1a870c77121bf1cfc3a089fa981b1d1c606500ba13e402a86eca0b1de6280a40ec7c521ba2074708ce11141543764fa86c313e5436e5058b9713f143664df90d914253eee50a8a01141227dc4ee90d719ee3eea86cc9e1141a2274502405593ba280402a90d7940210144dd4cf78eb633da3e4c6c30f91329e65389f50b8227ca86aca150fb6269a869c76119ed434623d85aca19f0a941558301016943365098a17141a2f444fd50cb8e8e1d244e350c9a1921d943b189d8a19325bc3b08974a18f101462350c58892430e22585aca18302dc4bd876513bd42fe22390bd88f60fca85dc7d90f8542e653482b6a16f1f5c3e350b582ce02740754fd18ebe3f42859ca050a9e279a858c06100c60d7a857c5110afa278a856c1af05f60ab27adc0b705c23d6a855c5890b0a40860079020a15311ec24085b6a14f098c852c38507952f0e137863703f51d663a685d481bb1d045e140b7816e1d6406e50a38c861c72850c31f208a1ebc84fcd3113521f6c50c509d9816138426489d4a09301948229048a137068c7e2509988f613125b7c4c316dd423e321901a8ea7010c299811481bb25b406e89790ea625fc394908f12fa1f8c3c9879512ee41b44b8508f8ea6421e3c5897ea0eb070c84050438c62182202bc54f00ad3bd60d582ac9c9f140c282841f01ae3e726d5c5870fa933e6318860a98bb04646d540dd8eb202dc67c875312fe410c06e896918ba403c5ba838d1b5218dc57a4c5d8eb202dc67c87530b0e25fa06ec7530eb202dc4bf80dd0f1625f43ca89710a9e25b206ec0b70ea61d644bf80dd12e631743c5879312fa324c4bb40dd8eb202dc821862b01ba0b3c16f901b129531763f28c1d8f1625f206ec0b719f2410c3a9875912fe1b6c3158609083a2bd43058e1b1bae070c6d488ab0b2a1e5c06e878b12ce14144be8c1d129614a44b686ed125d) (ReplayFast.packedGroup 6 0x2763cc809c81c7264c6a48960813b0ee432390d5077246041f680e3013a17942409165231a157c00a816f0a960d8c30a918f1f52462c1ce83a505f64114123859d0799463e0b7857f0b36244c008518b8a9646248c5518d8afa038a8bec7df0fba269a8b2c6310771448e2b08064a1ab160407143b393a2131c4f040e3877202748c0801507a60f441f691950c8e038a160d0d5224504064e5918d13a5038e3c787950bca12042a583630c2a0ecc3188fa90a06142c160816b073a433407183a516560404183824703e53ea68808449203e442c8be9191163f35247d4895e85831e54379878f0892140c285850d02d60b0416180d90b4a01148b284a903e6091c70c43b38a96462458f83b307392c7e8cb918f10ea142c1608b1ea31f407c861919913a226fc4f0918f142d46660e690a0a32f0aac15282eb0169465632183b887670ecc82280b523270bf4152516788921ebc8b3517d930a260c8be850f130d462e87c900b2202442c882918b016a0bac15290a1232327444df89e1231f143c53b518d9de627228c5d0f920160aa416791010ee546260a4814b0555433603e90cca30f2e6c4c75185930e030c4985183a08a42b28c0c3b9013a2e0e3248b82a2ff1d143a18952a2fb29dc4c251778a3e144449c5165a03e45928a8d15122eb403450887e7135145ce4e889e1193e285a8acd15912c545464d58a170fd2284a669c27b19a50ee63cc83b8a27b05ac0b4809f00e944861938323129d445e4c58aeb13414456281844b09020fe2489c2551225433603f83a494d7437c4fc8747142d0ee604e855f013a12041fc8b7f22560f643ca83b902de29ac89e4f69a20e1eaa535d0cb0a9618547b4864b0c7244546538a6b194e441c86587ab0fb217544fb4f69848e09547b4872321993da612382552196152c3918f6887730f6404e8481224a44ac1fc844b0f2a432c2a58615222e192c31c8ca70771445e28187950a96445c4fd89d113c2285c26385111981445e865864f1ed144260c589da877329ac88387ab21aa16d41dc87829ed3441c80f87aa813b1e6404e4f0393f2286450b9121140531964b982db127902763ce809c904f03c4413409d8f1e0272473c9931416319450b486da11628648ab8772889b283c4e08a15140e01344f1409d889a191c04e4449824a27443a88962824b1d2c3a489528207265c50d896521ba2ed204ec79511ce422c04e844d06c61854081856b024a4464321901f0c6215f4324910b0f8e3c0c3b841298fae3da2092c129089a02743ca88e7024a0e942f2886d089611241f8904522120a92436c24704a2179417d886d054a011482283ef00ee02bc1d94f6993a2278450289bf1d0b131c7b44103824a0e9403f8ca1048e09442f283630c2a152487183b3223218c4321901f222e17943248b490a16140c7428103020207ca845c0b722222862473c44d0c8e02741c28795024a04a41b18615211615f48619151223245d480f88e722161dc42bf8f018022003478088b691cf15fc37c88e6a2a315fc846408d816e0232845c09d070a1e54092844d0bca0d8c30a91512232422c3189173203e445e324910b222e442c86191770a8e45e64d78515138545ce3208d1508f612ec00883f2a29f145428889ae9e073c0c4e9501fa03e286c50b87dd1425380e7018964a11711342f28125013a04a48a883850f2a422c8ba90f30c2a45cc8a7850d22f145ee23b83d307e545e688c887522f2407c8bb51799436281450b8a1312c6251c17088cea2ef44043b89176a29f14148a78502a2ef264c5058c65942231944b051758c8611328b9cf9d22e32d242855151a1f20b9c23b82a921c61522845c12520ee422c28591511f3a0b0c710861322db126c2d9409d8f1e027218bc99312c209d418b409d889a191c04e50d5a1aa443c3f389ac9e07270428789e2813b02742b5879506c6402c781917121861f1c8b651718afa02728a6c0b70ee53c0e3ca900b013a04a409283a104a2095403f839d089a17941b186150afa453486186131e060bac15480af00ee0fb48858dd3220b1d0c39f89d09ba715ac3b890af0a8e374c4c24f03824a0e8412a825100fe453430990c3073a402c2b585e506c6185443582cf1e062654877c9ab02a2286a781d0c31e06442a435cf7105910276092878f01390006000886aa1bb283c3338a14a1a3272c4e189af139222744e644f3933a26644d1889d134d049603e8ca1220902763ca839d089a17940948363074201fc12a8251194215248719171002a027409282c922e6453430990dd09e61df486850dd859e179430a90dd05560bac893818921dd43768058cf7223245b43b990dc9b6f09d46db51738a1610fc3188422a2e30e8403f8ca100ee38841f683ef074201fc321916f898a16ca8b6c9d3135a278c4b28a1922d70b7c0c5516994361d6c502516793a2285c4a38e5b12c545968808770a2c7269477989a29e4b274c4d6896512923c9450c516180fe0e6a8a8cca107a601e2723ce4722a1457e4c7898b13262f444c84ff39fe6256a8aec9f9141626f44ef8fbd1405456e4be896313c245666278946a2af25fc16a8964a2ab27f44f189c11f5e281a8a9c6c30f9545464fd874f12c52c1605b8b04a29f037c20c803aa29b10fc8a4514b8c6a184c8a4c3d10841451e4c98bb512c1436e3eb90daa28b)) (q (ReplayFast.packedGroup 6 0x2b4c0f285af089a46742868d8c911b44040e6901f0c2a22348718dd314aa486c2814a55a202073480f8615089a45548858a550b61455630a9155216a46746c6850d209e47da8aac2ef23e22e2281ac2e9054d3a1613782ef0785374e44691c0959b48ec00a83d3093e38842d8844b093e48ec1e98643159a44ac9054acd8a921e74475449f8f1e127c928864f24a21e543cc857d0c860f6431b8a6b218618546bc8ca722ba1f5c8d641298252498224fc79d2476027424f8acc97a3441c5358731016e17544fc4acd959a29ac2b5857f0afa160c30a83d90f321e54861925f17a240d40f24acd87da15ac2be8631159932364e784c713bd2b363ca90c30f32473c226449f8c9e1e542be90c30b0615fc3ce87990c8629ac2b5809d07b21854566849f1d0a32346e991b09d0b430c74291a0959b48ec2bf858300221e542be90c30c8615ac30a8267225646cc39186b5159a45528c8d1911315452e05b914a944f289c3e1526384ce0f228bed079143228443f089a8a0f345f483c5261940626f44e788c713bd497e50589f9142219948eb525b939a327c4ee4fbd92f60dac4d44e85a4b63a147de925d8a8e43827dec9c3135e3ef44e44e8593e626d44eb8e85138d496e4dc89cb13fe276c8978c14a4b314544ce52578932129c3915255993e274a929c97713b63b044a052518b02407a8cdc6e32335493e4bb836b134949364e089e312fe3a844a4524b94021f645035249a03225e2923c9a306d625d2922c04d135d490e2888a4ea4831ad459b523f934219b44d24cdf8d6e337a083c2ab020e0a9291eca1b0e92274a103c207001d48ee3ce8210a47326dc28a89d8a46f10a44c5449f8f3227f450d8747093d3eee2148fbaa2830dc47554211842248c48a052358d761802919c6bb110d48c63238210a45f14d4593522d8e8e3c62915c983131a26444c3889d131d48a618f87aea44f1ebc8908997129a3de44c05225930a327c4c34b839336327c4ce43f5a24247d44a6421184222e0c1fa518181aa3e72806d00d2301488e3d787ab199e199c4c88aeb134d488660c89a884231e3c108521f8d76306290ec1511bca1f0a90ccc19129d46b65028a0d0d8646b2908c997141e281c4bf8df523d908461fa8643042146d62b585b09cdf46d473785191361479e4c18369133147562e08bfa944f1f1c513919ea3872ff47ce82ca944f1b0c90a4211a3861e643ca83f50422289a8bbc5050946108a513ca270c92179430a81cd22f60fcc03091772116407c2be854921c63e8428291e7243545de23d806122f615f42a485ad0a524752513ca270c92422c80f8615039a0fcc23d8631089a46746c6850d22ee061c2d7856b1aff35fc908898e944f192430a8631203e11348ce908b039a0fcc8938a270ee547fe2b58cfc84231e641fa85e5013a47fc324917b07e611ec90c82ef156a481c70e8210a43301842be887523aa15228ffc7950f320fd404e91ff0c62486290dc50d0ee2239a81acf9d038a40d290cd17b07e60184226918b2186407c3e191a78ad6469a90bc1c5059e0b2a81ad03505893ff67fe895e9be737cc4cb5215931a0da44d151c38f32470a909c16d242543764cb8a1b135a437478c444d889a2862909c1670a91470e03e8ca123860fcc23d920a9beb37d44e9520b8b06482c2a451dfa3be1f0a908cbd91321483e2d183c8a41b286439f8a1aa417057c2d95209949a25ea7b7cf6f0331481e01b8039001148164b282df135937966f289a6a4073d7c41681512041480617482a4a3ff19241fa51fd93b2298c49f51fb94c625028fcc9bb128625e486b8ce8843b1c3410e8706a3ef45dc4ef89cf0a2625128bbd1771386146449b51f5866226028f9c771142d35be09e8d6ea3e307841e14b03816e2c0a8f7c96b175625d28f6c5c1147907360e69105142d44ce899896ca3d709ec4bd51e98e9e0a628afc099006d44d63a089c6a2670d944cd43f58f1e0fd25e8d0c3226644d45e8837122bd2f464b9897712f62f444bc43f58f320fd28f3c2fb0551479616a82e1125d478e4c58a4d12e547866448978a3bf477435d8979191226428eec98d191225d28edc1bf033147664c88d4912bd46e633b8bb487eb46e45bf83f4a3af27e46668a0aa3ab16cc0af8188a3a725cc2148978a3a310a44d343f58f2a0fd431e9101203e0f64862856b2266473e8c587c2a39b128465051cb93fa1d0450c51c993020dac4b351c782fe3a628e2c50701322fc28e1c5832189470687182aaa37f27845028bab137d46f61b2897c9f4f32c47d341cb858e0b1401b81cb1f3946ee1b8896ca373193c1fa51b793f2282c5cb8a16a36b24e428a8934a3671b7c8cd51b1932632244bd514b94d61dca646d14b001a32345fe82cca2971b7c0e8914a959b2b3439151af932a0dc44be51ad937e281400d89e0a35729ac6bc51a993160da44d051a78a923e840f251a5932a0da44d551a38d8630628d0d00b2217264c4d483692215467e4c78369134946764c9897b06e2442a8cdc2670e4546665bf85aca32b271c64f89d6a3230d944d0518f940226ec4ee897921d23a844a1518d8f8a462e8c586bb0d7227fa8c5ca010d862822126c24d048e08ca04ec79d0139460650987e9135545963b990d592e60b544ac4fa98c9e0fe26efcddf13ad16765058a111736285a1dcc16b1f39) (ReplayFast.packedGroup 6 0x9bc30a8211090e1c8c2308f8503e649ae0cd8a849c430f9c30a8065208a06144b185b31eb612ac7168947089a27826b3c64f244a26fc137809d13f628144758615248a251c935818500ca49bc13782fb078a49c423c85491ace3882938c4c10422121c391891308c21bf2935c26f079a0b3c06e51898ee21f5c04e89fb140a2744805801b11d6185403187990c9e26fc8c483e724d641144b18f5b128e11344f08d15095638b2935c9bf141a09b49358a04a4df3d6c4b1526d867a0dfc1e4401b8abe027432788eb0ee21f5c8808615201628144fd89bf0aba395c13791890b721e64506914524da41144b18f5b128e006c6a789e110ea25f2936c9bf24d7491402289471eb6258c6ed9266a4d3004c05a526785f606ac0f95207983226823b8c78f0ee139c61778afb156a481a630c32105be0eaa5d7c98704ea25523b8d1010ee21e6463087990ee2193c04e8615220239c48809269194e499c4db89ff139219b45d75269a28a1f0a933c7c30d8644bc8704e319c622532932c08901062424202843697d32fa439b83e2a4c309bc17d904507891dc604e864f0c2a1dc44de8799139e282c4fc8a1724bf0f9c5cb525d8d9e19ec11e87c4a4a32574193898ea2f31a0c19487ac908303c40dd4771813a1e642b5864f220218544208a6b0ee245e473a922510ea460c53391b39332445628d899a908321042b58a6b220246cc13580630ad629ac880877122f2143436a8e751b8a460c533837122c641149224841a20215ac5359115236510e63ff8841007e10e28d9c77122f2143473a8dc5236544560d5911496bb066c5ae5245860e48ee0c383cca41b263457589a2a39f05fc5ad51c1829201928bcd25d22f21dc2630ca0318c2282a8dec391071e38628d3c085010e0eba245c48b0bf546765888db10f8d0cce34183330f59072e1738413081e423455a81caa23300cc01885fe91e70ce447950e387d21a042ea505f9832262a636c18716dd2a4e1a087ba82bf057c09c8188820f130c29285ac813b1e643ce878f013a286c9068a0f0c86407c50a8103035e356c86e831f175102763c7809d0c86407a04ec78f020e1e64321879d013a239c54981af0bde46741749201046e46f4820905f069e014c23c85491f42438c1c381e4820f1e3c3ce8799013a440430a81070c86192488c82fb035e417c2f782a9054a1abc029814708f231b43ce879922e6473c1b191a698db462c88081cd238231b288cc6490c861e3c8808615223246cc3c791190f321dc48978e7510ea48e42a389c3248a496a73ac7351cea24da918c2e709821c6c25d9045211a0f12914d08d058d417e031905ea44b143472b85b10b5a061426080648dab260c28d8984820f1e3c3ce8799013a440436a8643231606bc2f78107237b410489392008dab1e3c3ce87992202185488c86430c92462c8d991bd0daa198c60c894f176a26aa36ac643013a17bc36a81db058a0d8c8b9521b930a30644cd5219a4322532909d18b020d482e4c88a4d12f1041e67f8106a3e715642ab8802a3e3034401b5129a252276a8ebc0b3055947063b88a4d230531b64c8898318da26128dec983131a26444c7894d009a261c3b982e110ea24c28d9c7710ee646c428d91aca363254416a896aa35b254c16a896ca34301d4457807705ce470a21ac7fb108610d20bbc17701f1462628d89d088d70c9c13a8314886b10d421b846b0961460e4b585e18a3625b204ec5e1013945ce8c58a70952715ac80f910114222a4c50c516786c629ca7decfbd143145760a185b2a2ab26fc20289e0a2471b8439151158ee6018c1678ee6a1e70bf48244e19801a38627d4c4c72051395e2ae9122988b14a47f2454586fe498a226c5291cad0fe67798a0a84231134240809d188a1e54226855f013a151422684810a961e643ce821107a218c488a90c314d618541fc8635203e441c3d59172813b11342af809c9b07272464f89d8813b1134240809d07f2194404e90cb089a12041fc85450a9618543ca879921e644046c18f03203e441c3d591309b071134240809d1f5117964d4833112c10276323844d0abe02722cecd831be5041e4c78997131a26045e48966813b1e7491883ed07a200542f28545089a12042a5809d0c2a07343ca87992202190c80f81070b3a45cc2b0922515d601945c182690ee247dc0c3830724520f0a850ccd92385041e80f91010902140c08384810a9615842d3852900ca3bbc134918322aa0f22083c50d2202073480591f30a96489c85091890556041c05a5155863e459a89ac0b714061d8c4bd510b8b520f22876ca0f12ba3de44d250d3a37a265284cc6e10fa9374e33689a09b1b00ec01b8508988b18b431c83f897a31d846224ad3a20e329c2ea4acd995e254c3a6895894ab26dc28d89c891d744dc89a89ce8a8b1514226d23b002a0f4c226878f11d638842d98647225523ae3ca88eb0f3211342b5857d0c8e1944865910707b2185431d90d3194e2952279c4f3134929562ea90e491d71934226488d893e26c428e8938893f143c2898934889b48ec04e849f159a00541e98e2121da0f4c2a4878f0f2a1e643ce80151c420f6422688eb00fa223428690990b5d223630a901f17a2441c53590e123ad11361e987990f3a00541e885e507de18c43c781cd0f2a407c2a48e210c2a223403e9213098a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c7d188d2a3c7253c8a1c99d182224ca86bc6771e4d3f267e489c6827709ec48d409b813604ec05a4785861a1e127e1c2751efd30ee4cc8c3b12653eee4fe8df5181e270223ec48508fa1c9a7d5cf9914012f6e3c78bda9ea326bc3a889509d4b08bc1524e47a31630625edc01b0c8e006c5ed8a050f3227fc4e4861513e6194492f89b69c833c644d14dad9f3a003487d4bdb8036191c5ed4d799b5a3a925edc7951c82447400d8651251e35e47e1879907f62f6c4fd8f51137d2f6e88e92a31c8e27dc4b989fd256a0dc45ed4e479c8e10a494e8fab1381391e50a89bb23163eaa6bcc01b0ca24a3c30a87991af1390600d86511f76391c94786150f32441c6bc8fc30a4e0fec70782c11c8227ec4df91691ea34adc7d54e4197aa4a8a6bcd2b319ee35e48c58e4113ea27dc8a189b49c83388421489bb21ae3eaa716ce2d13fa4ad43ec91e29c5b16e4952446f99ee11bc953920713f911be67b89dd142a226c48e89cd13ee26ec28785b907ce17549138e2d0d0611bc2ac8e411ea13e664e68f9913ed35e66bc89fca56f284c35d8a1aa56b27dc35d89fca567284c4fd89bf1436278435d8eb4a563121435952af92ca4ab64e989e318222522955cc1112854aa68f189fca53b462c35b8a0ea27f003c89f4fbb8036191c947801b1f761e5494e8a1b22d2284c4fd86bb0ca226fc7d583fb1f854a767dd8795003613b494792a3253a27dc4fe875b0d761f6460c89a117022c9a94ecfbb251e006c30a92a30ca21e6494e911d1dbe0b0495389a71412468c50a529d9dbe0b04953929d142943961f389c09f773eec4f0879513f64a3c509801b0c2a286c35d8eb50ca226fa7ddc01b0c2a1e643ca8fbb13fa19448724fbb8f324a3c00d86150ca23eec6bcd0cb13a627041f38d78a40f1f6435d920713154a9e21489d311962702952c6770852274c5cc89c0a547265c91bd23713214a76214929d14114a867d3873ca53f143c28b893696bb0f9c5428b5d09cd49ae93582a4a53b2fbc77981b506c63a2294dc9d1133626144e9929125331f6c60c51bba376261294bc9e30d86276a94ac54b18213fce7f98964a52726e436189c0a523272c36189d2a51f193400d4b9da196329c4ff8b9d1409006e3ca801aa51b089c11683c8a51709ec7c94b9d93e627245ce89b6a51326443f18994a50f28243f18a0ca50b28043f18a04a507315c4b05281818a0ae293fc38b071a38623b8d0eb0ee149f64cd894f184624ca93dc1af046d49e64d282d912ed49de0c5899ca2c301f48b052759fc6254a939c6152299287605b8a1ca4e32614932c18b130d496e0d59200a4ab129425083d700f1476603e807b0ded461e30a90fe963f2c7c8c391d8970702dc5c15225a38603540f2520b93ee26845658972a343058c0b58112a22f445c3d587af1f4619dc19189a6a31309a41e15131816e44c2894c9d10a22278286dc91524ca2402857c0b722513ebe4e489c31f5e26ba824c07d00fe1b841cd87d49edb06142d94d83860e0f2a5ead1210f59299e0698036947f12f4228486d8b722a0c01085d48ee7268c16f895a8ca716e462d409d8a660c0405981831a55006e3c78d830036027480f8f0314d6440430a87730ca6259443682e1129221d492a89e28ca7440400d809d1e06360c30a901f21c2194c51f89488ca7440400d809d0ca629ac7818d830c2a407c8708a670ee642bc167850d142a27f450d8677030e1eac5ea854b035616bc25e904894cf407c30a8773135a299c171897f1292274c43a851113c52f565ea87ac9b07360c04e91010036194c5358f03203e46247b689d70c2a436a8b2d20b138d3db630a91a112b245947b6893ca2cb21d48b2520b8a3e24f28d0c2fb0a4a15f44f989f70d7627ec1d38a7306c61e748f18503156a104c2078afb2341360e9059101013a006c781901f0c2a360c30a90e11392147c49f887512ea4894526879d1319482e00d901f013a3c0c880861524164384898925b128e147c4e8525b94261aec43a925aa12b06fc84a525b92fa29343ce8994a417006c7e48429203e027478191010c2a438492d851f128621d4912879d241548963cc918aa32b0b545e551898036407c04e8f03220218548c4857d1b06465480f9101244a3f228d5c2df1259462600d809d1e0644048c48a0113e628144e489a31ac61c0417182d90a2224fc4ba887513b1462600d901f013a3c0c5358653220218543ce918913f626844c58aeb21b6152c8d589d6a4df284c4d5921f1329462600d8fc9203e027478191010c2a4624912cc9f1c41484e0a08143054d462600d8fc90f3a407c04e8f0322021854870851f231146ae29285ad0886140a8c4c09d0036407c7819101231221d43cc9212a31324c4499921f1285436e64f89c69f93273421489d09c43277421489e080371e3c00d4d678f760f340c08a7c8037006c4e9809d13fa185432789c107ce1e648d5401b8f1e006a0b2c16f02c91dc65fd89de889b0da43e542118a961ec2094c2670db23f2200dc01b0f3202744fc8a17139e1dc430a864f137a0f9c86d401b8f1e006c2b587710afa193c094401b8f1e006c04e88eb0ee21f5c880900b140a27ec4e885b90f3a46243cc91450c9e26fc9128d671c42018485884c11a2a16cc226817f008a084423c8fab0a920fec7d0850a84230bec260864f137e) (ReplayFast.packedGroup 6 0x215a977c2dd125d4bb61868d22a5d7003c45952e98d6e272a973c651160d4b961908e54a5c7193438f52e184d206b47c44ea38ea202a474f8ea305394b7e299817d0b6136de2378a031b6e17043cc8a0aa5bb0fc4032448d8926123438552db8ab2139241ac533098620d26dbc46f132609d44ef89cf098e1d44875873c86cf0d9c6db4b3f897e2cfa96cc0ab09c94a2e3a6928a914314444504e8f9c6a3a3a912d0692449151e05b85468eaf0e5c3ab4d4f8e82353a199c7db06653d6e3a28f5a8a8713242a1529d8dfe4a72121c345048542e63b082b9018e031485c528b8eca4a2a75ac6251d69484667d92109143008c450486d8e9e21b273dc0b71cf520763a6881ca5031d949404de9816e37a296bc75d168949be3ad926ea44b0c049124f0d816e3c32580c75d1601440e05b91028a8f151c53b52d58fb62baa3abc6f10ead353e3b18d4ea5a71f6c78c52d18fb61eaa1acc74f06b1364e3a08d929eef1d947bb4a33816e28ca3dcc0b70f7139563a88e54a2f31d1c8bc43338e8e0cca7d4c7611f51438e3a390e291e71d2c4794a2b816e28aa870c0b721c1424e00b90929eb714847ad52cf8e923d9a816c635205940a605b90288e0302dc3804f73816e3dca02ec75d00b9358e05b8d62986302dc6185195816e4652933c26924cd4a762f9929ca59b1a8c72f50398b1a40e272dc0b71cb5429e17790a681bb186406e4dc98a523722965c58720b5327e05b8c9e90931d7c4244bad816e2eb2437c0b710dd4b2605b8a8ca58f02dc3bb4775816e1dd253bc0b714ed28d605b8a348b3b0c442ce4e2d874e38b27e3c3851f8d288e1428a22a58b0b9c5b64e6f8ece39ba887c7bd221d13f625184fca157161c85540538462014a7c4c3071f114afe042808707611b1e36381b91995310e1908c42a57b00f407c51fda3fa25d295cc9e3132e25244d6924d9d5a25fa237c78f08dd2f6e1908e5488df2f6c550846ea46f3b3c0d781fd03f2098c0e9521f931e265c4c6896706d63bca8c8c1af24013b3e0d48ece892312042f4446f89220ef42375019a032274a8c7c6c30f8940664a9896d2376313c49b4e4792ca3a7c4a44d7586e2313a248cbdb092227444f084c71c8e2784502889525862b744df8d7512f9391e2488963089227445ed89ab132a0c8495d92c1128d1246237849117b636e60d783031d9d2b7629a83050f1112465ed8b071b721e541608cf7089211bc7d38e470922263487a8981132e25344b385f986d617e2248ccf7092226b46f28cfe892333dc5ed849115ba277490f89e291ef23dc2f54491a2423e9c4e4895b12ea4af4168893f092214d418680bd18860a640cd80a10bd6043c0c1869495bb33dc56e895f243e259256ecbdb19ee3e9c80c84c715ba463c1b492c1125e17e639e85f919c9463e9608948a033274c90f89cc9c8f3e9c3ca8cf70892391c4c690f519a2263a723cdb90f2a0b047238969135a37945264e479b721e5467b8449058240647238a06a0330b0480c929d1832437616090dca03328544bc90191de628226dcc4491e162f6c3ca8cf71f4e463c6dc898d1392268c4ad91211caa4b0449f518f9f4e270c4c3899d12aa448472a92c1127136e67d38799258236e44c0899b126625a44a791211f270b4c7624e2da40e0b5c4964db99f4e36e44cb894d12ce3ddc4984db9a24236e4716894b1caa24ba716c4c71d5a33444a04db992a625b449b80c3092135ee11387269aeb3a844a34b9d86424aea56ece9f15ba2ed247bc19b18851a3e5eb8a7a88df1a3c23789d1132a432c5ed89e113f6281440e827b04ea25f49618962903b1d847c9446f88de1a3e2938bdb0efd11be34790cb17b611bc40e89f31af60a7c4da89f70c3e35d240ec8f70d1e11bc40e89b7140218943cc8b9c99af14d46dc48f788de2f6c14f846f0d1e432c5ed88f71f3e335c3c4830b231e35d63ca8e2c99af14d48c784290f2a493247bc46f103b2f6c6bd446f8d1e23dc4f989f713ae207429889b50c3e335c237897299af14d449e89a1131609ec8c882d7257120765ed878905ee0b3c4c5897304f64644186881c91ef1a3c47b898d246e335a47bc68f21964afc6ba868f11ee3e7c237c68f21962f6c9618795058211ba961c2ed0f014b0629a87849aeb1a3c8658d75257f28047b589a2a57b0c8c95dc2751ca935d62988d7517b64a3e17b87889aeb1a3c8658d7513ba3dac4ce4d75a57643242dc8d7521960c0c94752bb8a622f6c3c4528f898e4a826bac68f219626144e389cd1ed6266a347d28f06122f6c550928f05ee4a3c6ba90f512ce0c344c3898d17b624c475089830a621e543474d75a51e0b3c6ba89a312ea27641b2827b1d560c3449f4d75a51e23dc4d0897306ca09ec18682cf1ae94ae629a881c91ef432c94792b911ee0c344b7827b133a0c8c95e893891ef4ae486492ba8d1f130c2da85ad028a395c0c4807d00f623dc39387250d1e1bf295ece550606255295dcf9306063e9a95cc309130a2f6c3bf85270a6a0bdc89952b58ba60a726acc26f03f607f40c9902303660f341178d58a5671e2429a8531008a09bc0fd81fd0326074c12982510e4a16ac1e5524d9bea4932952c3e71d3d4a3e5ed87809d5b0d94756525f929624b409d8954a40f0b441698932a267266c49b913312da270c756c27b1d593e8e4c689851316)) (q (ReplayFast.packedGroup 6 0x1e3c985c98b131a265c4c8842913294c263b38129112630549849203808a480a984c64719ad4c1e4dd87e11331470e8e189d89f2709cc7c95305927e250c214893ca3a347444d153038c3e1bd2980c15307594bfe4bf8ff312e94bf61868d069f97256c4b289631f96256297cd2911391225e44b88d91232203a447c88f11a2244440752f7890a1aba97ac03b006e142a979c96312fa09cc4b1897d128e4bae1698c22a5c70994969c1c503f5494e50289fb0b72494a95cc64d10cd4ace336895ca54f03847ce529b84ca07ea61dc9a11876253a929c61b1509487e1398f7e90cf0c34433521d933624dc16b896ca407191c18190eea3f72a445958aec9a330bdc68c4f95871e3e525e5c2d1179547762958b0e96af03645ab4f33806e00e4164427f8e7a138413f827d1e653f267e489c8a3ab1a7435551d380c2017c3574fad80be06c452945f984e617e2771c55917fd1e163288784947b26747bc89e08b0311bc2c1857f159e1e3c2c0856b1f5a28f45038a052496477251ec78f147a3b8c8e1ce2113ad3b8e7f9827b1f92432c67b8ee317f542ee28789ba9fe7474c4be4a3d8f1e432c67b8df514793f267e489d29f5b11bc2c1857f1f5a2b3e17f8e0f211a0b142d08acf23853eb617f8fac947b27f44bf85b914793eb632692b2982b11bc2c08cf70ad6259460a878f12c63eb44af8e0521753eb6449878f0892254c4aa895b08de160467b8e150f323e9c8ea895c982b11bc2c0896512b6224c2b58959182a257c214878f12c530564a9895512b6480c7d6849f182a2542449c46f0b0233dc2b58893131a25344c089970f1e26543ed92f508de16044cb8ff30f1e26543ed863f25861e6490f4ff388de16044c2856b0f1e26344c3899525462de4718c64b1fe5224e7188b5311253fce2988aba91c714c44714b538606191c80d489396a6268c44989c913e61d342378581140e160c2bf884b25a6198c33b866d140227fc36c92e296a738c43c7846f0b0233dc2b58b5308de160467b856b1fe60b0490e91faa3a347444d051fb88de160450d89fd142a34f49534ff39fe611bc2c08cf70ad63c2c2ce92530f8e4a6c4be8ec123f6251a94dc4c70fb625a446389990c962b7475f8932a4a74ae48fdc64d15b93fce3c7846f0b0615fc975858113a6266c67b90cb13a24a6c7e492d30db2198c9714e3188de160467b894f08de16044b283690ad638c44b187cb0f1a3fca718c94f0fb638c28cfc649203543be0d78ecf203307f40fc824503a53ae68fd89769b6f38c44b24d3d860634f26bcc93d14c625ca5a1c1af1ee114de13386890db21c7a239c4c704ea3ae2112c2f5044904a66db8473025226342e08799131d04a639585810afe160c2b585370f1e2d0c5028327025228049258d5b0f3227fa094c84b13b227242b5920304ce24fc760897505e638541c28ca702520f2a5a1c78f050a16e42e0901916862d846bc83bd1dc716e44fd89d713ee1f6496b4d79a40635e470a879924a535e697989d696c314c41848d1896870a143c790190b72278c4fe8ddd16c114de3c7858119ee15ac29b8a071346281490a8b428a6f15ac2c08cf70b8214da5b0c8c7138114de29b8799141a467c5a189a48a6f1e6450744739b6e160467b856b0a6e26345038b6108e6224e3c78a0488e727244ec8cf70ea2263413a832708e6480c7d6893f136e02a474f829907ce0b3c69189f288e726341938751140e245444988d51402492c5da87c30f5e23cc33f87c708e61afc6d84b6184ea27244d1832102a239543f0893f140220b629a864d0f0914de6db858119ee15fc2c1856b0a6e261c4cb882d16c21e3c4c28751105a43d44c382851dc6260c202850f209a3e9c17983851af13b8e4ca8fad1dc626425b0c997130a1e3c5b08b79918e260a5b0c981132a1f6c97a8981132a2de45b045378f1e14da44dc61f148914de6db858119ee15fc2c1856b050a14dc80c889b13c2286c46389bf0a623eb495b87cb1c1e46ba44dc2850b0615fc2c0856b0a6e40642248cf7113643bc13a8bfb233b278c3ec89dca1df0a1429b90190892480c326832704ea33dc7d690ef17f624e44eb8e151f2625ba877c045050a17246ac489b850a160c2bf85810ad614dc80c844919ee43bc44d919d25ee191c4eb52f799ee4bda8ceccf719ae0c243c485a10a62011497b88b704c60f2c59581fa913735244798bb51d16155c33b88dd113624748ce8a14a1df0a1429b9019089209d490190ef25f2278c4eb8e15191225ba97cccf717f543be32690eea5ef09d45fd50ef8b920a147d680451ab140664e989c321de3f24323829f203143be4e190ef138e385431f901999ae4062877cfad21de480e3268cd6a1df1724022864d1ab30c246ac8c348a6f0a142248cf725f214dc5a9c9e3133a4bdc4f045378a6e2d4c87788c71a6626fa877c8c721de1f6c6998998a1df34cc4e04b53858209d45a989ab25ca251a5a9c275064e231c47b87db133224cc29880a905320b3c5a948f7935a39544a4453784ea33dc14290ef064e231c5ea92030cc64bf45b0921d142a26b433b8e5513fa252429b864511ee25fa5b0c64b09862d8297ec99902a2270297dc9a11caa24f2971c26525c54be64cd89d313a24bde3ed8150a5eb2d144c852f3918e26d2975c00d00224baa978c3631625215e0068011001e) (ReplayFast.packedGroup 6 0x68c84a445580fe40ac00b83eb03a6110e9338064824f03440758649224a035c2998307008634ac059940d07d6457c0d190951f3a161422a40d1860e110c06a8753016603ec06884b7097a3e741c2940c81a3010c183853301d6110c0688753016603ec09386510c9e192430a80cf219e3f941c4858b2449049e1a88425232e457c0d581e900ca0f0c1f5908d081a049a221c533060e010c22181871ead110e0758533060e010c0bd816d1a5602cc51f84431fc9433e80f9408947f05aca0690cf22be0fac51f50cf82d650340b68649002e11527c6c4c9098e275222ac4bd08a22dfc2d7442583460d4486740eb819e14cc183804301d601f406b80d5246e115400b842488ab14cc18380eb02f634ac05980d7019e0354021807d15c640640d584bd00c903ae299830701d6061c69540eb819e14cc1838043015e02cc07d8ecf22be500c22a840d081e3e74075826325a53b3e00b81a31d9e2d6400793ff08263e32a01d15f07d641140328269280d033e2998307008618f4a0580cf1f3a1054a018457015e126c5998b2f01d5033e31e83070086426c29980cf02d605ec03a8d2b082202cc22b845508f65036822918900c9502e0e3826303f55026a008fc9193e3c0aa03d40503f60f0c16181d2a80b01fc03d826303f62cac1e15403860e010c695845708aa060423d8ef5a08a3bd40325401a386278a9ffc03701d64ff60d181c103f14fee64f89dc8ea70c1c0c38752a7f3340c0e48f8aa7ef18bc2f453f593fa274c8728758a7e7126c25385b4a7e313244f84e8f8a0a035c74753ef8a9e30429f6c967176a252a9f5c99d27d314444cd52a99bc64aa2872c9d321ca27f29d7d3af139d4f9e4ca89910fce26029f2c969126609ec9e0463993a2185431686392196441c9b889fb173226fa9f1c2d712894f860d885eaa27f004489f539b9f3a2ff49cd53df831627729eec6311d254f6e13a8e548bef030c15d85f709ed4f664e689dd27a625e29ebc6730cea201a81bc18b206d2166008800d001e216233ec67d1dfd235e46b89a6a7ab272c28889daa7a7144458453d18a3e29da979d2f313a14ef69de89cca79f396c4a153cd8a222c12426c51110994f2e4e689a7175a250a9e4c96d14522b2a9e3c99d1fd225ba9e2c17b1b054f0e31d8c0088430f5421053c19d5626729dfd13313094ef64a18e5b12bd4bd63158608a3e725b44e4899b138e0b6466e4efb81ae3bea747c00d25e938d671a91f31d1d4eee7c4819303a54ee64b782d512a94ede4bc82d512bd088e057927a841f088c10753b5835e0c041524be3946e07249d98be314f14ece0e48cf8a6b703549ad4155806600bc0aa88c8a7634d04508934393ee189c4dd5341a6864d044de53af937a0f9c4fc53a9802a4ea29d6c99b27573fa44b653438c464d0a9d4c40f20214e9e02190eea74b0b644d053a394a64e860d68064a73f185464f539d8c5a38c29cdcabd0ff14e6630a8a76a72f0b540c55395980626829c9c02f01914e4678c898482870f141e5833d208a08c40a1835ea71f4d444db938d8c4e27ca9c5c9cf160a27429c4ca6312894e1e2dd8ca4a70b0fec6dd53398c7a4ce29c1c18b13a14e069ab89b70c522802754c9c3139a26bc75489c8978318645e081f6a6ff2fd44ac5031839240c29becbf510de24f29bdc04303ed4de617a804325c54dde0218ae2924727844a3896312fa0b844915375944628944b04ff1a3ca3fc44965373835a07d2564c30715914d269a4898ca6e328342dd89faa6df257c3118958a6db1d049b5c62321fd4da64ae895f1ab6258a9b3c50d16094d9628690fea6c7189c87f53618cc63a4a9afca4f14254d765a485e8a6974d2c4ba535b85d60b1a9acc62921fd41c683889a2a6af187431089baa6ab18848a64c7d84d231f29a9c26b035607f20d3c1a70bd54d4630c862113694d1e30e9346a69f09ac0fe822f0e414d36180901aa697268c5848a04a693256c1938a04a68f18a44db5345a07e1dd29a1c62913694d0631289f8a67f284c31189fa990b05ec642533d941627e43368a16a677071c67c5339838e1832138c1c904e14cde30f8c46a66b312489091f4a6671ba46d753319f16340a997c94d1302259c7bb8930a65b18ec5834b7996f2266a995c6630bd2441a986d30d12b12e2e5c5800ea6532b9c094532793560dac4be53258946129c3045323942a27f431289c0a23f1ebc33b911ea6430924122860aa63f27f498ecf6113814bbe97789cc893f127c605531b8bba0a3c39e530d938e4c3497d531993761ae44dc4de39bc627f298bc6070e410d860308360a62b38c45958a6f0c154c4e12a86f8807300e401d860ea5eb004400792f4a61b25641398972a617183c30482530df14bbe35c89caa5270bdc6814e318c1e3e14304449d894212743044c158c16129430741298f2a04a2540ce2d25dd0c161828a80959f125c2da48e3867a0f1a449d293136d160617b8f9488df0c3487d4129825215f43ce846e82531d9c567879d0252224c60a82ff0f1e38c447185812615493e982894696f326749868968959f1d9c567879d025211bc4498c150ad632542c08987131a2de44c24d598c9a356496080449ba73654927836b1ba54c4611781b2a61f030c637530d9d8224ca984c26b1a3d2b3e3b3879d025211bc449857f0b06305456793090b02))) (q (q (ReplayFast.packedGroup 6 0x3400880351f3a2fc4428830d0a6a43ea5f8c46f20422fc47af836b17d2313c45b446f97d222dc008800f001a1e54487846f0a6a22cc42891fb27de3c528fdc46f0a62215c29a885117d222dc3ca890f099e1fe45f488b71f3a47ec6d493c3283d11be23787f9261f0c0c3c1446f8022003c00680351f3a0a14987846f10a14c3e5f488b70f2a243c2678f010f061dfc17b86510c7636a48648857261e212a5f8cbf116393a76a0e902097e33a745f890210c7650725f8ce9d0efa2fa445b800f0022003445984c70a62215c29a88511f3a2ff45f88da90c76507e750884aa83b2fa445b800f0022003441d8019109604a49dd890e9d3b0044007800d006a2ff455183bd061209325f4c52717d136e62b58c8897e30e241654be9802200340078bf0907720ec74e8856958b33a4428483b8c9a2fa44878011001e0034562883b11660f9c3a684c91e0233143fc8781061a38e44284be9801e0044006803b17fa183c0944ac5884e18fc5628db90ff12b160078011001a00ec5f48129121e18fc4598ac5050a50742a5854f114a1a6c3c887bb19c60fcc2f4541d801e004400688b300762fa4094890f099218fc780941d114a1a6c3a884e107b217a2a0ec00f00220034459863f158a3d7c19882d11b5209cc72a877f0a6a2142562cbfd0022003c006803515893cce69f890e958b19345624e9d801e0044006803b006a3a72168c2f705a13a762988e9c85a30044007800d1e6501ce3a582d100e53c06007800d00223c04459541b89ba0a6a74ec64b1d393c06561850d0efe3c0432888569e03143456187830a3a0c344284ac3801e0034008850d17e238640078f0090e31cfc582887128363d7a438d0ff0c2a0b3c008800f001a00d45fe88711096293c561913e90e318541678011001e003401a8f9d17fa2f0c0fc801910e21fe416a90471155506e008800f001a2c1458482df28334e6c455541797fa3d2c3e1884b0d6a1832a0ac9630fc6257aa09c14b0ad1504623d84810b65503e1298cda9d9f14b4021830101ae034c767803aa81b18544d186190c4226849d38998998f331c4ca827b12f941fe31b86db0c12400e20f841d0a0a2e2e06b80d3171600da09cc52d008617a42f583ed034a06b45f8806501a602b404f8139021936466f58dfb01ae41fa67aca37083a07243188c152766400c01c8cf51b224a9aa04cae300fa3664a03c5ad0b6a500e0a28188a7ff0bdc6834a8b8d8e031c85c840915154eee2b792d6a73b24bc4b4894b12da144c7e180a9265e3cdc3ce8970a64342543e253178f3a27c296ecdbb13354b4e8198f9ca4cf42543e3523784f6237a912c9d70e9a270a6facdf50f2a344a8e4c3e721393e364a3813b13c1344e6898f8d138537ce6f9859d239147d64c087db132936566ca897c9b03360450d519793ca27bc33689e8962b2c544ea512b9e6e139c892c9bf07ce27ea84ac97106d6267a689cf8d1a2540ae3198c00a02326ac73ec54f133537e64f087db1339322e2ce8b1296fb4c845be4be9a5ea1b749ce4b4f8b12149c2824abb8ebe1f12558c64d157529764a88bb51305229e2c385ac90eb0714483485d976a47d479347eb99fe47243e24679934a1bd44d145bf8fd228d22ccc9fd0e9e0a14213892911d2229c4e990e50b7e2864313851b258e455c170894910ba139c3f58293015602945588c2b1dba19e42cc485d93a637d4264887513e11fae28d874f0c4e4b1c64583a721fe23a445384e709c20a4c0528ab1185637e43d2885d0fd516fe2df8427050a2d3c6ac89ac8b7f39f421390e513a627f43a7892911d2229c50a93232022286c5f486770baa176439b85bf0b7a067c52e84e6a023274c4fe8f610f1a283a73ec9d30a3a25242868ed699170a14313851b240a4b225a7cc8b084e43944e989fd0e9e0e9c416894911ee02a428e8b4e99170cc41908a1b0f22265a5cac1b100c9064e00b81931b69100e1ff840314851aae05e82ba89670b5424ac6271bd111a631d878088c70c7c7a144558e9a2d72212c43d07e50fae24e846687af4b8496e424d83f607e413481b2824f2ccc51b838714dd03ae0328ae90d5503460218307281609bc5e18f8917fa05ec068822d07990346021801b04de0c1c5e18f89038603440bd8065278a0f340b58147021503460308063097e06cc1f8869f262e114a00dc5330035033e1838043277607ea00dcc8b0a66034406980d901ae125400d8425006e103c8088533019e034424a801b01a6109401b840f06a2035c06c804301d63e74131924481d701fc24c81d308a2499c1f580648037049c00d80d101ae034c299849501b20c1c021879301d6098c12881f324ce068c032803707d6118c20783d681d71e6c1d2401b824e14cc07580cf01a2192406b80d30c9e0c1c02186a9003600dc22a81a3225644945ca90951f3a09342c98fe4849b1bcc73e401b8a66125406880d9019e03ac328801b0c92010c00b840f08d211441f5904500ca06ac933824d03a5125618380b308eb06046954469a2560f5c23a849508d1049e06880d701a614cc1838043024e11542078451097a12ca51fca111406297c50544b38a660c1c2598d2b03023bd2259c307016603eca064455806e068c84a8f9d0826114425990450549049e06880d701b2034c06783070086049c07d818108aa3e7477a83eb006e) (ReplayFast.packedGroup 6 0x1e4c4cf89ab22a2269439f853309862c8445580430c9e268422c899b202219b41ec84c909c21dac2ea42a3a0f234ec4cd89690f2226044d68205016e0c046458849036a02f41ae89990086193c299809d26a604440fc8a7d179e0a8c3dd435d8e86146c9638615183d08164b4903f144a0d741028d3b0f1e1e444cf898104f6235a102c99b0e8630a44d5876d181a1e7410290fe981b266c61489ab0eda1d0c60689990a3643fa614c74312d2289481f80b70f1a1e443c789a51302267c590827b14fd307e313934d1341235e3c689a5016e41e44cd88df11ad30364cf8969144a40fc05b88ab13421d0460689ab0f1a1e444d28981164209ec53f899a981b289481f88ab13421d041ae8d310eda43fc81f8a2506ba22ac4d08d31181a26943cd87a1040b08149f54c0d8f42267c3a08c0c8edb0d746988a25207e0b3c30a940d0ede4d344d086270c4626644d38d91133a0b3c0219353135a25a43b6879d133e2bdc1588f7c8edb36444ce8dd7135a25a44c08df315ee267c29988350986395c64484150ad600340be85ae86bb289481f87950f161e4c4cf89ab134a1cfc1ae86150eda4d344d08c0d8cda40443d5435d944a1e5c3c589ab059e08141ae4b218b8216ec4d189a10c624d32102d03f0a5208121aec793134a1e544cf835d055202844cd93eb1e6d0d760cd81af181a2682102ca25207e0b3c4d5873f016e266c10287950b0e1e4c4cf85030a0a269480884c907f6034c06b835d134650342e08c47134e17fc77681b50faa3e941328f871332146c60788d7934219e6321934c86bb161c83f88d6840b0b3c81f8a25016e1d9c4d6900b0cf208143cf91ff0a06141420e841f01a6035c45781a303863dba102cb210afa034c06b85031d2a107c0d181c30332003415482a5040a02cc1ae4679935a0b3c81f8a25281a307c4cf87990afa354433c4c1f859e289481f940d0ece402c6f989ad13561cfc05b8a730f8e2bdc6f2856b133a14a4281850521fe266c28d89990c9e2ff62078ece97e326ac4d18621117626b2467c621135a233c45d89aa919f26b429088cf134e1a6c4308f5b129d2fa629080dc95fb26843a08ac58c4e4b1a45bc9ab133626a44ce93eb1816327c2a7900b0f2a267a459c397073240c400648ab8c924d32452d3b319ea072451b8a6f02d60b22438c5950b260032120c7c304821f1a42cc30715f9215e0548f3690a325fc4b78cfb1a39212e17f87888ff30e9c1428527273a25ba3c3c5eb0bd2075c24087868fe30bdc4bb446f87320032168c56f118d00ee97d89c680734ba44e6403587ce24d200cc93d174e24da008c7d721fd003e31392c8801b003c008800d006a229400c878b204100d60058f5f0072386478087e510e1006601c8e1900163d7c3ef801905b200d200cc00f0022003401c8e1900163d7c3ef8f9d17fa22ac00c82c8806b003c008800d007238647808f490ee9006601c8e191e020b3c1748c290ee9002e23780391c323c047ce8011001e2ff400682d1116e006442b803b1096188400582d1116e006442b80391c3200ec425862108de3c04008800f001a00d46c6852910a24b1c7ad82db283100d616888b70f7a00ec42588b3227e006442b80391c3200d429485a110a23d6c3fc939b16b6307c5b140358076212c16888b70032215c01c8e190c4211bc008800f001a00d47ce8b7110a23d6c3fc939b0fe236a47c782db150d00ee459913f001e0044006803b17fa2162459c0391c320b4445b801910ae18a42378f010022003c0068f9d17fa22cc005d0212156002c6c68da90a522144554c2db258d22ce78082d1116e006442b80391c322f94237c0391c320044007800d0e7e1d1445287f10ff1006601c8e191e02003c008800d007600d47ce8bfd0a4a14248558a9f1096114c00c8f491135114e261864f08ad0b4601c8e191e020044007800d1f3a2ff41689021001636a4229801908de1fe416a92c9007238640078011001a00ec5fe86150c3a183c425482b979e1eea237c00f001a004400c80391c323c043f88f8f0fc621c2229c2d120421e5448784cf1f3a2ff40058da90022003c006803504de114c327863710ae212c202846f0ff20bec0f98ac505f6061c92282a3021511be22980391c32185416890211f3a2ff40058da91e023c1a229c26f05a240843ca890f099e3e745fe800b1b5200e470c800f0022003401d803503f607dc17d830710a2030c229885720522aa442544538986114c39385e726210b463de80391c323c04008800f001a11bc41588a50fe21e343fc874505a2212c37e883b0032226e3ee8a4e907709bc3278d1085a3003c008800d05a120ae01c8e191e021f5c438446f801e0044006846f05a320ec41582d1113500ae31b802a913700e470c8f010022003c00688711e5120ee01c8e19001e0044006803b17fa20ec3ee913f10b318dc307483b8ade0044007800d107622943c688590072386405b800f0022003401d8bd9282e18dc89f483b80723864780887088df215c780884b1e660b4401c8857109638643108011001e003464f88b285a300e470c8011001e00343eb8f2880730044007800d107600645f488b705a200e4425846f20421f843ec86bb1ebe22943c688590b822d8444d88568073003c008800d0c7600e2168c2d10ff24f0c2378e9c85a30b446d48285001e)) (q (ReplayFast.packedGroup 6 0x27da554ce7515523d269638f3392920b6c4bf4f2993f225ec50589ed139e48dc4c94f159cea2872783c9791e030b6c4a14eed8c4627aa655c16f19553b3e6c98c650ee901e603c8a1c9d3b18ec5514e9b82fe3f641e34e958d722842554c7dd0e8225e455489429cfb27944f48903920627aa72bc63704de07d203bd08d1ad501d603a80769c33030c7be4079a6824d0a03bc07900ee0032700ca1913da25ec4c989df191315bc6444da99cde43fa6c6c9e31853062c4e9468d8d1a130438e4a6b991625fc50c8a6b04de26b416c82591b5226b44bf878d0f36286c6cb899694d7322c31b86d31b52286438f87250cc61a243458b85097627f45358a1b1bae00340bc8c29036a1e6c4cb87ad245a0c7c6c689ac9b531e3480f86d30c6e182c3c6901f20161b4c50c86371e562e140c2826f0e4a12ec6ab8c8b143606d40e3800d1a62265c6c68c8b0da618dc7958b85069e455c4b2826f1aae061439284bb038e00346988997036a25fc05b92f110b236464a486ed13a536364bf826f016e473c1e4915725e134c619e8381079132960c38ca4995f14449634ca58a662b22649c51b258d322e0e48c298c6e39ca5f8c535151d2fa64e7854f13d92f6e36f86dd00192e962d985b1098614e257ec56f13dd2b6e52c83c695b310546c74a8b8b761e4c4a04a31915e32bc5188d1319621cf2518c5bb14621e344a04a319d821e346ef48af995e32c44b68969125e2f6c4b3459d931a268c4ba8ead127d16563e18a18840b164c2ca84172672003209cc9c70c462732069c2eb1b7d024e04980d3134e04e44c0879b0f221e744d289ab133e1cfc4d59011173504e651880d3134e024c05b813913561e343c589a5135a16746ff41398272266406989a70126081451a8a39160a45344d089a30a1a18549f4899d165e105c54f9075281e140a3b6c73f229904e606989a701261ee44cd40d3812608144b480b701a6267c3ca87990f1e1e744d689a5135626046f9873f1de6268c64581b50fd61ad456d40d381a626ac3c8878b135a37cc3c6809322c625a406989ab0f2226043c589ad0126380406989ab0f161e444c0820512d202dc31b876d0c15034e049820512d202dc3d0873f115e26943c9879b1302034c4cc8bf10da6322c0da8ffb1515034e45789a501a6267409c8ef1134504e639f8093040a02dc09c8ba5134104e645789a50e7e1a2409c48af9cfa22ba545c9a1116f189c8a648af8e7e024c64987ab1342198c39f88af133204e632091d51336034c4ce8093040a1dd428f8139126522be88a82050e7e024c3ba430f8a1a1dd2151c6db1bf5034e04982050316266a049c9690546253c3a280931a761e443c6878f130226944cf80d3134216ec187899d099e3292187c30f012614a469d878d134a034c4d090790f2237cc4c089ad0546253c1028969016e212405e85050ad61f2c36189a31b222664259899a81a7024c69d878d134a41e43c88df3130226b41878969040a02dc457899d0a52034c56c8848915f1e3c4cf878d134a26b42b780d3935a25a464587cb036a1ad43618ffb1345024e18782a3129e1d144b482050ece1e2c3cb89ab22a22604069899d012616342c580f113462a240cd88af13422a2c74d88b70c422664229c5330086114a45bc3d90ece22da545c5ed0c2a19048a792c6915f253c9f58d4e81e3375c006409392d20814151894f061e1e2c3b391510f2e1e4c4d280d3133a02dc8248be90faa0d8c04989a30f2e260458981b517cd024e4b482a3129e09cc3a2830f0ece1e2c8a88793134a21ec47e82050f2a267c4d5879713024484069899d20922fa43ea836315fa02dc2e082b7036a03c48ca8a89053243f418a8093018e066c050811703fe066404f88af079e29a4545876b15392fa635a86db0dc6268c00685c102fa2dbc4cc862114892bf63b3878b22a21e5c8248795133e25a4151894f061e034c4ce84cf017a2bf436d86e3134600340be8b6f2052266257ec0bd12d20a8c57e894e81a714a42c38505017a034c06b8eed15fb1f541b19194861f0c3c3cb89810f1626ac49982a3129e0814376899a919f130c57e430f92660c3c28f899a861f25a4151894f126626b469d87911be6313c4ce878d134a260410280b7109202f418785250a0a141c2b5841722a6268a187c933040a266418789a3119e2fa44d0430f808a26644998969040a34ec83c8791130226b4151894f1be6313c4ce8849017a02dc64581b50ece0c3c3a292c70f221854313860b0c1e30544d086df083a00340fc869b0bd216240d68505179e109467187ba983f00342c29406981b484c0c44b21a80616b257ec5871642229c2da807b28050d7628c92c685470d74151893312d21d9c57e87950f161e5c3c9899f135645444c0873f0c9e130c65b8b21133a14642678c0d134206bc2f683d9133640442704c0d8f2a267c4ce84cf270e2692590c4c30f2e14942c390490a0a16d40b0800c95fb0d741518933040a25a405b90791a761e4446b89811be6268413d93c11336147c64580dd036a2a7c4d1435d854624cc10289990a420d7483c8d3b15fa235e34d88608edb06d4645435d854624cc4cc85210ece1e2c8a8899906ba185431386211342268c7498c790db61a74730860886bb1e2c4d5873f040a4b1a151c20505461db44cc835d13351db63b387950f16) (ReplayFast.packedGroup 6 0x1cae1cf87490e861e1c50b844928060e7c3a484490e86285c815863f0e562b74901478791ae0e7c3a1875112c237741cf87510e8625843c789570c7e1a6c7a88aff0f021e1c820cd390c7e1e0434d85e90bd61e443dd8ce307e60f440eb908095ff1d444ad878b12ca1d0c3a889610c7e0b4455089549057418c00a809922ee47121cfc39f220a1e2c85e839f139244148bf89d3252220ac1a38351130a266c1b487df14e120ae820839f22fe2bfc882876711d6178c4cd89d30fbe42f44e492910e521e449f445e385ce0a942f181b1105541061cf917f220a42f44e4929113a61d9c4758bb320814a463c69290a08325b44cd836b073e1f7c39487c495ff42f44e4839f0ece23ac882917f15fe266ca0786910d4a272c3c589d3035e41049f0540d81665032a07c39f0ece23ac749917ea81b0bac15353e1979225b257fc39f0ece23ac882917f15fe0d443dd93bf179d2bfe1cf9105217a27243b388eb0d221a6c4e680390f1e27143c5879113a61f741cf910522fe1ca45388d1d06c646ec4e18aff05ce4b140698185156a02d285ec39f220a1e2c1cf917f220a1d9c47593dd01f6266c35281af208225b485e89cd0fd21a4439489d325de221a058c0b100e94efe35393e0a17b0e7c3b388eb220a235c8bf443b887642f21cfc9cf073e50344e693bf205611229dfc9cf281a273469c89cf073e50344e687910c662a845f88f0b277d4f062c593c0a81b273ca078aa1283a11243c889cf283a2b34a0692ed10d24efaa0ec9cf1802503e4e7863b073d50364e7839f281a272c394940f13a61ae4a0e89c3283e18b4551829f08921e3c3c889c523763f6aa0fc9cf073e3a74566541d939e507476f8acca83b273c1cf94198c5a2a82a07d417073e503c4e754178f16432aa07c62d154639463c5844896f302f47be439f873e273a395c449219618fc961439f873e2b34662940d0e560e7c8658acd0606300469e878316f23942395c39f159a3c2c69e8b291392271c4e68617135e50344e480390e56394629389c2873f21a46ee864713924bb47288937135e0e7c4b6540d8f1a11245a990caa80714c49fac3031a0d2e565ca82a4a7d330644c253c18b1a0032395c72b1489394655089c2982b149c57b89c28533128c0b6800c849b18dc0e4939d05ee0bd44a4824d059a02f450c860f0c160fec5ed80e113c614644f18a19016e37d427b424d849a4e6c9ce82ef135a0bdc50c82cf13fa25943a781c90c6e0d8c307860b182a4c54673899704ea0c845df82990336028489e8e51033137c613a8df0a73b072431b9330a73718dc7c5c2e927f109360e48637049a0ba47c58d6a849b18dc0e4860f083a278c20889c10c162f6c00b89fd12ca09344d68f0b1432145450c862727353b5617a8ed4849b072431b826f05de09341c38e57008a408c642539b8e9e0b7c9634db5802e36d236cc6d70db200329a1c16302c20b32245c6170d7a122c383534195ee277297dc957129e25944a9854f25a14bc6536899ea5d3014c7a6523d8c3245325bbc6e716ed48ae0b7800ca1a30bbc59a4eb580fa01fc1d04a918c761934323830315221e345bccb791a0b27dc4da89f3113a27d25bcc1290a6a18543c8850d1a0a1e2c75a8b7912fe25c416889749d6b13b48684b79994e13b4689874d16ba0d445bc89eb13ce4a7475a4b79994e13b4974923d16f20b44915813b127d4ba65038a15253a2912682c4ed1a2626cc916896a952318ec09485350c8e0c0c28682af0f164ba47b881db152234144da52e98c7613b4323878b19ee04a4326861515da0d8c3c68ca725d2462c91e87caa5d328544fe8a0f0cca4fd291ec56f231627ac97889b2952313b431d81291a2619343238a91017a1e3491e92e90ade462c4f592f193ce4bae75a89e4a5d313b467b8c6f140d48f62768cf709e9341631d864d0a1a26ec4db89b312d627046828f7d036a02f4548522d926a298c2b7878b1381484e4dd89bf136a10a44db45998b3227028ffc36b15ed47ee4698b8094b704a44e48c110f2242ca1f1c27325d5029e3a484c90a3a3cdc27083e3014e028c52d43738d9e0dcc53851cf871a0e2c006513f876e41ca890ca17143226a496a89929cdf107481845179cde277c4a28517137944560b085aea1f7252435c8940a15b250c28f89cca157407c8a6508d88fe1ab283ac677259d40c6281850702da3e92810cbcf0b6d3f663178fa49f1f47dc2868f8f0a0e140c0b68e750c7a3e969928e309f3b18c480d4f8fa3ee105c73ace75128a273c28e89bc9ddb3bb44f24f6f943648f43d54f5f942627ac79b89cc9acf05b47ab4aa987020032454c9d30d671ee44e0469780c2017c1a780b3215a1aca07dc8a9155203ec34b869921e52aa61a882fb04de29f45ad81451acd03ee17d88a906a21e2c55481c920de35ac962920101f63e2c794c1e907993c560328e8384d24912554caa905f622a41a882a503d24912554caa917bb0d445d44aa986a20bec3c88e8291530d4417d8f1516da0a940588099115229f45ee878b0f222aa4741ce831e520f1413181d50df3182c60a86f89e53058c86693149d070f341e381d51d06182a78ac35105f60a9c1a880b502821e3478a8b5b0c6233ca78ac35105f61e34153901b016a33cc9098b5a95531e3c74e908b035e23ac30a863d1e523c5455489fd0fba)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac03242b58c6203ec74940c9a4be285204bc7390a1e10143b084c9118e2a7427b8a450bfe15c404b82b5047e032292fc79513d5481e2a789cc9eff0c342978f34969f03845a74e81816e284450a875f12f21d6c9968a009b6b05bc98a4da383363a02540cbdb0c192976716892f12960b744b441b383f607e46da826b0365246e4a7836b12c91d661868f34827704ec18681290a6a3cd209dc7591a7204a48dd93f1025218ec3ca879d0f1e2974022813b05ee07247408b8f1b6a089c0d9413b9f4e04ec4cd891b13a504ee09d894f12ca497c4a6413b9be633ec09d894921ca3a7c4f1413b9f4e004c09d8a811336246e4e18937123625b2540cfa71b462a047bf8941126a24f449c8ed10b7619b41f384c72635368e4b49207217529763ac81290a622a3a09dc13b128d225630581dd0e491d66094863b112a1d6209dc99513c226ac09d897c8eb35074994940f0f1e441c9f887950f3a1d64a118da328422974a0f8942a843266c4e989851b4a4bbc60c4da393fa26846f18da32532262aa0fc94921f624c449c94211265297652e83e7283d508e4a78e0312ca25344aa94218eba4a62a0fce9f176a261a3acd10713f64dc44e88a13137e44943128758a83b46ec09454178026489aa07c1290f2a1e3c57382c089fb4c9427e930aa8074cb409453f1a78604a29f4c53100894c8e50a8013264627f48728e3ea49f493c4d353e593a64c7e507931f14294a4617b8f34a49f28544c889dd128604ec4bc5233883a1822912c52713a916662cc8964a4071d8c91951e78c8e42428ebc07d02fe162480b51d5939a1f644e951d19286257c3768990a38b47444d551bb8a4e30b2590d3f309362c828bfd17f02c6405a8d4d24f129145fe80b8f5103113a1e4cd89331d0e253a7e6c95f1f9a2562716ce2d240e253a8bbc1c3153d310e497892d188624c28a9c2751b4d450628684e4a20b159452c4fdd81fe0b2a072c64d01c935de2938b28946346ec4e948af8db21c8a072c77f0a6a1dfc293805b0f16039460088af12ca278c4a489d321ca3a7a457cc010f1e344c3bf80130a1a1e0416787910f1603945728f0b1f4e37cc7ee90bb146222bc4e18d77130d22be68991050ade298c457510592e245044c44a318f1633ec3c8878f126e24f449c893b0ade28c285fc07d00f61bf285ec99f06d2262204fc09f00e942ee9f28980a14b0e341e450818d6a1f2a06dc99704ea259201bc0db006d418e9f889d2a083004c39e4a5b94b624fa733c37122a5111e4ec856f13cd079e73389e481cb039431f869b0bd6079c3c040e58d3618fc393871f088e01ec371825504a61e3c2f485eb03361e4446b87810efe0b3c2868aa10a6a16940098d13217e1eec00a831f01ca0b347d382971fbb2594496895712aa3af44a544478d3618fc68f871f0e4e1e342f4878b11ae1dfc37e84470b4a41027e6c9511ec2254a7a8d01700c205147e64edb871a003274ec64123a93946242822f170a1a7c3584c7b84ce0e2c1e54b5f96be2f3a5d4cc7b0e452d7e1a98fdc91d71eec1da92568e5b099c852472987ce178e542829309cd10fe124800c87f3061c5af439f830e14cc2db4035806a24da0e6c9bb1372479c6ff40558602475a009c72d039a0e7c3a180130f22264a009c01300aa0e7c3a1872d0ea225840e688eb0f1628647288a0b0e520fe42f781b1179e178a1fcc72d073e1d0c3a8896111d606bc396839f0e8623ac00985ed07f21d4463c896087f30e7c3a1872d11d607343a88961087e1a943c58a1900aa280c1fc87e113520bec76643f98e5a07341cf87430f16286472883f880271cb41cf8743039a004c5e7875112c223ac74e89a906a21eec2f38ba89d3b01541cf87430e5a07343c58a191ca2282c35c8e9c8bc71ae439589a908970d443dd443f8f1628641b48371135225ec1a885e280271cb41cf87430ea225840e688eb06ae1a9c3dd839f0e861d443968961039a23ac9df8357036201543c58a191ca2282c35c8729054a004c17e8eda80270e7c3a1872d11d61d444b081b1039a0d5c15580a10a96017c1ec8eef016a0fb421f844b002647148fb84e29db71cac4d44e9d8e521caa728c72d0f1a0732396c72d073e1d3472889b51a7a2b32728c72d073e1d3456690cb084e39449128e9d13422a8c5488b269d3b3a7439690cb00aa0e7c3a687e10f1627f274ec72d073e1d3474e941713f93a7639690cb073e1d3474e878f13c93a761cf874d0e5a432c3c88e9d2352394457b92249d3b0e7c3968e51244a1d3456690cb00aa1e3c4f293bb1d3a27ca728c72d159a3b7c396839f0e9a39444fe84ed159a432c3c880550dfe26843f08b8116521e349544e51a82e1cb65a984490f160e7c3a88b5312ca015439687e1077a253a396c39f0ea22d4c4b2872d073e1d445a9844900aa1bfc39487910a4e2a9c4a68e050e5629344a78e0f12951cb61cf875116a62554976892d0a2611243968869129639444b28a630ade1e3c4ab4e5196a6394256ec3fb15b93afe18181af27ba07f411581af1db52b7635a8db28e571f8460c464593d21f846ff4055873e1d343a487430ea21cb43958a1112be27dc509878f0f1627ac50a8aff13ba15bc02a8add2586250c75f897880ab277431686452176015257fc64715411e1e4bc8a6313b91cae395839f0e9a2b343a18cc513f1) (ReplayFast.packedGroup 6 0x368c4c08ae704fd368e3bf853512622ec44c1850f098e368c4ca878105ee259c3c7878b13123af44cb4da392620e9c022854f13121e544cb932f129a09fc6d18ef6976300a413fc27f1bba2ec2705caa1130d31be5e6898697632ec4434827e979b30444a64bb19e722ec42938f1b04fd2ec64b389311306261428e898d0ec604a44c484c9130e46146374b0f8c7e1dfa43bc7e1163109fe13f896702523e8c4cb898d13122614973898305a2382c4c3427f9e7224c44c2827f0a1a1474587898284ff263409489891f46265c79c898b002626145d8875b099216e443b88f91172402495080e5179a26544c0854f0f56242c199868104fe201a950cbb1055e265c3ad899125461aec4ca945d0fd54026157898d0eb613242dc92a097630abc49889970eb62614009898b201226045d892a3132a1e344c7945728ba3e9c46f545d9316264430b8985099216e476f82ff06a2261c22a8b270a6248b2a2bc51d28ad2ec626480e5132a153c5e68bb10a1a30d25e6cedf05fe261c5e682d113052ec65d8894c9f473aeca2e8fa30f162652a2ec98b28ba14347a0545d825226244c280e5132a153c65f8982a8b7192487754598986514aa2bcb61130551560c382f10795360e0c38d82a8a7193c65b54518a3e28caa27c629229951364c28983131a18846f4544b8a22261aa24c93105c628d2249c49304762032a23c51b00f1336e612905b038a336aa22c38928870bbc1e2416584de130c327883b0e4e1a2c34d86a314fa2afc005cf6d030a129c0b283c904aa002aa1fd43f0bd5510659e869b14b23754a1fc7bb035a2f3aa1bca53069e0152a13c623193d203e98d880f19db0dbc676531b8d820db43e2522185be16fa904c7e9193d47d63188127190540261d391f520121f840728990906320c40de48e792e6188c4bc40e39422038c50c878b142e1e4c50586670f2a004c4734b5182fe16ca473cbe90f55038e30a931b14221ef407193b11442239c4ef90c316a225ec599943b0d6a48825a8c37115ee27b43cc942691cf2cbc8418b508cbf105c292903081c7273c00987bd26360c44508865f1406187c4de88e70f1a1e6450b8be92242038c700c2fb233d239e5088a030d761ef4880931b11ce467c17d82e919fd239e5018a0b0b821ef4880931b0622258447382750f1e29fc4f6465f8c2a4c6c32f8609146e2d4635a920881c71e343cc8a1717d2038a32fc61526360c4432f878d0f32285c5f48b512036038a5a8c3110c2a1e3450b879917d21ef41678b51128a4d340714b51862250dc3cc878d142e273c70086ed082e10745a88960a86f1e3450b879927f250ec17483f5286d197e3de86152636284450586b90cbe105c8618a4d12f650ec910465f9422282c35c87bd0c2a4c6ca1f865f241150fe5088a0b0d721ef498d92090be62ccc78b93f9094a1be417a93132003400416654279bfe282a32fca11137a187c50193b10c2a2ccca138cf5094a4c4a0ccc1a5038617ac32f8198a87b00dc03ac075013d50ee17793f8a84f280c30a8f170c1d4c6e4c9879d0f36282c3c88a171422004c5f48b9a902b004c27287b113a11d363ec881484ff1d3413f4e978e963a5a768c74b1da117e63b185f8978316e45e053078e9630da97dc2c1284d4a0600992faa42f1d3c98d44f589da13d28efc74b052d122e2dc848a839b4c1c0e64e358e9238d2491c0b71245443688691de80f31d9c03c51e784e64a02848c51b14ed41ae00b91e6944b005c84846c78eba3d3a33ed21714490e4e3a4867c82431d7468e40df8ec61b1a03ac12100e902e606f8074815b02b403a40af815e01d200ac0150171088e2c3822307260b1c070906a87270e64595422384462d0c1c95439926e24ec7a18946a82740444cf4393844601f41638b3b0a160e4c24b927b1ffe06bc15287950f16449ca0985b2a86f27b44e78f43142d088e06980d9184a0e641cb8d9b0382088c03a543580261dd2a19d00d229937c60548df0a863396c49f542f82e616baa13d427143550b625b8413089d23be05b88eea857143453b52af80264b1a955c793203d1dee021877a983715c40638c1aa3ab274c79e89ac91c71a2434886950f322d4c57f86470d2621a4960879305820c240c2942911c64aac8ea48e39436456c1b188e3235d4aae8ce854f255e1f64955895ea85327ac4f787d913e1509e4be92b7110e26aaa12cf391285508e4dd94218152507e28e8f369ca706147295327a64e286a48dc91b129547f65098f3912be250c4bc89a7243e27328f7c99f0992266a27ad0c923fa47bc27a8bab018624d23c3c7871285503e4d1899d126625a47508998a7e30f6484e53418ade25bc1b5899c9bb7376c50a50b3a16627226edd34113d52ad655a8afb00e92db6167901a96bb274c64f89e296170b3c62a472f830e14cc2d740b58a4a2c2a04cc0b512be2db41a882a50e5e1e2c50a878d0896503c4bc81af01311cbe05a941f12bd02d613a93f081332734152822f14121cec39c872f13ee33cc356847f013202d40c3839f0b6e26ec9d8850d16b9026604c9047157a28045108ddaa83f0d44a0ec2a503562f3aa07c27b27e31e444c85255a7e241141628b3b077e09149e08d6b15f607543ea94110f2647647c2925501320aa29f8c2c5078a07541524af180be2ba40d68af0a4bf12141e383c5028a)) (q (ReplayFast.packedGroup 6 0x3654959919780864ff42618533106a11641e880af23e20442896c50d0e3a1c9c22b90bf094a09245614f838b123e0a2c8c7a104fa4cf4a3587a1084e04d413e933d0b221e8c91f87e521c141fe2ff823f0bf52ae61b7930084fb1e848cd919727ce153c6e9912d1b2a1d8c55c8013099241fc9509061122204d465388d113ea19d413e512da4e644b42939456a4e744b4a2b8b5525722ca495987a12336465c950942127cd44b63d0912d232e466e09a8128a25b133c3d0912d1b2a374c2028b55105a33a4950512d9e162d526fdcb611ab11e8e3d087a31bf5418628e8bf29fc309bc56847a396aa374c331826f15a24cd49a887a295a3130c7f047a38f422b4495087a30a4243826e9c13528e12b469f3818716aa04d4331906115a21854a3388591e56126c12a87d30df92b46830818716aa1e8c33187a1225a465c6e984c30a663e8c6c08f4311760c7c1678ad0a25b1e8c2be8c9f28ad41865aa87a3026a1e8463693350b2251826e9d3350a361e8409a859121c11e8e3d09469267a1f5c6c08795232e2d5433187a30716466c5ba84c30ad6161c2d1933528ae429c42c8515099e365453192a08f47198c5aa87a128d24cf43eb8d8104de2bcc3d18135001a05fc1c693c507964a841678dd309864cd42908591258d374e3d08b5504de51a499e86630fae3604579800d02fe0e341e582cf27821e8ca3385b50a1a4b1a585c2fb04de0e247e38ba3230a0b140bf9060931f144406e413596aa1e845858d95026a4cf4319898f0db636046e987a70fb648fc8158cd727ce4acc7c992a09ba7374c91f87a1026a37eea34933c9ba71e845858d9516aa263c36d8d810ebe1ad4443498f8f4204d499e898f04fe2d5431986630e3a40ac26193e70f3a4acc99a91971ba650849504dd38f4204d499e8bf116a9263e5aa87a1026a4cf44c78bf12541263e3d08135267a2d5481592b327ce2c2c6ca886785a61bb209ad47b16aa1e8409a8d810db62c2c6ca923f0fca0b6439f927316aa198c38f82591b2e1e5c4c74135a8f648fc3f287a11616365416c873f16aa198c6e98dfb1fd2219c30a9335098629cc35a872104b204d2433d47b247e1cfc3f287a1161636547f48615161214345aa86270a2a148443394569bf751ec585923f0f423654584947b1616374c53986b5247e1f9405b84eb28fe2d54896946319da515c6fd946b266944b6a3d8b0b1ba629cc35a8b550d9644b499a8dfb28bd51ee3d08b55290a1b6c6c087d7290651ec5858d950cc605fc13787270986130499a946b160a0b3c16a83cd208a4acaa2fd45f28ad5216a3d8b550cc63caa807c58d201d520ea3d8b550cc63d4aa40c515258d263e4c7866d131551fe340867313e935863ae8d60a8fb153c5ff4b0ba8f60724585860aa8f718dc5aa54798586184a9c6cbf9246602e4a3c51678c6e07243064b4f8a424b1a585cb5517b62c2ca2b80e10b12142c3d08b550db636045a7933d17b62c2ca2b80e10d6a181c8b382cc969f2d545ed8b0b169e515a585d32d0f422d5436d8d8117b62c2c99e8515271951e630681d11bdd51de28a8b04a1eb1b7487a4b0b96164cd2a3ac7d718a92c2e585908328ad2c2e5aa87a10cc651d4177923f05ee4cf43f282f516164a82a3ac1c9206618d4681904702d600345ed824725c64ce42228720a71b1f5c2138b0503924e3406a8ed520de0e1c95982df247d4e361678b55254201141718bc3247d16469a8938c8b1f16442c7800ca8e71c7c68f86fca8e327cc33689fea8d334e45aa54678c2a362a13ec73d04fa029a83fc82d16a93d4e5ed8f5320fd403e1c6900ea0ff2f6c00682670e3d219e3d092a11f4a107ca378d9520fe219c1679467267a51a416c90d5038626840d18e56a8df0bd4a32507fa5421e8483f8867267951ae28d93e6a0ff4a845aa86370f4251ac7d28417266a51bc83f8d8127ce1f5c28d8b04a8df2d5431b8fa5083e375ca36c58900193e96283850301ae3e92a35c529254151a65aa863725422e2c20e87a1059e51946ca8867267a0b6486a89a1015e05ec294810ea8cf2d5431b866317b60034132871e9717107420f8b8aa8cb03648235463a8c627d43418896a8c719d4336888ea8c3146c870545f8a224f9aa2ec5331d3101c62bc8070a8af276c33689d6a7cf272c33689c6a66b26e433689b4a65f0e141c3800ca5cf01fc3709184a5674acc4ac52a1928219b449e5223a08a0f1c1e2818504da01928c2d3c10fa943d631a84b90e3942964e592cf13d140260bf90a49f473f948cd93c0962309ac7f040fd96221b3407e4da385aa09cc7364d698d9a2aba637c6371e552f3605b8d68976315d41b787c6951f061c42c42d78fca2c1213fcbb104fe0b5c4b38a8f0a4e4a42547c9851306261c28790f50026368c5478c0f13152a3e16b886912cd22664ca933512990b5e13f863b05ae2a8c4c292c112622a844c38da317990b5e5508a8f18de4f9c4ca80131b460b5c3c9922285af26149608931130e144c8c282af151e31bc9f3898105ae265c6f9889898df4b0449889851542261c8c285130f16265c3c78f7d13112a3e6378a8f04fd31be29a89851b4609fc498902b0a4e31ba6d1cda3130922664b3875f04fe1fac35a88989def16ec9354ebd8a4e3aca6d1c27f2786368a407c75d0666203a705c01309cd368e13f863b1c16) (ReplayFast.packedGroup 6 0x410c8019072e0e6400686ef0b2100660518797000208641b185270a6214d400c827d12de25b44b5894b254a25ca13ecfa704fe2b9c71690bb1d5600e44e140198f7a149c6fa80130a6214d42868795127624dc49e8035003213844a1854f01ca251a00cc7930a6214d449a893d1516250431286650031028e00087930f2e08641b185270a6214d428687951a461e2c57391610146456c5fe877d1a49028e31686db17ce36cc0eb91490bd900fe5c684c480031e5c13f85270a6a00044e18939007e25bc051895505a61bb483340a38a4e00044e1879513aa14c44d887bd1bea419c286854f17e61e8a01fc527000227644e1853113621e4c3c589e110d209f201cc955175e4b92000c78b043200043c983890f2e149c298827f10d23c2c009879509e6436419180392166374a01cc323007226ec4da89b90fce2f8201cc03f1d6e0c9401c403f93ea22744fb40018f2e09fc10c83630f7a149c6fa80130a6214d42868795007e13d43c5863904f62d4c1de8e2d22b6167489980a300022bb4476893b0ada153c85c83db09c118e65a98647077a29746ca42f98a9e326a051cead281d00fe29387bd1bea14c429a803f136a27cc4b98ea1127900fe293879704fe14c429a850d01460be407286ff0f7a37d43ca803f126a25ac7568d39133100fe8648e4309ea16e400984050c3613dc83f90db154a2c540ad8811086a200401f896d188625f201fc40519d200fa17cc0e50f7a37d40098795136e27248598c0e8147149c3cb821906c61ef46fa80130a6214d417c80a3136e272449f89750c4a0f9c2ce8c4f12b62a8c3c98a9115a5028e3cb827f0f2a143429385350a621ef46fa90c900260be47cf870304f613d42dc821906c6436c552863910fe26bc4d989350ae2030c27b82bf080e48b453480a3225518e644e87930c711c0e2dc896d12d60f9c20284311d6e1c0c5d342f9a3f22772179c9c9139626bc30f8ea884331e5c5c087930f7a149c6fa80130a6214d4286879504fe086417987a105f2298c572881521664d244348dd2902b439c3b08b550f420c9c54e89b9135e24d4333854f0152205254ec7611a0a10146238df110d22a725aac9b31a0a2d526f8cc4713953416312861f10d227ca572c27f0f7a37d48648ae515da341430f8df09a0b2bb46828df192b6350684289c89a0b431c31c4b5593ce431c4f44ae5a1921e8437f827f0f7a37d40098795059e29746918ca716aa341427a90e70ad60c9c3ea87b115ca1ad485986151f5e29142a789b294c70be4179821917021e4c29a8a6308d21df63d086ff04fe004c3ca82cf0efa365457383f51d0e1f9c9b483650fce1e84627943894c70bdc5314aed92a226bc376893494c71e04162903d14c51d96050831f054d0be63b2850d0a4e0be4179879527862bb2621c54f23912bb63d08013139242cc8e48b5313e51d9617c85310ec9298e30291848ecb4f0c4db42f984321bfc13f8b810f261ef42938df50a6214d42f982f90c7222744d7896b16a64a2c6824639937225047508976814f153c05342f98a6a3a2496182ed15da076c7b842f384321bfc3c985270a620bcc3c590d885e7086437f827f17021e4c3de85271bea14d4286878b128e0be43ea82f312fa09ec06186390f020b3c3b284f707f63502179c2f30f02181416242f3928e274413f8013059e0bb417989631be23a1a17cc5350f16251c5c087bd0a4e37d4298850d0ad64f043e68a6312fa0be481d42198a4e14c429a850d0f2a08646218a011a4a1e2c5094d25939a004c69289eb0a9e26ec8e489f69a4b273469182cf27864742621c5310f2617cc621878b220e3eaa621cb810a6214d44a187bd0a4e37d44dd840519d221a44bc4a9d864a27d210cc219188614d45c0827f0f2a279c54e895b01ca42cc5028793002634944d183231ba618fc961859c9ba7374c3d84d25939214c44db80e5140a2a8c64a8615194e27cc6e98ba6953b039454e4c438db646143ea86330b3e2df254eca0513924fbc49f42199702149c29885351e1608621efc93b01522712192c13511a508662f980e504fe1ef46fa850d0f2a3494167877d09ea00042b587d50dc61b84006814f1b2a1d8472180e504fe004c69c8c0122663a1c66483651d5a249c0dc81b722b624b4476893b1886031423583250a9e2a7410c83de9b2b25f4497896d0dda30044a54b818a4e1e4c29889b1138636545c089d904fa14d449c850d1ea22d4c4aa4f518f2a215c4ea4d958a4e419a5c0c52720ce149c4e1879513aa14c44d880130a1a153c5fe91c917012ff63cb827f0a6a149c49c89c31a460b3c37693c312a909f613e91fa8f472d4c5c041898f063ce47a890170612062217cc2f903a2400470f464b95ee255a2c8c63b166506ce81582f7039206ca0f7c64b098614c4393878903de502209ac7a1026a4cf45aa859100b64cd209ac591266a1e8c91f87e527ce04d42998bfc826b1e8409a8d8116aa164499a864f098632dc9e086630e3a1b8400693e70f4648fc3f285b502fa2ff65d692a0826b164499a8b550c9e04d25acc4d700e504d62c8933516aa4f9c6ca84c30f4648fc3f28bad2542010c33181350ece1ef48964ac3881e104c021850d17fa044408980af02fa068c5ac8ac29b2b1e8c91f87e527ce2eb49508591266a2d543d090e1160a2c2430a82cf05be))) (q (q (ReplayFast.packedGroup 6 0x40ee85288fd16b62c2c1a8903aa1b7028c484801321ba436c48891872035437600990ff0c2a465c48e861d27f2245286dc0131202189c570503d859e40f447e82e305b20b7c47688f511e2028c800d001121140f681e90db11ea0b5416d88f1003623b286dd001121242ec4768c33808630ca86cc78d2193023449250c786a243da85dc51f120942e619892bea167004c8a650a18fc61f7485089249b2b1f6c6ca50ab8fc23652852c7e5124a1f7c850c78b125142566cb88f8a00f04d43d54e278316241223bc6891c4e1b4c3cc866108ee401c6e850858e8a33aa833cd95124140f67d78900a07724a43eb8924a00314444824fd98106022421b4faf8a36241212dc23904b53eae4f78d6113c13e7e1708c549e3b0bf491d4e47946a2852465c26900c916665d6894882073aec2cc8d230b3221a44bf8647258225240818a1b13a60b3c181830912ca26b41398f1c820703943c681028b3316649e189fd1382281c30d85b91196278c2938f41142a040c4e989c1174e1e3433b8a1a919743944e988cb105a331472348cb940e27044e989fd142a040c465878d143532362948c8c9f2f061c91d8f6f8976347c3928d2925d13dae16a8969151e47927b4c26f28a9027e05c809e9ebf052c8b64f51a676461278dcc7b278139a673488e09daf2dd437083db1e993af625d93149d5b271c2a789e49d5314a47cb4a4391c2227c5214e8993da1f944cf4e698fca22f2721ca0b0fca2692716d00f1ea538563218f2a9c170bc41c48b750faa1b848504db5a64a36d2683c3091a0d37c63ec91b89bd71ef43ad8e81223a27cc70a89a29bb7273472a94249ba71f646cac0011251362630a92c89ae70b5417088f511da34e6137838928a93496133818724760f2c02989129a0b018c02f856899db0ee44a44ce98a3e2c1266dc6210ed9335e0c589e29937011463e4c43a07646041634bfd8a523e0a5f3c22d028e0192531ca630f3a493a5f0d1ff12d92a7654e87c283cf079c49e89731d82275a5c6c79d0fd5111ea0081e7088e15bc21489ee96ab50944e689eb27de2772576c54f25a92a763e293412129298e9248dda922f12f41f884588f4735cc4e140759fa601d2381cd4904fd16460bf8d30861701fc03d85968207274c0818a1b0616191c507865126450c2e75d931f0f2209fc5318aa113c626b4960894910d24932081c1030e060c2c2c886471542335c9568aa312c916463818a0f142a27f45b0931c86171c0c2a787a913e204a43ce830b0c5a348c14f8cd715460b3c7d389491d8a2592185c54f13e204a401489168207283c50a86670f42004c3d5854f13e204a43ce90dd02062a8c014862d27c900661858a9d0002283c00c87a10cce2bb43d1801313a616447b74aed86160004531ca0f16c20ef49914591a1ba153c98b40198616000453186b515ce00642c8897e803300041858a1b15da4b044a48b5513c626b43c88018970322cc6b54b3193c2270c60189d6953b2a74185c7bd061650947408a8b14261e3c5988b8112f22e345aa89dd018602025c6caed0a1a1dfa5c0caed160d2a2e977830b284a1ef45458e030152462c5c08979171a1e74598854f182227746f3941f26312e36a12886704fd2e06977830b284a1ef45458e0301521e848c586b525224ecc286813b1ebd2d5e551910e95170c2ca128a8b12f22d5c4ee80c325de144c5768b810f3a3df45984b819e721ef4551924e96af3af48c54a8b95da4b0a185cb570d720c2c5068a8b17024bf4883813b21492e0629a8b57a3164f0c97786b90f7a43ec1858a0d1516380c5ab854f13d21e7413f925127b637841de910717692d5e00986b906162834545918b16ae2a9c7b44b578d721ef487d8e0325de149c60889da8fe30fec6b0430b8f1e2cc41858de10fc21ae4576878116aa276c2b788390fe12d565768aa086171e3c59886b915da1e0414f877f061614349778b551542276a5aac4c90ade3ae2598c9eb0d7227a2590c665174d2c561f38e0a95db18ec5314ae58a9e314256ac37915ed2a2e3ec8a8a95a71d746764acfa53a281a531cacf2316298c000929c959f462c54ec00114292a2e0008a0e94c700045034a1f940a284c35b8a0c922f1e543c7891693eb4adc502487f943e205686f87672155200631685e8840f01fc0df82068fcf18f45c747cd884e511a3d1c70322a11df65d8880d1d9639a23a7c0ef17891c0e3d0863980020b022cec405133113d66f5852d01ae3f6428144f3925a254c1dcc51f258d028e5ab8cda8003000478d80a28313161c2818acf202d028e000877f0c9a13d4000878301461f343c98ebb1e7247641848b210311086612a83b88147028c10c427d8e8e3daa10cc27d09ea1e5c000877f1d760864279859d13b2161c56a87d502d6458432681888b3b13d410c84f31d7626dc13e89750f2a279c000877f0f2e133c3268f390c7224fc2b58d88843300043c1830900021dfc10c864d1d76254413e894b0f2a255c3cb80011e7224b431c856b0b0e25542678d888433086475d80010efe09f42ce84f50f2e1e543268f390c72161c68990c90e9e30fa31cc7d522c245fa2cec79704fa3e9a27ac0011859086610c84f380022c721edc17f0019086610c827d80022cc210cc797014625644d0800104fe0c8476b930d0147000498740199d5a09fa000c0012786) (ReplayFast.packedGroup 6 0x247485090a480ab23fc48e90a10ece01ac03480670096011c024805511fa004c47c8faf1202006c7c790a51b8d23e647f891d21422f0a02ac865036a020c47a8437016e0154044ccc911f101560d788ff123a428421b808912321a4c34a8ee100aa2414a2888ec8113198c47f891d214202244828b25122a18c49a68bad11d92c9630e8c4091ff23fc4824ab7816e1ad45928f4c91ff190c47f8fd904de2cf455b87d7124a1a6c8d34ab791fe3f64137864310ca24a455b8915038e1b6c8078c170e492ade47f8fd9125232dc480851b0e8610dc7ae48ff8e86190c4328083086e062c3ba89090a36147c48088ed106a105c6cb826f1076094c0674865920a4724494917f11fe24044328911214224748ca84370f2e23e47ec826f0f162adc49288f10dda23b476dc187060e2a3c9228c7b1ede3b6a8e4d17f11fe240448288651222428448e91950fbe1f5c47e892504de1a6c59e91a794b250fa825c4c1209534a625d8d290b59465647f89010092012c033806900d6011c8ca8643111e466e48288658e82146c4325195a1be45fe47f8901086e004c48290f78a361dd260bc4bb00190ebe1b583ae91ff23fc60b8915153e389a81ec8ed207a1dd286ec0bd1af940f628685190b6a16244844e4d82fa16da47fcc17122a40f44948e4d11fe247260bcc17207a24a486c8e4d1239436681e89291fb232de32784c3196e4f0441d8fe104de1b84006817f2012014c2d94c17982e365a864c08311ea10dc8644d9791fa020c47a84371b2e24a4864c36b234d365e47e90dd010623d421b8087010a0ebc6cb836b11f21e5c4944c17886e004c60b8f8711da004c21b90bb0ee93e1e1378f86a14b10dc51c4e27921210dc713503d8fbe1f5c3ee88fd124a24740b2cfe102ca1a8452c4f87860e3e1a81dc0bd232939763ef8fe8982f28e448e42258a9e305a07bc3071cb9020e21b80f711e21d140418775044a4002041c0831fb3429447e4225a07a020c47e843701b22ff482d85870b0a24a400687df044a0d8c8d34bc3886e1dd2041d0d901ee23c421b92c900ce01a4024806b008e012c81d91c9010647d46e3864905de43dc864891d124a09bc59e8fe122fe050a041d0d90106242481d82ef120201148cd8915039228dc5e183fb123a43dc7ec51c9a1b2020c484903b230e24048cd8915146e18c41fd81271fb23da487b891ca33718842028fd8a30f061c17785330c9232940218d2b25c2035448b8065028e0524a02800d096e366439750d9a002020e0338069009201ac023804b20760bbc4528dc721b224948bf91870105385e3eb8774810710dc0418085058e407470b518780ce01a4024806b008e012c81d82ef114a371c86c8925230e45fe81d80f711e21d1421b836307124cbc49490db0fae2474779864304de347c3448918a1b3019c034804900d6011c025903b05de22946e380f711e210dc3c5878d1252225c86486f525920fec85d905511d9432681d90f70c422474480869b1fc140ee024804b00ce01a40358047111e432486c917f123a428481d5187a03a40f28bfcf692079436686480490096019c034806b008e03dc4788745086e0e24997892921b2371c86d891d097645fc2c284a7121220ec28a8900a2ff14347f2903ca1b71f7451c50d9871224a407b88f10e8a10dc84b891d21ee33aa864c0490096019c034806b008e223c07b88f1086e4b2406e90f70c4e245448e89010392320c819932ea07710dc51a40f785d240ec86d80f690cb10dc56240f791da40ec21b8083010a03dc488886524f503de476903b086e020c04280f7207610dc035806900ce012c023804920de03746e3503ba07640f685d88eca077400466fc2e901452ea60d790c6886f0b3c05b903d086e23d416a82db05b223c447688fd030e337c1378a8f1e3a0d8c8228351098224946b989290fae2ea42d9856b0f8d2ea62428ba89ae7130463d838d278200342d984852245337e00d891d19be24a46b98e4d8fc643726b9c9010c521e2c8644cdf8036240448e86290fba337c35c90d91231337e3ee801b120218a47264437a07a0b3c6b988ed05c20b8c47888fd086e40ec48e806b00d2019c02580470092337c0e491f51c96223c494916d8fba4db266fc91d21ee01ac03480670096011c0248dc722da24a43c98389112e337c92a944499bf02241a889250fc6337a8b6c91d010e02243ee870ca07701ac03480670096011c024826f161644b449489250e7e1f5c81d90ff0c2a45846e38619122206bc59e90f8a2c31b7403b51338c862cf281dcb0b125244b449287d70e7e09bc41d8901008a44cc87f44378d6a10dc48e826f10762404022903b226718543108b91122940ee21b891d225a249439f86b5207643fa896c26f218e0d440d58bed21f72f3c0c28a7d089540ee13790e7125240ec3eb8185124a29f47ea92310e4510de35a90e7125243dc21b50e7871221d48c24d73a07a0b3c86d88f105be1d1447e8d7321ce247487b90fe886f1ad404180890d7624540e4861316660fec31e8437120143de311861d122247d448a50e79ae60b3c81e90db11e20b7c47e874504de2a3c99791871f2d35ce167903d21b623c416f88fd030e428448e826f151e48ec6b9932f125212ec3eb892514b21a845af88eb0b65436e86d90a511fa061c81d90dfa142247286ec78b1249)) (q (ReplayFast.packedGroup 6 0x1ce415e88ad0c0623643bd88b5006200bc15d827b0f2e22e246cc76111921e4c46c85c1016e1dec45a82d51162006c48a935122311dee06c877b1c15180e45e82bd115a23843b088c9088a23a4018802f25961e5c45a88b906ca23ba15ec7611192238422288e9057a02dc30142bd91c223f422288e90e7223d4076876111920d8c15e88b507320e5c438800d0f16239473484bb26ce501a15ec8e1088a23a439c88f5016e00c401782bc91fb1114474873911ea02dc018802f11fa0d8c1c482bd116923f63b088c90c071e4c46c85c1006200cc6d586b50c05164e2c9909891eb0b6c17082e3116a22c458588bc8ef7092c43847558f16239239cc8dd0c3a111447480b70066311c3c988d8888b23d422288b50eaa22b416d88ff11a200c401987390c42230448287bd0d121e344308fe1118a22c469d8e5a8e7302dc018802f006617fc39c82ba8eab111445a80b70be600c401787550c42186446088d100861dec15e836306d62a3c45e477b916a0b3c16a945b11611d56018802f1fa222e43aa82cf05aa0b6445888bd06762d9a3aac02f00623f4445c88bb0f222392222c4450ec2232448e867d8b0a416a222c445118218843b088c9123a14a47c1800d0cfa23f2222c7611192247406c852d016a11143bd8ca502fa22f400687df0eaa453247ed14d0fba1f7c46e88bd265e099ca2a47558c2a18749bc88dc888b0b3c3b088c901b202d433e817d0b12044c2da84450a1119f63b088c901b2003447e80d30cfa1d54122945491fb4cbc59588bd184a23f248ec8ad123a22c4492892110dd24963ee87d70fbe237447288bd02ca3d6c460491d923a24845278bf50eea237446882e3122a22f2490c51f118924763ee87d70fbe2374472912d117924662868d16922b0bec55989118c8606bc1a78a52921b1a7459c48f591ea237247fc0b7006200cc47f490985aa22d247ac0b711e9241645f88d892031d6c00088e891e313b40aa476191e223342678761005e00cc48088e109f615bc000810291e323c447089018ec213b446281558a22055247fc6190bbd23f616f88b091eb00c4019861d246923c62f9812891db13b42878154912f44a4963488f8c6a2df2432c96d0a2225ba425d14f1362146c4e1474793d603944f6451386d64e54993443782f63f3c56443af8fb22d52044cafd13c1015602a897c810f07ec0fe81c3204502160428b69126626744cd9413182102164b7892f12da25c4054851328f901a667d8068810701aca0988c31d5901ae88f87aa80d32e3454e40678bda0f4453d4055980625ca025c8711c9d01263a385571b390076023801d1c560102023c0551242020c02381291219011e0338069009201ac023804b0106371c043890900aa248400089290ade02142988905118e2402042c089124a02142a78904810b0154490800112520ebc0428904875f015449086150c9a0eba042c0551242021494788f4810b10dc043890900aa24840008929010a304457b88f106d6212c47e443780ce01a4024806b008e012c0418dc7010e24243b0808500aa24844768129121a10dc494856f105a2d1448e443780aa000449043af923a02140338069009201ac023804b010639646e3408980aa24840418129121a021c072891d121202140338069009201ac023804b1b8e00049dd8928810f019c034804900d6011c02580831b8e0154490808906060bdc47888f50ec609cc043892515fe223c4828129121a1e3446f8896810f01544908089060623c4167808711fa021485c408980aa354c490408780aa3554490408580aa2484042892501ca247485588fd0612021c6a98908810f019c034804900d6011c02580831b8e01544908085124a039448e90ab11fa021c4948b6112021e3c48682d11209021e02a8921010a2494072891d215623f418487810ca224040338069009201ac023804b0106371c691888f0b7218543c989051642225a042c0551242365447e8dd3123a30d4286826f0c9a0c240338069009201ac023804b0106371c00092c116c2149c49488ed120201140098905025224240fe890d1f62153c4888bff035e02a4478408380aa248431d80851802020c4928d951ba623f448e83bd1bf5020e042808300aa24840728ae7123a1f8447e408580aa2484234808300aa24840438085059e0c2417b88fd075e23d2041d06700ab0124025806700d201ac0238055111e23fc311891d0c32245431389010c2a1d04432843709860224492808311fa32dc41d892917b6181c3eb817f106a40f2041c089124a020c47a8437010e1f9448c89290f2e425248cc089124a1f9486440898f220124025806700d201ac0238055111e23fc311891d0c4e24040b288fd10ca06d404188f5086e02dc04448ff91fe246486f4b258a3e02a473d491991fe0124025806700d201ac0238055111e43648cd890091ff0124025806700d201ac0238055111e1d0448c4055886e01ac03480670096011c02488ff123a428402a8dc711f3004c51c405580aa23fc48e90a1086e4f74478874511f2513c48048f980aa4f7447888ff123a428448288f91cb623b247cc8ff123a428427a8e2680ab23fc48e90a1086e015447887450eea23fc48e8b250c52240447c8915217623b480084f5882e13d2592c05511e21d1447f891d2142246621b914c91f30154478874511fe) (ReplayFast.packedGroup 6 0x279c8158957105a27bc9488c3512e20f7c4cf41ef8002040c4f789c50c8a279421489eb0c9a20b4600893b12ae02a40f789d50a4e30d43c4899f05ee31720f7c001020627bc32289e5085227ac3268c0112ae20b42f984ed1a2e26cc5b081ef0cc64bc268bc9c50002040c4f7864513ca10a44f5882d127619346008c69a54a255a62ec07312e12ee65dc89c498833de40814bb997723ce449d4bb99772255c1818c4113de1e0469e878315224892620cbb912ae310466289ea98831e8437f8c41000250a2620c645180627925dcc0a90c8a27945dc8c3913652ee660891dd13a921de1bb8e36820b41ac0d793f510ee01140828bb897a71d7c67248919e9627a243bc1af0c8e0c0c0fc81fd048a3afc4488bd3203119163b38c41133e00040818c5d0ebe0dac32289e718d221dc3a34c69a5da3174620899f13de31a44f5863f0f020f7c181895687bf0f7c0394c698002040c620899f13de1f6c32289e724063172322d2ed1276317400081031882267ca0c89d50c8a27bc9e1864a8c8b3174620899f0002040c1b5875f0ece1d1c3c6864498bb21a44b84c418ece0ef44f641bb902220bc0dd4bff82fa3f3c08644778c5611da5e1ca590f752e3635087ba96d33ffc0b18161058d2bf61b88fda953b01f403d8423002e074a54dc16f1f7d29a694b89d8948724d43129424907f299c086446f872e11ba384caf517b63f0400642398c3a11b42e086bb0eb61cfc782823888db1aec3ad8a9b0f8508e639f861d0d7608e43d5846d0e0d08e630e82390d761d6c41f87c30eb620340ae918e84731aec3ad82390e11248600c892094830ba4288851f13b6028c4a04a3d8d6a4ecc8c5490d835e0ba44868ee68ab724fc28c89d8826f04dc2ad49299416257416a8976924b043c0f1810c92433a54505491d8eb63e4416449098cea19cc401490594ce1412480c74b0bf123fe3f7880291fb24dc4e18ea1135d192e3ed836b1eee192a47ac9371eee254a160c2c1088e4b5a478c80d100523be4f0807312a923b619e83c4888f50042b7844713d5011e0238a428d0b011c342402d805a011c798477d805a011c3be480f805a011c4074493808e00b42494097805a011c04b437b805a011c1bd4403805a011c20140a7805a011c05348e9805a011c75848e5808e38d2470c04727ad237602393928feb011c3fa486d808e00b4436457b808e00b42bd4435808e00b421a48d9805a011c62e48d5805a3b72468c02d008e3b2a010c02d008e0082450c047005a228242ac02d10a910260238408919b00b46e548c9808e00b46d8455b808e156a462c02d008e367a002c02d00091fce01687f28fef00b43fb47ef805a1fba460c02d008e2902408c02d008e2042406c047005a20323fdc02d008e1fea036c02d008e01b2028c04700a1201e0238806900b011c4024803808e200a45ec04714d122e651e8954916b1b8c6d548b18c6a197a456cabf0b6522964d188d313351dee8f58992889f193c22747619dd6457a07ac1870a5a03d474c417b82f6035c08744af9c762772236c46d095d1d5690389ea8c07061c78d8c6c857712f41cf42218b0e16c207ac4c31fca3494019c58528d900c60c3945c805f18a4675402d81ea238400988c5005e23a401988ad0a3e00b411088bc805b00c446a802d11a218c4301402d8576237401688c501ea238401988ad0a3e4db215dc03111aa18dc15d8603805a180a39cc2ef1149180e46280f511c200cc456851f0026396c3ba8b6d11610aee01688c501ea238401988ad0a3e004c01888d511a2396c50e87751162189c16d88c1116a458441d402d918a03d4470802f11d200c446a87dd0fae237447281651182055401688d082ab09bc31b9440806700bc47480f511c200c446a81550fba1f5c3ef88dd11ca22f4137924514b21a84825402d81ea238428d802d00660aea0aac8c501ea238401888d50c0623743dc88c10a5e0552301c8c5002603d4470803111aa18dc30188c10a361dd487f82cf0c4e234439c88bd05be406c45847398062235431b80f511c21ce445a82d5116206bca1b47398c6e072476481271daa2f6a301c03111aa18dc46280f511c214bc02188c90316180c45e801b04de22c45c889088c0700c446a863701ea238416f82d9116222d40e4906f26f240cc8c044458fae4f320aac0f511c202dc0aa88c8857b105c70d862f0dde183c83e8e30805f111446488c501ea238401888d5005a00cc2c38a471182146c01786150c6237f4468402f918a111446482bd116200c446a8587148e230407a88e1009622b4170802e809714a402586f11b5d00be07a88e10a3600ba15ec445119200c446a82bd0b0e291a297c63d082e14b47d242bd918a14bc3ca88cd0992004c07a88e11182146c15e84e08a5f1e54466854f0ea9111646280f511c202dc47842bd806223541ec83e718f2234215dc6271bf903d601888d501ea00a446040f585762324462800111d21d74476402f805a00bc07a42bb857a0aec456803111aa379c460802d005e4f0c99688b114ba31a446242bd80622b9c46a42bb80623dfc46a403180622404018876111920aec15e88d10c36477446042bd8ec2232401882bb0c2a2314016802f0f021dfc167850d0a5e22b45a980f511610aee3b088c9006244642dc8aff11a100c600988e1016e1d84464844511d2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc02d8b0d0c4a3ce4014812d075e079a014c00100523f2a0f3c0010366040c5aa907503cd1896000810300b6443c2988b0d0f3a06cc2a7875712be18944d3406b8e9201aa3abc7490a9e01aa312c00118810bfe58b87a11a7a1e740d9854f0002040c5b08de71f963de48e242f38eae21c2160d40b001903964a880a9126900ee5598c7907e2411201cc08905820bfc01c803b0002040c3f0827f06d2039417989550f1e2bdc0d942f38a4e1e0c1678aa10002040c3f0827f06d218ec17b911d1f4e37dc4a540e584fe0bcc3c68b290a4e0004072801902061cac9e18cf685e700043c680e50032040c3f083a706061e0c2938068807700e400082c105fe09fc04480e512be1e3401d8527261d00ee072878f03660064740810306d21d6201cc2ff04fe0b0404480e5007600e419082751bb500e6000810304fe0a1479c80e515fe1e3400c872b0eba369401c893880770b0417f80891d76247413f832104ea0e9c79c803b04fe000408180e50f1a00643128ca70e561d6c88e89b7139227fc1798b208c4b00043c781b302061f841b48af70c4a46ec4e146258c762a844d8862513b626c46ef8b20923b0b0417f827f064209d404480e51bb51d667ed89dc85ff1e4404442f38c2a2c1a160c0890f22022475d82c11aaa02243c78d1301123aec13f82c105e60bfc0008f3902061d641de8959127a275c6ba89728eb3022475d82c105e60ef43ac48a38f960d8c5bc82c68eb30224707850d1d7600043c781b3020626d44eb806f0a572b9c4f942ff964e2a8c76f83bd1522275a179c2f31dbe2a8c30a8b2706a20bfc3c68a910b9226c46ef926b13850bce13f852b0f1a03944e6830915ce1e0c29382f28a57004c3c68f3901ca14ac4a08943006a290c71f452b80021e3c0d980130f1a040c2958951137209d42dd84c915ce26dc3ad873c8a571e3c0d984c9002603943c683e70a3a38e42e48fcd12b90b063c782c10a562d4c4d0465183622f3a295c78d0a562692160cf3901ca269c4cc878d134a0b0413f894f04ea24cc4d0801323de266c054851d0ca21e041678dbc8ca3191c4d0452b81ca269c4cc82c18c4a19942dd8ba713350226160805b058202242958d19058202245b086510002286c4be93270ebe32ec5028417148e350c560408981122784a01879d0002286c8d7897d058214c45868d3322b102261608b61011118e65bc891c8113000450d808913c218e44d580010366286c41c812112fa4cb44fa448b9762090446042c1963a2fc44f08a990002228c3ac848b1436284c9968535140a383c1604bf19db22a6258ec82d1533274445181b30992122c89289bf0026251c28e8a991c72258a54cc759265a000445181b3143626fc4e889470a3a28143ac8d3f1aee2782451d4030eb32a6445187590a1a25f40008a1b0a4e2c744f7879d04fe3e3457389aa963b251c4be89e1018600047be8a1a9533228c3ac897d0252149c5f889e0914714d43accc2d0eb2228a412c82502e9228e4df89d11146143c4f08ed91859228e6168b1d13a2000409481b30992122c4fd8a05143644944df88a315322fcc2a6882d24a6284c0cf819d19020ffc4184c2d891627448928947137e14746168d95163b258c58e8ab11a0d36564e880a91531341e0008a051977286c4be875f25f52fc64e88001036626fc4a3851d1c32286a56ec6c115752a664e8801302522a640d9482580da20923f9c4a30592185e0b78b2a89170ef40008a1b091627843ae8add0c72185c3f98799166f00643e247f38c2e0ef456e863909162784000902e8c2f0ef456e86391bba26fc24589e113a2143c3f9800114361d748d2879d0366022430b8dba95bb1fcc1de800115ba0d8c949932695bb1fcc5f8902b091621a48ad47f3940a0ef424589e10002286c09481b30fe614345878a130c724eea3f9c48b000204a450d8ddd140a45547d5461795ba0482245ccbb2832149c0009169140a4ffc68392fa88171d8c30b8b370b86122c3f9840a8837106c82143d387a617a2248c69d092120c605280ab11fd001600288309aa7101427b82b30bbd34ee1c693c49a47269c16c89789a2f299c0884c699c8e27f262ec9990fbe270225fc64f097e116223ac30708e93006311914c8973105425c8456977307e411381fa911718644eb480f83162752301c9c5101e279430180d913aa20b44f682f5230e10a44cf916b12ad203e2e4880e8c0720b44f685330e8e061c74c82f116be180c4f787d713e1203e26185330086193c41a937908b20a641e891988e8f27b44cf8e890c8b1f7c2c8c9ef0f1627c2214c64f232d0f7e39184bb0982164400641ef8d7e23020d9c1b30c76271432289e50efe4b040148527180224ec4d98c6913a906ce3b381b30e8e19144f381ef00021dfc298852702060f7c4d941ef93ce10a40f7899f03661d9c3a3800102061e0c3ad87e10d760bdc99044298ca226cc3b381b30e8e1914000852702060f7e4ea86bb25d507be0d987670e8e271432289e506121e043c6865113d23d844d941b383de279c57389ef0c8a27940d989eb17720004a1481ef13ce040c4e285590aae222c4cf83df12ae3acc29389d51602203a1efc99f036627ac32289e5118627ba0d9c1ef13ce18ec00081030c8a40ac416895712760f7c293853113aa01140d98d5912e23ddc4cf43df83de) (ReplayFast.packedGroup 6 0x406a3aac1a50c623f12381c16d2229193613783c516b63cac0b18bda8c9718845e846478f4200e231fc96d0c5b006401c4625942e25f457c89468a9b19542e08e2325ea280a29ec69f1cbd14c688d92828a57004c3d687b1213e1e545f4444389761304930904516b6058c0c28b2b0885147628d869b158a2792289c5250a25088629481870441144e20b863517ee39bc05c8506893f25ec4a28993139e219c4b0449d80aa00e2223c2670e2246121dac38b071a00341da8053224510867f08a8f0a7102ce0598a52875f116c2a6853e86df0c1c69a430d85ce130425d932f24450c2653e835501090c169668bce85db462c35a82ed05ff1a84260826f0e450bb68c5829f94b20216137924480df0dbc77940558032266c09489c900aa021403741e786d62f4a09dc9c31a7e26ba042c0190002040c04287550d7604ec434896c82771d6c3ed8886810b191c0008103050a0064587882d1e162a843fc88f5138501be02a8001020600644e4875b025227144cd87db0f42271c7e485b900de25b4983853d107101be0008103196a14342988527135e270c68987a317550156000810300323de44cd402986d625b200cc001020600643ed802903ce01bc042910f0f4204ec02a882d282630ea0f3c08500de000408180190fb200a40f3813b00aa35645aa895e83cf00a4293808500de04d4000810300321f640f383091e69079e76f8527194e0c246ac8789137627dc30a8ba680df0004081801900de149c58787830612443a037c001020600643ed83bd221e2c3c29a89330f421d2401489991bf201bc815894f015218fc3c082cf0a1e131c434896904e636f2037c50f098e04a44d1806f03650216000810300321f6401480850f3206cc0f3829f060a0bb444682ff192a26ec9258d3f23390bfe0148019053e0c14176888d010a172400081030fb21f6c0f38deb0f3206cc3d089991bf2268c2b78c1285db0a7c04280190002040c2938edf161e443a14fc029010a1e640d98001020600643ec829f0c7e257c79c942312850a7e042801911c61e640d9854f0e921dfc2f4850d0a4e4fc20f3c0850f3206cc2a78001020600643ed862d154e14d429381e7077a478a0f3c0190002040c8158b56820b127421040858002040c00c87db0f421d2402a8105265a18ec9608ae70efe443c4a785271ce6079c0da879901090416000810300321f6c0148129036613242a78105061a0c244cc89a105fe2fca082c0550002040c00c87db00521e840828d590c9a26644d089a30f123ec42938df8820b04a40d9854f0992000408180190fb200a479c8943137641844fb40558002040c00c87d900521e841818cc527861e0c4dd89f72496149c7d88e20803301541de8055020a4ca400c8edf13ae0a7c4fb8001020606cc9dd852a820b006402a80291dbe48bc14f81050366344c2a7888d0e924b3c33b8c0f13750416994805580320154293810503663acc09441058a9e0a7c0828749200e1e6c88b4055820a0a7c02a89dd13ae127c33b92cf03650156082829f00521d2402a8f3913ee26ec44683e7093e1d5484e4055803201541768105088e0d8c16380bd075e00a43a485130a1e2b944da451380023df4081449fa8060152223c0010206015457b83afa80606ca02ac3af000233ec08287a10206111c0d9854f166201542b785130f8d111e082879902750ebe000829f1e72298a082c01900520a7c08242ff926614744cc429f998a0062041c17d01aa044a035c00d09761614622405b802a299a00cc0191e16016a00cc02900d6016c00c800102061d243d09403265a06cc98292131f961324054851d225501ae3e8805b80b63c4c02d80190002040c3d0806b06122b9c3c181291f96149c0d98b552386153c38193bb14b501ae00c805b00523562034c47109c1016e000810300d201ac02d882d00d701ac00c87a10e9247f414f879d01050a7e00c806b053e3b6429a87a10002040c1868f351b0a04a4223429f8f4200048fe810314ba0bfc094879d04fe3e9c6f983af0ebe0adc14f8a4c875f25cc33b885c85ff1e843a48082853f1ad40da900480d700644ac87a1000201ac8fe86770e924a043ce8bd504fd01ae41680690002040c02dcf410a4e016c3cc81b280d301ac0008103053e3b645458068853f20b4035c0190002040c035805b053d01ae00c85271e8201ac2a7829f827606ca035c7a100d647f200cc7a100021d2400c81b30a9e0a7c17f8527161e0ef48fe83af077a00640d9854f00021d243cd9226875f2e6c87642ff853e00640d9800102060ef4976805a853f191c550829f1b4200640d9854f099200a400081030e920bfc4a88955125a14742b7849f0f560f6433188011f690bfe0d9854f1e7a450a00cc129003200044348aa70a4e33ea0f3c00115423c2c67d4019877a1e7413f81290052000408180191e162f7c0f386b519fd079e3168cf91b66075c03340198f3a0ef43cc80010206006443487ea80533774014405b8a76016c4a78955125a192c4a5405b80b63cfc499405b8a9e3cf4608899c8053016c014412d87ea3d0a014c531161a00a413f8b61025a25644af827d129d04b62988b0d00522d841fa827f0f0a04b40008103221e1d240f3893d1fce24ca0f3c12d1f860004081910f21ae2682096cf3912863f0c4d340298a62000408187a10f3a)) (q (ReplayFast.packedGroup 6 0x6cc4f687dd0dfe1e044ab874521b6279c67587750c523bb44d98e1b248a47da555c0b714b20edc2b28aab0b6d147653189f106c62b94997897115f227ac4e2878112ae06cc4f68745098626cc28e851b1b123f52554c37f15512be60d989ed0fba391435c8aba95e728d44f24ae5836627b43c089570e8a12ec25b89eb005f00bc4d94a6392060d8c3c0895707120e0c1c6838b278232c4006878b12e206cc4f6878112ae1d1405b89ef056e06d45318a9915e61c9430a92c70a1a16d42d68185090a15a254cc1b313da27ac3f18a39229a279c67c8eec94c706cc4f684bb096e27ac4d987e3289d240e0d989ed0f02255c3a282471206298c1c6800d097612dc4f589b30c521e2c4f78a918fc64532531c9f1036627b413789eb0fba298c3c089570e8a436c4f393b312e2421431489b31c3627549cb89c494c706cc4f6878112ae1d1413781b313da27ac7768cea920709bc4f58363036627b448189ef1c8a409435c87dd14e1240e13789eb0776091c0d989ed0fc6298c9e0890294c709bc4f583bb06c627c40d989ed0fc602dc3e3856b12074d9c2da478194c627ac1378a9113ce06cc4f6890315321f5c4f88a6313d61b6c3c04a9194c627ac0d989ed12062a643eb89f115ca1b8c37091cf001a05fc5b14781836627b4481877f0e7e2a443c092c695cb298c4f581b313da240c54c87d713e22be41c68ae504de2a44391866314c627ac0d989ed12062a643eb89f1122a27942dc8cb713661cfc5cc89c495f3298c4f581b313da240c54c87d713e21dfc39f91851b56099c4ea8a9115f22c1e1ae893a95f30bf40c38c7a95cb12ec260800d208a2dd41c58267241d2a6654c89f114c627ac1378ae513ce1b6c80786371aae1c9475e926095cb298c4f58a9913e232dc4d989030efe06cc66d89ec95671cfc3bf914c9533240c3bf81b313da2a644b888bb14c627ac0d989ed04de2a448b089e7122a1e22553c9e50c32279a54cca6313d606cc4f68a990d6a29c4526836313120cec442c26f11092a66481877f036627b454c88ba95471a044024a9994c627ac1378a918c2a298c4f587251aae34448228f1d008a110a545cbf928f237ba531c90314c627940d989ed0fc61dfc39f8a8b13ce45340d989ed0c5226cc01dc2fb00752a2e3f18b1a94c706cc4f689030fc61dfc51a47818f022712481c9ef17ba27bc521819b13ca1e344f481b313da240c1a88b5b035643ea521c1af17b91dfe521877f1389290e2fc82cf036627b43f187d71d1227ac4f88b0b12e20b6c49d8187151e09bc5ad89119ae641123bfc5f9036627b43bf897105b20b6c4cf893b00361e040c389b314c627ac5ad891113ca189c5214a63836627b43bf897105b624ec2fc82d9133e006c52ec7b913651dfe2fc81b313da1cfc3bf878114ba27948fa89e7122a293c4f548e59c9220344724a5d8efe17e40d989ed14ba27ac137830d1486185430c872522c2279a521c1b3148529760d9870113d91e1652e89d48eff17e416781b313da267c171893b0f0a27542888a5b13ca1dfc4f5842914bb26cc3138c9e94b74e6480d4a43811a27b22fcc5f912ad27fe3148ae093eb06cc4f680b70ad64f044f887c30f8e0d8c54789eb0d76320c4f345f9836627b4170893b05aa25c416f899f0bf2092e06c824b124b00cc82d45f9938a06cc4f689d50a220b8449d82d512e20b7c4cf82cf0e7e17e449289eb21fe293c77691f513cd24962fc81b313da3da4137932f273e3e5a2fcc187036627b43f187d7214e27ac2fc89f091c706cc4f6873f13aa238c48e81b313da0b7c16c82e312ae25c449d81af016649ea48ec1b313da23d640089d491c706cc4f686150c822b844d9488d86223352443c79113dd21761808649274d0ec61d881b313da0b7c3a290270eea45344f38629136627142888e5b13aa14bc49d43b1836627b405b83b113e20c441d390bd18320c8416f83ab04760eb40a9880100590ec64f581b313da0b7c3a283b10b0e4f044ea914d0c2a099442e43b193d60ec40b981b313da0b7c3a287750a1a16d426189b30a3627121d8c321036627b416f8745229a185444383b104b221744ea89c51cb64b2c49d4887978a25c242ec1b313da0b7c3a287750a1a145428c89b31276130c5b987250dc64f047a2800c9003062c4e247f9938a396c49d45f9a782382a045c7430116135c2fc47d1836627b43c2914d0c2a337c021852f0602279c87787898c3227923c2c1b313da0b3c16c80a312e11e0e52389b28f0306cc4f6851b0a3e26cc00d893a8eff06cc4f687e90c46327c4ea46ab836627b4307d0ff229a3fa416782df05c625c44ab893b0146271428889d48b1f004c31781031432274c4b28ff10efe163c6fa87808b1f25fc1398103211618bc70d84170c1e06d4129858f0d56142a3c0c97f1292259405481031432147c1398ff11b791dfe4b289d3129202a40818a190a3e25fc1398ff1002618bc8318dbc887b0c1c056810a872b1f3c99d834b02c618bc30484111b6a0e54517843b087a16d21cad33b0696058c0b5862f0c12104467c81c3165e36d43ca83950f161dfc1f8843b087a249405685690b5d1dfe67c862f26760d2c0b58163165e0e5402185ed03ae349a24fc18b12a50e563c5838d14ba0e541b1800123ee3a1c8ad8a5d0026127c3f287748eb30e141e4475785f6) (ReplayFast.packedGroup 6 0x5444c4434782de013401793c10066243c67089f10746128c1a389eb0de2279437d8013005e267c0d989ed13e21f7c35546fb836627b430c916713cd1bc6017899f036627b43ef879111c627ba1a3c013036627b402686ff068e1bc4776861d2766279a1a3c02f133e06cc4f682cf0efe0b7c4f78957068e0a940cd81af0f1a39f2378c1b3120627b2026c02f133e06cc4f6804d13e24f0437186f113d6168e4f387e90c3a1e2c55989ee84930cc45e98273104d0136017899f036627b43ef86fa805f168c4f581b313da09244f887dd005e013437dc56b0d6a1b9605b87c28bf327ac0d989ed0c5218744d98a9f13cd092602685a313d600bc0d989ed0f02255c3a285872782275437889e70c3a17e4583802f009a4f0412487d31b0517e6017804d278209243e9878112ae06cc4f682cf05c21c641e5404d8f0201344f886e50bf21bea372c04d13e2168c0d989ed13d61b943f186fb8f1627ba372c5a313d606cc4f686e513ce1e0468d89568dcb01344f885a313d600bc0d989ed0f02255c372902519aa27a443189ee861f0bc4621404d809a1c3c4f7404d836627b43c08957061e061c49d85a313d61f74026430f8b4627ac0d989ed0fba1e044ab830f14c61fe2187c6fb0b4627ac0d989ed0fba1e044ab8745061e16c237dc7110f7a168c017878112ae06cc4f682d505c225c449d90a714c62f0c2d984b5001a4cbc37d81c91da91c462d189eb036627b43ee878112ae1c3c4f7871105c224ec0c38a630b6227142998a5c8e231c3c4f785a313d606cc4f687dd0f02255c3a28ceb0eea3bb42868b8715d11c3e2d189eb036627b43ee878112ae1dfc38786290c3a26cc4f38a4711e91c3e3bf81b3210a27b22d1c02f036627b43c089570e8a168c387800b13de1dfc553854b0e223b5c2d989f113ea2a1a388c02f0e2227c437193c08e2300bc2d1800b13de2a9c2a5877f036627b43c089570e8a1f5c55b89f52299002e38787110d4229f452c856700152a9e01785a30e2206cc4f68aa70fae27c437186e12782003476b805320112a9e2d18663036627b43c089570e8a1eaa4fac5a3005e06cc4f6818502fe1a7c5ed8aa68b47168c7f089b291d71f5c43745a393ea168c4f78adb0f02255c0d989ed05aa0b844b8893b1ed2061c531932f11d61c6a56dc9e50f02255c0d989ed0c4e1d1464989c48e3735945e145a3836627b44f286270efe168c01786db0e36279a4fac02f0d6a06cc4f6878112ae1d144fa862113ce1b6c0aa8bdb13e227bc0bf87d70efe1dd4539852106c6216449d49f5836627b43c089570e8a27d44f7815513ce3d6c49d8187138a146c96382cf16be2aae5e18a9984de44ca4fac02f036627b43c089570e8a1dfc38d89e70db62a1c4f8471b8efe00bc3c08957036627b496488bb1eb614544f8893b13aa161c37186e11d52003228ec7d726a90bfe26186410e3900be17f89ef005e27ac28e878112ae06cc4f6871b098626cc54c862713ea279254cc77f036627b496488bb0a2a27c46d589d493eb1e044ab82ff13de00bc4f5871b098626cc28e81b313da18844f38a8f1276148443787d71ea227c238dc02f13d60bfc4f7877f0a3a06cc4f6878112ae2a3c137883b12761c944d985211b111c660c3893a8b4722ec4f842ff8a3a00bc4f5891d05fe27d438d85a30e320f224fac2ff005e27ac28e83050f7629f40c2826f07910bfe01789eb05fe296248ec91d14b2159426086a10b660efc391491d8b221c6c53e87191a891c6e2608fd517861c6c8854591860a1eec7b68a7c805f24744f78791123a27bc0d989ed005e16443ee9024805f24744f7802f0f02255c0d989ed05aa0b844b8893b0f16061c53189f1214e27d22c8ca990b222aac4b88adb036627b43c089570e8a4ecc51c89e695b706cc57989ec8b2324742c84aab9312373c4f44a99923a1e344f7491d836627b43c089570e8a24740d989ed0a3a1e044ab8745153227c2017c1b313da1e044ab8745005e27bc55589f1123b06cc4f687e30efe1bfc51c891c955706cc4f6802f13de14743c089570e8a2a668c281b313da1f8c3bf86ff14722a640e389e6805f1e2c3c08957036627b44f887dd005e1fe2026ce5b138900be02681b313da1e044ab897105aa14743a28307119612f4017490399d627c2026c04d1276147417788cb1f8e461448189f09197296456d83c5030a232a481c1b313da1f743c0895705c212f464789b2809b14740d989ed05e2061ca2a8adb096a12f44d98263001a1e3476a89e90392279c5fe804d13a914760d989ed0f02255c3a2851d0bf20b5417089ef12e224ec1c48385265e061c4f8890313d61f7453189f5093212dc2d889b30a1a4d62531c567179e15941a98f1493eb06cc4f687dd030e27d42d9490384de12ec18487228a3b0d8c3c08957036627b405b8a6313e214744f787d712062aac4f584bb09864cbc55489b312e232c46d18bcd160a14540164aab836627b453189f10a3a27bc3c089570e8a1bfc555490394c614744f789f1036627b43c089570e8a240c4f58aaba1b624764f389eb036627b43eb88bb0c523bb44d98e1b1239240e0d989ed14c627c428e89ef120639e4392451d92061e044ab81b313da147455589eb0e461c941828a7d0c2a06142db850d25912aae28e8a6313e2240c0d989ed0f02255c3a287dd1556))) (q (q (ReplayFast.packedGroup 6 0xe450280890c9e130c0eb805528a61b8400641d78002285c05b8039140a01ec1cc91850d6a193c0eb807b0206251c65b84c30c9e1e5c2c687950b6a16cc292854b1a0a078c4f089d1202630444b19201206a05240d1876083c70e643ca82c7059a05c40ee813f08fa15a20ebc001142e05840bc9343058e075c0ee81e314a62f044fd43bd928e004c4df85211eb90c0e6d5859304ff1b8c00641298b0e0bbc137838917462dd42c983da8207010c3278795098614cc9e085b50b5a11640a284810ad101564be80131356251c17181031b560e5c1cc846f0976307c286852500a9040e4d5894705c625f400987930f2e265404484c328a61c9438e93c1230a09ac1cc89d102062e744b1410385d2467c60688ac8113278428c80559eba26fa01cc6db1d91006600089ad1bca26a453989aa8003015457381290112149c08180390f42000402a86ff077a0062081c62d00aa30d44e640898c5a27240178001020618b44e1808900aa34fc789929e81133aec31689ae8033022400c8fc884e3198c5d340ef8f2a00ba02ac03900320154323899a80ab00e400c80010206015413f899b06d203bc4a9830308d200e400c8001020604a40178c15007200643d080011e824fd47e440ef807200644cd849d04e2273407789370a6a4bf452589c681df00e402a827f0002040c31d832306d203b416e83ab075a0964077863f25224fa460240ef85ba2124077807284e300e402a827f0002040c00c899b1e1620b431f921d126e21243a78072841f1ad466540558c8a00e400c899b1e2600e400c860304e2015431f879d1a2627245b088fc832b065410746458c8a191e00080390fb6040a322c7670c8a000422e4645807209c431f836b00321ef4301879b020118ce3b18c3680ab2bfc301862d01d2000401c852700aa1e844a98ab11f91180e31686028c1f09cc6d3460380720004138863f01d2266c081836b0fb61d7c3ce86030c662a843d187c68c0709c431f80e913360dac3ed875f0f362cda2c0c8ef13390bde3ed812084e3191c785886901120064074858105ee00047e492910c7609c46d093e88bf309fc4c9445d8206286222dc45d08b623fa119c26b0465168e1758007281a2e52256c413001910d613c87f6874707245bb932f19050dee11e837a868f4ea453341b3802643fa045c8d11499013605b80dd0c320b3c4398cca805f01340d989ed005e267c04587e9138a1d0c30740a3895a1af4383404d8146022c02681b313da1874314878313cd028e0d989ed138a2754288802f133e022c3f486ff0e86028c77690fe81470d1c4ab81b313da27144ea8511005e267c04587e901460b3c52d4347836627b44e289d5005e267c04587e922d5028e4e281b313da00bc4cf808b0fd2203a045c34713ca27ac051802f03661d1c4cf88e3005e06cc04589710e8e2714026899f13da416c5d6893a868f028c3bf802f036627ac04589710e8e27144f683470a22146c4ea89b30a2633744f34347805e028c3bf81b30e8e0d1c4f640a393de0e8c01781b313d6022c4b8874713da27144cf82cf05be0b8c4ab893b11ae10a4051878513c90ec62618525280d0e8e045897113d61e2c4f8802f03661d1c4f689c50e8601344cf818b18e61dd45d6914d13aa26cc286893b0c2a130c9bc85b50c06337c17a804302fa02d46d6408b836627b44e28743005e267c16c808b12ae0e8c3ba83a3036627b44e28743005e267c288851f0a36275449d87d113650e8e017899f03660e8c4f6408b836627b4017899f01160e8e3f28644811700bc4cf83b11312221c017899f076226240d989ed05b2271402680b70746144428d89d5136622341b5808b13ce43745e543a3805e267c0d989ed05b20d1e51989c4861720343fe84348533202c0d0404d805e267c0d989ed016e15ac1a3804d13aa17e41d189f106161f7c2d1877f0d561bc44f3863518aa24ec41a8299177a499a378c5f90b4600bc4cf83a313e201343bf81b313da1f7c45d88e30f111aae2d1877f036627b4017899f074627c43ef804d13aa51dc4d945a393de00bc4cf81b313da168c1d1c04d13aa00bc0d989ed0f161d1c1d189ee8bf317e44f3804d13aa00bc4e289eb036627b430e9209133d17e6017899f068e1aac2fc89ea8d5706cc4f682d905be25c46b589568bf301340d989ed005e267c3f488f487471dfc400404d836627b42c389f1005e267c3ef856b009a20e44b8404d836627b4017899f0b0e27c43ef856b016e0e8c2fc8615005e267c0d989ed0b0e27c43ef8033068e01342b590650a024e343cd889113cd17e62fc89ef0efe06cc4f6873f0b0e27c40178b47133d17e6017899f036627b42c385a393e21f7c2b580b70f220e8a1a3c56b005e267c0d989ed02de0d1c03f82510e1e168c4f885970bf21aac4b8839d05b21e443784711802633aa2d1c1b313da00bc4cf870f13d60d1c026839712e20b6438881b313da00bc4cf933b0b451c462df89e48e1f0d1c387871128b226ca388c1b313da01341a3870f0b0e275438889e50e820e5c4b8802f133e0b6438cc62729011c460d989ed005e267c1cb897105b2091c38889b30a2a190c38f869b13de3a24582471189861904392470f836627b4017899f13e21f7c2b586fb816e0d8c3e346f1836627b445d89ee8d5700bc4cf81b313da1f7c05b838f0747) (ReplayFast.packedGroup 6 0x4b9a438c87101c202e428184190019218e3c98745050a02dc8a690ff204e10341708863120e233c0da8a5f1281218e3a2914d05aa1e2c4be8793050a1d148a6892905aa1e5c4318966919f14347e38cd9001a061c9f990e6821f0c1c1e68147021d20d617687ca8fe7036451d87f31b891a2e31a9330894714940198ff700190946612825101a510364a789eb05c224cc20689f5133910364f5868b1346253c1708933106a167405b82cf09da233c4cc864f0086114c29984c315c612942068d8709464d3c08189ad0ffa2e642768ae525b92e6649984c30a66010c327845909da15bc5728a1100ca06cc1f88b958c322682508c1830ac216ba467c68b1346253c00980b71422233c3c98797134a2f1c4c048cf929e0b84499883513d61a2c4d1859d0a2a26b46b0868b1346233c3c787fc9423131c4cd48cf8c42233a001c5ff20fe06ec00188dc8b3b0fec82a84530b3a2672467c01315c120d650888348c7f2fd44d1425f816e18fa12dc25b04bd21ce173925490171494467464d8c6e19323cfc4c910e5165e40594168473199c11c441b8dde106a29dc53b0b2d15a629d879e8ac714ec2b444658a761192095c53b025500be2b1802e8247048c01745838b0600ba2bfc57f005d15f62be802e8ac31584017455f8abe00ba2aec55d005d1186230802e8f1f1e3c017479d8f3a00ba3ccc799005d1d463a88dbc8c7f186c31f49d5860227525c9d35f0f11193617d864c95bb0ddc56e40fd8eb603f2038c75d00e1225631b889490e721cc89549718e8e25c235ec7e50d790c962e48324970301847294b7984623a92212c3d108491fae47787ea96e747cc3c0492392461e2258fd34b0ec11d7e3af9306824b049458f4b6391fa49ba5b0d20b0e9d2d5e4778d7e96ab23bc67e48318c864e8a1d7c4c9075d028e30f80a284731f8c11c401f803e20c2486c641121923a616f8f6a85f31d2417c48b38eb635a2214c2eb08511f863f0931a8ec71d8c73343d78c920f5a068c63d01a1008e01188e8872b22cc1ca430fa65e0c3a25cc63509712d4e31e8b80968f18f4a1d4b3785d2467a598c75f1921081e03d8206965f0b9c9144b2980a6497a0ccc63103312c9e292942c95b31b7456c48b38c7a22ca590c64925c12c7617d8ef4824f18c40934b1b8c9e4de2308c5130c212c5e36d8ffa961f348c3ca4b0d98ba1e122adc55b0ec1219643287a29613162475448e791ce1e8a583d0ad0f292bfe53e8e5093671e4c4d9413982721e0257cd4150efd2bce9b7877e95cf4ee43c14ae5a7d61f4a56dd0710ec11dce3b9876095874cfc3c44ab7a2521e22559d2890bf12ac69428760954f49e43e84aa1a50e1f42543d1b10f0929ae86a874e94bb46b43c046d58daa17e252dd15708b9292e89787d0947f48e43b04a2da40a1172514cc270fa1288e5148780944328b43bf443b87a210ea049c0930fa528660b1913e942f0fb473f483593d6253c1708933134e27d44ce868b0ee6187464f899a8d17253c170893313d60b3c0418999106a1a2c5058a11a01a1e2c83c468b859e27ac4a782e1142224ca041c0430a66020c3454835859e27ac4a782e1126620d4508c0d5208d20d616789eb129e0b844999465133a004c41a8a0b97b63b2241ac9ff134d1a2e0e480430d151f9e021863d0fcd185e80e861713dd15262a4802e8d1718f482387e725c64b4a251c64f26f2010c04184c3106a003425284a30e3a37049a785ad0d162afa378cacd0de11f9e0e487e717723c3c6814a0393fe25424fcc64f0c923f2a4fad05b006607144f748db91b62542081c64f26f2040a4f8c9630f120b7c4d544418a16125c220842293df036417a82c88a57284c3c4889b14090006000852a93db0004708442180021082298c0010a61189600086248a9b00042a64929800224a24f5c00126e91dee000877a808f000402349e9800232324f3c0011c852796000917c93bf000471149d580022b0a071c00101c5273e00092aa8133000404c49c5800244824dec001174926ce0008a6a8b2b00042ca49a980024ec228bc0010a2d267e0008e74932700047c74989800228fa4bdc001228d25c600090ce92c300049d7495780024e2a4a2c001267924ee00091bc8ee300043b8490f800249fa481c001226923fe0008fbc8bcb00042f248fd8002454247ac0011a2923be000911091c7000484548d18002288a456c001203d227e000910091230004781488d8002430a18bc001062d221e00091ca90e7000489b4869800247da429c0011e4920b60009174904f0004860480f800243aa405c001213d20060008f168ffb000480547f980022e4a3f4c001113d1f4e00089a88fa3000450547a3800225ea3cac00114211e260008a168f0b00044de47838002277a29cc0010a711e0600089ce8eff00044b04767800225123b0c00114051d3e00089f88e8f00045104743931a33744c5474183ee0c1c022470f8346476a378c77517ea0b7c4ac4105820a182235ecb0912e62fd44ba46ab8c9e4dda323c7e50ed9191632780430a662b8a31fc4cf290214546a9463b800240fc4bd93e3135118b6000897b2712277a301c001137a273c46989f88b27212c9634535800246da293d33f093b00048a54469800247dc58241e3800244c450b41d78ff6214a044c2e3129101560008a1700260abc4a389ab05c6)) (q (ReplayFast.packedGroup 6 0x3546b7817090b7190c751481b94b213042b284210b590d2e0458663069609bc92b434ba65e0d2a339c6ed0f01196e25d84a70e39196631586410ec22eac3c246578cc62a4c04589450f2e47d4321826f1f8e51ca306c62b1ea51516137837d2885045e25d857f0b65022e045879d0116045c3c887888a7f029c3c24365898631d20d0c33901563b0a098c90b1211045e08b845d026a1e0426487a30fa2198c09889ed0cae4f743af877e826304c43c18aaf026a190c08b88e308ba1e84045866306ca183457a800d03420f06321826f02fe2cf46984365955e04d432181170116198c1b2826f1fc22cf4a39833d0a8a304c0c293a086cb238c22e87a1034323fc3fe87c482632abc09a811711c611743c0808b0f4615bc09881a10ec20d943bf8b4d11fe1f2a1b2c56f0a9e13244808c110f961f4c3b3831986c62a3a0d0c45d0ade238c3c0854f0cc64f743bf8c110ece1f2c1b18a8f11fd04c63c0854f09921f4432c853e822f1e5c045c7a30fa2198c3bd81a110360d944a2808b181e1d842e0878101de13240098cb881171f441b287890ce619d43bd85f90f02004c3d187e908ba238c1b885c511c611741b28789128a206c0d0877b0bf21e8c3e881170782410432d86630c563d4c0a787e906e20c6418a81310f4e022c48443c1822e238c3e8877b002606466688760822f0d943c489450342206c3c087a30cc6131c3c1857d022e0644466885b0c820bfc8e683c0919b198c613485b8afa06443d1917b0c860f0239bd045098231121e0c57d0bf211741b885eb0e6e061c418855d167a15241df83c10136216c153877e8e6f5044032826d251a1c7c12a9472832318ac6338f5302fe504441841178f02131c3c1857d0e6e0d943c489450342206c3bd85f90fa21fa4331812f0ac23db448484c3119a045c3158c671ea645ec0918548822f1f4410187a308ba0dc43b081b70322152408b8318832345ec2f7819b0321309e32185e891b30b4c3b343d587aa38a242dc5f9022e43f21b2c77b0f02004c1b28c348fdb29fc3c743658f42068440d86ff074e1dec2fc878100261e8c3e886630f161e3c22e88e3099223641b2865b0e790d961b884c9063204743f48a4d0fda0d9442d48d98f16117435a89ed0c563f5240dc5f90f462abc3c4878b08ba1e043c788e30fa21e543bd80130fd20dc4334866b0b8b13242e2873d0b8e196c46c831886cb171440d873c834317e43d187d10fa60d940d08c26985b1e2c47141a1985a27ac3bf87a30bf21f4c1b2878100261f443318c3b128a1e242e48c410342240c41386db0c562c5c15192f50e3e075403341a18cea172419087a306ca1fa467281b5162e1d840db8c77015606846314c418f121f4c3d1845d0ffa3bcc1244c3b8f1e1e04264877b00261e2c471873d0bf21f4c616877f06421e8c1b2877b0fa2196c18a4c2d8ef61e040098c2d128a30d64ef878b0f1e238c53f4c2d8f4617e43bd878100261f4433181af185a37543b089030b82235c61a8a7f01dd30d63e987d10ec20d9422e87fd1de530b63d185f90fa60d943e88c27955e1e543c4878b08ba238c61348e18186249a40dc5c70fdd06860d0881b11c1309e4f28dfe982b3a843b04c13810a190c1378e15008a51cc12981f6981f18ac7164c0599521e0a53cc63119864ecc0e48a370bd21bbc1e88a7908de00dc1664bfd8dda1d9a21ec18108792fde0e486f88e8309bc3a08e56824f18c444688e30013049c0e4870901c20022390c8ff0f89183631886df038e09943068721087617a25f8c31f064246443bf4be98f02004c53f4bdf9b9e1e8a5eec89d0f052f563188d7097a72bdc3c14bd1983217e2478caeb0bf10d1e6e285051df60d1a468c7970bf11506779876089ff3d2c3b044418efe3b2446841198d921b2c32c85410236046447844078ef61cf21dec4071b750e5e0c589c885870b0c3c58793220d0b0e3c9878b128a1f3c09a8a0513f6186405b82c30d6a1b8c370800d1f2213fa161c7cf0f161e4c09a8a05128a093c58589ab058613fc612894705c636ac23783970976307c29283bc8587198c2c38dab072e0e641618d9b08821c740f087228f9f093c6b587cf0f161e4c331824f27ba3b248834bcb88de1bbc179841f28f2142a5e3c7d10f2a19943a74aaf8fa2199c3ca46c593c24e0c3c4424f8f2e1e2c5e38952846717043628aae842b190c13581a70e3e08540d68232842b093c10a4bc780ae258c1fa877f129e1f947a180ee978b1884a404b9d9e86254a467cc9f12a9015e3c980570f16258c7fe8af901de1dfc5bd854f12a5015e02b84f38712233c1a5c2ef04de3f1c1ed83ca80af1dfc1a5805714be13cc65b89510c4e18844ac895b0db63d4252fca8f1fe1015e4af80ef0f261e2c4ae896315f2015c4a9434b8efe0e2c1c68fdf14be3fc42798b9d12be288457986290dde0d2c4a84b9d8c2a3f7c37084bb04de1c9252fc38b27823f7c0c38a5f097616cc1da808494bf3f7c1c593c1173a25440c3877f12be18a452f8bc18a52062252fca5f12aa1dfc5d2cc9f12a52e7625b85331fc913ce27980130efe1e2c57c914c89e7004c3bf8b9d12aa161c5d28fdf097631142794ba5996e2544009877f151e2d3c4964b9d996e254400994810efd297e37f8a5e97330e2c1318a3a94bf1e2c57c4a3b859e352c7f848cf8712) (ReplayFast.packedGroup 6 0x13240098bcf0fa207443b0889f0b821e442fc821506ae328c3bf42158cc6022c03482170856074422e855f00121f4c2a58bcf0f02227c4f683bf0ade1e0c1d787910992089c10a874e844f1e143c0867d044d10ae0e8845d13da227c10b80090fa615ac1df42418f2217e210bc1d108ba01a4004808b128a1ff421589ed048215fc2c2821688571b749d9436d8c2a1bd2120c7d10116002403481d10ec2227c22e89ed048106360c68d51117d0bde6088766848317043c4845d09761f4c331878104821e0c1b6878505ee2c44466436d8a1e291469f861526122332120c45d0ffa12241d78785048213b43fe845d0fa616543e2806f06da15ea1d7c07d016a03641d84241891201fc21387e90fa61e2433a87810026152c5d88ef306c60db44068909048224944cf42418fd2029c79b87670156034c3bf40a78992170439e80a709c206345f7842b117d085e090878283a301a425d86630f161b848518944823318ac6bd8dd480d301a42cd856b00121f4c33181190b0e00cc2c4845d03a22f3c13087230d6a2f6c44f83be83a31174004808b0fa225143fe82a509fd0466034808b0232085c3c593c10db625140e88ffa842f1f4404580090fa601a42b58013075e04643c08783098e166c2a5866308ba223429d814f02de090410b89df0e7a1e442fc836904ea0a0c140877f26b61f2c43486b50d961b2438e80470c6a0ff43c242418fa2004c00487d304821e221d7c54b075d046600980690b36152c00487d302320ebe077855f075e117208cc7610f021e0c331811908ba14ec85f871d05a2193c3c243bf8f2211342fc41198f02131c2b586630f164f044a286e305fe3ee43c24069823201a4321849080d301a408c8217077e117404580ef084211bc3ea86e3001a1e043c1854b0cc6019409f90390ece3044430877e8843018c02f8562877f01a408c82170f121e0c009854b00121f4c3e887db04822bac1a543af8f124b541a5c79d0bf109063ed875d0fd215bc1a58335121209043be434b8fb61eba10bc7810f06004c00487d301161f443f4878b0abe2f3c2b285670f22117444682170bf215bc1b4834b0efe09d41d785c486971e043c184c70b4606c4434865914a5046603487830a9600243e987d10fd225143a7878b0abe19bc338845d111a15bc3c885f906d204643e540698012022c3318069128a1e2c0d58bcf06963e0c85f85a5073309ac391434ba0b61e042af84c90e9e152c1d883058f0a089e4cf8bf283571e042af84c90026152c289896120b6267c27040698116198c0d58bcf00d22f5400680e1179e1e2c37e82ff044e1c8c2d28f82844f089c8b885ee80d3022c3c5845d00121f4c3c885f906d22f3c10b87810abe13243d085c90026152c37f807b046a0a9444f89ed060a143403443058f1601ec152889f046a11745e7855f0a96416c3e987910bf20da410b878109921e842e480130dfe501c261899f00d31f2c2b985750ff6213c03486868357022c3c080090fa61f443c48305119a0d2c00682a5046a06ac22e87fd113e27b43f487c3026315cc2ba880d02610d2e331808b00120c1446687890026152c3e980e10696158c240839908de0eee0f285e887331e243fe89c512760b1c3d782e90bc90d2e2a58179027e05c449d83990bf24b5422e43058a96018c02f856301de004c3ce89c4854b18ac38441ab88de22d2004c0090f0104a6522878280130d2c0458663001204a43dd8789035616cc18684bb0efe4cbc1e382cf05e21d9c32b86ed0bf106ae004866302521eec4a2834b011605fc30681ab07120e141dd864328e506ae0c281ab0b5a0efc21041ab830a1304032826d288504a6004834b0116152c094855f179e09b415285a90b22510c0bf8bdb0f16227c35a81870ece11741b1932f14de0c143bf81ab218d0c16264801301521f2c2b784e512321e0a152c129179e09b42af84c90116152c004801306960f245f683cd265e1dfc17884bb0ece16d40549140825300240458663128a04a4182862b1ea64cbc0bf8e8482532514004834b0116198c42d87850e2a04a4321826f0e4e51cc2d4875883531dfc1738bed054a06a479685a710551c563b087830a1e1c543218d8a919b15742b080648e2b130425d85a9265e0f24136871500ca41742b08d3f08b9216e3318fe0861f115c2528ae280130d2c0458663061e0024882894502960efa243c8570efd0efe82d82ef0c863f8454c804518fa0192004c08b061e0efc2438009090e0c3c1a5808b0cc604a482d82ef04de12867f0804525c651ca243c643077f0c3c1a58663128a1d3c1a88a590e361dfc26081870b5a1d9c286852501521e1458a84c90f1d0c3e1a58663061e12ec42d88cd11ea16cc4a28c6d14320efc52c8b3f123a4314250848690b7198c187885b0c8644144a2485b84de347a182c4bb0cc61b74182871d0c562512187c7830f02131c187481b82fe2f6a187c08b061e1e5c58585f910361dfa187c7830696022c331830f0efe0d441869045128a233442d850d1fca21a2466c5b311ea0efc63a485b88ba1574240856f18ce196459e871d04ce1bf2187c45d0f060d2c045881b0bf20cf41878767252a195a187c4c1061e061c5b787610b661e14168855c90370a143c1831f01164cbc1a58663062209d440d894510b61d9c0c382f128aa1cb4136800d06be)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c087d1006e2f1c55787890116198c0038783002e1d84407878b0f221e3c2fc80a701761dfc2258651218d02ee2e08472814f11742b787950d6e047a034c56f0899005e331808b006e2f1c5578789000e005c0348a370c6245242f440698f1618bc9fb845d261617ac1f8892107f61e443c7878b111a11743c1856f00d24cbc5e18bcf1b764a340c3886880d317e4446845d014e1e5200bc037155e1e2412087d1006e01a422e8921000e223400b84b709121e0c5578789017611743ca86690cd6198c3c7856f02121dfc225811f889a1f4a084c45d0ade1fa43e187cb13ca23241cf855105ed02ee01b8017155e1e245e38af1179d01a601b8aaf0f161e2200bc663011600dc5e3807f0f2a001c0348016814f1cac3e9406994f218c45fb40178f061e143e8889d0ec1001e01b8bc7155e1e243ca808b0fa2198c00b858500d228dc82a87610ece1adc05387910a06142c2fc878b08ba227c379800722f617bc0d281ad01722f3c22f8bc30fa6279460c4007806e2abc3c486630de612a425a85a50f762f0c18f800703a21f4a04fc0130a962eec2af406987f6107c209878b0f2a1e143b0861f03bd005e01b8bc7155e1e2404586630f1601a4084809f017633d437984231692005c2f781eb03d2076c0d687910596084c0708257001902ee67a935c813f0fec3c587d1082e103c3b0809f082e1d841fd836d08b9027e292845d0bd20fc404f89e501c61bd204fc78f023e2f0c3c88bcf0ace3e0c9df81a7025602ec04f41098cc6022c01b8bc70212029e29280a6821301a401b808b155e1e245e387950fa21e2c22e905502121f4c1778fc7254e0b1a084c785146e1d8430f876717de06d4098877f04822fc49ed4069806e022c55787890f1611743e88bc706c64cbc98989e500d204242a04131835e0ba443541098c2651e45fc8e1f1bdd029e3248cc30a0e34bc05c40698f164cbc4f2836308ba01a420b854080d30fec3c5845d0f2a1e1498193b30ec100de0458663001201a401b810903c2089c3c080a7026214940f8846f060603840c6850a83e312ec37090a2831b11bc5a483ba82633e0c4538303097611ba053c7d1011600243e98069006e1d84084866302520784113845d113e1ff44f680a718320d2a053c45d0f1219d409884c90e92416c3b385c10fd21cf40538f830a06063400684130a7d029e2a787490fd2143429280a70f0904c63c4845d0fa61ff43f48235026207c2113c1290ec21f442b5858703e311743fe8f4a83c300dc3c1866301160024034810902521e243e981e10bf20c8c0f8845d01de190c43085e90bd61dfc22483d9033609d414b82dd0ece040c3c287810a1e3eca0f8c80f0fa607964f6929883c31e0c094879708ba1ff44f681210f39077e37a845c82531f4c3c5879108ba227c2fc89ed0f1e0da40ee87bb0f221e2c22e89ed02521e0400985f9063e1f4c82d876703be07842d984c1000e4aec3bf41e18f1616ac8398a19217e03840f28dc083bf416c7c190730b6107767ed878282531e2c22e87d30f2217e41b4889f1581042601b876100d200240458663128a1e2c3dd845d02121e040ef857f094e16140ee812883bf12ec03e878b08ba16cc2d690730cfa14cc3c781298f060b443c240ff8f161e4475a84bb00fe0ba416282c7025251cc92b81db01fd04a617484bb03c2075432d80ff846e16cc2d680ff16d104263318069128a1eec045878b006e042400686fd0252001c26087230e3a07c40f08abd02d60b12094c0370cc62514084878b0dfa04a40eec4c30c9e1c72094c037011625143c58109001a11744f6866300d21f443a787bb0ec200243e987850c3604a40ee879119c50776114831f069201940e8822702f2051c3b381dd03be3aba094c663001200dc4a280690f761d3c3b087850c36022c3c581090dfa11744f687d1063e17043e9872309820d240e88767124a04a2084c037011625143c5845d13da198c03487bb0e9e1d8400487d1021206560e2800705d2130448982c48213071433181090f0a06543dd831f0fa61e44113c5c103a21d9c4f7812883a31dfc2fc82751caa1e02084c07b0f761e2c261891303a21c8c129810883a3130c489807b0f761e2c122810982121e3c29d8525059a16dc06c9072832b186c3c2826515a1059e79f878082c33d0c3c040378cc6022c0b0894503a2282c01b807b032a3b2436d8c6700d228dc03e8ca10c0e089c1c881670639089e2b485830a92048c7d081690599085e07085890a1610942d841d182c225143318dd482cf059c166403782c2251433180371ba9064e3158bdb25ea3f045b58e60806f198c045800902c225143158c67006e2bd415280e10b123e0c28581d1084900de633803707a228da01bc22d18ce282c31580371d3a2f9c0328cc3287900de03e819307e600dc0e8d12706c224ec15082c682c31e04331806900121eec0e8808b063e1f4c0b084c10692001c2fc82170efe089c68182191d91089e13a8226842f1dfc13a87d3042e0b24113c2f51caa1d9a10bc5f310010586331806901160584391872717b618149a185b302de3d620b0c66300d207440458265001a05840b7816d177905862d9816102c62ef2084c5b30b5a41cc0848fdc83a312ec36e86370e3901a633180690976085c5e781d10dba0e6210aca610f05074610b855f0f02) (ReplayFast.packedGroup 6 0x4f604a8ff100be27ac167813d15ce061c08a413d812a144409582d5049e2594097c371129a0ac47be879c819b04ac04a82d5049e24a44b280b7025e03349db41158a5a010c1208245022a003402d8147280904be12789650d363fb204ac663025627ac3bf827305a61d9c11488e3044e1a6c34f869d0d1211243c481811252021418f8053027a1ec404a856b0b623d3452e89e90a9e15241ea854d0e79025633182270d361e24224822914b60b3c4f5805f0efe04ac13982d311c61a7c34e868904de1d9c0c081d11252021418f87b110b22aa42fc812f0fd21f2c3b18a5d08d61b2c10082031a02153c2ab8803103e202404a81bd057d089e1298789045222b422486631a5a27ac095805f0efe0b4c3b3822914b6238c3ca8253115a1e2412b8187059e4624113869500ca24a497b847f1b9e2f642fc856b0f3a16bc36385290f05089e4f582cf02561dfc1698767030e017c1148a5b11c6094c456878904ae0f0c12c822723a5095e3318aa9176a17e2129c12b0efe0b4c3b3805f13d60b3c57486a506aa094c2b3924504c6003474d816b194a1312129c9eb0d4a0b3c465424581ae09062968ac884531e2c4f5805f121e0b3c114826f0d3a050a114c9eb00be243c095877f05a61d9c1678228846f010c3248c208453061c1e58b2904c600349e092df0b66076e23f84c480bf198c09589eb03b6017c0778013049e0b5416987670f161e242c58187019e29742a782290faa0e0c118cc570bf108a62c586eb09364bdc2d940cf84d208c4922407f808601fc29784130a5a033c22b825909561c2a085cb450ec1017e16789eb00be3fc40c38a5b03b64edc3ee8a5d021624a434a81d90427010c32484b70a6634ac6cc8d5c83f71f743dc410b94ba017c16789eb02163fc452d81db276e1f74471865523a63edc0fd806525ee12d439781d883f7296c3ee8ff113d62c840ecc7b9150d042e352821280bf238c52d81db025627ac16787950efe0b4c3b3818700be2ba434a88ad1252248408586f30ec23edc0ec806525ee12d423c872f09521e141fd933683b3238c0ec410b94b6076c34a892115d222b44f5812b0efe0b4c3b3818711c60b3c08581d980c609a40e887c482171a544948ae903b622b44f5812b0efe0b4c3b381870f2a238c52d807f059e019497b84b508f2120c7db85af0a5218c43ca88e30f063d3c2a490b51a16042c2f681d90df1017e4f5812b0efe0b4c3b381db11c6296c167806100be07ec12c8213115a1abc3c482278f2a198c3cd87990cba038c2fc83710f8e3b4c57b856b0ec207a43c1421380fe01f444088ca83f704ac3bf82d30ece27ac0fd835506dd07ee030805f03b61e5445686af059e27ac09580610efe0b4c3b3818714b6074447181fb0f062bdc3cc41fb8b0a07ec37381e883f72c643b041db825627ac167826f0c86076c3bf82d31f2e1d9a0edc9eb04de0b3c7cb8ff083a30d8c1b883c3067a17e2095c9eb059e1e8c7f881d1025625e4137864303b625fc69d81e10d361a740a1838b1f2e00320f0c26f1e56347c13f41db8f46076c4be87d703a204ac4bc89eb04de252c7f882cf11d248ec54c8363067a29cc35a8e150cc64fb20edc7bd025625e44f5826f0f46252c7f882cf11d2061c0f8923a82571e8c0ed812b150e07843d141e98c6214a49198cf9038624120f0c62912961d1487f87a30256178454341df8a5239ba0e8c12b150e1e8c4a5874503c24edc0e88a5b03d22f920e8cc1d0f4607849db81df14d63fc44a589eb059e1e840c383c707060744193896683c3077c3d18ff113d60b3c5b341df82562a1c3d18a6b0c4e252c3a28ff113d60c7c0ef897911d2061c0f08a5b03e225f43eb8ee50f461f5c0c3894b0e8a07ec2b593650b6107ee3d187d70df507c652c8355068229f488284c1219a244c915871a83c33fc44f5818717324f048e784bb076a16ca0efc12b0dfe2a1c3d18a6b0c4e252c3a289eb03be078452c8353220a1e2c52d81f115c22b9a0f8c9eb0f463fc40c3812b0a5240848eb85b1096a00342b582630df628ea0f0c1df0f460c7c535894b0e8a07820f5c07b00fe4c520f4c5e10f450786690897c83bf1e8c0edc7e30fba421c4be41138226359c2d841d18f46252c3a2897d0fc634820c6c35501d5016e495805a82571e8c7f880430f4627ac16781870a66063408a812b097a232c51d83c704d2051c19e835e831b3fc408f812b13d614cc0c382cf03b6296c0e8818d04c60f2a0c6c0430a662dc40c3818d02da00cc7ab418d8a66010c0c38115031a1cbc0a481df1256074a0efc533030e010c29781c3082210dc7ab41d18a66010c0c3811516e207444ba863d0a5e2ee422c8f5720421c0c0a484810ac623320edcff113d62e649e08fe483a314cc0218187022a0f2c13490211fe6192448b845703f2116403281a507a202b2095c533059e010c4f58187022a2dc40b58f570256076c228818d0b0a00cc5958263215207420edc9eb059e12f425b800d04c62cac0e8c1fb03e62f9c794418d8a66010c397845708a20524324801516fd04ae0218533059e27ac0c38b7102d63d5c2098501001a2cac131901503f5047e7f889eb14be31b42298a9b1f0d042602183ed087a0f5a045d0ff144221bc045893e817730dc3d140a78f060b8449c408b85c2293c4a14037959e285200bc2e11471)) (q (ReplayFast.packedGroup 6 0x101462382268453061c29490170ad61e3441a420d830e2b042d9411f823e038a0dcc02f02561dfc13988df14d5052e3c580e381c61e5c0dc8929026e27ac017818701c61e143ca82cf0bf208341e383cb216209a41318065230a4f040a5822922dd083601781b9125204dc4f580e30f0a1e54487820d0453162c377849b0ec231145ee420d805e038c4f581b9026e08a4071802f0f1227ac487877f037224a409b80ef0f0a1e540958273092e08341108a5d0f06209c46f889d0e9e410c3b0420d800e0832114c90f0b161e2400381870b6608362a5853083731e4c071414d8b8617f42fd81b90805038e01787890f2a1dfc02f8a5b01c61ad449086bb0ec20534535879b0451066629480ac829b18c40a686610f3606645ea9333041905368bd85e881c722b401780e3029909162a78780829b0534456802f0f121e543bf867f11c6296c01787890fd204ac52685f904ae094c12288050ab2297212bc5570f01094e0628706848b21dc3e188550f890536017877f08921e24456814c838706940e181f484072edc3cd85f8830314a4019818083df15ac2b787830a5206060ef8904829b2edc2fc87ab018b1e6c003409590ee230202dc6c103dd00be06293b714ba04ac16a802f12c6016c09b89eb059e0254543852f12aa14443808a6b027b061c299813c805f00bc18f811f80be04dc4f58109a48a1eec1348bce80b700bc18f812b05aa093c4b2805f026e27ac16780c5276e28843ee810914d63f2c52e8d930f72327c2868a8715ce061c6528d2b0f76052402d410982560b5408f81090f1a24a2084c109029a019409582d5049e259406293b70fba28844ad805f026e27ac11c809512c606cc543850d08ea05245e1414d82560b541278965018a4edc3ee8a21026e02540d98a870a1a010c3248916823f093c4b280c5276e1f7452e87b9150e192408f4109826e27ac5908a87012b04ac16a824f12ca031404a93b6818b00bc18f82cf026e2d9c4f540ad80663a3a017c12b05aa093c4b2805f026e27ac167801314ba03149db87dd0406258c3dc8a87005e43fc64f850d15ce061c6528d2b00b605240308bc2805f04dc021812b05aa093c4b2805f13d60b3c30a876f14422bcc122852f16421d540c6818112aa4fdc1f68109015a02f485a8f7d005e0532122d3b702560b5409b89eb0c522bcc5438b2101d5080e09582d5049e259406293b70fba29741018615119e080c52e813702560b543d0824f12ca03149db87dd0f722a1c29789f884071e84062811f826e27ac0c3812b05aa093c4b293b70fba297416787b9150e14cc08f8955193e288409e8af2823f061c2998d2b194a093c297805b022a084c7e540cf84260452062c13713d60b3c137923b14ba004c09582d5049e259409b89eb023e297c0c38a8703e2146c4b187d71e861ebc2a58117155242c487f812b05aa27ac08f8a8700be185431086271e56256c5358bdb18ce20c4091858322f6152202fc137025627ac167866300be2b34062826f0612033c16a824f12ca258c3eb8d2d2475033e10189eb026e03141848789059e017c1378a6b159a061c547923b019e014c52e81eb0a1a27a4122835f155213842a78116848b04dc16789eb00be29ac062812b0efe09cc101826f03b60c2491d80cf14ba07ac29487830a1a014c0c387851d4e197412285b309561c5c048881d007a1d8421983fb0c1109162b5859f118e1c9431b876083d709bc91d8053019e2a3c0c381db0f0a0c2456686631cca16c42db86b1067a05bc38b8793074a07ac3b085b91959080e167813700be03144f5826f03b625820fdd0031f49076e021864f012208bc0fe413782563fc446c877e825f161420f8502819b25842ea40c5818a080c02f81fb019a29ac4f581870a5206f409b812f03b61e02114cdf10bf104be34c812e83b71e543c488911806152c2a7857d0a0616bc20f81da826f061c45680cf025d03161018a5b00be07ec4d480cd02561dfc5358acd0cc61e0c06289610baa1e344ef40c593521e143f48663115a1e240628e8b0f561eb414885d918560f9409b40c58f121e543f482290aa6155474587ad10060a442ec82450bae031446a4245900a091436086bf15aa2302122cd4d085e3df2114c7ab0f11080e02f878b0405089e3c687d084071e4c35441fb80be27ac0fd85330f2606f20fdc0cd00be27ac1678533037a1e340fd8890837b061c0de86a883b3109c3f484c7099a132c3c1852f08161d82066c05f025627ac16782d5049e03340ec8fcb03f714bc02181870a6632947ab91a102da16c4029918925610766066805f13d61e340c38533037b033c356847f204104be5e79021170211fc03240cd82560b549db824f12ca2a1c04ac7dd0f72297202fc12b012a0b54127896500be03343448e05276e1a444568ff10d2a2974097853303b104be4f58ff103020b3c097813d808634ac564875522be104450b412f82560b5412788ad03b24eda066c2cf13d604ac04a8ff105aa093c02f8e0312ca1a6c4b187d70d3609bc91d89630892198c696405f94ba04ac04a82d5049e25947f8805f13d60b3c06686890d2a1a449db8181115a07ec5438649022a2554288812f049e29c44b240cd819a06f45438649027906f604a812b05aa093c4b282cf13d63fc41b18371129a06f434f8181067e0f1a0dec1fb276d) (ReplayFast.packedGroup 6 0x26ec4e689a703e2285474089e50f8a269c3ca8a3d161e31ca16fc31b13ca0b7c1b0c9d30f9a270216fc0791096267c4d48013229a0d843e689991cba0b7c4b58cdf12a10d86009914d1336397416f896d19be254a1abc01312a60d56120914c86a7257c4ee89cd0482062a1a4c84b13ca06ca060c0c10ecd0c7642581b286371d3c3e887850f2a3d843c0431792ca370c71242d3814247a2165c9a3059328e44d342c5a89e260a15fc2770869046e08d836685670fec92042b1931624c430c852f13190a864a7895510be253214fc4cf158d0a464e0871913f909fe44689550ade36da130c9510a4224b212bc40d05c646aa129c2f50fcd091e5168c6884830b7c20642218d6a1faa10ac02f0ee907fe6ff87d083eb1f7c4fe88870e32278a0f9c9fd110e4d8c4e041f1942a0da44c841e1880215b46af41c19322250c4bc8f0913b906ae4e0862713f906a630c89fc834705446f087c282db29944c34169834605a20b5c93505c626620b4c1c115f60b240f9816b048e0e820a6c7d7258e258c1708946826f432c22e89c113fa283c6c08627199904ae3a280b70e7a175c143914c823f1e0408ec8d30f0901a608e87610c6e04ac08f811d0ec2157c3c084c90026152c034859b09861e144b081ab042901a6095811f0f2217e408e8761179e1a8c2af87270e3a09b435a87d300d2098401981aa80d31ef43c1888d00d104ae08e8761179e1a8c5ea411f823a1d845e786a317aa1e443bd87bd11c6157c3c084c9002619544ef873c823b157c2f9875b0d8601fc3e9811d0986047c3c887d30bf21dec226856b0ade1e0c2928f831b8a501a08fc75b0b822fa42af411d8eb617042af87810992004c39e8bcf0d461e443c286c30eb6157c3c08bcf0caa001c2fc877b089a09d42b5856f0efe1e0c1ab905b11a61d3c0d885ef1dde0aaa03fc7610eb6195400385c100fe05943c2811d0abe2f3c88280130f0209b426488d30e9e1e442fc82d10f061cf43bd82750351047608e869b1555047600987850e9e186c32a80070b82033203fc5c1053e1e0400981870d421594732844b152614a43bf85f922761e0a02fc1f303ea193c022402f823e03bc08e802f0f0601fc02f813713d60b3c0c38fe116ce2a3c3c281f1089204ac2a588cd045a29742878c0b07b23c7c4b0412b805e27ac03f8137023e03bc02f8fe10f0a296c08e88270f061bfc076812b029a31bc7958e150ec2185453584050bbe16e483f82b3116605a4287878082d30c2c2bc84f8829b00bc4f5807f059e04dc5b38187023e03bc54781f1029a0cf4866836300be3f8452d811d104e1ad412a87cb001a15ac0b485b10b6615244f4871322f605b43fc85e90e9d05b601789eb00fe0b3c09b8b67030e047c0778a8f03e21dfc224811d104e30dc095414d8aba42c408b8aa8823f27ac03f826f005e04dc167811f0f12061c5b38a8f14b235cc0f8411f805e047c2fc807f026e27ac1678b6706362a3a08fc02f023a1e0c4f5813700be04ac3bf827300fe209c3a5811f14b615bc26783710f961ad441d8c6f1e5638543c287610c2a29ac20285b90bfe0acc27d411f84de1e4c69d81e10c86277c602411d93d601fc017877f026e047400987930f2e00242fc878b0f120c9c3d8854b0441047608f89eb00fe09bc095802f00be04dc1678a5b11c605b43c6878904061d845b38a8f063e090453582530e46130425d833d0f321e1430d85b90efe17e41b184ed04e603b408e877f0bf222cc3f4831708d6046c0ff814d0cc21b3c2328811079e204c45e80cb1fa1047608e8aee84a714a45478b6704de1b6436b82190b120e040bd8509188a42c45f38a9d0e2607d2120c529151e061c101826f0c86385429b8f970db20864019817b0a12043c00a842284530ddc59642118d06067c2eb416d80fe017c09b89eb059e05b4101c63704de2a3c7958f9717b608642c48f4682db296c494802f00fe27ac004812b0efe04dc3b0816d0bf2080c3a58327030e14a43b1856b042216c2101c07f005e017c09b89eb0f12061c08481d983e22a3a0dcc961195905b64f5807f04de017c09b8187151e14a4554837f27e60f7a08fc9eb00fe04dc16780f480ff00bc09b89eb059e047c0dc807f08ba042e0778043030e14cc695810b02263d5c0a485630b1a12f47f2410b8a66061c695816d044101fe0178781005e04dc08f81b900fe042c4ef8a6b1242001c3c487950fb223bc224812b0efe09cc0ec873c80ff00bc0858921000e24a40dc87890f2a04dc08f812b13d60b3c32487d911de01fc3c18f4f027a1d843a6834a80ff1f640c3807e82db0524106407f80fe0452085c16d0a96042c2b58137023e27ac0c385330b6105b60dc802f0f121e543ec844904061dfa085c02f03721e243ca87d911de047c09b816d0a5e042a0b6c137023e010c4f582cf030e14cc6528f5702da08a42a592de8453047c09b82cf13d600bc0dc87890f2a1f6447782290cee1d3c09e810a845300bc0dc87890f2a1f6422487aa83b307643ca420d8a5a010c7cd8240837327ac09b805f023e052e0849105073e12f452c411f80be04dc4f580e30296238c08f8187021229643c78a5d0f1a24a40dc863118e20fbca0884fd2151047e017814b11c6296c071812b026e27ac08f8a59068217e41b891050f2a1d8435d87850c3e083425a82290f06))) (q (q (ReplayFast.packedGroup 6 0x7543c88df307ae07543c7879111c6004c0ab899b134a26044d184c923d9055e0b6815707e61a6c0ea87911be61f7c0808c73157610ae35a82ff1125055e0ea87911be6055c1ebc96912ee25d43ef8ef285630294462415782ae0b64049415783aa1e446f981a311c6004c04987df16e631cc3ba914d175a14340ab82b1130507563c88df30346238c0b6801303aa26b44e9897f132e10ac4fe8e2511ae066c1eb442b85b2249c58980bd036a108c4e08635082e35f42c48a808847146c56241d58026075434d83f30c56319c57a88b101261f7c3ba850d133e40c4056843b16f9075645880930fbe07544b9896d1ee625aa0eac7df00260b648a687750c2a14344c98af503a90efe6718b8c84433fe44ac41d59bae02b20d1c78d02da004c0d1869b0f2237cc1df83f3044207544e989e312fe265c503851104f63aac4a48643258e188458684c305fe010c299830e83ab0754110c16d03460fcc1108d8c87e7235c017422182da068c3c8869b07e6088417f43f380260f964258774877f05b40d187911c4a18ac0cd8093077e0464a1a87df132e235c1ebcbbf12c9046634d850d10d2212c26182ff02322f6c5e78e4c877f0b3c80d802e83eb278c4c78a068347068c009879103aa27f46fa89e312fe283c9c3899683ab1f7c04941a38026068c4d689d313c621344bf41a383aa00bc0d188e316e607d40c58a6883eb004c0fa8b7283e7272c2dd89c68347068c0b681d5005e004c3ba86350986143443481f30086114c5ed845908221c7435083f683e718d4261850d10d2010c229817d08b210445bf85b683ab05b40d187911be607540f98a7083eb45340c5888b07c907ce3c8878f07ae0efc94b41d5898618d460381d482272f3c08941d5912a182c38e87250d42075476641a3909605b43c78791012637cc0fa81f303460f5c9a881b287af25d44ec8c891319068e31b81a283eb2c343ef81f503e30b644bf41a39096238c0f98c070345073616c896b0c4e25ca0d1c60b036a2bdc4b7898705b22c4a0b6c9e5039a068c0b681f10fa611743ca835307ad07c6211879102da068c0e68b370f1a10d44f2801306da07c41f981f1086a10bc215443584ae036482d80b50c2d10be0f8801321b510ae8c580b713461cac4c641f193ca28544d381f122e5108e3c68422884b010c41f44238f2237cc0b681a3039a27940098353084a00bc2114425839a068c0b683530f2237cc4f28013115618ec211d17308150d4e292862f06a510064e4943112b50e3e80e838f12490fce51c8a06844f436c4d1416d839a068c113879102da1e3444689e507e61f4c200845c87e722344f283f3166e28b4120918b24310fce167862f27f107fe120895512a6288464f416d82da1e443c6845d0fa617e41b48795111a07fa0b6c9e51b1a1e340b64357a06e0fca0b6c88d13ca1e441ab92770f2227944468357084610940b689da884b1e444f2888d03160d5a211c9e527bd0fce4e6801314e9089e0d181cd044e00bc455863a844f22344f283f308ba1e5447f8dff044d07fe4f281fe8817281c201ca3914290fce3c689e50f2236344f287eb1be6279444683f327be1ae488443f3939637fc4e643e5a48e1f121efd3df13990f5e44f87610d761e445e843d58fa60b744fa8766878727d4498437b93ea095a0aec15d06f50eee2be850286a7105c81842478c7a4fe2060c7810f06131c43480c083471e340e689e50f220d4c0d187d30fa211743ca85f914ca23bc841889e834727940d1824707be26b20d1c9e50026068c1dd89f7138e25641208e5b21b624f429789f287770eec09c8af30e8e188c29793ce8777004c1eb83bb016e48641208a3487771ad48c582c7882e4ce40198a46834702dc4f284030a4a068c30a87470c4639bc20b8a4722ee2644283856b017247820d1c1a31bc226944d380b70fd637fc1b18a35059e0b1c834836781c2128a0d1c1a307aa1ae405b8c190fd637fc1b180d32891068e05b89911832462c4c880b7034615ac5234357a5de486a1a9c791039a27941b383bb111a2794211888d13ca0d5c205835286af279485789e5078622341f9835686cf27941b383bb877611721b3c88d0f2227941f2918b06ce10943a38b82884b1d1c1e18013084a462c8c68c19242a490c4c34425a316486a1f2c88d0f2227941f284238fa610064908bd087cb22343c881cd13ca0f94200840b8c46100e4d08de320bd10061ea83f38d72004c8a68b8305c61fac60c825312610f960e689e5139a27740c589a7059e2c3c171808312850f7e4f2801307be0b8c16c894919be25fa1efca1513fa300422e43d786aa257a1eac9cb002606cc8a68a41154d0f3e2dd8a5686af0d5c4ce89dd21e227621abc74713ca327c1ab43c3a7f627321dfc56f16950eee4e98a1513fa509c4f143b58e5617e21d7ce390ecd0e861c7893b0dce107c5458b768733274c3598a148717212c03c436f8b0600321a4c9f512d50c6e26483e91c790b7e4d48546839b1e340e641d783ae1b420e6c013039a1f4450789b91412292c5f241cd8f22279416f831b039a22a422e41cd85be0d240e688ef06da227a0e6c79105be0c6c35c89e5039a0d9a1b6c631276633d412a8bf6839b073435c87b924350d263c882df06361ae44f2888d06920d9e5e887d2869322343c882df06360d2431481cc8637) (ReplayFast.packedGroup 6 0xb848828bcf1d06250a215c42b15ed0f9e00983e7139910be10b878d085e085c1eb855f0382004c20684358fba4daa206c2cf00262734874895f14120b842dd81c912860aec4d4872913750aee026863d0576010c0a58bb90d590f5e009840d07ad10be4fb87dd009a02dc6f187c508570d8c641440d842e070400983bf0026273487483e792be0134111835b05de02621ebc3bf13ed0c5e2648d6c842f0c5c0e0802f00260f5c10b89fc87af00bc00983bf8fba1dd218bc317038200bc02689cd13ee25e4874895f04e60d6e73d80a101521d4c4a14317838200bc00982228383013418b8b47062e013400980b700361e440e0835b13fa3ccc311877686b707043ee8ece85331f7435c8298862f01343c6835113520d6c86382e703360efc18b89d3141e27f44e0866518550efe4d489cd13ee282477b89ba86b701343c6835100260d6c2a58791077e0c5c7dd89d2877f26a44e689f7141243a40e089bb0b760bf422a435b809a03ec22543178fba01e2187c7dd21fd0bfe50a89dd137634fc50042a9805e2b3496341c192f23c040e042999b9e21420e0ca1512f226441b881c084cb067414b422d80261d1c963422393524b1a10bc623258d07567b0878483470ba40d78223184a21aa0cac2e91f3901363c5804c832748dc4b44179833632720b6c6d31ff5046e31f89a081ff06d47fd4097815e0aa2026c78d009901a63b085b90ee10136026845d0fa6046c0b687d100d2025c28680ff113e27b43c787910bf211342b5856f0b5a1e0c2618129a0b6267a07fc097009a11740b687d100d2046c07f851328de267a07fc50d0f021e0c434850f0f0a130c31a85b702fa060c5ed8a7d0e39025e026845d0fa205b403480070f021f4c08d87910bf2025c44f876113da1e3c226856b0ade1e0c083878511a61d3c34d8128812f01343c885f908ba05b43e880690f02046c009878f0992025c14283bf01fe06543a7869b1c4a319c0c987bb045a085c0bc835a832b144c3c283e728de0eba07fc04d0fa611741b4816d023622343c1856f21023b2204bc04d023605b49cd877e809b1e3408d816d009a274c04b869b032a144428d851f01fe278c4e081a31291065602689d302da025c34d8791132e26b408d8013032a28b406d8965064207545038c7701424b243218cc3177e23dc310819b05ea27042f884c305fe0fb429980431a2e0c3a0eac04d02da025c3c88997135a0c5c0cac16d11ae025e02689d30236065450380970a1a144428f89e312921e4421e8a2d07ad025e02689fd032a281c30c8a0f0b76274c4d680b7023605b400981d50f1e132406e82e31292337c21489e31382025c39e41d5945a03720cac04d023609340b641198142027a07fc5110a36278c28989c0809b046c0b6804d0d3603fc08c899b032a2b9428d851f133224cc0d1c4c30c820bfc06c8727217e02d421f4195823205b402687910d36046c07f89a311ae253c20692c90c422664568826b04ca130c17f8bcf0dfa1eec253915d196504660b6804d0d361e3c08d80ff0f2202dc00987df023206540ea851b0a3e10ac217829918321b540d18931163600ca14cc7df08a107563ef8013086e10ec3ba82410ee610d4310895083472634310898309860bfc292905b217e501a0cac16d11ae013208cc7df02da046c02680ff0f22075207fc7911c4a235c0cd8a0b0f1e035408c80ff1302253c13a8195133a2c2493e41959ac20fec51b41198a1a3e0c08c40ff91ae03543ef9434809b046c0b681a30f1e0a644cd89a51342268c30c804d129e103496486f50a3e1674499404d933601342868ae50a3e10f4499404d93462694361899b09922684150899d01ba0b3c22b89a3134203741678619134a266c653899908aa1ed43db80ff009a065495342a18c321b0c06e82cf0c710a663c8878f0346046c0b680130fbe0a640ea845f271e0a84288851f08d618644eb8465127911ae4ec893f08cb2c6c492445f8fbe10dc21d851b08a34534120843512a10a663c8878f0346046c0b68299086e11449c782e908af337c26185251f06303460f85b720d21ecc48944518fbe10ec286851f1f0610f439a893f12620ec41b4856b0f92250221ec0d305d61fca21dc7df14ed10de3ef80b7085f289c2b789db130e468c4ec43f38a22275c30c89d885431f7c15043158992154496c413b909604ec4e442cd87f6186437a42a18eea1bc43b942998fbe075605b92f92435068e08d816d0346144c0ea8299133626844a7840d092a266214cc5130fbe004ca3782570403267c3ba41a38f1e1e4405b801303aa068c4cd89a51342253c4c084c922a5068e3c787910026068c3ef820104820a82100c4c90fbe02dc0c58ddf175e1cf20eac16d2736046a0d1c9851f02270a06ac2cf04ae411c06a8a0a82af3b240e48bdb059a3b5405e88691ef9046e3c6811b0f021174471816d00261f440ab879107e61dec3c784c903221a6c03487bb063e1e442fc80131c4a235c0cd8c9d0efd055e08d89df0f02238c00987910ef61fb208dc78d034613b4471816d00261e446f981d50f1e055c4d689d312fe283c4cb8a0705b209ec5898927036e0f5c2e488d712ca0c845df811b1caa31dc18a883d04020a6440c43d793a605b400989fd084603744e0850d0a3e130c327894908a6010c20789d508b20fdc5bf83be82af)) (q (ReplayFast.packedGroup 6 0x594187826f0c6e0634017878b054e27f44b9893d12b21e444c58371007e01340b281098c6e042458943bf88462702153c191007e0c3c026826f0c6e05940c682a70f1d0c3e0268309060e080a153c99f054d0aee55483c882130f8c0da8108854f00bc264822d12a203944b582731cf508b60178acd08450646026803f04de18dc0b2818d0f1a0a9a0c6c2ef28de01145c7410983361d0201fc04d007e0d445d9803f01f600dc3c689df0e9e1d843c7800700261e043c884c9023e1494116840681f7013417d835101f65074225403f806e1dfc3c687910f1e1f442fc827500261e042648191021200dc3c885f90f1e1e343c5877f06da00bc1a9803f0ece18c413a8781133e13240e0403f8a52063401f41098f1a00dc3e8874f0f2a1e0415d8f610f0a149408442bb806e0a9e3c089df159a1dfc3d182730fd9085e6e685f8806f1e2c01b41eda70243fa0ded381036506c61708940829724dc1708952822b028458e4099802606cc76787751e02239a01bc0b7009a00dc2868099142a052c3c68a0f13a6147c288851b1292278c4e08187003613d4503861d188e0fec2818585060e04520a5c099006e14344e9851f1292146c4e080eb809a052c3c681bc813303ac01b8099009a3f1c0d89187124a212a0d8c50d10d204244cf4113939a146c4dd40eb806e143404c804d042e03ac0c38307022606342db85b1007e126408ac64902290636531804c807f01341838187042e16dc2d88b8109322ba4262803f215217bc0f68f9b16e1044e0268307030e14344258af10086044a075c099009a00dc286878d10d22c1c4cf87dd06a62bc4324917301d606341b18185170e0f24131803281331e3404c80370a1a06c4153812902130a9c02682ef021216b42b288cb1fee4cba153c04d1f8e00ca084c04d05de12dc25e8108845b01341a8925b1f8e2f3c019844b211a16b2084d32f11950266009878d01321d1c01b8109005e33ac286804d139a2c1c28d81bd029626ea084c22d013200dc286804d06a21e4417d8109160e1f74a0e804d06a2112c1538cf31dd649a48af85050ad64432116c78d036200da04cc78d006e06c408c87dd013200bc11682bb0a3e146c51a82d5927a14bc4da42bb8fba02dc111422d8fba1434026834101d2147c0848a351279042602681bd021106c6286804d109608b44344119895e027e4e68b070a3614bc4dd4099809a0d4415d8992806f0134009809f0f1a1e443c781190132274c50a8a0f132e281c01b84c90c3a06c410b8965258e0d6c17089e31292192c8c389c08363334c4bf4099813e04640d88217009a1e343c7801301320ad63ee8be5149e1dd44db91870115026602682ef002602dc4e68a091402026473542998ade228a0d8c09f0f1a04643c880130362085c0178fa705320ad41df918b016e25e4500837105721f2c96480bd0ad62c8c9ab42b59322436c4c64299856a257a10bca43009906c63c7878d0f2204648c580b7036225e44ee8afd1321077e3148de88233013404f91f50232013404f8a150026085c01792c70c5227042c7813d860e04f208cc04d013e47d408c804d013e1e3c3c8801306a60a64142802f077e0a140178cb1139a1324957861521261d4405080a9128614a40ef8a67209d0a6604f80130532085c15ac7dd0429085e10b809e8533257c10bc2b500990466026809f23ea04620e0c0a90ea1046604f878f062e1e4400981b112f227744c8811905aa4b1c30a8b311a1e35820d8c78f0f221e343ee8b570ade276c14c8986823301343c789dd12be15bc1a8811908962f3c3c381b12325046602686a70d4a43cc3c3409f8f1a07040268119013e28544fe8a0f042e281c187896501ba0d6e170824b12910c3e332804d218e066c1e74217813e27f450a8a0f0b76188c4e981190382004c10b8965258e0bfe170946f1291085e4fe804d06a20b9c93590831381027e009809f13ee1f7410b811903820bfc84189a885ff027c4fb87dd0365085e3a390fe813f004c21a81190382004c02680b7139a28242dd809f1402085c4af80dd05c2092c4a14217809a1e3c17384c901321cf204fca090b762734009809f12be085c1f384c90afa291c4d492c8842f0b84a378942813f013496290c70142066c10b85d7013e198c2254119823227f4507897f13a602dc3c78791246e265a08cc01302321d1c1878119194e1d1c4fb8a0105fe00bc06e42ff92f2273402683510f1e132406e82fb05b611544a1801b1375046608c87dd0f224aa408c87dd1b250aee07d81088447272c5188dfe82330704009804d139a25e408c802f12be09cc15d84c90afa291c11142bb93ee0d6c1114119939a01341a880fb05f60a9c08c844a842f185432f89a883831e340e08747009a085c4f189fd140e00dc5078eb713820bfc4b280dd05c20aec4a442ff942a199475b89c10026013417f8653218d0bfe00d8f48857714cc116c1bd0295085e10b81c10e8e004c3c7830f13ee277450082a11411085e0e087470026085c01792c6842f07043a38013009a1e3c116830f12f20bfc16d801b128507060e0821707ae278c3c68a1513fa188c4b289d30026283c2dd866525920b3c17081c91292175487283cf0576152c45043d78f1a085c1eb842f038210343ee843713ae378c09044378382085c1eb916d081b01344fb895f081a) (ReplayFast.packedGroup 6 0x432c87087750c4e0b3c4a8802f01872d1c041403f8016432c01f80ef049e1e4c3cb80c30f121e040ecc0070bf206362a78c568187002c01f80e50db6093c06189c713a2052c0b287e513364b2441d81378c4e26ba072c18d10d1030e07784c90db61e5c12780c30a9e2e8401c802f1f4e04dc49e892f126620ec072413789921bb4592898a8187002c4fd8947132a0b8405482751cf500fe061845d007e322c01787a30c6e39cc0da879b166217e201fc00b01861e043bf876701521e2401f8007026e1e8c03987d303b214344cf8635098639bc67883f709063f820ecc00b01861e043bf876701521e2400381370f4600fc86581d912c2139c26488670695076631a84170a4a130c1dd8cf10992089209bc0c30ece1e0401f8513133e002c289877f015204dc84b87fc826f002c3c4879f0f3a25ea061c00b007e030c017813713a627443eb8165031b22c44cf41658016255a09bc00b031a04dc4fd89fd127a1f5c72d4137801600fc09b8ef1133e030c01790cb02ca08543eb89b282cb002c77890cb032104de00580c3005e432c09b89fb13fa059449e413780160634061802f007e432c0ec8135026e14344cf851f082e25241dd87d71ecd04de005802f052225244bf8273164a13242be8a4721ca04da148c00b005e07648658e1683b3002c865897d128e09cc59284c90afa291c0c8c423137d063600580c3005e432c4b1896512a624b40b2c7d70a3e1dd20aac57d148d030e005803f0a26267c061815513a624dc47589d082ab322c0058513049a03ec4fd88eb127903ee07d813511d625047eb893481f7002c8658947137e0b8421140c3801600fc289899f12c625644b289510fae189c870403f911a030c01f877f0f021d9c22e87830f463ddc3e980fb0da620ec0aa413b867e0aea07dc00b21960632066ce1713f900fe061800b005e21a406680fb13a600fc4e840fb805e21a409d816513fa37d44a480fb12fd05960178c968277002c4be89fb128e0ecc07dc27316490336005802f10d2258c64b89648187002c84b80c30fa61e243bf845d14da322c00340c3801621a412b90cb0ffa1dd2026c26f0c6e2e4201fc7d7160500de554800d02fe0f1a01ac2f101e9003e3e887610b822fa2005c03f00161e2c446400b806e003c3c5800a801f00dc01f800f006a0134061878b13c50136026816507f2011409d40c3806a00dc0268165001e1e2c0178acd0522117201ac037009a0594007803f05de03343c5878d140e329c22e89e3110e27f44e086190a2a1e3c26780350322274a01ac03f006a278a040c571000501fe9c78a8c806b00dc04084cf01b61cf2007c791006a00dc02681650f7a030c022813b005e00fc28b807f01f6275c4aa800f136104ee026835116b6221443e844302fe29f4489888081f71e3c2b784cf0f1a00dc0268165007e1ef401a80c30a2e2b347d3873d1d7216ec6bc40c381860132075c62712d500d603f804d006e09bc01f82ef0f1a03346538165271e212c3c78317027603ec4f989d9136e15bc0c880eb05da00d20c8c1d9009903ee03f878d006e033401f804d02ca1e3c09d831710964e3c653801305de03ec4eb89b1032225540ecc35108a906469638ded162903ee03f878d006e033401f804d02ca1e3c09d884b05a226e415089b481d704ec137803506321f2a066d0970099020602682ef06820df45b2407f8f7a013401b803f0f061e04040807f0ec2059407d89610efe3a7c3b380c3830e07640424081806e013403f90970ec101fe01b878d0be601fa01bc037062a00fc01b87830f1a248404087a30f221e3c57e85f8810300dc040804d05de030c3b0863127f1030e01b804d01022ea43bf878d0fa217043c787910bf209d45f44081806e0c5401b803f0f061d3c3ca80cd0ec21aec75b8785010216e43c885f90f1e00fc3c1804d05de2fa413a877f003621a414c4081806e0c5401b803f0f061e343a78795019a1d843e886b71d6e1e1407587a3007e1e0c3b38869018602043c740cd809a06445a3803701f62b344d4878d019903ae29980ea819b001c4ef80cd0e9d064601b87a301f62b343bf803f0f1a06364ef878304e62fec3c0415592c23a7a01fc03f02aa06340c8803f009a1e2c47183a306d9063601f804d04de30b43c5889f0c6e420c0c64191807e02dc3a78731009a05543c588e30746420c00389a90f0a2e9c3c041558f16227a01fc03f0f160c240c8800b809a190c3c6869b1c2a05540054309809a0d4417d888516b621f453e941d0f750a9e566874f0f0a258400487d10ec2186c6664191807e0644026818706120c1c2948b5f1cca2f0a0c8c03f009a05940c8878b054e0c3c18a431b85c2037218ac78b08b90a9e3c782a7009a064401f81650f1a01fc4cf8315138e27240a580dc862b013413782ef00fe059401ad38f194e267c56692c7155a06c401a89f3127a25647ad89b4806b1bfc01a895112b62a145f7819b036a017a01ac99f06362a5c18a82e1100a24d401a8438836306c44ae42a7832200fc02681650f1a0a9c03f400b809a09bc00594731b1609542608a5922162f0a03fc04d00fe1f42187c965138225247ad8a06855305fc1c383ca854f4e3c4cf82a881cb132413984b301ca39ea0c8c03f061e0134137863702ca06340178acd0322267c15389c7158a26ba153c03f009a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c2598f5b12fa251c96591bf046627848aa8571000640a2066c00b0056030c3c980ef219603342a78135028a186465b8adb0f55051600580c30f26033409a80ef0a9e130c12790cb1862051428681650b0e1e5c08385b508422afc0ec92cb18da05f482481f58606244c00641d998ae24c20b2c00b0a1a1e4c09a84c301de21a45bd87e515ca0e7c7d18421157d051612780ef0a9e30c45d0814503d64b1a0a2ccb71265033600584c3018603bc127802b140a186406685870a4a041c2da81451862158c4a38481008612fa066c00b018603348658896819b002c65b89f08187002c01580cd13f627f43eb80c3271e42444da40c3801603344fd89fd005627cc06184c302ca18540fa852503b2147c49e804308a611642078b7f00622684232897316b224020ecc00b0056030c06689fd13f61f5c4f98215001607620fac00b0056030c06689fd13f61f5c4f989d70a2207d410ac1eb160907d600589d70a2207664fd87d726f9059600589fb02ca147c0fa893c82cb002c0b289fa829b15f408340cd8016030c01580cd271e056c0a681d9042a1ff43eb89c10a3603741ad802e842b002c865802b018603349c7815b21c245344cf82038482092c01741d9940e26dc3eb9090829b002c9c790cb143626fc28d90910ffa4b240a682cf005e07460c3872d1249056e9c780b7109607440ec85b903e61f5c4f18df5138210144638f5b1f522a946a7815b000507ce9c78a7683b3276450387d7193d07460058a1b076626fc50289e117563adc3df81e2819b002c06180b70056432c26180cd01da14cc0f581d109da07640f986150c32010c229846b140e116420789750fae0f645bf8b050062268c63180730b9e172c26b921683e7002c865802b018603340e881d903d607d450385b9229a1ff463680350afa07cc4bf41f583d622ea0ecc00b140a16e40ec87fd18da00d42be897d03e7132431941d98c3207ac8a641d18016030c06681eb0056432c0e881d90c32276450385111c2d07ae1208c6d08a63e1c54d8a8e83b322ec0fa41d1801603340e882cf13e22d9c01880531fc10746005802b140a2adc06e40cd818600ac0e881d90a4a03343eb81eb0c3250c20f5c7d7098602dc45d82cf04ae3f8441d86b514e61f0c1b1856b165216b2066c00b128e002c28f80cc83a307440ecca071292186461841d190d207443eb81650c3224fc7cf89d883a3002c4348947019b0c6c50240c3801600ac4b1896504421f5c061909112a1030e0058965005608840618963019a00bc45d40cd801608844b28963019a00d41bd88ba832304d47b340cd819a25920b2c7d714ed0336005892d0a3e258c3eb822121c1030e00589630fae233a015c00b219603343c4877f0f0200ac01fc0ef0f261e5c0ec402b801603343c0874f0f1200fc865802b0a5214bc4b0946f0c6e3e9415d8b8b000e0a847b387fd060e07ac10140878a9e1342015c00b019a11743c0877f0f121e0c263802b0a1e1e1404387a301861b4c41d8ae51e7e1e62061c00b0f12277c3af40bba8361772043c0cd0f021e0c015850f0f0a030c01f403d8bca0002015c00b019a1e043c184c7111a11743bf874f0f1200fc05d81650f0a2584645802f0f4609cc01587d31da21d7c74b8e8d0b7a067c0c8402b8c6e1dfc13986d3030e09bc18380850d1a07443928087095600f415b8433036a0fec01541918092007a0b2c0bb019a1e0c116845c8177002c06689df0f021e0c263888d08ba1dfc01f90cb0176002c0e4909714163b243fe8ed50d6a3422066c00b007e432c066824f0db60a640688165135e271c313948113864b2c2c385291b5607cc4b64165807e0334068824f05321b6c0c881650a1a146c42592cb0b0e36ac4b581f38a0a0d8c81d41918016432c0c889fa82cb093c14c86db01de153c5d081651342403c96486150c1609bc1838a8f1f2e2caa0b2c00b049e03bc2a78ba101a20a64865863708462664807826f060e2a3c7cb931481a31b6c3c986350a66130c44787250e3a4f041158abf0b590336005803f019a254c4e389d313a20a64068852f1e4626ba068c165019a254c4e9803f109618d406886d3191620ec4b68ae503ce06d430540d18016270c425850d13a21f5c05b81f30186010c4b684b901a22b941b5875f09de1f1a0b2c00b019a27444e987d712a60a640b240cd807e033415d800b044a144410a8299019a1b4c05b90cb10962adc4eb89e30fae322c41d886515ca1604139833109ae477c39e85cb0ed90896066803f044a0aee3698637266631fc0c0424da1961dd2112c225042a0a64066800b2196385c4d9422d8da61e643f88d8e819b002c01f90cb042a0334286851b045a14bc4df89c1026a1f5c31b8fa517163d9c150422d80161444286884b27aa2adc4eb89e30cda1f5c02184b901a2292457240cd8016085414c803f2196093415d80cd001600fc10a8299049a0aec865946f0a5e1dd43eb822d13810aee00589fb28de14bc4be84b3137d0a862be850485330a44120424d8016089486580cd0016089410a80b72196093458287d7141e37d4307897e849b325c12642258016085401f89e1001608944f88291a12e00ba112c00b13f6432c0c8800b08a6105406887fd272e25f4061c2f50185085601f8965042a144428d89550a5e254210ac00b12c61f5c01f800b12b2) (ReplayFast.packedGroup 6 0x21e43d1401f801600ac00e807f0e9e1d842dc87810efe432c00f804100c63f8402386630ba202ea031c00b0efe1e243fe87d30bca47a426d8c4a808f002c03f874f003a14343c0877f0f12432c02788690ece02a414d819b00a21e8c02384c923d20c9c1a5404780161e043bf80a90f12011c7c987a909d10146137883b05de0aa402f81c51f0a00cc7fb40418016130c03f845d0056227c00e850d0e9e1d843c0877f0f1201041ec84d91ef21f4c41d82b3089d0106005802b00fe1e043c48041009e1ff42f28f430f3214d2027c0631fc10106005801f00fe00ac3a787610f021dfc3c487670152010476887d28083002c2dc90cb187a3f8200fc00b00fe00ac3a790cb003a007c30a877f04e61e8c13a85f90046002c2868789007a00fe1be8fe1107609bc1778b8916520aa46948f84804709d406285f8803f1dfc00f800b0ec2008c3c084d90f122a0c14587b08047002c13b82790f0213743c486830ba6008c19c8294803f1dfc3b085b9003e09cc3d1803f2226227c3b085b90336193c021845305ea07e41fd8f62807f002c39d87810f1221a406684e8803f0a3c889401d801601fc3a7802b0ec216e43c0877f219600743c289610c3600fc020801f005e178c26384c90f0615f482d876705ba1f4c3cc82a680831e4c00388d2803f002c3b0861b0b721e243f486ff113e117402784cd0996007c542819d0fee01440cf80410aae201a028c33923d1007e00586ff0fd21e2422e804f0992131c3c1857d09961334054876713d237143d188d3015202ac3418681100a007c40c81b7123e0adc0ac80ca809f186c2dc8bf30342175427385570d0602944598a85033a014201fc61b0b7200fc14385da807f1e0439d84e70c360a3c1468358803b002c03f87810efe1e24865803f003900963cb8230804309d4468401d801600ac03f87610f021dfc3a790cb113e117400e82cf005e008401284c709921e0c292857d1f060eec1508dc5081e104c3b380b9001a0b7470e83850fa50096005802f059e16e43c0877f0f12013c1088024809f002c3c4804f09ce17342e88a6d053a1f4c18f832704de0f141be85f8809f028405487670a66010c229846502220fec64c8782804b002c3c48781009200bc157877f004a139c02785e5256a0002027c2cf0b72193c7f0883b04de198c35a85d71a6e19ea012c00b0b721e243f480ab01520a4c4029113106e137c7bc82e48043002c3c0878904ea0a2479b834a803b002c03f874f0efe1e2486580250186002c012807f00561d3c3c0802108ba109c3bf87892196013c3fe87db1fc2018c3b3801d00d213242be81070a9602a461185d109c501a605484e70ba2308a00ec00b0f021d9c05487890fd21e0c26381a10092201400e8823018205da031c26f060e076a027c78100d2011e00587810efe1e2401a85e50002173c14b40359fc2198c7b387ab0afa152c0834025801601fc0158781004218543bf827504e617e43d180250ffa3f84137837d05de076c0a183cb0ece018c0b980a9257a0242012c00b00fe1d3c3bf87891d16002c03f877f04e61e8c13c82770e7600ac3a787810f12432c4798023004a11941d7402580161e243c088f3001609e413b873b0e9e1e04865802309ce1e0c13987a30e76227c3c080a101521d9c299804308a60bd408883fb19310086005845d113e1d843bf874f0f12432c0238021006a1ff4027802501870cdc0cf8296809f002c0d08788804b002c3c480c3099215f463681070ece152c05480250083133401184e2806b002c3bf8789028a002c3c485b921c61dfc47987e9006a179461f84cd0996201c13287f6806b002c21385b90f121fa407e925d21c620143ff88c102a639b43d180350ece02a402080f88043002c865874f0efe011c3c4873b04e609dc13c87a3009e1ff401a87670152139c96d802300420cdc14a404f80161dfc3a78789009e05163418337033e3a42027c00b0e9e432c3bf845d008e002c865874f0efe013c3e987891ef203362a5854f0299013e00582730f4609e413b873b0f1200d43b380a909ce23cc011404780161d843c48783098e011c3fe804f019a068443686830187033443680c30f4e0992066c0a51c121ea48f440c390da008c3d284e0809f002c3c487e904ee09e406183e1057e0334027868310d903361f483e1100e007c77140478f06131c22e889f0ec216e4703807124ba1dc426387e904e609dc13c8409008e13dc1f08e9f11b9030e2638e9f0ece00c42a58cc080ff002c01590cb00fe271c4e889c90c32030c06689d3028a07ac4cf884b0b0e45343f2899b188a2a3c25d91ce83d7002c86592c6828b254c120802f1a72052a066c9c912a605144cf884b040603320b2c6191175051600589d10fae2fac4e4405180a2200c42187ef09620f741ff84308187002c03f89c70056272430c89d1018603344e98647196e266a066c00b0c3222ec4e840c392a607ac0a5407f801602dc01590cb018603bc3c984c9194e01fc39e824f04ea1e5c4c5407f801600ac0618793194e093c86580cd271e000c09a807f133e212c9658797005e1b542ea832709ba31da03fc0ef049e1e4c001854f17424e3c6188135194e051465e88d31332061c03f82cf005e09bc5d1407f849e02dc03f4145926a0c9449f400380164e3c65380ef099202dc4df8a05141a)) (q (ReplayFast.packedGroup 6 0xe1e52685f516610e168688fc7254d002e005842086db002c620410b8016042a081c00b02050d7e005856286b3002c3624355801627c21a8c00b0a550d0600590d280ab002c02a40198016006219fc00b11310ce60058580865b002c3124325801622e218dc00b22a90c660058a1e862b002c8d4430f8016273a184c00b17250c0e00592f285ff002c99342f180164712176c00b13890b7e005921285ab002c34b42d380162be215fc00b20210ae60059124856f002c1d942b3801650020a1c00b02850a9e0059370853b002c491429b8016470a14cc00b163d0a560058ada8527002c929428f80162b0a146c00b12890a2e00592fe8513002c99542878016404a13cc00b1f9109de0058ab684cb002c559425d80162ac2126c00b16c509260058aa083c7002c0f1423b801623f2119c00b228908c600590ca845f002c456422d80162242112c00b237d08860059106842b002c8d742118016456a101c00b234907e6005844883d7002c3fe41db8016331a0ecc00b1d4d07160058a0c833f002c4be419d80161e220bbc00b1355056e005896282b3002c4a34153801627420a6c00b1425051e0058a04828b002c50d413b801626fa092c00b13c10446005835e81fb002c35840fb801627ea07cc00b132903ce3418aa281c73b440798b40819b22ec4fe40c180160302065c8791291031600582750f2e2652061c4c31076302422740c18c321272012c6d90e3a1c7c25d8024817b18dc36d900f04de1c946eb8c168177223c807902d230902ae92c8998814b002c4d580b7132a469413a8321183205446308ab90476124c419832d04b9027e1b58248812b1b4c00e4091801625f44918319056d01fe31b8e6f0da637449998c7f20ee00cc7e98504808f18dc023406986c63512031c1850275011e33181350da63caa015c00b09390096133800c803b130c31a871c8007002c865801d00061e243a7877f0f021e5433b802b004a2242015c02b005e011c8448047005e008e001874f003a1e543bf802308b9011e00580030e9e1e2400e879500c61dfa015c00b00061d3c3c4801d0f2a19dc3c0877f219600ac456802581de153c012402b8016000c3a78789003a1e5433b8781219600ac7b380ee805717cc00e8003005626a402388e3111a200454f4047803a000c3ca802b135211743c0877f0e9e002c3c486770fd223cc4618df1259e011c3e985f902aa009c3c187a319de2c0404a402b8016000c3a78789003a1e543bf802b00c7230c3e9402b80061d3c00e87950f021dfc005845d0f121fa44798023008e238c3d182731cda21dc01540479d160e4c402402b9182016c2478d4c8047002c3c48df1004e17e2001c00b003a000c4a989c713a2273491087e30cee266c0748bb51309000e005801d000623f401189fb12b20904015803f8e8e1db2015c00b13ee23f40158629008d00ae005876d13f5008e005801d000623f486580230e8e00ac1aa824e8057002c3a388fd21960d547e540238016007400188fd2196008c120802b007e26a431189a700c6094c29793d880c7188c5838b04807f002c12094328057002c00180230482007447e85268047002c00e800311fa2bcc01182cf005e095c041946f0a8d008e00580228007002c00e90cb005603bc00189fb13ee1f8c3c991071ecd000e005802b01de093c00e90cb00c600fc167802f05c21e4c3cb8389220e000c2a781d9030e515485383c704d24f048c2835f002b3d7c37b4003801600fc017802b049e0b3c1c48afb0f260b8403189470006061c652804323e214cc1e38e63028e0052031c02b007e013e1678f21005d00fe005801d00561e4c3cb80ef0992093c05b90cb007e2acc8a98aa0807f00ac3cb879301de007401e854f024900f600585268057002c00e90cb00c600f40058063007e00ac00e815b009e038c170824b2351018e005801d007e1d1c45690cb229a002c00e803f005600bc17091a9186625c2027c00b10fd00fe005801d219600fc027803d936a27dc01e89fc809f002c01f802b003a22b402780e305be0bfc1d1946f133e03ea027c00b003a00fc4d48814807f002c015801d115a109c020803f008f396c0c582d513ad01065a3802e807f007401f8041008e358c04f4047801622b42934041801600fc00e88ad146a12ba01fc00b003a22b4126402b80160074865896512be00ac4a8803d8a362f92015c01d12be2564015802f007a147c288892d1866255201ec00b0e02258a015c00b12b2008e4b1801d1ac6257a00fc04d008a072450583871da9007603f877f0f02007400f82cf005e008c3c2899f0a1e1e0c0e883d48047002c00f802f00fe1d3c01587610b721e043bf90cb004600f43e982dd0ece11943b8403d803e00bc167801d0a1a193c0278fe1107609bc434805105524c4411786d915f62afc694932e8047002c261801f003a143403f874f00561d842dc877f21960a1c01e87d305ba1d9c327804308b20f6401185dc807b01fc3bf82750bf2007c017801d0a1a193c01f401f805601fc3b0801f0f26001c301800b0f26001c3c48cb70079007e005801d0a1a01fc3a7802b0f021dfc3c4889f003e1e144cf850f0f0601043fe87d300c609cc3d180d91e7a0a82020c7810f0a143c3c1899f0a1a1dfc0208a8f010a0d8c18f82d3209e372405e82b90f45010613a82730bf2) (ReplayFast.packedGroup 6 0x4b413a8e170343051c0928153038a1704826412d81f224c4a3a898681b7000c00481f9018e036c4b2815b129a254c576894e81b7000c06381eb0a4a002406d812d10a60512096c003024607e408283f50eea3d0c071c275133624dc1b480e2824703e44c2854f067d036e00180c703d6002406d80ff828a04b44e940db8006031c0f585250012036c07f81058c82130c0a3817704060c8463083ad04b205cc2d7856b1e96071434486d90e3d03fe0048003018e07ac06d83f501fe15ac0a88f43133503fe2928641098616bc0c1869f068e069c74e806481b703e44c6898513021324480846512cd031e29284c31d3216b40c280330d3e0296133836480131e7406d877f000602940fc80c70a960bb40ce85f9064e10ec00487b0818f036c06380e78ece06743bf85f9064e09d40fc8b9f0f01031e06d81f9000602943bf80c701ce053c0ce85f904ea11740768781034204140f587d306d237640a880ff18310416001862b060605f42c1807d087623d4260810481cf17e40aa87830f02039c2a58c110ece048c17640e78f0205542c1819d087a1d9c7e187d302fe26f2063c0db0efe17e400180a50c5607e406380e70a96158434f8f5305d903fe5a084931ee9039e0528bdb01b61174001862b01ce1d9c07f87a31f820034001862b15ea1e0c78893b30f45039e06d80a517b61dfc22e80030c560c0c073800d1f821e8c07fc0ff1661039e0ce84bb0afe1e6447a800703d62ed2063cbdb033a17e4193845d0c5617cc2e486ff1c361e0c82b87a306e23c444248b310ece031c09181eb0fa61fac1b684eb01ce075a21ec4c3033a1174091853303d61f4c1b48151168215aca1740db8f3a036a0e3c689012905e60e3929a82eb2a6419e808481b705d40bc89e301b607ac61440db82ea05144b28997064e036c21e89491d8a274a21ec175000602940a28965132e18ac091801f151e25fc1b18b13036a2f5c3a0417982ea05144b28997064e000c052862b03f2055418189c1129214843ba81eb003e25fc7c989d282eb02940ba817907c325540ad832f8fae127a0bcc15b0fae000c31581f902aa0c0c130877482eb02940fc817903d60f8421e8177024a03e4101832102a23064569827518c20eb4249882102ea314c0ac417581da05d41978152887b0f84052817903d6000c0fc843c887f07e421b443d87ca18ac26183eba4e21dd4572836918c2306412c86b51e5e2ed21f0c0a5000618ac181815502f207ac1e9c1f904010c0e294843c82f3000c18183e1024a0fac0bc8159003e0f4a0bcc3e100060c0c1f5809181f209d4001862b03f2007c042831f012206d40bc874087d718ac2618ad916fa00340bf85830b661584466869f1c250f4e0cf8215189d048e2618c6d0062160c2b088cd17b614f2082c8310c56375c00681230a920fac0828f4d07a50f86181800303f21f5c1f083e4860710fc0019097033e0554315815315ea09bc6eb800d033205fc0ac83031f26066c18f83c900ce32aa21fc0030c560f8c0aa850d133e10f68188b8b054110ee31584770d1214dc4148dd48873027c4ba4397872e276221bc8690ee910ce2618644814b1e74052426b9eb604ea0d6c3ff135d029600181f9014a281c4e9814508ba25944cb83e71382130c320843303d6214c4d6818b0a66278c2be8e2f008628444bf891700ca33240d6826b036a4dea219c9d308ba05141f389c10c820c9c63b80a915122524137819b1f1102960fc80a50efe1d843c085f904ea057c2198783098e1e6466887d0886b190c13782a9004910ce0ce877f0bf20c9c13a8781000607e4219857d030e14a46e285b10f462334598864304da06d4183937288672e7c3b3415f833a0c9c0f587d311e63f0c1b48c1915720eb427586cf10490296052815f109607e421981471eba04ea219c84b07c707e470b415f814a000c261864102be07ac1f1843182a610be0c5812487c70fd400181f924e21dd4286886915ca0da40a88c19075615ac35a8259142241ea0afc00303f20f8c0ad8147056e03e413a815f19a207120afc64109861a24012836502fe160c136815e87c7000c0fc87d707c3130c3ba886918da00c42b58561119a1f0c34f86b51cbd057e46685b2814b1bfc1f080a502be0f8c20ac953129e31cc4a843e38dfe0f84052815f07ea07ac2be84ed03f21e641f1914d0eea289c4cf905b08290f8e0fc86d50ee902960f581f9014a056a0afc3e103d6057c4a983e3129d10862a5942e87c7000c29284c30afa2eb4496823714220fc4418415f8f320f841fa8525098607ac2be84ed000607e48a683e3144e105423283bb0826103c74e883108ce15842a4815f0b5d105613a81eb1be610544ba84eb179a368c2bd43e38a4a15f41f14415870e0dcc4b4802d957200b21f1c4c3130a396c74e8931142220c21f0c00307c210544a9815b12b625443eb83e2882b000c1f081f907f2000c1f0857d03f21f5c3ba850d133e383436a43e18afa041c1f085610d3d10360ad895b081325441ffc62111750fe60a383f782a60fa609d83e78c42324a1f1c62121210f862be810706ca09b446641418d3e05042d843dd940e27045e289e287af045c99783ca804b1a2401243cf83f21dd21d9cef303890ebe1c3896a8747152c624415d9de63d2c0ae8bee873f15d43e3420b838e1ba41bf820b1df1))) (q (q (ReplayFast.packedGroup 6 0x1be572877480db01a40f58009000607e4036806f140e0f84261864113a6514406b894880df01a407f841500d2002403780e2821b036c4e4406f81fe01ba082cc7302a503fe034800901fe038c4ad40ff80061904261806d00d207ac00480ff02b6054c06b8e5b02b103fe0018641098601b403481eb001204144a7895301ae03fa082c0030c82130c036806903d6002408285250c82130c06b8f83117604342649451120224ba086c96d03ce0dac2fa8a7281af14942c480d6820b14942c4899b28a224cc06bc17d01ae16bc0058043122e4704086406d80d201b40a28965135a07ac0048f3d13a501b6036840d00da01a40f5810503f229543ba410580da01be03481eb004a00240fc838703f208040fc838f035a13243ba851b133224044b5406d80da254c034894f12b607ac012879b12ba01bc07fcbad125901be4a784651792252a036c06903d6009400481f900da01bc071c1471392268c06dc54f174101be037817700fb054c5d6815880df01bca288f3d126501be3cd899b13964f84292899b06621e6c4e5806f055e01f411a8e771e9620442b5882f0a060fec42088be80fb14942618c1e80db07e4001800900d203b432084c3084e13b40f5846508a6104c006806d00fa051c4e48c59134501f60f5807d05fe0eca03ec77500fa3cf426489a512d2170461b407d9336220c4b685231202079c42284d509a606dc3f7406d8d12414a034c0250012000c034896500da01f2052ccaf13a501f60a289d30a9e05d4956406d80d2281c0018009004a018c4e081f9068d01a60128009000601b40ad895b00fa255414f806912a101f60ad895b0006018c204406d83f20024036843d00da0094004807d0702029406d815904d6051a06dc99f07c502962c4817f0a52035c62285b102e2130409f835e80fb01b40fc83f900da009400181f90fae08040c3806b04ce49b459e86150ed901b6012800900da000c0318a991fc205d4137833d0d3e06141e683c905de0d8c108406d80060094034c7d715323f84137883b067a1a7c35a80690f89018e0638525153209bc41d835f030a4fcc031402580da1dfc22e87610bf200940af8780804b01b42fc877f0ec21174012800900fa1e14052878305a21e02052c17f0b1202942948c4501ae16c4260826f021e0d7a03ec19d0efe01f401a87810f06153c60884330ecd01b600480db03d601b407f40ab8a9e3122036c0db03d607e40368147070e01b40ad80db03d600940a98e5b085e05642c4852502fa035c82d8043073a0434685817080db036c0f5800907ea2e7408280db03d600940a78009000617240fc8e170a1a22ec03680e31f0628fc055862106d22bdc4d840e383d6038c21c89a281c7052445d406d83f2385c1fa842701c604b403684ed0ade0544572412d87ea048e7a189c880db385c1b98e7700da211c7a18522820b036c0f581230011036e012800903f2036c503896506ca051403e84c3006a274c4f1854f182219144a440db804a036c0ad895b0fae254c2228955006a336c4a8403582fe130c01a40db804a002400181f901b604140a3815307d204140bf84c3006a04b43448fe0820b1f5c70b832711760414099ca550c423d0c4d741058a1a0c9c1d191c681b705fc0fc80f90fae04144c284c324ca00d62c485250b6900960048035033a1fa43bf845d0bf209d4193802503d61f4c1b48151176230647688e9716820eac10d81330926200c2a98d48804b000c004877f04ea190c01240a58f022ff40ce4025804a003a01ac1f9006a0fe401a81f9014a0dc44b240a5806a07e41b68035014a036a0d0c98d0c42260a052c7d70a96352405241498c420eba052c98d07fe260a01ac00303f2190401a80a502b604940a9812d004a07ac0c5412d81f209d40d08144814b00d40528965065e2552052c0350006190406d854b001202944f189d31b1a30440f5894918da3fac29d40a5806a000c32084c301b6152c00481f90fae0bb43eb8641004a04b4636853b189a196a01ac00301b6152c00481f9006a05144b2899713a60c9c05280f583d63d0a052c145064e274c63b80a912921ec46368663014a00ca01ac5250006190406d854b001207e401a815b01f2054c07a81eb02ee080c19083ad0756396c0b9825902b2114c0218413081e245c006835f029210940df81a526f503d60a984c90c82130c01280f503ae1dac27084e507b202a411b815883af07140a38c310dea05641fd845281eb396c07a8158806b036c2a5800903ae165c4a987d703f200d20ebc7d71a92075a071c7d701da147c07141d78fae048c4c287d71cb624c407ac30701e9036e00481f901b6075c1ee843d8692051c092829f02750d264258e1683af075c0f580db03f20d2450383e1a6aa27021a4c1d703d6036c0fc8349028e0e1e9aa813a8693075c0f580db03f2041470b899f14aa22ec310838706910dc64ad851d12a1075e06d81f903ae0db6503836593820d1e1f389d283af036c0fc81d707f10cfe1f3815283af036c00181f90fae385c286899f030e22ec2d886150ad600943e188930a364be2082c98d130a0f9c4c140db81b604141f08964820b075c0f580db1b1a10fc29980030c82130c176810501f10bb60fc83ea83af036c001864103f20094018812d12ca056c4aa9475125904b60968145034f36444cb412d90d2) (ReplayFast.packedGroup 6 0x103c209932f1ce1001600180050012016436d80552766209a02ac005001202dc02a800300b2001436d92f50c562e2c7744059801202dc002879701ce240c965880e80ab1e5c0734009800a01540ce80090bca1e4c00380ef048a016202ac009000a000c0638055162e06d407f810d00720a72086c0050012031c02a80ff0f2e000c58b81b517c6076a07fc0050006031407f851700720b5c04940ff800a000c0628be31096024c3f283ce818b1b6c2618395111e461202ac0c7000a002412780ef000607e407f8177024a03140a38bc50276130c13b81530eea514c9e0810d02b2015472a83a90421043632084c30a66010c5b785ad122e060c1af40ff818e0024002824f01de03fc43483cf0fca0afc8a1899a81ff001407780c70012093c0fc810d1096049c2a78775174203fa093c9c913862f144d7410d800a1e5c29984c3021a031c00280090d56162c824410d818e002400181f901ae212c1e787e501ff0a544ce8bc51331031e002800900061e5c06380ff0db62c5c6d581b51796076a07fc005049e002406381770f2e03e419080c50b0e03bc00181f9028e054c63b83e7015204ec14b81590c82041c5b7819b0016060c03440c7800a1e5c004824f0006031c36d862b162e2bd46d58b2b1612039407f40c7800a1e5c004824f018e043407f880b133d043600287970b0e093c07880ff879e1f944cd89810dda24ca078c50d133e3e0c1d840c7800a1e5c00483f50b0e093c077800303f24b2c7d380c701c31f9404940c7818e45340998774818f19040838b6f0016060c8ef819b00d31a7c59c806480130014001800900d2031c3c187a3017a03bc26780e10ece305465b878481c3190c07040c780d200140fc80c7024a03c405e814681e32f1465b813a818f001405e80c680a7061c2618533006231b47d180530b164f048e79262818f01a40048005049e03bc0018643196e1e5c07080c71a825132070c26f1db5031e0fc8fa7018e133c4d88f5b1271031e28b92c70c4226c44b585f7126902ae9c292f480d30014127879301de1e5c034819d000e17e43c083270a9e0162034c005000607e4063806901560fe2034c0050006403c03440c781de130c0638e9d152a06141af40258b0e2dd4012850d133e140c01a84ac815700142c38b75004a002412787970006190c1378cb7144a01140e981f703362a24a26405983f21ec40ce4025961201aa00fc18d0f0100262798005800607e40028733016e2234471889f033a1dfc22e82a501c200240f587d30bca007c0558780803f18ac3f4819d0b921bfc3ce82a1060617e4286876706d21e0405488f3176a139c0038471043e19543424009800a227c0938002800b002400281eb003e05148ea8964803f001400480ff000a07ac02c801f00120094048c1eb086100960fc80250a9e1dd42888324804b270c5f0899a800b002400f8025028a25944e9854f000a4ab2012c059003e00240028025033a1dfc3b3878127de1e0a012c43f01e21f5c3e0812502a60564760819e800b00140ba8002800b016400f8009012203b400281eb1be604b401280ff833a04fc3bf402588623e9c01283e30ade15d42b98865130e25544e1833905622932048c0e7021a21a47d381f90eea1f5c07f402583f2385c3eb8865004a144462f8986804b317c4c240058006009402c8fa70012007c315813d010a2a3c18f8363000a11744b2897f132e2c4c0da8a510e810016001826f0c560c1c0e18a8f06c604f421d8fa7062e17cc0fc814901221fa43bf87850bf21e043c187a303de1f4428791e70e7a2cc41fe87cb0b8e08fc0024091800604f43eb809082932a3c1b18bd3021f000c09e814e812302440ad4059803e00940048003021e07ac0a4816710d205c43158b33146e339c0ab814500b211720b8c783127251444e1416782920094001862b02a32ccc51b82f519ce340a0a4c01f021e07ac096800903f2052413f8151069204fa0a8c20315ee04920a7c1f907c9052600f810f03d604b426181eb003e000c012862b001209fc1ac81f907d604fe0b387d2825b363422e410fa12e0092086c145034e2592084c5f90efe19cc3b340f181e21f5c0ad8273033d03fe0a2821501e31f5c09281591d56067a037c3911111007e07f8003004a007c078806f021204343d1819d0efe1f4c3b3921f0f0104360018025003e07ac078806f0b12291c1e94109872233d207fc003004a007c0f580f100de1624523899f03f21dd4073407b83d60f3a037c07b0c5614bc03740f180d2000a00fc003004a0024034803501e2007c3c08767133e121c0ce401f8006009403480f1003e05144b289d312921bb41e08996803f000c034803503f2007c0ad895112a61f5c87b401f800601a41e0800300d200d40fc862b01fe054c07c80f102b2007c10a8109033d03fe70b850d0daa39bc34740f1806a01ec315806fa1260602034c62b15ea03c2012c00900d206743bf802503d6018e3e98f3d0f01009603480250012000c031819d0f02153c3c1877f02ea0bda031c0690efe067401280090006018c3c081750ece267c42b406d9e6e0672034c1f900d207ac03683e500da01a40f58009000607e493a81eb00de05144d680db13a501be218806f021a01bc79e8317120225b421b80d78c82130c299843308a6010c17a84a5122e4d3c03281830425)) (q (ReplayFast.packedGroup 6 0xc9c06589dd139a12bc2a792c70c2a00140fc8c0b0f620f6414440cb80821e5c002808b04ca015c3f18003139a1bb40658942821b00540208057000a161c52381530276077c0a6408b802a000c0fc808b087e1dd409e884a8117010400a8057000a161c523808b014f061c5e0408b933e2c0a020c015000a07e4117808b029a04340178041014e04ec4ff8124821b022c002822f03f2043413b8774821b022c0fc8015000a08bc0a6800306a6513c09d408b811600bc00a91f5000502b61ba839e811702b40458005045e10fa085ca0312a902b60458005045e043c00a408b8116029c017408b815a022c002822f002a000c0fc8353229a18a449a9451135d02b60028015000613d4056808b014e08bc0fc810b289e2702085c015000607e405b852f0216043416280e9229a18a42a7852f17361e6c4dc410d949a317c35a856b03d1042e297896b12da146c51940ad8a52005400183bb0542107420f8a67015a0c1c31882630385022e002822f011600141178015000607e4067c77509ea044a053c0150e72000a045c94328a2273200ac0050116029c0a681470c3a07e400a802f002f09dc96340158116029c0928005002e05340a3861d02b607e41778015030e0564170835c814f07e4002808b029a051c30e80a7005e005c11792c70006032c0ac851f02a5032e00281870a52033c0c440a78116051c00b8005045e056c0a6861d259605646188152802f0014045814d028e056c0fc80a7002e0562004c5250012140a053c005011605340a381f90196000c0538125230e27fc09d40cb800a022c0a6814703f2092c053c02f1471022e04580a7019503fe58392c68197001416987e3128608bc065879704c9032e17086ed1399029e002808b045e1f8c065818703f20c1c00a802f095e029c183810a802b0014117830f07121e5c5d190a7002a0f1a065c005011608bc965802f00061f8c0fc8307021a042c053d381258d022e00280ff059e00bc045895b05c224fc0c380a7140e1e4c1c48ba30f2e03dc853801584d24f048c280150221029e04580ff005e256c170893f0496049c00281f9027e000a045c08b024e029c4aa861d1749029e04581270c3a03fc01781f921fe27d47fa892c8117049c30e80ff005e07e4170808b014e052c065879713c6133c095816713f904ae30e85b90cee04aa065c7970195052e07f802f014e049c30e81f90296053c0ab918702e3212c87f415783f221a444d414f824e187404580a702961aec00281210535052e07f802f06fa21e41c28e710b0a10640a5942b0a05029e07f82e1024e187401781f9014e053c0ab886302cf25244f1918715c227020abc127014e18744318997237227f20a7c24b05c218744318948814f022c07f82e1024e187401782af016e0e9c0fc86bb0006055c87f8efd277639dc2ba80a7130e461c1b989b1101a20cc0b3842d029d059e10e825b0e19055e35d861d055e02dc1e190ff1dfa0dcc73b850d0ad615d428183fb029d022e3ce80ef01fe0b84093861d005e022c4a48b5d029315f482d408b81de03fc093861d005e0abc05b800503f21aec045815702ce05c42bc857721fe13c430085fb14e608f40a441718d761b920b3c02f014e461c4d887b91385055e35d861d016e4a8c1598a1d1dfa0dcc0998b0109e2053e30085fb0293063c0dd408b805e00140fc857d20b6022c28683bb0012267a09fc13f0569050e33f839311e6201207fc0ff024e07e451c8396827f28fc8c3855a81ff000c09381f901fe45349a380cf0801049e093800512be07e409f802f05c2250c0a1918703d9050e002812701a904fe09383ce819f0c1c0c380ce826715e41ba87c6824f001400184af021b00145838307030e044c067c649019e083207fc1f91471039e00281f912b6436c4af40d58e8e287202cc1f9028e436c0a64051a7024532002c005005e01442f9805906aa03543bf87d308820b7435a86db17b61b7c400876708ba249476a888d07224a642fc40d5800a016401780d500a10166028829100090146002802f03f201440778793049e016412087730fa600843e882dd0b821d9c96580d7901e301202cc051000a13cc0174051800a00bc16780e70efe01443b382dd0fa609bc00184351532190c250869f028606149978f6f0799014602880e70f061d8422e877f033a001401780590fa6000c06b80ff000e29b207fc7810f0a0b443cc40e7800a00bc16780ff12ca056c4ad87d7021a095c1378127086a2a6432181b101ce3bcc1b183cb078a050c0c281111fc2326a093c10d00a203fc4aa892d0a3225940ad87d726fe256a086c0ff12ca056c3eb805112aa256c002802f03f2000c06b88da81ff014400282e10482016449f8949000a0b84120805902b224e4137802f059e1f5c0018435153206c4361864b1de624d41b181431fc1039e1be88ec80b309bc002802f151e02140c3932f1ede190c0014051800a00bc02c877f07aa1dfc002802f059e07443b3826f0552000c3218a9900a201144cf878125c631f40548033001a019403684bb119a3db202cc005005e0b3c02a81d100b225940ad895b0fae000c028826112a218840d940c7865615543d74059800a0b3c02a802f03a20b841ad8159127e1f5c001814b00a224d44cf862114ed014626185251fc2002402885e7089d01561bd802e8013) (ReplayFast.packedGroup 6 0x2f8c02a4003803e1dfc00a8041005e00843e982dd0ece51bc22e805700050106002801f033a00542f2823b008211740b080ee8083005400f87d3033a01043de8005111a08ec3c087950efe1e0c3f48ad316021f8406540578042007c3c187bd111a18c459986b500ae17e40a8878110d2131c02c4057802a007c3e9800504763062020c005003e00543e9877f033a00842f9823b03f201043d180030b92027a020c0030042007c0ce946f00e2042200fc021000a005411d81f90082257c00f802f04ae094ca37810a803f010400280150476254c7f180410042001400a824f0006257c00f862912a225940ad90831c36246c7194041800a005411d824100ae054c020842e80b34ecc0e48a3719ce0fec6434041800a015c0a680030042010431483530275015e00a8241000a08ec0fc8059066201b402b805d1b1a1dd43c98d5b27a9017602e80c880af01b40318059002a0904002823b03f2015c020877510ca0dac53987051bb101b602c807300da01ec0208629138226bc06d80ee80f7008400a82410006001411d81f90c5e105c3ba850d206101b6039806300b2005412080030b9200842f98005047607e403d806d008101ee0108353000501ce00a824100060084002823b03f2033c9de406d8c52027c4b5406380c600541208021000a08ec1e7843f04a6212a031c063002a090400f862900060084002823b079e01b415e82f30251007e0028015003d01c69d98a3719ce33d2031c06300b2001402e4057802a0904002805680c7018c077801504820084002823b03f204b40388253069101c600a8241000a08ec21f406381de0104031862900db0054120806d00420054a3790830e6a01ea036c021210626ba031c0ef000a285400a8241004200140fc81191c2d01660028015047609044cd9277002a008400289a7008218a44cc899b047614bc72d8932808300540028241003d0086002801504760084077824f0082018c0ce405591861d3a020c021049e0014020805900a9017606d89cc80b30084127801501de038c02c8021049e010400a80ef000a08ec79e89cc80b30084127902700830054010824f048201b2010c005002a08ec44f80210f2a1d8422e86bb0e42008402080590f010106010877f002a0f54010845d0ec200543bf889f0f02057c02085f880b300840ce80150fa61d84002879508ba1e0c35d877f0fd2227c11d81430fc2017458088c080831e040ce80150fa61dfc002823b1e7a1e72010c005002a0164020807100e601c4020801513d6008407380030b92001411d81f9204e10e2039c01513d607e41134071808200544f5802101ce001411d81f91402269c4e68979120201cc26b877480db001411d81f9059501664b28a07142a409c4d64055828e409c0a64041800a005411d804100aa07fa020c005002a08ec0fc804106ae001400a805784760f7a020c041000a005411d81f9229a28e451189a313ea2eb449f4041800a005411d81f90eea27d45834021800a016200fc23b03f2453200ac003002a007c8fa802e802b00543bf81f90ec2010407787930fa200842e080d7002a06743bf801f005e01040028793071203bc167858725961f543b391d9120e1e047c28ab50152106448c8f3680830054036889f00821e0443487830ec200143ca845d0d7608bc02b85f90f3a15bc2ca40578ec21e0c2638e070fd2067403888e48083005403687670ec200143ca845d0d76227c3bf80bf00ae1e044cf80a90081015e00a889f0ec200143ca845d0d7602fc3c2822f0efe06742fc83270f021f1472483751e861e5422e86bb045e1f0c276819d0af6015c05140bf803e00bc002822f002a16542b5800880db0054002879501da08bc00f802f055e1dfc3f4819d074e0b943c08143106d008e413873c803f008c0778005002a1dfc0ce81f90f2e1e4c2fc8aaf003d008e036888d11c6227c39c806d113e008c471406d800a08bc00a845d0f2a1dfc3f4819d00da02fc09387830ade1e0409587a302221f0a095c01508ba0014117842a824f005405f800300da001411787950efe049c3c0819d08ba1fa439c87a315ba1f0c2b985750195049e00a845d000a08bc03680030f2a1dfc3f4819d0f021ce43d1811184e639b40a1805a821f3d9c3c0410da59e1e0205fc06d00060054002845d0f3224843ce8005045e005422e85f9149a47d43d1406d800a08bc00a845d0f2a1d84036878327760054002879508ba08bc3c0806d06961e0c3f4819d011704cc58088e480db01b418884ed002a1e0422e80050f2a1d8435d822d045e1dfc0ce83a703f204343b3879b155e1f4404587850c3e4b3c23687c30f8a057443b83790af5022e276845d0d761fa40ce83a7021e022c3d1827311e604447938337017e1f0c2bd848d1dfe1fd2045c45d0d761fa40ce810f0f46022c2b98575019604461bb8aba821f19241c2837d164e0fb4738410d80da00543c080050f2a1d84117877f04961e8c3ce819d08ba1fa404585730aea21dc065c1431181022e5a2845c80db00543c08005045e1dfc0ce85f91a9225ec2a780578f322aba027c89d0fa10106036879c802b0054020804f0196043413b804101de054c2648005029a015c00a87970116099413a800303f218c49638629027604f40e08158821b0434065c04100ae1e5c002808b04ca1e4c07781f90fc6)))) (q (q (q (ReplayFast.packedGroup 6 0x414400640bb80060724174868a80a3130c00a80510db602ea028c003002a014400d88b101c21f5c4cb89e3129225fc001827b1d560bec41d826f06c634345ed40e18006036e00a801b007d032e0bf8583137901b6001883b10362d6a028cb47002900fe4c98b0480573e2c0014015807e00540ac802b029a051c30e80130772054a00ac015005600fc0a38051047601b2028c0c1014e04ec0928013178900fe015873f019620b4028802b019620b406d846900060054077802b0196036c06e803f0e7e068c32480e10a9e000c41693610f5503869e4899a81bb20b49e540db800622ac01f40cb81b61f8c01580cb1e1a18745118ce9127d036e001802b007e032c39f8b07258e18543ab40cb8e7e00ac0609381152200ac060873f140227341f389ba807f1cfc0158747007e20b48a6403f819600ac00a80ef007e035e4fb89cd1376044c2a78cbe819f000c0c382fd071221cc5d140cb8182032c01fc7e3007d032e01587470e7e03fa060c01b000500fe015803e80a7146c0a9402b805603040bb8147002a03e4065815900a6023c0cf834104f6033c09d86210a424aba067c159017e3aac092405382b208c407d8619019e02fc02940cf81f61864118815906ba0492065c0030056051c06588ab0276004c19f40cb8056051c00a823107ee0326261864f0a66114c021945308b20f449e09198818300ac00a8003028e01c40ac8915196e08c49a88053969e04ea015c0150056030406580c90c2a014c077899f019e198c06b873f0c4226bc4cc854f0fca1eaa065c01500a6032405f802b011e032a06bc2951609032e07084688193000c0608615269a00aa060c0c10192005402980c1017e1cfc06540cf9d26000a05fc587017e202a060c0c1019e1cfc2c940cf818200ac00a85870a52000c0d7864300ce140a066d08f0005030600188ab0055014e001891500571cfc00a8793026a00ac02980c10c320a54720898c81831e4c09a873f131626843f28f1880a70054015873f00a60324060880b0197267c96340c98e7e21a496340a5814a261a060c73f0b0e03c496340bf876214947c14053802a00ac39f914d258e1f944d0899b15ca108c9658053133102964c08a2b1309014e2c3904900a5028e4c089850daa1f9453b40538b0e1e4c07784c3020e2dbc0058abf02fa07d2015c01500561cfc00a92c7004a21a4029884a80e3000c13782fb030e2a3c4888b66805b0cac3d8402b996e4e3a00ac02b005a051c0a2824d000600b40a2802b03d60054038808f8c8601ea038c81704661faa016c08f00e2000c047873f005607ac00a802d11761dd49c088ab015100b6047802d0e7e00ac0f580a3014a0c8c45d8f7b1445029639f90db1321028e39f82c8811f00b401581eb011e265c4d683231e86274a047c02d005607ac047898d13460c8c091408f8056023c6f9802d03d6005405280a3064601cc7a181008147005401581eb011e37cc052873f12ce397405181a0814b000c7798817134900b639f802b03d602942058003014a00ac00a808f1be60064016897514020a64565938110ba02a64e4851f127d0296001873f005607ac00a80a5140e26b44e980a907ce2eb44e0885d129102a64e981eb19ae26b40f581490b310296015808f005a268c4e48975014a4f4c4ec40a5805600b44d1898d064627240478df30e7e07ac2be920d075a31cc3ba854b02e626dc2868fee805b000c015873f03d600540168775109622ac434402d8056023c6f981eb016e13b43cc802c8147000c4c08985175a2174498402d8fd63bcc8b186cf199e00b204fc84b1609023e45d8615002a01ee82c800280e7205c001405d966e000a015c05d028e00ac117806d91f2053202ec73f00ba281c015806c80e308bc39f840a80db08bc201406380060b9c0a48c6b0afa00840d7927b1f8e04c487c8f71013637bc2ae808f0a91018600182e700c206142b09223022e4cba02ec00311761f5c39f802b2702006c3ba805700b31874583402b8006245400a4017922a000a00ac02b01f6051c30c80150462005a015c02b0fae27f45038619002a278c11880a48057005401589d70316271a015c01501820e5a00ac231002a07ac015814701f6054c02ac00301ba0f9c28f813b00360562015c01503d608c43eb8a0713a627f400180dd07ce147c4e0801b12910056118801500b200ac4f989fd1342436c8a689f70c2a4e3c00189c704621dd45d6806d127900ae11880550056005402c8df304621d0c02e89a313920c8c8a68747271e14942618f7b00c501b64ea845280c7268c191857d241a10841d6405d82ca005202cc059138e000c1188775229a147c9c7801b127901661188055046205943ba80578006272452a851f003624fa020c003130a1b5428f801b126100ae00182310056051c07d81530c3201040f5822f05ce07441dc815880830054015c003005607ac02089c719be33a449e4055a47a281a020c02b03d613b41188041139245343a3938f19d211aa020c02b03d60302015c035019a00d40208a070fae00aa020c003006a0b9c11880c1045e1f5c0e88ced13a500d63a3938f1f8e00d4251402f80060c3417382a90cc622bc09a4021800614947c181cb0775007e0d48a06802b08c40a3923d01f500161428003803e00543bf8041005e00843e982dd0ece00143ca819d0006) (ReplayFast.packedGroup 6 0x1dc01e8915006a1cfc00d8a8f271e212c1b180c3140e25fc4f189fd04be2702061c7d7169629dc2b789c280ef000c01e8915006a005403b80b99e661f5c434809b17ea319204dc93f05b625d2049c003208a49845ad90cd04aa0f6a03bc003007a00d439f8015059e006c5478b6706c60d3c822855d098223d42b58583074a244c5c2921100c302dc85b403d8006245413780350e7e005416780b7005e00f40308077140e27f42dc861913a6234c4e0883b0d6a17f40da8c5b00bd01de001891504de02dc3eb8869002218549c78d110d6a01dc5fa8d1d13ad01de68e89d880c3000c48a826f005e00d400d938f1096004450389fd1382234c4e9403d80062454137802f006a018450389fd0b7218644e9803d174e270201ec003002a0b3c7f0803d16f2233201ec003006a01841378015059e20ec35a8fe1122a281c4fe80530c3216e405b83d7007a120c23c80c30bfa16840da85491eaa2af2030c003002a0b3c029891504de00bc39f80b70fae01dc41d8fe10d6a01846848b2880c3000c0298d2d110a4cbc2bf803e807b018401e4077a71e36a2029c00304de061c5b383d70aba411201ac003002a0b3c05b8915006a00ec79987d70096014c39a81f280a720ec7f086b50f861f142b583631652041a025c96d05b624da01dc0030a52061c5478b67007605bc1d2904509823494732403b80061cdc5b3403580062454137873f002a0b3c01782a9006a3f1c251803b140e27f48728ec6803b000c7e3801d0066092c030803f0a96157408a8c38807f000c030826f07ae00f4230854901363e8479683b715ad00f6001904524b6019201dc00304960054167826f05523f1c251899f122a00d4008c73f0021007600192a7165d005600a803f007a014c092801d047600ec09d8515029a18a4957403b800603040ac8519007608c414792c6803b01dc01f8053024a005407c80b7003a04ec05e804b162e06d401c81da803b02dc00e8177018a034405d815911c2067a00ec6350db6403c00e8d11205a111a029c01500ee00f401f8053047605342c38a47027618a40098111258d014e03b8015007e0a8c09d809300a501de01e803f002a08bc0f58077017201d4092813b0097145402540b9800600fc03b803d03d60054092814501f22d1c0cf8215003609ec755815880ef00f401f81eb045e005403a88b10276014e029804b84622b1407d403d807e10c401f8077027600f40a6862900a61de201ec015007a012c03b809380061b6c315810125e901de00a804b09ea264ca1a404b807e03ec0258a350299012e01f8015007a03ec118804b0db608c43ba850d00ee049428c80d102b101de20b82050a0500f601f8077029a00f409d81450c521c42048c00305d20724837946f0ed201140b480b8807b00fc0a28015007a024c0cf8215020a024470d86b51575041600180130036264c1964093800600540ca803d807e00f403bc03f002a024c03b813b028a01d40828176812700fc11880fb009601de01f814501f200540a9818b024a18446dc8a46809722dc09d403f800600540258077007e1f940ca809281cf039c3d5407780961cfc00a8077007e08bc3f180ef139a153c08588fb1766000a085c0030cc64f7201fc04b007e1cfc08580148223267c053884a8217000c8a687750c2a14344cf884b02133e94080c1af00cd03c600186310ead039608986671495036e9ee800280ef012c00a8075800618ac3ab40518c56040423b819702d9012e01f8077009626a4085404d8db62f2c6d5404b80ee013401f80150c6e014404f87e5160a0394025884a80a301dc02680ef00a2005405b807500721db44f380d38fca26840c9899a80ef0134028803f002a01dc4d4807501de26a405b90890eda1f8c12489f7139a48dc4bc4077809a02f400a4075807e1cfc36a92c6805b1554016404d807e01344d480f0809b01340f58051026a00fc39f807700ea3c6404fc9990c4e268203bc04d03d61db2026c03f0e7e01343eb89fd077e274a026c003007e005417d863704de027c02680771f2e011204fc00304de005431b82fb007e027c0019045160a14344cf8187098211f42db409f96ce2d6c442804502fe433416040759306189c4c54051807e1cfc028807480ff09f44e3405180a200fc3c981eb013e0054028879303d64d9c03f4051807e1cfc028807593520c3c8a64051807e0054028884b01b5014600a805100062e1436986371bae2bd463f9233001a02c403a405180a20052057c00301a630940e78b2b015e44f206dcc97136501463698c6e807f000c06d80150212014441688ab007d042602880db105a005408480e0821720b43b641098a5e00fa070c82d0e7e2c148a68ae5095e04e42df851113ad036e00180150076000c06d80ef00a21cfc00a801b132603843c987e3026a27342a78f3705f61d943d840db8006014411780da805718f401540f1845e1db2028c003002a18d4261805101e21e4c36d80c5111e0b1c00e872516a603449e0918504560e6c0b18abf137904067d6800281ff512c4c240f180a207ac00a863501e203fc01f80fd8006130c29988ab0602010c9a98459090603f207fc00301e201440f58015170a027401f40f180a207ac00a80e3007d039e15f854f2721038e00184c30c6a14cc180804308a6426c25c841101c602bc5ff40e397b6)) (q (ReplayFast.packedGroup 6 0x8ec5a98747046243fc00180090206337c01580ef15ca12bc07f82f900fd00d64e48619138d00ae0018009002a00ac01a80d90096010448a8f070fc6000c07784631765010600480ef002a00ac01a80d90096153c0098c6500823c1c3f18c508083002400a80350056319406c804b0f2602f465b81350136234c0808934806b000c00480b7003600d402d80610082053405380f10006006c0a3831b188e1e4c0e2404180b603c4001800901de00d400d802b00b60184053811101da02dc020825d0fc627344bc89bb13ba101460d81e10616037c3c982488083000c01a801b0012016c0208061800606bc00d8615270228bc2f5806714f60b54241841b208a01947188269071a321202dc003006a006c00980091352016c07d815305721e4c11082a70ba9016e001801b006a26a400480ef01ae1f8c020c111036500d603880088057000c0048015059e2cec0158b43000600248448b0b0e8e392c0da8875071202dc01a825d061e46141078248806b000c015803510d200248448b0b01a900d6001800921122c2c3a38e4b036a02dc3c9803501f6051c18c867a806b0014001800910ea2cec00a82cf07122bec438850d0586422458587470a4a023412e87e31f3100ae00484f3019d006603080028013000c0048035045e005400c863b00560654020899f0379010600180150012006431d8b370057000c00a8009003218ec01a802b1ad641bc75a821900b60244020405b802a002400c863b006a00ac1678246805701dc17882e3062900660018015059e00647ce8015001200ac0618035045e016c059808d012f2c3c47386232749016e00c8015001200ac0618035161e08bc29789a916c203446c94019802a002401580c11be600d4587822f00320b644ba86bb0fd500ae0018009006a08bc00a82cf005651bc7ce8253071501060018035045e00541678f9d071500ae0018035045e00ac455938119be0c72015c003006a09e466f82b30a22045a004c035045e00240158041132603c404c40418006002401a822f003603c41c58003006a006c00480f1045e01040a987cd0275015e11780788083000c00d80090a52010431881088083000c00d8035045e0d840018035003626a41178a1d0006002401a81190056010400d822f016e015c1118a4b0a36373c4b54057800600d411780090232006c00980570a3626d433b8f670f31015e00480b7006a08bc08c802b0082004c4418a31138e29c433b8799015a016c8bc87ab018e154c402402b8006002401a822f032a015c4c9802b00f1015e0018009032a00d407e4009806a08bc00480b92702025c02b899f0365025e009803502a604ec28d80ae80af00d400480b9270208bc18e8035002a002405c822f059e025c1cc8035270208bc0d98057022608e45254097800614a40d7818702461a4c2f7847b09020fbc2d78097006608243874123800641145d940b99c02000a004c003001200d400a80b904f2006c08a811b845e1f3208ac2df138100260018009022a2cdc01a822f27020c72004c003022a06bc01a822f002a0b3c66f8fc71ee200cc28280090a1a06f208ac035045e1d1c08a831527a209e208bc747045e29da08ac00301fb08bc00d824b071502e614582db062902be1178309028d011e1178a1c806b000c00a82cf006a3e7400a8047015e00d40f580c1017218ec059809d0366038e0e6809e8173005431d86370a522d542b581fa813b000c31b809d01c62e1407e4047800602e40578035002a0b3c31b826f020a3ccc06c87d7008e011422187250e4e2f6c049848502fe14e4732404780ea011c1188d2d00d90416001826f0c6e006c5478b67208a13046ab847d17b605bc47a410185b625aa05cc003006a0054167863700ea09bc05c88b1008a110c0bc81fd0e4a1c9c01986d317b6076457f8b5081b3067c16d8158817302bc00a82cf007502be01a8015059e4e72030cdbf04a23ad467080d915be02ba01ac015059e00d40f580b91be6030403080cd002a02cc06186bd1346268430c8b828167219416c8ae480c3000c00a80c30c760b3c29481010c8606bc7d680b3055a294c1438183236a0182080c015018603e435e8015023603e631d80c501a346cc16c9182818b000c229864f13a9030e0bb82d9033d03060f889ac8173000c01a81eb002a0b3c05c817705c605642148cdf019a054c42581f2817300d40f58015059e02e4060805f018618640668088818721a40d940c1800602e40098035002a0b3c21480cd271e07ac0b840b9802a0b3c0668003002a00d466f805f0172000c00a803519be01dc00981eb018243fc00a81eb01860b8c4988f3b126d030e4cd851f12650306001801519be017c00990ff0006337c28683bb0f320fec37a8a2881731864044c93d05c6268203bc0891359017e49f82e3134500d60018015059e00d40a3807702b20b6c0cf891501f6186405c8003122a051c0a2813b02a609bc154830d01f603040e28bef036a017c0cd829281831b647b287228173000c01a8147002a01dc48a80fb0c3209bc00982cf016e3f8441d86630d6a19ec0da865300bd01de001803501f2051c00a82cf016e01dc0cf827b122a08c407d85b900760adc39e4077806a051c00a82cf018204ec0a2824b00a60a7c09240119096004201ec57f06dd00d60018035002a245401e80b90006) (ReplayFast.packedGroup 6 0xd40f5873f002200a44cf9345002a185403d801e805300ac00f80650e7e005430a8043010e17b405083d9006600a426484e88053007c00480c1006a01cc0f580b713a64be401487c48067007c00480650086021c0608035002218ec01580150c2a152c2a7893713a651d44e18525008e330c10380330281011e00f8065002a185402185ed07da0fc404380b11061010e00a86150012020403f8068806b01bc00fc015008e007c0218035160a1f945ca8294806b005401a86190071007e00a938f0e8e32dc00a874704de002403c8047271e185468880d30d6a0d8c539801f0029011e00a80fb0c32051a021c0150022022430c805e802b00243cb8011008605640a9851f00260154021801102b2054c00a80470022002403c808d013a03140528eeb22be2cd2021c0150012010c04d81ea808700543b682cf018e1db400a801100de01dc02f808f01be010a047c0150022023c31d40439452010c11c808385c6250a037c09b0011010e4d189a50472269a00ac0090f2e004400a815902a6010c023c17703d62eb2021c015002205640a9851f008e037c021801502a60a9c004807901f601b406482710275015606c92c6808701bc0218015028e054c07d823100220152037c015028a00440ac81530a3e08c41a8405581b20152021c00900f2151201cc011015100d60089164802b00d400a81eb002200e400a81eb04620044881801503d62874004805b1f2a01bc00884a3133d00e64348a1c802b002407480790462004400a87d7045e034c4a4837d0a3e3d2200ac0df026a002407482311ece00aa008c0110072005414780dd01c1005601c80150022010c061823b2165010e01c8015002208ec4fa81e2807302fc06a80150022010c0638039012e00e40418015002208ec64f80d50e7e0054008823b278d020e01c873f002a004411d93ac807302fc02180c701aa0054008823b010600e205fc0090f2e038c07080be81c7038406a8015002208ec07140e1802203843a340bf81aa1cfc00a8011047602fc0b840e38566327c13c40e1817e4e0206ac0e301c21cfc00a8011047634b406a40e381c2198c06d8009002a0044070823b017e4e043cd80e503650386070873f002a004411d87ab00560044071852f1352005411d89f50e7e153c9d582be81c7038400889f500561cfc00a823b0f56004400a823b0a9e2dca070c0110442037e3cd8008812f025c07040dd8086031a001c1950005035e8c88002800b00143e740d5a76a000a069c885000503462218002819b2db400140c98c9a000a063cf9d0005031679680028183243400140bf9156000a05cc429000502c6058800281672de400140afa4f6000a056d3530005029e8228002814b31ac00140a39ee2000a04ec2430005026e5a68002812b2cec001409196b6000a046c2e70005021e155800281030d0c001407f868a000a03cc33b000501c61a6800280cb06bc001406185f6000a02dc2e90005012e175800280870c04001404185fa000a008c011006b1e5c0044011806a0042014c029133500d633c80028037198c04a8134802300540f5801101f6054c0308009002203ec02d879b03890046015801503d600d400889fd13823dcc4e94011802a004404f938f0036015c071854f160a08c442582bb026a4b42008ca1d0022005402540118006337c0084035805600540f5803500ca274c53b8c9f018a278a01ac64f098614cc021845907b2027411880350082021a032ca1d000610a400a80c5016622ea030cf730275016e0a2809d08a60b340a34057826e271a025c0611175010604e8035018a0fca01cc84b0366006e00183010c2a4fe49c740158006002419d93b50006002419d804100060024074801b007204ec00a811a8073000c004833b007201061c180f68073000c00a801b001203a4009822f0056015c0c88003001203a400d80150a1a212c28d8115041604bc0cc402b8f3a002200ac0031a8e00260018015001200ac020863b009600e439f9191063e1e4c514808f0476356c06e40398096005401580410462022401c823b01ba19dc032404b808200ac00a817705c6056201cc0090f2600540158041011218ec09a805b009605ac3138a1d0fca00e4452404b8006002401580410f2604d400a8089145216ec118863b01de02dc5a9805f0c3202fc05280650fca21ec025899a80cb00ac00480e701dd016e4cf80bf10d101060018041005622ac032823b00b6054c0a687b90275016e001802b00ca08ec02088ab002a01c4587805b036618a44b582d91331016e02d802b002a146c8d982d912d501c6001802b00ca08ec02088ab001206540d1938110960232032c041002a0b3c066405b805644e400a404b8a9e132401687b10e7a0ca414182810626116c2a14041846200ac00480ef002a0104061804b01c6019411d805a80cb0054020802b0096038c061800901de02dc3c98aa7014601840698a1c80c303e4059404b802a00ac02080c304620024077804b0476025c02dcb0f16c219dc073404b81920022020c0030056337c020884b009608ec03c404b8006337c020884b001203bc18b82af01da02dc3c98039194e4e3c025813b024a051c202822503c2020427b404ba71e212c0158135143a0a543f289a11336234c4cc40418006002466f802b16a6040c3a3823b03c6000c01580090206))) (q (q (ReplayFast.packedGroup 6 0x3e00587970012005c00580ef001e1e0c267880f04621d8400687d10b82101a00bc0050012002c007880f0e8e003448381b51311003e00b800500121d1c3a7800d0fa225840074017801208c43b0800d0fa2170400580ef002e240c3cb877b0039005e04a8fc706cd00363c9800b800a002411687610016001c00280090f461174117809b042d002e0028009001608b411780090022035c23187808017001400480070ec2002c3c287990fa21174117822d013617e4006878300c62f7a006c009009e001a005c00500121d8422e822d045e002c3d1800d013617e2006cdcd000d002e004800500ba08b2003c00500121e52002c01100120034002800b0fa6001c0858016800f00240058005001a1e0422e81eb00361e0c44680210ade001c3c2850f02421ad405540078012002c01081eb003e001c00c40218f3a0082000c31f000100860048011004a001c00581eb0fa6004c0104025801a00a400240219e3217e200fc005038e003200dc009001607ac22e800d000a18ac00d802711c623fc3e286b525ea0194033401b91620032005c00d00ea00160088009000a1f4c01080110012001422e87d30f0200b42a7801325a20024146879b001200440028781003e00b2002c009001a001405e845c800b0044004802b0f0200b42a78013004a0024016801b0f0615bc01580050f0213243168009005e277c261800d005a006c3c180050f02004c0208031001634948268abf0ef643d403c8036805f0034369883a805700344c98041020a006e00480110f0200b42a78013001a006c458802592c2134200dc009002200143c0802d0a9e1324009800d0a1a264c458802512c230bc020817b00d62a3c1bf803a800b00440048781005a153c009801b0f0a258400287830a1e1342002c011001200b401580050f02153c009800d009a07ac3d5401b8176003200cc01100120432002c011001200ac3c0802d0a9e004c006828d000a006c3c28961006600640174033801200443c0802d0a9e004c006899309a10066004804b203a0e8400c402f8f06143c605402d801200b407781eb0fa6004c3cc800706963c64008402d805a00bc0198045001a18dc030826f01a202b439288cd01962f6a019c00d0f3200bc016806d10763f840388bdb157e032a017c02d001a0104082402d801a22c401680450afa18dc030826f01a202b43938725119a2f6c0bf8f4c805b15f402081870a5231142d884c1119a029c136923a8057425c00640298f3a0142013c00d00b64e72007cb97002100360048011001a003c3e980218f26001c00bc7970bf20c8c000400f802e003a00eca7f0f01003e0048761001a1e4c0038cb70c0500360048011003a07ac0078781001a001c967400f8f3a002400e87d30bf2003c006c0730019007600b800d80120074014800d0ec2227c004878308ba07ac090800904621d3c22e81eb0fa6004419986cd0d9e009c3d587af066a0082013c011002a15542a9880500121e0c2b7848a8043002400880150f0603cc56988c0803b00240148027003a00343b0889f001207ac3e9874f046211743c0802100561e8c41c85750ae608a400880150a9e00b446080f31ecd00b600883350f5d00ae292805b1f063e542514021801200443c0854f099200843a740298f3a0072013c009003a00340f587d30ec2117444f89f50f461e7401385750ae6002400887810e9e08a446092cf002a004448580f2804f00244fa88390f45007e3e985f9064603d200ec00900221e0400687d30bf2003c19181eb1e861e62007c0090022117444f81e4801b00243a7800d001e002403c845d113e1d843cd8091010a034c00389ed030a0d8c554801f003a077200fc009023d00762c280611fc202d40838aff0145003e0048015002200343c084c90a9e17e43b0874f0462117444f806104de00743c1856f118e007c3c2802f055202e441d88690db20ef4007828305021fdc02487b1005a0ca4403401d80121e0400e801e804300241828780803f002426482310e9e16e4203401d8022002413780610f021d3c01782a91f8e128c08e400d8f3a0024006877b0f021d843a785b904621dc40048799000e00343b0874f0b7208c400e81b90f0900762be883b020e1574049400d80121d8422e879913da00243a7801d0f063adc3c2801f1f8e023413782a900a600f401f800c803f3f8404680b311990076004808d00a61d9c3c0874f004200743c2401580121fa2008c19d0013002400880150c2a007c0138029051e264c04d823b019a50d2014c0090f2e009c01481eb02ee004403e40298012026c0138009003e01e400a80fb0c4e01b409d402780121e5c014873f003e0044004822f004e264c04d80032689009e014822f003e00444c98027160a005400880890c46020c4d340278052004400f8993045e00240138098805300243cb873f001200a404d81eb003e00440018993268900a60048797005607ac00a8033013e015c5d68028806700ac0f58011003e264c39f80bb268900ae008801f132600540048027005600cc58287d7035500ce01480150022319416d80ea8057002400f807900d900a600a8011127a189c49a401f80121e5c00f8011001200a40ac809b03d605dc5d681528053007c00a803503d600a4511803300561cfc0088f37268a02840574033802a004402c80388053) (ReplayFast.packedGroup 3 0x3c0ea4017801a00243e8400f82aa0002006c00500120044005830f021a1e62005c0070022000400486630cee036c3a74001802200243c0800101de153c3cb800500120044009800b0fa608ec4784001800a0024003800b0002240c11d876108ba23fc58c400180021e5c008800700120004077800b0fa6003c2fc4001800a0024008800d0016005c557800101ad005e3cd8007001211743b0800b0fa61aec44f83b4801f0be43c0400d800a00240088007045a03bc3a786770462002c11d810e801700243b0800b001a003c00b890300121f442e080ef0012026c3bd8be8802f003c0058005011a033c04a80650145)) (q (ReplayFast.packedGroup 2 0x1c004800b002641b43c0400b81de000e002800900160044117810d00120d2c0038009002e001400187a308ba08bc6e74003800a002c0088009045e04343ce8009000a002c0088003045e0432001c001000600242fc8781001e001400480070022005422e822f0f062234045400f8012001c00b87810e9e) (q (ReplayFast.packedGroup 1 0x132401180030012001c00b80010f021d3c2c38a4703a90046008800f00121dea008c7970005003e00280012112000a002c00f000a08ea007c0170022) (ReplayFast.packedGroup 0 0x98001000a03c4006800f0012002c00889df0f02))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478987 : (runProg 6 (evenMask 217) (s2478987,get4 s2478987 0) p2478987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h84 h106 h112 h122 h125 h128 h181
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2478987 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1013,Z4154,Z1013,Z1013⟩,Z1751,(R Z2619 u179 179)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2770⟩,⟨⟨Z562,Z3991,Z562,Z562⟩,(R u84 Z1415 84),Z2214,Z2860⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,Z1563,(R u112 Z2411 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3469,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),Z1794,Z2655⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,Z1306,(R u71 Z2000 71),Z2793⟩,⟨⟨Z607,Z4009,Z607,Z607⟩,Z1482,Z2243,Z2908⟩,⟨⟨(R Z868 u20 20),Z4095,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1584,(R u112 Z2468 112),Z3158⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3690,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1130 7),Z1830,Z2685⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,Z1354,(R u112 Z2051 112),Z2815⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,(R (R Z2300 u61 61) u173 173),(R u57 Z2948 57)⟩,⟨⟨(R u84 Z926 84),Z4112,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1630,(R u57 Z2499 57),Z3221⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1193,Z1880,(R Z2749 u113 113)⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,Z1391,(R Z2138 u170 170),Z2840⟩,⟨⟨(R u71 Z717 71),Z4060,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1533,(R u112 Z2359 112),(R u57 Z3013 57)⟩,⟨⟨(R u84 Z984 84),Z4130,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1701,Z2579,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1043,Z4158,Z1043,Z1043⟩,Z1763,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1272,Z1958,Z2780⟩,⟨⟨Z572,Z3995,Z572,Z572⟩,(R u84 Z1419 84),(R Z2221 u123 123),(R Z2881 u184 184)⟩,⟨⟨Z786,Z4081,Z786,Z786⟩,Z1567,(R u112 Z2415 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),Z1800,Z2664⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),Z2005,Z2800⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,(R u112 Z2256 112),(R u57 Z2914 57)⟩,⟨⟨Z880,Z4099,Z880,Z880⟩,Z1591,(R u112 Z2476 112),Z3174⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3746,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),Z1837,(R u84 Z2689 84)⟩,⟨⟨Z495,Z3959,Z495,Z495⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),Z2820⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,(R Z2324 u105 105),(R u57 Z2952 57)⟩,⟨⟨(R u84 Z933 84),(R Z4117 u106 106),(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1637 u128 128),Z2541,(R Z3236 u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3902,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u84 Z1200 84),(R Z1902 u69 69),Z2756⟩,⟨⟨Z525,Z3977,Z525,Z525⟩,(R u84 Z1403 84),(R Z2142 u170 170),Z2845⟩,⟨⟨(R u71 Z726 71),Z4064,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,(R Z2380 u106 106),Z3058⟩,⟨⟨(R u84 Z990 84),Z4135,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1710,(R (R Z2588 u113 113) u122 122),Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1054 u69 69),Z4162,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3926,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1280,(R u7 Z1976 7),Z2784⟩,⟨⟨Z577,Z4001,Z577,Z577⟩,Z1428,Z2226,Z2889⟩,⟨⟨(R Z814 u145 145),Z4086,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1572,Z2421,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R Z1820 u164 164),(R u84 Z2677 84)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,Z1328,(R Z2035 u48 48),Z2804⟩,⟨⟨(R u6 Z641 6),Z4018,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1494,(R u112 Z2266 112),(R u57 Z2920 57)⟩,⟨⟨Z889,Z4103,Z889,Z889⟩,(R Z1613 u160 160),(R (R u112 Z2484 112) u128 128),(R (R Z3183 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3823,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z1847,(R u84 Z2693 84)⟩,⟨⟨Z503,Z3965,Z503,Z503⟩,Z1376,(R u57 Z2078 57),Z2829⟩,⟨⟨(R u7 Z691 7),Z4051,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1520,Z2336,(R u57 Z2956 57)⟩,⟨⟨Z942,(R Z4121 u106 106),Z942,Z942⟩,(R u65 Z1670 65),Z2557,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1213,(R u6 Z1924 6),Z2760⟩,⟨⟨Z534,Z3983,Z534,Z534⟩,Z1407,Z2175,Z2850⟩,⟨⟨Z735,Z4068,Z735,Z735⟩,Z1547,Z2395,(R Z3073 u188 188)⟩,⟨⟨(R u84 Z995 84),Z4139,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1731,(R Z2593 u122 122),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1063 6),Z4166,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2649⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u154 154),(R u71 Z1993 71),Z2788⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,(R (R Z1454 u61 61) u157 157),Z2233,Z2901⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4090,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1579,(R u112 Z2462 112),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R Z1825 u164 164),Z2681⟩,⟨⟨(R Z472 u106 106),Z3951,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1345 u155 155),Z2043,Z2808⟩,⟨⟨(R u70 Z661 70),Z4022,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,(R Z2273 u106 106),(R u57 Z2927 57)⟩,⟨⟨Z916,Z4108,Z916,Z916⟩,Z1619,(R u57 Z2490 57),Z3204⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,Z1851,Z2703⟩,⟨⟨Z510,Z3969,Z510,Z510⟩,Z1382,Z2128,Z2836⟩,⟨⟨(R u7 Z703 7),Z4056,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2348,(R u57 Z3003 57)⟩,⟨⟨(R u84 Z980 84),Z4126,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1693,(R Z2564 u178 178),Z3266⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3912,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2765⟩,⟨⟨(R Z553 u140 140),Z3987,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1411,(R Z2195 u171 171),Z2856⟩,⟨⟨(R u112 Z769 112),Z4073,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1553,Z2401,(R Z3077 u188 188)⟩,⟨⟨(R u84 Z1001 84),Z4150,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1745 u106 106),Z2607,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,Z1752,(R Z2620 u179 179)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3917 u106 106),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2771⟩,⟨⟨Z563,Z3992,Z563,Z563⟩,(R u84 Z1416 84),(R (R Z2217 u105 105) u123 123),Z2862⟩,⟨⟨(R u112 Z778 112),Z4078,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1564,(R u112 Z2412 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3470,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),Z1795,Z2658⟩,⟨⟨Z425,Z3935,Z425,Z425⟩,Z1312,(R u71 Z2002 71),Z2794⟩,⟨⟨Z610,Z4010,Z610,Z610⟩,Z1485,(R Z2245 u48 48),(R Z2909 u128 128)⟩,⟨⟨(R u84 Z873 84),Z4096,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1585,(R u112 Z2470 112),Z3169⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3696,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1139 71),Z1831,(R u84 Z2686 84)⟩,⟨⟨Z484,Z3956,Z484,Z484⟩,Z1365,(R u112 Z2054 112),Z2817⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,(R (R Z2301 u61 61) u173 173),(R u57 Z2949 57)⟩,⟨⟨(R u84 Z928 84),(R Z4113 u106 106),(R u84 Z928 84),(R u84 Z928 84)⟩,Z1634,(R u57 Z2503 57),(R (R Z3232 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3898,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u84 Z1194 84),Z1884,Z2753⟩,⟨⟨Z521,Z3974,Z521,Z521⟩,Z1394,(R Z2139 u170 170),Z2841⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2365,(R u57 Z3014 57)⟩,⟨⟨(R u84 Z985 84),Z4131,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1704,Z2580,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,Z4159,Z1045,Z1045⟩,Z1768,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3921,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1274,(R u7 Z1965 7),Z2781⟩,⟨⟨Z574,Z3996,Z574,Z574⟩,Z1420,(R (R Z2222 u105 105) u123 123),(R Z2883 u184 184)⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,(R u112 Z2416 112),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),Z1802,Z2674⟩,⟨⟨Z440,Z3942,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),Z2011,Z2801⟩,⟨⟨(R Z630 u69 69),Z4014,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1491,Z2257,(R u57 Z2916 57)⟩,⟨⟨(R u84 Z882 84),Z4100,(R u84 Z882 84),(R u84 Z882 84)⟩,(R Z1609 u160 160),(R u112 Z2479 112),(R (R Z3179 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3756,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z1839,Z2690⟩,⟨⟨Z496,Z3960,Z496,Z496⟩,(R Z1373 u123 123),(R u57 Z2072 57),Z2821⟩,⟨⟨(R u70 Z679 70),Z4048,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,Z2329,(R u57 Z2953 57)⟩,⟨⟨Z935,(R Z4118 u106 106),Z935,Z935⟩,(R Z1638 u128 128),Z2545,(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3903,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u84 Z1202 84),(R u6 Z1918 6),Z2757⟩,⟨⟨Z526,Z3978,Z526,Z526⟩,Z1404,(R Z2143 u170 170),Z2846⟩,⟨⟨(R u71 Z729 71),Z4065,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1541,Z2382,Z3069⟩,⟨⟨(R u84 Z992 84),Z4136,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1720,(R (R Z2589 u113 113) u122 122),(R Z3288 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1055 u69 69),Z4163,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1283,(R u7 Z1978 7),Z2785⟩,⟨⟨Z578,Z4002,Z578,Z578⟩,Z1434,Z2227,Z2891⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2425,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R Z1821 u164 164),Z2678⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,Z1330,Z2038,Z2805⟩,⟨⟨(R u6 Z644 6),Z4019,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1496,(R u112 Z2267 112),(R u57 Z2921 57)⟩,⟨⟨Z896,Z4104,Z896,Z896⟩,Z1614,(R (R u112 Z2485 112) u128 128),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3825,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),Z1848,Z2694⟩,⟨⟨Z504,Z3966,Z504,Z504⟩,Z1378,(R u57 Z2081 57),Z2833⟩,⟨⟨(R u7 Z694 7),(R Z4052 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1522,Z2337,(R u57 Z3000 57)⟩,⟨⟨Z950,(R Z4122 u106 106),Z950,Z950⟩,(R u65 Z1673 65),Z2560,Z3257⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3909,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2761⟩,⟨⟨Z540,Z3984,Z540,Z540⟩,Z1408,(R Z2191 u171 171),Z2853⟩,⟨⟨Z739,Z4070,Z739,Z739⟩,Z1549,Z2396,(R Z3074 u188 188)⟩,⟨⟨(R u84 Z998 84),Z4147,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1741 u106 106),Z2594,Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2650⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u154 154),(R u71 Z1994 71),Z2790⟩,⟨⟨Z596,Z4006,Z596,Z596⟩,(R u125 Z1458 125),Z2237,Z2904⟩,⟨⟨Z845,(R Z4091 u106 106),Z845,Z845⟩,Z1581,(R u112 Z2463 112),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),Z1826,(R u84 Z2682 84)⟩,⟨⟨(R Z473 u106 106),Z3952,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1346 u155 155),(R u112 Z2045 112),Z2811⟩,⟨⟨(R u70 Z664 70),Z4023,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1508,Z2276,(R u57 Z2928 57)⟩,⟨⟨(R Z919 u20 20),Z4109,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1621,(R u57 Z2493 57),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3887,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1184 u20 20),Z1860,Z2707⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1385,Z2130,Z2837⟩,⟨⟨(R u7 Z704 7),Z4057,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1528,(R Z2351 u48 48),(R u57 Z3010 57)⟩,⟨⟨(R u84 Z981 84),Z4127,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1695,(R Z2565 u178 178),Z3268⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3913,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2766⟩,⟨⟨Z554,Z3988,Z554,Z554⟩,(R u84 Z1412 84),(R Z2196 u171 171),Z2857⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,Z1555,(R Z2404 u48 48),(R Z3078 u188 188)⟩,⟨⟨(R u84 Z1002 84),Z4151,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1746,(R Z2615 u179 179),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1031,Z4156,Z1031,Z1031⟩,Z1754,Z2627⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3918 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,(R u70 Z1951 70),Z2776⟩,⟨⟨Z568,(R Z3993 u106 106),Z568,Z568⟩,Z1417,(R (R Z2219 u105 105) u123 123),Z2866⟩,⟨⟨(R u112 Z781 112),(R Z4079 u106 106),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1565,(R u112 Z2413 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1798,Z2659⟩,⟨⟨Z431,Z3936,Z431,Z431⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2003 71),Z2796⟩,⟨⟨Z613,Z4011,Z613,Z613⟩,Z1487,(R u112 Z2254 112),(R Z2910 u128 128)⟩,⟨⟨(R u84 Z875 84),Z4097,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1586,(R u112 Z2472 112),Z3172⟩⟩,⟨⟨⟨Z189,Z3725,Z189,Z189⟩,(R u71 Z1142 71),Z1832,Z2687⟩,⟨⟨Z490,(R Z3957 u106 106),Z490,Z490⟩,(R (R Z1370 u89 89) u123 123),Z2060,Z2818⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,(R u125 Z2305 125),(R u57 Z2950 57)⟩,⟨⟨(R u84 Z929 84),(R Z4114 u106 106),(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1635 u128 128),(R u57 Z2505 57),(R (R Z3233 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u84 Z1196 84),(R Z1900 u69 69),Z2754⟩,⟨⟨Z522,Z3975,Z522,Z522⟩,(R Z1400 u20 20),(R Z2140 u170 170),Z2843⟩,⟨⟨(R u71 Z721 71),Z4062,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1535,(R u112 Z2369 112),(R u57 Z3015 57)⟩,⟨⟨(R u84 Z986 84),Z4133,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1705,Z2583,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1051 u69 69),Z4160,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1275,(R u7 Z1967 7),Z2782⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,(R u84 Z1421 84),Z2223,(R Z2884 u184 184)⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1570,(R u112 Z2418 112),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z1804,Z2675⟩,⟨⟨Z448,Z3943,Z448,Z448⟩,(R Z1321 u122 122),Z2017,Z2802⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1492,Z2258,(R u57 Z2917 57)⟩,⟨⟨(R u84 Z884 84),Z4101,(R u84 Z884 84),(R u84 Z884 84)⟩,(R Z1610 u160 160),(R (R u112 Z2482 112) u128 128),(R (R Z3180 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3757,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1150 71),Z1841,(R u84 Z2691 84)⟩,⟨⟨Z500,Z3961,Z500,Z500⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),Z2823⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,Z1518,Z2334,(R u57 Z2954 57)⟩,⟨⟨Z937,(R Z4119 u106 106),Z937,Z937⟩,(R Z1639 u128 128),Z2553,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1204,(R u6 Z1920 6),Z2758⟩,⟨⟨Z527,Z3979,Z527,Z527⟩,Z1405,Z2170,Z2847⟩,⟨⟨(R u71 Z730 71),(R Z4066 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1543,Z2393,Z3070⟩,⟨⟨(R u84 Z993 84),Z4137,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1722,(R (R Z2591 u113 113) u122 122),(R Z3290 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1056 u69 69),Z4164,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,Z2647⟩,⟨⟨(R u1 Z379 1),Z3928,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1290 u154 154),(R u71 Z1988 71),Z2786⟩,⟨⟨Z579,Z4003,Z579,Z579⟩,(R (R Z1450 u61 61) u157 157),Z2231,Z2895⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2427,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R Z1823 u164 164),Z2679⟩,⟨⟨(R Z469 u106 106),Z3949,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1336,(R u112 Z2039 112),Z2806⟩,⟨⟨(R u6 Z647 6),Z4020,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1497,(R u112 Z2268 112),(R u57 Z2922 57)⟩,⟨⟨Z898,Z4106,Z898,Z898⟩,Z1615,(R (R u112 Z2486 112) u128 128),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),Z1849,Z2700⟩,⟨⟨Z506,Z3967,Z506,Z506⟩,Z1379,(R u57 Z2083 57),Z2834⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1523,Z2339,(R u57 Z3001 57)⟩,⟨⟨(R u84 Z978 84),Z4123,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u65 Z1679 65),(R Z2562 u178 178),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2762⟩,⟨⟨(R Z551 u140 140),Z3985,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u84 Z1409 84),(R Z2193 u171 171),Z2854⟩,⟨⟨(R Z761 u48 48),Z4071,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1550,Z2398,(R Z3075 u188 188)⟩,⟨⟨(R u84 Z999 84),Z4148,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1743 u106 106),Z2601,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3427,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),Z1786,Z2652⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u154 154),(R u71 Z1997 71),Z2791⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,(R Z1475 u89 89),Z2238,(R Z2906 u128 128)⟩,⟨⟨Z854,Z4092,Z854,Z854⟩,Z1582,(R u112 Z2465 112),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,(R u7 Z1127 7),Z1827,(R u84 Z2683 84)⟩,⟨⟨Z474,Z3953,Z474,Z474⟩,(R Z1347 u155 155),(R u112 Z2048 112),Z2812⟩,⟨⟨(R u70 Z667 70),Z4025,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2277,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨(R Z921 u20 20),Z4110,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1624,(R u57 Z2496 57),Z3211⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3888,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1186 u20 20),Z1869,(R u125 Z2728 125)⟩,⟨⟨Z513,Z3971,Z513,Z513⟩,Z1387,Z2132,Z2838⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,(R u112 Z2357 112),(R u57 Z3011 57)⟩,⟨⟨(R u84 Z982 84),Z4128,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1696,(R Z2566 u178 178),Z3269⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R u70 Z1946 70),Z2767⟩,⟨⟨Z559,Z3989,Z559,Z559⟩,Z1413,Z2201,Z2858⟩,⟨⟨(R u112 Z772 112),Z4075,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1561,(R u112 Z2409 112),Z3098⟩,⟨⟨(R u84 Z1003 84),Z4152,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1748,(R Z2616 u179 179),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,Z1760,Z2639⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1271,Z1952,Z2779⟩,⟨⟨Z569,(R Z3994 u106 106),Z569,Z569⟩,(R u84 Z1418 84),(R (R Z2220 u105 105) u123 123),(R Z2880 u184 184)⟩,⟨⟨(R u112 Z784 112),Z4080,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1566,(R u112 Z2414 112),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),Z1799,Z2661⟩,⟨⟨Z434,Z3937,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2004 71),Z2797⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,Z1488,(R u112 Z2255 112),(R Z2911 u128 128)⟩,⟨⟨Z878,Z4098,Z878,Z878⟩,Z1587,(R u112 Z2474 112),Z3173⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3729,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z1836,(R u84 Z2688 84)⟩,⟨⟨Z493,(R Z3958 u106 106),Z493,Z493⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2067 57),Z2819⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1514,(R u125 Z2318 125),(R u57 Z2951 57)⟩,⟨⟨(R u84 Z931 84),(R Z4116 u106 106),(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1636 u128 128),(R u57 Z2506 57),(R (R Z3234 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3900,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1198,(R Z1901 u69 69),Z2755⟩,⟨⟨Z524,Z3976,Z524,Z524⟩,Z1402,(R Z2141 u170 170),Z2844⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1537,(R u112 Z2371 112),Z3052⟩,⟨⟨(R u84 Z988 84),Z4134,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1707,Z2586,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1053 u69 69),Z4161,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3925,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1277,(R u7 Z1968 7),Z2783⟩,⟨⟨Z576,Z3998,Z576,Z576⟩,Z1424,Z2225,Z2888⟩,⟨⟨(R u1 Z808 1),Z4085,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,Z2419,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),Z1810,Z2676⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,Z1322,(R Z2033 u48 48),Z2803⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,Z1493,Z2259,(R u57 Z2918 57)⟩,⟨⟨(R u84 Z886 84),(R Z4102 u106 106),(R u84 Z886 84),(R u84 Z886 84)⟩,(R Z1612 u160 160),(R u112 Z2483 112),(R (R Z3181 u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3817,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),Z1846,(R u84 Z2692 84)⟩,⟨⟨Z501,Z3962,Z501,Z501⟩,Z1375,(R u57 Z2076 57),Z2824⟩,⟨⟨Z686,Z4050,Z686,Z686⟩,Z1519,Z2335,(R u57 Z2955 57)⟩,⟨⟨Z939,(R Z4120 u106 106),Z939,Z939⟩,Z1640,Z2554,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3907,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u84 Z1207 84),(R u6 Z1921 6),Z2759⟩,⟨⟨Z528,Z3980,Z528,Z528⟩,(R u84 Z1406 84),Z2171,Z2849⟩,⟨⟨(R u71 Z732 71),Z4067,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1544,Z2394,Z3072⟩,⟨⟨(R u84 Z994 84),Z4138,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1725,(R (R Z2592 u113 113) u122 122),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,Z4165,Z1057,Z1057⟩,Z1780,Z2648⟩,⟨⟨(R u1 Z382 1),Z3929,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1291 u154 154),(R u71 Z1991 71),Z2787⟩,⟨⟨Z580,Z4004,Z580,Z580⟩,(R (R Z1451 u61 61) u157 157),Z2232,Z2897⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,Z2434,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R Z1824 u164 164),(R u84 Z2680 84)⟩,⟨⟨(R Z471 u106 106),Z3950,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1344 u155 155),(R u112 Z2042 112),Z2807⟩,⟨⟨(R u6 Z653 6),(R Z4021 u106 106),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,Z2269,(R u57 Z2926 57)⟩,⟨⟨Z913,Z4107,Z913,Z913⟩,Z1616,(R (R u112 Z2487 112) u128 128),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,Z1850,Z2701⟩,⟨⟨Z507,Z3968,Z507,Z507⟩,Z1381,Z2121,Z2835⟩,⟨⟨(R u7 Z697 7),Z4054,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1525,Z2346,(R u57 Z3002 57)⟩,⟨⟨(R u84 Z979 84),Z4125,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R Z1687 u105 105) u113 113),(R Z2563 u178 178),Z3265⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3911,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2764⟩,⟨⟨(R Z552 u140 140),Z3986,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u84 Z1410 84),(R Z2194 u171 171),Z2855⟩,⟨⟨(R Z763 u48 48),Z4072,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1552,Z2399,(R Z3076 u188 188)⟩,⟨⟨(R u84 Z1000 84),Z4149,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1744 u106 106),Z2604,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),Z1789,Z2653⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3933,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1295 u154 154),(R u71 Z1999 71),Z2792⟩,⟨⟨(R Z602 u5 5),Z4008,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2239,(R Z2907 u128 128)⟩,⟨⟨Z863,Z4093,Z863,Z863⟩,Z1583,(R u112 Z2466 112),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3689,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1129 7),Z1828,Z2684⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,(R Z1348 u155 155),Z2049,Z2814⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,(R (R Z2297 u61 61) u173 173),(R u57 Z2947 57)⟩,⟨⟨(R u84 Z925 84),Z4111,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1627,(R u57 Z2497 57),Z3219⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3895,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1189 u20 20),Z1879,(R u125 Z2735 125)⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,Z1388,Z2135,Z2839⟩,⟨⟨(R u71 Z714 71),Z4059,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1532,(R u112 Z2358 112),(R u57 Z3012 57)⟩,⟨⟨(R u84 Z983 84),Z4129,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1698,(R Z2567 u178 178),Z3271⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2768⟩,⟨⟨Z560,Z3990,Z560,Z560⟩,Z1414,Z2205,Z2859⟩,⟨⟨(R u112 Z775 112),Z4076,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1562,(R u112 Z2410 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z1004,Z4153,Z1004,Z1004⟩,Z1749,(R Z2618 u179 179),Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478987 ok2478987)
