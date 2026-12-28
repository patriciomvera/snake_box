import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1543300 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033573472) (lf 155653) (lf 155653)) (lf 12819243183) (lf 14430134467) (lf 139105000063164)) (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 136902151184567) (lf 139103322218653) (lf 3490073)) (node (node (lf 828750302635278472) (lf 138554572243056) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015911309487) (lf 1892455) (lf 3539297)) (node (lf 12013838499) (lf 127008023109831) (lf 1135039063399366828) (lf 15301640197))) (node (node (node (lf 303109) (lf 102264782405656) (lf 303109) (lf 303109)) (lf 132504104607917) (lf 1540279456911376406) (lf 1148555359906676926)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (lf 105016045559963) (lf 123710025195727) (lf 3391797)) (node (lf 6241361941) (lf 35738222010417) (lf 1908841) (lf 3539313)) (node (lf 30239321546787) (lf 1044945627757707400) (lf 13577380161131920359472) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1396146674501730326) (lf 53332287234073) (lf 70926621089889)) (node (node (lf 30238650343447) (lf 139651399532616) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3408193)) (node (lf 4228112407) (lf 869299194305052832) (lf 57731139051561) (lf 3408255)) (node (lf 127005875364007) (lf 1062970472298815684) (lf 137454121795762) (lf 15033491552))) (node (node (node (lf 1417373) (lf 15033172020) (lf 1417373) (lf 1417373)) (lf 31339772813337) (lf 1126021967331868826) (lf 3178761)) (node (node (lf 18143619768329) (lf 125359358771296) (lf 18143619768329) (lf 18143619768329)) (lf 35738356211759) (lf 15504023779) (lf 3359063)) (node (lf 53330676293661) (lf 13758963909) (lf 132506789388457) (lf 11275378728)) (node (lf 8560118005452542083208) (lf 62127843418185) (lf 2039992) (lf 11275477032)))) (node (node (node (node (lf 1335429) (lf 15436226662) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 14832787653) (lf 2089087)) (node (node (lf 270353) (lf 109963645616186) (lf 270353) (lf 270353)) (lf 136902151184553) (lf 1826911) (lf 3408159)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 140200551833775) (lf 1612345848116068390) (lf 3408231)) (node (lf 29139809902627) (lf 8486466157489772093574) (lf 140203907735759) (lf 16107044869))) (node (node (node (lf 1351813) (lf 119856968712216) (lf 1351813) (lf 1351813)) (lf 12282388643) (lf 122060220809414) (lf 70927023841345)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 1126004373065261234) (lf 140202833862871) (lf 3408183)) (node (lf 12684861595) (lf 96718788228421268288241696) (lf 57731273498665) (lf 3375481)) (node (lf 56628540153895) (lf 745551) (lf 132507192074417) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 125355600674856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101717107957911) (lf 6376104027) (lf 3162371)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021037) (lf 53332555800657) (lf 3522881)) (node (lf 12819112095) (lf 565315) (lf 66527500509225) (lf 3539327)) (node (lf 1384489) (lf 6376005711) (lf 1024101) (lf 15436144742))) (node (node (node (lf 253969) (lf 16643981364) (lf 253969) (lf 253969)) (lf 66524816023607) (lf 68725987057693) (lf 3244301)) (node (node (lf 84628054252196339615170568) (lf 138553498501216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823350956063) (lf 15504007331) (lf 3490135)) (node (lf 123705863954585) (lf 1630279) (lf 136905372803273) (lf 12214902838)) (node (lf 483363) (lf 123709085573321) (lf 16980599003) (lf 12215001142)))) (node (node (node (node (lf 1597575) (lf 16644186232) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 14765670548) (lf 1720445434923302974)) (node (node (lf 1319057) (lf 125356808634426) (lf 1319057) (lf 1319057)) (lf 1116998273120780456) (lf 69825498701911) (lf 3178789)) (node (lf 120409073901723) (lf 9371810785588751548574) (lf 131407277777095) (lf 3539303)) (node (lf 88255274414894044026257412) (lf 99135754527527676485877828) (lf 1080995317645164718) (lf 16912449541))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 837769598262853778) (lf 999917328870719638) (lf 70927023743073)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 1126004372998078618) (lf 122610245099727) (lf 3522871)) (node (lf 14832378013) (lf 106115691421873) (lf 66527500755017) (lf 3473785)) (node (lf 88859811120685952352403462) (lf 630853) (lf 1085498367650955440) (lf 12886007872))) (node (node (node (lf 630801) (lf 138549740404776) (lf 630801) (lf 630801)) (lf 855785096552530086) (lf 122610379350227) (lf 3227907)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 864795044787617948) (lf 106390194929471083827036192) (lf 3162439)) (node (lf 14966579355) (lf 14161600707) (lf 128108608659625) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 14966989007) (lf 2039929) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 105565330604086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524816023605) (lf 16980353243) (lf 3211535)) (node (node (lf 101715094462613) (lf 136354743648356) (lf 101715094462613) (lf 101715094462613)) (lf 69823216705567) (lf 128108474425541) (lf 3440987)) (node (lf 123708011454621) (lf 56630687883331) (lf 9150666052579047833768) (lf 12885991488)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 16846119099) (lf 12886089792)))) (node (node (node (node (lf 873787397950718084) (lf 17046839422) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 1761367) (lf 140204511707358)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 52232909938719) (lf 3424553)) (node (lf 981886983952629915) (lf 1581121) (lf 1071984270166999206) (lf 3441009)) (node (lf 774711505958748292) (lf 128106595147973) (lf 1657395039200673872) (lf 1105937))) (node (node (node (lf 1237127) (lf 11274715176) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 66526426882121) (lf 70926889590881)) (node (node (lf 702645114753925252) (lf 126457259802696) (lf 702645114753925252) (lf 702645114753925252)) (lf 35738222026781) (lf 140202699612319) (lf 3506491)) (node (lf 8117414157133615939732) (lf 106115557171361) (lf 62129454227529) (lf 3391869)) (node (lf 127005875314855) (lf 15906513101) (lf 2056371) (lf 14362402902))) (node (node (node (lf 1679505) (lf 12885426228) (lf 1679505) (lf 1679505)) (lf 855784546461073558) (lf 999920078253867162) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 131956025983066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356244535) (lf 1013431976714698912) (lf 3457353)) (node (lf 1318945) (lf 55530236715075) (lf 136904835915977) (lf 1187973)) (node (lf 128105521160357) (lf 16040845519) (lf 8120901689) (lf 17046757502))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 66524816023593) (lf 15101305037) (lf 3227927)) (node (node (lf 101715094446217) (lf 136354877866086) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117051) (lf 1062977070778040484) (lf 3440993)) (node (lf 8265006124671624773776) (lf 127007486189767) (lf 139104396091565) (lf 14362386518)) (node (lf 1062952877965025444) (lf 1794259) (lf 139105067180253) (lf 14362484822))))) (node (node (node (node (node (lf 286725) (lf 15301640209) (lf 286725) (lf 286725)) (lf 16040468655) (lf 14430134419) (lf 139104999932092)) (node (node (lf 1695919) (lf 138550679928886) (lf 1695919) (lf 1695919)) (lf 101717107875993) (lf 16980353229) (lf 3522841)) (node (node (lf 828750302635262088) (lf 139654083887216) (lf 828750302635262088) (lf 828750302635262088)) (lf 140200551866551) (lf 196819561537606) (lf 3391845)) (node (lf 12013854883) (lf 7896134315035445444742) (lf 1080994217999302828) (lf 15301910628))) (node (node (node (lf 565253) (lf 105563317338136) (lf 565253) (lf 565253)) (lf 7084346957107568115856) (lf 12617996333166656798742) (lf 70927023841401)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 103916399648923) (lf 140202833862875) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 35737953509409) (lf 62129454243941) (lf 3277173)) (node (lf 56627600613411) (lf 1044949476249747592) (lf 13577380161131920359472) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11437260579666835849238) (lf 66526963769369) (lf 70926621089857)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 35738221977629) (lf 9371954918370892693662) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 869299194036617376) (lf 66528037642313) (lf 3441023)) (node (lf 6715398561535624495238) (lf 1695823) (lf 1024121) (lf 15301640199))) (node (node (node (lf 1679517) (lf 15301640244) (lf 1679517) (lf 1679517)) (lf 66524279136309) (lf 1810525) (lf 3227913)) (node (node (lf 48930482233367) (lf 126458870415456) (lf 48930482233367) (lf 48930482233367)) (lf 35738356211743) (lf 15369789635) (lf 3408215)) (node (lf 53330676293657) (lf 15369576645) (lf 136904835899593) (lf 425989)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 16712007864) (lf 426001)))) (node (node (node (node (lf 1597573) (lf 16107044881) (lf 1597573) (lf 1597573)) (lf 1071961176731410598) (lf 14161584277) (lf 210015311880286)) (node (node (lf 401425) (lf 117660227125306) (lf 401425) (lf 401425)) (lf 136902151184537) (lf 53332690034775) (lf 3440927)) (node (lf 50031738740763) (lf 140200551833759) (lf 196819494158374) (lf 3424615)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 140203907735727) (lf 16107217008))) (node (node (node (lf 1613957) (lf 123155503644696) (lf 1613957) (lf 1613957)) (lf 12282388627) (lf 122060220809366) (lf 70927023808625)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3424567)) (node (lf 14832345243) (lf 96718788228421268019740704) (lf 66528037642343) (lf 3408249)) (node (lf 56628003266595) (lf 745539) (lf 132507057856721) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 126455112319016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015777091735) (lf 6241869851) (lf 3187075)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021021) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 14966595743) (lf 581699) (lf 132506789404901) (lf 57349)) (node (lf 57727112241161) (lf 647239) (lf 1024053) (lf 16107044871))) (node (node (node (lf 385041) (lf 16912449588) (lf 385041) (lf 385041)) (lf 31339772715033) (lf 15101305051) (lf 3260685)) (node (node (lf 84628054252200188107210760) (lf 139653010145376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638576148511) (lf 1035953273856082082) (lf 3539287)) (node (lf 123708011454623) (lf 47833655337027) (lf 136905372803241) (lf 12482723845)) (node (lf 1417261) (lf 123709085556937) (lf 16980598971) (lf 12482723857)))) (node (node (node (node (lf 1335443) (lf 16912449553) (lf 1335443) (lf 1335443)) (lf 62126769446959) (lf 14094467220) (lf 1720445434923302974)) (node (node (lf 1450129) (lf 126456320278586) (lf 1450129) (lf 1450129)) (lf 1116998273120780440) (lf 53332690001951) (lf 3227943)) (node (lf 120409073868947) (lf 9371810785588751483038) (lf 131407277777063) (lf 3285391)) (node (lf 125905424130211) (lf 99135754527523827993837576) (lf 1144046262788145326) (lf 16912523388))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (lf 4094074917) (lf 53332287348809) (lf 70927023743041)) (node (node (lf 10268876947) (lf 119860189937736) (lf 10268876947) (lf 10268876947)) (lf 1548349) (lf 140202699612375) (lf 3359035)) (node (lf 12684861589) (lf 106115691389105) (lf 66527500754985) (lf 3506553)) (node (lf 100616656707747) (lf 761933) (lf 1085497268139327664) (lf 13422362631))) (node (node (node (lf 9887797121271134814212) (lf 139649252048936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 855785096552530070) (lf 138003676373211) (lf 3252619)) (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 1135012671898730668) (lf 106390194929469984315408416) (lf 3227975)) (node (lf 12819095703) (lf 15235342531) (lf 136905372803303) (lf 139269)) (node (lf 89464347826477860678582280) (lf 16040730831) (lf 8658034777) (lf 16912449543))) (node (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 31339638497305) (lf 14832853149) (lf 3244303)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 69823216672799) (lf 130307766132933) (lf 3490139)) (node (lf 123708011454617) (lf 56630687948871) (lf 139104396091621) (lf 13422362629)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 1144052860663316666) (lf 13422362641)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 1540282755513507910) (lf 140204511707326)) (node (node (lf 1234000593027235859) (lf 139650460008506) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 4228358203) (lf 69825364451359) (lf 3457321)) (node (lf 1286173) (lf 35738356260897) (lf 1044962122311188646) (lf 3457393)) (node (lf 1026915284316102788) (lf 128107132035269) (lf 1657395039200673840) (lf 1187975))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 34638307581975) (lf 48934106505241) (lf 70926889525345)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 140202699579599) (lf 3522875)) (node (lf 2214846487) (lf 106115288670369) (lf 62129454227497) (lf 3416479)) (node (lf 100617059360931) (lf 14832738501) (lf 1859795) (lf 14630469639))) (node (node (node (lf 1286277) (lf 13422362676) (lf 1286277) (lf 1286277)) (lf 1515577) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 136354072559706) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356244527) (lf 123709958095008) (lf 3490121)) (node (lf 35736342749209) (lf 11953940561512599404548) (lf 136904835915945) (lf 10200743941)) (node (lf 6789194545579406164104) (lf 1712209) (lf 13872528070709319761976) (lf 10200743953))) (node (node (node (lf 1433735) (lf 125356540198966) (lf 1433735) (lf 1433735)) (lf 66524816023577) (lf 16980386013) (lf 3375385)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117047) (lf 1044961022799544484) (lf 3473761)) (node (lf 1335331) (lf 127008023060679) (lf 139104127590605) (lf 14630821978)) (node (lf 3288719399) (lf 1728707) (lf 139105067049149) (lf 14630469649))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302008932) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 14698569923) (lf 1139548160517701820)) (node (node (lf 927837191354318982) (lf 139650191573046) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297257) (lf 16980353181) (lf 3391773)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 196819561537574) (lf 3424613)) (node (lf 1017911383462019235) (lf 8486430125394151096454) (lf 1135039063399170220) (lf 15435874309))) (node (node (node (lf 1122437) (lf 109961363914776) (lf 1122437) (lf 1122437)) (lf 8855301943827497287824) (lf 1540282755446259734) (lf 70927023841393)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 105015911276699) (lf 123710025195679) (lf 3473717)) (node (lf 10805813403) (lf 96716463925156082222497824) (lf 66527500755045) (lf 3342709)) (node (lf 30239724216359) (lf 1044949476249731208) (lf 132507192107241) (lf 425991))) (node (node (node (lf 110512261243017) (lf 119858042454056) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973036613654) (lf 66526426767385) (lf 70926620958785)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 68723839311925) (lf 9371950412022486253726) (lf 3473729)) (node (lf 10805829787) (lf 869298094524989600) (lf 66528037642281) (lf 3473791)) (node (lf 8486285992611741450374) (lf 663631) (lf 991333) (lf 15301927012))) (node (node (node (lf 1679533) (lf 15435874356) (lf 1679533) (lf 1679533)) (lf 35737953558569) (lf 68725987057755) (lf 3178765)) (node (node (lf 48929945346057) (lf 131956428636256) (lf 48929945346057) (lf 48929945346057)) (lf 69823350956087) (lf 15369789603) (lf 3424599)) (node (lf 87045020344130017658339344) (lf 15369609413) (lf 136904835899561) (lf 1089588)) (node (lf 483373) (lf 62128917192777) (lf 16712007864) (lf 1187892)))) (node (node (node (node (lf 1204359) (lf 16107315312) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 14832672917) (lf 210015311880254)) (node (node (lf 663569) (lf 119859250413626) (lf 663569) (lf 663569)) (lf 136901614182553) (lf 69825498701915) (lf 3522847)) (node (lf 50031738707987) (lf 7084410014100092207262) (lf 128108608643271) (lf 3457383)) (node (lf 55528357437477) (lf 1646665) (lf 140203773452495) (lf 16643981317))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 12550824099) (lf 118211594469526) (lf 70927023808609)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 1126004373065261210) (lf 140202833862863) (lf 3473719)) (node (lf 10805813397) (lf 96718788228420168508112928) (lf 62129454243913) (lf 3424633)) (node (lf 56628540137507) (lf 1679437) (lf 1085498367919587504) (lf 12483354682))) (node (node (node (lf 237585) (lf 131952670539816) (lf 237585) (lf 237585)) (lf 101717107859607) (lf 6376087579) (lf 3195139)) (node (node (lf 84023517546408279781031942) (lf 136353804124246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 10671579287) (lf 13356277955) (lf 136904835916005) (lf 1105925)) (node (lf 89464347826477860678582308) (lf 6375989319) (lf 827445) (lf 16107233392))) (node (node (node (lf 647185) (lf 17046683700) (lf 647185) (lf 647185)) (lf 35737953542185) (lf 139103322218715) (lf 3326221)) (node (node (lf 84628054252200188107194376) (lf 126459138850916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823216705591) (lf 1876069) (lf 3359067)) (node (lf 106113677893785) (lf 47834058006599) (lf 136904835670185) (lf 12483338298)) (node (lf 11879686309) (lf 132505178579145) (lf 17114816731) (lf 12483436602)))) (node (node (node (node (lf 1597587) (lf 16912621692) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 120960373522580) (lf 210015244501054)) (node (node (lf 1712273) (lf 131953878499386) (lf 1712273) (lf 1712273)) (lf 1116994424628641944) (lf 69825498701903) (lf 3375401)) (node (lf 837756402579759250) (lf 9371810785588483047582) (lf 128108608413863) (lf 3375473)) (node (lf 125905692565667) (lf 99135754527527676485877768) (lf 1974385) (lf 17046683653))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 3557072917) (lf 66526963769431) (lf 70927023611969)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 35738222026805) (lf 122610245099679) (lf 3391803)) (node (lf 14832345237) (lf 106115691389089) (lf 57731273269289) (lf 3187075)) (node (lf 127004935774371) (lf 14027432133) (lf 2056419) (lf 13422878792))) (node (node (node (lf 1286289) (lf 12214255668) (lf 1286289) (lf 1286289)) (lf 828762948696850582) (lf 122610379350171) (lf 3416479)) (node (node (lf 118209782145171) (lf 125358956118106) (lf 118209782145171) (lf 118209782145171)) (lf 1135012671898730652) (lf 123710025212065) (lf 3375433)) (node (lf 14966579351) (lf 1017928977795809475) (lf 132506789404873) (lf 1187845)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 8121032793) (lf 16912539772))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 66524279119913) (lf 139103053766861) (lf 3260687)) (node (node (lf 101715094462601) (lf 139653278580836) (lf 101715094462601) (lf 101715094462601)) (lf 106115691405487) (lf 128108474179749) (lf 3539291)) (node (lf 7084274890716363292816) (lf 98531217821735768159698950) (lf 132507057823949) (lf 13422862408)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 2072701) (lf 13422960712)))) (node (node (node (node (lf 73733) (lf 10200973336) (lf 73733) (lf 73733)) (lf 106114751783081) (lf 12617996333166656798742) (lf 140204511576254)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 1414164371881811994) (lf 69825364418639) (lf 3506473)) (node (lf 4093911069) (lf 35738356162593) (lf 1071984270166769830) (lf 3482023)) (node (lf 1368103) (lf 936859236700815496) (lf 1657386792259289136) (lf 10200743943))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 1396149973103861798) (lf 66526426882073) (lf 70926889525313)) (node (node (lf 30238247673875) (lf 136352864600136) (lf 30238247673875) (lf 30238247673875)) (lf 33539064504349) (lf 140202699579551) (lf 3350935)) (node (lf 4228128799) (lf 7121298999747529801888) (lf 66527500738633) (lf 3359103)) (node (lf 127005338427555) (lf 15906480325) (lf 1859763) (lf 14630838362))) (node (node (node (lf 1417349) (lf 14362001460) (lf 1417349) (lf 1417349)) (lf 35737953558581) (lf 1126021967399051418) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 138553095848026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738356244511) (lf 123709957996704) (lf 3539273)) (node (lf 53328528793625) (lf 13490495683) (lf 136905372803301) (lf 10201636888)) (node (lf 8560118009301034123428) (lf 62128917192783) (lf 2040040) (lf 10201735192))) (node (node (node (lf 1695879) (lf 126456051843126) (lf 1695879) (lf 1695879)) (lf 66524279021593) (lf 15101304989) (lf 3424537)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117039) (lf 1062975421309026468) (lf 3490145)) (node (lf 303139) (lf 118211393151171) (lf 139104127590573) (lf 15033171973)) (node (lf 4228243495) (lf 1728659) (lf 139104127525053) (lf 14630920282))))) (node (node (node (node (node (lf 1204357) (lf 15435874321) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 14698569875) (lf 139104060407996)) (node (node (lf 139273) (lf 105565599039546) (lf 139273) (lf 139273)) (lf 136901614297241) (lf 9298167940976811278492) (lf 3522845)) (node (node (lf 50029859676187) (lf 139654620758136) (lf 50029859676187) (lf 50029859676187)) (lf 140200551866527) (lf 1612345848116068390) (lf 3359079)) (node (lf 1351717) (lf 8486466154191170060422) (lf 140203907735783) (lf 15436128358))) (node (node (node (lf 1220741) (lf 117657945423896) (lf 1220741) (lf 1220741)) (lf 12550856883) (lf 122609976533143) (lf 70927023841377)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 855787295844221082) (lf 123710025162959) (lf 3359031)) (node (lf 10537361557) (lf 96718788228421268288241712) (lf 57731273498697) (lf 3252619)) (node (lf 56628003282983) (lf 745549) (lf 132507192074449) (lf 1105972))) (node (node (node (lf 6198790635083801870468) (lf 123156577386536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 105015777091763) (lf 1794139) (lf 70926084087873)) (node (node (lf 47830836371475) (lf 125358687682646) (lf 47830836371475) (lf 47830836371475)) (lf 139101174472891) (lf 1843297) (lf 3506497)) (node (lf 10805829783) (lf 4765294659) (lf 62129453998121) (lf 3506559)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 991285) (lf 15435874311))) (node (node (node (lf 918828892453732484) (lf 16107044916) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953558553) (lf 53332555816989) (lf 3195149)) (node (node (lf 48932092846103) (lf 136354475212896) (lf 48932092846103) (lf 48932092846103)) (lf 69823350956079) (lf 15504007363) (lf 3473751)) (node (lf 87046200935750735069642768) (lf 8412634141899923931268) (lf 128108474212521) (lf 12214255621)) (node (lf 483375) (lf 101553310987325458780586000) (lf 17114833147) (lf 12214255633)))) (node (node (node (node (lf 1335431) (lf 16643981329) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 14765670596) (lf 1720445434923302974)) (node (node (lf 1187977) (lf 123157785346106) (lf 1187977) (lf 1187977)) (lf 864792845495894168) (lf 53332690034719) (lf 3277089)) (node (lf 120409073885339) (lf 9371810785588751548590) (lf 128108608643239) (lf 3506535)) (node (lf 55528894308389) (lf 48933703852041) (lf 140203773452463) (lf 16644087928))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 12550824083) (lf 122060220711062) (lf 70927023808577)) (node (node (lf 29139004465171) (lf 139650862661696) (lf 29139004465171) (lf 29139004465171)) (lf 1126003273486450842) (lf 140202833862815) (lf 3506487)) (node (lf 12684894365) (lf 106115691421881) (lf 62129454243881) (lf 3449251)) (node (lf 56628540203047) (lf 663629) (lf 1085498367919390896) (lf 12885426183))) (node (node (node (lf 368657) (lf 136350717116456) (lf 368657) (lf 368657)) (lf 105015642841239) (lf 1558297154291458074) (lf 3219847)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3342661)) (node (lf 12819095707) (lf 15235326147) (lf 128108608659657) (lf 1089543)) (node (lf 89464347790445215167578120) (lf 14027448519) (lf 1675407239156629556) (lf 16643981319))) (node (node (node (lf 385055) (lf 102266795671606) (lf 385055) (lf 385055)) (lf 35737953542169) (lf 14832853197) (lf 3162383)) (node (node (lf 88520954929301) (lf 131956697071716) (lf 88520954929301) (lf 88520954929301)) (lf 69823216705583) (lf 1603338648727093284) (lf 3391835)) (node (lf 123705863938201) (lf 56630687899719) (lf 8855486620552901755048) (lf 12885426181)) (node (lf 12685025453) (lf 132506252353737) (lf 17114816699) (lf 12885426193)))) (node (node (node (node (lf 1597603) (lf 17046683665) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 14765555860) (lf 140204578824415)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 1116998273120665752) (lf 69825364451415) (lf 3408169)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 1071984270166999238) (lf 3408241)) (node (lf 125905692598437) (lf 99135754527527676485861384) (lf 62129454063665) (lf 17046741118))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 11363464596172608667668) (lf 53332287348761) (lf 70926889590897)) (node (node (lf 10537345173) (lf 125357748158536) (lf 10537345173) (lf 10537345173)) (lf 35738222026797) (lf 140202699612367) (lf 3440955)) (node (lf 14832607389) (lf 106115691323553) (lf 66528037642341) (lf 3219847)) (node (lf 127005338443943) (lf 14832771277) (lf 2056403) (lf 14362001415))) (node (node (node (lf 1417361) (lf 12482723892) (lf 1417361) (lf 1417361)) (lf 855785096552431766) (lf 1126021967399051474) (lf 3449251)) (node (node (lf 118209782210711) (lf 126458467762266) (lf 118209782210711) (lf 118209782210711)) (lf 1564735) (lf 123709958095056) (lf 3424585)) (node (lf 14966841503) (lf 1613893) (lf 132506789404841) (lf 1089553)) (node (lf 101716168335525) (lf 16040714439) (lf 8121032761) (lf 17046683655))) (node (node (node (lf 1695889) (lf 119858981978166) (lf 1695889) (lf 1695889)) (lf 35737953443865) (lf 139103053766813) (lf 3424531)) (node (node (lf 101715631349909) (lf 131956831289446) (lf 101715631349909) (lf 101715631349909)) (lf 106115691405471) (lf 1062977070778040516) (lf 3375457)) (node (lf 8264866511433774596240) (lf 118210990497987) (lf 139104396091597) (lf 14362001413)) (node (lf 15906349229) (lf 1761491) (lf 1711438235534327868) (lf 14362001425)))) (node (node (node (node (lf 172037) (lf 100065759117336) (lf 172037) (lf 172037)) (lf 106114751766697) (lf 1540282755513507862) (lf 140203706269886)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 105016045559987) (lf 123710025195735) (lf 3522857)) (node (lf 6241394717) (lf 70922862583841) (lf 1071983720075411622) (lf 3506545)) (node (lf 25841275035683) (lf 8560226109437932765320) (lf 1657395039200477232) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 1396149973103861782) (lf 66526963769417) (lf 70926889394241)) (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860085) (lf 8265145767599913156766) (lf 3375425)) (node (lf 4228112411) (lf 869299194305118384) (lf 66527500738601) (lf 3383707)) (node (lf 127005875298467) (lf 15906611405) (lf 1728691) (lf 15033171975))) (node (node (node (lf 1679493) (lf 14630469684) (lf 1679493) (lf 1679493)) (lf 31339772813353) (lf 1126020867820241050) (lf 3383707)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 123709823778976) (lf 3178833)) (node (lf 53330676293663) (lf 15369543875) (lf 132506789388489) (lf 11274616837)) (node (lf 8560081976655523119240) (lf 53331750395977) (lf 16712007864) (lf 11274616849))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 106115288719513) (lf 139103322218701) (lf 3473689)) (node (node (lf 828746454143238280) (lf 136355548954736) (lf 828746454143238280) (lf 828746454143238280)) (lf 140200686117023) (lf 1062977070777794724) (lf 3514795)) (node (lf 11208532131) (lf 127008023044291) (lf 1135039063399366860) (lf 15033475168)) (node (lf 11879702695) (lf 14698602707) (lf 139105000063196) (lf 15033171985))))))
set_option maxRecDepth 524288 in
private def p1543300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c05d828705160a343b3876f0ebe1a843bb85dd0a42158c2a6852b0ee61e1434a836f0d3d1a861fb85dd085a14842a6852b06d21e1434a869f8352197c38385068a57008400e85210a551a6e248869785ca183a33fc957083519e639786e48cab1cfc370452b933a07420eac21b03a90f2629589d4800300044aa41b18792182a000c31b0001007e1f284d080071c1c39f86d4800300040d880c501861d9c00189d102c61df40ac87630046008400f801d0bc217744b782850a421dcc3af867903aa1a5c34e86550cb61a8436d8237072e0b141ed879108f6137a33cc21b0f1215744a940038ece274400e801f01da19fc32c86d90d361d9c01180210bc217744b782850a421dcc3af894b072607440ea820f06de000a329c4910c15142e089846086f70ffc4dc41b183620c6e12d85e083631ddc00080bb03621dbc4b18767063608ec0118021003a0fdc4b7842d0bc217743b98369051214843af895f03a10c6e4b18767134a25ea0d8c777000202ec010801f003a0fdc4a2842d09120f541bd86590cfe1a9407681630efa25dc3ca81b10636253a1bdc5dd0a420fdc21683690046007436c8393139106c61b485dd0e9a26bc0d841cf869a0e120d8c5dd0a42008c00e896f12b5039e0d489b28003272c00040e382260ac2000c00103621e32066c65d0d3d00063bb80e7017600043b7876312c61d9c066823b132a1a5432f87070bba17343c083f70a9a10b43c283690a15033607389b712f500063bb80e701c602ec3a980010e96073c3b389490efa0dec3ca899305ae050417382df019a1dac33c82270ca609643398071078625c43aa874d003607040df891886f70dec4b84993932618cc3c485dd0aa625c24c9c5e1050a1d7c4b885dd0042007429085530f12086c19589ab03a91a66397869892e325243be80df0e9a006c4b783f7128a10b42538385002a0d34209840f08fa02e24a4c4411391246648c8084839f1ddc05d87550e9a252416b823b05b20b943b587950bde0dec30e861b0f0a12a425e84bb0efa0214220858b0ee61e244a883690bba073c2b6875e9293039c07180bb12e21e544a4899292e3039c05d85dd12e218cc3c48999136125c607380bb12e226ca0e7c021003a260c10d81cf127a141a4d5c9ab0d31275e1b184f68af315dc2bc49d586de140a4e9c36f083527464b1876e939f06e428c49a3844e0c0c4d149cd8922183a4e5c43d08761e344e4c96f0ee5271e25d89c58b1a18620d8c1b10eed270e49086f692eb186c4ba861c9383081404246578cae1be24dfc157128926f61b48502932b008400e85dd0bc21484144899492df17742b1896e937717c422f49b9893e10aa4dbc9a503621e324d2c5e10bba0a243b1875f03521e142a6895286f70fdc4bb842d0efa0dec4d247038e761c0a2bcc57900cd25ee010801d0bc21774144852112f61d7a4d3c9250d291a0637f868092b7183c3b9895b0e8d264e4d3878d004200744bb85dd0efa148422087730ad215b43c4875f0c8e074410d869b13260caa4dac5690bb926ce4cb860c93631d344a283f70bba122421683d5132e183c4d7c6290c6618d43c887890efa15a42a9847b070a0d3420749a986c613ea4cbc7430cae1aac11e46bf8d4e1cfc35f4971928a1774244899712e126962208772929317744a48773088226924a4c19d129226a24d6c6570e5926ae39786c29333154c2b589990f0925c634a897093531e142b6899983521d7a0d8c443088a1df43b983f7133211ec20783630361269e22189a592ee1df24d1c5ef05552686172823c933f16dc2154971933a25c43af499d8a42008400e81a903aa1e1410d85530f11266e27183fb06be0d524ccc5c30f21265e32f873d0c1d26560e8875e93271964362499186ca019a4c7c6590d3526362be80669317156c14485de9313120c2ff49878bda118239cc73b0e7124ee49d873c92332464255842a930b15342f149838a42177222dc5e908b52606246860e92ff12a4215497d8e0e14124bdc1d10d2a197c353823c92f312242154977895225124aac9550f1925d625e858b010925ce166806692e315944b7c7810b9a1d8a4b6c9210da925ae32f873d0c1925a61af840e92cf0d8c23d840e92431cfc39e46938cbe24820d8c5c50f01000e3a980030e9601c40d886730e4e1a4a4b2c2810bbd1ace32f86b292c70a042f0496186c60e924afc39312b21a724aec54d0bb9256e1c989598cb61b6a4abc6e50e5e1d0a369c7270da525562e3876292a717343c0495187ee10b24a7c2370ec5252e011801d129525362a985dc92970e4c1e3839692930dec2ac851b0b7610b24a3c73f0e0d25161fb842a92830f5c4a04943836a156c28d49418412021249fc1cd127b1c1c49dc73f0d2924e61838305010924de27285c0926b162430c4933819603240d64931847a24be282892d8d5a06be38e870c835b06b40d7891d923a0012495c0c5047d24a60d4823c8ce313f427b85650331199e23a80668c9f19c4029864f0ccd19263248004924f001402986490e6a1992492c73f0d4d248e32f836f12431c1c281491f85da183248ec0710c9a1cdc338491b8ce201c248cc4010806006248bc0d1085924560dc851a922721942958866922309c4438490f921e231421f88b0921f10d421c88b4921b242c438827110a9242e131826910b1) (q (ReplayFast.packedGroup 6 0x2e2111c09304450896049822482eb02440ba4047806e011a024c037009105de0488176928300f44a040d98072036206dc03901b5070e01d81c281bb00e406e419b8052066a0bcc09102f1071e01d81c6838b00ec0e2436780560d9a0ccc029033128be0488a2e94e7058c137832894e316b41e985b292d725ac38a4a618bd62982537c261125529b60ce83690a3529ae14489f88d471cbc351466f8cde01c2534c4a90c391c761ca8397068e0d6a38dc71b0e3a1bea533c71d0e361662532c0c504c209044f0842294c70da4214464d8c9a0012530c2c70c01297e39e859a94bb067412045e58ada1792517c145024a05da500c56b0bbd27e62b285de8e731664383ca010e0d1cd651785048b031ce438b457f8afe01942c040a9815227e2368c7350da1296e0dc82508a7714ec4e84a59923e183452bc2df10e129560df825894a7018c030858294370fe44e549bf818a286c528431182a626fa187c31100fe0c3a501ca03123d2946062843b08411c36386860c949f1214241806688ff11fc2408066949b018c03282d094970f94296859892eb0ee41f842cd92ea1e9c16649f784ca0b6411e49f5835227da4bac5cd059a1f1449cc55d0bb90b3652589f50bce25d452589f512720b324e0c03b1381292e2f384bb12690b3616685e713ea0fdc4a98a49804e00ac2094a41829e1182166c5e713ea0b342c4858b1492021425e861d02a62512198c55d09fd0b362ee89f50bce186c30c84bb097a0b342548569066229041848085149300e401e895094830c3410085af0bfa2904515c3f708210cc62d583f1076e17fa166c5e705fa0b341678331010a1d442bc80670bfe0edc2d749f5945627d2523c7d1010929160a98430948704a422f466f8e6a19ba520c027026615e251fc0270056105251ec30304b128ee507841a9473089c2e047058e5e1c12385c70b08e227fa33ec72f0cf91c363868744946f15742f146d78e5e1b5a358c6cb0d6128d60538114941f06bc37346c594661b124e4ca0f0e811c2e38589f4932b024c04882d7132a27241a14995812602444ca49ef886627ba517c9e90c1527ce35886cb0e921832385c70b13fd25862b189608e171c2c4fe4961812a023c4b0470b945e1ff402a8095012228ac2ee84dd1002178438589dd8bce1862385c80d0ac61fd41f285650fc21534404852110322464246860b0e861d14397871d0e161c6c4f985a10fd2086c4ee4a338e3a1c6a518c52d13a927ce290856513e528be51389fb102201d403b895d0b2128b637b841a945715cc04a8093145315742d94a278ae6025404985b30aba27f2512c36914470fdc2144a2185be183250fc36f0cff19fc3054a1d818a099c4ed82e51437278411f46738ce601c250cc54b09ed285e1b78a1588361b9c386c71d0e1a140a509c48d0c15284637486ff0e8e182a32bc1630c8a133432b85da941f1cec377895a8dfb1bfc37e4a0d8b820a942304a0b82c6276c26686f78caa1bda504c1a9048101564ff805500ee01cc238847b097d281e1f28a058c16280e2cc873d8e7a280639f87148cf71724402405580aa19ec4ffc81513b3172c3f2497d81a20a1c080467b80ee01cc238847b0981168e32083e5087e132a02ac055101a12a440083f70912118c4fd88110bc217742d189f48cb7196c37e465f843619660d4897d0cbe1c542cd45a38a42096c2a685630aca20243fa87e107ca1f942d187f105020a2c3f487dd0352110401f897d0cbe19ec34a86d503a20e5411a836901d202ec21645a387ca191c10d85a30e2a1c6c32f86590df6132c22087dd050e1fa40d4897c80ab0254049805513b127f640889fb8b8e1f921b5c0d112a1015602a8059095212cc2438573100a0dac2ee855d13e927e639685c093ef141c38686590d5a08f24fac973100927662d987e513b215742e6880493e71f844f8c1a90a0927be1f284ca93db18cc17289970d2d27ae3a186ab8e5e1aaa4f4c74313cf1cbc38549e585da185232dc99d0cb61c7a4f1c0570eb206040cc49e18dd21bfc357472d8026005427546578cae1cb24efc21b03a5277614087f093b7031420f49d98b8e20424e8c21b0b351a6e31a869a939711c422b49c985021fa24dcc5b5037e147a3f6c5eb0bd21fb43fe898185be26024dbc5e70c0126c62f385fe8d931d24194865d8cba1b224d7c5830bfd26ae2f7861a934b0f942cc499d8c8e26661f285a2932b0b5c1768341058e1fb21b5c5c510210d661ac836b0725264e062897b85b208fa4bbc46306ae1052353c6a70e7e19ea4b9c5cd0fc91cde2f484568c9b1cdc326497182c60cb2327c64f00e10e46001839092df1664349c6930e29257e15a83288ccb1c3406286590d5a0902325c66500a51926325864892b707940f4844f021204341d583a7124d0b5616f861085a70b5403082d292ab254c4a585771311254e3018601090a15e24a7c0a501b1252e1678972927b24f44a4c47f0af617fa49ec98d0bfe180424089729233203431888188f2b138427d477d859e180a3b5c273007e03b23aac5e70bd2241c24688da8ccf11dc33347538c7618c448285e7120d1d2e17d86e58bce1872370c5bb08251b6e2c385168db306cc12a46a58e3a1b62350c1bf04a91a7e1b18416863707cc03340018f1a0c6c3c687630b9a1e0400085e08a5724f428240018002) (ReplayFast.packedGroup 6 0x105c26f84db07a20ed42ee839b07e52c5616f8aa2962728ac209847907330e641a6836696230fe42358410961f27543ba4b0d8902180a585c4db09be0f441f94b0993ce2752583c3db09b92c0e01780330f86063c0e8498d8af6263202ac05516050246013802b08f6105a02ac091012a015426f4b0588f628aa581c091012a1372580c3db09bd09d613a826d11552a8e15a8aa295ff11ac57ec3f9158d14fe13b853e868f11041a34ad984522b6257dc27702c60caa57cc1a30a092b562a78ad48dc3158c1b186e109f52bde32e870095eb0d8c579c3f7081d2bc6270857082cf0fe4238841080e301c40b34aef842e166a1eec08d07b92bb621186550da92bae16f8a97856a2a5a347c68f08ad2ba62038ae784561702572c54b09c215cc27c4add88ce2b72571c2df15c30ad45394adf88660f944f7811f09a10f861f0859895bb0424227468f82a2117a038c0710d1d2b6e0e0851e95b306ec1284ad7824e027c05c4a89853a1a343604347807e0e541a383968a9300d40178a890f6514fe16f8ad68a67148429f85330a92218c4328ad510b52b5e15d816306511f963f2800d0022003c3894ad589c2275a569c3f708252b4600786ec959f003c3934acd8d1a0a72565c55d12c92b261b184fe958f0d8c20749278312249a55cc3ff1551125629a8508836312540d849798bd211c42ff860307f22ae439b46678bd2180c300857d0ccd1aa63548741047e183c05d8978868b05641a24ac5915e0b6444241b18362132a561c5630bb92b0615a815f06512afe008800d00752af601f8396957713842a584f895730b3c4a583bd08be2ae420a4a3f956a0a7250dc5e908e2180c2ff83f9143628fc099845f1573027c3e24a3f83ee0fe42388a3f0bd210541de8a4300cd2ade0f98198956b1a243a44ab38a9a1e52558c8a50a9a229a1a3c34706e92abe40387c70c9d2ab60b180ea95570fdc554c0d108552a9e0d381a312392a9627d84f703ea0662551c21b064d2a860a584c0953f0344129477b84361dea547ca9f07ca2a3c43f4a9f913a0a044394a958a9a157454a83e511ed2a76378895a95370d5c0c38794953319743a44a97843609b41934a958a9a158c45c4a9385da08fa548c3d707052a3e14088a885e3152c43242ef85e20bbc3274a8d8aa6177a545c2870bc10436086892695130f941ca4a878ab21772542c08d01121342541c94b0c011ff63fe8011001a003c3654a8184361d6253fc6b1047929f614585e08d171a2c4ad4a7b845207120b2c1650ca21a3a13cc85f09162172138ca7b04f209c441c4a7b907e09d442c4a7994f229ec4698497118929ee2468491118529e647588d10916237a3aac75511cd295e209834d08590f8e3e0835308590f761f183dd0c9d1fb60a881168fb3052c0bb47d5840e06123e8c1bd0a3d1f3603c807d097d1f0601e803908591ef63de87c08f930b7c17688708f7b183c3de8a568f8b054408a47c1910e1a5c43747bd85da183a3dcc3e5007e0e523dac07d00f2130a3d8c15501b51eb64f082408f470d841ce479b8f461e6a047c15501b9012e047804a8f571eac41d826710351eae13b8265103d1e8e3d188c5087a20aa09ac413026a103a3d3c0d504a51e8e21a8443104d1e7e39784350e9d1e6e47388cd086e20ca3ccc81d050e21523c9c2d904ca0c9a3bdc16304ee0cb23acc2d904ca06a411e86bf8d7e0c9a3abc6350fd9142e2f8850a8ea3189c32940198f1600623a7c7790f351d363b887988e7f1da43a6473b8f261cfa397c77f0e751c9e3c7872e8e4b1e5c39347238eea1c92389c7650e451bfe3ae87128de71e1c37f46ef8f061bca376c7610ddd1ba63b686ec8d971dec37440858eb2021235ec7590d951aee3ab86bc806f009401b402d8e9e00b200dc01b0d75012e012804a808f00940234049804a012200ec0870039010e0438042803b00bc00e4043805e010a042c751010900460088084801f003c042400d801a021200cc7cd00311e6e3dc80188f331ec400c474d8f56006239fc7d500311cee3e080188e5f1f4400c47278fb20062392c7b500311c8e3d380188e271e7c00c46ff8f920062379c7c500311bbe3d180188ddb1eb400c46e98f7a0062365c79b00311af63cc801880f701ec00c407980f2006201ec03d003100ee01d8018806f00dc00c402d805a006235dc74d003101f603e8018807300e400c40538d7a014a038c71300e119463898650800b1c9c00246638e4e198a04dc72f0135048e39d81228d6b1cec377468d8e761ad2345c73f0dd9050e36581428cd71b2c33546898d961aea341c6cb0d051a1e37f86f28d0b1bfc37445cf8e46173a33bc7250b9d050e34681428ceb1a240a1466d8d16050a091c685024519ae3438122813719dc04d40718cea01c2029c66d00a519a633480528ca319ac02940058ca20012499c031126506b601981ac8153029c054450b880e142a525c63b149529de2f5860294ab08a452a4165811205920b3c08902cd0646010819086eb00d41ba435b80460d6a1f3c08d07cd250e2f38934808313a44a1401d803a0102021c01d008529d62b185e292eb02544ba41cf807a073a3a9c6410ea5253e01c894e871700f41c54383807a0e0a1c3c03d070d0e2601e8388870b00f41c2404b806e012a1f8c09507e10fd604a83f487e702541f940b9804e))) (q (ReplayFast.packedGroup 6 0x9c5a6405f805600a4498878f03b6017c3c585730661017e498878f0eca177c0058007001224c43c7808f0de6009414282810dda1dc4297805e8ecb24c43c7800b000e002401285210aca1bb43b282810ee2017e10d805f0b351d9649885e10f1d1d861b78503141e108202fc009000e002c498878f0e2609b4047805f05ae009438a87211242197455186e9060618343cb475d840a0712047c02b00522aca02fc02b0052017c5ae84fa80bf002c00380090de6023c2ca89310f1e009459d805f0a4215942b186ed0eea1d740e2825104b20a1c37f803f0ec202040aa80d7028e0fcc26e87790efe10dc1b783e5063b0c742814761800e1d823aec771000e1dd42908025167601fc3ae825104b20a1c3b0c76101b51d76004800700161c4c136821b004a06742f082870dfe00fc29581d2866f1c1c2d0408f804a24c44b1878e80bb0b5c306405b8b6a009459d80090c3618745a5858b02aa071412c4025804a1d92013c4ad169d009602e87710ed2009c012800b0012001c12e876d0eba0cdc3bf808f0f2e18d41728b37047e02ec07e815916821d2432e805b12be29243744b418ed21d843bc805d0ee2023c3cb83370d361dfa59bc7610ef20cdc3bf808f0f2e01743b887690d561d0c34d4a498016002400385eb16890aae10d899880b71da419b876d0eba01743b8825d00b6009c012823f017603f40ac817902920514155408f8ec20cdc3b6875d00ba016c0138025000e29242db8b3701fa037404781530c390aae02e87710ed2097459d800b0012001c194895f05660aaa2abc5570a312cfe28685c085570aac3744927858a18a4193449d8316249a1b6c49d06da106a4afc25d05b2257a3f6c55b0bc51db6003800900162d140058009000e1db402e8771066e1dfc3b4825d1676016c0058009000e10dc0628b3f0d96122c50e841f0f2e1bac2f386b1047e0b5c16c861d0dd21fb41584b398bc217742b2828e866f001c004800b01222d1202ec00b0012001c5b1873b01220cdc003800900162d8c39d82c70bd624c43c7860308c61c4c02e87970ed200ac013877f14fa1bfc20983f70ef210dc24885eb1676002c004800704c2031459f86cb083e1b8c37586b1047e1ad459c46a781d21a9c12042f383520dbc53240c185e6030411f4b3f8056009c23883f908292ce622782d7020a0aaa19bc00b0012001c19b8b5a8f072d5c3934337800e00240058b630e7601743cb87690e2602443bf8b4704c20cdc3b6c74f0ec30fdc52443378eda0bb42488b3880bb01740ed42638d6209020edc00700160024042cb450e25017602e85e70c362cfc003805d1682023c3b4808504c61e3c004800b0e2609843ae878316ca1d844c5825b004a00a417e81c7066e076a042c76900ba2cfc003800b001202145adc9310e4d02165a087790bce122430d82d705fa0bfc04284ad0efe2ce45a3ca7d0eb92ce621b8b389683179c5a34b3f80ba002c004800716c6277439d4b0f866a136a3cac5cb0e251e1e065841e80bb01743b2439f924a090202ec76900160024003805d073e2d6c17f800b0012001c30e8489095e12f40aa814b0efe1de43c186ff086e276c37386eb035e1ac406280250016002400380290e260984120819d0f0e1d844c5828903c21bcc290856d161d1e1e004800700161c4c015802903521e1c5a08795167d1e0e0138025051603ea1cfc5b7149101763b4839f0b1e01745af878316bb16ec5244931801600240038b568f07002c00380090de62cec015800b0012001c01485c109f61c4c29085c70f1e29ac37681a916ca141438886b107ee29f41208779018a1bfa02ec58b00ba00ac02f80290b6a179c2c284fd16ba1e0a1cfc76900ba00ac02f8029010a16241ec83d707a616345af839f0b6a179c5b0439f8016002400380190de60e7c4988712873f00ac012800b0012001c290852d073d24c6005800700121bcc30e800b0012001c16b89310ec229ac5ad493183522d944984b6781221dfa131c2630ec92d9612f876496c7172c3b24b618b0a13f25afc7830b9a1d925aec00b0012001c2f385c90e752b0616e8ac0823b0cac08e832696b7171c3934b5596aa1c9a33fc49d0cfd2d66251861c9667122c5994b578b8e1c4a5aac5c30e750e7e1cf872296a7055c0a882ac96a312b44a14b4f895e021259bcb35166e05e25a6c6191697162c2c4808496930a342f04b478c3612f425d82fd01091e4e10d8792968b172c39d40ff820603fc0a38178968717343894a678996299c37d4b418a9a2cfe2e68782967b0be430e4b3b8b7e292259cc0c5047e1abc34289da95ef2bdc1944b378292187259ac14b02f12cce32389ee863b000c1ca4243835203141b78535007e294437386eb131e1a0c35881d301d60c741214b3186a20f3c1c5437386e20dcc48e431b8c0217fc27c813706352cbe16482cb149e019c1de85fe965b286c23886030bfe0b2416583bd00cd2cae2e5890896530aec54042e3847e07f4171866e962f11ec2ff860303ee2c5c03383b909ae137c19c8b27829605d258bc12f02662c5a592c801001e00343974b238e0e166a0fec23f03fa09024c8c411082604dc4c84045808a0e82590c00f002200e258fc42d07aa073a58ec445087623322d5c5ab09bd28661b28a189637023404383970fe52c6604e80b88cff0db433f4b1788f6) (q (ReplayFast.packedGroup 6 0x14fa385c3fb14ad1af63c28aae8caf09ec32b45758aea286233dc63515c50f8e2dd83e28bbf13a43e843c980aa003c00680110de50c8e02a800f001a00443a6405b8146016a163c84f037223e204ac0551381024e007878a80ef066427e4059850e29d202ac973100a01543fa89fb00b101d61638a7680e70d8c20a405992c2204202ac05513fd015e17281a912f101564b98805144e024c3f88057071a0154400807300ee203402c8819012a16dc03a88110bbe20240e7852d13b220542f4875709821d0c4f389d508521fe203ac09500b2206402a8801101a0f9404987f1087e150c4ff80551002191c03a807300ee17a43ab87fd0e861d143a3848d135a28cc37e85db0b420c8c2684095812a0f244ff4611845a17022efc97312ba20121c8c54307210f2638585fe812b02544fe439187920dbc1c8409592e6201404a80568127015c4b9880513fa024c04ac4f30bb9024e4fe8973100a02540498a2900ae016440c89fd0e160d5c4b9880500aa200403a807300ee203448c83e513b220544ca85ff0bd229ac53e87fd0fc21f742468547088218444b68abc80b327f42ee805712e6201438584f3136227fa02bc0570e162d6a02bc96f071a106402b88090cf625cc402870b09f6103c33d807707fa0fec1c186bd02fe146a02bc50112de25cc4028055100219ec03a805700ee016427b8b67101a16142c883e50a5a27544f387190b321904323891910221fc42f3870b0bbe186c197860292df27ec408852116ca1fe44b988050aba20342a6880912de20641b78055100210cc33d807500ae01dc02c89e309fa16142c889dd091228524f1c055100210cc4b988050a9a20241b785210aba20342b2896f103201dc03a807313c619ec4ea870f0d0a106c24587fd0bda0fe42e0496f86de015440083e50c6225ba5b5c227060609425b4c01301712d9e4b988050ae627fa5b2c70b15e52d8e2a389a496c30b944bc4b5f8306070a5aec2630e212d6e57987f896af179c30149a78482269c0e84b4f94fa02e25a6c01501712d2e2a0816304360f9432d84d0968f099429489a18352141438886b1134125ae4b5853a968318d424686969677125c4e94b37850e178a498c213126129ee1298a7b04ad2cc617d861c965f151c0eac03f04ee0752596c2e5125524562a8891496430fe422b435386a60e121c5c353071519ee33d89fc962f10e450b4751835e1d143a849af8226117a33dc70b0b76177433d84f1081d19ee38585b500ae016458b867b135e205258bc5dd0e1616ec02c8569081e2afe1a78366956714b44f74aa38b9a1f92541c5c70fc9067e2e587e4820708440cf81d28203040c080809d01b9299e2b58a4f850a177a524c9f110dd1d7612a875d04a528de116822f0e7d27be21d8a16826f0efc09b8066939b0b2430049c98bd6180c2ff82cb0af1264617f861c8fd3163c17e861a89df1fa4007800d00221cfa011c4e309ca1cfa010c023004213ba4c6c3f908bd1bfe3ee800f0022003437f497984ba08f24afc3a516620e824aac1330171254e30e87b104b1252e41c886510aa219c42c885710c21d6610d86470eb124f649488c8926308643274007800e2cb23e6c007165d1f060038b208f6b001c4c6431b800e0c6a3cbc00713211e3e0038b168ccf001c333478b800e2afa3c1c00712f101ee003807a8eff001c3da4079800e01e201cc007007101f6003807c8077001c01d4779800e1f0201ec00700790f8e00383e28eeb001c527447f800e11fa3b8c00712a515e600385788edb001c4aa4769800e24f23b2c007129519c6003867080cf001c033474b826e04ac1564421877a0d9a0c6c74b000e063435e898d084216e42df84110e0304cc3014421800e063435e8a4f0afa1d2a198c3e514cd06363c1876508f61cbc241842100321af43b6874d031a191c198874e831b001c0c64331800e1d94242807908f61af4241876d02f21d34397807d08420fd423886cb08c600642dc8039007a00dc24587690e460cc41d1856d0dda086c07e86ff02c610dc13b84cd0e02197419682b30c011db600385b915051da6003876508e21b2c23d872f0916118c21080190b7a00ec01e843307ca27bc37c86fb0cf228cc4e986f30a3614842cc47658b7217fa3a5cb430ddd10862dc84210bfd184e09481148843001c35e85b912a6001c03e84710d961af4527846308421cbc2dc89550e9a16fc03c8039007a00b435d801b05921ba43098725098218d424682df08621d3c4e489cc8c27001c23886bd149e0b241188713084216fc3e080070f9a1b9412385c70b9a1c9c51b86ee884316e41e6c47b0bfd0cc6206839c85d304b41a04177826205da0edca33133906362df87c081230ba4309408f88420f3420f405f834e141202dc14d01b500ae24b860a8053030c24c841e804f08540c681cc804b125c20f400b892e183a004c48b083d001e5af800b0012001c3c1805f004a002c0048007004e0064014802b0502016a015c00b0012001c0138019011e00a402f802b00b71dc43238b668057002c00480070032009459d80910efe18c43cb85e70e960bec30d8251040e0f642c840298016002400380270032009402f873b0c7a258c3a64027811e009402f802b00160024003802915960cc42ae87710ae613ec2ef873b0b6a0a1431f86290efe1e5c02d83090616) (ReplayFast.packedGroup 6 0x66c5f384e509ea2ffa5f3cbe703352fd648489010c6622b20cdc1b3029e003c04a819b09ea2fda31bc8bf11f6233c4808835040a220a179c8f7109a22ec43f883105e6232a311c6230c6d081606289e283b3172c434419b9802081403f83f9002607645fb8bf50ada10442f0819b00c22d3c05c8287061d300e10d88a497eb01fc00983f918062fd25fbc3f900262fd422ec5b517ed07660d9807f002e004c1b3806300ca04544c685b508ba300c0cd81d90bc114fe54c853e980b17142e38862980717a45db4c018bda01fc1fc801317e92ffe116820503092ff61828307001d2fee3128bc497f327a44f84beb8b96204222ecbeb029f055c0a7845988b216dc22e4beb812a2fac5fbc5b903092fae0098095022a117c2df818497d30c2c184800e83672fa40d9836301020fe40098beb17eb26344dc841097d717a45ea4be38bd22f624dcc127022906ce0408be901062fd418989b909ea0d945f581b297c315745e741b38102020c18b84e506262f6c4b181b2979f2f3c2e58bdd90ca2174430886d10ce216c4fe8bee97b715745eccbb917b9243e48788bd119a10cc4734bb98b962ee24dcc08117d2020c5fa831706260fe400b801305ae0d9c03183b5022a263422c85e9091212c425083d913722f6c5ec8be30bc12f7e484873511f52f6e2908bdf17b6183c5f0874313ce17145f24bf587f217b425b845697e71734477439187ca0e425f8c70714952fbe432885d1462216a5f6c1830b812b8e571884697d717a43b28604836708a40d9818497d317c411683f9126e2f9e2f8898d054218145eac13717a92f9646388ed13aa22da5f1c3330b5d2f6e5f18bdb12092f8e311862d11d12f8647885c9120909c613885da97bf241c2e1890897bb24142e3886a97b7189c4734bd9826e2f3e45f8bcf12012f5e2e488ee97ab23cc2e6886a97a72424467849111d12f4648188cb092223925e7c909119e23a447d89fd14612f3647b836f11752f2e47a8bc98b9a21b25e3cbc71206189c4724bc78c4a18ec4754bc5920618a44544bc3919a12444734bc1843e07e25dfc4e90b812ede09b8bb6977b13a43084bbb8c7a18ec4514bb98b8621a231cc6391202241432088e8976f24142e288f2976b06b411e4bb38b921bba36dc5b50aa61b6a586c55f13ad1da6586876886a716ec270842d08560f541a94725801e1c925d8c3b50776137a521c47107f2199c2ff8a430f692e5e27081b5172d25864b0832a975f13842a88518821b04240864bad845608a40c64bab89c2153c5004ba9906a24043dc88e8974f17343774ba58bce2e8e2c5861a97430c241858010973f104c09a80b8973b12b44ee4b9b8bce17022abc5870aad2e661bf803c922b138448a4b978aa2146a5cac6fd09a12e4e26f84a707e52e461f984de971f1d9430346378c6e240a392c00d00221c925c6c8af0c86240a5c5c98f0d4a074c1ca820d07b616c25c4c011001a003c3a743dd85720f72517c0670e970d9420745f9830606040ef41f18bf207c41a0833f02620a2c15682a9145e0514117846d022d07c61df85f903e21d2c03343bd94562bcc09983bd00cd2e1e23d8b56970b179c5344a4f8ada293a593c4df164e135a5c1c7b509e604cc20b4b7f8c8e2dfa5c0c19309f52dfe10d8afa95231464548851a96fb172c42e4b7b88f626c25bcc58f0c3506ce0df81b30ae12dde1fb85c710b92dd616582c900cd2dce30185ff05961ed25b8c3a70c9d2dbe1648774826f17242e5886280ab015409b49c980aa2722003c055000d1f3602a87cc8f6b01543da431b80aa0c6a3cbc0550f2d1e3e02a878e8ccf01543334a1b80aa286a3c1c0550f05003e02a800e801b0154006401180aa00423bac0550ee911fe02a847e8ee301543b8457980aa15e23b6c0550ed91da602a87688ecb01543b2404780aa011a024c0550091250602a894080cf0154033451d80aa024c0068011001e00f428e4b6d80aa11cc237806696cf122c4e94b6584f610f42ed4acf80aa004456749b987aa0f644dc4a4780aa12dc25c8a4696b7122430e4b2d8c361fc412c4b1780aa1dd42c24ae390f206a44714ad185ca08fa386c52d0e192abe26d84dd076e0fca553c055095217bc5348619060e2504214842f0806036253bc05500222b423fac05504aa146c3fa851894af04ac404463994ae18dc31c88e494af239c31d88fe9453027406c4a2780aa11e423e8066943310cc4e942198432166a507c8870c5e225a500c05506c62b1c27b84fb026a0efc0fa806693ff0a242f049fd8e1e1a14219849113a512560d4849493f70a2450049e386de10ec5188a0f0845276606a82588fab064c3ea4713845e08b438940db80fe020c1c1801501b527062c78620901305344044995825a05d24bdc30b06121f924b9c2ff05fa1f92069c0d300f10916176824492df0fcc26b496d85be21624b0c15f07b924661408250903309744bd48158b9a2242408c85910ae0aec4a5480d88c2115c09581149013028c08a480580aa18743fa86188f83015400687c0900308242c847f980aa003c008800d0e751fd60a989408fe3081c04947e181ae10aa049c0550125090e21d82428fbb099c59646578886195a329c6310ca51e9e11587a68fa301540938066848709941214373806a0dca3c5c033154d0e4621c83908eaf14c458b453f8c6a)))) (q (q (ReplayFast.packedGroup 6 0x944033803b15b20892252c3f908220d942b1855d15ae303c22c84a5132a137a25ac5c1045208ac3ca873a896312d42588a29070a10b2607c3f301020f446074c5589e21702629c287164d2026404842a840b053c2f68a1b040a15342ac83670776311240ac81510ad08161028bd498a323b4627c5cd10c931161fc8be6840b053c06e85ed0aba158c6228a7d0c3a12242598963040a18da626c8891126313444a420581ba17b430e84b3091229f42b185650aba2d644b18bf7040a22ec47288cb10ce10cc17942058b96216c42e881d040a215204fc3f9013d31160a785ed07f213c42e085650aba03745ac8c4b189e21ac6228758989f1e542e58332844b08940fc4c4d91162084102886e98972264624c5cb10ad2fde2e5886497772eec5fb47598eb222b25acc5ed16b1053e610814e988f06a449789f6986327dc61886ac93ef06a44fb4c45845208ac39d4c35857e30d442b4bad953228820a7c14f17b12c765d685c089b32f144f484d8941b27c44f4891e84a309440788258887b283458e843d1161095e04987c104ad310e1ea83849883127c6074c3f932a136a051c0a300712b16562889a97872f0c4834795845208ac3ca4c3d8fe2095a61dc8e313aa22d261cc8bb106221fc5e68a50986f17b406e861c986b0b144434c338b861fe2618c1af092924f64458875113e0b6449e41bb8b7e06ec12c42e982660ba2542ca850ffd0a5607e82949807300c4244c2f813a00e2616c21d067d2f9e22b898d17ce104204fc5ed08ae263420884b9013d30ae4788c298b9a21a2613c88705ca21ba5a3cb4709dd309622b8be708bd2fd646788fb13a622fa5f3c151013d28364138439104907060e0825890232264176888287370e6c26b44d99132247c441414588b213640a28c0e870f224416f88a4853f0d9c1dd8456848f226416f88ac81f70b6445240dd81ba0d7c5f340dd81f60eec1238c1f01ba17c45f384f109ea15941fc8b6d10220a7c50683f90a9a11c42358563070e2f3c5edc3f914462f6c2164a0d81f62f9c1fc8bf516d90e1e2f88387070a12c4506429f860a0be4112829e983f15742b4836697eb13d427880dd0be2080414fc29f0b812f6e25887c09023055c520415382a61f0214fc29f03f10496436886710ca216c092885c8667204443540dd97ce0d7c06e430f861e0ccc472863311450cce318863511510c3e47589030c8e22ba127c62f0c5622a206ecbdb01f6114c2288be709e211ac1b1847101ba091c2a68be102ae12c42e08385085a093c4a78a7d061d091e61080fa81bb03ec5b68471081a11cc5f3836308d62f6c229845109ea13c42598bd90aca178402580dd065e0ccc0fc40dd8b82091c0ab8b3501b912862508bf497b72f9c07d846b08e2307c5ed8c210a9a06cc1b183f905ae2f842148369184622fc47d89010e1a2422611ca730b96219c432870d10b50c5e0408316984311c45ec4bdb81f611c45ed8be6983f03ec2398be707f213c42f68a41146a170260ecbef10cd306e45f88cf11f628c44804c198412186251aca3508c1305e19a84dc982306bc4f84c0791ce23fc32388aa8eb30ad43ac42bf857e0aec42c4bfb802a005c1184be781f62ece2388bd48c4f189c47486351159189e314862711452c8e2388bb6862f020c18b49b9801a1fe40078bb28eb322644748883115a23ec480875910a103762e080dd014a26e206ec0dd137303f414742a18b96219a07dc2a101f617c427883f9131a0a942e049af843618f4591419b8be2101c4d740fb81f6053e2f485fe81f703ec0a782a1033626e41af83f906c60d945ec855d0a9a258c18b808300f60fcc1c28c0f17ce130c5e385e097cf28ac04e842c978b220c47d89f110a12b9e4848a738b9621b2524c893149220f2311c6231212241431589009013202422c49b98bda0fe44c680fb05f617b415084f1033617040538230927b21d449e88428eff238c43c89f1108d03ee0a782a109e2066c07d830f06262f9c3bf85e90c0a117c0948ae702291dfe0a780fb0626066c5f38201054213d41af836500f6104405a82d303f2019a250cbc517f618f4457412586de1c3207dc14f054213c40cd82d70bda0d7c1fc898d020a027c25084b70946290c2e080a7022a01ec3a6873b006e00e4374872f024a0c3415d863f048e0a744bd80fb0d1a1bfc3608a72894317b422b4315913e22744538a3111510c0615a829c85eb020c18642a183360fe40a78c170be2263408982a1054a181422b830105ea0be418a84a1180e1dfa18ac4b118210c061fc8c170be2066c4c6811308ae0a8430282a5029e0c044dc831500f6301e1a785c0937317c418289b918210c062f883010606301c250c4a1182300446084c0787f217041a78c06982f053c5ea85e9131a027c0b34c0f87f2303a0ecc1d9120930565378c1393d6185229fc53f05a9303e6078458869b0d341c14c1197661fe2607c09f08212eee5dd88a90c7e23925ebcbd70b92303645b887b11da231c102882c981722442e28896981317b45904c078ef21dfa488c00d0031242e485888104ba22aa485c90b1221300631688e497ff240c4758641120d26e625b8457080a101c03e46238c46241c31288fe813f027c4dc4bf7920222b432388e897cf1014203807a978f0cd426f41b3978e2424480863111d1066e0d9814f001e) (q (ReplayFast.packedGroup 6 0x31e629789f098d70bd4310497b8b9625ea4c9c26713252ca659488e4983b0b5c14e4c0f851a178a001ca1b0005160e2ff8603149a07dc2c14bf191c6191c4534be18b9a22925d4c8590c8e218255cc863107214ec42c4337953219ea199c5cd10c1000e00181b397ee23ea0a2cc0f0289000e4dc810f0a422f5406e85630aca06cc6358ad9066e0ccc45f8851119e21ac474836f08661d6453e800317511afe433886110b62fc460e4337821e2f5406e8ad91372158c0d98c6b0bda15942908b3117760ccc48088bf10a223a445683e504360cdc60d4333821e2f5406e8ad9137206cc2b18c6b0a42172c42d885d06de0cca1ffc25f04e6207a1bdc6bf12f106ce0878bd50aca158c06e89b90a422f841ff8ad9128a288c0d9841306d202745cf8ab906660dea5f0c10f17aa158c06e8ad917c131de2bf80848eb31d6444c4c6f801a1bba618c9e718de11525e6c8951196213445d8bcd10fe30c44544b29908e21e459488a29223003c4884477909a21fc5fc847698d717b46354c5d801a3172131c0c504c531d61b78433142926e64dc810e98e7005406c445995ae1162637c6ab13ce31ba638c899117e21444568c5f110531be4ea8a7298db190c32288e48d1f1a3c45144758af611d42ff4c6b87fe31a62158a5788ae295c23045f783522d744f84581857627442c085f698cf24b44f84c658afa065427e4c6391ee22a443f89f710993186529860485eb020417a41158102005408a846098bf0dbc6184b4f82920c32403c807169e1fca1a7c4a3069d317600780110ddd316e184861a948317b45204c598bda12cc30c4c57819e00e2620c0750f0530de61b8c0511e130de2e28c28984b1d0c35587dc8d931b24306444390c2110c40e41298bd211c43b885ff0af204a44c64b2580222c92611c72d045e170239bc4710e6d0b5642b82d510b12d3e04680870fee0dbc1ca410f821e2d3c615473787f21cda606c3f908e2103a53bc00d14ed30061f683c0979f00d40198506969f043c6024a5f9442086c52f410f97c6043c5e78bd888ef225448f887e821f2f645a787b508ee043c4c64bcf81ba0fe42388c250829037627980dc9767279c60d85cb183924d625b8934971b22fc1b788ce969f2f6423885fe968b0b2c16483c100cd2c561fc8b6d081d2b3e0068ace9613003c008800d171210e43914a37844e28da56cc46b0f930fe4207434f88d6115a042c0dd069e02142a68bb282231014008811108c11c4e3e48ac488ab210c46489f110e9053e040807f0b21037606e8c37010a2ecc1a7808508d62b6423883f901ba158c1af814f0be211840898bcf08aa08b462a4455807a00e42174453961223f2150c2a112010376042847101b9114646382a38b9a217206ecbd5010a037422a845308a231541af814f054608bc5a28712961322bc429889b188e221256cc085069e15745d94a739112210445c887313ee227252cc62b18011a3e32088a888bf0b24156434f98420212151c22d056102160428015080a0d3c52c85e90c0a117c34785c10546184a52cc35f17a9189e313890911d618fc45749fd85d22d3a4dcc55d17a903ee07d8890849f093c48388ff0c6622aa127c24f1719265e4cb8907115618d44734997932e18bc31688a2932f23ac32288ae903321842e688e0810b053c2f885ff010920462e688f48c4727f44ea4085829e02142f883f908be0a8c62a8bd4810b053c2f880dd0c0a17c4042822d055102160cd80848b5f188c25186388447088c2d7480994be182a3cac3d507b2147a349c8f70c4a23f2001c0031835136645382e510f912d660688ee829f286c0a744a580f601f403c89b8893f2fcc433414f97aa286c0a742478f9229643a187490d5619741238245103208945584247840a21fa112c1a9103220fa102c83b152e21c20a7c14f0aca15342ae84f1040a0d5c112846b0366091c24f8ae7096229f425244b1913223ec428886b110620440d4891f04be265a252cc490b96219441c881d10aa06a413582ed132e247a24fc55d08d60fe42b185650a9a148425a845317c22ae45118369066623a447d88bf1202214441a850307ca1104387895915790cce2e5885b10ce219443086931495091e2ae846b0aca153412382bf86660afc179c5cb11310afe2e58758848f11ac2ae81b307f2158c2a684b508a62f84511836915ce0afc47d88bf1202091c38642bf9892308c2e5896c844b0d941fc814f0ac615942a6855d040a1484112841112c60afc60782f30366127c05b880909122b9c3ca84d8893f2b5c258845885e7127c0a242bf87f2104405685630aca15342ae852114fa2b5c15f845909120bcc25286250c6d129615f84a509b10bce45d88cb10ce20c421d82f2857f0afc468479594e6182c3a189e70b96219429fc83913e22152252cb7d057e182c3a185cb10b62c2443242bf91fa214c460886d110a20dc0d4803f04be031421d86a6844b053c2b2854d0aba081429084a1044a0afc1bdc4d912110afe62485cb057e219c432883910b22a0442a425187f23092112c14f040a13c42ae856507f2128425a85b909ea0d9416980dd0822089456b825106f6178412d84590912129444c890110a22424456886b0c162a6458a44a59892172c436883910b2218429f881c86f70dec06b8c4084a315342b184a517c1089605b80b3050e) (ReplayFast.packedGroup 6 0x1afc30e84b30b7a254c1dbc4b3091218dc6568bd680470e2c5dd83f9008e008c2bf84b5194602141ce83b7081d1afe1fc84710c06001c4aa8414896b12245dd863700462f5a071c5ed0c3a12cc244817301c6286c25a8ae909d60d0c28ec56d0bb913ae14785e0896b286c2f6861d096612243968ac3096a326c1a144b58e5a2b0c2de8173143617b430e84b309120aec596809d07070fe42ee80dd08250aee5dd8c4d0c6e12d427582bb0f560e0a275c8a71146323c44f44b5979a23da1c1cc7d070620bc42588e3114e086c0b18666870731f45948c310e32292c636889c82e705cc1c185ed096e27121c1c5ed02e61fa43c18383001a003c00887f9096a00ec2a6874c896b003c006801109c20d765a18c5c82e717b40b984b7167a000e00185dc85d3220c10ec665106905ce0b9821d0b7a1e0c174851d070629f42f6800d05fa187430d872d091212cc3f88ac312320d0e31b8bf70b961afa0b9c38307f217b44c8821d0f060ba428e838314fa17b41a184eb05fa05cc30e861b008e1224259820307160d7403d84e5096a328c4fe8a7a86bb08742f68a7d070614741a184eb05fa1874259848905d21e0c1fc84e306ba12d2275c00f09d51e0e0f8878289d700442758a6b12690ba623584a316b22c3c2f0421d87060fe42f685c1043a004c11682e9001e12dc40642e9843a17b41fc85c1045a286c009851d14fa0bf430d820314fe0ba405c421d87f208742f685c1045e286c050851d14ff177453dc3f90826037463b421d87060fe42f6821d132312dc59e880c843b29f41a1821c8f7310dc29787b886870e0c2f68b3105f60a04259861b0f6230f210ec9ff132105ce14482fd02e6087430e8343025e1f624c8c5ed07f2170428e838314fa24d417e807b16b2187424484b306ba0e244c8823103e212d41af8aa4896b18dc25a8c4f0b9a1afa4c8c99b0add0d7653e835d173d24d653b80110dfe0f242c884ef003231e430d81a904d61c4416b8a7e8a3b0e0c53e85ed126a26d464189fb001e29dc3e08011001a319437f803d17b61d3c28e83c91322199439f499185f60a0453d466586de199228ec5530a39199624a81a904d619921c1c5ed09722642095c3830a75045623084570256045228ec5870a39177e00b800f0706163c2ef4cbb860a2de24e0c30513810ede1db83f48a2f1aac64b43d587aa0f6428b4cb990c632de463887b14de20b265ac53b012a250428c4cb38412164a01dc03b007a146a643c8b1116a194c45d42078a36145c10385928a77146c3f885168083156c1c180410a7518f628c83d70a3514ee1c1803b0a35078e183830517fa078c51e801118ba00341e487f914ee006431e853a854b118408982a5190e1702162c307060a0b5c3f28bfd03c628f4008800d07921fe453b8019058a086c0d4863d06f532c61e784dc81c717c40714c118292137202bc8fb12122404441805710a21ab42978c10995f21c4319887e995b138c272807a990f138c272807c81c708bc07142b185ca039a02dc05b05612a8e5518c5c985b005c5524173851230b2080c28b02e6040254fcb4913f315bc2ee41f589f607d427b4243919e23ec45f883510a2090c441428d851a27e22c2c7810f86200c32743bf877e161201cc03d007210c2189c0d1050e321c54f42578626095a655c1a9107d31ee4478c7b11451846272861080af23ec43588ad10a2015c4414ca981ae1f02653c81d0b9620d2652c8830b962152651c3a307420ed41fa4c6398c62252650c4531205327e44482ab107931f663e88f71096151c45c4c9d8bfa220a64dc28513f1017602e825884bb097413288389933173442a4b45968a181264bc25d047d325629785fc9927065c27c46d981a21b62643c09504a90be601c803b04a907c617c807583e201d23a6c5c918b9197e2f88c8680471394271802300321bb43a6865f0de5324603180610b09323e637889c991b0dbc24a465f8a5e197a4ccc52d133128f604980110f8213bc51b8a3c99170f9449885a09913230402c888486e30dc428147b986de1ee2643c4b9060e1872642c52f13a1199e2cd86c5065911d6333847516e931be1f289e1946214b439c41ff860a2ff4183801118dd078e1828307064507862b68c0e838f078c0f081ff038d25d641f8c7910e117964ed89e1132514ee291853b0e0e27c22d8c2890bc916b62d889750b59320e17e8ba298db21cc540884098cb0034008800f0e452fa664188d095d70ee41fa41bb801e08a45f481bb0b81268622089a083e307c453049d98c662baa1dec52713a9015602a83bc929308ac4ec47698ed225243b24bb5847e032c0648bb48b0318f42c046bf8a021afa1bdc25d06f5314e1408c52969717bc30c49a18c8e2d2a2fec26d134107c62fe81f096c718c45b141118be20442128c40d04a12e0e2fe8b82800f17a400349358bda24d222fc5eb08bd0ef60fb83bc962f0efc58b47d589ca1f525b3c43316cd1f362f587cc8e270a643894ab589ca3192347cc6d0d1d11d62f48474887b174421e4a718bd2290a2bac4e10ae901560fb8054835706ac28245b385be288455a830088a723f4229852f10a511de481847711ed0fc62d98a7107e1320e44f86351189320643088590c6a21b263fcba910cd1b260b186c898fb31f429a852d109931f645d852f108131ee43c89f7108d))) (q (ReplayFast.packedGroup 6 0xb9428b874289870fdc216842902aa130a29ec4bf0a7a155a2e1c861114621e41728c968b5f20742e6882c8b5b173442c45a395322b822abc3f70aad16461fb851d0bba17845a485650ab60a1425f853d0aaf2c7c4a2453d87ee130c287c08102aa142e0e78a22898728a406c8411002a120c1b344bf87ee104c5cf809d002a2514621842c8973031421b8008896f221450488fc896b1b5432a8b66896715cc58644a38bd618042ff82c908fd124e25f800309850f861f088ff0ea6239a23ac5b90b6a296c0dc87f488e717fc1dc84de88df0f4c1ec84dc88db09940d4893f13e111865c389b102661ed222bc4e10b810f8652c8bfe827b269447f413b827a04ec11f43c788da310208ecbd914e230da038c11d0b420f1c03843b7802224421c8c3030c3901c610d81a500e20caa1c4cc1914d10dee2c7861886ab162c62d4193836a064c0c2434f8d8a2dfa1a1c68d0601038e07189f08613229c45c82ab10950b1663d88e2857706a40e9408f8cd2192c002808f019207f214fc11d12c106360dc8bae811f19bc32480c9011d05ce0b988ff11de14f445d4173831a05cc45e418d8a6e0632129c4930f0d08c61f08c8a83ff1534270853a83c70ad41bd41dd993221ea0ebcbe110b10706447882112e2221a07dc0fb10c5066e485890d10d106562b38b808173065c0ee40078a9e13840fa40038172000c57e80068007000c61b40fb90f603ec65b4111807e0e4c49186d48173000c6104007800630840038c08815313940ca84f8813f1ed4033860503e613e2003c007000604a45ec4039845a2ff41544007800612cc251890f000e122401c846308e216bc05c85c311f6233c45f836f013d00e62f683f917ce00e425184b3000e000c1fc85ed0c221f241ab835f03360064397874f0e4e1c8c1c886f28073000c59180390972001c00185ed131a2edc054861318c21f1201cc0031646000c5db8003022217b401c85bd0f921f3415441b78d1e301a01cc0030bda00e45db81678f9a180a088c4b7060a07fc2e28a46817322f446688e711fe31bc47c403980062edc00384b3096e0e241fc85ed1736308c1aa80b8800f070400384b307f217b40b3858d0b1e31a42f684e107f217042598611045e044401c41678bda070427083f90b82001c25981d7036e11cc0b341d789662d2a0e0c0031646001c0dbc3f90bda12cc22b418d8a8622da0b9c53911e1059e2f683f90c42290451a412b89e6021208ac6c50f25001e0018c21000d027e48088e9119e22fc51685a2800f027c00183f90bda001c4e0811509c218442e0822f181211c45a5858d16aa197c008411580062c8c2f68007164102e6116818c800f000c1fc85ed096e12e42ef800709c2170411780b9148e078c0c68c32800f000c25c84b7000e02e62f68cba808306dc5d74007948e171462e4003800e2a1c001400787f217b400384b3128a295c00184b314460dfc1fc85ed177a142c3bc4007822a000c0b983f90bda178400384e10a9a170405c816706be075c0e08461069a04ac053851b00fe01045af41d7896e12e4095416787f207d427d8b6d030210540508230817317b41fc800309c217042a68bbd08ea08bc01d835f03ea13ec27b8aa516da075c14684150aae324405c4007800625340b385dd010a001c2bf41c18b1a31aa0b3cc0d17a904562f683f900060b140b38287022a13842a68ae90e9a00ea08ac16700060fe42f681c104a6045425b834d053e11bc622429f86ce2afc0f1858f15b504562f6829f022a2e8430e42538bda0fe400182c5047228e42738abf053e11bc25b84b9033601ec51e41c1850e0fe40018413173e2b5c115809d04a612dc25c800d06120702129c3f9130d059e00189850bda000c54582530576094454685e302ce31da15dca8b05750b161148bbe857f166c55c85cd18050aee00183f90bda178c2098b9f04562ba404e850f04a9094e181822700b6094a152c26d10350806114893683c712dc25c801082f305e40968131082106ee2e588588047172c430400387f217b401184b70c3a1cdc00182a517a9000e01184b70005038e38382aa804705cc2f6802301c6164430c861b18b2122425c8b890376078c5a483830589078e51e83c900220034007801902e617b437f86bf018a278c3918ac30bba15b40f141bb82e6286c186897b0ff1038e2ee81291371008e0718023136a17b42c58ba3040216b42ae812917a9038e1fc85ed069d008e0b985ed0046186430d8c59060a0c2450d80e316920afa071c20106120c140b983f90bda0d0c2e081bb0912038c0b98a1b096a0aea1a1c489060a0c240718a1b02e60edc0ddc5dd0bc215b414740e394360fe42f681bb0b82028407141bb8e5a2b0c1a1402382e617b4104861d0966008c0dd8383800e30320ddc0e30166178407c8a8b0bba2d241fc81bb0b820e0c1c5cac317a90e0e1c4856f133601ec11682be83770e2c656857f0ade021458a839d00ca0fd2071c5dd07f2059c209838318ed008e03f820907f217b407186bf00462b0c2ee857f010a2e7a011c5ed07f2008c03f820901c61afc30e84b30f6217e40dd807b17aa1d361af8b9e8bf317b435f861d096612241a144b5896617b435f84890c6e01245eb85650bf208c2011c5ed00fe08243f880e30d7e187425981730b7a254c011851d0bda01fc10487f101c6) (q (ReplayFast.packedGroup 6 0x2a441a68c2c880305240a3825887c7100c200807887932dd424189c8878f165426388af061e0aaa1ddc8bb0c8e22721d1c9c707460c1c182800c8747271c30e8b79097a003200cc64707ca006205ac0b500f1027604e8b9e873723f4457888510a627dc44d4389830a0aa40ce8526832b0ff41fd80790b760d8c0ca4373887a2334419843b11790d765138a2e838700340e18794812b1c6c2cf402180421e0203dcb990a3e01ec04a4351920e23341f588da8687146431e859280fb101c202807880f7055c522407980f201f403d800c8647125c46e42f99126229c43e8993105d0b862db8385039e099600a8b9e84c71c4c26b400b8016255c0124257915e000c4504239897a12ec006419f88f6180a0c4c497142d04ae08085e7170a12a41c4876905ea2d3c55741018bd6128c3da84810596180a049c497142901c62a3898f0d4a277c536839280bb0eec18d403d8616003201bc5cd11a900b617a861b07b2187200fc4371415006e54883510a3500660b1844109a50046320801e801f179c3b6400d8e5a067c008800f001a0be400c839b171200b41ae83c900361c9431886330c4a2c94191873b006e16c4632852d13aa1c3c3428b3b078e1b2a01bc00f0022003417c8019005a006c3928633064629dc01b89630e7d00de007800d00220be400c835d079214bc016801b0e4a18c4592863306461f941cd8b89006e08e44f881a904be040438882630dfd00b63f2801b0e4a00f419183a3164a003c006801105f21f04049818914ee00b439f825700e228843748a3700b901c639f828704da006410d87490cba27643748a3704b20b5c493873b0bd61e3a016c03d0646062453b826d001e003400882f90032086c1cd8b8900361c941d1819f0d7600b417282e10bba148409587fd092e002c29883eb0e861d143a480cb0cf228cc32e8071083504ae006800f00220e8c59285dd02562e9a0c4c18909de0994170c01b0e4a00f419182e507362e244f98a6e8313006c01e828504ad006e008800f001a006c376818904cb2d2437f418987362e240cf85e10bba0a14290856d0ab613bc63283c9018a1d8200dc3a3164a003c006801105f2006c39f87e50bc22a2c2e5873b0bce1e3a0adc10b02b60b7424c80c3068619d200dc00f001a004417c801906ba0f24297839b171200f4191821b033e1aec00d826503520f8c06480cb0fca12944fb89790dd20b5c17085ef0c3a12242628373031211b2262ca3b0a1112961cd8b890352003c006801105f2006429786ad131e06bc0e6818f18ba2b0c6468c6487c70d741e481a9007a0c8c132800f001a004417c8019076f14bc1db41ff82b22c1a01ec5dd07362e24007800d002200f42f0825b05120a041458a7709de1bfc06283e318ca19941e481ff15450fae012849714210f8e2908a870bee0f221dbcb5d0a090e8e1d18c65001e003400887e5174e131c17c800f0022003401e80370ac6328a1d1c39b1712003c006801105f200641ae83c90a5a0e8c31187248747003c006801105f200641ae83c907362e2400187fd16ce1b9c0d78a3086bb003c008800d007a07fc1ae439b8022003c00683e285f31f940078011001a17742ae8ba6833f067c1db800d001e004439685dd0aba0d7212bc011001e003417c822704ad067e0cf85e10e59067e1cd8c650b2a0044007800d006e1f041f18b89086610ec59286ff01fa1f940cf873b08f60e8c2db85ff0f6a2e9a1d1c47b07de103c07b8bb117210e6e3968011001e003456184a50a6e1654396800f0022003401e80370f820e6c2f383a307d62e1c292878f16ea1d9407e82d087471cb454383c90022003c0068ac30dde147453b87c1007a25445c483a3164a10dc37f8a7d151614a21cdc72d07062a1c1e485950a6e147453b8011001e003456186ef0bba1f0401e895117121c94262839b164a10dc37f8a7d15162d1c191439b88f6136c1cd840f082e16dc07b878e8a6f0044007800d0e5a29d41ae4531892e27b2294c32309de1f9410d818f08d9149e16b897881fb02dc0b780fc8a4b2e1c23d81f713610fae1f587a287df11ec20843e387ee1de21d1c00f0022003401e80370a420f8c1e483a3159e1494298874c87470f8c1e48521001e0044006803d006e0e8c00c85230a5a1d321d1c00f0022003401e87c112a2149c632800f0022003401e80370a4214dc1f183c90dde14a437683a307de2c945c481e1086e1bfa29bc52718ca003c008800d007a148401b87368a4f0f8c1e48011001e003429a85270dda317464d89fb051a2ce21f1c521001e004400683e30bba1c9a1f1c00d0126003c3e08011007a14841f18037161215541d080190a6e0d8c62e43e387c6146a3a6cc5d18ca1cde1b183a08aab003c008800d007a00dc584879f07de15541d1472f8ae626c2396ca83159d0ab624484a917e90a9e15685b9054d14ee1ea853b02aa10b20dcc047074900ee48a837f03721544270863d031a252401d822914aa1f54654472389ae1374389c13102e91c1e5bb84108de711ec58289550c0d121e1fb8a2b08260d9424346bf896a1ee234dc52d0cbd1a3e24b8a1e825704ac56c465f8ea22752030c061090d188625c882c8c27309434d46118d0603aa2fccac50e26309a2f6c8870c5222622efc87705ca22822e2c557039e020451441678bd611ec0b345178d2e) (ReplayFast.packedGroup 6 0xaae32382aa88c300f43c743fd88f61182115c3fb12d1045e1fd822a81ab08a408b407981aa01e2059c0b300f1044e0898078814f029c03c40a1814201e2052c0a500f108ae1fe8078822f08ac03c4097812e01e200ac015022d004e009811681b3004c06c41d5920221440ea88be88fb098c4ee42239062208c40d8a97104104b623e8a2b025a088a34dc8dd11d2122c467469394d62eea33ac90911f6237445f8835119e196e21d868e8c47101c46745e582ae20c22d7c1711615130e26188548b5726944e8889c8487090c456459f892e21d4172889e8af310ec2f2453f908e1234422415b82b62222286c89b1112223c34d888a845f08b4117449f8832131c245849f17a10f7e24287b482af1774433853f0a4229f44338a8b07be055c2e5890111ee21fc42681a9125e14322aac4db09be12b41f9453f8aca2fca286cc630bd60e8c4fc449f80062362068c0d10aad0f8e2f78b6b060618744d584af095a1fc21efcac3093d0c4e05b8416819f0f7c28680cf0859055e433895d17e501ee14380d100f616fc35083e280f70a1c5548917070214fc0ab807b0b7a0c4a29fc7a70a7d01ee48b83811552055c1898941045208ac03d453f9732109c52a453d82ae32d2011c02311d1141e305850309122892261c85905ca21b224ac2850fd90f7e27384e900f10f4e09981f305a10c1e30e89c506f60c1c00643c989a21bdc4ed43a3841e1dd42be89cc81c7191c07142b190b220e4158886c86b302040b584ab155d0d5634988fa86672164433859f10c50c96166826388de0f4c13142e1859a05260a48aae854b0b8441182a510390b86170827304de20fa170c85904ee20e2166caaf026205d2151cae1152e206a124c901115a20d44748019117d088e5c984da841f17ac5b941298bd60e8a07ec3a916e1026601e878f0bc100f607e89630bba15a449c8687079203f401e8a8b059a17742b485530ad624e41fb85e1097e096c2ab80bb01aa035c124853f0446288c170812909120262094c863112220b445288e111ea0ad416f86350d9102662aa81290131056e4108441111d04a62d78441066502665e485e104b616bc01f83330b9a216464082d502c61d0c33e80ea807b0f2449c8815025224e401b85dd0aa624e462889390bba15ac2a982a308a203f454585690a420dbc24a85e706aa1dc4159803d0a7a188c1e185891286186c24482d70af2274c37186e70dd61ad435281af0d06197440385af0132218c42488a511c200fc139815b02c62b741ca832507be083c10a858481330dbc28385cd10721d8c42c8861007e09dc0b1835901da03ac04c84c28af310ec2d7453d8bce0d5401e836f06161b942448a1513de10cc415403d96a200f432d449592721774151845101fa2a2c2908bcb092e27bc2d743bd8b9a2072151c5dd0ad224e434340fd8bba15a449c86870a7a17742b58939092a0f242bc80fd1092224443d88a518be231a07ec53d0bba15ac24a8553079215e429082a301fa0ef2162c845092e214a07ec93902521c4435880370a7a17742b5893901fa12242a983c9092e122c5e582c50bce186423d85a50bfd14f653e853c8af317742a9893918a1125629e83f7092914f62bc85dd0aa6313c2bc8c990bba15e42b585550bba15a42bc86750bba15a42a989390a7a16ac40e86978cca21722d5c5cd0af317742b485530ad624e442488b711da21ec416853d0cca231a170c47b160a1bcc4ca85aa84470b841cc808307ae0f3c0328577044514fe3b885c1149a2afa261c0c30f1512562ee89390bc203f42448945144603c4208841309060e62212c429085a130c0aa8a2908250a8e44f887510862324623888a81fb17742a9856b0a4224e407e82cd0546218c424887b114a23b42fe88f4854717742a98c4f01fa0b3415185cd0bba15ac436883910aa2164172825d12510a8e2ee856b0a421ab40d785cd0a7d03f62ee856912721a1c1e485dd0aa615ac49c80fd10922244463887b114a317c47640fd854617742a9893918a2326449c85dd0ad6154c2b4804b09d60f2407e836f092a155201bc03710bd03f60d787450e221ac4387868506de286421282c5017611ec07e8579136217e430a8bca8d0f22dc33ac5cd10b513ae2ee856b09d50f262f583c90ee1168e2fc888b118a209c5f4885d113e21d42d186968ccf0bb449540ab815601e207dc0fb0b9a217442c89931039196e5d2843d0dc9195e22683008c7b186c0ab89dc8c470034249858b0c3116c641c85cd1091017602e85fe8b3f18cc4b5456d97620e62098caaf00c604c44b745558b9a20e21eec47b0c0d0ade16d82dd056e0f7214dc21b02c6321433387210cba0a6c5bf453785be260454c8afa8903196c00c426782c6099c240424b96661c6c155412b8bba092c2b1812a84f3217413c8491000621b2251c547094514a6162892d0efd149e28183088a3f18cc5104519818a1eb425c419989ca0662284c92d125113be244865688ff1804301857d08fd10f6256843c8557151c15544d386d22452262c6530e7a2d8a217c5e70ed10f662f3861d0c36053c1ec84928497179c53484a9061617844ee824b128210ba252c01902c6112426844a385561cf451044998ab6303a240caf7003110f6257800c880f27544f4802a880b1a1c35c422f845e01e2201c01709d22a421a6c63d0a36))))) (q (q (q (ReplayFast.packedGroup 6 0x5a40b5828e8103091417f82090b0e163c2c68193087a0034040814884130bfc2ee83910c3a082417085890b4e304400642e18bc2177412282ff153e15bc14482e10102098a1c8c24505fe10f42c58a9f07d1091617f8391087a185c2c5847d08f209145ea456980b2160c231895a88fb29f41f4c47517a90e4617f847d0bc226d45438391182e0fa4400447d85fe0e444da8a8717aa11e417ac801029e0bd4545847c88f311e45ea41538412054a29acc730709143623a88ce895f22fc2bc8834893711d447d43f588ea24021dbc47510a10bfe24d85e10bba0bfc1db82890a1a15ba1f1c85510b6207434b8838876f0f8c28688590936216c1fa885505fe0edc02c8a9f103a12b424484a90af22172256c61f05ea0b8224dc5dd076e15a45ea85e70c362e7431e800d05fa09121fac30317a90ede2f789ab0c320c1421e43038bce2e7431e8c5b00190bfe17f83b707c625345ea85e7173a11ec4b9858285ff0bfc30d85cd06050f8e2e682fe86070fd443542ff85fe126c2ee85e114fa258c290825b051220b443d8849060629a40c988c711da03142fb42ff89360bf417f800d07c611bc19a85e087c7126c17e843d13ba2f521c8c61d0607179c5ea405b8bde0c0c1f1839114d20a1c25784ad00b5126e24d850d807a2f5224dc13711e6179c23d858308f311ec2f3819f08ea17840b3847396ea105c07b8472844f30e4465405b8bde089c02d8b2c87ff0ffc40e826b10a9064e5bc819282eb17842ee856f153e04c4557828902e90fd64ae8136876f17bc1838cbb08790de64e883598e7a00aa058c0b10cd50d0e25587e085e70a1c25f4085810a2b6208fc11f01d9053623c8a2a814710f430f40138146053400940a38146053400a409189360242038c01900e21bea0e0c54d06c60e841d2837902b506660c386e082a3086c240412b876a1b2a02cc05912ba2052038c277007e13844c7807115362cba02cc12b12c604ac0a88a8b00b2226c23a8c4a80b32054095868f1272221c02c8c4a82a3221c0cc812b102a164c17983f702a2312444c85e71516080425f835f05cd0546443868f107a164c44a821b10ae09b44498199111214d444781510256205444d80590c6a22643908c35151619740e042f3912a0664444888f02561a3c41e88151126222c179889b0a1a016444c42f38006223435f8a8b10410b9e03c855683332b0c40a415b86c62bac1fa89d709fe01940cc412b91261a3c41e8593112a14bc437881510ae04ac44d8c95110e29f402382e7111e18c40ad83630ac60e9452483db0e71056e173888f11261a3c41e886f0b26225442b812b113632544438a7d1042097c29781a911120d0c0ad83e5097e0d5c2ab8abd01760e7c36a42e791261a3c41e886f0b26225442b812b113632544438a7d1042205456188890cca222c25f83590aae28a458282f282571a3c41e886f10ae097c4498593112a14bc40a8ac3111204ac445836f13ea312c16b82e707b104ae1db8a7d102a2b0c444859310de1a3c4438893107a2254297881501c6312c095888e876f205456188890d1e20f4437885704be164c44a889303522084332888b097e155c05d83b68b27164c42b468f902a17b62b285dc8b2700f417945558dee2d9a29dc805144511d62f3809882a318fc323815086ff0d5c25f415182a222621a1c89b0c622224263888b0a1a10cc44c868f0706223202cc31907060164447847b151617842ee8ac3013216dc20783ef037313cc1b286070266314c0b9c3f301020f4461f4059911a224c44a883d0a5e086c0b98a130e8a28cc2d0863507b6158c02c836303710b9e2f382e70ed2302c2f38a7d01310b9e1738207112d0b9e2f3803d05ce2244561847b1362180c3da857b025e1552173c03d09da179c122c47b0b05081e2e3885683b30b9c3064193887a18720b9c3190bda283c3198151807a225208cc5b90b6a064a01dc03b01b7241c020c5e717b100ee304852111fe16e42da86e9117a05cc296854711f2213c01d8041139e0b1c372847507ae0a0c069c3431966036c12c40418d720a6444082ed00820da430687430cf2034c2f481d881a7182446688bd0b6e236c2f9849714a2106c419890f01570fbc23d80b704561ed41ae80a90165010635c82ed0c1223342da851b172e067448f87430d5621a41228a6f017620cc35c82990b7216dc2da820703b202042f4899b016610440558485023100ee47f86e9117a151c427852d11f205cc30485210b6e16d401d8881008214ec51140418d72247c3a186ab05da18242dc85b707020dfc2c98baf008206740da800d047a034c4cf815110d202ac13080b31065164e2dc85930faa01fc2db85b510d207642f486ef133e130458280b50f6a324c1ae46ef8176315c11f8261106500ee47f88bd0a8e213c29688f902e614842da89cf0dca00ec1eb8cb28dd3148437446ed8b6e16d450046e98b6e16d46148a0111e11b9647c85b50a42151c163851a8db3123450346cb87e60f3c2538a228d931c6438a89e71242141a35dc37f13351ae644b86938bd62f6230dc5e70c3508c63238230853f191c14f45a38c12168a07dc29901f518d63238c9e879310dc1e442a38c8e0a8a29bc6350a6d099e323826687b300f41ec424b8c8e092a31cc6930c7104ae01e812a8d4318d44c04011887e0042114c2290db1) (q (ReplayFast.packedGroup 6 0xb040c587190d4608da102c52f0e861d144f38a3300be2bbc32741ff83fe189a0fcc1f914fa07fe01e830e83f329f43134199929a12fa0b9c35715b1020e43685cb121200f404141018b9612c2068c3590b41020e5e5808315ce2b0c23d85dd01a22a2c4b180990b6e0fbc20784f306ca181c0998173164d03460418ae70bba1594429810112ba23f456188c1120622146508a7d106e19940ff408395ce23ac481838303f223f404180d110a614742c888c111a229e42968c7481a323f41c188eb120614bc06888d114f2066463a88c0833329f41c689030a5e22bc102821b179223d453a8c8901f2066423640d1920629f40688205179608262b183630bc603e4569420583920812068c8af07ee23f429781c911d6230402580e3110a0344555897d026a2cd2041c1f911fa0e0c4758903106e0824429820b11a20fdc11388c103fe020a113c1f911fa240c1c188370412011c102420b92060e0c41b8209008e214c46f88eb0d7e2304102c20510d9082628e85911182234453c8ab2840b056c40841ff906e21b413988fd11a217744b1888518f21c442e686b111ea12dc56181bb0176155a05fc0c3017e24720fcc5dd0a9a2f2a041c8af0a8e0f1c076871e80ff17bc041807f09262702076c277007e151c0b1844107ca1a044ac86fd01da2af400c80ad12ed078e245801e83ab0cdc35041678bc211ec2f58167033e11cc04c41cf87ca229c5f888c9105e0a8c0b18433172a1b1a0e2c4f10825021604285e2837715342b184be832713b4558856512e905d62e3885882e3122c248825682b70d8c2b183a507420f3c0ad414f907621cc1558870829b171c4278881115623fc44b821b05b2078a03bc0650af601da095c5450a6615cc43340f393be0e7c34a408190b2182443386330101028e1fb8017025610a421684ab01e6028c514814c81e70fdc09584290956258c0798149802e2bcc515899509be2ec4365412b8bba0fdc00b81490256258c1a1899501e615b4579414987ee2c4a095c5e10bba0fdc00b812b081a0e642e2806300ca2ec41da83810a2214540a48b2709562f1c19d820b001904ae1fb840f01e711ec5ea40a387ee10a421684ab145231cc1b38412802f005c2f08b0508f603dc26f812b15e5005e5ea80170bb9020642c886510aa097415840178a9a0a341fb85e114fa096c040842b085a0d4c25381cf070a005c07980a301ee2b4a051ca8b0a9a016c26f847b014503ce1f983b900ca19c2040c5e107ee03cc040848902e102062f080bb04b62a2c53e854d051a055c02d814f02021284040805b14fa055c146854d151602ec2f0814f0202096c0ba8b2b0942182c3a186ab048208fc1728cab09b105d62e58882829f016c2f0825b00b217e422986150e861d24355865d1526215465782048147128402b85cb01032194158885480b7020449c85dd0bc2158c02d80a307ee25fc07981748147020402d8a8b1272055c2f0828b0bba158c2b2895d0146053c0dd81c510ca172c0c988fa838b14840c98c710b96216c0b488388377053c051808100b62a2c2f0828b0bba15942b184ed156221642e58c7103272dec5c18b86829f020402d85e1051604040a7816b837622b20a7c081020225740d980810202028c49c805b02ae17742b285630a42053c42d883902d221aa0a7c081020217742b2814f0b9621420a7c0811272257408085ef0146016c54581570bba158c2f0825b0a42086c2e588bf1836220c1b7870f0e22279c0d489f50d0a033438c82d713be1874156838f0b39028e040805b151621d442e85dd0aca210c4ae88c90bc20a2c49c815704b6172c63c88cf0e220404358893c80b7020449c85dd0ac6053c2db816b02ea016c4b1842f0aca25740514175895205c62148cb1155d05ae0a785b700b602044b1842f0bba15942b185e112ba0cd40b581710c3e028c214899f07ae14d2051c0a3117e233c42882e911f505c604085e100b60ce419d8171029e16dc2ee84d506ba103c27984f503f1053e02d814f010217844ae89390c321874400833508dd053e040805b12c610bc2ee85650ac6257449c8489095218dc051cbf70b960f8a02dc0810bba158c4ae8939014612a402d8175095a053c1924175895202042ee856312720fdc1a18429059a0f3c391405b80b62a9a051c0a30102257443285cb0935028e04085dd0aca158c290895d127205d444e889f062a208c41f836f0e1e00fc21d8a150d0a0c742448a5107b621c4391807f029e0c2c0514175810217742b281751072172c1db417582ea2df42864175810217742b18175032611d445f41938b96216a0bac0810bba15942b1852112ba24e40ba805900b6040412189d502d21c3c342822682eb02042ee852112720a640ba8193038a02044ae8939167220744358ab30bce0c0c24482f50c3907161b780811272177429085630aca05d40c98a310e220334387868108ea20d40ea8ab3007e10ec11a8489063a07fc3b54193810224e41fa41758b96219c0b4c9af146105260338a2709ae0ed4207408185fe02042dc85ef0bce185c2ee814902ea162c2c4856b0b4a169c2d4800d09ae13740b4816b09d60b4c20081c502fe07e45134175829202042f085dd05fe185c1228a9f0ade053c144826302e9052604085e10bba0bfc30b85b9048a161c2c7858d0a26156c557800d0802) (ReplayFast.packedGroup 6 0x55419a884f0ace1bb219ac8e70ea6182c3a189e70b2a00ec466837111b61d145198af915de1d4c30587410d6a1e342db8ac708c6113c1d3810d0d710c96466878d10661e6c05f835082ab0da430485b70b6a0d8c50089510ace288c0aa884f098206a41e88881073a0dac02343238b96217a002c005031d0c7650c885a8617217442d866510390c0e11480f085eb23bc01e88f285c302042e58056843b233c10e88be840b013c31b404d809a0b820b2c04d02c900be017804d04090bbe026802f0ad102fe017804d017d03f6026802f01f90ade01782b685d30134017849c811f00bc026808e853f00bc14f4231805e013411842e5809a2ed2171c02f009a24c2086c02f009a0432160c02f009a1a2a158c04d005e0b8a141c04d005e0bba137c02f0c99097e026802f153900160178004845300bc32441ad805e013448d418f805e01343394171809a00bc337414b809a1942029c04d00a503ce026866881e3013432540ed809a1e2a068c02f009a256a043c04d1265021602681ac80f707b41f8406d914605c444f406b90b6172c45f4069877622d201ac921124a1ef41cd403387e2181c11087748063150c4d2402f80d200bc3d980d1150e1f1a017c06d0f6e03443e38033005e01ec018843b0f3a29f44c184990f5e1e8401a869513be09b43d2403580da1edc018843b0f3a29f43d780870fae00cc49287a516c22a2c3d4403180da1edc04387d700f60e3406887c7006200d4042879d09321e842a3806b0f7e1244576854880d701ec06887c7010a1e7424c87a10a8e00cc017803114fa1ebc035854d130a2cdc12d80f30f5101ae035807b010e1f5c042879d14fa1ebc319806d0f6e00c45458167070617e400587ba810b021c3eb807b0b2a01b43db80d10f8e00bc018803501be03b4244849709221eec3df8ad908d60fe45888357015a260c1c986dd0d0603a412d8ad7010a261422d857e81db1e9401a806d0f6e00c421186e7131e01ec06887c7006600bc53287a912c61ebc24a826f0f42151c4ef408780f60e3403687b701a21f1c0178031006a000c02d87bb0f7e021c219841d0dce1bac35286830a9214e42a387c30f420a344c587a50f3a1ebc1378aac80f703443e3894d0f9501b60a587af00f61e7403687a104ee03443e38a870f6603c43e18541006600bc1fb894d0f96028c4ef87bf01da1a720a5c0d10f8e262c3d087a50296258c3d4414b81e203443e38a870f661f0c2a0807b0f3a09cc5818695124a00cc018824080f703443e38a870f6603c43e18033005e00c403d87a90f4a12643d0825f0a82063c4d3406b80d61f0a078c0d112ba1f1a068c069006600bc01885dd0bc2148412d8bcf0e22033435882410f520a0414287af0f4a1e844ef8b030aba1f2a034c0690f9d0236141822880db164403687d281172b240cb8774810f125c245808300b61efa036c5cb0f4901ae2e487d280d3171c3d2405191b200f446d404f8646233a026c7e3061603c416087f7056201a4035804f00da013402882f50d7a0c0c40780870fbe02343ed808b102e016c3ff851d086e1fcc2aa814a811702343ed8303101e00f440582c10fee0ac4034806b009e01b4026805105ea1af404387df0cb6125c04587f30a46293c40187e714d603143f785170fc50236181880f010e2d243ef408b85821fdc158808b011a0342160c303101e021c3ef82e90b22204a158c303101e021c3ef82b1102600f440582e513fe1fba158c303101e021c3ef82b105821fbc4fd880a85ff15cc15dc76507b9090e2748242803716ec00d417996ea2e1a0a5c7ff09162a1206bc7750c05021e0438303101d021e034806b009e01b4026805105ea1af41748813007a202c297808712c61f9c3f181a90a560aea043c2e91026021c3ff82f507061fec034806b009e01b402680510d7a00f4405805b102e11ec17f852f011602343f782e501a20c943fb8803002e2bcc0a48b3901ae155a043c2e91026021c078c3830ff5021e3f180870fb609cc18e4087898e072417f804b0fe601a4035804f00da013402882f50d7a0ba4409803d101614bc04384330fee29f43f780890fce32542e682bb102e200c34a85e7124a0e8c4fb87ea81130fdc555897d029605e2043c2ff0fe601a4035804f00da013402882f50d7a0ba4409803d101614bc04387f7096a201a043c2ff0fe601a4035804f00da013402882f50d7a0ba4409803d101614bc043808d07ee29f43f782e501122c6c1ca835706d22b4c21680f10bc10226044808d0dba1a9406686fb057613443f3848915550c7617f87f300d201ac027806d009a014417a86bd05d2204c01e880b0a5e021c04487db08821afc3fb84bf063a155c36e80bb0c210bfe3f18ac305fd0c962e687e2863b2c6c1bf8806857701a4035804f00da013402882f50d7a022c043825f05750c2e2e588128607171c3f142f58fc60bd42e3880e85ff01b4035806900a2013402785cd0b090bd63f185cd12ba200a174c5cb0fc50ac631f862905610b96319864705610b863e7878d12390b4e05a8414859b0f5429e41c58b760712160c63b0c4a0ac640b805b0ffd01f603e89ba855b153c087426397b2301423d822a84af182c015891f091221745548854848b147c49d8b2e848702cc209423783e604cc033422781aa1702105c60b0c1a167c2ef418b95de))) (q (ReplayFast.packedGroup 6 0x49c2268042808b18bc303876502e9010e10385c701560fbc1fe886d08f6103c1b284f304ae1d04346860705661d944b6829c806330142e3885b08722ddc007886108f6103c1b28445103a104405b806703d60ff4436822b016605ec05584f309e221743b185d90ba60d4402185c1006217ac1ee82ff040e0eac1d382570566216408683588087171c0078861180a11ec20883fd10da103c05584f306ca08ac1a885b9045e03543028769040e215415981270986113456686a8806330142e3885b08722ddc007886108f6103c222881d08220ff4436822b016602ac27a84f110ba17542ec85d306a217442e085eb040e095c3a186ab13ce00c40218855037e1172021c2ed1366067422e403190ca15c4281808d06d2215421680bb1525003e60285c7098e003c21a843f10b62ddc2e38363158e104c3ba8ab50886217405983771335003e2e3800f06a2301442e80430f6a15cc2428867041e190442b8af510b60114244844d091a21b42f3861d0c060b5c1598031053a1acc38a40458b8e121402285e70c0604cc383404590ce19041b8886c80870d4460285c7074e1d8c02186070c02118c3ba85b50bd6179c0f5885710da18b424680450632021c30587430e8e05944d686fd1072176c266821f04b60d120b2c7430e821d1c4d686b50dfa176c56e844f099a09f40858164810f171c290853309f2065c41c4045891a18b42e388570ec6072c16a40438b8e003c1a88c0510ba2ddc263804306ca1d9442c8645008a17fc2f3886d091a049a022c5c70f9a215c60283650eca0d7c1b182b30ba2118c3ba85fb03e607bc022831b0a42089c2e388590ec60d4442a890d05b2176c39589ad0d1a097c226829c808b139427084f106a60fc462b80790092252c14981c68087171c008876516ea2164021877503e62ad427f84fd0a42138c2098463185e02cc21584ef1039010e2ff84150b6a0f4c27e40118906103a007cc0506a2122c007867908360da44cd834b0796107c4d689e70b8e0114021886d0c5a0044433808715aa216c1f285430c5a2812043c5c70ec602ec43289130bb6141412d819d010e215406a82548023171c60283510916003c33c8045098e0b2400887650eda16d43038b0d0eea216c110875705e20fc2008c5c7180a0d44245800f0cf226b4022804310da18b420d8369056e0c743ba801110ca286442d855f011620e409582708023171c55d8011032e14cc41c431d8b8e216430285b50bd62c3442b885b05be1d5c432854b0022146c2eb8533033a20e44d9891510a90b261b2848305910ade2e3886d0c5a0d442458c05056e049c1b282c9878215d41f6831d10c9049e15985c710b221b43b1835116ea215c09382df0e821a3435a8366856f1d8c231848316ea215c0e581268087171c158804310ce26dc4d8877503e62aec4328a1910b6157c56442b18bce26c430081b189061d92021c64108360da42e3804315aa00442a1885a8087171c42c86410b2a106c1b48865122628641388b650086216a022cc0506a2122c00786790836107c1a583cb0f6a046c02282cb0b8e215c3b1819b06a101162e38c050ae6219c32087b5090a046c2be857b0ec60d44245800f0cf2106c1b4899b06960f2c20f804510da00ac3a28a330062216c1b1819b10ae17ac11782af0fa2105a0cdc3a7020b07940634045890a2d5a021c3630ace011440e40118ba209c42ed89150335003e1a8848b180a171c3a1801102ea003c3da8573090a0b3c43386410c162d5c436400f86a2122c3a1801102ea171c0078765090626c4436862d0c15003e1a8848b0e8600440ba86f90de2171c00788670c8200ac158400f8b8e1d8c1a8876d001e17ac303886d10ae118c3ba862d0c1e06c41d38add03d60a0a008c04306a2041423383b308c619143a1848b0b8e00444d8860b10d900462e3876306a2122c60287b50ae604cc43383a90d3e004442d404386a2041423383b308c619143a186f9091630142e382b70f6a15cc3b188670752004442d869f016e20740b1804309a1004638c86f90a8600441bf899c856f0c642e386050bd6179c093c2d510d9010e32287430d861adc24585c70f6a15cc3b1886707ca00ac42d886d0d3e049c05b881d04f6010c42a89a310ae0e141c082b70d0a0cac3998320820b191437c8351091630142e384cd02c6041440e426986ca15ec1e041058c8a1be424584cb07b61bc422781050b8e1d8c13482c906b61ed416580d110ad0d6e3ba83190e860d6c43682d50bd62dd41b28b4486b71dd44d842c98ec60b2412f885684d3171c37c8645099a056426583db0e8609a42be860b056326dc43642698eea09a43da806706ca0f02134c0b70271072e1ad874081d7298c281404382c609a406284b907921bac34283e50d061ac439980eb056209045b286610396010a1c2c6f10d86058c56e8329065a0b741714381805209ec0b182e306560adc19643218b2e0b8c2ed82dd02160c8414e437f82be0b8a05fc1e703d202fa063c0f103ce07a40b880c704510dc63058745146600c21b3c29d089603421adc6b501a10d6616f8a3e86a3171c42f85d102390cee1d8835a828b11ac0a241138ace022c039c19500e501f6089807c8673239c4668bc30916000c46d433781e2079c0b84335846205920aacc2b0b2a239c3a9803b0c161d0c4f385030e6a) (q (ReplayFast.packedGroup 6 0xfec0bd80cf0bfe180c21082b303ee105c056813305a2019c3438167075a206424583e508660eac09d876310c62ea442c8ab90662086c38c872108ce025434c86ab0cf219740af8009064e023c11d8026827710cc1f2848b0b9a1e044528c030c8e092c15580950316119c38c815f0d5619e404740cf88a200dc2d88137024e2f54231847b10321a1c12581d680bb17045df84e7048602cc02e8abe81430fdc06785c080eb001c2a68bd50aa6156c2ac8a7d00ea258c050845107ee2cfc21240a197aa29f404c8819070616c409b81270036027c34386e703e228cc5b1808280eb001c2a6855317aa035c53e80991032156c2ac8a7d12c601d45fd80a081af18040d885fe814316fc2108a5308262da4050409f8b6204dc093809f07ca1a1a03acbd514fa16c409b8127045e298403a81f114a60bdc0418b4d129e1c2c22884c50d0d027e5ea838314fa006c33c86eb0d620ffc0ee809f006e122c02c80d70216032c175813b0cd905464d0844902a105b6250805b1775053619188dc811b1384046413992ba2f52098c8510b9620e2046c34d06c6023453a412790ce173417a401b806e077400d84b90779035e01486f10e322b742ce81fb042e035c2e6876301f9035e3c080fc8153182c3a28a33057d029624f88ca813f027c2e6885f0a32207204fc82d003603143d6407b8c62280a00dc8d50c4221ea003c5dd001e30ac5ec84e1000e13dc0fa87750af613ec20b8775046e180a003c00f185613845ec836306ca0d7c00d8007081a1c0404f401b836a2c72003c00f18560d942708bd900f6027c1b188bd000e22ac43480291102242c05285bf022e0fe41fb801b02ea236c466819d037a05fc4278ae511fe14c410d890701522dd41c481790d5a076c47340a9829a06dc016843d02610296208807b801e30ac1b284e100f62f62003c00f185613845ec8769000e0fdc50084570d762c7406b83650eca180c23884850eea10343da84f901520ac40cb81ed014a012c21582cd024e0f545504127852a0cf206bc4f703ea13ec3da877503020b4a003c00f185613845ec8007024e0d7c06b8b1c824f04e40078bd9185613840934139801e001c5ec8c2b09c204e4270835f08162c72003cc2b09c22f64003813906c60d941af840b081a2a4404f8bed016904e627b81f50f6a1dd43be400797b230ac270800701ae049e0fa8775082d035e1b2840901231d943014007910230ac270886917b217040488007030606044d48a9081230e8c5fd400789c217040538091082a0d943b28091000e18143da816d02710246270848300f712143da831a800f1da419c88cd09c220cc3cd8261018a276c37586b1048206745488363000e035a02ec483082100ee0f381e501f900a60e3803b024e1ed4242800f130615cc47f857d0f1a1484538820f11b6225c1d583a700ba0d8c1af88bd0a5a151c47c884f00f600a45158090823322ac3c68907049e16cc0f2810c80f7121409980b50232180a02ec1c7024e00ec3da848500ba04cc30185b7026901760e3803b024e1ed424284168077260c0e381270a42003c01d805d0b6a1dc42ff83cd09061dd40f981ef15920fc202ec00f024e071c4c1803b0a42275c27c84f706ca01743ba847b00f501760938521038e13dc02e85b706ca13e43038237082100ee29088ff03c613dc1b2805d0bce00ec1f082bb049d078e29085b509c217fc30088f90eea14b40f98ac9117900a60f281e900510036249800d1832187204ac09509a1076602c82df0cf6088a0e5c20902b5071e290800f0bba30aa0e0c4830aee0d8460041bf91ce122424687551396236a093c12713062ee20dac11707ee06fc00d41758122045a0b7c36f137d007e31f8613003e21b4232800310bd0596146881d02c6217413c81e3099a215437c8a4f0cf2216c5b3841b09a621920a2c9651072218442e881d10aa0ffc1f18279018a276c43286eb09c20d343588a5c81f303e4023412b89b208fc43e408d8382001c023808d01f2105a093c521001e17744824111801e25744824045808a0512048c1b5080502362708b1713ad003e2e8800f17b1021e1e583c50729010e45f88cf171a0442018c4fd15e213fa014c36506be019c04b811b0605003e1a885c70ba23014007802906c6218423d89670b7616dc5bb8195082e12cc3b4883907fa219c42c824f02560de44364029801e171c430847b0052181c2e38c05001e218423d8029170e21b4021881d10b61d8c01887b50af615cc08d88670a86021c2d78174810f18ac1a8827b0bb61cc43948a33124208640ec809101f900a62e38043103a003c430885b0ec600c46028351010e1ed42b9811b059e04cc4338859160a0ea41d385430c8609ec42e85db0e621ca4519865500520b8c2cd40878b8e003c430847b180a0d445bd886d010e17ac046816510b218bc093416588f601143b241278b8e003c4308b7b149a049a046c489092e2174515899f02662c62043c5c7001e0f34430404586ca0194031835d082e2da408b40438b8e003c430847b180a010c2db83cd0f6a15ec2b9816f1615010e2e3800f10c21744131847b0ec630141a883ef0156103c05b83fd016613cc1b2806710da05ec0f58045010e18142f583ab074e081c0868042810f171c007886108f6301420780ab09e60d941f783fd10da01141a8876516ea) (ReplayFast.packedGroup 6 0x1bf434287090d6a022c013800f10d230ac5ec803111b6001c47c878d0052118c242877508f61ed40f588e7056222ac02688ff003222f403f884f04ea086c2d08073003a01bc247829f027e113a00cc00f16ce0064466407388f6239c0b082c313320cb445e826d00fe213a00ec3a70752003c455847b11ce1dd40f5878d005203cc11882e301fa198c45e807f109e09d40d381d3039a0074119877a809b003c01888db074e0eac5ec802718561dd40f5846300921c243c6877107460acc048889680330fdc1d483ab001e22ac3c6802907ca00644cc8833042601342678489089a123c555842b01fa220448580bb0586048c12080af010901360b0815f04610126007804d112e00c446d8049000e23e43c681e5014101360078c2b07462f62024c00f112e022c013886918562f6401888db000e23e43c68029012a22ac15a804d013602d422784630bfe1ed42be8573023604bc09988ff0092239c34f88bd134a00bc38b4049801e0124515884f119a01cc51888bc816b2f640078c2b004e025404d8a4d091202d423d852500ce04bc26d40b58912003c00388f900520ce41fb80ea813718041ef8602812b0ac43da84850ef9013637a86890de20ea41d5800f0f1a00a418082d705ba0b6416d81e903ca220407e804d0a061414057809b06d2067405d899b01aa0962045c027001e21a46158bd90062236c00388f90f1a0e8c44b83ab0752022c30082b10bfe0acc45584630eea07ac04a8709014202d422786f50d120a740f481e705ba0c7c02680fd015e19aa05ac0950e12009c5ec808b16f60ac40db800f000e23e4014848906722d6c4a183f70c32054c4de843081430e9c1d580290216043408481ab01f902565ec800f1856022c2ff877503d6118c0138601056600c446d83a707560e8c44b878d01231ad434681e901a2043460e8b5a8117003c6158bd90746225c01888db000e23e43c687b50afa15cc08d848511fe180c159812f02660b3c45581b714562334024884f00e622f45188709005f07a40174049801e22ac159878d0052086c3cb811702f600bc38b8b010b3900be1d383ab0d1a079408681e7053a0b7407e4027801e30ac5ec8027005e1ed42bd8573090a0244127402f8bfe035c23d8996804f003c4838bd90062236c00388f9005201244278027117a00bc20388cd07ee022c04a81af0e8a182c1e681be812b0fdc007884f1856001c47c802913e2140c282888106d206744cd836b0402035403c875d04b20cbc14b408b801e009c45e89070092213c017860117b100be007886918562f6401888db000e23e401487b50ae6121447f86d9080e239c466876907ee28ac455822b016a17f41008880804f003c024884f120e30ac5ec803111b6001c47c878d00520d8c1d583a9074e009c045860515ea1ed42b988cd023623fc24b802b06f200bc39a88ab00de068c3b483130649022e1d383a90756003c3c6802908c61dd423d81eb156a239c2468a130e6a1d0c3a081a313ce1ad4281844f06d2266c04b80ed0452041c07840278092003c483886918562f6401888db0052025401384b30abe139455b8ac8804f003c014803111b62f646158869120e0254024884f11fe26240134049801e241c4348c2b17b200c446d80290116025402481950ace01fc0898967037e2b2430582370e8a09a40e08a3307b6166447f40958f1a1ed42b9811b05960b3c47f889711560ea41d385b302160b8c226880880932f641e6800f120e022c5ec803111b61e34473848d0c161d0435a804908c6120c5ba80d1112d01260078c2b120e00a401888db11ce12343058745146622f404580490ac204f2024c00f0062236c24688bd1856001c47c8029080e182c466874307ee279c281850506d20674024874b07ee019c0998796809307cc0f780b903be012407a89508117003c6158bd9011612143da86008117003c04588bd120e21a46158bd90062236c00388f9005218143da857311fe0eac1d38407119a1b644738769160a02dc56b822b016a05ec08c8897045e0aba045c00f18562f64301807f8ace12143da808a80eb0ae40848a89065101961f284a480c30194030405d807e06a4135802903a21a544a389f080632f640078a431855002608e88da800f00c4003800f001230ac5ec85ff1706180a018c009001e30ac003854f0a9615445ec847b11ce30ac24287b50eea118c47f804b117a13841d180d70c02225c45582b303e600c41af8409081a2c74440829105b203fc1338832804f1d945ba88ab112e0b7c5d68a968013178403a80070a9a2f542a98009103211ec0b385828013001c2a68bd500ea00242df855b0ab2154c01381dd070600dc280808f0b6204dc0938029098e017432389d10e321c5c38a87050d6a24840108b41010601fc177848909162d6c1bd845106220c3203fc5bd045a04a4183807f16a6070a047c5ad156101765ea82b300ba01643e6801116e9017626385b100ba17345d48859022a2ae202ec8b7114a191c3c986c50555009e5ea8383004e00da004c0070a9a2f541c1803700ea154c2ad85590012009e1438461103204dc09385b10052009c2e688b7105a229460183e50882058c323848108920252013c86310b620740a888588013001c2a68bd5070600dc12d80750ab616c409b8553024e156401481dd051e0284228805d022e)))) (q (q (ReplayFast.packedGroup 6 0x24a40d482410282003c00089e70e322bbc2cc859b075e0f1410881710d221b7c07883c5075e06a401489f10e221ac41358241018a02ec2e584ed019a1c3c37e81c9006e01740e880e501c20f9c263803902b612244a288b0807311a4266403782fa0642018c00d000e06ca00ec00d0032001c01480df17aa0a340988031050e0a2c01b89391776055c00e85cb10b21e6410d865910c9007600c8029000e00345ea80391272055c001828d00620a1c1458037004604c445688fb1106012410d88bf08da0d8c2b181cb003a061c27f8061077d012607181568073001c00c800d00522f541468031050e0a2c01b813101be020c0ff80390b9622b464e88fa8073020c12d88650f32130c073403780b624e401ac2e1010500c62f08018805b188c47d40278b562ecc38c40158b9611942c08858802701641c382df0b5900360098019007a001c0168027002a0f6416b800d1692055c2f08a8b0b62096c0ee802198a2006e2848c78801b00340038019004e0054009802d07b20b5c1c1803d0bea00a4093803708a2206424580210b9a23b4452882d0c8e27bc00d88b68043206463f8859103a21944f78687003714742d8834f057d00360038019004e005400683c3002600b41ec82d7070600a453e81f105f6016401b8451103207741d583a70916006c37186eb0e061ad4358802115ba079465c80f103ce07a42e68171021a2074065815d0285005600c8027002600b401e80310472005453e82b105fa0154529861b0fb2080c1a040158026006401688190bea00f409380151752191c5f040158026006401e8027002a160c2318059070600dc2fa8127006212242c880290069005601884bd097608e41c1803d060a012402a8a5300720a9c1548015014d01263008b6f0bfd00d615f87190e2a1c1401082c0804f0064009802d004e16440418383007a17d40038029024e00dc40c85b10c621234305874313ce00d44b181dd13e2314201ac8190c6202a2016c03d08f6059c0cf85ff013207dc5298a7d05a1009e00c8083070600f40098a79004e00b41878019007a182c3a28a330e8619e4009802d0bea00a40938451006a078415f40358026206400c83830bea00f409380290036293c15f402d870600f42fa8a7d12c6049c2288819003618c4508402780320e0c53c8083007a004c2fa8029024e20643438631140d004e009809a803b0d8c53a8ac70ac6257c20b819501f1004e00c806f0aca158c1598013003a0e0c0168a79010600f4003802917ba00d423184830eea1d945ba81eb061e016430587430e8a1d244f38a330cba0c5402681d91516055c0248027061100d601a85fe80df177400c404d9876231201acb830bb900b623d85dd08fe2e0c2ff4013803200f4003802d1586013400b8019007a001c016804d02ae29f456183f70b2200740418383005207e401a8af3082604d43ba87b5156a02cc271899b06fa170427e836917f607cc03789450176004c22f82d70c1a1d0c3a286ab13ce28cc29385c280df2d4c2604035803a0064003802d009a07e401e815714fa2b0c1fb8591010600a41af85570176315c49b822d00b217e40378a230912182c01a87430e2a14a435589e7061201244ba825d15a101be01e808109da0da430682470e86178c35589e704b6140c09540698982142a026cac307ee12fc2ee8c550aae143c4a7402d958600bc2f0401d80320e0c003802900b6025456183a3003a218446988b5005a16442f08529005f01341af82f2805b006402d800711c6228c02c802907b2003446282d7005a2754545870910561a3432b89ee803b006404d803d07460164561809500b60e0c003802f00aa0f6416b800d005a326c54582a500d2029400e88d709162322034c2a50032001c014806f003a179446589ef11750076014801d00d22274420829b10490076014801d113e209c4218647053501be45c8865039e23da006c05b07b200f400688010c7900be00c803d0746016456180950706001c2ff84630eea07ac01788a70f0a235c45c886511ee01bc464824b0916097c42586ab051a326c17c406f800e006401e88f700b62fc43c288a7005216442f080310612096c24481e70e2e1c8435a865d15ba01b656080fc805f001c00c8383012a2b0c1d1809b056617fc231877503e607ac01e802f0b2201b42ab835309f901b600c80310912178412d85dd00b22b0c02d80070176109c4cd804d12962ce40ab806d00de1ab40d781930c8e009a037c225048101b602488770ece1c5c1d583a70121009e54082d9108a1d7c013404d87ee0bcc10082e68093053c43f40318a762512017c02f000e00641c1805b012a0e8c02c84630eea07ac01e885d113e0f643bb88c311960b5c0138489089a277418088010d1a00b43608c9b15160a8a017c00700320e0c02d809515860e8c02c84630eea07ac01e841907b20b5c00e88b310b61dcc44e848b004f097c4f380a1089e1014180401d883200a41b78433142a029403683e50c8e278200cc00f17b230ac013809511560124384803111b61e3400c88e7170e2dec15983a30f6a225c08d802e8033003c5ec8c2b004e006439788ff011600a402489e70e320254455801d134a22f200ec00f17b20064615800711f2009c39788ff0092279c38c808b190a213c0ca8ac6803301244f387190e22197435880cd0e1e) (q (ReplayFast.packedGroup 6 0xd60178027001a209400d8005800217a42f5805905da00d43ad88290bba0ea41d584970bc2185412d87430d562a4c11e82e501960324417855b103606840d28004806b00042f580590bd2003c21d8037143a00d424b8050806f00042f5805905da17a42db803707de02b401c8b3903ad00e621d80c50c12178412d82890cce1abc340868501d2276c01f82c4806f18244308a79182900d63ee89eb0a3d00be0008029103e21cc65285e90bba21dc24b89ef10fa15340ee4027804e00bc40f8873086e32943b38491000200f42f485eb10fe21dc02c86310cfe0e9c1d5865307d61d0435a8add020900be0138491098e00340178825086e276c33c8743003600f4643402f804e006c2198491000200a401e85e90bd6016417686150e861d143a3867914661bf44ed836d04a61d6c2f28829074e0f9431881e515be0cd42684027898e18240068001104e21d445884410036114401e85e90bd613b44658a7907ca18c430585a30e8629ac421803f04d600a435586d713ce030455e8395010e0d2419d86cd0da205c402f837480372f544ae801900d62f54304800d00020a8400d828d194e009c02c82ed005e21ac3128124805f172c13088fb02de233a013cbd5051a0a8430485f1040a172c3128a6b0986049200dc609001a04c401a8a7d002f00e42e5821d11f50036014800d004e005c017801b02620a846538bd500d60ffc6528139097e155c01b835706be02ec51480d9012e012402c80470bba0374025808306aa319c549404b829a2f5402d8023090e18ec08d83a707561e4443588fb05d20172023cca5026200fc1508029008e020c02d802308820f941cb86d5128e27c40d94049994a04c400080290bde17c4041814d07520eac02486ad035e2f144f88bf6809303040fe8241035a06a40d0878504dd006e013800d000200a42fa85eb0bce177402c80830036153405188190d0e077409383e500f5006e00085e7010617ac02c802f002e009c00684bf0aae00dc05d8a29160a178412d804900361794426887f11ca22ec47b88670882017401f81a9046a1a9a00dc63110f2211c00d88e28093003400080170bba00bc013856f097e155c01b8a2914562ce42fd8b0502ee17ac2f385e900d20c5c1a0820d063217840418059083200a423b8053009620bc43e884b009222e2025c6c900961682029c00d002e12fc2ab803714522c140178027000217742b785e7010617ac02c841910f220ac45a8049108d012e12d8999151e210400dc2ed00350126176803f04d600a44d9891f15c606a40d28743152a110435586d70182021c1a386d3031d00be2c885ed17a9005e00b8591051a2f5200bc02702ae005c000802f17aa16c440c86870bd6179c53e8059010607e425181d6805f29f40174047826201640808855141a2192017c00d004e055c00b8001005e17ac2f385f9010607e430687430e8a1aac519895d006300a429489a514e500be000895d006a00bc2f78bea805f21ac02b85ef0eb1009e01e801992722f52006c0191936012c013802f12720032017ca7d011100364b18027001a008c00682a100320034013802f08c600c464d802900d6329c22080470a9a01c40b5404788820f940b684bf06ae2af435286d70df61c641248a4b061100c664d8130805f00641158af3000216e42da895d0bba1784173855709ea09340c240278002006449c801712ba17742f084bf06be13d42ab82e7049a1172006c0010b6e00f44b1800d08f60d0c0a4400d8002179c04185eb00b200f44b185e90032326c02584ed01120c3c013802f103621040068846805f00a4017876f1046227445088a3007e110424683a707ca182c3a187410dae1ad438e8add03ca014c367402f8052297a013c03d0002179c18780830bd601642f485f5001e1e242f28051109a22a44728537074e058c13b82df03aa085403a801d80a619da00cc00117aa17d401e85eb0bce16444b180a300b2020c1878006801b14fc422883f0882182c4e18064800f16c440c868703ae128c0934001801a2f54000800d194a0064013820107ee0fe4023801d001a001c014802f193600c409882a112c601ca017c83511f622fc4678b8d11ba10ec049808300b601ba013c047003a003400c8007005200bc02a8281050a04c402484e3004e016c49c82a102da01cc33a8ad916220944235807c80e7172c42d885d10ca05a442c4027804624e4150816d004d01be41a88fb117e233c34d89ee8093045c024822680ab006464d805480c3172c232816510b101560038019003a045c2f1804901aa089c62a875d013a0712024c35f04c900be0178c9b00920d7c25f404981aa01e43ae4047803200341c54001803200345ea80010bda04c201bc50f0aad007e2e58859103a217413c801e806324e400c4001803a003400c8007000200dc2e589b5006200e61858864806326d40184037906a23ec4da88bf0cca233c018c1990bba2f541b2835f183d000600e800d0032001c0148001006220d447d826b035227c438886b1048202ec06288cf0bba2f545618557037500c62e582a10c761894041805b10c1000600682a1001a2f540148019006227c438886b1035200740e48047001a001c000883504d6090405d80c5119e25142448bdf00b6056c2ab84be80030064018801d0392011c2e5881d005227c438886b104d6) (ReplayFast.packedGroup 6 0x2eda00cc003001e00241b98299001600042db84470be6005e4b38c2a8023000c00780111855004e1768c130ccd00460078003000200542f488db074e0eac2db800b08f6103c2f5889707de179c00480050b2a2eac115836506e602dc05988690f6a00360bd8b8f0231002e0018bd9000a000c000800f11ce1d4c0048339119a1e3401485e90bd6179c46d8897120e0ea41d583a700561d043a286b514662b740f280d10506066c2cc84c9001500260028003000200a40078007117a002400880148013000c5ec800d0012003c0018007117a001400085b70b6a17ac2f380ab08f6225c4838833081e0d9400b80670f6a13e45c78187032e22ac122884e8023179c483859500210026001800f1856000c00080410006003c000800917c6236a004c00317b20014001800f120e001c45e8595000200a4004801191ce1d541f08a068013003c00180010bd6225c2fa83a7000a004447c8551109e13b43c685b708f6103c1b284f3002e0d740f58b8f11560b7c28f87410e921a3432e800913b20ae400e401189da003c0018007117a00142ca80010b6e00a42808571021e236c00a85e7002211ec207836509e613d400b835d00262e3c127401383d6000c00780010bce241c2f588970bea0e9c1d580050b2a1e3400981e9003222ac08c82df0b9e002415c814a80331d945e04017800e00142ca812c802700a435b868d13ce1d0428340118bce241c46d859511ce0f8436c4007800a000c00085b7001e00440068bab055a23e45ec85b70bce259c0038906802300042db85b514020032003c75502a900160018001001e23fc00280070019001600780031856000400a85e9001e01441d383a90006179c48385eb112e23fc00288ab0f1a00a42b9801311f221a4008876505fe181c473875508c61dd40f5822107e2158442780171102006430a82d705060cfc15e8add021209fc1a086f5106605640584019801e000c3c687430e82279c35a80a1089d005e5fc89e4802300042db8365002100560018bd8802715cc2ba854b0eca0bfc019400d800630da002c00f0006001444b80030d260002002c00f0006000400282df01b5001e2af86ec800b003c0018005120e000c0208000800b000c0008be3000a182414c8319001e000c00088db0be6001c004868d0e82185423d8489092e2334582899f09b603bc0a389948013003c001878d053a0424085803a800f000c00782b510d10016001800f0012000c00788e70f1a0ea41d3848d0d421d0434686b515ba00140f28336800b000c007810b060221a2001c0010006001400385eb0bce020c02c800d007a17d40eb81270026147c3a187490d56197400b85b1149e005200bc9d9066500560ee859103c203ea006c03d0bea258c2f08a870a3a0774093825b0b620bb401040078002000c5ea80058b6e16d42b18a0080070004014800d000a020c001805b0bce0534011806b17aa006c00a8a7d194e110400b85cb08ca09e400c8007054100662ae8144802f000400280830bce006c098806b002a29f4653803f00b6008c2208bd50006053400685b50052233c435827300322b2c2ae8ca5002e12e436d8587069a1b9c1b4819d1715006600080050106179c00d8131002a29f4653886b04e600344678bd500b6008c001814d005201bc2a6808d12ca067428c8ca4802b000400280830bce006c098806b00b6008c001814d0bde0164006802900320a840b680150f22233c43588ad04da079c155824b0e42119c32e81e500d9006600080050106179c00c401b8002001404185e717aa016c01185ef00b2000c006828d14d6006c5338ca5003e233c34d84af1159006e00080050106179c5ea8a6b00b6008c035828d194e1104001814d001a18e40308bd50052044403740078c760cc2002c0050002001c00d80270bba00b401e85b712c611ec1f785e1081e0a140dc856e805b1774013801b007a00042f585e9000e0014304800d005229e45ee89630b9a18240ff860b0e861d244f3865d009a0c545f2856503b1009e0008005003617ac2808059007a17d44b185dd092a257404781270b62004c199851f1532276200dc13917aa01ac0038ca7000a0034014801b193604c401385cb0c52258c42c40278c12233c47d843b13de010c027817317a5006e0358007194e182400680290036233c47d802d13de05342448bd3162211ac22c401b97aa01ac0038ca7001a000401485cb10ba219432f840713de008c0a68489127217c42358044800f2a2c002c609001a00040028027003600f42f48a7d061e082c3a28a330e86279c355801b007a18240138001000a29f418785eb02ae00bc018895d0002006c2f58059007a00140ab85f5004e003440c8451013e18c4003402f800a006c01e8157001a00a4146849917ca17345f74027800a0004013801b80363292013c5b7007a11ec1f7840f0bc203dc5d88b0a800b0034000800510ea00dc006800510ea209c0008029118600bc01a803d0bd6009c46580590bc21ab428f81af113e0a24228895d08a900d60068005003621d2017c00d000a21d441387430d56006c013c777000217ac02c85e107520eac176825b047a08fc06080bd010a23244ae8450800b009c0068001005e00d401c80470bd6001402c88b305da125c2f0861504b61d0c3558666808f006c0174039805e000401bc5e90035))) (q (q (ReplayFast.packedGroup 3 0x7401286790e8607941418614803b003c0018015000220cc00488cd0bd2236c1d583a90bd6225c3c680be803716dc2da806306ca01dc5b484148033003c001883310d209cc01f8005000200542f38907001223342f488db092e0e9c1d583a90bd6225c008878d005200ac1f587430e82030c33e86990d6a079400c844f018e048408f4019874e0eac084810d020603f2008c003001e000435c800f0006004447c800b001223340028595000216dc00c80150bce11ec1f78907081e02dc615836306ca1ed445e8b8f06de22ac12782df0e19006600780030016002400083730036236c02080188037000c00085e915fe) (ReplayFast.packedGroup 2 0x179c46d8897120e125c00b884f000e22f40c488f9185621a42a8801311020634163891507ae034a009c2610025005e001800f0002005400585b70032005c45e401983920014001800f000200542f38907001223342f488db092e0e9c1d485eb112e002c23d80110b2a1e346158019049e006c5c787b50236)) (q (ReplayFast.packedGroup 1 0x17a42f585e708f60fbc055822b11b6225c20780b309e60eac1d383650019001e0088003001e002446680050b2a00042dc85b5005220cc00a85e90bd6) (ReplayFast.packedGroup 0 0x58007000a165400180010b6e003c5ec8c2b10d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543300 : (runProg 6 (evenMask 217) (s1543300,get4 s1543300 0) p1543300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h90 h106 h108 h123 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543300 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1144 71),(R u121 Z2104 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z312 71),Z4074,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1408,Z2371,Z3437⟩,⟨⟨(R Z578 u108 108),Z4163,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1571,Z2594,Z3764⟩,⟨(R u65 Z826 65),Z1789,(R Z2801 u117 117),Z3925⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4018,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1204,(R (R Z2194 u41 41) u59 59),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z402 65),Z4093,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1457,Z2410,Z3564⟩,⟨(R u6 Z651 6),Z1598,Z2647,Z3832⟩,⟨Z900,(R Z1849 u108 108),(R Z2884 u55 55),Z3945⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,(R (R Z1346 u25 25) u59 59),Z2241,Z3281⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,Z1492,Z2432,Z3615⟩,⟨(R u7 Z703 7),(R Z1637 u128 128),Z2663,Z3882⟩,⟨Z942,(R Z1952 u101 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4055 u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1378,(R Z2328 u101 101),Z3351⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,Z1539,(R u121 Z2516 121),Z3716⟩,⟨Z755,(R u106 Z1730 106),Z2686,Z3906⟩,⟨Z1001,Z2023,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1156 71),(R u106 Z2148 106),Z3211⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4078,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1419,Z2382,Z3462⟩,⟨⟨Z590,Z4167,Z590,Z590⟩,Z1578,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z847,Z1797,Z2840,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4023,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1257 121),(R (R Z2217 u108 108) u123 123),Z3268⟩,⟨⟨(R u65 Z412 65),Z4098,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1476 u85 85),Z2414,Z3574⟩,⟨(R u70 Z667 70),Z1610,Z2651,Z3858⟩,⟨Z907,(R u53 (R u37 Z1866 37) 53),Z2892,Z3949⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,Z1351,(R u37 Z2278 37),Z3317⟩,⟨⟨Z490,Z4126,Z490,Z490⟩,Z1516,Z2446,Z3619⟩,⟨(R u71 Z720 71),(R u37 (R u1 Z1647 1) 37),Z2667,Z3886⟩,⟨Z951,(R u7 Z1967 7),(R u58 (R u57 Z2951 57) 58),Z3968⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4060 u90 90),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1382,Z2345,Z3375⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,Z1544,(R u121 Z2529 121),Z3722⟩,⟨Z772,Z1746,Z2690,Z3910⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2042,(R u121 Z3137 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1170,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4083,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1423 u90 90),Z2388,Z3488⟩,⟨Z622,Z1583,Z2626,Z3792⟩,⟨Z870,Z1820,(R Z2855 u117 117),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1263 u90 90),(R Z2222 u123 123),Z3272⟩,⟨⟨Z433,Z4103,Z433,Z433⟩,(R Z1480 u85 85),Z2419,Z3579⟩,⟨(R u70 Z674 70),Z1615,Z2655,Z3862⟩,⟨Z924,(R u37 (R u6 Z1912 6) 37),(R Z2910 u128 128),Z3954⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4046,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1370 u123 123),Z2303,Z3321⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,(R Z1528 u90 90),Z2460,Z3642⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),Z2677,Z3898⟩,⟨Z975,(R u71 Z1993 71),Z3052,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4064,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1388,(R u106 Z2361 106),Z3384⟩,⟨⟨Z556,Z4150,Z556,Z556⟩,Z1550,Z2570,Z3737⟩,⟨Z781,Z1760,Z2698,Z3914⟩,⟨(R u70 Z1099 70),Z2059,(R u121 Z3150 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1178,Z2170,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u1 Z370 1),Z4088,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1428,Z2395,Z3510⟩,⟨(R Z630 u69 69),Z1587,(R Z2642 u123 123),Z3828⟩,⟨(R Z892 u90 90),Z1828,(R (R Z2880 u54 54) u55 55),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4032 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1322,Z2231,Z3276⟩,⟨⟨(R Z468 u90 90),Z4107,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1484,Z2424,Z3595⟩,⟨Z682,Z1625,Z2659,Z3874⟩,⟨Z933,(R u70 Z1947 70),(R u121 Z2941 121),Z3960⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4050 u90 90),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1374 u123 123),(R Z2324 u101 101),Z3335⟩,⟨⟨Z521,Z4136,Z521,Z521⟩,Z1535,(R Z2483 u108 108),Z3656⟩,⟨Z739,Z1696,Z2681,Z3902⟩,⟨Z992,(R u71 Z2004 71),(R u58 Z3068 58),Z3978⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4069,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1393,(R u106 Z2366 106),Z3425⟩,⟨⟨Z567,Z4155,Z567,Z567⟩,Z1564,(R Z2589 u122 122),Z3760⟩,⟨Z789,Z1778,Z2794,Z3920⟩,⟨(R Z1105 u85 85),(R u121 (R u106 Z2096 106) 121),Z3192,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1146 71),(R u121 Z2106 121),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z313 71),Z4075,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1409,(R u106 Z2372 106),Z3439⟩,⟨⟨(R Z579 u108 108),Z4164,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1573,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3776⟩,⟨(R u65 Z832 65),Z1794,(R Z2802 u117 117),Z3926⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4019,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1210,(R Z2195 u59 59),Z3265⟩,⟨⟨(R u65 Z405 65),Z4094,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1460,Z2411,Z3566⟩,⟨Z656,Z1604,Z2648,Z3847⟩,⟨Z902,(R Z1850 u108 108),(R Z2885 u54 54),Z3946⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,(R Z1347 u59 59),Z2242,Z3282⟩,⟨⟨Z481,Z4123,Z481,Z481⟩,Z1493,Z2433,Z3616⟩,⟨Z709,(R Z1638 u128 128),Z2664,Z3883⟩,⟨Z945,Z1958,(R u58 (R u57 Z2947 57) 58),Z3965⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4056 u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1379,Z2329,Z3353⟩,⟨⟨Z534,Z4141,Z534,Z534⟩,Z1540,(R u121 Z2522 121),Z3718⟩,⟨Z758,(R u106 Z1733 106),Z2687,(R Z3907 u90 90)⟩,⟨Z1003,Z2025,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1158 u85 85),(R u106 Z2152 106),(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4080,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1420,Z2383,Z3463⟩,⟨Z596,Z1579,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3787⟩,⟨Z856,Z1798,Z2841,Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4024,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1258 121),(R (R Z2219 u108 108) u123 123),Z3269⟩,⟨⟨Z417,Z4099,Z417,Z417⟩,Z1477,Z2415,Z3575⟩,⟨(R u70 Z668 70),Z1612,Z2652,Z3859⟩,⟨Z911,(R u53 (R u37 Z1869 37) 53),Z2897,Z3950⟩⟩,⟨⟨⟨Z190,Z4042,Z190,Z190⟩,Z1354,(R u37 Z2285 37),Z3318⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1517,Z2456,Z3620⟩,⟨(R u71 Z721 71),(R u37 (R u1 Z1653 1) 37),Z2674,Z3895⟩,⟨Z961,(R u37 (R u7 Z1971 7) 37),(R u58 (R u57 Z2953 57) 58),Z3971⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4061 u90 90),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1383,(R u106 Z2356 106),Z3376⟩,⟨⟨Z552,Z4146,Z552,Z552⟩,Z1546,(R Z2537 u117 117),Z3724⟩,⟨Z775,Z1748,Z2691,Z3911⟩,⟨Z1057,Z2048,(R u121 Z3138 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1172,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4084,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1424 u90 90),Z2389,Z3501⟩,⟨Z625,Z1584,Z2627,Z3823⟩,⟨Z875,Z1823,(R Z2856 u117 117),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u58 Z1287 58),Z2228,Z3273⟩,⟨⟨(R u106 Z451 106),Z4104,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1481,Z2420,Z3589⟩,⟨(R u70 Z676 70),Z1618,Z2656,Z3863⟩,⟨Z926,(R u37 (R u6 Z1914 6) 37),(R Z2911 u128 128),Z3955⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4047,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1371 u123 123),Z2305,Z3322⟩,⟨⟨Z513,Z4132,Z513,Z513⟩,(R Z1529 u90 90),Z2461,Z3645⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),Z2678,Z3899⟩,⟨Z976,(R u71 Z1994 71),(R u58 Z3064 58),Z3975⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4065,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1389,(R u106 Z2362 106),Z3385⟩,⟨⟨Z559,Z4151,Z559,Z559⟩,Z1553,Z2579,Z3739⟩,⟨Z784,Z1763,Z2790,Z3915⟩,⟨(R u70 Z1100 70),Z2060,(R Z3155 u117 117),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,Z1181,(R (R Z2191 u41 41) u59 59),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4089,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u21 Z1430 21),Z2398,Z3512⟩,⟨Z633,Z1590,(R Z2644 u123 123),Z3829⟩,⟨(R Z897 u90 90),Z1837,(R (R Z2881 u54 54) u55 55),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1339,Z2232,Z3278⟩,⟨⟨Z474,Z4109,Z474,Z474⟩,Z1485,Z2425,Z3596⟩,⟨(R u7 Z691 7),Z1630,Z2660,Z3875⟩,⟨Z935,(R u70 Z1949 70),(R u121 Z2942 121),Z3961⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4051 u90 90),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1375,Z2325,Z3337⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,Z1536,(R (R Z2484 u108 108) u128 128),Z3658⟩,⟨Z745,(R Z1718 u42 42),Z2682,Z3903⟩,⟨Z998,Z2011,(R Z3077 u59 59),Z3979⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4070,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1394,(R u106 Z2367 106),Z3432⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,Z1567,(R Z2591 u122 122),Z3761⟩,⟨Z792,Z1780,Z2796,Z3922⟩,⟨(R u7 Z1116 7),(R u121 (R u106 Z2098 106) 121),Z3194,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1153 71),(R u121 Z2107 121),(R Z3209 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4076,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1410,(R u106 Z2374 106),Z3452⟩,⟨⟨Z580,Z4165,Z580,Z580⟩,Z1575,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3778⟩,⟨(R Z840 u85 85),Z1795,(R Z2803 u117 117),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1214,(R (R Z2196 u41 41) u59 59),Z3266⟩,⟨⟨(R u65 Z408 65),Z4095,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1466,Z2412,Z3568⟩,⟨(R u70 Z661 70),Z1608,Z2649,Z3849⟩,⟨Z903,(R Z1851 u108 108),Z2886,(R Z3947 u90 90)⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R (R Z1348 u25 25) u59 59),Z2243,Z3283⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,Z1494,Z2434,Z3617⟩,⟨(R u71 Z714 71),(R Z1639 u128 128),Z2665,Z3884⟩,⟨Z947,(R u37 (R u7 Z1962 7) 37),(R u58 (R u57 Z2948 57) 58),Z3966⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4057 u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1380,Z2332,Z3372⟩,⟨⟨Z536,Z4143,Z536,Z536⟩,Z1541,(R u121 Z2523 121),Z3719⟩,⟨Z760,(R u106 Z1736 106),Z2688,(R Z3908 u90 90)⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2028,(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1163,(R u106 Z2161 106),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4081,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1421,Z2385,Z3467⟩,⟨Z599,Z1581,Z2623,Z3789⟩,⟨Z858,Z1799,Z2849,Z3933⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u121 Z1260 121),(R (R Z2220 u108 108) u123 123),Z3270⟩,⟨⟨Z421,Z4100,Z421,Z421⟩,(R Z1478 u85 85),Z2416,Z3577⟩,⟨(R u70 Z670 70),Z1613,Z2653,Z3860⟩,⟨Z913,Z1905,(R Z2907 u128 128),Z3952⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4044,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1356,(R u37 Z2291 37),Z3319⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,Z1522,Z2458,Z3632⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2675,Z3896⟩,⟨Z973,(R u7 Z1976 7),(R u58 (R u57 Z2955 57) 58),Z3972⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4062 u90 90),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1386,Z2358,Z3380⟩,⟨⟨Z553,Z4147,Z553,Z553⟩,Z1547,Z2541,Z3733⟩,⟨Z777,Z1751,Z2693,Z3912⟩,⟨(R u70 Z1095 70),Z2049,(R u121 Z3143 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,(R (R u106 Z2168 106) u122 122),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4086,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1425 u90 90),Z2390,Z3508⟩,⟨(R Z627 u69 69),Z1585,Z2630,Z3826⟩,⟨Z878,Z1824,Z2859,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u58 Z1289 58),Z2229,Z3274⟩,⟨⟨(R u106 Z454 106),Z4105,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1482,Z2421,Z3591⟩,⟨(R u70 Z677 70),Z1619,Z2657,Z3866⟩,⟨Z928,(R u70 Z1944 70),(R u121 Z2939 121),Z3956⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4048 u90 90),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1372 u123 123),Z2306,Z3331⟩,⟨⟨Z516,Z4133,Z516,Z516⟩,(R Z1530 u90 90),Z2465,Z3652⟩,⟨(R u71 Z730 71),(R Z1687 u101 101),Z2679,Z3900⟩,⟨Z977,(R u71 Z2002 71),(R u58 Z3066 58),Z3976⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4067,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1390,Z2363,Z3386⟩,⟨⟨Z561,Z4152,Z561,Z561⟩,Z1562,Z2583,Z3741⟩,⟨Z786,Z1772,Z2791,Z3916⟩,⟨(R u70 Z1102 70),Z2061,Z3158,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4016 u90 90),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1194,(R Z2192 u41 41),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z396 65),Z4090,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1451 u25 25) u61 61),Z2399,Z3514⟩,⟨(R u6 Z647 6),Z1595,(R Z2645 u123 123),Z3830⟩,⟨Z898,(R Z1847 u108 108),(R (R Z2882 u54 54) u55 55),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2233,Z3279⟩,⟨⟨Z477,Z4110,Z477,Z477⟩,Z1487,Z2427,Z3613⟩,⟨(R u7 Z694 7),Z1634,Z2661,Z3880⟩,⟨Z937,(R u70 Z1950 70),(R u121 Z2943 121),Z3962⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4053 u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1376,(R Z2326 u101 101),Z3339⟩,⟨⟨Z526,Z4138,Z526,Z526⟩,Z1537,(R (R Z2486 u108 108) u128 128),Z3660⟩,⟨Z746,(R u106 Z1721 106),Z2684,Z3904⟩,⟨Z999,Z2019,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z3980⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4071,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1395,(R u106 Z2368 106),Z3434⟩,⟨⟨(R Z575 u108 108),Z4157,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1569,(R Z2592 u122 122),Z3762⟩,⟨(R u21 (R u1 Z798 1) 21),Z1783,Z2797,Z3923⟩,⟨(R u7 Z1127 7),(R u121 (R u106 Z2100 106) 121),Z3204,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1155 71),(R u121 Z2109 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4077,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1411,Z2379,Z3458⟩,⟨⟨Z584,Z4166,Z584,Z584⟩,Z1576,(R (R Z2618 u49 49) u59 59),Z3784⟩,⟨Z845,Z1796,Z2837,Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4022,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1255 121),Z2214,Z3267⟩,⟨⟨(R u65 Z411 65),Z4096,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1475 u85 85),Z2413,Z3572⟩,⟨(R u70 Z664 70),Z1609,Z2650,Z3854⟩,⟨Z905,(R u53 (R u37 Z1860 37) 53),Z2891,(R Z3948 u90 90)⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,Z1349,Z2276,Z3284⟩,⟨⟨Z487,Z4125,Z487,Z487⟩,Z1511,Z2435,Z3618⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),Z2666,Z3885⟩,⟨Z950,(R u7 Z1965 7),(R u58 (R u57 Z2950 57) 58),Z3967⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4059 u90 90),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1381,Z2333,Z3373⟩,⟨⟨Z537,Z4144,Z537,Z537⟩,Z1543,(R u121 Z2528 121),Z3721⟩,⟨Z761,Z1742,Z2689,Z3909⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2033,(R u121 Z3132 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1168,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4082,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1422 u90 90),Z2386,Z3472⟩,⟨Z616,Z1582,Z2624,Z3791⟩,⟨Z860,Z1817,Z2850,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1261 121),(R (R Z2221 u108 108) u123 123),Z3271⟩,⟨⟨Z427,Z4101,Z427,Z427⟩,(R Z1479 u85 85),Z2418,Z3578⟩,⟨(R u70 Z673 70),Z1614,Z2654,Z3861⟩,⟨Z916,(R u37 (R u6 Z1909 6) 37),(R Z2909 u128 128),Z3953⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4045,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1360,(R (R Z2299 u41 41) u61 61),Z3320⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,Z1523,Z2459,Z3641⟩,⟨(R u71 Z726 71),(R u65 Z1676 65),Z2676,Z3897⟩,⟨Z974,(R u71 Z1991 71),(R u58 (R Z2972 u42 42) 58),Z3973⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4063,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1387,(R u106 Z2360 106),Z3382⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1549,(R (R Z2564 u49 49) u54 54),Z3735⟩,⟨Z778,Z1754,Z2696,Z3913⟩,⟨(R u70 Z1097 70),Z2054,(R u121 Z3144 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1176,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3251⟩,⟨⟨Z368,Z4087,Z368,Z368⟩,(R Z1427 u90 90),Z2394,Z3509⟩,⟨(R Z628 u69 69),Z1586,(R Z2641 u123 123),Z3827⟩,⟨Z884,Z1825,Z2878,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4031,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1290 u25 25),Z2230,Z3275⟩,⟨⟨(R u106 Z460 106),Z4106,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1483,Z2422,Z3593⟩,⟨(R u70 Z679 70),Z1621,Z2658,Z3868⟩,⟨Z931,(R u70 Z1946 70),(R u121 Z2940 121),Z3959⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4049 u90 90),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1373 u123 123),(R Z2323 u101 101),Z3333⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,Z1534,(R (R Z2482 u108 108) u128 128),Z3654⟩,⟨(R u71 Z732 71),Z1693,Z2680,Z3901⟩,⟨Z979,(R u71 Z2003 71),(R u58 Z3067 58),Z3977⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4068,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1392,Z2365,Z3405⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,Z1563,(R Z2588 u122 122),Z3758⟩,⟨Z787,Z1774,Z2793,Z3919⟩,⟨(R u70 Z1103 70),(R u121 (R u106 Z2093 106) 121),(R (R Z3182 u54 54) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4017,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1200,(R (R Z2193 u41 41) u59 59),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z399 65),Z4092,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1455,Z2409,Z3515⟩,⟨(R u6 Z648 6),Z1597,(R Z2646 u123 123),Z3831⟩,⟨Z899,Z1848,(R (R Z2883 u54 54) u55 55),Z3944⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,(R (R Z1345 u25 25) u59 59),Z2240,Z3280⟩,⟨⟨Z478,Z4111,Z478,Z478⟩,Z1488,Z2430,Z3614⟩,⟨(R u7 Z700 7),(R Z1635 u128 128),Z2662,Z3881⟩,⟨Z939,(R u70 Z1951 70),(R u121 Z2944 121),Z3963⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4054 u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1377,(R Z2327 u101 101),Z3341⟩,⟨⟨Z527,Z4139,Z527,Z527⟩,Z1538,(R (R Z2487 u108 108) u128 128),Z3689⟩,⟨Z749,(R u106 Z1727 106),Z2685,Z3905⟩,⟨Z1000,Z2022,(R (R (R Z3100 u122 122) u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4073,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1407,Z2369,Z3436⟩,⟨⟨(R Z577 u108 108),Z4162,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1570,(R Z2593 u122 122),Z3763⟩,⟨(R u65 Z821 65),Z1786,(R Z2800 u117 117),Z3924⟩,⟨(R u71 Z1142 71),(R u121 Z2102 121),(R (R Z3205 u122 122) u128 128),Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543300 ok1543300)
