import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2470804 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17114816731) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 12483338298) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 1558297154291458074)) (node (node (lf 1695903) (lf 70926084087873) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 14362001425) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 84626873552489231146975240) (lf 3473689) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366442500260) (lf 119859653066816) (lf 103366442500260) (lf 103366442500260)) (lf 5436448843) (lf 66527500755017)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 14832836757) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 141304224653501) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 68725987057741)) (node (node (lf 1234000593027235859) (lf 141304224555201) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 106390194929469984315408416)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 1540282755446259734) (lf 17114718415))) (node (node (node (lf 110512261243017) (lf 141304358985967) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 12885426183) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728433) (lf 16980353229)) (node (node (lf 10537345173) (lf 3326211) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446957) (lf 109962437656616) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3391803) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023593) (lf 139653010145376) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 137454927315114)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (lf 12953559197) (lf 66526426882073) (lf 132507192074449))) (node (node (node (lf 1679493) (lf 70927023841345) (lf 1679493) (lf 1679493)) (node (lf 11745452195) (lf 16912449543) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3244303) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (lf 8560262142083443753096) (lf 1612345848116068390)) (node (node (lf 14832378013) (lf 3342663) (lf 14832378013) (lf 14832378013)) (lf 12416524441) (lf 62127843418185) (lf 1941677)) (node (node (lf 11342749859) (lf 3441023) (lf 11342749859) (lf 11342749859)) (lf 34638576148511) (lf 16711950553) (lf 8120901689)))) (node (node (node (node (lf 1204359) (lf 16846119099) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 14362001413) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 139273) (lf 141304359002305) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 15033171985) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 84628054252200188107210760) (lf 3277083) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103366442385556) (lf 136352327729216) (lf 103366442385556) (lf 103366442385556)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 10671579287) (lf 3440987) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 14765719700) (lf 16175194343))) (node (node (node (lf 1105927) (lf 1153060609606910140) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 139271) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268019740704) (lf 139103322218715)) (node (node (lf 10403111059) (lf 141303419248833) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 109961363914776) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3506473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552530070) (lf 138552827412566) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 16712016073)) (node (node (lf 87046201075363972919820304) (lf 3309933) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311901) (lf 122609976533143) (lf 9372026984762097385646))) (node (node (node (lf 237585) (lf 141304358887615) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 14362001415) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 126455112319016) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 15906709669)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 139653412798566) (lf 12416639145) (lf 12416639145)) (lf 14966972619) (lf 137454927036586)) (node (node (lf 1306066984232058915) (lf 3473785) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 16980091053) (lf 66526426767385) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 70927023743073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 10200743953) (lf 1417261) (lf 1417261)) (lf 13490495683) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3358995) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (lf 1486230763086635074) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3457353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 101553901350691461298487312) (lf 16175177933)) (node (node (lf 11611218085) (lf 1105925) (lf 11611218085) (lf 11611218085)) (lf 69823216672815) (lf 16711884953) (lf 141303956054201)))) (node (node (node (node (lf 1597587) (lf 8389369917) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 1126020867820175514)) (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 88520954912905) (lf 3211553) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835849238) (lf 119860189937736) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315628109) (lf 16712016103)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 7010609527555859234970) (lf 1761367) (lf 140203907735783))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 10200743943) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389105) (lf 14832853149)) (node (node (lf 1220629) (lf 9482770506746634698944) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3178801) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 123705863938201) (lf 3342703) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 999917878962077846) (lf 62129722499121))) (node (node (node (lf 368669) (lf 1153061709118554302) (lf 368669) (lf 368669)) (node (lf 1342097980676988962) (lf 15033171975) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 15839592612)) (node (node (lf 6241394717) (lf 3473729) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719513) (lf 138555109113976) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 1639371844329504812)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 14564384921) (lf 9445818464106941382832))) (node (node (node (lf 9961593105864873607174) (lf 70926889590881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 12214255633) (lf 3288703013) (lf 3288703013)) (lf 1614019) (lf 140202833862871)) (node (node (lf 6715326495144419672198) (lf 3227925) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416606373) (lf 123157785346106) (lf 12416606373) (lf 12416606373)) (lf 13758980291) (lf 130857454854310)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 132505178579145) (lf 16980484301)) (node (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 136903761928345) (lf 140754200232120)))) (node (node (node (node (lf 73733) (lf 141304224768189) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 16107044869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 68725987057755)) (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 106390194929471084095537232)) (node (node (lf 7969822190145161576596) (lf 3195173) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835849238) (lf 136352864600136) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 132506789404873)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (lf 9224218816401005428890) (lf 12617996333166656798742) (lf 140203907735727))) (node (node (node (lf 1630343) (lf 1720445434923302974) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 12214255623) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 16980386013)) (node (node (lf 10268876947) (lf 3187075) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688745) (lf 139648178307096) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527523827993837576) (lf 123709622460577)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772715033) (lf 126458870415456) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 16040960203)) (node (node (lf 8264866511433774596240) (lf 3482023) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091067) (lf 66526963769431) (lf 111225898279995991730552880))) (node (node (node (lf 1417361) (lf 2105473) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 16107044871) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 117659958689846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 53331750412361) (lf 16175177933)) (node (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 136903762043081) (lf 1024121))) (node (node (node (lf 1302663) (lf 70926889394241) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 12885426193) (lf 11879686315) (lf 11879686315)) (lf 1679557) (lf 122610245099727)) (node (node (lf 7896026205551422750854) (lf 3277079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12013838485) (lf 138550948364346) (lf 12013838485) (lf 12013838485)) (lf 14698537163) (lf 1908841)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 8855378520966094717072) (lf 62129856897103)) (node (node (lf 30239724216359) (lf 11275378728) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 52233044189211) (lf 2072827))))) (node (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12885991488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 1558296054712582170)) (node (node (lf 1695919) (lf 141304359002361) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 14362484822) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 84628054144109948558278664) (lf 3490073) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103366442500244) (lf 123158187999296) (lf 103366442500244) (lf 103366442500244)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 10805829783) (lf 3490135) (lf 10805829783) (lf 10805829783)) (lf 138001528627387) (lf 14564237461) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 141304224522429) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 16912523388) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228421268288241712) (lf 68725987057693)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 100065759117336) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3375401) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 126458199326806) (lf 105015642841239) (lf 105015642841239)) (lf 15906480325) (lf 16712081641)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 122610110881991) (lf 17114718383))) (node (node (node (lf 6198790635083801870468) (lf 141304358985951) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 12886007872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 16980353181)) (node (node (lf 10537345173) (lf 3350935) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3440955) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023577) (lf 131956831289446) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 130857723052202)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (lf 16980123837) (lf 66526963769417) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 70927023808625) (lf 1417373) (lf 1417373)) (node (lf 12550791339) (lf 16912539772) (lf 12550791339) (lf 12550791339)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 3260687) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3375433) (lf 12684861589) (lf 12684861589)) (lf 16711622825) (lf 62128917192781) (lf 16980484301)) (node (node (lf 11611185315) (lf 3473791) (lf 11611185315) (lf 11611185315)) (lf 69823216705591) (lf 15101272217) (lf 13872528070709319761976)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 14362386518) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 1126021967399051466)) (node (node (lf 270353) (lf 141304358969585) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 15033573472) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 9371954918371161194654)) (node (node (lf 84628054252200188107194376) (lf 3359007) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 62129453998121)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 14497120404) (lf 17114734831))) (node (node (node (lf 73735) (lf 1153060609606779068) (lf 73735) (lf 73735)) (node (lf 89464347790445215167578120) (lf 1187847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228420168508112928) (lf 123709890977949)) (node (node (lf 12013723795) (lf 9482770506747171700960) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 3522857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828762948696850582) (lf 139652339056726) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465227) (lf 16712016041)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (lf 11658900734477227884572) (lf 122060287959238) (lf 1974385))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 14362402902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 53332690034767)) (node (node (lf 30238247673875) (lf 3547567) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783081) (lf 131952670539816) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 15637979301)) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 12416639129) (lf 136355548954736) (lf 12416639129) (lf 12416639129)) (lf 16040714443) (lf 1941613)) (node (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (lf 16980091037) (lf 15101272279) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 70927023743041) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 10201735192) (lf 3288703019) (lf 3288703019)) (lf 13490495683) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3391763) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 109963645616186) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 1302559) (lf 3490121) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 123709085573321) (lf 16175177901)) (node (node (lf 11611218085) (lf 1089543) (lf 11611218085) (lf 11611218085)) (lf 69823216672799) (lf 136904298930377) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 68726792364093) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 15033475168) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 1126021967331803290)) (node (node (lf 1319057) (lf 141304358904001) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 1843297)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103861798) (lf 123158724870216) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027432139) (lf 15638257865)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 9224227824150620029098) (lf 52232775721031) (lf 132507192058063))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 10201653272) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389089) (lf 139103053766861)) (node (node (lf 1243008891726479364) (lf 9482770504547611443392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877828) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3309873) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558569) (lf 136354072559706) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 3375473) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 122060220711062) (lf 62129454063665))) (node (node (node (lf 630813) (lf 1153061709118423230) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 15033491552) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 102266795671606) (lf 132504104607917) (lf 132504104607917)) (lf 119310502109321) (lf 15570862244)) (node (node (lf 4093878293) (lf 3506497) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 1639378441399271468)) (node (node (lf 12013854883) (lf 3391869) (lf 12013854883) (lf 12013854883)) (lf 35738356244527) (lf 123709622509769) (lf 9445818463007429755056))) (node (node (node (lf 1302673) (lf 70926889590849) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 12215001142) (lf 7315267629) (lf 7315267629)) (lf 13758963909) (lf 123710025162911)) (node (node (lf 7895918115861830975622) (lf 3277077) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416606357) (lf 126456320278586) (lf 12416606357) (lf 12416606357)) (lf 14698520779) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 132506252353741) (lf 16980484269)) (node (node (lf 25841275035683) (lf 1187973) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117051) (lf 9150593986187843141784) (lf 136904768684216)))) (node (node (node (node (lf 172037) (lf 139105067180253) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 16107217008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260921) (lf 53332555816989)) (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 16912621692) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 106390194929471084095537184)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973036613654) (lf 138551887888456) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (lf 9224227823600260169882) (lf 1540282755513507862) (lf 17114718439))) (node (node (node (lf 1122313) (lf 14093889002892771967038) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 12214919222) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 15101304989)) (node (node (lf 10537312403) (lf 3195139) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 100066832859176) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3473719) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136297) (lf 131956428636256) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 16846266571)) (node (node (lf 8265006124671624773776) (lf 3506545) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021037) (lf 53332287348761) (lf 111225898279994892218925104))) (node (node (node (lf 1679505) (lf 70927023841401) (lf 1679505) (lf 1679505)) (node (lf 11611234467) (lf 16107233392) (lf 11611234467) (lf 11611234467)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 119858981978166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (lf 12953526441) (lf 62127843434569) (lf 16175177901)) (node (node (lf 1315075282931302404) (lf 3359103) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 69823350956087) (lf 119311441666201) (lf 2039929))) (node (node (node (lf 1433735) (lf 70926621089889) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 12886089792) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 140202699612375)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 12685090981) (lf 139650460008506) (lf 12685090981) (lf 12685090981)) (lf 14698504387) (lf 66528037642343)) (node (node (lf 6375596055) (lf 3359063) (lf 6375596055) (lf 6375596055)) (lf 1414163272302936090) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 56628003282983) (lf 12214255621) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 51133398212635) (lf 16980599003))))) (node (node (node (node (node (lf 1335429) (lf 2056411) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 13422362629) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 141304359002353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 14630469649) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 84628054252200188107210772) (lf 3522841) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167016476820) (lf 126456722931776) (lf 101167016476820) (lf 101167016476820)) (lf 7315497035) (lf 57731273269289)) (node (node (lf 12819112095) (lf 3539287) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 14832672917) (lf 13503584177088541343790))) (node (node (node (lf 1351813) (lf 139104127525053) (lf 1351813) (lf 1351813)) (node (lf 57727112241161) (lf 17046683653) (lf 57727112241161) (lf 57727112241161)) (lf 96718788228421268288241696) (lf 15101305051)) (node (node (lf 10403094675) (lf 141303956250817) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 102264782405656) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3424553) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 16175145161)) (node (node (lf 87045020344130017658339344) (lf 3539303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 7379382255801213173892) (lf 141304358985919) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 9298167940976811278492)) (node (node (lf 1253525) (lf 3449251) (lf 1253525) (lf 1253525)) (node (lf 91882494649641645491191824) (lf 119858042454056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 1126030764565676202)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 53332287234073) (lf 141303419347121))) (node (node (node (lf 1679517) (lf 70927023808609) (lf 1679517) (lf 1679517)) (node (lf 12550758563) (lf 17046683655) (lf 12550758563) (lf 12550758563)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3293455) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (lf 50032947060803) (lf 1612349146650951718)) (node (node (lf 14832345237) (lf 3408201) (lf 14832345237) (lf 14832345237)) (lf 16711622809) (lf 62128917192777) (lf 16980484269)) (node (node (lf 11611185315) (lf 3506559) (lf 11611185315) (lf 11611185315)) (lf 69823216705583) (lf 16711885001) (lf 141303956185305)))) (node (node (node (node (lf 1597575) (lf 8658067517) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 14630469637) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 1126021967399051418)) (node (node (lf 401425) (lf 141304358969569) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 15435874321) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3440927) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 139650862661696) (lf 31339772698647) (lf 31339772698647)) (lf 6241755205) (lf 66527500509225)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 14765555860) (lf 16175194319))) (node (node (node (lf 188423) (lf 1139548160517701820) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 1105937) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421881) (lf 14832853197)) (node (node (lf 12013756563) (lf 9482770506747171700928) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 48933703852103) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3195179) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552431766) (lf 123159932829786) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 15638012073)) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (lf 12953559227) (lf 122060287959190) (lf 62129856913489))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 14630469639) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 69825498701915)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 136350717116456) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 15906414757)) (node (node (lf 4093878299) (lf 3408193) (lf 4093878299) (lf 4093878299)) (node (lf 16711622839) (lf 138554572243056) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 68727060930637)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 14564384969) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 70927023611969) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 118209782145171) (lf 3178773) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (lf 13893214411) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3539273) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 1384613) (lf 1106053) (lf 1384613) (lf 1384613)) (lf 96111964126363120197550110) (lf 123709622395033) (lf 140754200363224)))) (node (node (node (node (lf 873787397950718084) (lf 14020102025498287898684) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 15435874309) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 1450129) (lf 141304358772929) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 3359011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396149973103861782) (lf 126457259802696) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 13758980293) (lf 15638257833)) (node (node (lf 8191210140627843104918) (lf 3473761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029082) (lf 52232641372183) (lf 132507192058031))) (node (node (node (lf 1237127) (lf 1720445434923434078) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 11274616839) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 9482761497348356702400) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 99135164195684672269221896) (lf 141302345474209)) (node (node (lf 120407060603027) (lf 3359031) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558553) (lf 138553095848026) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 9150666052579047833768)) (node (node (lf 123708011454617) (lf 3441009) (lf 123708011454617) (lf 123708011454617)) (lf 12685107373) (lf 1777753) (lf 111225898279995991999184976))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 15435874311) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 69825498701903)) (node (node (lf 47830836371475) (lf 3244301) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607913) (lf 105565330604086) (lf 132504104607913) (lf 132504104607913)) (lf 128107668971721) (lf 15839297700)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 101717107875993) (lf 139654889193596) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 1974509)) (node (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 35738356244511) (lf 136904298930391) (lf 2056371))) (node (node (node (lf 1433745) (lf 70926889525345) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 13758963909) (lf 140202833862863)) (node (node (lf 7896026202252887867526) (lf 3162391) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685041829) (lf 131953878499386) (lf 12685041829) (lf 12685041829)) (lf 120410416439491) (lf 127558852591782)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (lf 1414164371881812010) (lf 132506252353737) (lf 1957999)) (node (node (lf 30239321546787) (lf 10200743941) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 1794139) (lf 1153058409375531192)))) (node (node (node (node (lf 303109) (lf 139105067049149) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356228129) (lf 68725718605901)) (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 17046683665) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 106390194929471084095471648)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091763) (lf 139651399532616) (lf 105015777091763) (lf 105015777091763)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 35736342732825) (lf 3359079) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 1540279456911376406) (lf 16040911055))) (node (node (node (lf 40134926082057) (lf 14093889002892771967038) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 12482723847) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 139103322218701)) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3506487) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 16846266539)) (node (node (lf 8265006124671624741008) (lf 3539313) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021021) (lf 66526426882121) (lf 141303419363565))) (node (node (node (lf 1286277) (lf 70927023841393) (lf 1286277) (lf 1286277)) (node (lf 12550774955) (lf 16643981319) (lf 12550774955) (lf 12550774955)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 84023517546408279781031942) (lf 3162383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 123157516910646) (lf 1499315) (lf 1499315)) (lf 8560262138234951729288) (lf 1612349146718330950)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (lf 12953526425) (lf 62128917192783) (lf 2072813)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 136903762043033) (lf 8658034777))) (node (node (node (lf 1695879) (lf 70926621089857) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 13422362641) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 18143619768329) (lf 3408153) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416491669) (lf 109964048269376) (lf 12416491669) (lf 12416491669)) (lf 981897982156300482) (lf 62129454243913)) (node (node (lf 6375858207) (lf 3408215) (lf 6375858207) (lf 6375858207)) (lf 1414164371814563866) (lf 8855446076609906933904) (lf 69826572574799)) (node (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 52232909840411) (lf 16980598971))))) (node (node (node (node (node (lf 1597573) (lf 2056379) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 13422862408) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 138003676373211)) (node (node (lf 1187857) (lf 141304359002337) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 14630920282) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366039732372) (lf 131954281152576) (lf 103366039732372) (lf 103366039732372)) (lf 5436448837) (lf 66528037642313)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 14765719748) (lf 13503584176538181550126))) (node (node (node (lf 1613957) (lf 1153060609606910172) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 17046741118) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228421268288176160) (lf 123709890977997)) (node (node (lf 12013707411) (lf 141303956119745) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 105563317338136) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3457321) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 136353804124246) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 16175145129)) (node (node (lf 87046200935750735069642768) (lf 3244397) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 119311441649815) (lf 140203773452463))) (node (node (node (lf 7379454313395251101828) (lf 141304358887647) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 13422878792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 1826911)) (node (node (lf 1286293) (lf 3482023) (lf 1286293) (lf 1286293)) (node (lf 106114751783085) (lf 123156577386536) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 15906709701)) (node (node (lf 981886983818403986) (lf 3277119) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526455) (lf 138553901154406) (lf 12953526455) (lf 12953526455)) (lf 13893198023) (lf 137454792818858)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 66526963769369) (lf 141303419314385))) (node (node (node (lf 1679533) (lf 70927023808577) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 17046757502) (lf 837765199746654370) (lf 837765199746654370)) (lf 1459208065340948484) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3326223) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 139650191573046) (lf 12282388643) (lf 12282388643)) (lf 50033081278531) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 101553310987325458780586000) (lf 16980517101)) (node (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (lf 69823216705567) (lf 14564270233) (lf 141303956185273)))) (node (node (node (node (lf 1335443) (lf 8389500989) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 14630821978) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 9224371956933029609626)) (node (node (lf 663569) (lf 141304358969537) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 15436226662) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (lf 7315497029) (lf 16175145191)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 120960776175764) (lf 16175194287))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 1187975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197744829) (lf 16980353243)) (node (node (lf 801725406134829203) (lf 9482770506747171569856) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 57729796874311) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (node (lf 855784546461073558) (lf 126458467762266) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 3309935) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 118761685827734) (lf 62129856716849))) (node (node (node (lf 630789) (lf 1153061709118554334) (lf 630789) (lf 630789)) (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 53332690034719)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 15839592644)) (node (node (lf 4093911069) (lf 3440961) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719529) (lf 139654083887216) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 68727060930605)) (node (node (lf 12013838499) (lf 3187075) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 16711885015) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 70926889590897) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 123710025162959)) (node (node (lf 118209782210711) (lf 3195157) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685090995) (lf 119859250413626) (lf 12685090995) (lf 12685090995)) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 1417381) (lf 1187845) (lf 1417381) (lf 1417381)) (lf 106115691405487) (lf 136904298930329) (lf 140754200363192)))) (node (node (node (node (lf 1089541) (lf 141304224768221) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 15436128358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396146674501730326) (lf 131954818023496) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (lf 9224227824150619963546) (lf 1540282755513507910) (lf 140203907735759))) (node (node (node (lf 1368199) (lf 1720445434923434046) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 11275395112) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 15101305037)) (node (node (lf 10268876947) (lf 3162371) (lf 10268876947) (lf 10268876947)) (node (lf 35737416622121) (lf 138548666662936) (lf 35737416622121) (lf 35737416622121)) (lf 99135754491495030974873608) (lf 141302345441489)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023607) (lf 139652607492186) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 16846282989)) (node (node (lf 7084274890716363292816) (lf 3457393) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12685107357) (lf 53332287348809) (lf 111225898279995991999184944))) (node (node (node (lf 1286289) (lf 1148555359906676926) (lf 1286289) (lf 1286289)) (node (lf 11745468587) (lf 15436144742) (lf 11745468587) (lf 11745468587)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 109963377180726) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 129757942939812)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 53331750412365) (lf 16980517101)) (node (node (lf 801734203301724323) (lf 3441021) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823350956091) (lf 123709622509721) (lf 2048178))) (node (node (node (lf 1695889) (lf 70926889525313) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 1646789) (lf 140202833862815)) (node (node (lf 7896026205551489900678) (lf 3211543) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685041813) (lf 136351925076026) (lf 12685041813) (lf 12685041813)) (lf 13893198019) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3211601) (lf 4228112411) (lf 4228112411)) (lf 1414164371881811994) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 56627600613411) (lf 10201636888) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 52233044189259) (lf 17114833147)))) (node (node (node (node (lf 565253) (lf 141304224653533) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356162593) (lf 68725718605853)) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 17046839422) (lf 7449600047) (lf 7449600047)) (lf 127008023109831) (lf 106390194929471083827036192)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 119861129461846) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 12617996333166656798742) (lf 16040911023))) (node (node (node (lf 79790579942186610048679940) (lf 1720444884026638398) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 12483354682) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 139103322218653)) (node (node (lf 1220755) (lf 3227907) (lf 1220755) (lf 1220755)) (node (lf 62125695672361) (lf 105564391079976) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953443865) (lf 138553498501216) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 137454927315146)) (node (node (lf 8265006124671490523280) (lf 3252619) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953559213) (lf 48934106505241) (lf 141303419363561))) (node (node (node (lf 1417349) (lf 70927023841377) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 16644104312) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3211535) (lf 100615582834835) (lf 100615582834835)) (node (lf 1532083) (lf 126456051843126) (lf 1532083) (lf 1532083)) (lf 8560262142083443769480) (lf 1612349146718330918)) (node (node (lf 12684894365) (lf 3227975) (lf 12684894365) (lf 12684894365)) (lf 16711688377) (lf 53331750395977) (lf 1941709)) (node (node (lf 11342749859) (lf 3408255) (lf 11342749859) (lf 11342749859)) (lf 69823350956063) (lf 15101272265) (lf 8658034745))) (node (node (node (lf 1433759) (lf 70926620958785) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 13422960712) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 48930482233367) (lf 3424537) (lf 48930482233367) (lf 48930482233367)) (node (lf 12684927125) (lf 117660629778496) (lf 12684927125) (lf 12684927125)) (lf 1679437) (lf 62129454243881)) (node (node (lf 86441664369572614550798358) (lf 3424599) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559979) (lf 14832836805) (lf 69826572574767)) (node (node (lf 56628540137507) (lf 12482723845) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 1558297154291458122) (lf 2089211))))))
set_option maxRecDepth 524288 in
private def p2470804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7407c4d618c2a11942c64d5f97120c526aec2e105c600526adc1091ab324d44ee88fa9aaf02c418248bb93a222ea469c8d300e1355613a827108552e164ee8b849aa70d8c1264bcd812e02544428bcc91a3234402a4d5187e6113a45cc24b041a29ca45bc8b9116d353e53983f908a131264028c48907721ac1eb883a9a9b20ac4148643196932de2b98cb69a9702ac0784d49841a092a60cc3c71831351e28f851b0d9d35163ca82110de1350e1a783269a832eac27e4d3f909e214c1fe8bb29a23127c6884d3d8026127437786f50f2a085a69dc7950fa134d6049809715062a2c2ea86c29a6334c43b887731a6934e65498869153d34de37c8025004e1b4a69acb9500d234ce1e3882a9a63209c41483c5172934be2e78b2a972b18d45ca4d2d87f21fdc4294d2b87860c0a694c4950ddd349e3c886ee9a4b17442d74d238cde1aea690c7890ddd347e38c86f09a3b0f442124c8982c214946444d1b85aa112a68cc46b0da5345e167824c9a2b08141954d13937225a2688c7930ddd343e0f886f69a1b0f8c6524d0b86ca1fba684c5e90fe1341e0f8832a9a0b23344bd85969a0717a43f9499d919a26743704d018f162ec267fc65119fb0f6c41c4cfb8ca2329467ccbd70b2d33de4e3897e99eb0d943f84cf393ba25ea678cc930d31251e161823087db01c41f688e3135a251a677c1ed0e4e1b423b7c76f079220a2676c4850db9319e24c8c6699d707b43938ce98eaa1b42646c52f1919339e2c2830699cb0d6c6304c2786b6309a671c2df0fad338616f83ad0601337e1ad82d508913376187842899b72634461c0711186239a66cc5650d3d335e4ce89dd12c53356649896699a711742514cd190121f5a667c781106933361a687f29997191c41c4cc98ed201a2663c3c3105533164e68cc3845a24ae465892a99831d543e646e58eee1b92492c9c7124932fe5d786e0997b1cac6064cbb8caa20f265cc4770d9d32de3b487d2996b1db46444cb387f230a2658c4850eee1b72657c5e5195b1ca43f94cab8bc23032654c4850b2d329e10686f098db0b942018c6c994b194441c4ca38a9e1f42650c683193f1e944274c9d892e1bba64dc8351933300c4c74c97855e021264ac6a1192723144c94c918b9e3172647c19317713236298883499170d7c3f84c898ede01a2643cb87124532160858c83939632064cc890298ff1ddc41b4c7d93c2231449c831298f711cc2c34c79926a31de4ee894a98eb23144e24907939e241a639c9c5138e253a638c4770b0d31be3998c0c882b064c20a453d907214f441b4c6d90060e52635c3db062531a62ea85ac98cf11c4275846298cb301441c4c5986a6229c62c4c6387860d1c2264c6185aa114262fc3b9072931761a687f098b70d3462cc5e10fe1315e23c858d124f0bfc36a48c7924e108c463895098ab2e7c3704c538cea31463d0884e989f11e40344c4d85ba0d341944c4b918e249a624c679188f13e43094c45911e0d7c61c4c438e3e0da43f74b7f900e2dfa620c79110a1274e4ea89d2987f1c443774c3d914e1fb261dc5cf0fe530e62e787f0975b2eb44ed4c378b9e30d638887f29867223c618c35f0fdd30be3fd860c985b2194615c64d107130a616e83470651309e16a8452984b11dc0f687670dad308e3ba86f0984319c42e585ac983f1e2c4274c1d8c4a183260dc5d5178930661e28068982f0b741a4832a982b1cac6074c1391361fc2608c47b0b5d303e2e78c0d86c61fca605c4710b0d302623b86390b0d301e43187770fc620dc602c9c1180727744ed4c01938a271c4da4b658e5a2d925ffc67b0b652ff623b86d297f727243f14bf992d226e44e44bf78bc21fb25fac2e905ce005248fc9bf123d2fce1a987ee97e31e243784bef8b9e1fb25f6c5cf17d7226c5f4c3530fe12f9e23b84e097cb23244944be38b9e25ae38887ec919323244b54be187862f7e3ae8bdd8ff220a25edc5e50fd92f663b3882697af25fc4e389e097ab0d7c45287ee92bf26fc4af44898cb212242cb4bcb868e2f2a5e9c6150bfd2f4624b8bcf8b9a16ba5e6c7910fa12f2e1e1845297930b741a6832a978f1c5c5e2c8a30fd92f0e1e18828978327744ce4bbf911a17bc3f84bbd88f2160c18383c117770efc0344bab8a2e2eaa5dcc5cf0b592ede36986d10a461dac0344bb38a9e2eca5dac7a70a9e02125d9c2b301092ec6445884e975f26745d6c9dd12452eae28c882697530e1c3064ba78f2e22144274ba581b2035c5bc4ba386261b7c5d0c93b173f26e44d04b9d880e1a1442b4b9b827e18325ccc0d306292e5e0fe8312972b18cc0344b93877a2e0a5c8c2eb05da00525c7c7410e920a2c28c806891a7237c45ec055117a234a45bc8b700012e3627d87469717000402a88b7139e23425c4c9c1170f277449a4b85933a1b725c1c7650ec601a25c0c4f90cfe182a5bfc2df075a0e525bec3e3106d2dee24b85aa891b123427a846296f307fc1008b77800201c445d89d111bd2dd646f807096e727744e04b7188be1cfa5b7c20d0de92db636a881f0b192dae0f382e305f200545b4c4710b15077e0ef830496cf03142c54b6588ee2d8e0f686d296c32b545afc34115752d7606380c500d229ac539833514f52d6e5ad8b210b862c3a5adc5b90b7a2c4a5acc141000601a25abc023014a055c0a0807300d1) (q (ReplayFast.packedGroup 6 0x21fc3f189c9138a272c4dc89c7133226844c989030dba1a8425881089c3f0324515808700e628bc4f78a7301e2026418a893b1372268436f86dd08fe2de270ecbcd14d61fdc0398a2f1c3629ec6968d4b0fad386e0d1887f0d36324e64987e29c3337d46eb8a731b1f34b453d48b9868a22e45374bcd8df21c043838a8f179a2a4a191ca830c92363c6968a7b15061fdc06485b50b3625ec4ee898f1c32214c19187d69c3316d442c88850d321a6c54981a30aca29ac2f38a7e9a5b22246964d8f9506192406485b500e628bc07b85e70bd2166c53f8a9712f627744c78de71b1e2a4a709c999132d37fe0398a2f018a37fa705c4d914fd0e3e27d8b8d071e184a6fec6cf0dce118a6f4c2df1b2537564468df09b4709941cd4d9390061f5a466c78b1169231630a8647118a2a0c6ea8de91bfa2a4c6d18a971c1629ec4668a731c2a29ac70c86a510962a2c62685bb1c2603246c9898e9c33233453982dd1b462a5c6ea88c500ee01cc62e85e10d12367640087d6919b382c6d18a971bfa2a4c6f488c51506191c30a8d9d0d4a2a2c46685bb1c2f385453548cd94f6384c4c788cd12f638546ca8a6a9c2b024c04883650bd237ca709c09301221a6434d8565034629fc53585e506ca37ca6cec8c51506382c53d8da3152e37a432386151b3a16d43f68cf50e5229ac2df8a7e9b3b38443f687f119ea1ca4395833114d629fc5378d95007a26144958d9c9c2317a42f08a6b1516383e0d18d951c1b381c34d4e0b9baa368c54b8dfd152637a44628a830c8e18544478e0914e6322c2da85e90bca17845358a7f151633c66ca856519e225fa704c88f012a024c1fc8df986a611426d1cdf91bed366619b83431b4629cc53580df018a36626fecdf9153637546fe888b1be137f66ea8df9153637c43c58dfc9c0f33cc4c74dfd812e025439187d09bd337e454d8de91be137be3c58d769bd321646fc8a9b1bde1fc43f785e1151621d46f44def9baa21646fc8a9b012e02546f785e10fd62a2c43a8a930f161f426fcc8c500ee01cc31786390d1137be42c87ed10b2322c53d88771bd31c8c5494dd5918a01dc039868f0c4a1a42462cdd5153e37a454d88c510b2217c42d886115162a5c53d85e1191523166fe88c51bf230e454b48c59bfa37bc6ea8de915362a7c3238df114e6173c3f686f9118a16bc23d87230e221cac5498a8f14de1ddc0fe8e05906a24e66d986e2918b173c3f6833114e6032439187110e562a4c5478a6f0eee07f441a89e1118a24e418b4dff814603c26fecdef14e6375454f86470c2a01dc03986a515161a3430286071bf22a5c2e78dfd0fe60cc46ff4dfd953e1be43918dfd0e521c445498a7f151e15943bb88351c071ed4700c9db13ba26ca6ffc35f06c60d9453d8a6f14d60f6c67e81a313b6278446688c5131e24e434d8313062a17140fe80c914fe2f445474dfd80ee01d43a587110f521cfa6fdc2df072937e66ea8de91bef1f6454d4df581260244198833d14d617446f9c0c5023d37be6ea8de9153637bc6f8c7d9152d37be6ea807700e6173c1a687f10d4a1a343038dd89bdb024c04880e71bd70d6408e4de980ee01cc31786390d19379e43d85650b861a626f2c0c9182137766f384289bab3754549805700b619c433d86451516191c30a8ddd152e220c2e787f10fda220c6f24de7879e1dd44284de58e5629bc3948a7f066233d41a68c8b14d629cc53d81a30b8a00f4440869b1b3a24944c94ddd8fb637726f1c75d1051377633d805700b619c4322875d1bb9378605f83069bbb19ec02b805b0ce219143fb8de10b4a1f5c51789f305c60b846ee8b6b002a117c36a4de19baa015c02d86710cf619143fb8075145e01644f987d705be0b8c1708ddd002a099c22f84610e821b3c36a8bcf0f36377e0f687349bbb28bc4f982e305c2005423886d508c6168c5b54ddb8fee376616e87d69baf024c0488331066e0d0c5398a6b01ce174408e4dd580ae016c338867b0c8a363e4428d8e9a4b039c6924dd3818a0dba6e8c4650b15373e2ee8cf49b9b025c04a87d1103e1f326e5c097012a225c6e4c7170fa1371e03a805900261d243eb82e504cd371617382669b87125c38e85d909bd37062ec87f29b7f068c34d4dbd83fa1b7a6ddc5650d3136e643583db18fa33f26dbc9e11b6b271c49c4db393c236c64e3899e9b5f1fe43ae873e9b5b039c1a8811c9b570254049807500e62f2c20b844e9b530f0c2274da781ce04725e5c09501262f2a6d2c983133224f26d1c09301220cc41a18da1823a29aa6a7c09501260cc419e8d4e9b3f20942274c93992627126cec6f90e221c8c5478a9303fa366e161822e9b33024c0488073145e03cc07c834b023d365e67989c09b2b034c2cd4d93919a25ec2cd4d9184ce07543eb442d8fe210b403a8073077231742064d8f812e02543c58d8d8eae1f3a6c5c2c30f6d33fe4368cfe9b130d8c3f748b9812a0244198833d1171361e10986f69b0b084c37a4d83834633626c0c7fd0ff629dc5438d7f87ae30aa6bec7f7110a20a26bdc7f7110a209a4aac7f7104d232e46589549af3194441a4d77900621426bac56510ea1eea6b9c34d05ba0c026b8c5650f6935be04a8091041a090a6b6c7750dbd35ae30a858c9ad3191c3054d6781a635961e883149ac7024c0488073145e0314182811505c6) (ReplayFast.packedGroup 6 0x18e4545864d106a276c4ee898f1bce29fc5e6c713197112be3fb84af14f62f0e4448bc2895f0c8c3fb8093012e23147088a8b1b8a239c549887b16d62a3c5438615179a1b3c38986e714fe16ac2574bcd86461fdc0498097118a38445458dc511ce2a4c43d8b6b151e2a1c4f98a2f0c2a11dc2388a7f0fae12bc2d585ad0dce02ac36881cf002912be5e68093012e38445458a830c9212bc6cc87e29c23221c3614b6b80ee239c03a86d90f521fdc5498323150e231451786150c722a2c6e28b6b14fe384466985ab150619242428e199bce381c2cb4e118fb61b3c6ef86d496d71fdc4f98a2f16d5373617187d69b9701dc02d8013039a13f43a34dc593e628bc2e18a7f16d711dc3eb8b6b0da9239e3ba8323150e231404b80930c2a1d9c3c58789153e2a3c6d78a971b8a2a2c47385c314fe371e3928cb89b8b22743614daf8ece025c04a8897138b1c8c3e948e78c9a28ac04a8091010e219441a89e113be276c4e389d513ba267c4e28987131e1a6434d8daf0fc60cc436f86dd0bfe18040f8852d08b614040b684e912e62524473807103f629bc393824a9b5f1be438086cf1b5711dc53f4d9f88f616aa6c7c1ed0e2a1b4a5b9c3d7106d0c8e1918b730bc22a5a6c6c777090a353e67c8834992b034c19a8d9507b632366d2831496e7107419148e191c201c24d0c78b10a9265e242859c92df1c3c367483f939e25bc27447ad8f36213a20ec7d90c722a6a191c5b5150e2314049809100ae016c30a8a8b0c8a160419187ad022a17442f385e906622a0c53f8a970c92107454f8bcd095e1f8c43f881d86ba29ea257c7f7138a271c4c98de7191a2a4a20ec5e9152e174454186490bce29fc07d85b50c2a107443284af15261c1c6498de6895f219430a85b50c9212bc6528179106a0a7c3ba8a2b010e373437c87e3138627044ea89dd130e25ec2ff86010b2e14cc04f807111c620744d6889f11f229ec67e80da895f27844ed89c713ba25fc4e2898f0b2e1f8c2578698903b21942da8097012a207437c87e3138a271c4f088350eea363240ec097012a1d9c3e947eb93b62dcc3f147ad95160c8c2da88c50c2a29ac3d68a970bca173c53f8a830c9220744cb89a1112e16d404b8095151e12142cb8983133227946c68897153e025c04a80930eea20d441f875710da0f3c3e98a7b0fd611424d0c7891b95265e54f864900ea01644f98a2f152634e42b28699132626444cb89c713aa26644bf898713ca36542ff883514e6138c3ba87f91b8e1f5c3a48b911b8920762e78a830bca29fc2da87f71106213c3ba878b152620743cd8a8f090a25a62cb8981126b26e44d086dc903b173c54185e514fe16d437c86fd0e161fbc5478a6f18860d5c53d8a73110238423d6ca8b0f5a2a7c40e887f10f629ec54988df8786208e3b38d7c903b1eb454f8a6b0afe2a2c2da88c5012a024c30a8d8f1526237c41185cd1506192440e89c713261a6c0d18a7b1112353c1e187e308a61c241ad8a6e91bf1fdc2da89c9138a270446f89b9138e27745418969132624d42e68a7f0b6638645e6856508f6325435084bb10a6068c07e83cf14f634b418a8a729b1f1eb454f87f7118a32364428c1e91bf27044ee897b138a271c4c986491b2a1a6c53981a31b1d208e3ed85b514fe17cc5e68e190fc51eb6535857f151616d430a864d10ca1eb42e68a7f1046271c4e28c8d132e26644f288de991b02540498de70d362a4c0d18a7b113e0f0c2298c27066229bc5e5c70d0fc5237e432864d0c2a20d441c8775079e237c4c889d5130e17fc2718dae91bf02540498de70d362a4c0d18a7b113e36a2411c865012e02540498615132627846f3869b106a20e454981a30eea0f3c53d889f1b3d1eb654588650c9a1f6c53585b5150617cc40e89c7132627843d6481d812e02444bf89c50b2e11ec26d86f90fc60d143968a6e8f5b2194652864d106a0a7c51580870d361a640cc8c8d00e2237c4e889710f5a270c4e089d513ba261c4bd85ff0b2e140422d84e88f5b219434d81a314f61a6465283cf106a0254049882314e60f0c19e844f0fc6227c3d68a92864703241918a9f103a107632685b51456021c30a80fb0ba2179c2f48a8314fe2a5c432859b12fa25ec4c189d513ba26644c3898f138227943008de70d361a6465288351526052c0b68c8d0eea0a7c6e680710df2238c3f189ad083a244c0d2481d86462a7c32680c90b6a025c04a809300e628bc30a8a6b103a2a0c07b859b12f6260c4ee8999131e27944118a97179621644368d3914f60d4c2288453079e209441f87750f9d2f2e04a8093194a1a6c1e781a314f6226c6fc4823812a024c4328ca50d360f3c0d18a7b07860d1c224481d94d62a7c2bf85b50c2a17342e78a7f152e2074411881f1b562f2c53d4dab90ca0254049889f15261c1c6f38993132e271c4cc89c513ca1f8c41c8331079e11225e5cdd71c361be438686d703da29ba40eca9f152e29ac0398a2f0c2a2f2c6a587d70ffa20746d58303060e07b41b74d9f9b3e1f3a5e5c86517960b7453d87d70346360464c869a920736dc18a43238b6a231430a87f7064617342e885cf14fe29ac54b8e191c3a192c3278c95109e240c3cd8a8e992b2f3442c888511121f8c5498a7b138a15940d18c9492072f3453587f70192214c42783cf0eea387c6968a7b0346))) (q (ReplayFast.packedGroup 6 0x2e064028b80807f006401f4569811e15a25d4c7d517513b3e3ff87d69b831ca46e04eb591363b3a754c35b1d513a0e04b8e829bdb17746f64d018ffe3402660c70f1981334e01c8cd29a9700d46a5457d812e15f2254c0390951128601c84a0894b00e425244a78072129a251c0390945011e0198046973b200c5ce4577812e15da2bdc0970af515e604b857885b3025416c42d7812a0b5a0dbc093036d06f604981bc808700cc02141bf812606fa022c033008906e604981b8976700e45d940f1806a03c2079c03501e503de01a80f681eb00d407a421d806e087210bc037042d03e601a80f885b7025416d41bb812606ea10dc0370435087e01b821e843300dc10c4b8d900a2e32743c0931d693a167438e849dff1cac3f94efd8b82365277dc75f0da13be627c860a9def15442a187d09deb1f2c2a287d29d9f1ff47674ef389f21e7439f4d778f2235da778cc990d3d3bbe020811e9ddb07c423d86f49dd70da47584ee988ea1b5a773c75f0e7e14543674ee5831a0e52644c829191220aa771cb8310513b8612e839291bb23740384edf89da1cfa76ec67510a93b6e33888529db312ec25e845708cd3b5e14f829d06253b5632b883891b301544c588d89c07196c2cb49b990ba15947018d78936f26dc4dc8994938f274c4be4967938e259c25d4ed39c920c5a45dc8bb00013b4614982910625256e4e8895a9d9f0ecc4144ecd8e661fba765c79b10a13b263a586d09d8f11ec3774ec58c2a1a6a761cbd71b293b062f887f29d7f09ec1c94ebd8f36215a75dc7750ddd07fe0ff86de9d73123c2d54eb78cf6215a75ac18102aa06e2759c7310fdd3ac639587ee92ff271c4bf859a9d5f1ccc6e04ead8e661fca755c4f708c53aa60f68ce09d4f11d43674b8f87360e4c0ac8b8e9d4b1d2c3dd4cc98ed63322751c8050e813a861068326933f271c4cf86de9d3f0f8c1bb4e9d96fa20dc74dc3d715a9323e109832e991b1834305828b02b22eac0344c7781a6323474c4411831e323a207c41100fe103a4bdcc7712f53a6606985bf0b393a5e49a88369d2b1b8c4cf89c713c220da749c2c307ae108a748c107020a068c563803d16253a3e25085410a9e1f32746c6430c8201a2745c63d0c7e01a221fc43f085e0c9a744c3f701c60ca2743c80110122bea742cb3710062bba741c51f0aed3a061998e7f87a20c4a73ec7311b11325e01b8c969cf71e6420288509cf3008c013858a9cef1c8c36b4e758b9e1622739c40b0d0a214a738ca5f010923764e788dc9cdf2ccc2f28b109cdb008c013858c9cd7215c42783f3116923e603880db11c626b447c4e699c66165a733c8831c21399644587ec9cc70b0c3dd4e0b812e024423d84851c1539863aa87d29abb27cc5178d5c9cbf0c8c40288c50fae38f416f84fb1c86184a660c097012a1e246604e238bca388a72ac625064537fe17287d69a6b278447fc9c711fd276e191862f13b524d649a89e293b738fc54b8323118a2a6c6ff89db10b234d443a885f15262a7c717c801183d37fe71f8a971b3b173c54149db864618945458e3f152e231454185ad1c5e01cc5178e151bfe29ac6a5858b13b6367454f49db94e6276c1f18cd114ed276e2d680c90b562a6c4ed8e551cb722946454e5594e629ec0d1833519a229dc1d1842518f20c524edca931caa20dc4ed89dd1296396c198835f06c629ec53781a31cbb0b0c2144e5b8fe6396636583049cab2a4c3bb8a8f093a201471e4e2f864618945418e3f152e23142e78bb90b5638bc72a8a9f0646395e4008dd89cab173c4188c5d069a22c4729c7230fe538be2e783530fe222945498e09153e1fcc6f687111c4638ba728c9c712cd2dee2e68b7a9c9f18945454e4d9b6a0c5249fc957127d392e23d8e49819216ca723c1ed0da939160f682429c8701cc02b8e41815a05025fac9f3145e2fd271fce3b1bed38f64f98a2f1aba1f5a71dc62f064538e61e784289c6f161408b4e35910a1e447084e33973e2602710c097012228bc03b84df09c211a42544dd59b8a25426ddc5b71b75358e6b18a6a885b13f439f43238646231404b809300ae016c2168a9b0c8a1b0c6ea8323085a015c02d8645153638844628df1012e024c361885900ea01cc51788a3114e2ee45498a7b0b56032470a8e231c5e1c443f98c0d06620d3453980f107b60c54007893f042e255c37889e71c631dd441b4e2f94fe11ec03a8073145e01dc54784a30eee1bf400880130dba03c44cf834d05ba271c3f989e10e5620dc10c83cf064d38b616f8e289c570b94714c8070fad389e38886f09c4b17243f14e21918a025c191809300ae016c21686450d862a6c7108dd59baa2a7a710ca871506231404b83230126015c02d842d0c8a1b0c54d865b10b21f6454b88a3114e38545498a7b14d6388453f8e238e5212ba710c5bf192a29cc1a687f30e2236345474e1f8df21c1c2578a7e9c3b365c3f14be783da1b42257c09701222f9a216c42d095d38463fb884e9b971ee46e2c9b9136d2e462db8b6b890a239e2b284b2895f01d402c807700b61fe43ae87410e7e13f40098ce304cd10b619188c500ea01644f98a2f00ee016c47384af152e1d743fc842d0f521c4436786d11b9611c427e87d70e8e2e44133442d8ff2220c414842d10a512be3ae88e715261dd45438b6b151e12bc54f88630c2a) (q (ReplayFast.packedGroup 6 0x11dc36b4fe198e229f27efc8050c193f763fd882b10521dcc5ca4fdb88f612ca7ecc1d104cd34ce2f88d329faf2c341e88ae69fab039c2ed84970b5d3f4e109849f1f893f46044808d04613f3e23286d49bdb29cc5358ded15053f362ec8f629f971ddc5824d338e521fb231ac7fb0c6a34ca7dac36b1f693f2612d8ea29a631fec6984fc781a62a827e2c00d001200da7e1c7550e693f063aa8fba9f7f1d8436a4fbd807a12f27ddc70f0da13ee624e85f2991b1fec4158c8d104d3ede3fd862f0eba209a7dac5dd0fe13ece38887231f632ce43bb8b3a9f5f1d7436a4fad8eee2df27d5cd1312013ea63888b049f4f15942e286989f4b191c0648bb888cf115c2334fa3980a3c5a7d0ca8d14aa234a7cfc5c5007a068c0844f9d8ba23e6e07385ac9f3307ec0fb8b769f2f185c7cac55f0d313e4e6a385769f230b0c2114f8f81ce0ca2101c231045e070c1014f8d858628ba6a0c7f90eba350474688269a831dcc3fc8829050e09f436a87410e8e11c42a58d409f171c443918f790aca2d0a7c4ce130d313e1e23281d90da53e162cb8f839c0e36ea7c0cbd710693dfe46589e69efb0f8c5cb4f7b83fa2c127bcc7110e522c527bbc36b0fe93dd61f183149ee7277c41a4f718a9e12827b7c47108c53db615c87b89ed71c5c3f74f698bd23d9e1ac87f09717049c5c54f598bd23d627b2c56509753d8e38e87ec9ec3023c045869e9ebf1fe41e386430c822e0c7aecc1910512a1e543800d0012002c4a44f5b858628b241fc83f12b13d661b587f0825305bc04f814b02510f1e3fc882710560f1c5c14f5785ce08625d5cbab08c6148c29088269eab069446089129ea71fe44134f518f362c8a7a7cf4f1ea22cb432d8b209ea319343288b1e9e9f2d045958649166d1d1612b87449e9b2cf430c8b329e971a0c342800c9e93150c2a684de9e8f0f441d184228abb09945c744d18ac6157446944cd899a13443e64f45818e0f041814f4381a6167a7a0cf4115760d145514f41867a0cec5504f3f831a050a79ec345007a08c279dcb410c322cda79cccc900d23cde23c86d49e6b0ab415881d69e67084437b4f3184ca33243a04f2f99921cfa796c0830a923cae3a48a3304cd3ca62a6854908c53c9e03c807d0d113c9601c80350b5d3c8e2a1857c9e4316fc6ca4f1f8a9a12a278cce9b1e313c761eb83e315a93a6e41c8f171d353c6e0c681409e332ba467e8ad296af001c4028a4b16ad3c5e1f188389e2b159401e84ba8d0f1a1c2a8868d00fe06443d486e70b5d3c4e2a887a91e2301fc347468b804a008c18246878d1602043434f0f8f7e1f0c39f4f0d832203ca785cda5062d299e5338f099e12170c2e48aae9e132c4c2e38aa894cf2cf455a85c51631296e5338a5a9e0f064407c4f0585c21f5a023c091008d3c0e7808abb066a2a82780c33f06662a8a5abc47109f6163439f8a330c221d7c5ab4e8f955a034c56d4a6794ce2c842e08aae9d13004c0ea84fd0e9136666c086450b0d36062c581650b0d292e462862d1495347616c8285180f09e43a04a678b72171c5554a63937e16e44ee4a5f929218644df4a5b967a2c9c2dd8ab494af0094011830894a700e401b86f6949f0cc41b2834d15662b840d18d1c949718143188a3300d1291e2f28a438e3a1fca51fc3d10666108a51dc471146f13ec2314a338e7e09fc3a44a2f83460cfc2154a2d87a20ccc0fe831318f2108a216cb7108f210b2511c69d136f26dc3dd4a0f90da36024f6c6fb180d27a642f8d78802b286c00a49dd941627724eaca0313a927464fe89d0939f288c4e749bf942626fa4d6ca1f1359266651389989317281c4c5498793ee261a4c1ca17130525c64fc897092af28044ab4949941e2522162c7fd058902164f98084928327cc4a0492d93e224b2019c021006500a64f580289237005c48d40478042011a021c021008501160108044807f0224015803e810b27b4042400d801a0212005c00b010900260048084802b296c00a49dd949600524eaca430029274651d8014939f298c00a49bf94a600524d6ca5f0029266653380149317291c00a4987946600524c1ca57002925c651b801492af28fc00a4949949e00524a0ca2f002924b6516801480f701ec00a407980f2005201cc039002900de01b8014806700cc00a40298052005248dc9e9002901f603e8014806b00d400a405592920152000c949000101c64c5807091af26b446b48c1935a230245fc9bf117d24664df891a91e326fc47848cf937e233a48ac9d112e124364e8892c9217274448c48ef93a223ba47ac9cf11e902864ea80a0920b27544c348eb93aa25020e4c9dd039105fe4ee817e91b7277446d48e992ae2412472c9991305072648a81c882ff242c0bf48e3921a05fa050c8eb0141236e47480a080e3239403848d791c601c202ac8db00a9235646a80549183235c02a40019182000245fc8bf00012ef60138bbc971f201c5c74d3d801a34f25d2c02d17492de60178b789913024c6444d3f80723a3a647c0391a7d2d760118b5c871f20141c74c5f9bae36625dac2e7191d122e1a88e88858b0b7c62f41db80722ed20d4c08d0589069604581a4834f022c0d440b38116069a00dc01b0165007600e81da81bb00b406e40db805a036a101c02f0405119e018848a803f007c2334567811e159a5d3c7f7174d) (ReplayFast.packedGroup 6 0x36ec41a8a1b21df1dd43ab873e9a3b1c443738007000a000c3f786ef10b2225c3ba8015106a32646dd4c959416000c003800521ce273c8728a27130e43b450986e700ba128425280810106151c2a781b9192a0b948514c958faa001c002800313fa32544ea889b18860f0c3f784530e2e3472876ca0b21ca289c5098003000a001c87389cf0dce39e42f485b5130e0b741af89fd192a280a875c2dd13a1439616f8003000a001c87389cf11061f5487288510f36000c002800721ce273c44187d521ca21443ba8a0b14261b9c4c18e790bca281c24285b51a6e25a2872ca0b1cda000c002800721ce273c872819321d618bc34450eb909a1f540028f2ca1cb399c3cd87d51106214c8728a031cce284c3738615000e001400189831cf217942da8a07195233dc4c990d90f16286a5acc7a101091b9e3ea8007000a000c32386510c92289c4a488831cce214c15986e7080e0e3487580848dcf399c3ea888310a60acc4f9805f00ba0184373840b010a2d64875c54b0c251b9e3ea888310a6439473382b3081a1b9c0c588290e72184a872c3f307f21b9c87250e79cda18545098a0b000e00140018e790bca17a450390e7130d43a61f9888f10a5439e2da87d5004e001c0028003004a1b4c36a87110e561be439187e50e96260c4b88015090a00f443a85650976344c7288995136a3e9c3da86470ca21dd44278a26a1cb0d7c52b4bbf8f3a428a373c3c300ba001c002800305de2efc3738986a1c70b7c4ab50e18f46214286fc5cf1cf11b9e4418a0113fa001c002800314ae1fc41e185b514060f4419a86e70c8e436c2e789dca1b7034c18a893d11ca3652783d05108491b9e4fe8a570786280c19a8a0107a20e7444187ef0fe21fdc00380050006399c42982b31e0e10345098081031e436c4ee85d90b661b9c25150db83460cd406983151b6a253c21288811a02286a783c5d50bd6282c50380d3062a24f44728e99090a1e6c50b4bbf91061fc43fb80230042000c5df90db0bba3c1c08a90dd830e06ea86dce6710a60acc206818f030a045286cc8811b75435e2e58588a1ab1d843af8068a1a70d94868c0c50605433e2ce90cd9c661b82865ccd70975107e0fe80d3090a1c1401e8e991302261462588e9127e08bc084841f0631432624285bf007a3a6481884baa18f0f241e58068a18b04dc30850c38aea137a254c45d095143061ca827d073542fe1d18f5aa17b0b0c38487b8a1130ea40ce842a887b18e4413882b05164224034851f0d761b1421e90bb830e06da844c15f02c6422285cc1ed0ec21d7c180830502c601a285bca8b001600244df50b5869a0c9a855c031215542ce2e785aaa15722f485550b1991e16aa857c6830f4a215a76dc8951db542b60c480f0a15714e4854c17d16e9429e18a829b062d11f623e859c9fd322947f44c4f8b12162c0b38c4e97773d145dd50a58d921b2c29350a38faa3caa850c4732085427e005800d0069348e2b78d22a13b16bc2a68cd2a13717242df8b2692df11e44b75099811e022425e8a7ca12f119482250958ae61b12849c2d30f9d424631c86251669353e3be84811a9d423e4538f58a11b04244748984a117229c5f4475191b21d42844c8990c72163c36286bf0a86146c3f684cf0af1421e312858899b7336c332508588c2151c25050838d7e1b142a18578a10336c467643c5878e18fc1e2507f8ce619bc7e2507d8aaa1b0a83dcdc50f6941e6047808d0f7141de1f2877f106d41be0ae86c4918b231483750758046009c31c858e918b024c04b88c50d8941ce31c85889b5b06d42eb8dac878b0f1c77183c51d1541c601280271f5d41be04980970d853b8e3fc8ee2a0db18e423b8cb90b1e1dc43b980c300d141ae7bf8838a0d3174c60450678bbe41963128c70a0c71c5c3f95061867e3fda801c5c5200540261739008a05715942e28fa71f2a1a7c311902aa0bf242c386801d1e790a7614a829d045d4176117822d04e206a282dc33f034610a282cc1f70dbd415e477801aa0ab179481c5053919e2352828c8cb1335413e81884b2a09b158c28787b49f9f07647e7504b88fa165a824c39d207d411e23b9042a08b02c42c650438b9a161a149c293045d41063178588a07f1fe47ff5011a02202ca81ec5f1195940ee3a687b4926b1e042418935199d40e623b858aa06f0afc3a787b6a06b1be43f949a9811e13423a8c9a90ea140ce2cf903199e6258a521c5f1148537ae07385dd1bd540be1eb8838a05b1a7c7cb902b8332234a814c4e10d9e137428f85410af53c6e78d8610a04f17946385013a026182a812c7550d9d408e17487d6a0431c3c80fc7670da1406630d9018a03b16dc80dc5651b76054434f50198246180280bc03d097140560c680aea027063430841a5834a404646b8912a01f0b9c3eb500d842a1bda805c4651f7940261078326a00f0ddc802c8eb1299400e01e84678976119c25e5001806200ac7b28a44993b1c4c64e4fff8eba20b27fec8ff13253db63bf8f6c9ff70f9c1f28b749ff3156424084ba9fef0f5c4b94a298a2615da4b9c3a303461092000c4e912e6015451480009feb05d404f812a9fe705e40b8810885330a641284ff1801625c27f7c00b13593fb647583769fd7384c34d4f958c423e527f4c72317e524464888b75034a3f9e2ac869e9fcb173c2f48aaa9fc7)))) (q (q (ReplayFast.packedGroup 6 0x9439386d6974718bc2c64945918225125b6c89f1a352d6686f89dc940328041f1865113ed295e2f09074942f24fc18b49f78b76436a345c0d90b350bbe003800500060bbc4d68007000a000c345911293e72e1c18b49f1890a3a62177c0170046009417746e783fa0c745d1468b802e008c01283c3060d0c7600b83310d150bbe1af830482a30eb41c94017800e001400186e7135a43e400a801710fa218c4ea8a2702a20bbc1fd83fd16b10bbe0a887d5223e005c42c8005000e000c37389ad21f2005443e89d5078620ac4318a2710f6284c42986750cee1a9c04282a7089d0546003800500061b9c4d690f9002a005c4318a2710fa275442c831c80c3191c42b402187ce3b5200bc007000a000c8759115000e00140018a57220227045c382ef062a27cc3ea911f00c2005c4ea80c916da27742d98cbb144e27dc0b785ad0b6a11ec0a88313180627246898d3721f200545098bc3004203f44f88777142e125c7b28a06997722246474bc38efa32ea4fbd11500c2001c002800314ae44044e08b8705de0c540648b6d13ba16b42da85b31396384c88f90f9002a284c4f88777142e125c503856521f61a7a4f8ca57220227041778c03106d27ae76887b8804327dc0028007000627544f889eb004600840cb81a5022a07e41b389f896db00140038003002e275488f83c314ae44044e08b8705de0c54069911113ed05460a88007000a000c52b91011396384c88f90f9002a009c0118e790b1a445431785b50c2a284c4a491230d4219242b289dd0b9a262a0a8c007000a000c52b91011396384c88f90f9002a009c01181511cf2163488a862f142625240cf89f70bce17445038a0b0a6319246dd4017802e445a02fc429029e108a00bcb6d0832001c002800314ae44044e08b8705de0c54064831300c243e400a89eb002e14c42b2898b00be2f0c4d480d9019e27744fb85db0b592f0e1778007000a000c52b9101139a232c0d084250742438a02fc1f100be0084012828f03f2080416d89f9142e1c84123453194ae44044e58e130a612db61778007000a000c52b9101139a232c87c80150582449c2114531a212447c0138023000e00140018e790b1a18bc30a89490d421a640d18649220d0bbe1778a2700c21f541e78b6d10a50bbe003800500060f8c871406196da447c3ae864714ae44044e08c0305de289c88f87d51052209c1e1806114061cfc1ed877510790bbe52b911f000a1f5402f85310e963b14177882700c21cfc3a387a3070b0e141334061800e01846d442ef9d8a0e741858bc31406191c52b80070006447c3ea805d004600840308887108e284c86e87410e7e0e142a484fd14021a0433d83d105de03e46b5811513ed3b1688f87d5000e0184414882d108e1cfc6d4c5490c0a13f25e1d11f0faa2f0a52bd11f000e00140018331221a27541e18a568a63001c0028003223e34dc87c80150faa27c44f58017220227244e089cd1b8a2e1c4658b6d1b520f3c4268315063a280c89491210f6e1eec21484230a6205bc1ce814f224e237441589a9121e185476280b2a253213418e8a03000e0014001910113822e1c1e7831303e2447c87c80150faa008401282b5058627e412191290c2a0bbc4155129804200940038005000644044e08b87079e0c4c0f882b521f2005416189f904860c54762912586c227da762c6471a6e001c00280030dce26b488480d31c3627743388a12863b447c1e1831d14ad36a65b68007000a000c88089cb1c2627246e28647223e34dc87c80150faa21443ba87b70f6a0ad488a8a13221244a489289d5078636a441581971d8944960038005000644044e08b871da243e400a82c1224936a66d4911ea253447c00380050006448c0cb81a11b522752891d1092245449e003800500060e7c8715125a212001c00280032202272c709864721f200544f580171352066c891ce6d0d35448615d8ed70f6d447e003800500061b9c88ed1131359353e3308d4ea23719ac429511984120fd4196511794264456003800500061b9c4d680270046163431c9112a20f27dc2e889dc96db001c00280030dce26b40138023004a1f645b689cea203009c01191072201444e3ec89cea2230d7452b510f93a20f5c1728956a21b001c00280030dce26b419b90eaa2170fa476b8836a213009c01191078b6a162a882c2630e8139b630a8e6ca1f3001c00280030dce26b401380250fb2273c3b386d4863b1f5400380050006213c428864703260f3c18e83fb13fa0d7404289870d0643e45055103833e1a82880c007000a000c37389ad1a6e1f8a87fc18f022943f60cb8114a1f7009c0118007000a000c2c6862f0c7225243268a129ad7001c00280030dce26b443f80270046171c0d1842512a6384c6b5869aa1f3001c00280030dce26b4069833d062a24f44728efca1ef175487ac8a7191543ce07281baa1e3092412682a305b5439e1b687f08dcf437c37350b18faa19c485846e7a1ce1b9a877c6c10fca1af2876c2c3147d439e2f08e78a1cb1bbc68ec6f50f3e085a373c02700461b9c2c54c95823e046c0c181ba8dcf16d487690e5144e282c5098003000a001c87389cf0dce39b430a862f0bca17a44a48a07192a34744c18485195225f467b8905132627842ff84e321e221a450d90ef10b21fba877c7d50df243bc4b450f18faa) (q (ReplayFast.packedGroup 6 0xdc01c86f90df633821c3c00300f21f544168ba912820bdc2c68387218e0f2c28a8f1a870f000c3ea83bb070e0ef4308851500d1444e2e78f2497531f543068ba9221f05640a0510587b6443a787c003128201f478750df84fa1d1a787c0030faa1d9c86f8e8d0c5e190432183c903de13f45db8f0f1a99437e00187d5105a431c17b84790b19436e44e88269fb71f8c3ec89cf058a0b744ea833713a118d600190da858b000c1e1807b0c6a1fe43ae82c5102e3f6a838c5850b0213627edc003105a01f43a385170c5e13f240bc27b04cd0b163fc83c30eba20b416288170611338637a8982902f000c4a08e8d0b0a3efa31ac2c507860b7c3fe8ce106063ffc00187fd05be01e44a081650c5e050c1cc827b1d190b1631a88a1137e22244cc889b135a21645ee801507860cc41ad835d068e10d44b8898713a21c242e387e31382300c8388957058a1ff47ff42c580060b7c162885900f2250440b8fdb02b6050c1c98b9504f60c1a838c003006e00e41f18b7d13da1dd48384fdb800601e40b2862f1292050c32682c51e2e255a31ac00317ba0f0c03d89410c6a3f6c1ad910505b13f6e31a83c31fb6437c3ea8de2a1bf000c4a0830105023a327edc00312820f1a31ac0030786250477180030c6a0f0c03c807b0866114c1a38de30fee437a219c3c3086605840ae882b1f471f54181463597ba00541e1844b089e0cc41af835b06ba0d1c4d68971130e2744384911302c218d40d981551fb620ac4a489bf058a1fdc2e3895713321f8c3268fa2a227000c1e189411dc544160318ee2a1bf1ff420b50a982b6050a5eec89f07861d9c5ee4e4586b63912297c52f2151436e2da8f2514c541c637b8982878b000c1e24feb8ca21a624aac88712a93f6e42c886310de21f44cc89cf13aa1fdc66343c591420f1273cc72f0bd61fb2736c7310fe93936403879f220938d644288509c6706240794def8e36329a6bbc6490b2d34de33e85ac9a0f128c2d94bc381a219742cd4b5981de0cba52bcfdb0b55289e0648d06943f196c2cd4a1b81920f3c1944a138bc222343f84a0b8cb620e2503c6490b35280e24290ce9403226c3f749fd8c16154439f49f98f4219fc42b49f782e205cc41c44218f361bda18ec2a505b5021610c82b10109009e42b87bf10a500960db86c2804738cc2ce4007855e0862001c003000e287a00bc2b10431001e0138017004600941a68304800b274c4a64003800e0014001907122250176449805c85df06b435e405d87f22142013c9f71436009c5e189f8804f001c0018005004e260c21089fd00ba26b473c85b5063a34dc17787e313822e1c5cb402793ee286c01380250dcf1c3c36942ef800e0014001805d135a34dc4fb8a1b084239e41778a0313fa009442c887310fe219c4e78a13144e1d9c7dd8d7b13061a8c70887750dcd27de73c85b5063a001c002800300ba26b41778a0310fa34dc3f189f7142627f421089c1170e0c5400b8023004a0c14183839d139a232c21182c313f20d844c380d30b9627724fbc007000a000c02e89ad05de280c43e84211cf216d418e80170046009469b8305060e1f8c1ce89cd1196108c21282c3034644944fc4421800e0014001805d135a0bbc50189fd07a2255c890911280bb39e42da831d05de280c4fe80170046001c0028003004a0c14183836306ca1fa41ce8971130e27dc00a82c308420f3c1e883db00ba255c5138a131006068c4408853085639b43238feb12a51086003800500062d641778a03000e0014001801700460094182836312e227dc00a82c306ca261c183839d063a27f406983151b6a253c2108423034621dc5098a57139d27de0038003000a005c0118025060a0d944c38e790fd20c1c2da831d05de280c4fe89f7144e0f6c50389cf0772437c5058a0121b6284c32d89490c521fec5ec4a07800e000c0028b59140e39e43288e34940f0bbc501886113fa0f6c0038003000a005c0118025060a0d944c38307073a39e42da831d19fa27844f38cf7119610940d18a130baa365450549f79cf2005c0118025060a1fa41778a0313fa001c002800313ee0f3c1e88def12ad27de0038003000a2d640038003000a35dc4c18017004600941828365130e0d8c4b88e790b6a0c741778a0313fa27dc50985eb083e281a4fbc007000600144fe801700460094182831d06ca261c4fb86471a0135de73c8d771c6b17845094d7793fa0c7473c80170046009418290df1416001c001800506ca261c06987e91aee39344a78307073a0bbc50181a3084a21e44e7911f1c6935de1778a0313fa001c0028003079e0f446bb8956a243005c011802507720c1a02ec003000e00144fe82ef14060f444ab83db144e200c446805ca23f191c4fb5117890a07f43bb8e94a22b0b0c888c5650f7143e606490f8a21b09c421151098ba2162a883c71b0de1414e829803e8a7314e436e408585521d0202ec2ef140627f400b805d000e001400183cf07a2214c42889570cea19dc3358084a203098c202839aa1f731cc21246618cc212042cb50f9832e045a875c647109d438e38f87f2a1bb20e429e8cda9e7f32044a940859e7e0214156839aa0eb1ff44154f65820e356418b4ed5970e263a762c789042e1bc26d4c2170ded0fae1f5831502f620e26b5c3eb1a37033c18a4cbb9b2e16725e1c755004e) (ReplayFast.packedGroup 6 0x228453d834318ca2a0c2e5883913c231d470f90691c4a29fa632c8a114f603542e08c651b430d0c3f187070bbe29fa6b1c1990d353546139842298bf221c41548b98646276c2dc8e4e903b2e7c4f189e8895f04fc308441d812a024c6a841f381561f5a06acc5f151e03542de84af14fd035662f8a8f22aa388453f88b90192358c37c871514de36843f189cb11ca035420e904a81ab358c37c91551172032462f8a8f0e2a29bc6d087e3138210746b186f922aa22e40648c5f151e1c545378da10fc62724625881d0e1e2a4c7108a7f1806035448f8a73019228ac4f7915f14d6033401e88bf03e6080c1618a7b22ae30a206ad1551c4229fc62f8a8f1ac61c3c549866118061be445c80c90e2a29bc6d087e31392312c40e8a731456021c06a8e5d22be29ac068803d11c207ce15c81f3045d457e04980910696047206ac0c91456024c0488087019a035453588e1023a1dfc1a8883d07ba29ea72ec8b90192317c5478d630e2a29bc6d08a2b13de22ec47b8e5c9b43024c0488da09cbb45547108a7f18be2a3c6b1870f15261984601881d0e2a29bc37c88b91456021c3f189c9139a312c4658e5d01a200f4470877f057220f414d822e9cbb29cc0648093012229ac06d811d02f205bc1a88e5d14f5207662f8a8f1ac61c3c549871514de1be445c80c91c4229fc8aa8a2b0126024404389ef01a6036406b833b14d61f8c08e89c118062e1c679881d083a412c330906516ed207619d81f518d62072832c3e90efe20f2330ccf30cc1358e3ec8a9b22be1b3c368847103ce250405f858920820c8a45cce3f1ac641942cd8e2114fe317c54788e5139622e4383916199822a4a45ccc5f151e455404980910fc60cc445c8df314d5358e6b18e3f0b0d457e3ec915d8eba2a6a6b1c6cb18be2a3c38a8a6f0df245542c88e3f20ca166c47289cb0fc60cc41a28d629b430cc41a28da0a2af0f3c41c5065812e024c32386510d7a2a2a710cc5f151e12be38984ae98bf16448ab841d18be2704832915b1c4229fa8adccf31951388636c85911c421c9423b8a931c161ddc5c250659062164404b809300e601dc8324c5f9062164404b809300e601dc62f90658b7216f45458a7f20ca1a4419186bc98bf10742c8915722aa025404987e30fb20cc454d8c5f14f60f0c229889f15261ddc4b484851b56382a8abc6d9012e024403b86f90e02455c53f441d8ca22a2c0498647012e107435e5159818a16228abc4df095213828aac85910ca23145455153868e0c0a8a8c2df05ba2b548a7c3a315a5453639883570fdd3b2e3ff8ecaa297218c41a514993ce232c21151478656001c194514590ee3d1a802c3d1147e40141ba5143900e09943a3513b860a0c040b1913aa2830b7c180913f876a0edc034513d85c20c1418086d10da6058c291913b851601a24d8c8c3136144e617582ed13a144de38f8c0ca26b0d8c1b28042a267173c2c351318a4a059c034512da25a1ff431f8e8b196a44be1dd8828a25b1ff44158827077a32d2895c82b105e1f542c686cd060d449e10586f099431fdc4448ca1224e4484342912987fa214a893c8890fee44963d383fb10a1448e4478c42a24329cc0058009001a274288fc2e105c63d7a889d1051616219c5aa510590b621cc58650d596162be473f8ae4a18f0b8c1708a5305ba0b7c851845f08c21bdc6c782169a1f0f8c5be83130eea343a85cca6b001600340048986a13f41fc189831503fa034c558507f972e2c8a5ddc2c111a5000e0018bbaa0e3000c863506d800641fa7eec003213d3f6e00190d49dc7000c7714fd3800641b27e2c0032171313e0018c4e887b000c21e4c8d8006323279cc0031fb93cc60018fd29e5f000c7e24f2780063ce21e3c003078d35060018d409e4b000c798455d8006157203dc00300f53c6e0018f2e9497000c5254079800601e201ac003006901f6001807c806f000c01b4f0f80063c9201cc0030071294e0018a529913000c6444e8d80063a32745c0031d152e3e0018b8e9a63000c6984cc9800633226a6c0031a9932d60018cb49833000c60c4b9580062e525dbc003176d01a600180689707000c5c14b9380062e4a721c2df1c852ea60b3815b072d18d60638588870f1d741c344d18cb620d21c3c003006a00e47878015070e185431c89bf1e3626b443d8ba90c6a3f6c4e58e1309a227742d98bcf0c8e379c4c544d180063c6c4d68f0f002a2ea41c38639137e21ec31a8fdb1396384c4e08cf3180601f4320857b0c5e25244a08e8d04d2185401a8039006600a4496891b0b2219247938a071bce1a6c34c898b032e05bc8388f5d130e068c0cf8d9513aa13444e882e51a5a255c83b89989ebb179c08b4f1b870e18e44df86411e1e00544a08f5d13aa3d7c4408f1b13b93d7e00191129e37000c1c3864300f218e44a086411eba06ec4ea89bf00fa3c3c2bd862f1292185400a87d5006a00e401986491e36262c83885e509be1ccc4b882c3022e261c0d185bb067e1a6c4cd88cb0856416c1ce91051052220c4cc4f5d80061f5444d8f5c9e37000c1c3862f129218e44df86490c2a3c3c00a8037007225042db85651b76264c4ca8cf71b8a32a44c186f50dee1be438f87750f7225c416189d511363d7a1c3c00300f61f544168385070e01f417b858d0e8e338628a84fc870b09f41c24ba98006))) (q (q (ReplayFast.packedGroup 6 0x24c5458073002211c4079858d189a02c41e7810b1a6a32924b3c7030e0a2a5c3dece2314fd0a6e14d8df08a1b186453b8809150d0a6e53780750a1a173c5418967151e1c44705847b0dea1bbc3de84710536085c0e981cb0fae1cdc368429b8e221bbc3ba86f503e2024c5458e2314fe385453585c5007a36144a0809905362a7c42f900b0ca227a454989e113ca279c7f488ff124a384c4658a7b03460cfc085869b045a35546e4429b936238245498a7b067e0a6a3deca6f0a1a259c54787111c1611ec37787750dea173c5418e2314fe024c54580750da6072c10b87bd152626e48b64e0b94de14344b38a8f1c164582611c1f118451ef638886cf1c2a29ac7f48a7b20d61ef4875c34d0fdd41ae19f80931516068c38886d303b2388c53f85c5007a397c37881f1045a16344948e61816232040854e0b94de14344b38a8f0e22173c54180931516388c53f8e1514d6171401e807500e601dc43a85650976258c7288c03136a398c3da8a7b0eea30fc37884a10022004c0798217189a38241e78ca5153d259e2e78a8301262a2c7118a7f1c2a29ac2e2803d090a382c549856512ce43aa705ce2314fe173c54184851c2a29ac04b80950e46382c53d88a51fd21fbc3e88a7306621dd40fe80d30dc6285e50b89a49c171c8c7118a7f1c2a29ac72f8097012a382c54f888b1cc1382e0498a8b067e068c24285c5007a1944835450d94de143461a8a8f1c16394c5494e0b81262a2c7118a7f1c2a29ac2e2803d1cbe15948758e511f7a12ec2328e0b22662a0a875c0931516159443a8993136a398c6ba87b514f60ae415f877501262a2c43a8a2b010e27bc3bb8779153e40ac3ff888f21d514365378e1514d6388c53f83310a1a1c8c549829b06be29ea855c7ff21d50a6e0498a8b0aca21d42e2803d010e27bc14d450d8662024c5458e2314fe29bc70a8a6b0b8a00f404389ef230e2a4c43a856506be29ec14dc1a30586398c4da89bb137a24947288e13119608bc1188fbd09761a8434f842b0852422414d82750a1a42aa805c0931516388c53f856510ea385453585c51cbe1ed44dc89b5150639448059132a30f025c04a8e65230e29ec4528e60a30f2a7c0498a8b10be0cc45378e2314fe29ac01e8e5f00ea01cc03b81a3069a29cc8c288fb11fe300c4a788c519fa3fdc543864714ee2024419518581262a2c7118a7f0b8a397c08581090162034c73a8a829eef22947bb5183911e3d628c0c5b9140d25161dc882c875725141d5517f818a16328bec2650e8122e62da88b922b145ee10283269ddf0d842f380c51ddd45e63fb8889198d45de03a8059105a1d041dc8d90a2eb24f418b516f911e3b2a6e4c0931516021c4f786210c462304479801a9363222c6e4478793621e1a8b6c79b153d347e3c88d1ea2d70c5c643822ca2d31fe44585097812601cc03b87d70b562014346506b9a0a23ec4b1810b212e12e2834c27304ee10aa288c5110a161a827f3c0ed015d395632a8fe69bdb0b7485a4b5d927e31aa4bfc97f13c1267e0fe899e80af01cc02b8b5d001e09940a04b5d80ea01644a0813f04cd2316436864d19f91ece23084a28d23179463743818ca216ec5cc8da51e85024e0498a7f22da03f67118a9681270e0454d8df107022a6c8b58e2d14ee0e8c46291691caa025c04985e1111a228c35e8a9f1526191c1eb8691150644cc73a84651bda29cc78b89e113ce36d472888cb16ba3d1c70b8315084a032407f80fd0b5e11ec25c87b309692d7620c805900b62d726f6c6911c5a29dc8b588c5111a2a7c1eb80931caa025c2f086bd0c8e228c549838115360e8c8b4830b22ea37b45379069058641ac21146919c5a29dc8b588c5111a2a7c1eb80931caa025c2f086bd0c8e228c549838115360e8c8b4883913ce232c348917514de0b0c8b78422a2eb17848b9c3571dfd1a467168a7722d623144468a9f07ae024c72a80970bc21af43239169107227846da807700e61644348908714e6106402c805b1c2a2d746b78a6aa10342044f051718bc637ca8b7d0691c2d45b61c08df6a2d723141c08a9b14f6229c6f848c58702231454d516987022a6c42c88c5918a17846f8516786b21fca8b2c33706312eee15d8bba9eaf0ca47ab832ca2c70fe44294dc9812e02543c88dc8a2bf1c443f7515581923132834c09501220cc419f8a6f03da1cac1264f53869e3a8272ec13f1c9f20243064e4383ce0c1a710c70b128f00f419f894698cb201c39f48338c1a390c3eb45ed83b208b21c0c833113a226454b888710b2024c63280970bda191c35e83810b962a0a1c0c83311322a5c42c8887113a17b454f807500e601dc32d8381150d387e27d860a9b431c545b748338eba31947a943818ff6024c63280970bda191c35e85b5114229ec54f8a930bc618342e58a6b0242182c6d089c3138223ac6018b870eba40fc27d839d07021dd44198741049e0e241bc8a76870329ac1a18a83153e01d4039807716e629dc1c0813f071203cc4a087410f522ed45398d6f87b62e622f6c8a114f62a7c63285ed07ae29dc1dc903e98cb18a419145ed953e228453d8a93012a024403a805900ee3194535883913c231d42f68331066e0d045398a6f03da35bc16e830104861ea440c882107723f643a045ed9c3e2a0c06a85b50bda1f8c3838a7e9c3f175c062907298cb) (ReplayFast.packedGroup 6 0xe74416882f0fee22ca02cc7bd00af024c5458097012a016453d805b0eaa015c54d850d152e1c8c20e86d10f9a222c0ec8775153e03540398a731a6a0d3416e8a6f0fe616d404381a3067e00f419189e113d23672191c8ff124a0424513822c810f14344a0407380b229ec2868a971a6a29bc199807313c223fc0498a8b1c2a29ac0d1803d230901ce02b8a9b0a1a2a5c02d8755083a222c54f8095012e1c8c3e6877501262a2c02c8a7b10f201d4039807716e620d441b8a770c9a0f6c0438a8681ab143454b8d3514de1c145478cc100b5021e4028ffe80af016c3aa8057153e38ec6bd4057870a024c545805914f6016c6d78a9710fe1d54043807500e601dc19180d51382300c71d882d077229dc8178b730c8e19343ba8a870c1630bc22f80570e810c8e02d8daf06462a5a1c2c0931516016453d805b1b5e2a5c43f875500ea01cc03b87f70ff61ff454f8a8714ee193481789e118ea035437c870d17ce29ba06ac0931516016453d887f0b86016c3aa87e3068233bc537405b80b229ec04384ab01262a2c039807715260e1454f805b0a1a2a5c06a8a8f19a61bf43bb883b15361fec507868d13c236c467690b3150520ee1c28a9f0a1a2a5c06a8a8f15261ddc02d80931516016453d888100ea01cc03b8805100e2a1c53b864d0c3220ec4f28e131c2a3e9c535450d80b61fe46fb40d580b60e1402c809322d227bc14d87110da2397c0438471070a2a7c02c8a7b095601d403b882f0fda2fbc54d84a101aa1bd469a850d042d27be14d87110da2016c1c280590126206417d87ee9033206445849c589662e144b1496785d61f5a4a0ce17152d0e163ff805b810e11c471e40598536244404b809500b21c8c45287d280b327141c2807500b201dc02d87a912ce1f543a081d512820bb41334967810e0e14255807700ea016c54f8a8f15261ddc37e8cd301262a2c2b28d3900e61f5c40287f9150e2a6c326883513c227946d88e1319da20cc54185b5212d016e02d89c5122201d402c80770e221b444f7800f1aba38a43eb896704ce20143ba84fd0e85259e4b387d70ff22a6a4f7c1e71281259e0498a8b152615941c28d39153e244472f807500e601dc3eb8805150e1a3430c8967150616dc4f48c991fd527162388086883b025c04a89c4870b244404389ef0026117c767888f0faa0e1414d8746870b01d402c8267070a10724f7c911010e223c1af8c8b1aba1fbc2c18e5892232a5c3ec8a9b1c763822419c64d0c321a62287cc010fc50c8e3808cc1151d088e01e833f0461035603b80130396128437a4087810e0a6c367408781262a2c37c8d6d150616dc06a8a971cbe1c8c3958711152629bc5478485010e2a7c1118597090a024c54585650b6e260468984bb007a385a111c093151601d403980770c8e192454388011065021e2428093151615942db8a2b010e27bc43486510eee2e144c789b312c6406c34f87b90f6a12ec25982b905860afc287803d044622f43718911173e05c44f1883c81ab024c6b68a8309561f6c1918c550d9235f454f80d50be638fc8bf4d7d80ea01643cd87ff0e820734716826686470c8c62ac29b0da90c8e19187db0956377a191cd6d15062a3c2428093151616dc37c87270eaa29bc1918a730676382c54f8c550fc621c443f8a9b14f60f0c6be4c5583fa31544e443238df235b45418a8f01262a2c2db84850e4e1d546fa8e0b153e395c1918d7b1bed402e2db8ca89c17024c54585b710ca19443f1915b138137d65378a8300ea0cc41a08a7b05ba1b540f3821901262a2c193832b079e0fe40648a9f10ca3726328859f17ae32926b6cdc915261c8c393870f152e29bc3aa8d6d06620d1419d8a6b14e60b740738dd70daa072c8a34d6d9b922a4c3aa87230e1e2a3c3938a6f0df201d436a81e7043235b42c889db22fd375e16e80e706960caa6b6c7550daa07640498a8b152e170c535803d1ada07f46eb8a729adb1d5404b8095045a248c6258bc113921f8c42c8d6d0f9d375e535803d152e024c54585c30b22276c6fa8a7b10fe068c6eb89cb190241140854df585ba00f40498a8b0b860d1c195832701920f3c1fc8a9f10ca1f8c4e489c11396312c6898c03190208b441b883902121b6c34b84ba9b9316444ed8dc922662a5a14dc74b053645726e4c6f91b9231d40498a8b10f6170c6eb8a7b0fc60cc42c889db1bea161c53985d105ba29ac1a28a6f03da1b54180874b07860a6c54d4dd79bae1f8a6e4cdc91c1629ec805874b0b22276c6fb882d0daa0bd43eb500ba0161ffc54f500b93c2024c5458a0f1bed382e7058df69fff37fc53946558caa1df48a54e0b8b22276c704c7f907863ffa6e4c9b501262a2c43d85650b22276c37c829b0f6a1eec54d87751b9237c603a80590ff21d743a08fff0daa07341d982669b931dd42c889db14f60b0c5378715151e1ddc54f87f70eba45da6c2c72317a935561d190ec9aa711c42c6429b8fb22a5c14d8d358e56025404889b097eb03144dcc361060926c60f68d5292cf39d40518bb8853729bc14d8967151e26c454b870922c126c6537829b12ce2a3c7118a7f0e164582286c0931516217c7118a6f00ea01cc03b85b50bd2173c5358a83067e068c32889b117ea128437787750fae20d44f289e71c26232c34d8ff70a1926c65378e2314fe29ac01e8a831cbe)) (q (ReplayFast.packedGroup 6 0x79c18251c98ffe215a8e3c21508120c9a8e2c7a50f4e2a7a8e1c8b5109d47060f7913b0da93d2e7a585b298e731cc3f14e878806200c42b4e3b8cda38ea5d4c2e305c2266240dc2a305b11d5e292881b11361d5c227844b02c20dac034827f072e0e4c743818105da18a40a147578a4a206c142806917520a843ab82d8a37f0da4225844d059e058403451bd87fa21428ddc0c1060546e6106832aa36f0f041df8068a36b39d489981630a4601a28d9c60d0c1604dc279806898bf18e43fb8c5ea3631ccc2f283570fe546be1a482dd227546ae8d58aa7066e2a8a8d5c343067a2b5285dc6c521761aea8d0cd4d234246aa8d6c5e50e5e39928d5c829104e190483851a986be284a8d1c88123453e667cc8834a34f1d7c3888c3f0de238f40e88748a34b14543a351a38586416a8d0c76d20e1467e2f090f49ee31bc47b886f4a33b226c5f0519b83ce1b52130c261001546664448be0a32f1e9c42843b18f8e1afa1d7c3b1075e01a28cac3bd077601a25c9c82b1726209a8c9c3011ba60c1a896c89d2259443613281d69aa3121432d8b1084ef09dc6a8427584ea44328c8c33303ea31aa8c7cb83105944c6198830480af015c898513580ae44d289dc0572275450602b9140a25b015c896513d80ae44f21e2c057078941c602b9070a0db015c8364fdb80ae3f6a771c0571dc53f4e02b8fd2a163015c8584fc580ae3f12627c057189d10f602b843c991b015c6464f3980ae3ce2798c0571e613c9e02b8f26878f015c1e34d4180ae3502792c0571e49157602b855c9e37015c78d400b80ae002a004c0570011003602b800c9e97015c7a54e8d80ae3a32745c0571d152e3e02b8b8e9a63015c6984cc980ae33226a6c0571a9932d602b8cb4991f015c6474c1980ae30625cac05717292ef602b8bbc83b7015c0ed4bb780ae2eda021c0570085011602b80449767015c5d9406980ae01a25c1c05717052e4e02b8b92a1530e641c9818b2151463659a8a0b16a9347e3c88d1f0dde125403a4da786aa369a8c5c0570c6218b403451898c9232a28c3c0c502c216228c2c3430b821f8a4cbc5bd132d000e1a580c5000545de3fb87fb166d45b614483069fdf015c0068feea2d3201439f4e7180ae19fc3408e70a2c3148c292858ca2bb015c0f68be70da6148c89d513f969e0f6c58351199782395a889cadd03fa2ce2880c2c3045e24944a789eea17b0f6c18a4e978eee1bf474b50ad8d7e1b0c28e8578a12f015c89f400380ae4344182800320eb0a1c0b383cca0d70a2c1448308a0c3015c38e84db09ae17c4021504f80ae2e0c3a04ff180ae00347f84a7f80ae0cac37a8a7f0de141162a5861317fe182c80dc15b192d3ffe7ff886f10e22cea7ffcb3d10ea2d2a7fcc86f10e62c1a7fbc5ad1fbb028c0784ee583263b922acc4830ab212ea7ecd04f0b393e8602b86370c7601a27cccdb30dbd20f643583db10793cf63a3873f055a099a797c0570016002400689569e5b015c3c58f1a9de70aac1334e89a2262d4273dcae910ce2bda736c057113634c272fc05708ee31c436786d31b02149414480689cb3268c47285b70ca232a272bc1fd0e0a1b8271fc369114a39b271ec54708c213f271dc05709e601a431581310c1938ce076832e9c47078479a4e1b802203ca70bc7a710ad325e0c48c969c2b05740db4e0b85660aac3a04e098e1e1bc26fbc7130de137d609b83989be3124c2d54ddf993232926d7c797109d36ae23d84209b3b03ac03c4d7d831e02ba514c53f14510c6e1f1831a9adf15e435d4d438412350a6b6c19b135135762ea85aa9aab08543784d398a9a01d269ac21103ad34a606990ce9983184c305815b0281325e054814098ab015c4298a7f109d300619a83d112e52a7e02b80091fb92a6e2a7873e952f14fc289857a9527082419341bd837606f40ae804102352a3e20490e095171a0c6284a8380ae002c0068009139d29fe0c78bb294f70ac40394a7781de16b2039c05700e5107e2df841e94e70cd46b74a6f8faa3a224fcc5c713f129ae02b815700d1107e199841e949700bc7cc4a2b90da418250ac8791fed25ce43c8972834b022c0d24a0f942a3e824fcc3431c3527be43b8d5492df1da44b749db90fa42f24a0c5b71ff124462a88f2c91731c3479e483b8c0e292a40bc80513f11ef640391008a5f023c29747b3900639ea286c8051de510761a7911887670aa47ec43858a8e1eca191c1cd102d0a6e05490ac81fb015c0058009001a260a06ac0570016002400689d4812b34a40484093815238ca048c057001200340058a5280ef2b341068b4480eb015c64b407380163cba02dc359207901661d9907480af016c02c8a9700ae29bc039834114f501ce02c891080af016c198805714fe025404881ed0e5a093202dc05714fe388c02d8a7b01aa2a5c37c807301262a2c02b8a7f0e4a2a4c43d87e31382300c03a80771bed021e1a383f9064d01de71d917880eb015c53f8713151e024c5458725152601d403b8a9f0f521ddc04380fd150627a454d8e3b1be103f62c889db00ae411c53f40d580ae29fc14d8cb8812f0f8c189408780ae36aa02dc05900b601ce02b8a7f01fa024c54585c7117229aa02dca971bee015c53f847701262a2c54b887f083238ec14d86cf0df21cb4392917f0fc629bc5498a6b139a0b0c0d188cb0856) (ReplayFast.packedGroup 6 0x4b6e3eb8f0505c601e213ac805002213ec13a52d7a5ae4b6459d886b16054b66434886d160d4b5e5a08b4f11022c3296ac62b00d14b4e03d840ca5430b841718f0ea4df49bc95052d1890a3a5a967c16502ce0c1a48dc08112354b361a492b8a5972bb40698aa4a59346dc92f52c78566213a962cb3d169622045844c73868631ca904d20925133fe45a58877161148265858b5110fa2d328d2c34b25713f7e8db83029df30acc904496592ca2cfc4368b0a92cb218442f8b029237020c20b438d85ce0ba403e437f967e16e459442758c26056c0c5814082ab09d440281551c160dfc2388fdf138a0e34257807d12361c8c38887a912ca3a8a4e2c805071a213475183bd87161f5a1c6c8050c1a0e34714437fa07e0eec1de837f234a01a24b2c38b1c5105d684b830682ab201413a84650d96382c2388fdf08ee11e40aa928908e209d423b8fdf100a382c23286cb08f205544888009139e05d4962491b801244720bacfdf100a382c13a84650d9611c423b847902aa24447978009131600e4014892d123601d432383cf0df2212c426867b0cd6108475189dd255642dc07e824f04ce12142db826904f21f3c00a88750aca12cc4b289631a2623ac6798b85132a0df42cf87790ef63e5480e817511a505564028e0b0df2183477c80a50282162403181550b6a3bcc75189c5258b104c9438416938b1dd477c898b006a00dc01c88050c1613e45ff884908421e2c4ee80fd0af2005424286c1216e15944e25289904e4a249624ef9900a3be400452c59096104a257c0090a92202425752c3a36e37861718de0a50f0b7494352c1a4162d545a8886316994afe579877715e941fe56c907f15854a5e8db8306a4df49bc94b887716194af605d80aea577020c20652b985ba0c1295bc5cb25614ad630780a50b114ace4528be8a56316b42d58a9f01da126401c52af817e01ea94dd29b205d4ab622e84a0a4d749ac583887916754aae267851b0aed4aa638f8da8a54f002400a528f85ba34aa905d20b16a621745a540a5814a4a3a952cb4d1616220459f5273a4e62d545a68869167d4a8e032806707994a865aa8b4d10d62c2a94fc1e3051909d613a8fdf253e002a905c85b24153f7e0c9818b1fbd4a7e4028e0aa53b22c43f8529b9efe28aa94cc405080e002a94bc85d24dd4a5641c883724ee1ddc93c52938faa075a13ac80509f21cfc13a860aa5230b9c94380c703c601a2947c15702814a0e5ad8b19164e16dc59e527fa4fe2d4c9418b54a51b1bdc0e987d6a517444c56351c387f2470a307c8050c1d4a263fd8c1910594a1e8db9285868e0c02941c87116814a0621a84310f9d49fe940927f16a14a0642d8865167d44161ae90d09d134414744527f90be2cf293ec363060149ee5aa8b290ca22cfa93ccb390ca22c8a93bcb4f164a194459d52759686121458b5273a4e22d3c42f8b3aa4e3217443a8b40a4df2d3c4308b06a4db2c9c3288b3ca4d721dc43a8b02a4d33ffc5a68b5110f62cfa933ce150d7949963ec8a829e3701a42798f1a9beb0b7c40487410eb2332484b8df4a4c718c473a4d278e2e349a930c11f1dfe011a792c8071e49387e4028e1ea4bf07b41ad8308a4bb066434d817b0211496e339866f2407002c90150959152425292cc78d0f1e2a7a92bc7cf0f920a8413c872705ad44168828b0910c22d4a8ddc069236e46ea92ac521236d494e32485b90b2d49462ef922ea49f1a0c3429120a49b1f5c17082e300713af63ff8ebca427081c90951c581e24714007924b8dde1bdc38a8216a49303ac2d9524788ca363a922c2e305c24862921c5d122b149062e8923d018a16242908e8d20e207a4184523f8b5616b424f80e5153d414e0d081a320a548f606291089adb35b4214523b8e2a1bc25c5c123171548e643e83411f2148de1578216a4671a14919410d821a3f7291ac7f7110a4682919c68300e526ae02a89ab0ea548c6205867710ad48be3898e5ea45b2adc5a68f15167d48563428683245a085490a82e724321bda90ac215065e48542d48f32a45b0ba400482151c6548ae1738078a453039c2eb85aca44f039c1a8832c9be317346f8522584120cba911c40908160032910c6150b0d2dbe390849116dd487e3fb87d69e97003424c8f4aa43b102c071832ca20f1e44883521b89f645a290cc49d0071485e07791c4a42b2d641978e33238a484401a4b5988162d62902c2752409484e38a86f4a3fb127c1fb83f523f9484624e86f6a41f1b143378578a41b3064417520b90de2d3a904c2a50f9d481e0ae81b8a40b064c2a882b3240700240068998a40306448fc42758aa2064c159800a846309d415e8230a3f747ec19551ff87ee01d416e834707ea2a7c19551fd801647a28fdc6f723f31e7c3ce8a9ea3ef1e4c3ca8a9ea3eb1f443e4828505ad47ce34280ef0dda16ca8f8ccc90f9947be3c8889310a947b627d8f3ca3d70b741a48ea0a3d3127424f80090071479e0068009001627728dcc2dd069246e28f2c87f01a93b7610a80730f4a3b728f1c3a1135147861e081b8a3bf1a0c8ed4eb790023ada639c5c70e1231cc8d151dd8496092414082daa3b71ffc3d08856a3b30b741a48a92a3af01a423c858699070d1401e87e31906041a8eac345007a33143f151d385020b628e8c5410941473e16b8d3ea39b178c7d08588a397))))) (q (q (q (ReplayFast.packedGroup 6 0x7b47df86d5271e3f6a9d9d2d115c62d149d28b4b0eee1be47168af725822df44f08db11b7a2b32968cdd925a14ec655b85c7270d4ebe1a493ad83da3f1436a53ab81be00d2968d3a5258238b49cc86f90fb22d1c57c8b4d15ca1ddc5be89e11b6231d436f81fd159e1cb49688b1b247a2adc19e8e24a7471b243af913aa5c703041844085810a4e8c10792e2a75316cc26385aca74f36047ed53a5a7321d5436a81ef1c5a079c79e84f3271e01a29d0cdcd13a14e3e063938e8a0f230c4bc850682f705ec9d053a383a20212149c1fb05254e860b981088a0f12e425d85070ad14e7e2de80d119054e760ce88d2a73718949a253998d8e055283dc56520f53b8641c88351dc21ddc75f5367a6ce2d4a9cbd18b0c194e5658d848516514e4e3cb87cea7231e5c42a535989f6118c8b4854f26b14e3e8c5858c973704fc1cd8b9a891b123403e51bb86ba46ea7f7c0091fdd4e36005800d0012479c2de898aa2730b9489c52d58c4e4b529c5c3850b65341e0068a9f1a0d4e2627c878d22d14e1e3f187d9159e0d1455b53858b0e163406285f2926307bc0ba41a991ba24c40d45383801a04f430953818aca2c3a78ecf1d1fad4be697c8af8a6ff1e2c5b8537d807200d42d8415588e205529bdc72324e54de622787e708914dde5758ac1162a2b5c7408afca6eb0ab415486f6a6e721ec58353718c12181c1cdc39b26df09748c5536d900a4d929b5c96516aa2d0443c8b0ca5fb201498b510fa21e4bf21d8c3b10d79350e3ea8d42a6d34da45a98b0910da2cf29b4d36910ce21945815369968221fc586536795c60f6c5844b6196c20cdc19d8abea6cb404c4fe931700194d8e44587b2a6c31c443d4499d933a258a1c4c809071218426d1c2eb1b454d7e34082ed027e1ef425752ef8f32224c97743bb877620b29aec25903ad44fe5a1885d1691446e42c911b24d13b8689f8ae09d7f2c141ed8ade93074c8456c4155930620240aa82df1dc214842c2918b212e3afc0ba535b85be0eb48824ee193063b842c186cb08f205d2770c1551306162406382df101211e484b8ee100d14d668b4934ba62e1ea21c4c3890e8d3c460418f10a6934d645aa511d842a0c9a4eac8052601260e4c187fb0c5e4d2a4dfd2751649261e1f18c7d16f9260e23c911d0e521cac38886cb269227541af92c3250e46dc18483010b0603145d4911f05c243d44ab898b130625c44ee89d1130e26fc24283e306720e0295ac5790102150c95a49d5a23a4d24391871125c21cac4ea535995f62d245a78ad1161a42fc57349d5a4de20146e68f0513a94d2688e93590e224d229acd11d11063eda9a4d11d0d9611e49a4888f19160d7c8db858306114d2688e88010fae1cac391815526924a946ec8dcd05c227564b88957002a27444ea8983217e273a952d26b25494d26400888d223544769a4862f2239377e59e9283164e377c7f55357967a2c645a99283164e49b46528bd719514d56961929705c226b29a9d2a1252d4d463bb8b72a64b3a04992893a9d0307f47404bfb9a262fea5b5cb4716522d3459f8b6b16354bae0718a9e9ff33fe4975534f9efe2dca9a6c203007a02ca9a5c82d08f241c29a4d11d08f21fec98d5347a05e3f2c41a52f5a5ea426c2e08b0ea68b178c8ac534380e62a7c19652d18fb22d345a38b2916364bcc96853419c2a1afa054c0a900693f5e7eb8afaa67f344c7de533d87b62ba2936d26d16a54c5698a88349b53002c6d446b18d62113a99dd2571d454ce63ec8b46a5572d4c3ec8b549af335e45b98af925562bc288ec8050fae0b8c4028f05223927f640289fca66f030c8e649fd89f227f2163c257058e0a327e5cfcb160d4cd606a8f2f205e480a999c2dd06920c02998ca7b06594cbe59c8ced16250dee5918d95156109ce3dc82730f690a661bd829906ed4cb6004813526574c3c0345329a4ca39c2993c48513924c965cf8e56a6472bb456c8aff07a241fa990cad719522b7a7b0cf6115114c7e57b8acd168a2d2c58490bf15c54c760488f3314a54c6e838882ca63313cc83840a3814600d298bc73f055a1d1a98ad3130eee2b8478b8af4a6272bcc78b8adea62301fc3d4530f8f46095c751530d827601e2915c2e924554c2e3d3820b0ded4c260f4830083c71f540f181d704fa0c1a983cae907b62b4a982c5af01463c3a981c2611d454bfe098813b25fe01a26bccb0d15fe35e458153018c164bdc30852ff9f9201e297ec0a5060d4bee5948b4719522c6a97cc3d115c94bde0c680a4a5eb2aac2de8aa8a5e72be41f18ae48303183c35e818125694bc657c83d716154bbe16687cea5db0d7c18152eb969a21f458552e984ba1d1a2a9c7970aa5105e3eb82ed05d63c3a0aac1550b0a105c29086cb02e94b9e9728b3f16a221fc58552e5a5ca2c2443c8b3ca5cb21c44398b0282eb0b7c0ba52e39d461d1c27c87a89b5349944d6441782aa20147058417100a004c13a89110326003220bcda9100a382c97092db082d4b864028dd8a55727a45764da9900a382c0aa92ab04ea36a42bf8dd925b6103496fc88f19154aae302884d22d136a60aa862502aa09d48c5858508ee201470585211bb236a4955873525924b7a955c8051bb2382c365878b0e7e3a8c27c827d25560c2494092dfa5b610326d4cdd90e2a1e6c782924d1b514b7600492651fdd) (q (ReplayFast.packedGroup 6 0x1aec0b09441830606da4ecc9d911963002a1fc28700d150f61b687f2a8772b447ba8abaa8730c8c3a3543781da451aa1acb8513661ee295ace5919d9060695a8180a2ab0f3c8aa42b3909e1e841595427855e087a996cb4d0eee2d52988c0812621037e06f9399265a2004a0c9434a65b4e649c79427265941ae0f7906b0da94cb69cc8fdb265950d62c393f90fca214a9edc03900fa4f6a85ac2dd00fe0fdc10c90b4a86718942f08586a8632b1c56e90bf16054a9e00592a6a197432c36e542f9a9616ca0d8c3650bde03040d89260a65b201436a935903de079c79e84f9265a373403d532d8f524cb2a16c28105060c1aa15c88f22c550a60ec80b12571509e39180dea84b31e474054239b6e0c62a10c5cf20353d9e2f78f6699f7121467d501ba03616b2a0fc1a30215507600880f0a03716ac1c2901a9e5b2be458d8acf16163cb4572541b87f60ff4a00800b001200344378014991b18bc646541590fa21fc59d5373a6e62c0a9c5c6250c15406e305901b0c2529ae0698339062d037e06f9399010a2004a0c8e1f1702183430584f314d61e8c7f7813b02625052535c02714d61cd4042880127324e2aa0cd3992316505e0f78fbea82b26b403481e51f7d30be70f930d185d504e1fd83fd1fdd50460f786d4a81f2bd455e8d8b15d150365a1940b960e2b847408acaa59b07b496652bb8c5e4fda6afc3d11abd436e04092ba81bf037c3ae808510024e6486d5409a07e30bc143815900d129ae0428801273229aaa03cf0500f14ebe279873e9b2322548b140df81be009c6c852d5912a44a271dd2d51c76182a6c8d399010a20048338a6b0e69037e6c880850f461e849cc880101be1f6496d8a8281bf037c3b08fbf275309ec5c640df89f6387c06f91ec94d74fbc8c593970b1a182c2798a6a9b234e6401380851002364439a938ba7fe4ea49fb4d91810a200401393990e5a36442be938b094e4ffc9d7532da4363a8a981d303265a01eaa02c35b27594e2e0428801109e4e2c45a4d919002020c27c94031b221d229d4d3ff18e2183426a84c727514ffe318918b1fb63efc13d8ea2a75f18349fb93a982623f6c51d93af25fd4e2e75b93ff27160fec9d48d06a80713e451953ef83d63efa822c801208a214a159c85305664fba822c2b310024e2c9d48bb3208a2a7a918d23108122a0a7efc35b1fbd50061fd83fd15054ffe1fd938b153d4f269e48b44a77f1e648b4c3fb10a93cb62429324804f009c0428725273245a2013cf2d004d4cee4008407277e01e2796c0850f7f20043c587550e8209746be4027810a009c33587250d0219fc3df8e2f90021e2c3aa8f2d1c5e1d04981933b21264bbc13351698cd619ec3c587c390764e123dfc085004e1c949cc87c30f7e19ac33d91690c0a4e129fec1ef23164e12013c0851002009c9cc808510024fee3c5875526bd000e16e8002a7f318342c6818b01494fde30680a50b194d7e705874124370c8c36a439b9ce21e64202880124364d7c176839aa7b313e49ec53f599924e229f9c6470d314f267408ae28c132a349e48a7c873718241cd53f18102020c3cb840d10a94fbe2058a82a71719ec400818f0316184c9d4938aa7db06cc36053eb86ce11429f4c4050aba01ea717ce2f0cfe15da796c06500ce3cb29b2c4fb26c94e3e031938ea7cf200433d884e9e5b20047968068a7cb22147db53e381c200d2796c4f31e594f86980858c94e727846da8a72a7bf0aa40e8821ea7bb13ec03d4243850e0a0c12153db8af613629ecca331af94f5e835918aa7ab2cfc2e38ab6a4ab176c91e925508d24a8292ad23d279e49548825351969a2c2c9a88af8a7a705740af83029d733ae495053d1913e20bc22981af19694f3e2f39158a2871d648a1535d85d64d729e6c2ab0729095612a8392a16f003485b474599921e3c3a253cb811e022c350517b85ce45ea90dc55d100a486c4d6875b199213ec8c590c4a793023c0448a81090a12ea9e3c36115694f161a48ae2a7870ed40f482df060147b6402801323d94f064548c2683bb077412d828c807f00fc25e53bd89f628ca8a1c4f3228535f640293bc97370bb45cd8d7d0011486e2ae921b13591576175855ca77f0bb45cd53bda31646ca94fc25b253d4ed616f909727694eee3ac84f30ae211cc3168526a773022c04684289fe300247f853b5900a0e541c9813727694ede0648104a76b097403453b3806200bc37053af89e6149a9d2c89d105d02164028084a633032461452d1819204228e0d1ff065146be03391c09e7346bc9519332972b02fc2c646299e722e52042d399010a1d7436a81ed273202143ae86d525a21cd431483c3172b07bc5ca903e8c531d743148287172a209c83388b29e730a1c3ae81e720e213cc79e4629905a3ce431488b2a5a302149cc87671c5a436e36a81ef03ce2e5479e9319207d3a4e3b3862921b5021695593992766021416e93ae81bf184c0ad8fda810b4ecc71692d115ee2d449d28b4b25822b3404289e71196037c198834716120e8c74940df810a279c46593b325a24e949608e2d15ee0b745668b4b27324e8c9ac86d503de079c79e89ad09e601a405d8135060602bc1ce83c101be2c2455a82c307ae0cfc2114085a7664b449d292c11c5a2bdc16e8b4516961ddc41b8b73079e2c241a393a3010a0c9a9d9d3992766) (ReplayFast.packedGroup 6 0x200478280ad25a617943f680df0d022134206883b0b0e162423892aea5a702b486d88011e0a129c51d8dcd224f4b6c96950e9946e2e5403d4e2f9c5a34043358681235a38ba660c363278531465828aa715fe2bf455f912915a9311e59c887916092776a358b46815b20044479127015a44944ee8bdb801a0024039800b29d12776400867f193d13d63948bda815b223c89380ad10024384005867f18a102b640087d7224e223c27a80ad10024384004867f188d13d6893880113ba19fc03e84f521d233024eec801224e460c447933121c2003407e89dd1dd625c24eed121230642e40068f5f13ba50ac894898aa857179496f4f158b761bfc78a5331a24e223c400942b07f20d4c33d88511e1a4cc2a7bc3f906a63d5a894c48503fa0ce40698a171cad449e44788010d0244a23cfc79f224d53d625094c2a9e708341ab8a7f1d4153c644c87eca9df2bac57a870b157953b62a58461298553ae3cf87489e67004c00584a10f4e3ccaa74c0390841290e1b28a42a9cf1e9c03d84910ddd53969e981baa9c7101470b54e18f4a126c37754df914a2fcaa6ecd450015536e58583db15c953662a685510ddd535e15382a30de1535635486af0fd90ab615482ad0de1534e12e875b0e8153465868f9115a1533ea61807517661bc2a66c03700721bd2a65c49520c15326006800b2965531e2489462a98b0f6c63e54c38dea29ec37754c18f3a02522a5c54b0a8e1bbaa5fc6f10a9e1bd292cd25919921d0aa5ec6ff1b1552ee0fe877718f952e636982890d9d107e5948b4716362adc567841f15c952de0f78306a96b0db477f415f859a0fd40af54b3807200d42d94eb386d22294759534388264d0aa58c1fd157d52be5aa9455295b36dc78c5425a84a2beaa55caf116062b747408ac6a8ab2be4a2a8b0aa9531cc4a5053cda79a0e623e9c7d30f920a9c16b54a781de2a7aa52ccc90d9d50c626f84dd0a3615eaa07d40f0f6a1594a188b3ea81b503457a54a386ca516a99ec3151eea4cf2a50c36d28b5527e395949d86c651caa4dd0530d3d525ea4b8bc8a9332bac88a8abca92f01d4626549580e64772a2bd45716862b243858b14a9230d5c75852d1a5a216ca549c2e507fe2a4a8dfc82d0a4e465268ac0e71a29057e228844b02be06e263ecc7d106d1d5e8df8756a4fb07b493e5143911639f26fac2df10120994a488df50f1a002c09e83992286425aa49d36b106952463c782631be9523e3b48ea6a21b0b7c0f3910ca91b018c0f78bb6a9170d94a4354898e560d8c8ae548785be425c8a0830303de030403454858daa055436851118dfa4442a41c3d9057610a2a40c56517761ee2a3fc4870db93c562428f14a8fb1c8c812547b880e214aa3cc7b71baa10aaa3bc19f0d3550f60cd869ea7d300c4016802f219d4cee5418733880e1cca3ded3e905da04fc3de4733827a368c03f868127064cea2f8c5f10e6650f29c1c4fb27054fa640487a304c64fa427d87489d831cbc76054758e562f9a656c5eb195951ce0f6913d049a0924151821ea8e33fd474f546f85c201ea766c3631d9951b66ca8da51acd50de2049436a8d73cb4594546983e237b2a33c6fd19d951963e88e839d061f2aa2cd1e721c30fec870543791161e64428498b80120034005898aa6db0db47584907920e2caa9b0c7551c154a5614187ce8a3f147c2bd4b9b90122e6a6bcc831252925964b28d78887b226421e5241801e4d82829c08b20a531ce43d8c72a3ab10248ea4c838b92320a81ec70d20791d5e3ab8eb49fa71c4c7e951b586c24902719c4fb26d9350602b91b4951f1ffc5474bd985d238ca44ecfb71a811dbe44e876f1d162f62815c875205538be9c48e2e973704fc5cd4d79906235e29edc34728b133ee2db8cfaa73f00cc9ed529b90be4a6a880c333220139ae4018e6a887b178421e536185d250da0d4c08d03514986386939ea42b152c9b0511ba2364b02829c01920a547563d3921499071c34641503d8b924752412d03d24c11d5e4128756a1931c148644fd38bce3f4a159c7ff0565506ea0d8ff8a70720249c14f1b900a3c6a8d9c8072365518e00990e49067217c4194d1f8e32347a3a2c0630e89500e4029402a7d31e8c9f452d58cee4b52974c80725d14dfe3ff937e895f12bc72e427584ea387a8dac28b236950563fc8bd8a31316dc8c44a8b8ffe2a2a827c7f9209d10ce21d8432a16322548584f31842a3cc278ec3711e394efe44993bea6e750549b94d4387ea350a749c7fb1d25368e4038da2a51f0d1c94752f58fb64bd292dc67124b5472e17091ca928b1ff44a25205909a4812670c45f19c1015e1458056a8c3022c046842aa8bf1d74368545d8ef22dd29c4c755271118a63fd875d0c521b421bdc37b15bd516e2ee87f29deb1f4c77a8576920f2bfc4368b208257241c0955425961a2d0455c8fd715ce2b44a128972a6fb16b440287550fae1b4405581cf26f951660f6933308820932a2bd4570e0a1bf45655457962e1bfc560545595ca3a045675453914e30c2a28c1ed266544f60f3913ca89f223c3f751678bde459aa26c74b0f6926c61e881a301a60cd46b3893d1b6a32044a78109234610a401d8acf056a26c298bd3172871512e09a80aea8930d9481e44a989be1384254854f288f436c42b544598f2359e19a8d66a69349bc9a454438d86))) (q (q (ReplayFast.packedGroup 6 0x4fdc3b287a306191d963128b810736387c9548037001236a2186d3031fb61b3409a946f221d0a0e400839b0c1613cc6be93b50ec22712140ce3b02761d840f2807883a70e6c04880371002074c3c58027061a0a043aa9389204a523477386d11d464dfc9cb930306450a06040866b0c62462c3168cc91f9215dc3e6827905060a045c68de100f119ae70f860b0c1a13cc0988cc925fd0c361cd87be83a70e6c04888010fb21f0c0e9901b0f3219ac0408765231615fca0b41d381220e6c3ec87c301be00dc40092830c52376457281d316362d3459f8565168e2ca4242929916d63f644b18d1317822724370830d0fc51f0e1cd88011afa1ef454b83bb267519ae400839b0122037c782866b203600dc6838a8b1702312440b88b50c621604720842f086a0c0a335c62f185e19aa0e9c46503a51d964008e1f0c1a128c0c48bfe877718bc3b283ba8f3302441cd87bd01be1e8c03f803710024f9c75b83fb116a19ae31792bb08f25024a2f439b873619ac33f8091006e3cb473887c31696009c3cc47c3806e3cb458c8091168a19ec59384851ce21e8c3358b3d2506191c3e14f2d8736466401b866b01221a0433f9031004e1e64932439b806e19ec33592830c8e02444009127004e3cb458c839b168a2c9c5848af719521d545f389851bb22b3449f93c8a6733e4c3e64f2da24e024401b802727ca19ec400937d0fb21d545f38b4716523764796515b8e8609e43e65127806e19ec33592830122191c8188b191ce22cf45a28b2716961e8c24287c38dfa159489384b308ca1f0a893d15b12c540c601b867b0cd64a0c3238091224e40c430a87d9081940c604880370cf619ac941912726724dcc3808647270a11943ec92fb20622daa9bec6810cfe1ef493253738fb22c6a893c62f0cd600dc33d84af224e4e12968c34b0651449e9cc8628895f18bc34088010f7a12bc4b39127258b0e1c90f52998df61c0458b4e1995c64f246b393c7159912c623d84b125a12e7623894b896af0b440f4824c83cb07943684a53818a0c223ccc79911260b34a32425f85d6002c12f9299072510365a38b291636121470c427586c245720c5d37325890246400840d0cf63af4048827514a6062c38793fb0afe4df2529c40d012219ec0c586252705062e75e8801170218349fc818b2732533a048c79b0cf62004a7193d9173a024241dd1e90ddd1036400840d0c4a19ac60e8b811c3e3af40c584a100ea1082206c79b081a294c31893ff27064fd4956883a94a7294c2068ebd04ea1e6c4008b8127f2128441dd3990ddd1036767879b14a619fc340883b081a2d5c250931d2732029c2c6538390021e6c4278ebd006e462c3179403270622d41fe8090a7bb2d345678d8b16154e0e3d38e17109e0fec45a52a9910e3232206c40d08e253f26eacdd521d94a3656e8e7f160538665a68b3f1652386458d4f33a93612ea206c66b006e074e9fe86d2815b082c91d4037815a103438e88010f363b3c37786f10922074c6e68036815b1034056867b0b9e42cc24e92a11d9d02b620680ad28421e6c9c1928d0cfe3ccc9568c3ea51b1e6c4008ebd288e09d425084210dde4a3415792a89e674e0c2068ecf0f36200433f868110763ccc048858d2602029c9ee5383881a294e767879b1002259c3de82ed152e294c8939382a9fb19fc34094f484f70b7c0ba83b504f60e62a23c7a5288d53ee4458f6aa86b2d34a1a8b06a96b1e445d85421881a2004807879b204637fc52984fb14664f5e8c5847127c1477610691dca7431ca4a74440da5c21032998c40910ad449e33f868100191036716840c9dab17a4a5a4a97900219fc3d093d89363381c7a144a9a2523fc2206d2d31daa037c400840d0b9e397ca10440d9daa037c206888b1106223442c80ad09522be45a68b0b167e2b9455b8b290b7626c2254d1270d22179476a80df081a222c44680ad1002010c2548a970c1618b42bd90db102d449e0568045224e527c6285127881a22344459435008a21640568801293e3c149988dcd224e205c2538a3b274225c485f8956a24f373478290db094e28ec8934ed5a5a63b5205cc0b90b154b4e2f49159018a0d949eb85e906ca2d9c0aa87f29dab1034423867b0c8e222c44680ad1076409c0228ed5160a2c1c5538b0315fe2b5457e85bb090a3d0c4c08d131e2a527c55f4ed5881a216444688831116191c33d88471076409c9698af9169a2cfc5728ab716522c6c0d185bb1ace159476a869ea5a71034446867b108e20ec81392d316722c8456e8af1155e2c4c1e8833529f3121463b52d3881a2234445867b286a216432388471076409c969840d111a222c33d9435015a216432388471076409c1d1804529f22ac45518f5b293e2a82a7cd4f918020cd44a78db51ace527c99154f983462b5c56c85650b7e1a7c4c98cf713054b4e5768af315a62bac9698aa4a9d3179472f546b8d225116022949ea86b2acc5708b3b164a2bd4a15d44518014cc65588ac916462bcc56f944513dd4b4e2dd81a3090a15947a192af9c0e1a7a206c40d208b0d8c758440da5c21032717c4850aca50d2206ce2d081a178433580df0fd910367db80ad1c5e4a9482288011e0a1034957504590022fbc33d884f0b9e411480d52af9002214c42888170d021e8c54180d501fa00247f8800d1e5e448485f8014881b) (ReplayFast.packedGroup 6 0x87e158821e9d430b8c7ef4cf1802203e25d4c7d514ff3a841068a7e93331c4c36746c38a8a15443614973818e41540638063163a3cb455c8cf1161a2ea44b98e8515ce0cd480d830724fa079c568803d0b1218547468fa12316056c5a090110b8a068c6c084710d961b344cc87ed015e22c4064810911f623fc4c9869b0d42191c7a785550b5603ac23d9119169247dc8f49031a9ae1f3280dc973018e3c7e0318c4e9d0b031c1a68ccd25720c0c36581670b1d25ce5d48cf1161a3cb455c8b1d018e01942da85e10b9e2d040d190111e3e2b9c966834d15a20c0c742833f007a41c484b8b371e9e2d5457d86190d36264c4cd88ff119604248aa89729e3f33c42f090111e3e406a808c0c700c6019442c936b20e23a348954f1f9e5a2ae469780d319e22c3419a85e11682068c2da8ba9163a3a141b18ad1007a042447d8b871ace38a457d4e85975240449c793990bc22d046978cf1161a3cb455c80c7060a1fbc36688b11d0a3c7a808c0c700ca3edc8389010a03717845a08d2f0b9e16d45d48cf1161a3cb455c80c700ca3d3c7208e0f16aa1854838912b20231fa41814ba999e22c347968ab9018e018c16e8ba915ce11c49c7858d1b023a347d085b51a5e2d549b58e41168133c67968ab9163a031c031835f1b0a3d145a782dd17522b9c238938f0b1a360430a8e8d1f4216d42e78d2f24e62d047a78cf09fb30d7c7a24f1f9fb22d240318f1e9fb317947e4c4771b013a162c88b1d0b8a1c8c0638d85161a068c3aa86cf17ce1b442388ad103ce2ea44cc833f007a37347e48ae701a6042447d8b8719e6359c5038e849f931c8c5f38d8500c60d341818159015e03a4a7a91f70106473c61f4f2d9daa011c75b4f1f963a12142db86cf17ce1b44232847908e22b4402381e700d22ea44cc8705018e3adc55c81a3067e00f425c896312da33cc474918902122cdc064944a9d6f031c1b285e9230e047a31ec8991052209c31e907091f316b407288f89ce32cac697913327321fca144c2df06064504063828900d139063498591166e3d3c30c8e0e9c77009c5774847908e21240ca4a6f8b5616bc3418685015600d454f87a314dd38663d0879b094536a67ed86d503de079c79e851700d135b69d491ec991b009c0429399226505be0b8816f0629312657c8af510ee2ba2617c3351569301e3ad8c070f95307e00692a682db1c545f3414b82da052c8084c1d8806214a5ffc2c303f240442144ba38f4e213a5cdc1ab27d52e567f791e5216d0016002881497031c7c6c44b6b88c212825acd1f316b12d7e38786ee952f081c8834a3b83e2441a4e2c1a3056a10a24d6d4ab167126861b0824491f30024a6448cd90ae23344294817912626820e8c1d1042d20060e5821e8f8b017c6b647bf83da0d8418047bd84021b7a345c2dd0d151d16106923a8d17038c968468183462aa233fcaf115ba0f4458146538ca61a2a33dc33716bd19ae3d193308adb0e7c45e439b89421bda164c7112985050601688f881231c7c3cf4037a36e112a013c66b231605043c5863119923f2440093bd073602449dd802700f24bfc17180bf015e063c42b4027812205043c58037004e19ac8c58631199215b416493e525b915b62b684f922b519ae164839b006e05043c593e510022e0433592dc859302440a093bb059218c43df42c990020e6c0a0878b0f7a01fc04893bb1c3e183405293f70b120b2409a8f0500f5133603f8083299e3af21cdc6810cfe00dc0a093e5265205044008745012200dc0a0802708ee0e6a164ccc900d20b24266439b90023c143de867b012216345ca90e92602539c1cd4745a31618143a247bf99924caa38cc7c505421d02246caf71c322c221ddc0411eb9009e38c802684ab102410782e7065d05060a09067012105060488477091a05048c5938304aa02fc3df83ba8f87015c8b647bf8f7a2a5c5cd4255891a05049c1918b04aa0eee06f94b8828312344008b811c3e182c30684f3271e2e5403481410776501c9fb43bb806e200409e83bb25b9050603f87bd0281123624687bf0c0a462c318880127fe3f6c7df87a328711efe2468801271e163498084f3282e01a2257c4092449123624686810cfe00dc3de9328891b20043178ba3095e4c04279938f17064c6a12fc71329710956048847705be20048c5862d03de0ed43df8255091a05d412f800d0b024e7a12ac40504a9123604884771002259c24647bf9002101c09e90c08f33131c7b747658fb22ca455b8efd15c91cce16f93708737118478f42818922118a09dcadd1546507c56a4091812204ec3c5839b10022244427409182761e2c048839b0502037c400875527123e4c3a082838da21f34150832283a70fec3d1885482770a0c312809107360a0406f81d3006e200409d8765050700dc0e9828101220e6c06f8801050604ec318918b1fb60c360f786d08277387c305860d09e604c409d80691fb607944d6428385062e043d0940323150a0e01b81d301223fbc3cc84a714760a0c318918b1fb64c3a141c09107360a0406f8801006e074c7f787a31dce183418693f68503074c01b87bd152e1ccc7f741d3873620040e98859183e0e6c0e98859191a00dc40092690c4a2e04a0d911a83a70e6c0e986251c3e200460e80910506037c14087658c4a0a0c400839b0c1613cc70f8b81183a)) (q (ReplayFast.packedGroup 6 0x12a6005800d001200e407b80fd1ebe479c787912109521cc49c692031b0a0354787912114e642dca64c8a30bc20d8c3fa538d801a002c004888b271a273c3fb91a0a71b009c5438009001600347af91e71b0a0354787912114c61c8c73285e10bd242dc52f90b910f2192470751bf801a002c0048f5e99d31c8c6744f0f953e01cc5e44a638012002c00685b51e1e479c8df898b14c616fc85c85b5001a002c0048033153e1a3a531d1bf131616d4006800b00123c3c8f385bf21720d9453151bf94c616d4005800d001200e401991bf271a1f9c9cfc47709b94e3627a8a62a37f32bc5314ea79792274271bcdb5129e10a26dcc65b1b71298e0058009001a16d47878fef0016002400691e7271a298c2e090b9279e18e493246a78d4e38da6bdc00d0012002ca664c0980f201f403d886710e6480c4e787671af51906604918700fa01e403d84770c82479c00a90b7070e00d4a7391bf00ca019c3b88ea7179a1b5437c872d0e5203f480d8ff11fde2a1c162894510f6298c32480d512ae0d04a6487e313c2270499a8b870fee3a0441689d105f6451a8dfd4e700fa11dc01c80330af64e7c26d85e50e26406c27e875d0ff21b548df9316a9cf11dc74687732821190682185cd0c824e7a604c5df181153763929024a99331d467b807900fa01ec2dc91890fc61f644c586fb139e461c60f54bf80120034005886710ca216ca59c0d5216e0f144e754af8fb23fbaa55c00d0016002441c8ca50c8e4a76a5991e6a23f4a7488f80bb116225aa94ec36326624a72a3bc72328fa397c84e511f968e2cfca3b85cf29561f5488f940308e23602a55d36b167e38a43eb94af100a4e72a4dc58b0a4239d2400c801049951de349937396524dac9b95231909e214433a9230872f191c33892fa87230e5c3ea8390a8df0b748ae53e5a8ca4f948fa40e181ca0384a6e80349d0731a4a6b87951d05512e2d481912985511e1e79468a5bb0b741708d4b24324b72879c5cf06ca3adc06293f50236047c44d90f29bd70d9416e8deb1f1e0614a724d1d9a3a30fa711cc0316f92f6602184e0976b368424e820d0e2a52fc3a28bd9299a0b9c5da8e23294d50e64368aed062636d44f08ca4a1bf015c0b3852108be437c034542188e2163402b86d4a83f2a140138a9ca81319443248ae7004e2b6aa03ce7527d6162aa01cdcd1e0a338c78784711b52302a9fec5c30fc53e267c489e4a3ef47dc78a53f985861bf42b2803d03461a844c98995124a39446e28d9b09761b6c888481d8eee1bf440e53f7a73250ca40ec81d19d94fd62f48eb725a648f48ac93eb8a4219129f3c5e1210d4f962bb806705ad4f663ff873ea78f018c32253bb9c5a3c629d4c1a315d115b61d0856ca73b2d543268b34a6e74dcc55b538f96062b745578d6715e14dce585937315c94e0e79d8b54a6ff2c845948619163d4dce5aa927b26e54df65768a7394e633fa9b9ca7319f94dc655b8acf167e2c2c5728b3516362ca40d19225007a034c846438188f60e02983c7f90edd492638b8bf791462fda8a7cad5229e2b927ebc4a123a2020c9244f1d9fae3c74983533b95d2218457c53399d1e2c7a95ecadb07b62c02924c79323e902ee05d81e71f8102ee05d847128f93b165558b211b7e2bfa69dcf1d062531a6a6b8d3a81d720e44f089df19ee274c2cb8815165102ee38b94cd05c6522405d807f01d64af40748ec481d702ec04080eb0e2e523466480690d9e11d42508d20817703ac38b94cd05c65224a468bd501ee31a405d8cc900d21b3c23a92ad1a7e47c604182d698d31bc4a5f8795001103de5af8793059102ee38b94cd0176019407582e329121bb4634834d06ca085c07b8083055a02bc09a84fd20c71d543a14c698dda02ec17194890e2e52345ea830302b202bc6349449012a03dc157911c98d3128404182d70eaa34fa075c717299a344483180eb2986002453d849729ae1d546344c9d87462052634c7cd0f96228c7c940eb8e2e34441719489291a2f5403f80eb05ae492463492bd193a3e4c8f850638e2e533437886f50f2a47a40758c69257a332483152bd85c604b495e4c698ce631a2831c7170b9e4ce4831524981d61bb410b92490326313299cd2a11f7634440f382fd299a4054a618009092e1e54a6b9338a02b03ac80a85aca6631cc460646bb8ce21aea995d09d19a602047ee532996aa4cb441a530f92b2257446e80550a7714ec13951c98eea4722981cadd0c9a2b6a97fc0f125bb06442d552d19296300c4a78db51e323e9499e52bba5323f7274ece9d260e20da954d30900d142762e7909ca54f0d8c3f8509da13a2ee294cc081032249f666990b2a44b034c2dd8a06817317a405c49f199ee27c221dcdeb08763e3a8fbc96319e646228f9c1ef00d147b6a368ae6a3cb1b3c3f2882ea30f1d9c6e3516d88f630fa8adc47f09062dda8aac51d204d44ae30d94768997132c02351278e3e1fba88dc4730b1d446638f94f2a21f1304250858321ad441e2118425056e4e72874c1910d1141566538da107ee2eca7efc49108d6136a753c06917063a9a750c5e71d420d9c020868f818a046a344c689004e1a3a750d2551d420b742f380c50b163f7c29093ce9d43179c77780c50356162c9e780f90a423a8280dc0270109082e10582cb049540465988b3b140e2c92613c893184d) (ReplayFast.packedGroup 6 0x273a541d18b27c1298e016802f062e28e24e8c835053e20e21b3c36718c1262e2dc869a921b1caca274299921a22ec093829892af1cb465c494998a60022496c70b1896344c6cd8eed0971212e32d93ba8d671ca4657847709ea44d427086b3204d190644687ec8c7f1754a784635881600222d8c7f9105618fc77144cba1b621442a8885289530d7c609432f8a46161a144c34d0605035606a802905be0ee405f8de1060607bc3f48e8d0b1103f62dd8e0e81ab03f44a280d5128a18d45c140d580520ee43f480d481fb0b7c1dc87fd0c5e42a412e8e8c81ab1d8c1444085a08201ce0638b828073173c24b871d16f600ce7a4943080530ee45ef401584463f3c7de400d83461714350400ba94617746f58dd701ce08ec26585b080130054901800b001a0024254401585923fbca5f82c91fde49945ca802901fa002c0068009007200543ba931c802b0b247f780151fe20d0404289c118062a7c006800b00e600240194085802a3fc41648fef14c600340058009179619044c5403396e620dc4ab83cf07b62a0c4e84029801a002c0048a9f00e60cbc90182c501aa273c4e88c7f001a002400582c91fde00547f882c501aa0d043818a63065e480c43387e31382300c36c8039006627b441c94ab183e42dc60491e7141625240428029090a212a014c6d9065e0b24004800b001a3fbc00a8ff1058a03541a0870314c6480c43387e31382300c4f68839295630248f38a0b1292021485b8c1f007200cc014884b9096262a014c32f24060b247f780151fe20b1406a83410e06298c43387e31382300c41b87830a7a00340058009005224b441c89ed295630248f386631416252485b89c91a262a1c9cd90b8981342dc323800d0012002c4e792b713a12a1e01e8506939f0b247f780151fe20b1406a83410e06298c197920310ce1f8c4e08b8703fa31aa443c33b1ef9212e2ef90c2865f0b247f7832f24c90e1e0fe89c9173e1c0c36f432f801a002400589cf002a3fc41648fef0e06298c8cc80d506821f8c4e08b87065e3a044ab83871c510cbe4e780151fe20b247f7870314c6466406a83410fc62704679800d00160024320898b070e009c54386d9153e01cc4e8832f113a221c42590b72312341c8f349cf939e2e5616280d4939f0b247f7800d0016002420c887310fa2e544e78c1f0c7230223b7c7011c3a265a00ac00b001a002400a9203095312a496289ce85b70a1416d401585923fbc93282c501aa2a7c006800b00e600243b789d1002a31fe1e783d712ae2a0e89c832e802b002c004800d1af6005454189c118060b247f782c501aa219c01c80731c621bdc63f80fc9c632a0c4e08c0305923fbc1628e3101a935ee4e29307216d1dbe4e290b7058a35ec07e87f9222e1dbc60f511781aa0f6c1648fef066e298c4f64d7b8e2a35ea83ec7f90ec64eba718c8671c612a0e1648fef058a03544338a63001a002c00487d9139e2a0c19b87e30df23a9e0f6945e9507002c0068009058a20c454f807313a20d249a19139065527161648fef058a03544338a6300160034004803900e627143ba8a830fb2273c83e83370fc61be4379864101fa1c044c54a839382300c1648fef10620b1406a886715064cd4006800b00122a7c0398cfd1072274489c83cf065d27161648fef24ca0b1454182c91fde03544338a63001a002c004803300e63a9c4f089e718ea232c83e833707b61f8c37c838703da2fd412389c5217141f61628831001a002c00489d106924d0c1dc94509d4f0b247f780d510ce20d2541c00d001600243238651253918f643d8cd8858b002c004800d05923fbc1629264895352bc164c00d001600242548015059218f475392028c7b0b240058009001a12a400a8a8301aa220443b90b7139e1fdc31e4a838592002c004800d095200541628a8310ea46a485b4ea790d221ac42e94b297b71fe431ec75d0c790b261649203256a035454f949722420f6c0058009001a12a400a80391d4e3fc4199907d1a3a2f6a83eca9f292e448495a80d51d4e3fc4164920307b646fc8f3800b0012003425480150df21c4439480fd222e262a753d2b509520034005800900660d8c395949497b752ec07e497183fa31f2164c2c9216e178416490b7111a0034005800917b64a9c4b84bdb801600240068a9f00e62f6c7534cbf997e366a5edd1bf23ce0b2485b888d17b6034c67a90b89cd339a43714bdb97b603f40fe92b501aa0ccc0058009001a12a400a86ff237e479c16182c9216e2234531917511ca166c3238317127636d46e2894f0ffe214c42783cf0eea10a43dc819720f945d60fe833322e94ad695a82c921ea42da9cfca1f0cb63e0295ac2c90bc242da52fc65b1b190b26164898b0d2612a4005800d001200e40198a5f05921ca44c54a5f8bca50c2164d1bf23ce002c004800d0952005416480fd0dfa297c90187772569297e0058009001a12a400a82c901fa1bf42b291bf0d261a248f38a63004e2a1c3249189130233dc6e289930d32185452f87ff139e220c73388270eea5132164c00b001a002401c82c8a71b312c2f64f0f8c9a326c41944a9801a002c00484a913161cbc01980390bca4e7a254c00d0016002425490b91e1e3b544b84f0f895242e42f48009001600347af91e7007203dc07e84851e1e44846c280d5264a255c5b384792915)))) (q (q (ReplayFast.packedGroup 6 0x486623886ce9d5f1caca50949f06c63aba5c9c7fd17253cae16e82e32432439220bc807082d1286250846100263caaa81cecb0f361eb40c98689099624442a68d86887b225c2f0843d0fe1540655285c515e153fe24290cd19514686562865b15a1225e44b91a09e1b0ca41938f0d001e08627abc00901c60fdc7ab51a18ff246821e3c615078d53f65608ac319522b228f6cafb157247b458654f387c62e62483cb0107ae2bba057c0af00f103a64838ec4806b03a401a54f19646196c59754ed8cb651b2a47c2b105461f2a6b7d0ad00ca05846b7415f80fe057a8b1c725291d318e16e832918c6060c21f4675a2c64b5433a54e7969e2bd45988b250cb640ba9d2c6392749478e1e983d5073e478a8c7c7f9231d53363fc875d19cf339c7d74f7f87ae35fc7bf905a9e0f068c19a8f06937302dc4dc531d85c24c72a5fc6491c1d19d633a80088b6322642d84f899f1240ba739ca8b151e39cc0044da581a60ce46ca8da51ee952cea4f8acea1e30d8c0f6816d049a0a140f690f0a95f1fe43eb4033806616aa926c49d24994c063859300a9572bc45748aa5157a2bac78193f88d031a0457e52e3a62e152c670482183da05b45c1882125c5383e4408e0ea947064c3444ea78e563a9a011c485004552564358b72a89b034c7859224a8972784a18cdb527914fb616b87cca7c30b84171807898bf1854300495598be0f241e58b8312a93a2e06093e092ab3a2c4aa53e186960c0a673cce710591fae3f58a0aa75f1dcc18652f58cea4bd288ac70b22294e6e1b285ef18694d0e064939ea66b154434453298e4643aa4a3c757034617dc34f48c790ba1c2c19f82c307460f5c4638946a63b1f5416f82e31e7a117c03c44d38e5651cc77f86d309a6011216cc44d08a60a9416c5301a22a4bfe7008b729e0f3c1c3ab52f58cee002296ec3230e8536ce6768db309a10bb61768078994712848e88ca2a58b15340c88008a587004c7b852b58fe61fc439788b09c8321e42dd8e40a5530424085809b00351e363c6878f00114a9e98b86d4a53b0b7c1cc4ba1974236f279dc84f10a21ecc0c980089d1f165c2ce86491d1d3c7e0618f1e8d1f17a41b2868e9ce318547388f3a802b0b0c3858e630e9600527c1cf8323113abe7578044a4cb1ddc268524f880e101400446858d0a0022920c7a100111d5e4408756a4072d0458692d7169e1d5e2b2800c875f0ebc44d8756a3cf17848ba8589181602f605e8078a16b20246714e5d9c3e397403c4f37a6522d1a794cb49161a2b9c5688e8115f528de16e834d228e01fc0c782191bd9267e16e8522903311c436945238da61b44291913a8447173c111443fa7a606e2111c71104421c2c6d891e716823ecc111835f1916206456e82dd133e07c41958327087e47fc180830303ce1b2c05184991e5216aa4cfc71106be490416e8b3916823ecc37193a308f6267c0f386cb216a01e42318a370b5613dc346499f9e6e4a1a40ccb390e16267a111d1e716823ecc3888b390e1636c449287ab16060b0c1118dbd15b9088e58184ab0442011c6f582dd18ba0d34557822303b20c0440c87d6a3cf1c442558221008e1c2c49292df1606479c56e8deb05ba31741a68aaf007a0cfc6cd81f1064e21143eb51e7844236d41858e2d1359475e45493eca37f3a8c71e8742858b0ff41fd82c485df19cc1775139893a16ac33791218b5e512c2d55015a5ea2c9c55a85bf16313f9e80a8ab50b6a48bc58c909b0b6a31e43ea922f14ce42a48ba81ef00ce20144038fdb1f7e05b47f386d0a02b16d489087130e2a299c97a8c7921521f548ba806703de20144038fbf1fcf11c489c80bf25864054182836f028a3f9a89cc07904b644e28bacfa123ad458633985ad03061af289cc1d704261bac97f85aea24316d49178a67222f42a4861cfdb21731b4436781ef216f11e403450a9818e18ec2c44c798fae373463c506fa9b2530a7f8c71522b931e696e8c78976b1e6c5da84208e73146471e87389fdf0fc41c94d3b87e2002268bc3c10182497a63cc2e1243216ba5dfc00929da2efa03ec89b186101ee03e82490a46363a03cc07900f509261ad8f45236e4aa203ec715049101ee03e807b00111bb65a98ab516662b8c57b8b270cb63b0c78b424998f20be417080c7018a02fc1ad94cd0dda092403482cf049a011424882810e731ce437746ed8a4611a403480451a2d09263cf8519218e118c14086ed008a092263cd161259104c640281310c2120065868ae70ff2201c5aa8afb1e8e31e469d47958e6217a48a680451002092a3c9c7950f2600227e7d06d0b653e6e5798b0515be359c5584f7d84f20b627a4c2df26013bb61a58f8e9c8f4b9c3fb9368804b1aec61086710c7603bc0124e318bbe31c2629c7d918a504362e58891184219c435f818302193876448867110a937866028bca9b4f41bc85d4da18faa4f4c0db4d7b8ece33ba683c1cb042d33e60648c2098ff0314630c5e320e5314e3fc8b0a97af282c5eb8a1e983f196c67c8a0a98131d9c7234bdf961a009c5804bb587661d220dec36100821cb40f68275227a51cc36982e308d653320c3c0411f36039c6d3818703792ece3a28bb5041a36845d9818f065612749154b958ffe009c5ca87410e7e3bcc0338e3c972b1ffc013875f0ec238f47798748953f493c4e7c6850d06) (q (ReplayFast.packedGroup 6 0x2d445a386fb27ae2cd47ed954924d22cfcaa2837f039a08cc0d7823b0fc60cec68b423b96522d1c54c8a21138233cc6bb8489140e4bec24380c9174a272c70989c918961bec06185e708ee0eec7ae81190b1e2b3c01d83310c2a0e1c11787af0d3108ce0e6875d03622d44aa4837f27ae55143aa9269169a2d1c37d8fdb16160cdc3f189c119e64bec2f38fc8839b1d74572954903621d543ae8233116a1d2c7ed93d724d22cfc5a8837f04760acc3ff80c306a21dd4428840308161a242a489110e9207348d24351969a2d445a386fb259a2c2c56793dd0682143a11dcb4d16a22d1c37d932d1e6e278c6e280c3259a4f72119c75d03622d44aa4837f0eaa49a459493d7166a2d1c5a68fdb035e0d44061823316aa4cb49cf8e590192179c08c4233818606bc1fc954b0466476c00480e309160654915815b1aa508ceaa587ff046615342a48f6f071a1f5a119c3510d1243a47ab921d09160454119823b103248aaaa5c7ff010601fc344866aaa931d8499b8fda8ceb1ffc44a8674a4ef21649608a8f24ed19d654786749a2f345c5675547818618ec23b858eaa8b2cd459f864916513cde9ce8f36aa872d5472c8b46aa8319241bd8cf7132654fca948b1aaa7f19242b285310d3e1864a99553d96622cdc5978b11103a2c7aa5fcaef28ce2a9430c94beaa772d345aa8b47166a2c6c55b8b29268f16fc52f52bf906a4d1c95f553983be2acaa5dcac529762cbaa9bc4d1090a24e2a6dd4db16a92a7e59186ff15850b2654f947b059154d63ff888f21c2213c42987a107fa0b22a99cb3f1616068c55b5531911e2fa20f9cd711b162bf207ac1f301e9107e20f8b0aaa532c4c5888aa915ae2bf430c93218b7652fa7cdcae5159e3dfe5948ab722522c6a1bdc37b2642166c65480d3155125263ff8a8f081625220d8c7611fb63dfc17081b110ef18ec8f344d3964a21dc85f42e3aa5e36d467b932319523e6a0d8cf7f05ba06c41b181ed1daa134a0d8cf7f05c20b8c03c82df05ba06c49eb87611fb61d743aa874b018e11c42c5858d0b6a17a42f285cf0c2a015c0b09531254a50d4a9793712a52275c6288c9d29562bcaa98c35f111e0b62a97cf03154e2afc19c8ad4a17f42fc56c552d95e22b745818aaf28da2c8285fcb2916462bb456190bf15fd383e58b8b13161e2aa457e8e0f15ad54ae3ff888d281e101c2028948aa5336d467b89ad26ee4c8c7cd85b7090a3a3aa73c1e703ad503e44687ff10a621443d192f4a81b436c8ed4f7f9d9e06c2796c65b15b20f6c57f49bf8d7a1fa436049838dfe398a0d8ce2d27ae3f6c3af8755018e25cc0d88fd906be46dc96482dd195e0c2479694570d9a1b242c68d81186218ec2da85cf10b23d3c98a89e119ee36c41bd898329fa07f46de86e10eee26fa0d8d3d71fb61d743aa81b105ba0d3474293a30bc222c43f741b1a4de25cc3a58f1d036222c482284f51e5a515c7bf940d1af250d44f089e30eee36d46e2940f26ed50362e78bef0d8e36027bfcb4315e62cbc5648ab1160a2ce41618f7e836349bc4b980c70c76178435995290362163c86b86c70fe60cc4628940d15e653c456f8b2315622c542df946ca81b3c74a0689e1106e1ddca73540da8ae36d46d8940d264632c49bb552986c607b426985ef1dfd549e563864d15895496557864d155950fe229943f089954165a394551b6e54129ebc7612a364f5a9bad37529d5548e4029023a046403c03c55018f3e463aa33d50115d539663bb8b3f16522c6c72c9466aa432bec5758af1103a2bb29ebd3d7100a37366e68f0500f104d609a8078aa3f44f405e8302a7af201427d93d6aa3b3f6c06393e6aa373f6c09b88050ec2462c308951989f653061758e2885db1614a5b918a85d70bac176518fa9820022663c0c7231d05963fc83c3198e20a40b28b82aa2f0c9c15192778ffe19d2236c5910d2619242369276976b28cc5da5213a426492aa8ac79b2379544e2358078a87f0a948e950df80f605b24dcc0c30c621622236c0271661077e2f480c50b165124a8880b9137203141b285e903be1f541709159181a01e4290846d21be0c22236c1e9047e3adc03441df818a0d942f48bf521a2077c0f4807908da3c7c03449b985c607b44dc40b9818a0d942f480471d6e37cc34781830172373c07c82e308f24344a1f83049b9f542c6e740b98d1e0d942f48df3030602e491e80f8aa2317a45b385e906b21fcc365950f818a4692a86cdb7172d542e1b285dd22b243cc35a8df2a243127489054cf87821122a04c193299d44be0628c949c7f179495a47958e620da471f88a505aa17943ca808328c9438e2e793308873352421c91ea9a6f2b74a048ad88fa317a41b690e281cb17740728d36846b1bc411a87d09e570b8479541df86c6077a75ac49d0ddd2e8e1b691269727214c64f8ba3080e00221d7c69f1c0e365202cc88300b23ad41f98525075d1dce5c98e8d0ee644baa84c2af0439541e3918e64a98b1ddca6250ad810206b433990aca27f44fc5a35505a6a22d1a0dbc1b71adf061485641b7a15a35bc0db4daf8d0636ba90acb4d16162adc59f87571635483e3d087a300113d7e90786be9b5354143ae87f9112e173c44e94af11063d7c8998d8101aa36a27afc71108e242740558f5f05ce075407887470e8201fc90a5505a8be173c3f982f1295d) (ReplayFast.packedGroup 6 0x10647af89e31b8a1ee45d285550e52016c2f2847717b13d7e32692be9ea738ec57d4d5da7c20c1a637cdd72452082483646af8bb231bc0218fcd1b861c7424b80330d5e3572672c2d511260fe46598f5319ca060c8f04f5387f20d3c2254035842600d277ec77f07ba20da76dc6470ca23e7457649f78cae27dc34d4d638cae358a73dc71520aa3d4a6fed2f510a520ee20c933b1cf621ac39dc89715e91bd676587ff21b650243d644618e2a1e7c39e883a80ef01dc3ff8b5284eb01ec5f340778df22d2c39d8b190dfa1c2c5a28acd1ebe09d465380771db6153c7b892ad08c21cdc6fe42759dfa2b8c1f186f508f62c9c3ea88051666196c50589e119ee165c13a90148deb3bf41f187d50dea1bbc0f8877518fa0cc48ae4f5f96961cec58c8efd0e162b3437c87d50ff220145a88b331ebe172c2e88b3d1e9a2ad43268fa7131e300c8ae8f1727893d7e37c86fd168a1c2c566873d0f3e1f5441d85af0b5a12748f4818d1ebb01e4057483b9eba47e441d4f5d810244846ce473d8faa078410386d10e7a075a39dc6f90e762c9c7abc5cd1cbd1cee40288310df23bf41b88b4b0b22397c23b85b50bce1b4c376873b168a1bfc0f68acc8e7732e439b8fdb0e7611dc3ea82811bee3554109918f018e3c1e01a812d825a02ba77ec80715ed3bb62f18589181602da76dcb450df21c2c03b86f49d1715e42a0866f0b5539ae32385aa9cb3220c3fb88509c832cfc2b28b4c9c331c447c58b389bbb38843ab8ac697ff0ccc5ff4d91867e441a6bfc8812901345ea3394aa9a2b0c2c96847c591021f125dfd52f26e1134e20c84d2976b39645aa4a6f804e29ba206cb5b08192e96440949896df20c4a49437b8b220dea1d7c5bb075d265e43594c49307004c5df477990da3e223b7c8811e0d0ace44082b28e33009c9ac46bfa5124c7a355ca731c8118f62de876e8b2b49dc934450f8f362ed2284c86d1afd135e2e1863c854f0a9c38c44af85ce3452244c8812229121e17094e687770b74745438f871e0baa1c6c2dd1dd90ba63cd93d8828f2dbc05fc2e7028d01e605f8078826704cc03c412d825a01e209cc13900f103b60768078816b02d403c40b7816e01e209fc13f00f1029e0538078815702ac03c414785d201e204cc09900f100460088146828700440a1400f801e050a078c00f01e103ce00780f281f3003c07c4351959e40f458d42b3867e4fe212acab7159e320c58d41cd84fa1d0a01dc75d00762c2c3aa81b116a23fe40e68b4d168e1bec9eb874b04aa16d42e885cb0b9a2adca998b3f116a2c6c1a185650fc627244e089cb1b8a300c7098d711e6e1a7c3ba90aa84ab073401d81b127ae3f6c3af875d0eaa1d2c6c0847708e209543ff87d714de53042518e190719095658d8b511ff22d345a386fb265a22b41198b3f1e6e08ee7008d70846718ec86b815d1ebd00ee0e68fdb0076172c854403b839a1d543ae81b116a208cc5a68b470df64f5c59a8a9914c228847ed81490ebe1d2c59f803b0eea4cb43bd877905661ffc3eb86150c2e0eec2da85d10b9a2adc11d8b1b1392272c2b28dc51c261eec15a83510c8e1a0c34f82c5032e06645ba88bd057e095456743518eaa1d7499687ff0eea47248e18e6b07fa0d44a1743bb8ffe1f5c9eb875f18e2302c53794c109460e361a891de80772cfc5a886fb071a36042328477163615946b885c3136a394463a84bd0fc608ec01d8331072f06bc6f9438d967e2d4437d85b50ba2173411d8b1b20f62722159c7550eba2d441198b4d1fb61d7c3ba932d0ffe1f5c15986472392470c73583fd06a216ac2d985d11a950d463ff93d70ebe38f45ca81d50e910ace1598d8108e24a82159c5b5167e2d442e885cd04762c6c4e58e131bcd09561ad94ce84672164960926915161ffca0d8eda839b1d743aa81b116a22d1c59481cd156e0acc12a8ff9258249dc57287ff0eaa1d747fc88591fb61d7c11990e125e908ce31d8ff90366216435f86c10bbe155458d90c904662b3a12ac2b30eba2ca40d88b51039a2adc2e08755169a2d1c7ed875f06a22704679825515ca0cf4069876f071909563ae8b4703622d445948fdb056609544cb838d963618ec71842558eba2ca40e681b127ae2d1c3af8fdb0eaa2d341a889c1180609541e7918d070f1ffc6ec435196522d4455b85c10df646149c3823316150956064875d165206c45a881cd156e1d545a68b470df609548c28c29161509563ae8b29039a2adc06880c903622d442e093d7166a2d1c24482b30d261d545a686fb153229843a589c3139227044828dc5173e300c9328b550ffe09543da87b7070e33b436e859506a10e1e14782bb25ea36445854351918625e41a84255968e12243498a9914c21dd43bd91c92462230c32392f5072e225435586af12f232a42cb8255161611ec1a88983159e1cb425784d705d2544a1a8c5670a0214242ff42b38eba2ca40d88b51039a2adc2e093d7166a1d545a68b470df62a645308a211fb605243a59269167e551415988b5161654cc1a1918513f227244e089cd0c2e37146018cf311963cdc2448a070ffe03445dd8ddd0f6d0ace3ae93d72a8a2cfc3aa81b124d22ca45a881cd156e170459a8b4d168e3f6c3af823b1382300c6798f37140e3bf40648cb315c908ee5a886fb270e08ce06392c8839b1d743aa8b4d0362))) (q (q (ReplayFast.packedGroup 6 0x312602d8c43869a0b742c0830302ce1aba609c32717922f1e0c780f295e7016c4ffc7111999082e105805b13ab17843fdd0a90d5f1c4486146218bc22f1c357450d9e0a01e21e3c5e121ea44cc85490bb0a363a2a105c20b15ea02ec02d420b95e20f1c57d850d0416185c57793d715e20f1c57d850d0416188457c861715de1fec27f86152635209e57d8af100b61f4460a8ff88a1b18540a486230c362be457787fb17061f5c9b293e089431c2c73143c780b62bc40138aef0c322be444186150fee209c4158d412332540a1d5c5e51ec5082e1d58ae904162be444d83c684170eac574805b0942082c2f4836b1869128602d839b86be291a105caa515e21864577820b157a0eac57487ab0c2a016c4ff8a75147a2baca779467007a128456983390a1a2bb49658af30eea304c2c680b113aa3d9427d84f903e20e6a609caf10c322bbc4028a018fae1df623893e08a1b0ce401e856510d2185473a9133016211947de896312da344c60188e91256265408581070d2a419441a88390efa0c3c81582bf045d128602d8353186e2bc430c8aef0c2a2014a91900f1c3e13ec48890130d11082e1d58ae915e2016c1b4871f18861f445238a01008a2be430c8aef0872016c38f8369148e1f44022820b14022be460a8aed28ce2bc456992cb00f62bcc3ba88050a1a12843774af38ca225fc4f443ab95e20eac5758af3154a304c55e91b1182a4df45694c1395e22a943d5805b148e0884021803915da29cc1a68ad2974b3b1c2cb4af39486016a1d5c4ab00b60eac2f48af318910eae6098af1095610643d5805b154a0114a3383ab0e3e30545768a7315a60d5c04891dc8757159425588690f5627fc53a8a3d157a53bc5d28e63007a1dfc1d5899b12da195c25d930f1db10eae19f82c30346232c517906910260eaa609caf10aca12ac43487ab0c2a016c4da89bb1ca2384c6098c59154a068c34f86470ca22bb42e791332166119489b847b29de12ca62cc4ab15e2016c3e885e9008e31241ac8edb0d3e065c6f94c4980b61f4405c4c1389562bc402d94670b6e1f4457680471b9d2bce1ac8c348caf195ca1e4a13828e4462302c33f007a312c4968f871c4113762f78cf480b72bcc7588abd09ba016c62c83531fd22bc46578af51ebe2bac55294670aca284c62485cf2a622fa46098afb10b22be43bb86051e1e2bba624ce3b15d5284e26e805b1fd22bd41a98caf18b22bc45798c3b289e3e22347c7291971016e02d8a13111a2bec42c84dd0bc215ec57a8eb115e60d3416e86b3199a3a14575804727ee2bbc3478aed2a16500c8ba806703de46bc7458d73257211c484e827d0b0a01e407792931b42083c35e866f1e5d1a3e242865b24ca4d1c4f08aa519ee1a3c06485a0978b2524a074a1380b6316c26e457b8e462f1202dcae909ba2bc439d857b05ba016c3918ccd21d617a444590c91549016e26e92e115ea2bc42bd8c4915f23ac40238aeb0e76137455e8af315de016c30c8afb14262bb49fa8aa528ce0aca624c4dd187b0b74a574a138b6e12140138aef23ee35dc5528cf71ed2264c44185310c322be22bdc4dd0bca1ca466644dd9d622bcc6ad8af5142630f462485e5195e11dc394913509c213742a091550af531265748af10e762af456983330dfe07f457580b91a2e519c5528615007a44a40d18d9b15da24a47308e74987b356c57a8eb1157a284c57482c315a60ccc57986ff03fa17843598aeb01722a9401e91291b362bb44918c03215236a462494030ffe20043bb8e9c94272bcc7588abd1ab62bd437f8ad303fa0d7c8368caf154a2bac88385e1142630f487b8afb27ee2bb43bb8aef090a16fc32d8e68a20f0d7c6578aeb20da2a946ad8af51d622af45798af1220e173c71dcaed1f1247dc71d510786be32bc5758d5b15ea2bc42b2906d28ce2bcc96f8afb1f1221a461d8c130c0a2be4577864d1066326498a506d9ebe423c5784d5b95a63ac455e8af30e46356c44591ad1cca2fbc57585e920da2bb26adcd5b08ee51f26adceb1157a2b4c88388a515d20ccc4518af11e3a2bec57981fd15d602e4a338aa5287200f40d185cf28ee03246ad8318a20f1c8c5798eb1157a2b4c5f784f515da2bac05c906da2522a92758c36320da1cac5798caf15d63ac442c8c3b15da441c44588a511462bec78e8cfb15e1441e3958c3b15da3ac442c8caf15d62bcc8368ad315ea441c578888d114e3b5457d8aa50eee3a744f889e0a20f1a4c57a8eb110b232bc575906d15a616442db9107004e24344418aef1daa5502883c59115ea2bcc57d8f8915d23b545398aa4a0db1cac8b991b129223b542f085cf15d621645528aed20da432405f847103621b3a864c5e115e2173c5768af315d616d4a5787d715f22014a908aef15ea42ac7f493a8a1571864706506d95e2524442c91730b6a0d5c5798027121a41b44418aef15ea54fc83dce07231141b6445914c98ab31548594e0d8c9238348c4473b90f2220439d4d5783b2355a7fcd37d154910f644c87f908791cee39d8af89ebf3d7c39185e91eed3d7e57a836b15e6460c7af8caf008e373c7c4460581be323440281b10c0a3f2698b94849f132bec4348aeb0d262bb4a9085b715f2297c7368aee9ebf17a41b58efe97b31bf46d9483b8af202042a1934080b72bbc5798af5157a1bfc16187771076) (ReplayFast.packedGroup 6 0x2cac745925b10494196400902d12e60c748ba87e703de1df4830c6d508e201e2816c9731fb520062f08c5d099e2c742f0896b16922004568870b18b602e455c4c5b965616fc81648018bc22f6c62d90f715a225ac5a48ae703fa1fc419887ab161a49bc9a482c31002338a816cb2b15ce034c24281fd219d1b1603c83068d670b9466844cf8bd61aca089c5eb0c7220bc839858702c6133c85d81130d89350e79a87a887ff350c3dc4393872610041ff80089cf3228c73c443389ea32bc068c35f1161033606880cd16ed061644d835f0786112c2298185086606e280ecf691375403e7b489529ff3020c956403586a64184a65849123fe02fc88e8327065200d40044f91957216ec8f64e679cce502472c4f898bca48ba7c3c5b72a7d3da619f803d0e16068c2e2856519022324709810b1f7a1d5c6b0c0b11ac12f9638586ef0de211ec0f88be49ecf0d646814f638a9a399a7afc36b1a051dbe1e8876e86230b0c1e883111b6a253c8a291a3167d2f9625d8be51b353d4e44187ec81fb192407e4f43819204840574c87990e366a6fec70b057e1d3c6ba4a1fa11a287a631c2dd18c637f479dc3f7087d3cbe2df8bd69e1f1714324901d20593b86580861916153ade1b285e91d6e44ba76dc5c505653b1e9968b469d631c443674e85a4062c72730c565106538ee33780089bfb0f0ca1f830099cf22548928dfc989f38ec904477d861207bc627858b0efa0c0a184c30519ce0c2272dc7d918a7314c5854bdf8c9219445ef4e3b901649bc0db926a9c67196432e88e09adf12142df8f428eb320249da8df509e61d6431686111c6604fa144c2dd0511339ea1093e098a7314c1e4ce8d0792339a629cc5319eb2e0c06383cb0b1a1b342388d5c98a733d46b785870daa0bfc8f28c531059289e6418a27207935be67a80c708f211c498d907100d24f8441781ef275e0c043f38c5398a62c2267ac58d08f21fe498d4ce78c863a345c181ef0ffa0c1c459d3e1103f11c436a47fd9d1a07bc3218b830b0a1b523b9c7fd0ee60b7c4598e8d103e07bc67348b385be1ff43b989450ece487c45945578c96185c2ab869898df2aec56b848915a910164278851080a1a125e2d2f528f600224f9d423118922366cd89f3124520962ea90a921ea2ee4a2090ee8d6b175467a836522b2031435a8824895f12bc637400f82ae003a320c1fd132d132e9378ee113c236d418b831507b652c475f41b7911a06dc7b385e10fe20dac320872912d615eca95940f0ffe06c42658e0b1add06de8d485e10c821ca4446896b0af654aca078bc50ffe06c486d8e0b25ea06da6f8c77b28b935be97a8009010235ba6a3c1ad001115e66a385789bbb0cfc7c84d778c8e54d26adcd5513fd352638f8ca69a87380426847f5914617843fa4d178cde37c253bc67314ed33761a590d08593222c9b188031b5e0b2266ac5cf1999333e2e78e5a8d0b1a0c3424b939116200c5c985431e75325644888030f66319e97a884e98930f3c98c8a1e95eb31d45e54325864a1bda579c2a500112bc601e820295db224c9c94aeb85ba09246a1834f185245ec07780ed18ce0022574cdb71a1903061ae91b7018243fc22640e1893a127c0704ad385ba4702552c0c50bd23da475b88a31929290e45491b7089a112c0d982d300d127fe97a885483131e443878fbb112602a6704948f1a0d003e0548189001d02a60548189028526c62e5849f0b5514e666787810a71209e38a901a8e77197c1ef883886cf06d4454836688874f5ca918d6d0da1082e2a494a282371d5c302899480b7016c08d820b050f1f4452180b88417016c1058711063a1d84143820b00b61c4418e84430da611e42f090a900d1110e2f082fd03de1b347d0858e863b1b4485c81ef03ce21da105c28706be2ba41b191350662046c569805b041602ec57a420b954a2bc40d1873b157a082c02d87ab05860c74576803915d653bca33803d0eae264c4cd88ff124a232c0848cdd1b350c7653993211ea50a1e143915f00b50a1e02d8a4715d602ec57a828715e21594a338aa502362b4c1058859063a2af438f91370b9e2bb42218afb104e3fac3288ae91326263c44d8cf718062be47a189e908f63aea221c20b00b6009c8918aef26422ba218ec05b148e0a1ca338af101762bd4552811b15a60c740138883111e2be457494bf186e2bb218ec11b15a6088442c805b148e2bac05d8af515e215941058afb0e2230ec89e90e515da11ec7f5865113610a1e02d85e11869046e02d834d15e6046c2c18c34837733547d3411b80b60d3452380e3008a2a9457980bb05ba082c18192b9050e27fc2da85e102361c7c5c091eb1a9210e418e411b95d62bd4578856503b2119455e94ef1f7a11e44b68d13236e24ac4ca8ddd15d1038e1a68a4705ba1f442f48f69018a543c869804702360a1c75b8df301c601a422181bb11324a8a579caf30bd22d9a579c05b069a291c57580bb15ea0b74185820b14ea28f45528af30b6a17842e78af115da3124609858d016201e462c820d157a345c62680c91c3605ac6ad8ecf15f5356e01e88690ca23e9c4c9898f11fe300c3308107194a274419f83ec9a2f016c05d8af504160f3c1928d1708160fdc57d8ae925b2329464c87569a2f016ca4b849b1d5531661a682dd064e2f240c78e1a98270d3416e82131825)) (q (ReplayFast.packedGroup 6 0x2c340d18b490bca2c7469785cf0b6a105444b8afb166e3d3c8c48e070d0d2bee20a889d0fca03543144415968217a455c8b0d034628945a485e5163a34bc2da80f716aa42ac59b8633082a4b84573942b13e22bec4c98cc12366191c343441596aa03dc398876301ee1cc42f285e9008a0d8c5ab8b410b6a34bc58e8a2515722c340d18b4921562cdc31985cf15ce50ac57d91b30eb23c4420a512f91622e02892d3db04ea51ca4c1c4fb2026260a890cb41166e4e0c298511599921dac99b51078eaa521287fc0ed015d43a6402860aa1a7225487090e883a719c444a81d321a5339e44a8ce713321e94a0950ef8ffe22543cd8998a1d31ffc44a899925aa4902869c7ff112a2a2c96a800896ef297450e8b76a1931ffc3c58740a0db0c9c57150698aca3b62832cecb2a6a40b6a6c9408a0472c9443a8b209f9711c48114f2d90a253dc3d090e89e372ce443a8b429dff0da477f4c6796023fa456d4c5b90ea21745d6ca9d036e2a224ccd0e118cd26360138a4c8f1f1c3425c400785ba375c0038f8e8ec70d5ca374665827e0e62319c0270c6618bc5aa46338c66462c0f583e48c67009c40580f72555148e2c2857f0ef9141e387901a89870b7494244c18b9a48f4821858b1b02010c03c8069091e316a23ac71320350f969eb948487130f248bf429988ee0f240bdc58d018e2e0c493882e82c7465427987630c660e22098c16702c604c427d80ae82a744749758328829f1c343f189cd1196270460189c9189600f4640814f1192014c0288153106e20e40bd8d91053a2724625803d0e1a01440d48b75117208bc48581c30039054e38687e31382300c4e48c4b138623ac01e83e707ae0f941f18ffb118601c428381a9131a248445c822f0406070c36d848508fe20d414c8664829f053c0a9810a839f52545d68e20814f2014a428d6d08ea009c3eb81cf014e41042c588b102aa1fb223ac5cf100a521498b8d6d09e611d40f781e700d204d49cb4475900a521498b84f91ada4b6c344446b8f1e3a8c12b8f1a85db0f6c50541bb906a3cb441b40358e520d7c89e803503621b4436781ef08ea11ac98e91b7037601a201ac72906be44f47428c35006a347424884c105da266201ac7291d0a0d7c29181ef28a630d47e58999006a130c28f879d187d3f2e394835f227a11d423591b700d202f41444f9195662c1c5708d6716493cb679692bc92e32afc56a8b051f9625c23d4c7a925b939de9a5873e904b0c8c0418ce08ae32b2c5598ae11b4a2c92096cd9d025903de41280f70ae225ce39484330eba32e22b8c0f70e52179423b8caf12e644d466484e11cee15c48f94f2988ee4092742c2dd298e4f82738cab916562b9c5868b411e9e1aac7c880d516a9316e28e84d881ef2b4441280f71ce23a1455c8b1d16823ca45958b490e0a316c7f48b4f23ee40b2742ce71157220945a08b1d01ee2cac2db8ad1161a068c7428b5526d63ca45a487052156316c816d2e1166d3ca6388897321853a1644b87f9104a2d3c06a8b0d1ce22ae458e8b4115a21d744b990b91ed21c4449e8dd91e5139c6a8880b899b311c4a604be197c24b5a512ca2526d52fa6062877c944b225c96b40f7808e373c07b42ed8ebe3f6c8db81bb817a4bb207bcad1163a2ae401e8825168217142e780f7037616bc85980c90c8e0bb458681a30b5223fc4c986870ffb1c8c666468796822d3c96b8cd885db42cc2e785af01de2fa41a992b31136216461d8b55186a20945a08b1d169e159437c86470b8a164456881b11ce238ac34c89931ca23ef497084650d1a1a1c36a80830a924b720ddc0f715a22c7455c803d104a2d042e2847b037611941768b49213a1c1406484b912da23a42d48b0d06a630ec23c86cb250d16a60d1833f02110bb607b81bb08ba119423d85cf15a22ae441280bb017e2c7401e8b410b8a2d3c38595230fae12e43fc8d13270626547428353186906ee07b85cf104a44cc6c081bb093a02fca9187d70ff219142928eb0837703dc55c85cf069a1fc442c82dd163a2b445a4870519aa44cc30a8d810b1611ec01e88251682171454e8a2514ca1c8c3fe91af169e4b845aa80690aca06c459b84ff09761b546898e5103ce26544da8a37228e3e9c3508dfd0b52193c325819f117a4ac41478b7481ef173c55c8b1d15a22b9c19c80f708f60bb45a481fd037636048168723294940b65688b490e0a00f44128b410b8a2d3c2b281b109761b544b68cc383b2330a0ddc2ed01ee06ec9958e7485db173c412896b186a02ec6d480d0837703dc23d8ad115722b9c19c85cf104a16140dd88970e462d543f688a5017625cc5a49407216a50920ddc5850c2a11942e78b1d157200f45a085c5169e1c2c25c8d13132a3a141af877c81ef173c4128b41163a2ae42e28ad1216616bc32381911fba39d42c5861508ca03dc5a7870b0aca36a47de9273037503de2e785af216606447ee858b08f239d4078941d01562b4455c8ae70672209444b872301ee2d543f68b49114a50944b9909705da501a5f0cbe124e520964008b4f0af717842bd48018bc241940098801114e2c3442c87ab17b6133c58e8ad10e1640b40f382e10da21b5438887e723960c04058839d02c611e40628585298245d455c934904b600f419f848703e2083c6cd8929189632044a894d1079e313406481070b7e) (ReplayFast.packedGroup 6 0x12c0378049009a02dc507814315221bfc0058a8102ae133c548880b15120e44542802708650e4662d808d0116023c30c8649154a288a0abc00b1502050c5488c5b00d601b4025806f0092013405b8a0f0dfe202c110808b14fa055c5448393103a42aca0f415780d601b4025806f009201345078485011a022404781b7153a1ddc83c83ff136a2a14728943308ca12da005c1431522316c035806d009601bc024804d016e283c37f808d0112002c4928157036e43dc54e8a790eee41e44d98c030d6a20dc53483cf07b60cfc5389469045d055e00589250d3a39440a18a9118b601ac036804b00de012402680b7141e1bfc40582210112023c0ab8a9d0eee41e44d98dc1180629f41c988350976191c23d90b282af2a240a18a9118b601ac036804b00de012402680b7141e1bfc4058221011a023c418941f0c321eec1c993cb132a37143dc815707211eee00589251b821a76035806d009601bc024804d016e283c0a18a910dfe02340448331069a08bc113c1fd14e1055e0058e51124a050c5488c5b00d601b4025806f0092013405b8a0f0dfe202c110808d0112023c3ba869d132a37143dd874b044e29f41c990990976119436d81570da9089e005892502862a4462d806b00da012c0378049009a02dc50786ff1b821ca4198822703b23f4234ec7ff151220c4a0f861918b6202c046808b011e1a8434e864710ae0f3c1c98aa50f7626f44658429066232ba552c74b0d1d0e4e53e80471a5d002e0a18a9118b601ac036804b00de012402680b7141e1bfc046808b011e253c4c989b50f721dd43bb8a9d283e06dc3ff8c45151229e430c869d0c8e215c1e791a3085229a4199800b14e10e466228a7885931ddc1ff4227952202340478ec90f75050e0a18d8514f1055e0ec822a8287088420c814306620cfc1998a6914e23b040238aa482872eb4035806d009601bc024804d016e283c110822728c24ee41ce83a3079e29d416f814314e20f6c54e82c9036e222c401885310a23b9499a414385be35cc1448ded189a072c10c8a370146020c1548393072220240ab8142844f01ac036804b00de012402680b7141e0234044894f124a31ec37c870514fa17946748ccd03b229c40fe8226933f0d344cf4c7b924a23fc035806d009601bc024804d016e283c046808901163f4411781d903e207f453882dd069a2f2418280c90162040463d4faf914a3daa78fc47107113a9619d82dd14e1216e54c889715211d9e4378a9110b2219c432885b14f22a2454c86390ece48325d6c87910c22eb2690c86b11022eb2660c39d0786518453c487386620d0418083c314f1046e2e48c7a816f088405b8ea5153221cc08d8cc11a4217ba751d1b70c6e446a701c5c30b8e16e453e8e0314d13486046808f06be30cc05d94530fe62a442da8d21132626547288dc50f761d2c01a8eb11ce3119484c4d218b6a2a2454e8f610ca2173c5404cc19a42330454a4d219d4a2d3a08dcea51532046c2f7c7d91529046e2f78cc11d4a2a6405b887301762a445448a7904423e2453e80471a5e430c75b806514d20cfc08d8e7128c24ee430c83a3079e2a149da8a74998302ec548870b1f1229f22f7ca79016e492454885ef19821c2c2678a7c8bdf0cc419f87f30bde29a2660d249152206dc54e8a79016e3a944398a991ce251849dc83a307b629d48a88e2890e72a646608a79189e21cc43c8a9524922a22660c85918622a54438885b198114563aa90250f123a8c3a185151c7a3482788c3c3079240fa752c0b70eba3a941e489449d4b517c9d7875d0d9e1fe498b85151d1a4c6a314c75d0d9e517c3fc80d50c524b8a738c0b7011a02244a78951124a37141178c2320f1380e92a8a809a5f2a242e285b714d24fd45404b8190b22e02660ca9d21de2a22234c4690b15318624e86f70b5648042d74b57878a29e2245c5c118f502de5ab8711152a1c4c53e870f0df202dc2458fe70b862a245c8c0c518c22d3a05bc711152a0d1405b8a6889172a4454a808d0112023c5c889c91b8a312c689822f1fa212f40f881d908ca10847d786d525823a9205bcb570e222a541988341067629e453882dd2746122c8fd86e90426085405b8009060a0c0c0f783ad236e2fe613384ed0e8502de3748213042a02dc00484f70e7e1d0c40383b30646019c9434b578e2629f43878a910e222a5437c8bf916ae1f5a5fcc47b0112023c9f082dd093a29c4540833b0b7a12ec5fc8b9098f703145344b91979621be42c886f1703227454c4b57952a1fe45a7c7d915312d2652684d114912d065988e0316492cae16e9152963b4f84124439984ba0e6243bd3d708ea32e220ac0691f4231ea0f0c6cf0da211e40f081eb10ee01a207bc41501ee1784606872b01ed260e20a85e101ee228c39887ec8c671054a8e80f7082a1894a4281e103d6479a20ac0f7082a44dc4c18b4f082a2d0407b8b4916ae2cac39581b10d221b443678b1d03c207ac232847108f21fb437e80691722216405e8d130b1226543198e8d22412d5e60a80f6961b0db406290d122b24b4c2c58f1f27d5260e07b9331082b2c3407b84150e3e17942f480450b9e0d8c05d8b811162024406a87f923ba1f5c73893e10c66260a586c0f7082a2bee38f8274882b17942f4804501ee527c20a80f715730da4343c72b28dd10565a085e91572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248ec820908120f3c8ff8c17153a29e4064886727723cfc084410185ba001c536834901ce022404585b5022629a42e385c90b822a2453e8a8114ee345c0048a9323b2082420483cf23fe305c54e8a790192219c9dc894f11fe0404058858920e60c1483a830282270b740038a6d02262a042dc800b1511044e2da800714da0d242578a891c06170c0c340e7800e29b419881131512039c53c8343066e29a453881ab0b6a16e42e18a81030f061c53e41ab83562a440738a79066e29c4198800714da1c9ca3741ab81ce29e419b8a71068629a40898a8910fe001c536806f00da01ac0268049009606ac0f48a81071a375c1e7820d141e1bec3bb814713c620da0f4c1ab01ce29e419b8a7102262a2443f8331000e29b4045808f0ca21a7c4ca81470e0e058c53e41ab81ce29e419b8a7105ba0d0c5348113151221fc198800714da01bc036806b009a022c024808f00962a74a0f81ab1502192434f89931ca233dc50380c923720ca4507840b0df61824a728eee8357039c53c833714e20d0c5348165871a375c20492331f39039e198800714da06ac54887d91532039c4448a9d02ca29c419e8a69044e1ddc4108a8c82cb001c53681ed02ad051e6e28d1303d1039e19880e702ca34aa073c3c30faa001c53680e7059e3a3441540e78662039c538833d14d20f0c22981af1dc5039e089833101ce0f0c16e844b1e76114a073c1ab1522051c0898a8910f6001c536808b011e07dc1e38a9d01ce2a042dc869f132626547288dc503d307a483c40e79f3a001c5368113078e2a745448331083a3e3c3ea80e6883b47fc2a68d2481cf039c20e844b17363e3c60c89c5017e15345d543c787f21fdc69688511736154499a8a7b244d07de3238d2d153a19346988a848357001c53681ab169e224c1e187f71912309a0d5c00714da0cc408981ab14d20cf45388b4f05aa4a3c1e1889f16da114c1fb9206835706ac53887d91532031494741ab953a044c54481f7000e29b4750833106160f1c8db8b4f05aa227c5b68453123606bc0d58577138a32d477c43c7953a044c54481f70616001c53682d506621f6454c83c3113e1db4225845327a2246c0d5851d1df227121c9c00714da1be46648be683ef001c7548a6c8227044c538833703ed089e431800714da3a8453e8707011a023c3dc89b318062df49ad8a748227044c534834303ed07a63ba800714da02240478777151a083437b8ca708f61c8425d8a7c828f001c53687070df629f454681471cf5058e396946e8227001c53680b785ba002e0628bf503d24732003c00b152a058c752833b06820d145388a7914d2001c54080b70b6a16f42dc848b14fa2a247518cdc816f001c540800b152a058c1a08a790226022c047822715122194328869f132a371405b87d915222f7454c422780162a540b1834103ef29e41e28b4e816f044c035806d009601bc024804d016e283c0058a950e06023404787770f71001e0058a9502c60d14534833b14e23a9419880b70442375c00381cb10e62d3a0b1c00b152a07dc0b18b4e83ef044c035806d009601bc024804d016e283c0058a950e062a44431877720f226d44d98db118ea300c3f185b522961b74323859308f616ac540416382c64c1c5444163822601ac036804b00de012402680b7141e002c54a870310ca058c62589c90fc616d42e183c91fc1058e089800b152a2194035806d009601bc024804d016e283c381808d011208bc7e881fd03b229c40ab8a7902c633041dc894b14ea300c28491071509058e035806d009601bc024804d016e283c046808900162a54381822f03fa29c416e8fd103b2044c432808b06020c1c1a580b114d2171c64287e282af0b741e1928482272a740898a9102ae48d454c4157801617ba043c2dd010d044e0058a95169e2a744aa8a9d1512044c53c888900162a5443d87f700d601b4025806f0092013405b8a0f0e06023404791790786380c30a882927961d2c4db411380162a54544887b153a1fdc035806d009601bc024804d016e283c381808d01120d040ab822f0226089a0abc00b152a0d04035806d009601bc024804d016e283c381808f189624944a889b51982398c3a583c91059044e0058a9506822a2443d880b00d601b4025806f0092013405b8a0f0e060234044808f045e3f440fb81d9003a24644d38113198225446e287531cc5044e16e94cc8017002c54c815715120f140058a9902ae2a2444c80b71f6e2a14035806d009601bc024804d141e225c54881b7153a1ddc31c81130dfe02340478a791a420ffc54086b5078d055e0898a7d00162a6444b8a9100d601b4025806f0092013405b8a0f02ae2a14a0f8e6d0c5e1ddc4348a79260229d40b1903e82af1a4c0898a7d00d601b4025806f0092013405b8a0f00162a6444b8a9104420e4453491f702ae2a042e784a914f2348476d8f690c2a254c73a8cc1198d0e4602385e91d6e2fac05c4157822629f40058a99112e2a44035806d009601bc024804d016e283c8fb8339067e2a045388bed14f1044e0058a9902262a740a1c8831139044e089800b1532225c4188972822717ac0058a991132050c54087f10c7e0f142d88d410225050e0db8a9d00162a6444c80b71f6e2a14035806d009601bc024804d141e225c54887770dfe023404783ff10d62d5a005c06b00da) (q (ReplayFast.packedGroup 6 0x38ac53a408d830e051c54c824b1502046c035806d009601bc024804d01ce283c0398a95000e29b4045808f011a2a240d583af0c3216ec5388e0d236229f2046c073152a06dc54e82cf000e29b404694c9152102360398a95036e2a740038a6d06c60232167c073152a001c53686f90e620b3a164d17314e1061e53481471532092c540811b00d601b4025806f009201340738a0f00e62a540038a6d0116061c1648a9d036e17c45448a7d0b6e42aa164c18700e62a540038a6d06da023454887311a050236035806d009601bc024804d01ce283c0398a95011a1bf416442cf811a2a42164ccaf14f9061e0398a9525a62a120a3c073152a061c542814725a629a20a3c24b150201cc54a8187150a3edc44c8a89035639b453c941f112e2a4408d806b00da012c0378049009a039c507800714da16ec5398f6114e226540a391b10dfa29f20c3c24b1502046c035806d009601bc024804d01ce283c0398a95000e29b41648a69059e2a740db888315123b342dd8a7d20f6061a167c2c914d201cc54a88971522092c540811b00d601b4025806f009201340738a0f000e29b49a3869114f90b260398a95112e2a440038a6d06da17a41648a9d206a0232164c073152a17a40038a6d1106439a046c24b1502046c035806d009601bc024804d01ce283c046808f0591092e0038a6d00e62a541b18073152a001c53681f78e5630ea08dcb8100e62a540038a6d175a316c53c8a9106d21cc408d8a8910be513c54e411b80e62a540038a6d175a29e462d8a910e620da43fa40e780e62a540038a6d0e3e039c42c8d8881cf039c0038a6d00e62a5438f811b150230342da81f7151204041e791eb14e20f8c7168a7483ef01cc54a800714da1c7c655411b800e29b40398a950e3e303403985cf15290406045808f03563bc465240e7800e29b40398a950e3e022c0478a9d036e2a2407381011532220c5d187ef14d20d5c5388bef150206ac1d74101820201cc54a800706c629b2080d41f00e62a5454e81b7151218643cd810114f22a740738073152a06dc544941f000e29b438f87d1187629a454080fd1a9229c2080ca9d00e62a54003912314d9039e0398a95036e2a240038a6d01ce448c53c40e780e62a54690887910b501ce0038a6d00e6255c0038a6d14fa07b41258a9100d601b4025806f0092013408d8a0f0df601cc43781f701ce2f9c36a823908ca04045fd9098823701cc003816d14d904060038a6d03da046c1844073800e29b40808a7906b607b43ec830900e62a62080c24b152221bc0fb81f1020229c4073808d01160b3c53a83d11c6e39fa167c75f000e29b40f68175018e2e0c5a7424b8eaa001c6778a6c83ef092c0fb8859000e29b44378a91059e2a241b38a9d10ce1d9c53c82d5196d0d9e0fb886f15220b3c5448955169d04360868588859f21fc432887114f22a7446f8a988497001c536872703ee21bc54841f7800e29b40fb871503ee001c5368275083a2a041e38a89059e29f40738a79049629a42e485cb06ce389438390a907262a421b3c0e70112022c4e589cd1902232c08483670192308454e424b83ee10741e38a891502175c0808a7104960f6c1e88a9d14ea19c440194e3247d092e2eb810114e2039c046808b0852253c4a58db51806092c0648314849730842d68ccb153907de1e38a89059e29f40fb85c9172229a2104c637212907de035806d009601bc024804d141e0f1c544810114e20824548848b03ee2a741828a75095e0f3c1e8824b14f112be0808a71078e2a240fb8a9d083a2a0433882cf14fa1c04047808901ce1f8c4e48d13097611ec4e08b871c920c520fbc20915220b3c53e8701011e022407387e31392344c25d89cd119627045c38c03020229c41b38a7904960f3c0fb883686cf040453880e7011a022c1ed842884970b3c1e38a89000e29b41b382d5008a0d6c125448b80d601b4025806f0092013450782091522001c3938a6c84130b3c53e870101ce1f8c4e688cb1392371420e8a81078e2a24046808b20f208243ba8a9d0ce2074c3ff88571c7229e220ec2cf14fa0f1c544810114e2039c0038a6d0fb22a6463f81ed14d20f0c06980c70c7a2e0c0b68a8c878f0404538800714da022c04783c703561f641d78a9914d207b406283c2878f0b3c53e85c301ce001c536808901162a043ec8a9903da0f249218a69078602c4063810b1af62e0c4808a910daa344c3838e7087870f242c6847908e241c46ae43059006224464a87b30f2e2f12167c00716ca29b2113c72d03da0c0468c93e08413039c046808f0e021f8c4e487771b9507de36d831283d304cc0344187951219247b041018202001c536811383da543a080c00714da058c0738a6901160224080800714da4b34058810b1902272c4808d1302262a241a4806f00da01ac0268049011e012c53e81871766283c3808e25097a1f6443d84651532302454841ab8c921944a0f411394d2001c5368113030e058e1a48162830f29a40038a6d030e47ac8dc818f1c3603cc05192cc830f29f408080e7000e29b4044806f00da01ac026808b0092012c50787010c1225b4474810b01624b32089c10101ce0224037806d00d601340458049011e012c2e58a77022619bc68b85ab0b5a26c453e847b0192283c38084bb1f560422089c10101ce001c53680890116) (ReplayFast.packedGroup 6 0xc40bd865b0ca22934528943308ca0a6425c896d12560c4214cc5e105aa1c2c14c8a3482f7093452482d5095600b4018859f1302312c689831102f62942188c2d5011e2954017802b233e17845209137146a0cfc3858d9a82370b54255824d149200b40188027036e2934528811b0b6e16644c08d1302f705ec80042d594b2023c05d8a54859f263453242c993221a62162cf6912510a66047913714a90936126834d011e29543888bef058a298451c885911060a6453242c59472202c1268331011e2954017802d01760d941af836314b2313c5188a41146a0a6453281b71bd20c4451e4299849a0d8c51a808f14aa02ec52c835f14820b0c1b28a31066200bc015802d07b60c6449d8db51896253c6cd905b0e1629443108a44849b023c61b8a5482f7023c52a802b006202ec52c870b0aca28d492384b481cf1ffc428884f1c161a12047c17b01ce023c524802f005a2fbc61c86f906624ecc4d2893f062e0d3451c417b81ce023c524802b006229743ec8a6107920a649218a4514621c042e493b31346232425c846502f5092e3419390848b1ffc113c78b15160b1442840e781ce29741648227114204ba113ca51044e039c52e808f1492173463883c9025d089e11382cf01ce297452285c32002092c4b1422781ce29741648a59113e04ba088c1ed06b60b54393913d049a091418d925f2666089ca1380450222337a18dc72703da0f045db42cf8592039c52e86f90df61c043818a59148a28d40f6835b044e46dc3b48ee88593039c52e82c914c20b3c37c86fb0e021c0c52c8a45184a28d2167ca4101ce29741678a39066e00bc0168031142e1b82167c2dd059252bc53042c981ce040a11ac2dd005600b40f68163259a2fd452280b1146217240834187975e366a073c0e7146a00bc018818714c2225c441889b01aa29645328a41147a1ddc37f89392929061e0738a35005e00ac0c38a651116223c52c8a410dfe08d4518833f1b36248c125cbc1276508d607381b7011e2924a24804721e5061e0738a3510b2023c524802f005600c40c38a511146229c52c8a410eee1bfc37189a5173e24ac4f18d9b106e0cfc19983cf14620e3451c4187811e292436c8187149a4b4c51882352832323211ac08f1492173c017802d18763334198835f147229041ed83191b6a253c50a81ab9c5a016a0c3c859011e2924017802d0c9a173c0c38c3b199a0cc41af8a3914820f6c4f94187805e00c437c872314b21ddc70240e7811e292436c872b0ec63aba047c08f01ce297437d870114b229140a3c7551b8d039e04786d903621a3c52294750e0a28d2047c0e7149a00bc0168031011e297408d90cd0b41046e32d864901ee06dc52840e781ce297408d8a510b724fa40738a5d0e0221dc522412f8fb2298208dc0e714ba046c530812f20ce29142de93e8825f1bec7498a588237039c081c7d914b9039e0138a6501ce00bc015803102061784a19862508ca2fdc52c8777268a28c408d86e3134623246388a450b7e12e208dc6fd18e22912081c02714ca039c5288651020626044c28cf7173e24fc4f0811b14b2225c530885f194a0f3c0978a3929be29048178e2b00b504be0138a65005e00b418d875900b5046e01780310dc9040e0138a6514a21944080c02d00621682073c0e714ba1be401780310e461ca452c810314a22674080410381ce29743918a590e561be4017802d006206dc40087770dc6268c47293f7149a196c2d04101948a16dc80040e78df2023e017802d0062433c046c5c1146216f4522808b8b6a11dc5b340898c020dcc41c4073826a02ba037cb0316762b1c9458d9a80d7099412e8139025e13c4034404b9662225c599404980961f44024404b8e3e1e6c0358d49224606dc42c92a50dea3dac5c9823480931c7c3cd806b0122448c6a486f1040e012c3ff81b7004e01bc0248b29167e2c2caa28ae50b7651b4036404980de06dc38f879b224635243788091040e012c01387ff00922c045968b1f15b650ac036cce300b5012603781b70e3e1e6c8918d490dde11ec3788091040e012c01380491a6e2b5456e8ad90c32068c2dd869b132633dc747404980de1c7c3cd806b0122448c378820700961bbc0db802700922c0c57f8ee10c92489467b8993226e02ec5838dbb00da2bf2024c06f066a01cc024871f01221e6c3788207009606dc590806f01a61bbc23d81f11e161672039c06f036e1c7c3cd91230dde1bc4048820700961ffc30c80fd009201cc76286471d7a52d45928757161e463c2038b9480e71c7c4cd88cb1802016c1b182df22b901be0db871f0f36448c6a486ef0de20244103804b00d6009c5558aaf156e2ab430c864908f61c7c89b80bb0b6a54e47478cf7132636ec554806d899243c2035c6ef1ec6399a026c79b0de21bbc3ff80270fae428c39c8e3d0e82019c1d9404b8f361bbc34291e908223af2024c5b5226d006600380190056234a003c08d150a0404003906714f9001e0468a8500e62a540738101286611949f380b10bc2061c1258a8100d601b4025806f00920134507800714da0224045808f090a16fc25a896d11d2040c06982c8820301cc54a80e7011a051c54c941f030e092c540811b00d601b4025806f00920134507800714da2a240d585bb1ec204044c78c0313d21dd43bb8a910f2a29e453983d714e2))) (q (ReplayFast.packedGroup 6 0x462c0f7928688eb521485c81ef2732141c23a80690b0e149c3548f228e6704c439992fd13fa0022431c8631012182c437d18b10cb07bca42486390b60f3c97892f3068e3d14a428c2903de325c8c5860e90b70b7c16e92f2904f2ca42e58b3e803f140c00f41818c4a060236bc0c7078510063b486d684f7425c9e64131827a2024200827b104e0bac860918b272e404c0c88809027a0e5486084f31b4604c403448279012546c5c6936f26c91006404840123165464809440199b2202409e840105be4302200c027027a064c72794b90e221c8c98893fe84f704f420083f10326393c40493970c5a202413d81ef2282374c2c288270da520f64028df5212e097409f929c9057224c1fc8854825b1f5409648298faa3c1c798418f967a2c9c9368649004e2cca03ac0790b0601d40c781930b5901d600480750556121a410c5d127c616b2095c1a1033604ac208480181a62c0c58983db1e5d1aae59686ab16011fd63bb8c9b1f4d1fc63ab8aaa86fb0df458747c58cb64684588912915591eee13881a88f6712d4208479586662e5a3c7c86b0eee07f41998e951aa2543441e476795861d9c5628ac915962a849a38ac08f0f07f47cc476da10220d23b3cacb10ba2b3a18cc0d306720c62003c00716ed1d460038750829f001c7aa402b8056001c0a747638056001c71940cd8056001c06647538056001c86e47398056001c78747218056001c6f843ed8056001c1f6456d800e15b237ac02b23c51b9e015800722b51b96003802b0f0d1b0e01580071b211a760158007150d052e0158007029518fe003802b17fd18e601587c48283001c0a046218056001c6bf4609800e26aa2f8c02b000e2eea0d4c02b035117be003802b19b517ae0158007171514be015852e8b7300ac003902a8b6300ac0038ffa834b00ac0d245a1805626a22cfc02b1175164e01588be8aa300ac45b44c98056001c5ba44b78056001c47044b5800e00ac46e44af8056001c461448b8056001c46b40718056001c0384473800e2302234c00711b10156003805488a7001c46a441d800e22f2208c00711a10f1e0038a4a875f001c5bc40858c5e021498d439396062f7c57f437d95fa29cc55443738e460d9e66490b886ab1c14676434f875a3fba18dc7430a2e46fa188c1fd159d0b961958bc7064d0b563c58a8f129227fa167cfa121ad0a66a9c8acb166216fc126c65b1b4903ce5e48ded081603ca11acadd15aa220443c8ae1112e2b92115c7212a0105360fe8b46825f0a847be410382060efc08cc5e70231040e2f380c5020646ec239858a82370dd41be814d1fe904660819104811f06d49f087d506ba046c4cc81190d860bdc0474101a7c2179c080411b8faa42c496a8cf082074f84080c0c508d1023e3ea889525aa114c579844c811b19bc33980088057040452e802b025d00c60f785230da900be9f0951e805700ac7888a40805b1c1c6b8402b82022974097810114ba023451c833714c600c40808a5d011a28e419b808f14aa00bc015802d1276312c0818a592042461c0ec8a450e1a45aa081c031020229740468a39066e00bc01587091b3500c60818a61146a00c4518810114ba023451c8337011e2954017802b005a0c5c49e8fe703da320408380b1078500c60808a5d025e046c5328027149a040452e808d14720cdc017802d006231fc8da8a5114923c2c929411b818a023451c810114ba00bc01683db22ca24f46da88e513c208ac52888c5149a040c53091b5208229242da811a82070404081422b818a0d842f1877c811b0234532810114ba1f646ed8a60811b040452e802b005a00c4433822b146a0d040468a49049a29442e58299146208d4522870d1906172471280b11392344c6e8878e846b172c11a42998b9629dc0478a551a4a3cc46eb424d820229740468a49011e295412685c30b8e29147ea8a30849b040452e808d149208ac51a834110ce00ac016824d146216a464089cb05aa1f8c52286f91ead09360808a5d011a29241158a350682219c0478a55005e00ac0188fd5148a1c345e582cf049902360808a5d045628d4433802b005a023452885b9023619444c28cf711d227842d4902f0fb228c451e8a6105ca0ee466e408d845628d4046810114ba219c14c8a3105aa29142ef823485ab023c52a810114ba0d04017802b00621c345e5903d059f27240ec8c4b1a26366c3c78a5908ca1b9a14cc10114ba0d0401680310532291465d8bca8533040452e808f14aa3f4c097424d82022974017802b0e1a33145e54235811e48bc52a408d8202023452e422b811e295438a822b14620d54a37422b820229741a1822b0202297447d82348457040452e822b0b22023c52a87450eea219c6018b7316921acc51e422b811e29545248349176505ee1a78bb28203023c52a81011f12291208dc02d0062167c5038651059d04061268a49011e2954017802b05aa05ec2db85bf14a228c484782990fa2290451a82c30202248c6cd822b06660764a878a3882030934524817b0b7e28c408d8a650202196c9698a4c820333cc1268101149105ee1268a490236299416a84ab011e2954016803102f628c43e88a350e160c44528865120664002188c2d5011e29540bd8a310fa228d438585e9005e00ac016908f14821c4461a91670662223451c417b823629941268a490056) (q (ReplayFast.packedGroup 6 0x2f2c1e889c1139a2e1c4658d6521f21092066c85b0fb211c49f08479159e1a4c04e8b1b0b6a1f842e48ab722b22fa4062911506960d747d08ae5161607bc7dd8175060e2d1c57c839d28aa4c941e88a2d126e36d429982b711d6253c1bb814b084900063ec885b159e027458d84e3169a00043ba8417038611c49f080cd0b6a172455b9159018a3e84183828b0399033642d87d9038611c49f0847908ca138c04e8b1b159e2d3400084170a6e28840398203016203142c1807904aa2adc9c381c1019200f41a289c91896344c14e901708f6116c2d780cd1651080e3ec830902ea4a5c183833115f22c2c1ce8bcb10e60b0c4e489cd1896344c46590ed24722b941e9950f096e2adc48f803d202e080c36d8d9a8387138c42d87d9013a2c6c5678b4d0002105c26381c317964e1c19880c50611070e3ec885b013a138c58d8acf169a000420b86d5139227044e58c4b1a262e1c6798c81111a0c240e187b18bc6162a0e1c85b0d261ec419887d9013a2c6c2638537169a2b3c0398ab7007a0a7422b88b9045e070c5e184c91216007413488b79f4216323d8c7d9104e162a22bc85b0fb2027458d803d066214dc3d782c3097a12ec72d8457003e0d1c4ac8ae5096a3fcc68d44178fb207640f781e71f424d1455b85c9007a0d1471289c91896344c45c87af116d000642d87d9169a2b3c349809d1636138c000841703b207bc0f38fa1268a2adc2e4803d068a38944e48c4b1a2622e43d888b7897a12ec232847b0b1a3dbc03c44178e961b5423c885b0fb202743a586d508e24f842328acf1636105c8db9287177a4a5c8828ae51e8202c455b82550b92389406480d313922ca468985af113f11ec80b441790b61f645a68acf16160b0c1a087db013a1d2c36a84711636138c3688735082e2f2c7f380c52a1e05d41838ae515f20e7451f894b18060ba474e92aa882f1d2c42d80730fb21f6c27189c118060ba495584d116e6209c594841715f1136e48c84528003216c04e84e30002136c36a8fbf1fb63e84063858c89b71f6458d87db08f211c49f0889f0ec20c34974873515f20ba495588b7250e2ef457284db180a2df245bcb0b25fe4f7244fc7d908e24f8423c8acf00d2031c18482cf252e0cc459493dd0b7a2bd44da400190b61f645a68acf013a2c6c51084e303b207bc0f38fa1268a2adc2e48351270e27246e28d1327ba1edc3da82bf0aaa1404295889f08ca11e42389017236e01a403c809908b60524595800103ea2b9244fc58d018e3f6c293806889b71f64567833b08e24f8423c8b4d179638942de8ab716520314183935302ea0e7458593dd1baa2be2263c5bd0b922ca491e8ab6813b1f64263809d0bbe136a04ec4c70fb2027426dc8bd1cbd027642d87d9167e227c263847700e617d42da85cd0bce2ca4aa2809d116e058c56788bb2a66136c3848b4d0b1a031c66444db808611dc9c389c1139633cc70992530d3e11ec2aa84db117b1c4c01d48bb85ba0d1c7a28fda916f1f6455b8b2915ca1d9419e80d3130a2394474893f13960c5c3f186f90b1a02c408386d3044a21de0f68ace813b01cc2fa885b0fb21734aa28b290bce16d459f889f098e138c30a85250b02015c322814902b621dc92f8b2b1e82027243bc7d9156e2cfc585953301fa262c572899305ba33dc1839253140e079c0bbc47b019221da04ec7d910b62adc594807324be2b3c5958ae50eca034c4be898519ee239448288e9127e264c4e58601062a429c18b86990fc605dc112852b020e132404e9056913f131c42d84770fb622342c585df0eaa49a2446c0c71fb5131e42d84770fb6131c446889f1143031ca088068913f11dc2c585df1b8e49a2446c06708ee371c93485df1f42161a263c7d910b62f345a38957159e1c0c23b807309c6227c03280671142079c2608b29111a031403c8ab719723dbc2e0847b098e4e1c8ba89c1167e33cc929488d8fb2019c4ab84770bea22840f384c116522f345a38acf0e0616342c586150c6e16d42f38b3f2a8a4e1c4e189c1120a33cc3009253140e1d94090888c914311dc36a489f90b611dc03984e30daa1f645e68b4712ae2b3c38184770bea07bc0f380690982031c6c08b290b1a16d42ef85e702b62cfcaa29387138233cc9298a070eca223623d80c905ba21de7b780ae90e70f540929007247121c63ff92a690df16d43ed83c922b2302c2c385891e1240547f393e108f2031c03c9071170601a485c81e7274a1cd41808e8b266609048b0828d1fee094c71d485b89c60f2442d486595a2142455e48639a221e4c6aa800890b711d43fc84c4905f1c947f147338322352a356c87b1bce170c649457d833617c2283c1a3068643ec71244c5a63611e426240738a0e01cc27186ad098b0f242c3858d018e42e436a81ef03ce0bfc0348079105e149c7b787c7098a1adc2a0857c8d5b01cc1e4847920e240fa283c07308eb0f2467a42fb8d9a1632039c7d900e62cd2087d3e1177901ce27193d710de43a428387d90fb6191c4378865290a07b45678073021e031c23a410f8fb6009c95587d90b1216342da847708f211c458d806927c23d147448b0b10720d046f0407383ce0bc417e82fb0b12163423b847908e201a409a807302d2169408786ad0be5141e3ed802725561f641e7885b27ae218c39992f125e60d1c7a284750c5a) (ReplayFast.packedGroup 6 0x185459583ad15f20c240ec92cd159e0c2c58d8b3f0b8617d45a68e4102be4aac9ce86ad1bce0d144c98991132a263c55b8cf7120a3714601923d0c023db432a80211652049c0a08a0682bf0b741a38f451966021c0f88351156e48f49d595451ede103437590b8829b47cc943410d8fb21f6c06280b105ba2cfc58d84ff08f20434720814d19660fe4064825503da4ccc36a8057270a2bac3eb414d8fb22d343ed841905ba0c2c95594050fb2031455b80b11636170c5108acf04aa4ec401e89c9138237146898c031eda3b6432a8c2d12b605e42d883ec821b019c3ec80c5156e02c416e83471e8a33247938cef03b2289c56740258002216c3ed885924d249fc973802505ba0d1c0438f4519920284062815f19ca42e4387821903ce043494840a185ba0d1c7a28cc9010e4b3459591cb019a46dc2c6896f0a3a4bbc10c402580021f6c42d92e724d21f7c3ec809d16362cfc2e180730bea138c01280a103ce0b8494b8065021b019c79340a195ca4b9c93f926910b22c6c0508b292a8a0434066858d0c8a25bc5a38111062253fa086cb2915ca4b9c93f926910b22c6c032806325922b3c02380c108e24f8494b91bb0d9a2adc0c49129168d030603180650b1a162c0b085f323760d7406093e119e20452050cae51636028403292c9159e04342c6858b2212056c0b08ab7007a05347b784990b4e168ca0093bf032a3d2a0a6d2c9159e2b949f080af252e03242d28d9d0b4e07648b593bf238a0532086c06508e24f8494b8f450d9a1b2c77a87d7059a10c4096824b0011028605080cd88f211c48db806927c252da050ccc90b1a44243228ab712de14745a3811125de2b3c4e7803d01423dbc2d98d9d0aa60022050c1fd08f6395c4d28cc30da900963ec885b15ca00043ed92e724fe49a442c809d163603140638ab7199233bc0c48acf168e44a41228b288003216c3ec809d16361f6c00088590fba1f7c0ce8acf004a033423c84710386087c05880c5018e160c03c8ab700d2070401e80a11652043474491b7047102863ec885b156e2b9406980a1020d04360868e8b0d7508e63ed92c105a6332494f421f838611c49f0847915ca2b3c58d90d71652087c94b91b703b21b2c8828ab7007a44a40698b4722d607c47b8421f8386435c238885924124d141b7841f23961c3c7eb90e4838711c49f0847915ca2b3c58d85850afe3e843e181ef02ea4a5c57c8e89161648247dd8b4713ba4c943388d9e819b0334a0b8fa0814323f405088fa819b1f6442d819d159e1f7c3ee885b0d26070c3ec8ae5013a2c6c9a2858d156e02c401e80d3020e3d9447e88fb03ea02865c38cf30141009600087dd10b21a4c42d87d9013a2c6c3ed82dd004a4b0490483471966021c1fc80c903e2545c2258451077e46dc0d68fa108f23b740e18a03168d00963ed885b05ba1f64000819d159e1f7404e84e3004a087c1a38f4500d211e4066421f8fb6216c000885905aa3a220a5c14b0b19009616e88591636019c03181ef0ed6543c9438fbb156e3a245a3803d0daa1194a468025043e1f3ca1685850b0642ea10fcb1b0aaa15bc25e896319e6073470e88550c8e4bea0e6c4090c69009655b87750f8207342e58024839b2c6c594939506aa335c80b419d90b61f6c0ce834928de1c9c2ca9208833b1f6c42d87d903da1f7404e807309c62b9401b8fa1039a4f840058ab7043e067423c8069163a031c585830721ae05d41ce8b2915f20a2ca3683d1126e17f47f6421f8fb64824101c24906b611e49d641cd8fb207b423881cd0da900de0f6885900ce080c7b784710daa067414292c1241220c4124835b0faa00dc64792051331080e031806703da21649f08b1d00164824022872719920b447dd81e5048e087c3e540018d26216c3ec809d16361f6c039800103da080c23c8471163a4f84585800b156e01142e483430fc6270c4e088eb18062e1c67982b7104e2ca4854917504724b341838175285a2b941ce8af921aa0f446b281f106ee032412385fd18421c543939315255508e642d87d9163a4f840f680790522090c11c825b090d08e611c90c28487450498490d503e2090a15bc85b0fb22c745858ab70686027402281ed051602c4063807900d207040508291a6660d24102c205048502862c8885b0fb2027458d8ab70b9228840398ae50eca034c2fe90a708fa02842c98762851707b4966817515ca359c57c4203800207b436a87d9000207366c7803a83871f644138586833b07b439386d28057015c2c6400189c60004015814b0eaa1634a088fa0819b1da431b80cc8297031c66486d503de3e8403480cd8ae6149a015c0010fb2216c567809d1636119423880cd005602c406280c70b0601e412a8ab7270e33240f380c913923eec6898b47202e30449ca402b800203343ed885b0fb211c49f0847908ca1eac04e8047159e1a4c58d8a2100e6052c55b9387007a0d144e489c1139627346258d1319e632044658fbd202e1404295856912ea25dc4bc88ef038605d494b8af916160734134876b083a3eec015819d168e4aac0848cf92729073651082cf00d22ca40a48bc300aa12d41e9823083871f642388479159e2c6c0ec81ef03ce0d4445c82cf00d202641488b290292006c93084b48297178c0a581ef2399052e3ec8acf2a1e05d4183929715ca44c457c839d1616)))) (q (q (ReplayFast.packedGroup 6 0x1a4458d409d8fda228c04e410580022d440398b470bca17a458d80450e0a1bf45678b4d01bb0504a4f4073800201cc5a8409d9cca447a04dc207258501ee05f8321015d01ce37c80bb169a00bc567870b29d22c6a017c1ed226e0d8c6c78583061100063ec885b013a2c6c000870d0e0e1c045678b4d168e00960f68fc08003216c3ec809d163601cc000802502e200bc063810b159e026c0b68cc900f603745a6409b8fb2216c0858acf005e02c40398001167e05c455b809b15ca027458d85c3004a0cf43f189c119e6489459489cb19022e1c60189c91b8a01142fa8b47020a033c0bf4105968e2adc59f8315062e04141e781f12a6604447228b4d1e6e0ad416589cf239244420bfc7d910b6026c5728171156e0cf404e8b1b00022cfc2e180250fc627245cf89c1170e06940178a2109c6032c0bf81790a6e1b720d2ced70f7905fe3ec885b01362b940b88ab7019600bc04e8b1b00022cfc2e18025067a1f8c4e08c0313922e7c6898a2100e6138c03889af02f21b8436e830f075e30b422c88e70f0905e623d817e821700bc058885b0fb2027458d8001167e170c012809b15ca05c455b833d0fc6272c64089c1170e27245cf8d131896288403984e3007a320c118810b019e032c0d18179168e395c5cb847b052605fe7b786e7038201e20bcc0cf0fb22cfc58d85c3067a1f8c4e08cf3244a300c4e48d130fb61b640bc81a5061e30b495541798fb22c6c01e82210b860cf43f189c1170e27246898c4b06a208bc7688271095e06a44b08565200500be039885b0fb2000459f8171156e026c572809d1636170c012833d0fc6270467992251396384c6408b87180627246898c4b14421f6c01781c322563e5c10f8acf007a05e45a3823102fe08e41a8822f1da209c43d9417f970e49747f9816f019e17ec0bf423983f207c401e8a21034a12d49558959106a3b643ba8e091c8108c6299852b0975087e3ec81ed06b62c2c4fc86150b1a11e4238817527c22be418383d1073a141a0bcc85b0fb2027458d8001167e170c012809b15ca05c455b833d0fc6272c64089c1170e27245cf8d1318961f6c110803d03fa2e5c6de836f0ab20d4418b822f02f20a4c22b84190f75070e017885b0fb201cc0008b3f02e22adc04d8ae5013a2c6c2e18025067a1f8c4e08cf3244a2ca44e688cb1396384c6408b8713922e7c68987db0bea191c29a85f70c9e4e740e18b47043e2b3c0fe8e571c960c5a10fc045156e2cfc58d81ed06b62c2ca999215001a1c9c25886e10dba07c43ba8247056a10ac214839d079e0c1c3ea885683872c6c6f481c3159e0d6c90a8a3b21a9070e5948ab715ca08841b781a5062e0c4c06483cf0b6647bc23d922c834b1b6459f81f103f20692017c85b0fb201cc0008b3f02e22adc04d8ae5013a2c6c2e18025067a1f8c4e08cf3244a2ca44e58e13190227246898c4b0bea0c240ec81ed06a22b3c0f881fd03f222e45a3802f0a6a193c9ce81a5895e25848018e4102bf1e44704402f861207b45678ab7167e28842fa912b1f2e00bc585815f057a23c4229402f861207b40d2858d08f211c406686cb236e00ba0d2cb3f0c2a1a64720896f0e1e19147958f4482e31f6442d809b15ca03140b88331067621dc1844171800201cc2fa885b0fb2027408b9545165203140128b1b167e170c27187e3138627044828cf3140e494c0b880c908f6396c7b7835d27c23d148e580cd015e16340908c5e82e3216c3ec809d1636000459f85c3004a1f8c4e08cf3180601cc2fa811701362b943ed88c5255606240b84117818a44242e8924308f211c43be864527c20d849678161008e079c9f1811682e3216c3ec8001167e01cc04e8b1b0b8600943f189c91a2603142fa8b4d1c8205c43239545221217442328a5682e3216c3ec8001167e01cc04d8ae5013a2c6c2e180250fc6270460188c51396384c6798b871392371451086ad09ae3e5c30a861b0336490c594918924a614cc31080a19dae1b9204dc02510b61f6404e8b1b00022cfc2e180730bea138c0508b0b01362d3406e80c52a1e067496681d92a8a2b3c1a082c30fc61ab44e489c10c2a37146258cf30b1a122411492fb0d96308a06ecb0b167e170c55b953306861f8c4e58e130eae17dc26b409b90b61f642718073013a000401280a116160c2c58d8b3f0b8628840a08acf06821f8c4e489c1139627346258d1319e6320470988cb02e206242c8819d156e54cc01e85a9021602c404d80dd202e12f429984b10a02191c342815f22560a3c47688f108a612d47f9823081bb119422c801f0b1a256430a88f524ba03720cec0c5069617443be418996362cfc2e185f51652551497d92530f2211ec5af417190b61f6404e8b1b00022cfc2e1802509c601cc0508b0b0fb6050456783410fc6272c7098c81138233cc60185f525564e7439d89d10a1230b441a8af9079e14dc25a88ed02be0d2c16e8f8f290e25bc97d415f967e2adca99803d22564aa20a0c727021b0d24a3740a18fb60b743ec8b1b167e170c2fa8419068e3d140a68479021a4b345958309075a076457c858d0c2a05044b780a125564e740af8ab727620d444e081f118060c9c1e78c2c82bf2c6c5a3893501f648f459492fb1b66383467d897d0f0605c44829019034905063ed87d905ba0d1c7a2814d021a11e48e5858d0a4a) (q (ReplayFast.packedGroup 6 0x3c1c43194f50f26020c5af91d11a7e1f2416b8441165501de4b7948d00d2031c16e817f0da61b3c2c681e700ae0eec2f988631e0e01ce24e8f6e804b0004075801b00e61be472f85df004a031c65c8cc91ffe01dc6ec4025800203ac03986f91cbe179c55a85df0b9a063c59385b508ee006c16e858d004a07bc0f3918b02ee1b3a0cfc993132233dc482859b1e8618020bbc61500022cf416e84e300ae1494595864516124b940ad81a30d36264c67b859702ee166a012c4770b1a3f8c02b830680371be400d8171004a179c72f4171818a0d840f68308804b00040758b190036031437c8acd0e161c145a58b4512de523401281e7239a067c367847127c246ec11288af0fae05c44218820844b1f4c77a91f10aed067e00080eb16322b3438587551695035e189831503ea07e406b80d9000d009658c8acd0e0a2d143858fc11695006e00080eb15c61be455a8025159a006c58c870b0e0a2d2c5a2896f291a01a406380370da60c24238935506dd00de4b7948d00d2031c0f3803708e21b349f0819f0b1208942e58170844b17cc68887d721ca15dc09691e90f2640c20cfc1e7006e11c49f086cd12de523403480c70a4618ec0ad836f015e05c46888d9d21ca15dc8f48793059a1f3201bc96f291a01a4063817f0b1a18ec0ad85f31e5634f487285a7015d006e19c8001143a1be427184771cbe17342ef85b5164e2cf40c780d31b2a2614474893f17320c5c85381fd03ea08945a28ff30212041c12f86d30502067c05881e70b1a02648c5801b166623b425a84e70aa1009637c81ed17fa01cc0758001156a011401b8d8f08e24f8437c82750fae00946278076806f00040758b1900e607b457186f909c62d14a3986fd06620d6c5a58b09056e0af40ba8af707a253e4593824725ca00dc167424780022b8c58c8b4528e60cc41ad8b0903da2d2c15b82bd02ea2bdc1e894f9164e0a3c59e82470c2a435a123c00128e60d6c58481ed16960adc15e817515ee2b8c1e8833105a23d1c15a824703e20c4c165893685a32bdc1ad8b09129a274c64e874b19dd0a3e0008b0916960adc15e817515ee2b8c349828f18022534165c9d31d92327215ec0c7176d0ade23c8400851f441c7a640eb81d6041676a802f06c61a44343944481fb3b541b48caf008a3bac01793db293d03ae03986f909c604142da85e50bc2173c0758bd50386515c142828b01fa2b0a145cc3301ee0d7c89e8c310ca227a44f08cf70b2e166c23d80c91ede347403c8c29085e2caa142c35f0eea1bc48618e2d00c63d141d987d50e9103f6587870b164903ae08285e10bca01cc0758c4f051e21e456380bb049503ae08285e90b9e17842f285b500e6000407580f7056e070c14280fd05150a16a2b81c3004e1be45608acb15862b141428f870c9243ac16e89930fae33dc4208ba481fb009c2f485cf0bc217942da86f901fa43ac16e87d71b26211402d8c4d0746032415e870b156640440d1803d067e423215ec5b5155239bc58b8b0f140e25ec7c640fd81fa1c2ca948b0e81fb2acc5928b3101fa2b8215bc0270bca222c14785e90b9e17842f286f9017643ac15b8ac715422b0c56280fd15750ade149824b056e1c145548e6f01fa2b5a15bcab1165e2b7c07ec61901f90a3e57e82bd157d03ae08285e90b9e17842f285b500e6138c075828f056e2bf415ec70501762c1215bc5b50bca17842e785e9051e1be405d829304961944148837b19ee278478c8b6f0eea06c4632429181760d3416e913d146e451c70d807905220c0a125c24b16250a4e587870516450a461a682dd0176451c06486510b3633dc4f0902f00b60edc1b9428f957e2b1c5608aa1158602ec0d18a7315922aec85592e1158903ae41885e90b9e17842f286f9038622c487580eb157e2a8455d8a73158503ae37c85e50b9e515c2f08831116243ac0b880eb05172bf43858b0682e31b3c368847103ce3dc48728ff91a0d03ae37c85e1106222c43f785e521d6515c0e185cf0b6a1d2c0b886d30516079c17e82f10eea43942c68e2927fe11ec30a805b1e3a3d3c1d180ea82e317a437c85e50bc220c445890eb2a5e173c23c85830d9a05d40b8870b28690a2e2f0883111621fbc87585e90b9e17942da86d329720bf4178858d0c2a462c7148f4f00b650d49808e0e820b041437c911682e32aa45608b1715ae2bf4161817102ea031c861417195fa016c7a3894f1a2a36d46b38b0e820b1be43f987ed02e211c4082835f27c23b3c4584285804e1c2c2b28abf15422b1455d81a30b8a1864350899b119637a4600805a83872c4c563870b1675041608280bb03862c4c563824b8e0a2ce20e1c10502e211c437c87ed10b222947328ccd0fe60d949f080bb13060cc41b980c70b124b3c318815b03ce02bc064824513c2070c75f8c2b165d070e37c87f3066233341b2824513c21fb442c81c3127a3204121824b2a4e33f455f424b8e0a07f458881c115f9070e37c8ccd0fe60cc471681c2848b23fc6da821f0472090e5518ad715aa3e7c55d4239862e42f4a58421f9d7e0c5456f41c380b64ddc99e943b0e0a2b7a0e0c8c51b6e31aa0b8c6f902e21fca0bfcd8106cd05c637c810b8da60bf42c541058df2397a039c6f900022d440398b47020a042c56787050dfe2c6c7948b4c82171be45a38ed522e63bfc04e8b4d0dfa) (ReplayFast.packedGroup 6 0x966127841904420c2c671805b04b20b0c1d190048813077c03d42978b760dea027c01b13c2277c6d888eb0dbe1b741ba83770a66116c14b81c7024e049426489150b3e013c2744401a622104a17dcb110c922c4a12ccb4315c22b2c5d0940a83834cbc59041a58d1a49f20c0cc55177105f62b2894682f307f40e0407b800201345a2807b1bb22b8c0bc8e3116324d1455a817d159a44a40d2417d8002013403d8dd915c605e47188b19168a07b40c0858d0612435c23c833106b62c9c0ba8b0902fa2bda0c0c04d00f600046ec81790302069659385cb181637320c0c0c703da00049a28ab515c638c458c8b450036121406985bf1d32433c4c281f1127e100423c806908e201e458e93e1090e096413e848d060105e60008dd915c601ec0268b45030207b40f38acd03fa05e458c84772086105c2c6417980023764571818103da2b340268b4500f607f42048ab50672076450e801b09c600f48b5822d019e032c4918bc1170e395c6de81a50eea05e417d873e8813006c00093cf22b22c642da85d1164e063ca7f4181940201ec200858c829738c40a587350d9d035e041879727d901ee6ec8a010002035c599804d168a2b8c03d8b1903022b340fe840903de079c7d084c1167a2c9c20b858b0bce2ad419c944c882f0004593801b09c6031403c8ab514b63dbc069847b219d102620084e30daa1b4c02b830727c21e642c541818e5a2d8a03dc00115c62804271807b01ae2ccc0268b45095606042c881c9159a05c40f684090be6360432285250da9103603393c688134fbc7d041c9890a44a472b8ab51346031447291890f622cf20c0c4ab00022b8c50084e3009a2d1450e801b164e48f455a818108122b3419c81fd007a10340ec916b045a033c065892317822e1c72b8dbd034a1dd43738749049e0722206c6d51f861b4a204c1ed06b60c24200c0c71fb61b520c0c00114022c9c91e8ab509562b8c58483350302019431b8525167a000406b8b33009a2d1427190c30e7e1b540f68acd0e6a07f43c581c116a506060008b09140248f455a8ae30c2a138c03d8b51282e3e840348b3d018e06040f686d302ea1c9c57b8b4b07461dba0c0ca010002505c91e84ab1f42299c59e8ae3156a2c2419a861509c601ec06b8b33009a2d1456681fd056607045a592ab19c61d54438417d890a0f44a7c9325156a05c456640d781ae462c0f783e481af013480d84e301ae03ae9eb8fc881af4314861407380022cf458c84e31ede01cc23d8b272506063c7c2404d809a1c4427180d7249a1f5c7b793e081af138c03d8001164e035c55a817d009a2d4438987150e1e2c642f98acd1bb22b8c07584012416339c62740eb8672034c01e85b50036000427180b10b02041c7b2890111f607d46898cf30462365423e8647030203aa200cdd901ae05f402687130be61c5400085b5074a0c243eb836f05be4f8467386ed08e218942c643a583de1b2c45b40d782fa17a42e885e30bce0304000804d0e2a2b343878b4b24d2376457183a51612035c06283ed9402163206bc00116a22c6459e818f164e16d430a80d721b24aac4cd8de9119627bc57b43a5818a138c9ad835d06121b2498b436585ba337206bc3db01ad0606000833901a6041c7b288fb03f233cc6ca8bc30bfa236c003417d80020d94026871316321c5456683a5156a00f47f3870f0036138c6ec8c7915c62c9c19c80d3077602c406381071eca240447d81f103f207d46898b8719e608c45cc8d9508fa3a640be8647031e11ec00391751ede026446d806703de4d742fe818116650eee3be85890b160dbc29084710d964d521d2c31117d10d96388804c80ef49bc0db92a4809b030403b84e3005e091c3a594e9008e0c3c1b285b50bc217a43eb8ce31e0a37649f0805b21ca11c423d94b90da62a0c178915f074a03dc3cd804d055a1d221d2c85929d200bc05d801b09c620c44588f4f050a15c416889e113c633dc6e285970f6a4e04590436580ee1fcc188c7d727c20bcc5b4430f9b9e173c63c42d5916243ac9b942d181ee49cc41a42cb88da2c92147caab15fe360c58741afaa5e2cec589928d155e2c0c563803d190d053ea79831313ea2a9c5568aa103e207e487682c30de20e7c3ba863907fd05260318f3c819b17ac300407780ee0306271807a80ef00045a882470e9601dc3eb80011612138c16f93e115ee3dbc238849d08f652e43698b2705e20be43be858d0b6a18547d0818f25ca165c4e38c9c80ef091c3a5800116a22874271841904ea1f5c16f93e105ba3a147958af71ede11c458c8047164e11eca5c86d315060bc417c877d0b1a16d430a80cd0a4a2cf40c780770c8a165c07d81af029203044be8cf7022a21644e9899319e2205434d8f9502d60e940a7424794021b3a066cfa10c7652e42c280cc81af0ccc0008b19164e2cf40c78ddf19fe14ac4f08db519ee035a0bbd1b708f21b4c17f858c82b30314882858d08f246da075c60b1665035e82580d680f70f2423a84c480ef0a047dc401b90b6006a012c68900124b1c429401b8df2006c08680eb00360b7437c800109c62b340128b190e161c145a58b4512de523403480c700ee0b3c7d0858d08e23dc410982151e0e53d43c9856f29b22d7c8eb82d71a7e1b34184830702b201ea03bc96f291a01a406382dd00ee11c43aa8fbb03ce))) (q (q (ReplayFast.packedGroup 6 0x12c42c391af0c2a462ca9387f483572b045658ac70aca2a8456785cf0faa22c455f8bef035612c4910800c882f026411c817f15962b0441880ed00ea173c01a90a921ea45d4a978417157e019c1ed8e8b09ce10ec56487e71d2e116c608417f847203b404c80750b9e05fca9c84c521ea54bc55384e70c822ac2273c5cf0ff5131641885cf091a2ac4068cc3701a225aa246d539106200d400d87771b7a2e7c4f18b7d05a2016c404952482ff20c4076809900ea173c01a87d502fe105c24688b112d62fbc2588d810b0e162c17e86d50a4a1914404860701bd12c62e793990d9642740a48fdd1cea4b3ca03448d8b9e42a435780990b9e00d4854917500ce3a2c03a80ed106205fc20b8339047210ec3f3845b213a505a22dc8310192132c32394428877173c88b44178b9e1f5461b8c390efa22c40639175235e0c4695d909c82ff0ce44188239013201d42e785910036467c1af8c8b186e30ec3be80b1062200f40bf8417167e3b1c5a38e410b8a07f48658de51ec905fe01e80350b9e1df40588c3b186e0ce4076809900ea1f542718b3b168617140fe8f65019216b484e85af0a9a05fc03f880727461ea436a4417806a064c19c803506e20f8c20b87771f62201470c85c5297619344198c992625105e1f1803d0672006c63e8b7d251607f40fc89e11f1617146da8e511ad608c41e3d00312be12da188c339013200d458b8f7903fa1ddc4038c7d048b0f8c02d4239806a1f54a44417f82fe06962a68ff682ff128c669941d0b0e16b442186070d1903b660a80750171026603a8099295202e204cd0e300ea333ca9785cf006a1f542bd87232a0e02ec51280f706e605fc063926308ca11c484e81491cea069406480f10c2a4b3c294809903b203b455d8ac7157e549c12289e119f903b6a97821f01da2b5c5898b1115fa05e458a421f954e2abc5518ab102f22ab2076d52f003600f40768add251645aa076c03d2a5e006c12285c51326358c076890111f6312c6898b87045a405c10f845b078e08e44fd40edaa5e090c2d48f7b22d501d62e780350faa45cc023807506221ff407643119bd63ed41ac843a81db01d40768310854717147de89631a26300c4ca88331e6d03b61a98c3b0b9e138c0c3877d018e03bc0dc814d08f2161c29286d503ce0bfc0768f6f093247fc0048ded05464de2188c07510b6173c01a8c5d0ffe22c203ac5cf0af61ad48458a77062239d48998c0b1c2a11e474586bd0cde00241a6807900ea4022188c3111f4110261a681ef212e0c02188c761069a00c20c9c80700b5061e2d68bc9189a16bc0c98d38818341ec298407b8bc2228c62e404d90be194467d944729fd00d62048187006a030403d804d1bb22a8c5728adf15ae105c2bd8d8515ba2b5411a85c503460c44013950715b6173c8558ad8862315ec6c2823515ba1c8c07b847d06222b6223eccfb21560f3c78e875915b5105e01a8dd9009a10240c3804500f60304572949f15762b5c56f8aa309c62b8423e80f710ba105c56c85bf103a363452f8add0c8e4e2c56d4417806a01346ec8adf15c201ec2048aa301822b940c38ad7008a527c55d847d09c6173c20b447d804e06dc56d8add23ee1864236cad91db6173c96f8ad488af10043d081cc85cb0b9c1724451817e03b48a34187a74201ea0bec079146e386a0a4d299213900d601a830b0812030403d804d27420114a59807b030e03040a48077006a0c2c204804d008a527c5508ac92a5e2afc5608acb02fa2b0c4f894f913260f6c07b8027036e2b147c38ac682fb00d40c3804d061601ec2048045293e2b2c5608149157e2a84060807709c6173c0be8ac7036e105a0bec4e30aca068c2e281ab0eae05f434f86151ad22b120d5c99b119630040d5442f9cea44cc05893b72139052603d835f233e061c01a830b0812030402684e3195e0114a4f8acf158e05245658ac115922b0c40e80f7111e10ba0c3c07b1b0a00d420480c100f601340c384418e4615eca74804501ba2a845678ac9157e2b0c5638ac110f229cc0d185bb01ee42ac0138ac4830f01ec3918310806b0c2c204807b009a08840c380351b0a1c8ca748c510623173c1888c3a806b061c20480c100f6013400d84e3006a2adc5858b47067207f42208b2901a644a418b8b1b127617945cf8dbd25be3b1a220c30b0293173c6228416806b061c110830b081201ec02684e3006a06c43478c5119c6173ca0193170622031c184403580f6013427181490069105e0d8873f0fae39dc9888d4b0a9e16ba0a4c5cf03623c14a018e2d029100d620b8221081201ec02684e308822d0c5588b23006a467c58a8b3919c603ac59792250c32381c2984441882e01ec026801b09c610bc453888f01ee06c439f87751e26338c123878701be3d3a217cc8b06be06c467193170612160c36a44178812030403d804d10b201dc217841710ea217407b81b7188a2ce45578b2109ea44a4589442f80f6030403b88590812013400d8ab7168e07f464585b50b9e17949ca8d291651105e03b88592a722d0c27a8c8b233e2c5c2e79129204507160e2801c88270c2c0fe9113156229cc591425991162ec49f2854323e9061e03d804d030e06c43918246830f01ec20c80c100ee10241858f01009a006c27181b10e7e1a3c3a3877504b22adc5a38b4d163607f46de803d030d) (ReplayFast.packedGroup 6 0x1ffc5a98b510faa2d2c96080732186019403191cd23762cf47a68b090a120f5c4ef89e713a6232c0ab89ef0e962b8c65c819d163215946ef4073806a000403a87ff0ff24b045a58171018a201459987d501b62c24882815906ba46dc30a852317d2472c31b923d0b6a179c59e8b27031e2c6439a8073033e36ea06dc035000201d43ff87f925822d2c0b88acd01f62014599880715ee2d4c5a88a1d07ae0e8c161817f167a193428489e113be279c67b89d311d62414465815706ee40644f7842301da14143a78127083a2b8c19888f7033a2fa406d8b270b6a281a0bfc00100ea00d44038af70ff22d441d187ff16a60f5c06287d509c6178c9a291cd074a2fa43e183072a1e0cc413e8ae308461d0c4a587751c4505de482897c806f01d401a87d512de1c3c12491b7291a441403480c7252e2cac01b4167800201d45668ae3156a00d43ea8b1922522d144b7870f006e0af494b41578832391c7a68c9c81db01d420c80351c8e000459e87d5033610a42138331073a434203ad3a1006a01d407640ff86d2243204cc88b2651024e5568649155d008e0118cec80f72b5c5548b0f162650ac57e407580f61c4401a809900f602ec1a6883100ea1f547b38ccd21d6178442d88b11e8a024c85c805702ed024e609803501fe02ec1a687d509c64bb4261858300f2118c62c849b042a2b4c8ff800923a6060c224407b806a1fe404c807b21d633342f08f67069a20c403a80350faa44f40499489146e451c4588e1b01463d140a68303217214940bb409381320d3403d801b00ea33342da85e121d6216489e8f67106200d43ea84e329be05041b98065018e451c18190970192024c0b3805b02fe06140ab8b0f16260a4457e4185968e2ce45588ac925362c120bfc6470c1e3d3a0abcccd0bc23d9c0ab8aab16422bfc594929b1585055e8758859199a16d42cd94ff19ee07c44f091571bd901ee3918035100a01ec418885b24e6026403a80350faa006c0ef94892a761d9c0ab85371f6654f400f817f162e1ddc58a417f83be20c4939817f0b8a0a8c70c8565009a2c920bfcaab2a7220745584157906201d403d885b24e6006c0ef953b1e9e0b444f089e51b62384c0e0953d0c32055c5918b151f1616dc7f5415793c236c404c834d00ea00d400d86df03e237b45e48c5905ca0f3c0518289073a0e0c027805a80f700d43ea81df291200d42f090a9013201ec845834d106201d43ea84e30efa45d4033840903de46bc6b9913b08e2148c13e80790e863cd49888d430a8a10047869266829f225c1a681571136061411e8c6281ff0d5c38f8ba8813300d43fc80ff013200d42f487d5161a02e207fc099006a1f5400580b8813300d440280350ff201d40a780ff02fe2c842f0857b013242a487a8b2503761ddc0d5d0c30e222c8a07fc17f00ea053c59085e1161e2b6455580350faa006c4f089e7124a36d472888cb10b652242bd8099215243d4561952f164a45d457f803d058635ac13483db1c4210a485e919118d6007407f81f9122e08c425a414f806a1fe41228239035601d401a814f01a6178487a90a910621f54a44857b218654bc38884cb0f8a53c20a7c1ab02fe053a122c8050069053e0a78b3e847306ac0bf80350faa2abc2f090a921ea52242bd9175154e2a84a979539100a0f6c03a801b155a1e3c6dc8ab103e21c445ce8f70835705fc03a803515ae2b743fc85e1154600d43ea8ae5291215ec85490f515762b848ba80772a5e09a42588ad513f600d400d8777082e20140dd417f906200d40d5817f15462b5c2dd885b15ca217c11c8ae11b0a02ec56a8adf034611f211cc7d529122aec328881d15be1c4440390c300b63f6494d8ad482ff00d43fc817f03561a4c0a78b1a82ff06ac3288693006a16dc42d8099029e2adc6ca8cf713c205fa0d5c075006a06ac3fc8b28835701d45878ad915561a4c01a87d5101606ac57f94891e060f6c5618239164602ec592900f234508e657f81790515053e03a81ab006a026411c837d0faa1944a44814f2a5e02ec0c98c510882104c5ae8984829f00d43ea801b291254bc1228aa1154e54e424683db19fe2ac44f089e7100e20143888db51196053c02d42458b6e19446ca8cf713c24eea11ccaaf164220044028b2c835700d403a80990faa138c1af8d85291206ac5578b1316422b1c06985bf067244a459c8711227a0a14872939f08f62cb463b8809048906ae01a87d5291201d40d58aab161e2c9456185c50aca08e44c988330517201458f4239807a006c7288fbd0462007e22c8503107e007a0d5c0350faa52241af84e30ca205fc4f08cf703261c4461a82850b6a0a2a0c9c29706f616dc554417f9a1a064a04cc831013249cc6c28a24813321642f090f50fda1c8c03b4075806a1fe404c85cf00ea2164645807680eb00d403a80ed8ffe03da03ac23901da026403a85cf02fe2a8c5728ad7157600f40d590a921ea45d4a978269087612c63578ade88772b5457089fb006a006c3bb8417100e3a7220bc2c313c2278c4f389251b6237144658e2120b2362c844801d0a0a136a0d5cae1154620c42e7801b15ba15942e280d115be1ddc865847b0b5e16ac32381910fea3f7430a8e7481a3173c068417f906208e4076809900ea173c01a817f082e03445638acb15822a8441885cf0faa2b240d5835f1876)) (q (ReplayFast.packedGroup 6 0xcfc59a80d515b61aac58f8c3b02124f84178881882130414562814b1b6a3a04084414b820a2b1419f804b166a253c50a81099c52016a06acb2f158a20c43ed834d199a0b7461d913d228e16d47378b1f1e9e032401e84850212341447d404b9d4e00a442c841901aa241c44c8b2d02962c7c65289e711961f6c0258ac523462ab4a248390829703b40ef8da881db0f24813402981da052c07b802902ce2cbc0cf90450301067e0b38b2f033e2ab4014814b01da2cd40dd8b310e461fbc1b18ac5038a2c7c35591291cf22c420e2c1bb16621c8c5f741bb829603dc0768b01166a21840b38b2f0052067c556833507b61ddc41b89e11b6a2e5c8228ac482cf067c5568029029603dc0768b0112d62f8c58f8a7302cd067e699936d00520c2c05c41818db22c0456283330fb6012c43580cb01aa016a014c181166a00a4597819b8e2218a2014c14b01ee2b6ca488ac50fb6060459a804b09ea2c440768b0110d61ddc014805b26022f6c5964029830200a459a418195b6324456d9329029613d41a68c5d22be54f40b3c5e11659052e0db80ed0ffe05440d881671ce602240a59335109a064462640898ffe3074680808882cf05440d887ff15b6059c07387a30d0a06020a8c7ff0e2205443d64167963e06dc59680ed1602227459a88790ffe2cbc0b38d01109e214c59887a1004a101c02d83a328563d6c556936d1589059e0d88b2f163e06dc59680ed1602227459a88790c8e052c3ba878b166213d458885b70dfa12142b28e2f170a0b0c160898f12c63e54799414b8ffe2144105873e81db3bac562814b036e2cb427a8b1101da2cbc38281670ffe06c46228b1f0b6e12140bf8adb03fa066c8de873f0a921a220cdc6470eea39a20bfcc450ffe43840db83f91e59059ea9a814a82b31c446194151a05a3b2a0a5c4f502962cc439187ef06d62ab420c8c6701da2cbc7758ac5162244a45f78b1e829703b45978eeb158a13d45888f59155a0d7c645919f187216d45968b1f1e9e121478a8d0512c503b63888c3081970f8ca5d40758aca01d2044ca8f109e115c4294075a55e402a039c2df02a1013e041807f0d1100de3ff87ad1d960fcca0980358a921534287401b8eee2f62001c70f0a290006000801b006a01d450e87f90ffe201c4028b5116a62bdc5998003156a00dc5848e8907ae0e8c0398e51009e3f9c044902f13be274c475837706ea048c2fd8c9d0e9614141378bcd02da114c3a88b19159a24640e288c68113201459987ff16a6191c29a865b0c9a007c5938b3d01da2dec2e58461163216ac44f8acc809f000403a8035100e2bdc3ff8b53006e2c241eb87f91d12201459987d509c62d140448ae3009e14245b9902f14162cf43bb8647164e172c5a58a7701da42a48ba85ab0eaa371c92c81ef282e09f412d8cd309321b12027c00100ea00d44038af70ff22d4401b8b0907461ffc5a983d7100a2ccc27189df009e23ac3ba877706ea2d2c1279062811302240008075006a201c57b87f916a200dc58483a30ffe2d4c1eb8e8900062ad44028b33143a0cd46b38e7f267a35ac59382010192032c076902f13be279c02788eb119614dc1bb837508460ebc264812304d6139420e40ed8c8e19342d685cb167901ce0008075006a201c57b87f916a200dc58483a30ffe2d4c1eb8e89100a2ccc4a180728113000403a8035100e2bdc3fc8b51006e2c241d187ff16a60f5c7448805166624dc6da88eb00e727841bb85fd205d00de000807500062ad401a88051666201c57b87ff16a61fe45a887d50036138c1018acd00e600dc5a280ed15c60f8c0fe80db126e24ec6da88eb120a2e7c4f08dbd0dc21dd43bb847b16961d546e381670e862c9c12785cb0b560dd43238811101a0222076c03700e600d43ea80750406138c1a38f451fb6053423c8637029500de03980350faa080c2719251006e03b41a38f4521863f6c0a6806708f218dc8ba86d50b1a429417f81578d6e1ae4a1f40ed806a000403a87ff0ff201cc92880372582000c7f387d50406201440386ed0b9642a48ba90c31fb6019c0f79417077e0eec74582c70b0a0bbc71d8ff680e7000403a80350faa1fe41018acd00062ad44028b33100e2bdc3ff8b5316a22cf493f8f4d0c9a01cc57183e31e2e27844f28db519ee384c9128b270672036c18a8b4501922f4458c80371f4e2d2a06dc339172d01ce03a8001006a1ffc5a9880516662cf432687f924fe000c4038af70faa138c1a38f4521863f6c0a6806708f24eb436a81e7002e0c9c19583cf07ee3bcc41c81b924b21d0c455877523f250fc5a2839d009d005e1d987430dd2005a001c00100ea00d44028b330ffe2d4c3fc87d5003605c456680730eaa371c58c80db0e1e2d14001910502b20d741df8fa117d2148c59e927f0b6a17443268b2726ae53fc0e483cf03e241b2001c00100ea01cc01a87f901b61c3c5a2875502e22b34062880715ee1ffc5a987d509c62c2474483d701da178c9a291cd074a18dc5f48003060e0cc4571827d03fa1d0c3ba8c7c81db000403a8035100e2bdc3ff8b5316120f5c3fc8e8900e6036c3878b450eaa371c0b88acd100a2ccc59e93570a120674a2540db806a01d43fc80730eaa371c0b880c50ffe1f54861948d00ca47348dd88af044901ce0008075006a1fe40b88acd018a2014599880715ee) (ReplayFast.packedGroup 6 0x36d43ff801d0c921974508828504160704390877510ae0f3c00283a3074e0ea4007805b083a34dc88984ff0632522c0494005811204c47a7888b04920e4c0a8820100521ffc32381c10eea215c1e78289050a06c439f84e3003a196432e820b0ef612d448787210c9228440e4828b000a014c11c894d0d8608a211cc9050c06048c036400585160b0c20e82390e9a0012145c2c300a21d3c0028238851304c47a787ff02a2191c14281b103821dd43a0824f10ae0f3c014801d0cb21974044888b0492082c3bd84b5121e1c843248a110726080416181c90bf2187430f841d074e08e44a688eb06f201b211cc423084e0cfc05941c1803a191c0988f4f02a20a140d880290c9236c4044888b04721a3c0e042858ffe1c443cd8ebd099a30fc7138ee71c7a1cfc5198749234e3bcc74382168473092410086ff03863e24105422983be024a00ec28b011204c47a7888b04920544144879b153e3d443ba80291642192c327880b26fe36c4492839304020b0c0e48239074e003c20d8d3703fa07fc1ec8229003a242c264423985860a145178238851704c47a782890f461e840048089111609240a88f511092202c9bf8b211b6a08041c981c90f2a34dc345800f15560a147c64289811204c47a7888b04920e4c0a8820110164dfc3ff864710ae0f3c5908285234608e2142c9531c2609be9d081df0fe22c3a124c2cb167508f623b85e5205105460a8872b02960434a35423183621b42007c39d07460a2402d840318da003c6264151826201247a741318112202c01388b1017604c4044880b004e22c4398814b25c251aa098c13100b64b8469b8027072603dc1d18089101622c432382010176037c93c8e81126e23ac74f81210c8e2014a4693968263009c044880b116204c440486471afa1e3403393bd107902263238151011234047a7823100b61fb42f2823c846302243238d0101ee05441c9880b06e243ac69b82310eea1e244b2927913c236d43f68e810bd21102118c089046239f410042318112191c6808d3707260e8c07b8f4f02a207241189279145a0ad40d887ca84630dc44028bf1180e0ecc28a420b967207145914201958e071456140898c8e02241008f4f0ffe1eb2100c08904160802044c20b046209240e282cb041605440e4880b0c8e02246c490be84930e4c105805b074605440e486471676092407b87ff10a6213c3d687a308ae2ce469b8f5b1b122b1a124c20b106208c60538f4e84034f5c75882012909029e9eb80a684170544323820b10121fb46be89671cba15fca5c420b8c8e082c7a74201814e191c7a787ff109e4c5c3d08ce0838b194432480f7004e00a20a8c647040205447a78231038a1d2c38880df048b0e3c71441c5859603dc328871116461ddc16580f70ca21be41c981c9101610cc3958b0f038a2b0c4dd8f690473077c555423182a23d3c32387170e5e08f406f41518c8e34041c982010462009c01486490c8e0544395880b0112134a100c239040108f609888091afa259c3c6875b04ba4ef41c787430cca28a494a42398c8e1c441188f4f1c5206c41c742318c8e082e4018853109e101c3d080248403191c1008f4f0e22037a100c71116722c8401386470db24e840ef872b1626024c5639129011234da0e4c80b0c8e07241008c4f1a024daa100c1c910b230c40e4820110164dea100cd77039107ce8f783fb07fa002438b8d271a3e3ebca708431194507263ec818e838b07cc6b88ac083770d74529419f9c7a2a6c251418789323aaa0c0c85925ce391c6a6408b8fb6296c0458b5a82cf44cc1888e7482970db468140d58b9e44cc6c0864481970d7c6e0872b29420114892404b9eda380483b40299c5a00a40258b01114e2cb4452889b111e10cc59a80d50e2254f43f387e50efa031c0ef8aad01ee2cbc3958b111662216402d80cb15b605340c380670ebe11e407786d52266079c30a85170fea005c3238ded07ea4ac2065cac50672032a06ac02900962c0444d88a5111e229c2198b11165a2cd407b88591ebe2ab42e280d50fd2173c58f953d01fa44f48618e2d0782031c02d828915b64ce468e83e308f6372206ac04b16020d7c3f9404b80964e84588404b8956077c02280d500960d8c343949e809700a402580f711162cc406a8b2f036e2cb40ef8aad0b8a2b14159861502961f9460593e11d9d052e0ef8aad158a00f4014804b01ee222c59880d5165e1bf40db8b2d11062cd40828adb03fa4404084cde900b504164cf81d9058a388206ac04b01ee06dc59681df155a171425580450052222c598856508321c448788ac5007a0cfc3028be51202212442085a9061e0324626933880c31dd4030404b83be0414562804b166a00a442c8a0d155a0cfc06a88a316620b0c0848b2f0dfe1ddc0b38efd106e20d40a58c4b124a25444da9089297a1ee481b874d083a14ba0a5caad020a2b14014841901aa04249d08b11007a228c5988b2f0eee21640b38837079e0cfc0a586ff28d2366a0b3c02910b210640258105158a2ab419f80d511462cc4084814b165e1ddc37f82c3166a28344f089e313ce24946d88dc511964164a5e903721121d34234891d0052228c598801d069a38846568b1082972b6c95e94ba8213275406ac04b1062106401488b101762ab459784190052012c41888b10e462cb40d18105158a))))) (q (q (q (ReplayFast.packedGroup 6 0x52c0bf939b02fe052c2f08711199a05fc0a5857b169a027459493a116362adc2df80a316161c440e08acf0c0a278c03b806d29b646340e4d3d70639070604e8b2927422c6c55b85bf02fe052c2f08c35014615ec03b871100da2d540f0835715ca536c0698bd727ae2cd20bfc06d01460704a6d93a1013a2d1c9ca814b163605fc5aa41c1a74202745a393950296028c0368b55163638ac978817f8af62d3403b8e9682ab33dc654414b81460274036815526e638ac9d0809d02fe2d1c9ca806d014605549b98b2916362cfc2db936b02962d549788dc9019204341a682dd227a451a0bfc17f01460554a99806d013a4dcc59493a116362cfc2db936b24f62c2c5aa86b300b640bc4f28e130d3e02ec720417f80da00a405181552a6602749b98ab716524e8458d8b3f0b6e052c5858b55021a0b541a682dd227a02ec5679147067e00f40648a1e82ab052c0aa8f6715c9055603680a316162d541ed806d01464dac0a58b3f013a2ca49d08b1b16aa342c45880bb19f62d1a051c09d274201b40518b47233e052c0a88fe91d6622945728acf0fde0dac7bf40a38e22514c3888bd5013a2ca49d08b1b167e16dc57d8acf02aa2b94388806d014600a45aa8b4d24e61c2c7af8ab7244a034c4c0939f1a261dd48b6922c82ab1c4403680a3005202745948b5506a62fcc7f487f310b2229c2da815520aa329c106877526860cb20aac7110fe600a42f48b4d27422c6c567870b167e1c443f985b51c8201b45aa809d16522adc01e8c4302aa11947e584bd0faa258c6018cf31416286c50341559d6222342c640a38146052c0aa8e2b08850556051814b01fa2b940aa8b470146052c7af8ab7167e0274594806d16aa2b3c19c835f216a44f497983811a390556051814b1ebe02749d0806d02a23fa47598f9a82a32ed45a6414b813a4e8403687230e22550c5a640a3a7ee514a04ec0a301760272072c7891c1102760a58acf01461c8c60d8b3f00da2d545a3809d0bba516c7bb833106b22c2c5728179166a1d549c489b901ca11ac004409d81461c8c04e88a517dd02760518723013a028c3918cd48297028c39194a91d6602741ab8c3a813b173c04e40a3814643dc5a693a11636173c0518eff159e1c2c023806d16aa2cfc9398e4102a22d1c0a593f5156e055489986150fea4e74323800e82ab11943638155054600a20a5c14b0145054603680d082970d7c61d40f19b02500a051c5cf169a4e8458d806d16aa2c2c03b80a3167e22c43f6896b0e563b1c567930109122be44d98c031e6e201ca6093d702aa1c62051c0770b9e4e840368b550d6a028c388872b01e2059ca82863b100e500a078c0a30e561c440788dd90faa04c62e790a9069a45d42288471235d03c658586b5156e028c3958acf067e2d341618711168e01dc2e7806d16aa0b9c85481e722ea35cc0338409073a4bc48a49350814730ec1a680a300ee4e8435a8c3b0662173c0368ae529b6052c5dc80c901e202040c181310af226fc7d094b903ca161489b8f2b0f85052e5f786a50cde19cc0b38009055a084424340a397de173c05186a51cea302c03c40a398760d345dc80c900ee30ec19885cf00da2b94a6d81312272028c05590d7059e1f0c18e413180da2d547638903106d02262ec8e5e80db01b404494e882530aa40e84109911e04160bf95348127072c10c40898e5201b63ff806d2286024c044806d1116041408481f3188253eca0084311ded0426044806d11162d1c3f794df06d63e6a082c093036e022403681050212107ca1b878b04b10426036888b1a1504160db8791296a013c12c4093836e2cfc58d8089165216dc013954500da222c37c87310e2e2b3c5a392fb272a53fc4c2896903e207f4474877515ca0174585834d179203240498d09156d024e01e85a8811301b43c587ff00da222c0db8bb11b5e214434282a50e465192036c1df00da2b3c0db8ab701262c2ca998089067e06dc59f8b1b0b8a2d343858e41004e00a45a382b323ee1854594842f22662404232933e812706dc59f8b1b156e01b45678b4d004e00a40448b4723ee311459440898e2201b40238acf163606dc59f8027186602ec5858b4d1c82077c55b803d0b8a041419f8bbf17ca2fbc420830e80db01240138c15165206dcaa28b3f16361cac0a58ab70b8a03fc97d8cf7132641140db8b3f004e00a442c888b1f0e2d32029c45f0d9d008e1708e42803b4f5c4028fc8801f1c4485a80de800b001432395351e9e20149eb83e5048a35b46e64005826200a4007861910164dfc00289b5129e0e4c0a8820101123d3c44582490586072432381df003a024c40893a1067e108c0e183cf2392362a00ec15104020e4c098880b001e4dfc0ef8093067e00a430c8a110cb2197430f861d000a253c0448f4f1116092416181c90e9e204c20884230ffe12d41e9806c801f00144c98393011204c47a7888b0492003c0e2826e801f0e4c0e4800513ae04c401489b51312253c0a8820101123d3c445824905862844590800f27420bec0e1800103be180c049833f211216fc00e8c9d0211007609880290cb21974002894f0726054410080891e9e222c12482c30392191c3a7880f08e61044211842b050a242425a829f04160f4c0948022801f1d349d082fb0ac21282002c08902623d3c445824902a2080401483930c8e) (q (ReplayFast.packedGroup 6 0x4f0408c8046816f00a45998341066e0d0c5628adb016e2ab20a5c0471b590526396946f037904ee3968e5e82172cd4075c0290fb22cca055c05708ee363a02bc71319721d543898cb90eba1c4c72f85e7008603ac2f2925108ee097c3698cb91d0a079c76790c3015622ac063858d00ae05840ad8303015e1bc419092371036113c1b740eba4a211dc3898cb91fbe0a0429f851e81571cdc3eb4075a27a01e4015c02b1f45019603285cb046501668cb92f4806b1ffc3eb88570e820e2c3a0873f26be07541c28471015616ca012c0eb15ce016457280250546217c8cf8adc804b077c03a802527422b5c551803515b216fc56f848515761c1401e810b15c21c8c2bd8bd515ba34dc56a952f034634144c788fb12c61a6c09d8d61202d042e0ef802500b203ac9d08ad7154600d456c85bf15ce2b9456f8a5f103a00a456e80eda7ee072201ac02501d62b9c02c8ae515be01d455d81df01da1c8c57082bf0eee38b401a8ad52a5e3a748a78f1d0586452201ac025036203b402c8ae50e462b8415f81df01d64e840b3861515ae2b9c56f8aa306be467c0188add231600d2076c02503be4e840768149213a352c06481670b0a30ec19885cf0fda21641af810b0f860c32085cad50c2a077c03a80eb27422b5c5738aa31f42462c56e9303034617141218ffd0d3503b661d85cf021503ae07593a115ad03ae02c8ae5036e2b740138adb0c32009456f80751576077c551803d0e0a1714075872311162fbc56c8d37090a46244be8981120a344c2ff8941003e405a075c0751576009456f8ae5036e2b740138adb0c32077c5518ae123ee11b202cc02515be077c03a8abb1546202c44b81cb15c22b740768ad700b2009c56d91f715b20f240b340599016072c56e81df15462b5c2e2889715c22b9c434802515be01640b38ad91a6e363202cc80b03962b7444b8ae115ce21a40128adf03be2a8c30a862f006b4c0c3fa40258e2200942e78035222e2b7201ac0bb006a1a4c11e40358572009601281cb2492178457082bf21ea0aca012c1f70f5608f401a802507fa45ba01ac1f70f5600d4156823c806b07dc3d58035047a202c5738add15b2009403f80751576077c55189fb0e2210cc56b870b0aca0d7c861913d018e0f047ec8d1d042e3e8c16f821d1c4e03ac3ba814a806b00d457088970e2e08d4572403595ba21a45738025057e2b943fb82a310b25452012c0bb15c20a9442c82a3057e2b940e582bd15ba21a457387f7004a016401a8c9e857f217443a8ae7036e2b7215ec2a5054602ec5708ae50396328456e886915cd0a96152839b15ae0a9415680bb15c20a9415c8ad9233e34dc56e856503be2a8c2e2835f00ea2aec385803d13f61c4489e8c3321ca2b9c23d84bb12c6344c7288c030cc226544da89d11bfa16e214fcf49053d0ae61af8c36854b275415242b3899e2b5c570871103be2a8c56c85bf036e2b9c03a8abb15aa0acc56d884b0c0a278a159c1df00ea072c2f087f315762a8c01e880b036e2b54161952f28664f9c23282f319a224b48a78f1d12a2108a152c0bb047b2b7403a81df2a5e2b54570804315762a8c388823d15ae00f42e2856517ca1dd480e8c6e846b2b7442c823510be41945734075805e01d20fbc0bb15c101d603a8add0327178465e407595be064c03a83691d6607dc04e8ae115b22b5c15282ada33a2b92152c619103a0ab401440758d22077c55182a515b216ec3498d3715aa068c1518adf15ae0acc44b807515c10ace1528ad915be2b5c0ef804503262b9430c8029004e2b9c40e8ae10e625272152c1930c2a077c348816683273abc0ef8aa303262b540d182a30d2634dc56c85bb0d36264c67b869106f5064e1528ae50d26077c55183691d6607dc04e8ae11a6e2b6456b819310ea381c7d342ad804e2b9a0fbc36903ed0a960ef8aa3182a2b642dd86931a6e225c5708adf233a2b5415181a30d2201d456b42a395aa08d40e581b710c22b9a14fc4fb100a387c2c6891108ba4dd4004418b88f20e220c0c85925ce062c9b48181282a3a3413e86430f16413a054c70f1f761e440544297a38e5384004429187fa205a145caad15de0cf4a7983e31ad61d4a144c55f0d2e15b421240898f461a1200acb0503be2ac40a181b71672009c5978b470c3206dc59c8b47002a16d42e28b151ef2397a00ac1b71672068c5a180150d361a843ab80051c32022458a40159686264c4ca89251ca237140db8b3903621a3ca3a8b151592159400a428587f60ff41428009036610dc2b78cc915d90a161fd83fd001215bc3cb92f511221b047d0863b1992424a0f5c72508ee177c2ba826f09c207ac021426f8bbe09667d08c70848b272c70989c1180627da11cc3470ae615bc8ff8a42833f11e42388477004e06c43ff87d7033e29ba10ec54b16d5086e10d821d2a120ac42ae40338e3a3f342ec8497111600ca114d1d50d09084624f83250b6508361a68451146e333416e8e29030e47fc3468ded0b560e1400b41f396064dac817415d82ba06fa0f0cda70a3620ea083c3151ab2041a0e5c06d1132137421e806c827304e41ca40b3839602ca0e8c77f03f231f201cc03916f6370c38e94d48397122c48941c186d21c7c21c417f95d23dd20a5c5bb005213441ff8d4f13ca0afc15c8e130e71028e2b3805512f102762f28eac80db) (ReplayFast.packedGroup 6 0x6dc07b8e2d00b6072c1d183d70bc20b0c0988ccd0e224fdc0148a0b13ce232c211833f1552006c558413183be1644716805b03960e8c0db80f707ae0094a9790ed129e252c6da8c03213e282c38881c9005100c6716805b039603b41d181b701ee0f5c26785e103be04c40188ccd15862c94555871105860cfc59184230eee4d3a098c1df099e54bc0d58131164906ae0ef952f099e06ac0988ac283571784716805b036e03dc01290a903be54bc0e580ed074643b47ad8d15035503b626785e1036e03dc57e8b07157e03b401481df154e087c57f80312a5e04c210fce2d00b6196c00d85bf1f523694666802480631ad42f090a922ea019c7458030841f201401441d7aa720cfc56541318af6072c40581b701ee175435a90a922ea019c74580312186505c0128711213a059c22d87e70a4500c62ea90a922ea07bc53b834d05ba33346ec8c3527463684098803104b6075c35e820f0119036e18580db017254ba06dca2501ee0c2c05c8e2d1a2a0c2c0b3861501b62a8410f863106e5036e3d58e2d00b60f8c1498b0315fa2afc2e2870503fa036c01e8c7d127624f43c187811896384c116822f1ac61eea149c89700da0c2c716805b18022b1c1258b13222626b401e893b271a33a2138c0cf01e22b0c07f80cf061603c456187ff004e38b40d8872b04621b3c98b8ce10a9250320cfc14300d9033e0678647036e38b402d87ff2a6a3404078824916422bfc00288811eb6067c03640cf844206dc1858e2d00b61ffc06781a901e22c8457f8b2511023d6c85f819f873a220c6f140f18ffe173c0cf80f083531ffc0db888b0f160182067c7ff03fa0884716805b004e00a40db830b083246744479183188a01b45558b0f26fe2c841498339007a033c16287ab0f1646f44289459079e14a483f893b18962e7c117822d04e206a414e86de858b2c848118b251f4e09144c840cf8332033c1f08125062e36d447142c1807a417215fc37d16250af632682451ee50ace5509225158504b60028f21164102f605e812c85471a6434d85650d010a56292832e85171cfc5b884f11b0201a2144c5871b321494151426b8a4a145c3a1425d8b9e526a0dcc5171b31060e0c181b8848b2414104c61903d300042ff418b9dbe01a20b9c05b15ed044e07b8b528217219455f40eb8b1a0f0c23c86cd263502de2ae82df171e1d540b9873f00d637ea030c7550e82371c39f8a2924ad00a60308aef005202dc12e82b3021501860148b3304ba2c04030833706820d0c56d8ac502262ab2030c0eb166a00a459980b7165a01842e185c716222ab41e493ce80c307a40758b3504ba2c040148b33016e2cb443f806107ae20c4506818b0fc60f244e089cb139a09146018e1311962dcc817853d1e9e411c9218b11155a068c006842905120a5426441e981d62cd412e8b0100522ccc05b8b2d10fe01841eb86150516062c3f189c1139a300c465902f0d2a4124212418b88ea1be41048be7158901860148b3300c207a2095c5cd2071018615e8aef00c241c43b884ff07960e748bb8029166602dc596825d160221fc506818b155a171c1a1826b0256376456d426b80522ccc05b8b2d04ba2c0443f87e30df242e20c5c2bd15de01840c5907082570f444e189c1139a23ac5c388cb1aca0dd41bb8425084609ac04f812a80c345dc59b882316620afc9f08f1f155a018456281ed0dae2e0c40f42bfa2ee1f5a030c25d160200a45998343016e2cb42e3887f0e121f8c4e688cb1396384c4e48dc504ba2c0405b8b2d034600a459985c710fe28346398f8d079e1bd434f806113b50af601480b704ba0ace1dc8772855b1e2c71a42a591121e6c70842a38a2e1cfa145c0b7165a00a459985c30116411c58842818ac640ea12ec02916663c440f442279126089a11ec34705ba0c9a0fbc3370b8e033c6af87e283ab488c24d86f6821b49142d540b7816e043459b802916661f644aa8b3482e7315c84b40b783ee02dc580410d83ee2c040148b3310ce08f412e8173021a27220b9cb1100522ccc383828a821b312c0ea8adb05021b640fb8b0104ba0434161823d162200a4599870710ce1a4c4e089cd1806232c77e81731c56241a0b9c05f107214f42148173096a12dc487891f26990a0612e81f7160200a45998867047a2cbc3bb82a3139227046018835173e0a0441b42a3962200a4599870710ce0a2e3ec87e310de2cd2140c25d165e1ddc0868029166608f458881f716020f7c1ee86931b8a276c2ad83550bdd043611e8b1100522ccc12e870703aa2b6c0fb8b0110ce2b140868243259a0d2438a8aad018e2cbc2e48e2513da27244838b9f19624f0c58f825f8b9645d212ecb3100522ccc98381e88487178c1a58be883ab00a459987d9047a2c440148b3304861c1c0fb8b01066e219c3498b35212231fc5568e2513821d744a281d4848700a459981f716020cdc433823d16221a4c59880eb166a44b463f8aad03aa17244e087e30df2407c10481ed158908f60148b330fb2424471841e98fb22cd2035c26304ba01ac00484ed09ee07a211ac3ef1a7508ce454856f0ae600248db93bf07f60b34358420980522ccc3868703162202ac59741a782de069a0fbc02916661f641e28b3483ab2e1c60180291666442c14541bd868e0b748ff8449087e060c5694119836a178c1048df3236e))) (q (q (ReplayFast.packedGroup 6 0x4471681df005e006c2e78c3918ba0cc41b180f1016203dc5128f1d12e2029c0378028802300bc00d80111162026c60a80b081372164008802f003622c40ef804501ba0216036801b000a00bc07b8e2d00b6077c019818500624b8401480850a12042c57f8aa715fa1c142dd804c810b01b40198029005e03dc716805b003600140c28085013216d4729409993ce232c4f28e1313c233dc30c80e9231253f45548a2b15f900c607b8e2d1e3a54bc018408581ee38b4017801b06620d8c1a680b11e3a0014018d4ad0061004642c806d03be00bc019801b1c5a016c0138029111600441b1834d01e201eca1a90bf000a3e1c2db82e313250046017801b002202143f987ff004e38b40d886cb262e06e42c340858ffe00bc3f281b1048d004601780110fca08c2008c7ff004e077c017801b1c5a0c240ae80c7010a35cc18080f127c203d4008809908e20a2204cc847241d02163ff82f70fad015e0d0857c805f066c01740499c5a00e2017c0490066006c716805b00da02ac02b8b0f15fe001401c80bb10f20e8c5558b250b8a0a3c4cd88cb1f1a00bc56140578e22303c05d80571e563b3a037d52f00da00cc30c802500ee38b402d83a3000201bc6008aa113de293a037ce2d00b6253c4a68db5120a35947d285fe80af006c4588bee809302ec024802701ee006c5128e2d007200cc0e2859100b620146ec8f050fae009474d93e113c227946da8e131f22015c30a862f1b7622c41d582be80af13ec4029013053d012671680390b2200cc00d805b0052012401280bb005e1c4402b862900da01dca1a807b1f0e264c4cd8cf71196489415989ef154d012600d834d05ba02ec3eb8ecf0ff222c48af403981c60a1a019c01b1c5a016c581813101f60124563806f01322cec0198b21069a00949c78db5129e27bc036814300de0d34012801b01322cec716805b16060124563813101f600cc590938f1b6a253c4f7806d13c203dc5128f1716fa3d3c3ba87f91f6e41f43f48084806702640198859113a01da019ce2d00b601bc1a68025003601245638b0301322cec3ed8039022600cc59c8f5b0746067a019c7db0072044c037834d004a006c04c8b3b026203ec0248043158e2c0c716805b00662c4c0e1803d0b9e026c38881f11ea64404036409b8b9e1c44187896b10821bc201cc06f069a009400d8049158e2c0c04c8b3b02620cfc01c8b392516265a01cc06f069a009404d806d003638b404c813101f60124021805b0072070c0d781f10b9e31843fc8dcc813738b402d801b00922b1c581809916760b0c098833f1a2a451204cc049013202ec9d080b08133006c44b806d00de04c407d8e2d1642001404c89e1013646b4589834d0b7e54b204dc01b1c5a016c0f980f68133006c5908e2d00de04c407d8db5069a4e3a037c09901ee006c0378e2d00b62c0c1eb8a2502620124563833f1422026c59c815516763ec46bc82c30dfe278c4f38dc5119652f43dc842300be09dc28583a30c11055600d809b1672026407b806f164228945818e2d00b6225c391806d0fe600142da902f1c7e27840aa8b128137006c04d80bb1675026e8af87110132006c3d58629116101be61b801b00922b1c0988dc1162600f404c80f716060cfc716805b0136092c59d8fb1292a073c4f081d9124a088c4cf806e8137006c44b80b10bb24ad204cc099003630ec2c88049158e1c446e08b39019e0e1c01240998262006c5818049158e0cfc07d8e2d16420264a7d8a471676070c589803d013607c46cd8923170e0e1c9c740f38e2231647b8409b813253ec00d8b3b02622c840798dab013503ce06480d3004a0cb419581cd017e1e940ea409b80362c840988a47162616fc5818049158e0cfc07d8e2d0b3a26044c28c4b11d224fc7108e9128524e3a04cc01b16420124563813101f62c0c59c8caf1626092c01e85bf2252121401280991676026c0f88bc901e603240be859d061226040ec8c4b1c41026e19f8cbe81234b840144049982a04c407d804901220d8c04e804501b9024604883570d0d0246024801b164204c407d8e2d0cfe4e3c6da89e1012203dc5128d78812304c407d8e2d00362c849c7893d11ca00940cf812d0d222c4a024c0490036024405d912e8123006c59080f71c5a016c58183d7144a1c7c09880fb0ff20244509822b081e4e3c07a8db513c2282c5b9902f00521dd475d86470de21244103930d032a18340b081be81231fe4048889700362c8407b8a250e3e04c407d8b031c5a016c022809b03564e3c6da89e116e6064c3eb41ab8e3e0d5c8ee41939c5a1dd475d821d214502ce4a789e100be10a429e873b016504c600d810783be2aba00ac7ab11020052076c7772601036e1618e2d00b61f6c8d18a2f079e0f5c1ce83a31bda044c6b9806d01260ac472c40b1808e006c716805b112e01b439180b1160a311c59c85cf1876541c19880f719aa009468a8c0127ea2ac2058c7230b9e541c61d801b069a036c012401b8396202c00d857b00ed006e2bd801a806338b402d8025213e3dd47e393228037064c0188e2d00b606dc07b80ed07ae133c2f08131003654e458b81d7007a16fc0588025199a1c449fb9275183e00a2058d5390b7e06dc07b85e11c5a016c14c80d3210e02c4083413183be16442f091170396202c0db80f70e224fdc3b3401b83be) (ReplayFast.packedGroup 6 0x448cf804d1676186450c8e2d106249cc1af85cf0efa031c0538f9522561a6c6b18197096a1044134806908f244cc36a826b05fe04bc19182ab26f1033604d804900da012c03b80290022467c0268b3b013a20c493982bc809b026c00d806f00fa012c03b8029009200448cf809d106249cc03680a70eee20d44f082230c321fd2025c09b003601bc0248011233e02744189273009a01b4053803d0e0a38b402d8b2514122c843bb85650b8a012a04ec04d003612ac03782210db200443ed8113111e033c04e404d803601bc11086d9014e00443ed804d0226223c894809d820a0092026c011233e164404d801b00de088436c804900da001424280a70b7e00f40ef870506be38b441892731a0a258c25c8465009a02744f08d79262a0f3c0d882dd06521b540f3817c813b006c04d804900da033440e8011233e16440028485014e16fc04e404d8036029c2df806f007a12143828011233e164404d8221009201b400280cd103a34144b184b908ca0d7c716805b20d616348c58299009a0092066c6d90022467c04d8fb1167620c42c8801b00de1c1493880050ed901f600d806f0e0a1b6404d8011233e0d7c6198c3100fa30ec07b885900da001406680d11f621db2068c01b019a00448cf807d00da0d7c61d800518661b643f985b51862216407b806f0e0a026c716881d01a22784026931481a3006c06684850022467c03e806d06be30ec00287f30b6a30cc07b80a70136027667b8d6f013a2d02066c011233e01f4036835f1876001461987f30b6a30c442c80f700de006c053803d0e0a026c716805b164a282459087770aca012e41a804b13c2278c4f28e511b8a384c2ac90370b71029e024809b0036029c07b95390022467c0ef8aaf10d21ddc036881d155601dc15e8028819718644ef80b1920a07a2037c011233e0d7c00d84ab00de02c47f28c8b0fe6033406580c521e60974023823f236e06ea065c01101762a82058c06f014e03dc04d95390022467c00d80b1005239b4969806d103a2aba058c6d900de029c05880f7013654e4008919f0036032c42c8d8d0b6e041a065c0a701ee026ca9c8011233e006c7ac8c8b155e16d44348a5e814f006c04d95390022467c1af80270052223c8c192df009230e45578fe500da001443a86191f0501be07d86d90022467c1af801b0956029c065888f186609c461c80251586021c16e83f9046e3f6403740cb814e1b6404d8011233e006c07b80b1009201b493980cd01962b2c56380770fea186401440cb80220d7c05380cd019630e2066c011158602ee39580fc816300448cf835f016239b444d8c391e9d02c632380f70022467c1af8e2d00da00142e78c3b01be32f4a9340a781f600448cf801b1c5a016c2c885bf016203dc05383e3004a0b74066806d000a026c008919f24e603dc00d8d8d01762cea066c011233e053c03e40bb81ee026c008801b00da20741018aca8163006c2df8011233e1644024806d000a32a44be8027005224141048011233e03fc56340a7803616fc2c8809b0022467c0588b3b014e4d1c6c68029000a02e6736806c814f20c404d8011233e029a058c831013600448cf801b19f6029e42c8be0813b4b84012409b9b0a004204cc12d155d0216152806c80f721a43fa406f80220d4c19481831bf1006e9d0801a80934674008401b8022006c5878c4500362c3c2e7801101ee01245898ccf06be12a458b8c3b00da49cc0378b150eee003c41a89df120a01dc104802880ef173c008835f0efa031c4029402801f191c326800f005101be00d8b0f0022333c02485cf09520342024c01b161e43dc008401b8022006c9d0919f1625006e008801b06a632bc008919d003601bc024801106a61f44893804503810126037804900361a4c2c8807580220b741a98f451f5e1c44079814d1bb2267c85c821508f2474c015851900ea0bfc7b7849b037901be037801100360424036801100363fa458b887500de515c5608b15140a03dc3bb89e913c2277c4f18db1120a3714a3f9059050240dc04881c51c5a016c30c80cc80df004455c801b803651240b880b880374e84012806f1c5a016c0e280110fb62b0400d8aa901a60ce403b8029140e36944c28113127e223c5cc8317079e07f47658b1480ef0044716805b004e39b4319806d10be05fa037ce2d00b6071434980111d660da404e801b1552034c0378029004e39b4319927307c625fc41c406f80223acc1b4809d162e38b402d8a0719ee278403780f710d23432037c0ff002100c600d80311555006e2db801a806722047c640318b8a2c3a017c0270051006e2dd8aa880234e840084015a7c23ae42478733179d00460ef80111b52077c00a83630d0e0114017949e802b38b402d8011113a220c07b8859112e077c0178033003630f4012952f1e3a00c41be897104020924076820a8023006c0088a25035201da008c06f0022077c04281a9208a01b401980270052186400d8005005e38b402d801501323174012807b286a3e0c138401580662c1400a8b42813316d4019861901322bfc5878fe5164a3b6c56140998066186400d8005005e026458b8aa915fa2b0470782a320a2036a04cc0330c323e0c8558b07034654e2042c06f0022411401780f700da006c0028e2d00b6077c0198031010a06149708c5d257e00a42da809880df)) (q (ReplayFast.packedGroup 6 0xc2002c005030103fe002818e806f001401b4007800a001a07ec005202903ee0028fe681f3001446640f7800a4f2207ac005282503ce002936681e3001490440ed800a4e12074c0052581038e002927e81bf001435f40dd800a464a06dc00524d10356002928281a300147ff40cf800a3a22066c005213502ee0028a668173001452d40b5800a374a058c00506dd029e00288ac813b0014566409b800a2cf204cc005143902160028b0880fb00145714077800a2d2a03ac005115501be00288ae80db00145a8406b800a22d202ec0051631016e00285f280a70014593404f800a2ad2026c0050e69012e0028b44808300148d58ae3185e2c22013c78b0eaa010444880270096205c4ff867704664bba025c041050a009e02088910ffe1e2c3aa873f0096009c92b856f19c201349b08009080e4fea026c04111221e2c3aa804b24ae15bc3ff873f004e15cc27e885513fe1aa412b828a808301043ff804b04c61e2c3aa873f009a101c00484f729810136020804b0f161d543ff917d0e7e01ac6fd90970a2e02da020c04f0ffe1e2c0208893109d01063ff878b0eaa1cfc013804b00ba0c8c36a8ce100b61c9451487270df2014c027804d0082022c0149257174e21649c389c119e61f640c4405d8ffe1e2c3aa873f004e012c02d87251452014c0208727009a022c155954b25de0ab43ec8bbe80b71d5402d40538ffe1e2c3aa873f0096009c029872500b71b44412902480a71ffc3c587550e7e012c51482830ffe1e2c3aa873f1452013c020804b0e4e011c029881711260174977829121264a043e7832304ce10dc36a80f9023a160c08a40538e4e1e2c3ff87550e7e010402d8a29009a012c92b88850fb22774a87954b0645013e02087ff0f161d5439f804b004e15240278ce1243501063ff878b0eaa1cfc025802701ce22140298041022d014e3c587ff0096014c42b83bd0ffe1e2c029885726c21d5402583230da23f04392803480a71d543c580e7110a21643ff8227009a1cfc02580270d0a1a0c13182a70552338470494dd000a299c51487cd0df21c9c9c389c1170e1f645a38dd928a9013600287ff0f161d5439f804b004e2cf40268ab500a6089c0738181161222140d18b511e9a01b403787cd0e4a1c3c3938a67159a01d432386850d36098c4c98af71bb250c203ac7ff0f16014c3aa80e70e7e01b403787cd0e4a1c3c01a406f8ffe089c02582a104f233ac16b406d804e144c29f87c700e9014e3ff878b0eaa1cfc013806d0a2614fc51484fd0e4a014a036c7ff0f161d5439f806f1b8e01b2026c147009901063928027044e0104289853f00eb014c27e40418bb61f34150827905ae010426f84e109263382026c7ff0f161d5439f8a2900de0134036c00516322cf42718b27031e016c5a2900b02ee01b2037c04b0eaa1e2c4428bdd24ad01b600280270052063c5a88f4d0bfd016e5af870f0439013600287ff0f161d5439f8a290096093c0b2822701ce2b8c584888516a201343428263054e0aa457b87cd1c120f441d183750e4e250ca188acc809b1ffc3c587550e7e215c026936102e6101c8be800909ee151c9f185b2809b1ffc3c58857044e009c1b890db27f61d54216404b8eaa4322024c2eb027100e63a0806b0e7d00c605a80ae804b47a4925401d8f2237ba00dd23d0a421efc5fa91b5212e41d2008c005115a0782007c005164e426c6ca40058fb60044007800502b2044a002c049004a00448ce806d1c5a003c01c804b000a026c8cf801b00b620c41f192731072278467b809900620124012809b002246748cf883124e60014716805b07c620e44f28e1313c233dc036801d0052006c30c92251b7654e2018c049004a026c008919d233e20c493980051c5a016c1f1883913ca384c036801d0052003c01c804b003612ac5908b2500623982024c011001e38b401c804b233e006c25582dd223201d200fc0b112f9007671688050fae4f8427d801c801f003c0268028801f003c0258b230022467c59c801b0b6e026c5a18565000a12ac0ef80bb00922ac4a2b8ac900da00f478d86190a62264c4c88e51120a3ef44a0801f0bfd0136007804b1646026c008919f167238b402d80271cda4b4c319913f156202ec56492e1004a034c19c817e809701dc007809b00962d0c008919f1672173c254806d25be03dc1af8c3910b2001400d84ab1c5a00a430c806f009a48f406a8ab1052a3e9c4c78c03262602ec36a81e7041901be02580110b9e12a48cf801b0956019c031840d22b205340b3404d80220d7c2918e75018e42da025c2b900210016008835f1c5a191c02580050b9e30ec85992df01ee193401480df100a4932002c647001e00448cf800504160214026404b8022467c007804b16710136008919f000a02e47a7404b8022467c1af8c3700920014036400f813600448cf835f003612ac716805b0db201bc110807d009201b404e883124e6012c3238005001e42cc2e78b3b1f62088c1c2877d13c2031c7d68837004a0f3c0a68ded00ce11e43af919b002d012e053809b0022467c00d804d1676171404d86d91c5a02740248011233e20c4939835f0096173c3be80c7019a1dd4067898f180620e498a83cf029a37b40338479076609ac89940cf8136006c03782210db201f406681b1013a1e043c18775009201b402580770052) (ReplayFast.packedGroup 6 0x72a164d3e100f24a5a125c35d0ba22fa2052c5cb037a16240e18a77014a092a15ac1d52141024e049950e811301ac04441db856a35d20bdc8950ce2172c0f985ab215a00240ed916881f30f9c07c414b82f63f540a542c78aae0f1a02ad06912b2257425a853b00a90b1676b89ea857f06dc7b741c98392041400441998cc60f9c41c416f82de193c0cc82be806b00bc147828b052a1dd476b87210076168420e89570c2e4fcc01a42bf89ae1854823828480b30164816884e857b1a148f7429d8536282c14141e18d3a00f40fd829d0dc506fe2e5858708f2302c86b81bf0cde334c0f087550f1a1d0c130930484131e2410441c5835e37fa0c5c1d100d1045e40381430315041610781c481f3197c41c40899516045c927808901f103ae0758104847f03ac11f403181d600c20c9c0eb032507a607581e8857703ac97c413981d604e2008c0eb00210546075815082ff03ac0bf42b981d6209a159c0eb1d8d063e075818e856303ac72042af81d654ca156c0eb26e5042e075810a81f303ac07c410181d60402155c0eb13b90aa60759454854f03aca00418381d6060a078c0eb01e10a960758f38854703ac93d40e981d603a2071c0eb01c50a8607592fa853f03ac979429b81d64bc206dc0eb01b5033e07580ce853303ac86a429581d62882053c0eb014d01d6075807480df03ac037429381d62b92036c0eb00d901ae075806a852303ac55b428f81d62d32145c0eb168d0a260758b3e850f03ac5aa428581d62c6a141c0eb16510a0607583cc84f303ac567427381d62be2138c0eb004e43bc078422388424c2c0f886851da507260d781c884131d0460387cb05420b5a09fc2cd001104de09b8cc9027d081e1ae839683af11c409a41b9a3fe088a049c2090126375a0a9d1ff02a504f60dc820703ae04f40044109853604220b7c64f02de1a6a137cf2b0fad099616e83491fe106860d083a1084908a60e78526839304f40e481d68417070c2d540a38416028a0e6c13503ad028e05187b88093099402441558a8e078205fc1550452073405f8857093a485c2d9426b8c36440a09fc13f027a1e32134c07d0226013c0b994ed00a5099e24086590b2d09760f0874881d70f243fc80eb018e2e0c98d882d08f2249a12dc1cf00f108361068b610109069610982e4810302040d242498b9a04ea118c1ed1166080a0ffc3031aa64f8201cc03916fd077e0d783ad0462393411a8009027a37ea09fc137031a3c9409f418d841e06dc39f4127846206c479e802903be063412440c18c320302091c6fd024a048c093841d08a61c840ff859308fe1b7212ac5d704a908c63ce823084ab023447c424b841e075a124c00904c253aa11fc06d00ba01dc04d80db01fe03542b282378c32091416440ad8f4e02b2118c1bb0e7d07160dd81c503bd030e8ba80c3059d08be37f86fb013908ae0de8e30844f01e4854848704a645d2111d11d294e0ca20e0c6f7064a361c8068fce837f48a40a785cb21ae29dc60585ab1c2a128c2b786bc812b1c3c3c98def16be355404a92ad0936473a0adc1bf038201a2018d23d08e24f842e8923d22b214840f492cf02b6079c018421d86060c1c0f680b082ab073410e40d782da1c3c7dd815f0f221b3c0f39237042e2d7c06b94d70f9a12fc7c940efa1ca530c07781548397072c22841058f2604148f4422183fa29aa10fc5cd08ee410c8cd8d810792130403381e88397458c23781cf181603b44b784630b4e451a0dcc1cb03720022108c1df25ee00a2045c08b048603f206bc7a516be15342a091ef01ad07360e687a50452084206bc16d0e1e523406b421d845242bc42b8e1716b200220c9c193156d016602c885283d715240f0414f83d6053c10accc91b8d07ae0f5826f0ed620ba02bc5df027500fe2b285c310fa276c3da87b90576087424182150c9e12dc467821f00ae068c826803e843f1a84288861b0be108762b2887d0f720aec13989db0b8612ec259904d20a6135c350864f0c96186c00c42158aca1a7c7cb8056841b19ec03e83330139082e3db850b0f7108266eb82af0719081e0dd81de833f084c0cf40158b9a0052100c85f0579023e44a808e807304c401c4177815a05da0f9c66f136107a62fa864483c317d427e41458bea0512014c6110051077e305802883af1834014413f827e00a209ac13500510756316802883a318c40144137826e00a209ec13d0051073e2778028839719f401441c98cda00a20e2c6690051070e3338028838318ac01441bf8c4e00a20dec625005106ee27c8028837319e401441b789f600a20d8c4f3005106be40480288027004c24e90e4816f201c05b41ab87d207420d4c58503c1067e24e8828833721a498041979fae12920cac0831d05040607893dc802b040400a4179866605e2047c2dd011d064e1a8806c831f095403641898d461a9a0c2c45d221d03e63ff80f8830703c49a84039900e00e20c0c5df082903ae1e480ea82ff131c036402d90f600b20bec0bf1e0d05de3a2921282cf21b432b4165811a4ada08cc35d023105763ff90d282b30b7c1a74155868e2b4a0a7c5e72a8d052638a873c8287201ca694139a7aa01b2098c80722f904be1b08148825b1d8418641179006101208ac7ff0cd5042e1bf806c8213184c01441078df61b7a082c7cd0f920b340374031a7c6)))) (q (q (ReplayFast.packedGroup 6 0x1fc0698f05057d034ea0b88a10316163203fc20f048d00d605a870f1126057c01a807e81a302d4387924d01dd02d6387827480ff085c03f8195046631a2057c5b5040e03ea02dc96f236e1c3ca468069018e008c86f81cf03a216340ff858908e20d749f0813500b602bc68885a701dd023e387948d00060ecc07240118b96490c86b80110b0d010e02180e8810337643a08dcd02524842035c02f0e261e6c3ff812d1dce37dc37783b3092a124412e404384e2034201dc20f00ce0754093403585ba1e441a38cb31056471c0c892c520dd002e68880ee801300ec3ec828b00860a140058291050600240408035011e03c431e80d300d5023e1458285050619d41499129046209e2021c7d9001600ec1418009010209cc01a82910086314c147828b0df6170407887e313822e1c6b3806b870e0a4a021c89505221704147828b0df6177c33a829301a604ec23b8279008608840fe893b127a433c5cf88e508f6041c2cd84d90eea191c2b582a710a900ee3ec800b05220204147828b0df609cc01a800900760a140e98c5301e238944e08b870ce2172c61080c91aca0a4c3ff811514ee3c140b2403b806a00240e986710ba63ae461085ab2152123c0c08067049204ac23b8079235e228405a832104fe121a005c0810fb20a3c14586fb006a002401d80f100160a0c08082850b7a1f8c4e08b8702e2090c154400b8102002401a81010bae19c40628c21247a490c2d582cf08ba4f849f1800b0f8601340f2403b820600ea01fc5cb21521ffca01403b8bc603141ae81b5011e047c0058046806b1f640358009010209cc148813900760abc629828b051e1bec06d87e3139a232c4e58e13138233cc5c389c91a2637141448295005e0e1c14982a9057648940fb842503420a0c1cf8249006a00fc142403b85160a3c37d80db0fc62704679810b0076039a085c289005e11dc0858293244a0a0c12490470b9a087c6c081e882170a2401782dd068e32cc0b18f45019205348c0821f0505039e1188ecf009a48649f0405580aa12ea035c08101b6002401787d9052a0a2c14782890df6042c629806b02020a142e187e3139227044e58dc51a2633cc709803f23121dd4141803b01cd042e3ec828b01020a3c37d80db02e2092c0808279009a0a0c085828501461f8c9938292820303142f3903881470d74062830903de0b747a291bb0fae42e423c802a8103009c004c081019e1f641458273050e0a6c00482b3051e060c37d89ed13c2278c4f385b51b6231d46e288cb020e1b74051817102760852051c28f0df6314c14a82790202276c91c82c303f609dc29684ad074218e405140098fb20a1c0408c5304e60a2c0678009028e0a14097829319d609e415482ab02f24c946da8591057211ec4f08e6b1e3104be3d5814104f21c0c14380cf025e389412d8243052104be381829b18a609cc4e489c11896344c5cf8c030a720a7407c902f0a12282c0ce8647057216ac148847b0b920782004c7d90516020404880090df21c04381828504f2053c7ab812f0559002604887d9050e020414d828b019e00ec6758dc705520a141558db5127e27844e6800904b5033612181ed02c64b3436a85830021002610781c30b221a4c74e8f190a7a1dd43c1818d0e821cfc2f781b1037605ac004826104ae056c0e6806881031f6414580cd051e1bec15980e901020a1c13981cb04060a4c14f8fad18fa27840fe8c7504f2015c0b88215850a389414842038fb20a1c04080cd01d20acc145828f0df608e40e5c2890c9a20d44f08c7505921f8a066c7d9022209e414580cd011a053c08c813f05060a141489129052503363ec811104f2020414382730516038c144864d019a0a4c4438db71e2d03363ec828701020a2432680e30516044413c8703014a042c10a87e31b2e0a82040c7d90516072c1478287040608ac0de8285268a0a4404080cd13da08e414f42038fb2072c14782870516080c14f89ed0593042c1258138840701d4145828f0df60acc0748287044e053423c81d50b0e16d43f189c1180620d41518203056a013416541cb8fb209cc145811104f21c0c14381cb0526221c49f89cd0076083c6e3828504b63c140e7425b81c64ff4144411d836a0d742eb811c8397096c0e5828c84730d1c16e8f45029a08a623c80670ebe060485c86d503da01320d6c47903aa16342c38cb9233613541148078827f22a416e834704723d14664814d08f218dc8cd858d0a4e01e427586d523fe0bfc226844b035a04fa10ac2dd068e3d1410a41cf83ae0d9c66481cf057f11e423886cb0591073e0de86d50b1a228403c8573039e42920ebc1bd03660f0406381690b1a008c0eb4105837a083c0828dcd094e0afa12dc239068e0b747a281bd1992053423c919b0a4e096c2c6428d868e0b747a28cc9029a11e40ea8dc701d9089e1a382dd00c60f049e9945105b102362e590a922ea019c0a683bf03de22a466482d3103e0a349f093df252e089c450808d176e16146918d470761087e8238525043d029608882dd068e3d140a68cc900ce11e48cd8451243213c40c3801723fe08f2040c5cb038602940de8c0b0b1216ac04084a285970b741a38f45227a0534228914703aa302c0e785a71edd08c61ad81ed0612031c7ed823084070b7410141cb82220b741a38f451992053423c81d52336) (q (ReplayFast.packedGroup 6 0x1b4000809b0062193494d804e804300043aa8dc7005a044c0258021003f014c00f80010eaa371c02e8ceb013a03bc09f804f225201f200fc00100da014c32d805d0136186400f900a804300040b980a5011a092c03e809b01c60084027402d805a01c2037c0010eaa33ac6e3809d06aa0172030c06f00c101c610787551e0a373423881b7282e3cf2010c0010222027419c804b03fa106408987ab07c60c4c63e893b1b6a1e043c18c4b13c21d540108dc700e2017449987050581006e00d92428113000404c406d800201b2043c0c706cd015684b83b70451000671680008013201c3878ceb0eaa0024037820880070b7c02a880700061c3c3aa8789025240940ef873f0de63b9c5b881548107172c854825e80f307b43938cef056e3324039c0c702e9018e2e590a90efa41840f7825e801300241da880705be04dc1cc800880930eb4403815907e20122028c80707de098c0394045804e0222014c029006100b616f81af0fad00a62eb80c5247a030c23c89308013056c0d782df026e00a40e481b104f500060048001008a00b41c38040805b0024022817100590116118800900a208c4000800906621f6404980c52396092c08080c51966021c03180a3275611e4073851708c61bac10c8083094d00060048001005a0024000817100820cc40f692cd02c65144152881f018e011403c82050501018e16e814d00c646ea000c23100120004028402b83e6017a000c2310002002419880c50206011c02c824b0612472c0f787d90126054416e828b237637640a984790056022e041879d17f101660da91708003022c02c808b001200043ec809384f20cec1494001816a0002045c0010012022c198802d05ba1c6c53f408b85ba000400483311e8a25bc0a6405f85ba06e2028c7d904f20d1414840018002014402cc009008205c45b04051800200240a0802d8fb2314c1a08278800300243ec800105220d1419e827902820a4a000c7d900120004149833b022209e2000c1190fb2040c0a082850512170c0498365054646dc00082a1051a11e44be80ed120a2f4a004c009005a014409380f121de036a02ac35b1fe100763c880590faa00746ad819708160c7c14b4051805a049c074402d8fb209cc14a800900a200bc02a828301660a142de808b051e1c1c3f189c1139627345c38cf31c26232c1c3829304ce00b462982990576359c6b281f10522036404b8279058643b40fc805f073e12d431f84110c2e14c204bc71502da07b405682db134100b61c390df05260a142de828f0e0e1f8c4e08cf3170e27246e2802f10621b6404090ef0e960a2415892530ca600b416284810dc901563ec809704f202cc14280d7051e1c1c004805101c21f8c4e688cb13822e1c1398387052600bc02a8c5305760b0c6b284290192308401882ae80ab0a14147870701c21f8c4e58e1313822e1c4e48d131b8a164401782950db205ec125828905620a44162826b007a05bc1638054812f1f64059828501ae0a3c383800900a203843f189c1170e0e1c04b829281c316d407d85c3051205fc61081f30ce20954061847127c604340f782531a69035e00487d900a202cc1c3828502be1c3c0f88d1101ae038413c8bcb13822e1c14c8035054e351415e40e18f221c3c75a93e116be05b454b80ad19921f5c05e91e881af1e445af870f01f6170c0708c21051102ce004806b00a1025e11192451d9d022e01380518fb209cc0048287024e0a3c06b82850e0e022c149829f0212014414185bd0fd501461428707050e01444f08db518ea3dd4712825b0fc6032414885b502fe05c492185ad008e0622028c2850e0e20e461688370c8e0a243ba80511c4a1f8c14885b503e605fc0628255239a16ac23c876104ae46fa028c53d20ee03e425789610916244c47988370eea13246168285139227044e589cd18ea312c6898b871902232c04b8f7503e248ec13c804703ea014462982c3016648e41cf905e80a3032414485910e0e1b6420c811d052203ec01e84670f5e417c028810a82130a4c383828702120a0c2de87e3138627044758c03170e198483b8199012e3dd42458071121224bc08d410985261c1c143810913c236d463a8f7504b61f8c06481c30b6a16b2084c2930e0e0a1c1078109249a096c5c48d0e81171f64093828f01ae0a14383828704e6002436c830b04ca09e4048812f18a60a6c09a8bcb0272022a09ac2c30e0e270460190770a7a03e46168071124204d209ccbcb033a03ea09ac9c918ea312c57880b2825f0a1c09782830116196c3f189c1180633cc6248838825f099413c8285050e04bc8fe813513c231d45e5825b029603ea09ac3cf106e30b43ba81c1051104be1a382dd185208f41c680c903e2063c6ab81928237046c0e3825104da0144a384127811e002206bc0ab001102a63a5838702da035c44880a8823f01bc11241158b6a456407d4109841e070c3eb924d022a4f842d981b70211045692685d70415043e2e58c788217069c954410788f246dc23893e1018e160c03c806903ce4a7c1808447088a420a072d19b0d9e1b54a0b8fa10b1a161c03c88a105fa0bfc27880e481df0d742f18be881a7034c073c58d0b121b2c238810e81cb055c85240d3841e08440db850c81030ba43cd87ff0e8202040949085084101fe1078fdb018e0fb201dc20f0076) (ReplayFast.packedGroup 6 0x186411f8021008a05ca00cc0030002001402586fd00160024078811301e61ddc11d8836801b0004036800300160024006800f9c5a037a006c74b03da05c44ab881f0daa4f840068ecf00da000c0008089000a11e43a5881f27c20174027874d0e9e002c03e800901e2012c08980f30eee20dc4f089df1b6227c44758053002206f42c2821d02ea0e740b981231d3d0036000874b03da1b54232881f27c22f9c37c895700ba002400581710082013c04d80bb1d9e000c000800500da002404281a30aca1d343a7800b00fa03c4025811301e61ddc41b89e113ca279c7288e13119612f400681671caa520c311801880170e1c000800b1c5605ca005c06d000a000402581130eee0b74004808507460f5ca4a89e71196002c121804f002a02741a48fc5001d00560018001000a02140788ddc801f000c16e8349019a148c9d6400b800a0004036811300961ddc0048085292a2794709800b00ba0b7404d8565103a066c029809d0122006c05d883280170e1c00584770bbe505c12c400b8006001403680010136012c089877700120214078816302020274117804f0586068c19f800b040251e41d181c502e5002e0018001000a01b4080804f013a11dc04d808501e21d2c8cd94170982014c4f489e513ce384c4658029102600ca004c001001200bc025800b002a014c007805d02ba0004001806d000a026c06d80c0801f000403e802f000201b4029800f0202026c07f804f0172009c6ca40158006000403680050012074c04d804b001601f4118809d03fa08bc3ff824b0fae013c9f08015067211c40c3805d009a1b3c07a803d0da6430c3a581d905e20be417a822d03fe24940b089b503b61122005c3870013000c0028001003a01f4005804b0012017437e81130eee03a4118809d03fa007ca9b8052803f000c0008009009601740058231009a04b4089800100da00141258083009e026c326861900f50076001800904620134009c34705ba3d14861400b80da0014000804b00120174089800b00a62074082809a801700140008003009608c404e809100fa07f4004804d02261ddc074800100fa083c12590c3009e074419c800b00a204f2004c009001f000c02b84770bbe0394a0b8fdb1f42031c2c74009800a01b4000804b02261ddc04d82010011002e000807d130e05ca004c00500da0004004807d0136012c08987770202013c005805301fe02e476189e8801711dc15a85cd02564e9c4504009800601d4113814d0ebe06b2002c003000201da001c001003e1c3c055896f291a021c0348003010a00140418fa100a600243c8815f060a22445af8173003a01f48e690a9022a1634027946d030a191c9f840098002007c387948d000a020c029802d00060214055805d010e044c067865b001201f417689e119ee003c8e6804e8013007c387948d000a3e84041800312de01a404380ab0b1a11c47b8821302fa1d5404a400580da00040018085003e25bc387948d00d2021c055809b000a002401787910152057c30c8b5f08f6002c03e8023006a00c47958d93002500d6000806d0136014c07f80d50b2e009e122897c804701b4000801f0e1e021c4b7948d00d2000c0428005001200bc054815f0f222d7c005807d013618640b880790027013c010817280170004036847b0136186405582651bb2067c023805301fe0354122897d13221664013869b01920d2c87e4009800201b4001809b010a044c005807d0012231432680ca8013000c00f8009011d002e001801f0e1e52344b780ab04ca1d5408f40038002007c4b7870f291a01a404380ab016a016c8db809d008e008c59580af006a01f4089800301de020c7d081b3009e014c2c68169049a11c409981728007000400f80ab0e1e021c4b791b7004600d40898b2b00fa523403480b5008e02bc04e805b01c60124027800b00a6093400181728017007c055870f010e25bc8db8023006a2cac05a948d00d23444009800b01a23e4c05e875501d50126000807d00d202ac02380af23764d6c12593e128c605cc029847b07c6307a013c00100da026c30c8028803f009c00f403980da0e8c1ea812506ed00a600080ff0136013c05c8dbe804301b44ec8c9c803f000400f80cf004201e404e802d0226012c40387551b8e0174382802900a6196c242803900921dd43b640498002014c3aa8dc7028604c47d08eed016e03f41e78c1e80730004089865b0eaa371c02e80cf013601848c487751f0100a6000804b004201e404e8755003e02140168113005238ac03e821b0162443403181790135007e000802d0226012c3aa8dc7003e00040108079013a4d6c02787551b8e017401e804b0e0a00b4089808d1c56026c071807d0c9a07f419c80390eea1e3441a804913c2207c49285ec8073201c16f873f007228a411a92811e8a045a010c00102e6044c0258093004202140678b7313c236d46d8806f00a60004042802d022633ac04e80f700e2172c04b8a770f19024e0008173005a044c025875519d6371c04e805d0042021406783d70126014c2428a0b183e278406a80fd1b6a090c07b40938002044c010808519d602743aa877502e600b403885cb0106019c0f7881f27c2025c06e827d0e8646fc04940978eaa020c0f7881f27c23efc03385cb1b8e00b453b81bf0b0a0c1c13e831b0e86024e0f585aa80e3))) (q (q (ReplayFast.packedGroup 4 0x40018009002e05cc0078013014e044c04283d707460244006809d00ba1c2c16e80430486013c01e833f002a253c4a589251806366c50581f100a6020c6ec80110b960194a0b858518c229dc0a281e321fd004e0068017001e011c0048003068e0b740068059002600ac0d293a3057e039200bc003000205cc03a800f002e0214002800100da026c007805d0aca044c04886190c9a006406a877880330004048800d00e2027200bc003044e00240a680671fb60d1c00690c308f2466c00c805f23fe03b411e8517002d006600480670115003e0558008801b002400687ff0f36363c0bb845d1b990036004871502da07b477d8fdb00e60004004800d02da437c0428fdb1b1e099438a817108e203ec9f082690fae1e7c0a480bd0e6e0092006c009041e28046c7400b8db20026001806d0002002c004800f0002000c006800b001207b40b8804f00822d9402e8019003600fc029801d02e60b7c02a821d0602031c86182291fb601a412081dd20c10076000804b00120214005807d07a253e200dc005000601b4000800d02e2013c5b2801900ba07b4005807d00120214078804b0226029c0798777106e27844ef89f113a6014c00880830b96185431b9417035232740ba8172803301b4001800100ba002c03e8009010a03c404d8019005e) (ReplayFast.packedGroup 3 0xbc02180bf04de003c3af8fdb0d9202bc00886471d7a0fec21a90c72275004611b806c801f0024003806b001a0202003c00300120014036800102e6003404e80430226003c03e83e30022021410683a3058627bc0d59005129e25344a5824f1b6a23ac60191911aca31ac74f853d07d603240f88121013e121c003845527c23d72008c001022605cc007807d0022004c00080090006003404e80ab01de013c07d824d00a6020c087806703de505c3b087d5252e16140834013802206f40eb80d321850046001800900da0004007807d022605cc021809b002219340658f168023002401d8fdb03a201fa007c06d000a)) (q (ReplayFast.packedGroup 2 0x10c0b98007106200bc035805d0e1600440078085002601f410689ef129e25344a88db511d6371401c84a11b16156c0504013870e001a007c0090002000c003806b005e0574007823e80230024003806b001a1d2c1c38080801f000c036800500020024003806b00ba057404d8565006e0034023879b0ffe) (ReplayFast.packedGroup 0 0x1c5a000c004800100da002c002800d013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470804 : (runProg 6 (evenMask 217) (s2470804,get4 s2470804 0) p2470804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h114 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u53 := (R u117 Z2700 117)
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
  have u113 := (R u121 (R u117 (R u114 Z2519 114) 117) 121)
  have good : Claims4 f s2470804 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3143 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z3912,Z916,Z916⟩,Z1572,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3284,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z3995,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2424⟩,⟨⟨Z548,Z3436,Z548,Z548⟩,⟨(R (R u90 Z1317 90) u122 122),Z4093,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R u6 Z1909 6),Z2655⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u106 Z2156 106),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3199,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1608,Z2343⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3306,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1139 71),Z4015,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,Z2461⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,⟨Z1356,Z4124,Z1356,Z1356⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,Z1484,(R (R Z2196 u41 41) u59 59),(R u117 Z2846 117)⟩⟩,⟨⟨⟨Z187,Z3239,Z187,Z187⟩,⟨Z995,Z3953,Z995,Z995⟩,Z1628,(R u106 Z2372 106)⟩,⟨⟨(R u90 Z459 90),Z3327,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1178,Z4036,Z1178,Z1178⟩,Z1827,Z2485⟩,⟨⟨(R Z627 u69 69),Z3591,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1393,Z4146,Z1393,Z1393⟩,(R u71 Z1991 71),(R u117 (R Z2748 u113 113) 117)⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,(R u90 Z1519 90),Z2233,Z2891⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3268,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u117 Z1043 117),Z3975,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z504,Z3385,Z504,Z504⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4073,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1851,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3651,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1415 90),Z2023,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u114 Z875 114),Z3883,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1546,(R u106 Z2261 106),(R u58 Z3068 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3150 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3919,Z929,Z929⟩,Z1578,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3294,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z3999,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2430⟩,⟨⟨Z552,Z3446,Z552,Z552⟩,⟨(R (R u90 Z1321 90) u122 122),Z4099,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨(R u71 Z723 71),Z3737,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨Z88,(R Z3206 u122 122),Z88,Z88⟩,⟨Z973,Z3939,Z973,Z973⟩,Z1612,Z2358⟩,⟨⟨(R u65 Z405 65),Z3310,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4020,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2466⟩,⟨⟨(R Z601 u5 5),Z3514,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1371 u123 123),Z4130,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,(R u114 Z2687 114)⟩,⟨⟨Z763,Z3816,Z763,Z763⟩,Z1497,Z2214,Z2857⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3246,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z3959,Z1001,Z1001⟩,Z1634,Z2383⟩,⟨⟨Z474,Z3337,Z474,Z474⟩,⟨Z1193,Z4042,Z1193,Z1193⟩,Z1834,(R u114 Z2580 114)⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨(R u90 Z1403 90),Z4157,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1999 71),(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3862,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u90 Z1525 90),Z2243,Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3272,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3979,Z1057,Z1057⟩,(R u106 Z1721 106),Z2410⟩,⟨⟨Z512,Z3401,Z512,Z512⟩,⟨(R u121 Z1258 121),Z4077,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1875 u5 5) u53 53),Z2627⟩,⟨⟨Z682,Z3656,Z682,Z682⟩,Z1419,Z2035,(R u114 Z2791 114)⟩,⟨⟨(R u90 Z882 90),Z3896,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1552,(R u106 Z2265 106),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 Z3177 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3923,Z937,Z937⟩,Z1583,(R Z2327 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2434⟩,⟨⟨Z564,Z3470,Z564,Z564⟩,⟨(R Z1343 u25 25),Z4104,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1925 6),(R u114 Z2675 114)⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1475,Z2170,Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,Z3943,Z977,Z977⟩,Z1618,(R u106 Z2362 106)⟩,⟨⟨Z421,Z3314,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,Z2470⟩,⟨⟨Z610,Z3545,Z610,Z610⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨Z778,Z3825,Z778,Z778⟩,Z1510,(R Z2221 u123 123),Z2875⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3259 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3963,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1638,Z2388⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,Z1839,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3617,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1407,Z4165,Z1407,Z1407⟩,(R u71 Z2004 71),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,(R u106 Z2253 106),Z2910⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3276,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z3985,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u114 (R u106 Z1727 106) 114),Z2414⟩,⟨⟨Z521,Z3415,Z521,Z521⟩,⟨(R u90 Z1297 90),Z4082,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u117 Z1884 117),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2049,(R u114 Z2796 114)⟩,⟨⟨Z898,Z3901,Z898,Z898⟩,Z1563,Z2269,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3188,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3931,Z947,Z947⟩,Z1587,Z2332⟩,⟨⟨Z368,Z3302,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2456⟩,⟨⟨Z576,Z3489,Z576,Z576⟩,⟨(R Z1347 u59 59),Z4110,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),Z2679⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,Z1479,(R Z2192 u41 41),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3234 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z3949,Z986,Z986⟩,Z1622,(R u106 Z2367 106)⟩,⟨⟨(R u106 Z451 106),Z3318,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1170,Z4031,Z1170,Z1170⟩,Z1823,Z2479⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨Z1383,Z4141,Z1383,Z1383⟩,(R u7 Z1976 7),(R u117 Z2729 117)⟩,⟨⟨Z787,Z3830,Z787,Z787⟩,(R u90 Z1514 90),Z2229,Z2884⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3264,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3971,Z1035,Z1035⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨Z1212,Z4067,Z1212,Z1212⟩,Z1847,Z2594⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,Z2016,(R u117 Z2782 117)⟩,⟨⟨Z845,Z3879,Z845,Z845⟩,Z1539,Z2257,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3280,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z3989,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u114 (R u106 Z1736 106) 114),Z2419⟩,⟨⟨Z526,Z3427,Z526,Z526⟩,⟨(R u90 Z1303 90),Z4088,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u117 Z1892 117),Z2647⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),Z2060,Z2812⟩,⟨⟨Z903,Z3906,Z903,Z903⟩,Z1567,Z2280,(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3144 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3914,Z924,Z924⟩,Z1573,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 Z313 71),Z3291,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z3996,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2425⟩,⟨⟨Z549,Z3437,Z549,Z549⟩,⟨(R (R u90 Z1318 90) u122 122),Z4094,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨(R u71 Z717 71),Z3722,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1458,(R u106 Z2158 106),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3200,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z3936,Z957,Z957⟩,Z1609,Z2345⟩,⟨⟨(R u65 Z396 65),Z3307,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4017,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,Z2462⟩,⟨⟨Z590,Z3508,Z590,Z590⟩,⟨Z1360,Z4126,Z1360,Z1360⟩,(R u70 Z1950 70),(R u114 Z2684 114)⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,Z1485,Z2201,(R u117 Z2847 117)⟩⟩,⟨⟨⟨Z188,Z3240,Z188,Z188⟩,⟨Z998,Z3954,Z998,Z998⟩,Z1629,(R u106 Z2374 106)⟩,⟨⟨(R u106 Z460 106),Z3328,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1830,Z2486⟩,⟨⟨(R Z628 u69 69),Z3593,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1394,Z4154,Z1394,Z1394⟩,(R u71 Z1993 71),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1520 90),Z2240,Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3269,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1045 117),Z3976,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨Z506,Z3386,Z506,Z506⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4074,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3652,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1416 90),Z2025,(R u117 Z2787 117)⟩,⟨⟨(R u90 Z876 90),Z3884,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1547,(R u106 Z2262 106),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3920,Z931,Z931⟩,Z1579,(R Z2323 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3295,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4000,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2431⟩,⟨⟨Z553,Z3460,Z553,Z553⟩,⟨Z1322,Z4100,Z1322,Z1322⟩,(R u6 Z1921 6),Z2666⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3207 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,Z3940,Z974,Z974⟩,Z1613,Z2359⟩,⟨⟨(R u65 Z408 65),Z3311,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2467⟩,⟨⟨(R Z602 u5 5),Z3515,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1372 u123 123),Z4131,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1962 7),(R u114 Z2688 114)⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,(R Z1506 u26 26),(R (R Z2217 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z3960,Z1002,Z1002⟩,Z1635,Z2384⟩,⟨⟨Z477,Z3339,Z477,Z477⟩,⟨Z1194,Z4044,Z1194,Z1194⟩,Z1835,(R u114 Z2583 114)⟩,⟨⟨(R u6 Z635 6),Z3614,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1404 90),Z4162,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u90 Z1526 90),(R u106 Z2250 106),Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3273,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z3980,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u114 Z1722 114),Z2411⟩,⟨⟨Z513,Z3403,Z513,Z513⟩,⟨(R u121 Z1260 121),Z4078,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,Z2630⟩,⟨⟨Z686,Z3658,Z686,Z686⟩,Z1420,Z2042,(R u114 Z2792 114)⟩,⟨⟨(R u114 Z884 114),Z3897,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1553,Z2266,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3924,Z939,Z939⟩,Z1584,(R Z2328 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3299,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2435⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨(R (R Z1344 u25 25) u59 59),Z4105,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1935 70),(R u114 Z2676 114)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1476,Z2175,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z3944,Z980,Z980⟩,Z1619,Z2363⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3315,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u71 Z1156 71),Z4028,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1820,Z2475⟩,⟨⟨Z612,Z3550,Z612,Z612⟩,⟨Z1380,Z4137,Z1380,Z1380⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨Z781,Z3826,Z781,Z781⟩,Z1511,(R (R Z2222 u105 105) u123 123),Z2878⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3260 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z3964,Z1031,Z1031⟩,Z1639,Z2389⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨Z1204,Z4063,Z1204,Z1204⟩,Z1840,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3618,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1408,Z4166,Z1408,Z1408⟩,Z2005,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u65 Z832 65),Z3874,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1536,Z2254,Z2911⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3277,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3986,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1730 106),Z2415⟩,⟨⟨Z522,Z3417,Z522,Z522⟩,⟨(R u90 Z1298 90),Z4084,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u117 Z1886 117),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,Z2051,(R u114 Z2797 114)⟩,⟨⟨Z899,Z3902,Z899,Z899⟩,Z1564,Z2274,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3192,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3932,Z948,Z948⟩,Z1588,Z2333⟩,⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4012,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2458⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,⟨(R (R Z1348 u25 25) u59 59),Z4111,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,Z1480,(R (R Z2193 u41 41) u59 59),(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z141,(R Z3235 u61 61),Z141,Z141⟩,⟨Z987,Z3950,Z987,Z987⟩,Z1623,(R u106 Z2368 106)⟩,⟨⟨(R u90 Z453 90),Z3319,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1172,Z4033,Z1172,Z1172⟩,Z1824,Z2482⟩,⟨⟨Z619,Z3577,Z619,Z619⟩,⟨Z1384,Z4143,Z1384,Z1384⟩,(R u7 Z1977 7),(R u117 Z2734 117)⟩,⟨⟨Z789,Z3831,Z789,Z789⟩,Z1516,Z2230,Z2885⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3265,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1037 117),Z3972,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨Z1213,Z4068,Z1213,Z1213⟩,Z1848,Z2613⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1412 90),Z2017,(R u117 Z2783 117)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3880,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1541,Z2258,Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3281,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z3990,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2420⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨(R u90 Z1306 90),Z4089,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u117 Z1895 117),Z2652⟩,⟨⟨(R u7 Z704 7),Z3716,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u25 25) u61 61),Z2061,Z2813⟩,⟨⟨Z905,Z3909,Z905,Z905⟩,Z1569,Z2285,(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3915,Z926,Z926⟩,Z1575,Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3292,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z3997,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,Z2427⟩,⟨⟨Z550,Z3439,Z550,Z550⟩,⟨(R (R u90 Z1319 90) u122 122),Z4096,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u6 Z1915 6),Z2657⟩,⟨⟨(R u71 Z720 71),Z3724,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,(R u106 Z2161 106),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3204,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z961,Z3937,Z961,Z961⟩,Z1610,(R u106 Z2356 106)⟩,⟨⟨(R u65 Z399 65),Z3308,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4018,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2464⟩,⟨⟨Z596,Z3510,Z596,Z596⟩,⟨Z1365,Z4128,Z1365,Z1365⟩,(R u70 Z1951 70),(R u114 Z2685 114)⟩,⟨⟨Z760,Z3792,Z760,Z760⟩,Z1490,Z2203,Z2849⟩⟩,⟨⟨⟨Z189,Z3241,Z189,Z189⟩,⟨Z999,Z3955,Z999,Z999⟩,Z1630,Z2379⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3333,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1187,Z4039,Z1187,Z1187⟩,Z1831,Z2487⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R u71 Z1994 71),(R u117 Z2750 117)⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2241,Z2900⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3270,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1048 117),Z3977,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1693,Z2404⟩,⟨⟨Z507,Z3388,Z507,Z507⟩,⟨(R u121 Z1255 121),Z4075,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1857,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3653,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u90 Z1417 90),Z2028,(R u117 Z2788 117)⟩,⟨⟨(R u114 Z878 114),Z3885,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1549,(R u106 Z2263 106),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 Z3171 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3921,Z933,Z933⟩,Z1581,(R Z2325 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3296,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4003,Z1105,Z1105⟩,Z1773,Z2432⟩,⟨⟨Z554,Z3463,Z554,Z554⟩,⟨Z1330,Z4101,Z1330,Z1330⟩,(R u6 Z1923 6),Z2667⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3209 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,Z3941,Z975,Z975⟩,Z1614,(R u106 Z2360 106)⟩,⟨⟨(R u65 Z411 65),Z3312,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1804,Z2468⟩,⟨⟨Z607,Z3519,Z607,Z607⟩,⟨(R Z1373 u123 123),Z4132,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),(R u114 Z2689 114)⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,(R u90 Z1508 90),(R (R Z2219 u105 105) u123 123),Z2865⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z3961,Z1003,Z1003⟩,Z1636,Z2385⟩,⟨⟨Z478,Z3341,Z478,Z478⟩,⟨Z1198,Z4045,Z1198,Z1198⟩,Z1836,(R u114 Z2586 114)⟩,⟨⟨(R u6 Z641 6),Z3615,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u90 Z1405 90),Z4163,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z2002 71),Z2767⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,(R u106 Z2251 106),Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3274,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u106 Z1724 106),Z2412⟩,⟨⟨Z516,Z3412,Z516,Z516⟩,⟨(R u121 Z1261 121),Z4080,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u117 Z1881 117),Z2639⟩,⟨⟨(R u7 Z688 7),Z3660,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2043,Z2793⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3898,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1555,Z2267,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3182 u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3927,Z942,Z942⟩,Z1585,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3300,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2439⟩,⟨⟨Z574,Z3477,Z574,Z574⟩,⟨(R (R Z1345 u25 25) u59 59),Z4107,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1938 70),(R u114 Z2677 114)⟩,⟨⟨Z735,Z3761,Z735,Z735⟩,Z1477,Z2188,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3232 u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z3945,Z982,Z982⟩,Z1620,Z2365⟩,⟨⟨Z448,Z3316,Z448,Z448⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z1821,Z2477⟩,⟨⟨Z613,Z3572,Z613,Z613⟩,⟨Z1381,Z4138,Z1381,Z1381⟩,(R u7 Z1973 7),Z2698⟩,⟨⟨Z784,Z3828,Z784,Z784⟩,(R u90 Z1512 90),Z2223,Z2880⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3967,Z1032,Z1032⟩,Z1640,Z2390⟩,⟨⟨Z487,Z3375,Z487,Z487⟩,⟨Z1207,Z4064,Z1207,Z1207⟩,Z1842,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1409,Z4167,Z1409,Z1409⟩,Z2011,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1537,Z2255,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3278,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u114 Z1731 114),Z2416⟩,⟨⟨Z524,Z3422,Z524,Z524⟩,⟨(R u90 Z1300 90),Z4086,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1889,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1450 u25 25) u61 61),Z2054,Z2806⟩,⟨⟨Z900,Z3903,Z900,Z900⟩,Z1565,Z2276,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3194,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3933,Z949,Z949⟩,Z1593,Z2337⟩,⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z4013,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,Z2459⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,⟨Z1349,Z4112,Z1349,Z1349⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,Z1481,(R (R Z2194 u41 41) u59 59),(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z161,(R Z3236 u59 59),Z161,Z161⟩,⟨Z990,Z3951,Z990,Z990⟩,Z1625,Z2369⟩,⟨⟨(R u106 Z454 106),Z3320,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1174,Z4034,Z1174,Z1174⟩,Z1825,Z2483⟩,⟨⟨Z622,Z3578,Z622,Z622⟩,⟨Z1385,Z4144,Z1385,Z1385⟩,(R u7 Z1978 7),(R u117 Z2735 117)⟩,⟨⟨Z790,Z3832,Z790,Z790⟩,Z1517,Z2231,Z2887⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3266,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u117 Z1039 117),Z3973,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z500,Z3382,Z500,Z500⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4069,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1849,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1413 90),Z2019,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1543,Z2259,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3282,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z3991,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2421⟩,⟨⟨Z532,Z3433,Z532,Z532⟩,⟨(R u90 Z1309 90),Z4090,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R Z1900 u69 69),Z2653⟩,⟨⟨(R u7 Z706 7),Z3718,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1454 u25 25) u61 61),Z2062,Z2814⟩,⟨⟨Z907,Z3910,Z907,Z907⟩,Z1570,Z2291,(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3916,Z928,Z928⟩,Z1576,Z2305⟩,⟨⟨Z315,Z3293,Z315,Z315⟩,⟨(R u70 Z1100 70),Z3998,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2429⟩,⟨⟨Z551,Z3441,Z551,Z551⟩,⟨(R (R u90 Z1320 90) u122 122),Z4098,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u6 Z1918 6),Z2664⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3205 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z3938,Z972,Z972⟩,Z1611,Z2357⟩,⟨⟨(R u65 Z402 65),Z3309,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z4019,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,Z2465⟩,⟨⟨Z599,Z3512,Z599,Z599⟩,⟨(R Z1370 u123 123),Z4129,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,(R u114 Z2686 114)⟩,⟨⟨Z761,Z3813,Z761,Z761⟩,Z1496,Z2205,Z2850⟩⟩,⟨⟨⟨Z190,Z3245,Z190,Z190⟩,⟨Z1000,Z3956,Z1000,Z1000⟩,Z1631,Z2382⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3335,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1191,Z4040,Z1191,Z1191⟩,Z1833,(R u114 Z2579 114)⟩,⟨⟨(R Z631 u69 69),Z3610,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u90 Z1402 90),Z4156,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1997 71),(R u117 (R Z2751 u113 113) 117)⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,Z2242,Z2902⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3271,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3978,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1718 u42 42) u50 50),Z2409⟩,⟨⟨Z510,Z3390,Z510,Z510⟩,⟨(R u121 Z1257 121),Z4076,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1863,Z2626⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,Z2033,(R u114 Z2790 114)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3886,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1550,(R u106 Z2264 106),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 Z3176 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3922,Z935,Z935⟩,Z1582,Z2326⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3297,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4004,Z1110,Z1110⟩,Z1774,Z2433⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,⟨Z1339,Z4103,Z1339,Z1339⟩,(R u6 Z1924 6),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,(R (R u106 Z2169 106) u122 122),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z3942,Z976,Z976⟩,Z1617,(R u106 Z2361 106)⟩,⟨⟨(R Z417 u105 105),Z3313,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1805,Z2469⟩,⟨⟨Z609,Z3524,Z609,Z609⟩,⟨(R Z1374 u123 123),Z4134,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨Z777,Z3824,Z777,Z777⟩,Z1509,(R (R Z2220 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3258 u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,Z3962,Z1004,Z1004⟩,Z1637,Z2386⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1837,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3616,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1406,Z4164,Z1406,Z1406⟩,(R u71 Z2003 71),Z2768⟩,⟨⟨(R u65 Z826 65),Z3866,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R u106 Z2252 106),Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3275,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u114 Z1725 114),Z2413⟩,⟨⟨Z519,Z3413,Z519,Z519⟩,⟨(R u90 Z1296 90),Z4081,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,Z2045,Z2794⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3900,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1562,Z2268,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3187,Z35,Z35⟩,⟨Z945,Z3928,Z945,Z945⟩,Z1586,Z2331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,Z2444⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,⟨(R (R Z1346 u25 25) u59 59),Z4109,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,Z1478,(R (R Z2191 u41 41) u59 59),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3233 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z3946,Z984,Z984⟩,Z1621,(R u106 Z2366 106)⟩,⟨⟨(R u90 Z450 90),Z3317,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1168,Z4030,Z1168,Z1168⟩,Z1822,Z2478⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨Z1382,Z4139,Z1382,Z1382⟩,(R u7 Z1974 7),(R u117 Z2728 117)⟩,⟨⟨Z786,Z3829,Z786,Z786⟩,(R u90 Z1513 90),Z2228,Z2881⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3263 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u117 Z1034 117),Z3968,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨Z1210,Z4065,Z1210,Z1210⟩,Z1846,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,Z2013,(R u117 Z2781 117)⟩,⟨⟨(R Z840 u113 113),Z3876,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1538,Z2256,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3279,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 (R u106 Z1733 106) 114),Z2418⟩,⟨⟨Z525,Z3424,Z525,Z525⟩,⟨(R u90 Z1301 90),Z4087,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u117 Z1890 117),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3690,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1451 u25 25) u61 61),Z2059,Z2811⟩,⟨⟨Z902,Z3904,Z902,Z902⟩,Z1566,Z2278,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3198,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1595,Z2339⟩,⟨⟨(R u1 Z379 1),Z3305,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4014,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1789,Z2460⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,⟨Z1353,Z4123,Z1353,Z1353⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,Z1483,(R Z2195 u59 59),(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z162,(R (R Z3237 u59 59) u61 61),Z162,Z162⟩,⟨Z993,Z3952,Z993,Z993⟩,Z1626,Z2371⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3321,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1176,Z4035,Z1176,Z1176⟩,Z1826,Z2484⟩,⟨⟨Z625,Z3579,Z625,Z625⟩,⟨Z1392,Z4145,Z1392,Z1392⟩,(R u71 Z1988 71),(R u117 (R Z2747 u113 113) 117)⟩,⟨⟨Z791,Z3854,Z791,Z791⟩,(R u90 Z1518 90),Z2232,Z2890⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3267,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3974,Z1041,Z1041⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z503,Z3384,Z503,Z503⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4071,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1850,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3645,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1414 90),Z2022,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u90 Z873 90),Z3882,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1544,(R u106 Z2260 106),(R u58 Z3065 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3283,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z3992,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2422⟩,⟨⟨Z534,Z3434,Z534,Z534⟩,⟨(R u90 Z1312 90),Z4092,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1905,Z2654⟩,⟨⟨Z709,Z3719,Z709,Z709⟩,Z1456,(R u106 Z2154 106),Z2815⟩,⟨⟨Z913,Z3911,Z913,Z913⟩,Z1571,(R (R Z2297 u41 41) u61 61),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470804 ok2470804)
