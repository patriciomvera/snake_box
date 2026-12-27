import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3408193) (lf 141841429446674) (lf 141841429446674)) (lf 12550824083) (lf 13758980293) (lf 131407277777063)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 121510599237781) (lf 62129722712165)) (node (node (lf 125906229436579) (lf 105565599039546) (lf 125906229436579) (lf 125906229436579)) (lf 7084410014100092207262) (lf 1810525) (lf 1974385)) (node (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 12986944728738600517712) (lf 141304358887615))) (node (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (lf 846776247694688404) (lf 100949364644900102929465414) (lf 62129454243881)) (node (node (lf 12684894365) (lf 1867876) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 122610110881943) (lf 130307900350637)) (node (node (lf 56628540137507) (lf 123158187999296) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744825) (lf 139103053766861) (lf 141303419314385)) (node (lf 15906250925) (lf 1035945575865450695) (lf 141302345474209) (lf 17249050865))) (node (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 62128917192781) (lf 16175145189)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 14564384981) (lf 62129856929895)) (node (node (lf 1035927981531660455) (lf 139651399532616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 13356277955) (lf 69825498701915) (lf 827445)) (node (lf 12819226791) (lf 119311039013061) (lf 15772442819) (lf 3547567))) (node (node (node (lf 100066162565266) (lf 3457393) (lf 100066162565266) (lf 100066162565266)) (lf 12416639145) (lf 14295916691) (lf 1630363545496281130)) (node (node (lf 11208532131) (lf 131953475846196) (lf 11208532131) (lf 11208532131)) (lf 106115691405495) (lf 1558297154224209946) (lf 132507192058031)) (node (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 140202699612375) (lf 141304224653501)) (node (lf 132503030833321) (lf 113813212455107) (lf 1062977070778040484) (lf 3211559)))) (node (node (node (node (lf 13020446866) (lf 3522881) (lf 13020446866) (lf 13020446866)) (lf 101716973740197) (lf 14832771277) (lf 127008828350631)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 7010609527555859234970) (lf 990910679573217428) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 53332555816989) (lf 13577312605488510795824)) (node (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 123710025212121) (lf 140754603065534))) (node (node (node (lf 1234000593027235859) (lf 3359067) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1396149973103861798) (lf 16040730831) (lf 57731139051561)) (node (node (lf 14832607389) (lf 2064508) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 999917878962176198) (lf 132507057823949)) (node (node (lf 100616656707747) (lf 131954281152576) (lf 100616656707747) (lf 100616656707747)) (lf 106115557171361) (lf 123709890928797) (lf 8892402629997261095088)) (node (lf 8707709976289488486564) (lf 48933166964805) (lf 8302034753247350751392) (lf 141304224686273))) (node (node (node (lf 98966516703378) (lf 3424615) (lf 98966516703378) (lf 98966516703378)) (lf 855785096552431766) (lf 132506252353743) (lf 15638241449)) (node (node (lf 53330676293663) (lf 139649252048936) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697948) (lf 123709622493385) (lf 69826572574823)) (node (node (lf 31338833174537) (lf 125358553464916) (lf 31338833174537) (lf 31338833174537)) (lf 13624729795) (lf 69825364451415) (lf 17248886969)) (node (lf 1450033) (lf 8560262142083443769540) (lf 13134568226422339960868) (lf 3195149))) (node (node (node (lf 963870386419851410) (lf 3252619) (lf 963870386419851410) (lf 963870386419851410)) (lf 12953526441) (lf 14698569923) (lf 131407546245291)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (lf 106115691372719) (lf 121510733439179) (lf 131407411994831)) (node (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 140202699579599) (lf 140754468831420)) (node (lf 1080961229026328744) (lf 129206375243971) (lf 1892455) (lf 3408183)))) (node (node (node (node (lf 147339658756124) (lf 3424585) (lf 147339658756124) (lf 147339658756124)) (lf 99517816152213) (lf 15906611405) (lf 1044962122311188646)) (node (node (lf 1286173) (lf 1490998) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 1761367) (lf 68727060930637)) (node (node (lf 1026919682631049378) (lf 128655343566906) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208975238779568176) (lf 53332555767837) (lf 141303419363565)) (node (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 141302345490649) (lf 17249067261))) (node (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (lf 101717107957927) (lf 14966972615) (lf 128108608659657)) (node (node (lf 10805829787) (lf 102265856147496) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 999917328870719638) (lf 139104127590605)) (node (node (lf 127005875314855) (lf 117661166649416) (lf 127005875314855) (lf 127005875314855)) (lf 7121298999747529801888) (lf 139103053717661) (lf 1859795)) (node (lf 4228243495) (lf 119310502125765) (lf 9445746396616225063072) (lf 17248821441))) (node (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 1008921229322191048) (lf 15638012073)) (node (node (lf 123708011454623) (lf 109963242962996) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 1008925627905638600) (lf 61030076833839)) (node (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 15235375299) (lf 140202833862875) (lf 17181769912)) (node (lf 62126769446957) (lf 8560262142083443769480) (lf 130307497681093) (lf 3162383))) (node (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 12544200349672429617172) (lf 131407411765419)) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (lf 140200686117023) (lf 122610245066907) (lf 140203773452495)) (node (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276964839618) (lf 9371954918371161194654) (lf 2089087)) (node (lf 12282405043) (lf 129207314800843) (lf 1612349146718330918) (lf 3522871)))) (node (node (node (node (lf 13691617436) (lf 3440975) (lf 13691617436) (lf 13691617436)) (lf 103915996881045) (lf 5302214727) (lf 62129454243941)) (node (node (lf 10537361557) (lf 1736788) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 12617996333166656798742) (lf 132507057873101)) (node (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 123709890977949) (lf 132507192074417)) (node (node (lf 12684992683) (lf 139654083887216) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 141302345490593) (lf 17249067249))) (node (node (node (lf 12013756563) (lf 3473761) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 1712209) (lf 132506789404841)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 53332287348809) (lf 8855504637150434525356)) (node (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933327044768) (lf 9298167940976811278492) (lf 1024101)) (node (lf 16040468655) (lf 128107132035271) (lf 15369789603) (lf 3195139))) (node (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974313) (lf 1080987069898653896) (lf 61030211084331)) (node (node (lf 123158188531870) (lf 123157382692916) (lf 123158188531870) (lf 123158188531870)) (lf 69823350956087) (lf 1558297154291458122) (lf 132507192090831)) (node (node (lf 128104984289445) (lf 125358687682646) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 123710025162911) (lf 2072701)) (node (lf 106114751783081) (lf 50033081278531) (lf 130307766132901) (lf 3490067))) (node (node (node (lf 102815008792731) (lf 3473789) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 121510330785989) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 128655075131446) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 999920078253867162) (lf 8855513644349823500462)) (node (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 53332689952801) (lf 1720444884026638398)) (node (lf 12550856883) (lf 1053962173263995074) (lf 131407277777123) (lf 3506491))))) (node (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 14832738507) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 119311307415701) (lf 68727060930667)) (node (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548590) (lf 53332555817045) (lf 62129722695729)) (node (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 12986944728738600517664) (lf 141304358756543))) (node (node (node (lf 13825851550) (lf 3473751) (lf 13825851550) (lf 13825851550)) (lf 846777897163456660) (lf 14027448523) (lf 57731273269289)) (node (node (lf 14832378013) (lf 1884262) (lf 14832378013) (lf 14832378013)) (lf 95509714830349899516968988) (lf 122609976631495) (lf 139104127639757)) (node (node (lf 56628540203047) (lf 125357211287616) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744817) (lf 139103053766813) (lf 141303419314353)) (node (lf 12684992677) (lf 1035945575865442498) (lf 141302345441489) (lf 17249050849))) (node (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530086) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 123709622509769) (lf 69826572574827)) (node (node (lf 1035927981531652258) (lf 117661971955796) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 13624713411) (lf 53332690001999) (lf 696373)) (node (lf 16040452263) (lf 128107132035269) (lf 15772442787) (lf 3383707))) (node (node (node (lf 117658348609682) (lf 3482023) (lf 117658348609682) (lf 117658348609682)) (lf 106115288703145) (lf 14698602707) (lf 1630363545428901930)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 122610379350227) (lf 140203907735759)) (node (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747322053) (lf 122610245099679) (lf 141304224522429)) (node (lf 132504104607917) (lf 120410416455883) (lf 1044961022799544484) (lf 3309863)))) (node (node (node (node (lf 17717329929) (lf 3547567) (lf 17717329929) (lf 17717329929)) (lf 101716973740181) (lf 15906513101) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 972894631594852500) (lf 68727060930661)) (node (node (lf 810742502202319010) (lf 123157785346106) (lf 810742502202319010) (lf 810742502202319010)) (lf 9371806279240076607646) (lf 68725718605909) (lf 13577312605488242360368)) (node (node (lf 1053944579064430763) (lf 131956831289446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 141302345490653) (lf 140754602934462))) (node (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (lf 1396149973103861782) (lf 13893198023) (lf 62129453998121)) (node (node (lf 8117414157133615939732) (lf 2080894) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 999917878962176150) (lf 132507057823917)) (node (node (lf 127004935774371) (lf 138551351017536) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728441) (lf 139103322218701) (lf 9445818464107209818288)) (node (lf 1433647) (lf 99135754527527676485877828) (lf 9445746397716005191840) (lf 141304224555201))) (node (node (node (lf 116558702747794) (lf 3457383) (lf 116558702747794) (lf 116558702747794)) (lf 855784546461073558) (lf 123709085556937) (lf 128108474212521)) (node (node (lf 53330676293661) (lf 100067638165556) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 15101272277) (lf 62129856897071)) (node (node (lf 89464347826477860678582280) (lf 126458065109076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161600707) (lf 69825364418639) (lf 17248755897)) (node (lf 62125695688745) (lf 7969930299079227113608) (lf 130307766132963) (lf 3244301))) (node (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 864792845495992488) (lf 14698569875) (lf 130307900137643)) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (lf 106115691372703) (lf 121510733439131) (lf 131407411994799)) (node (node (lf 8560118009301034107016) (lf 128657491050586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 954875284611965122) (lf 140202699579551) (lf 140754468700348)) (node (lf 1080969475564880044) (lf 129207314784459) (lf 57731273252903) (lf 3424567)))) (node (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (lf 103916265447589) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 1523770) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 1540282755513507910) (lf 68727060930605)) (node (node (lf 1026919682631073957) (lf 131953878499386) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208975238779568160) (lf 123709890978005) (lf 132507192107217)) (node (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 123710025179297) (lf 141304359002353))) (node (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 16040714439) (lf 128108608659625)) (node (node (lf 10805829783) (lf 105564391079976) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 1777753) (lf 139104127590573)) (node (node (lf 100617059360931) (lf 119860189937736) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545776) (lf 9298167940976811344076) (lf 1859763)) (node (lf 11879702699) (lf 128106595147973) (lf 15504023779) (lf 9482770506746634698944))) (node (node (node (lf 47830836371475) (lf 3391851) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 1080978823360118984) (lf 8855486620552901755048)) (node (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 1794139) (lf 69826438291535)) (node (node (lf 101716705222823) (lf 139652204838996) (lf 101716705222823) (lf 101716705222823)) (lf 8338874188302428700867) (lf 123710025195679) (lf 17181638840)) (node (lf 62126769446953) (lf 8560262142083443753096) (lf 130307497681061) (lf 3211535))) (node (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371814563866) (lf 121510599237843) (lf 129207851638955)) (node (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911309487) (lf 122610245001371) (lf 140203773452463)) (node (node (lf 58827831861283) (lf 125359358771296) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276964864197) (lf 9371954918371161129118) (lf 210015244632158)) (node (lf 12550840499) (lf 129207314768067) (lf 1612345848116068390) (lf 3359035)))) (node (node (node (node (lf 148439304618014) (lf 3424597) (lf 148439304618014) (lf 148439304618014)) (lf 846777897163571364) (lf 6375989323) (lf 57731273498697)) (node (node (lf 12684861595) (lf 1753174) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 1540282755446259734) (lf 132507057873069)) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 121510733455565) (lf 141303419347177)) (node (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 963883583378350274) (lf 123709890961617) (lf 17249067233))) (node (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (lf 105015642841255) (lf 62128917192783) (lf 15638257865)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 53332287332425) (lf 9298240007368015970476)) (node (node (lf 819750800968704162) (lf 128656283091016) (lf 819750800968704162) (lf 819750800968704162)) (lf 9445602263833815416992) (lf 9298167940976408625308) (lf 1024085)) (node (lf 11745452199) (lf 114912455614601) (lf 15772475619) (lf 3219847))) (node (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (lf 12416639157) (lf 14430150867) (lf 59930564976683)) (node (node (lf 123158188531868) (lf 125356405981236) (lf 123158188531868) (lf 123158188531868)) (lf 69823216705591) (lf 1558297154291458074) (lf 132507192090799)) (node (node (lf 101716168319113) (lf 126458199326806) (lf 101716168319113) (lf 101716168319113)) (lf 125907571876035) (lf 140202833862863) (lf 8389500989)) (node (lf 132503030849705) (lf 58829979639883) (lf 128108474179749) (lf 3244315))) (node (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 121510330785941) (lf 1062978719843958954)) (node (node (lf 125905424130211) (lf 131953610063926) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 999920078253801626) (lf 9372026984762365821102)) (node (node (lf 129204227498147) (lf 138553498501216) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 53332555800657) (lf 1720444884026638398)) (node (lf 12282388643) (lf 1679437) (lf 128108608643271) (lf 3522875))))) (node (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 15906480331) (lf 131407143526599)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 121510330671253) (lf 62129722712141)) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548574) (lf 53332555817037) (lf 13577312605488510992464)) (node (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106405347394) (lf 12986944728738600452128) (lf 140203773386943))) (node (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14027448519) (lf 62129454227529)) (node (node (lf 12684861589) (lf 1917034) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 122609976631447) (lf 139104127639725)) (node (node (lf 10847144907794660253730) (lf 126456722931776) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 141300197744801) (lf 123709890928845) (lf 9445818464107210014928)) (node (lf 15906218149) (lf 1646665) (lf 123709622460577) (lf 17249050817))) (node (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530070) (lf 123709085573325) (lf 132506789388457)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 15101272279) (lf 62129856929871)) (node (node (lf 1384489) (lf 119860995244116) (lf 1384489) (lf 1384489)) (lf 14161584323) (lf 69825498701911) (lf 1675407237814321204)) (node (lf 16040583343) (lf 128107668906181) (lf 8634112179769926238370) (lf 3178761))) (node (node (node (lf 117659959222418) (lf 3539313) (lf 117659959222418) (lf 117659959222418)) (lf 12953526453) (lf 14430134467) (lf 131407546245347)) (node (node (lf 12013838499) (lf 139650057355316) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 122610379350219) (lf 140203907735727)) (node (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840344261) (lf 140202699612367) (lf 139104127525053)) (node (lf 132504104607913) (lf 129206509478091) (lf 1062975421309026468) (lf 3457321)))) (node (node (node (node (lf 1376393) (lf 3227975) (lf 1376393) (lf 1376393)) (lf 103915996995749) (lf 14832738501) (lf 1071984270166999238)) (node (node (lf 981871590655615122) (lf 1376296) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 990909030104334484) (lf 62129722662989)) (node (node (lf 1026915284316102818) (lf 125356808634426) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1581121) (lf 53332555767885) (lf 13577312604388730732592)) (node (node (lf 1053944578930204834) (lf 138553901154406) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 123710025212065) (lf 1153061708313116862))) (node (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 14966972619) (lf 132506789404901)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 972895731106496662) (lf 139104396091597)) (node (node (lf 100617059377319) (lf 139650862661696) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728433) (lf 139103322218653) (lf 9445818464106941382832)) (node (lf 3288719399) (lf 99135754527527676485877768) (lf 9445746397716005126304) (lf 17248952545))) (node (node (node (lf 116560313360530) (lf 3506535) (lf 116560313360530) (lf 116560313360530)) (lf 1515577) (lf 132505178579145) (lf 16175145161)) (node (node (lf 1297071879269629980) (lf 102266661453876) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 9298023808193998979228) (lf 14564368585) (lf 69826572574767)) (node (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 123710025195735) (lf 15638143161)) (node (lf 62126769446959) (lf 8560226109437932765320) (lf 128108474425541) (lf 3260685))) (node (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 8043744303020015894674) (lf 131407411962059)) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (lf 140200686117047) (lf 121510733373595) (lf 140203773485263)) (node (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 1026932878649893058) (lf 9371954918371161194702) (lf 139104060407996)) (node (lf 1080969475564880040) (lf 120410416439491) (lf 61029808136231) (lf 3473719)))) (node (node (node (node (lf 1679517) (lf 3490121) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 6241394717) (lf 1572928) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1540282755513507862) (lf 132507057873125)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 123709890977997) (lf 132507192107185)) (node (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 141302345490641) (lf 141304359002337))) (node (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 16040845519) (lf 16175145191)) (node (node (lf 12819112095) (lf 109962437656616) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 53332287348821) (lf 9298240007368016167116)) (node (node (lf 127005338427555) (lf 123158724870216) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545760) (lf 8265136760400524181660) (lf 1728691)) (node (lf 11879702695) (lf 110514274869385) (lf 15772459235) (lf 3162371))) (node (node (node (lf 47832446984211) (lf 3441003) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542185) (lf 1080987069898670284) (lf 1925227)) (node (node (lf 105563922088092) (lf 117659824472116) (lf 105563922088092) (lf 105563922088092)) (lf 69823350956091) (lf 51133398212635) (lf 132507192090855)) (node (node (lf 101716168335497) (lf 119861129461846) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 123710025162959) (lf 15571026104)) (node (lf 97318524526761) (lf 1663051) (lf 125909316706469) (lf 3260687))) (node (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 119311307530437) (lf 1071986469458690250)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 120410684874907) (lf 9372026984762366017742)) (node (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 9371954918370892693662) (lf 210015244632126)) (node (lf 12148170915) (lf 981897982156300482) (lf 13208364209916567142438) (lf 3391803)))) (node (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (lf 846777897163571348) (lf 7449731147) (lf 57731273498665)) (node (node (lf 14832345243) (lf 1785946) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 119311441748119) (lf 139104127639781)) (node (node (lf 56628540153895) (lf 117660629778496) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389105) (lf 139103053766869) (lf 132507057856721)) (node (lf 11879686309) (lf 1035941177416278210) (lf 123709890961569) (lf 17249067201))) (node (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642841239) (lf 53331750395977) (lf 15638257833)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 123709622509781) (lf 9298240007367613317292)) (node (node (lf 1035923583082487970) (lf 131954818023496) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1597507) (lf 1826911) (lf 1024053)) (node (lf 12819226795) (lf 128107668906183) (lf 15504007363) (lf 3482023))) (node (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 14698586323) (lf 61030076604459)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 12765570287955624935450) (lf 140203907735783)) (node (node (lf 128105521160357) (lf 128657222615126) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 140202833862815) (lf 1711436585126035516)) (node (lf 132504104607919) (lf 58829979607107) (lf 130307497435301) (lf 3277083))) (node (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 117112149942421) (lf 1071985919098699946)) (node (node (lf 99517413499043) (lf 138550679928886) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833775) (lf 990912328639266970) (lf 9372026984762097385646)) (node (node (lf 129205167038635) (lf 139653010145376) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 53332555800609) (lf 1720444884026638398)) (node (lf 12282388627) (lf 7315497035) (lf 128108608643239) (lf 3309885))))) (node (node (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (lf 103916265447603) (lf 14027432133) (lf 131407143526567)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 990910679573217476) (lf 62129722712109)) (node (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 68725987057755) (lf 13577312605488510992432)) (node (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 12986944728738332016672) (lf 140754603065566))) (node (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835849238) (lf 14966989007) (lf 62129454227497)) (node (node (lf 14832345237) (lf 1966192) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 122609976533143) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 128655746220096) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171377) (lf 139103322218709) (lf 9445818464107210014896)) (node (lf 15906349229) (lf 44535120453701) (lf 9445746397716005191888) (lf 141304224686305))) (node (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 123709085573321) (lf 15638241481)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 14564384969) (lf 62129856929839)) (node (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (lf 15235326147) (lf 53332690001951) (lf 17248887001)) (node (lf 8781505959783715651750) (lf 119310502109321) (lf 1876069) (lf 3178765))) (node (node (node (lf 117659959279767) (lf 3228021) (lf 117659959279767) (lf 117659959279767)) (lf 12416622761) (lf 14430134419) (lf 131407546245323)) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 122610379350171) (lf 140203773485287)) (node (node (lf 8560118005452542083208) (lf 125358956118106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377215173) (lf 140202699612319) (lf 140754468831452)) (node (lf 864788446912544936) (lf 120410282221763) (lf 1062977070777794724) (lf 3359031)))) (node (node (node (node (lf 1638537) (lf 3375433) (lf 1638537) (lf 1638537)) (lf 103915996995733) (lf 15906480325) (lf 1071984270166999206)) (node (node (lf 981886983818403986) (lf 1474612) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 990910679573102740) (lf 62129722662957)) (node (node (lf 1026919682362613922) (lf 126456320278586) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356162593) (lf 68725987057749) (lf 132507192107241)) (node (node (lf 1053944579064422562) (lf 139653412798566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 123710025179345) (lf 140203706269886))) (node (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (lf 105015777091763) (lf 16040714443) (lf 15638257893)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 999917878962077846) (lf 139104396091565)) (node (node (lf 127005338443943) (lf 116561655005256) (lf 127005338443943) (lf 127005338443943)) (lf 106115288670369) (lf 139103053717709) (lf 9445818463007429755056)) (node (lf 3154468903) (lf 114912455614661) (lf 9445746397715736690848) (lf 17248952513))) (node (node (node (lf 116560313417877) (lf 3539303) (lf 116560313417877) (lf 116560313417877)) (lf 35737953558581) (lf 132506252353741) (lf 16175145129)) (node (node (lf 123705863954589) (lf 105565196386356) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 15101272265) (lf 69826438324327)) (node (node (lf 101716168335525) (lf 131955623329876) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 123710025195727) (lf 17181769944)) (node (lf 62125695672361) (lf 8560262138234951729288) (lf 128108474425509) (lf 3293453))) (node (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 1744981) (lf 131407411962027)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (lf 140200686117039) (lf 122610245066955) (lf 140203773485231)) (node (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 1026937276696404162) (lf 8265145767599913156766) (lf 1153060608667254972)) (node (lf 1080969475564863656) (lf 129206509461699) (lf 1612349146718330950) (lf 3506487)))) (node (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (lf 101716973625493) (lf 5436465223) (lf 1908841)) (node (node (lf 10805813403) (lf 1638472) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 1540279456911376406) (lf 139104396091627)) (node (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421881) (lf 139103322218715) (lf 141303419363561)) (node (node (lf 11611234469) (lf 138554572243056) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 123710025113761) (lf 141304359002305))) (node (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 8781650092566125297862) (lf 132506789404873)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 48934106603593) (lf 9298240007368016167084)) (node (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595480224) (lf 9298167940976811344028) (lf 15168323762)) (node (lf 12819243183) (lf 119311039013063) (lf 15369789635) (lf 3187075))) (node (node (node (lf 47832447049751) (lf 3457387) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 1080987069898670280) (lf 61030211084363)) (node (node (lf 123156108132508) (lf 119858847760436) (lf 123156108132508) (lf 123156108132508)) (lf 35738356211743) (lf 52232909840411) (lf 140203907735787)) (node (node (lf 101716705222821) (lf 123159664394326) (lf 101716705222821) (lf 101716705222821)) (lf 55531042054213) (lf 140202833862871) (lf 140753059381432)) (node (lf 106114751783085) (lf 58829979623499) (lf 130307766132933) (lf 3293455))) (node (node (node (lf 87421711769747) (lf 3441021) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 119311307530389) (lf 1071986469458690218)) (node (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866551) (lf 999920078253867210) (lf 9372026984762366017710)) (node (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 1843297) (lf 210015244501054)) (node (lf 12148170899) (lf 1053955576194228418) (lf 1612349146650951718) (lf 3440955)))) (node (node (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (lf 828761849185206420) (lf 7449862223) (lf 62129454243913)) (node (node (lf 10805813397) (lf 1835104) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 122610110881991) (lf 130307900350669)) (node (node (lf 56628003266595) (lf 119859653066816) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 121510733455517) (lf 132507057856689)) (node (lf 12685025453) (lf 1035945575462789314) (lf 141302345474257) (lf 141304358904001))) (node (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (lf 100617327796375) (lf 62127843418185) (lf 128108608430249)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 119311441764553) (lf 1957999)) (node (node (lf 1035927981128999074) (lf 138551887888456) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5033746499) (lf 53332690034775) (lf 827477)) (node (lf 16040452267) (lf 119310502125705) (lf 15504007331) (lf 3514795))) (node (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 12953526455) (lf 14295916739) (lf 1630363545496281162)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 1558296054712582170) (lf 132507192058063)) (node (node (lf 101716705222793) (lf 131955757547606) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 122610245099727) (lf 141304224653533)) (node (lf 106114751766697) (lf 12175328513094859710530) (lf 1062977070778040516) (lf 3277089))) (node (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 121510599237829) (lf 1941613)) (node (node (lf 125905692565667) (lf 139650191573046) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833759) (lf 999919527894007962) (lf 9372022478413690945710)) (node (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 47834057990211) (lf 53332555735073) (lf 141304358887647)) (node (lf 12550824099) (lf 14027432139) (lf 131407277777095) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178a5ccc2d50ee92e5e364837d15ae1dca5cac003000e11b25c9c22b13ea08a25c8c62d0bbd2e3e3a68338971b1e5c57c483b907a20ea5c5c45b135d2e26002808916892e1e39a83f3137a0a1c27f4b85903a20ca5c1c70510ff21fc5c0c88110b52dfe37e867496fb07cc1464b7b8d8217ba5bcc05109591f9e3f38845045217c416786bf0f112dde022822096eb2d6439b4b738cde0a4a5b8c3910c76131c1e84b6f898e1d525b6c11d0be12dae25d8b69888616025b3c2d915b62d961148b63910a1fae43587ea96c322145afc86b10912d7616d877c96b716ec33a4b59800600142e24b5783a61c1a5aac26116352d4e361877296a311ac0454b4f84c2091a5a6c2670ea12d2e09b8614969304dc3084b478a2e1daa5a2c3f709fd2d0e16a8a6496831e4c3b44b3f8f261d9a59ec5c50e6d202644583130f831f044044b3b86fa2ce636785ee966f15143b94b3584b607c410d4b3388861c12598c4430e192cbe1be85f2965b1b3c2f8486f8c6a1e843a847b990de1ee23e4c7c900352cae1be84430e0a2ca642d89b7910226da593c0c905ae0c523e3c29706251ede3e380108f6b1edc3da4b2586fa124a53fc46314fd2c8e0b7817309b61364036807107ba0f5c4dc477985aa1de240bc86d102d0b261a1840106e10b1e1648013058d2c8622e84f8963f1dac3b4853115252ac62278ab0963b00d40304b1b826205a252cc2bf14b12c6620584070bbd2c5e37081350c1d2c5658a852b0d621d9a58aca7b0ece1da42968a58962728141fa4b118f0e1e2c1788a2095df0e645774b0f881a0daa586c6110dc204ea585c40d06e118a63148b0b116a189c49b4b0b8c56189445f4b098dc21cb2314c62913052c0e15e86b10d662c0a583c5b30bc52c1615e86af0d5a2c0e4eb801916030afc3b542bd8ece1da415e89d695ff258c26089528c5324f431488c495fb2bf449c862911812bf630d861d1169275e29189d695f710bc211872c95f30bb43c54af7871e183250ac6e114292bd631b860e95e706e43924af1834a0062409c86310252bbe36f860c95db19fc2ef4aeb85b62aa2574c1a300312b9e16c877495cb04541234ae38dae2832570c5df0ebe121a56fc67f0e112b762a28adb85b21dda56cc54515522b5e51c8492904321ac410481d9102207256ac44508252b2616182c115912b4e1be85ee95a316d439b4acf808a2b36044803c959712141104ac98d5a0062563c1f3054a086a562c8451102203a561c7330ced2b0604484fe957f0d041ce4abd8da61dca55dc25b0ea92ae60448292956f1aa400c4ab585761daa559c3670bbd2ac6354872e95271ab45494aaf8d9217ba541c2e115052ab6098860e955707e417b828c955315143bb4aa78ad22a96378878695470e443064aa18ee62a7e527883294bb1e2452e878a953b07040114a9b8a0e160a54cc6350e9d2a5e12d8752952b09943a94a938d5e0062548c64d0e9d2a3e36785f6951b1f9c44087fe951719445284a8987e613f2543c2bb04ae0cd2542c2b105192a0e0fc824495030da400c47e583e2096c12247bd8f7a1f9253fc55f14fb0fc427f4a7b8d66006253cc63d14ef09a43a84a758dba1e22439c87510e529ce2628a718f621d3a537c4c10ea929b6260875294d713143cd85570b5e12ac2578465084a1d3c1dc839c94d309943a84a6785ce26ca532c5410eed298e0f882570489297e22e8a5e94c30fcc27f4a5f8a2613e252ec56b14b71b940114a59857a006252bc1f104b2091a52ac7a50ea5294e3d1875294a3099c3aa4a4f910221fa526c5610961292e1bd85ee94931e943f9c25f0ea11f0e3e187f2948f1e5c3b34a4584be1d4a521c391146929061ba8a34947f099419d48158c5e1d3a3dfc7bf102928f634e8768947713343a7441f8706124c20f85ee947320844358884946f09943d78750901b21a44064a3588b612fc2564a3383e2096c1234a318f5a1d3a517c3910c76131c3088731095928b62068018945702a429c8403082219ea514c2b7003128162018a04944f116c26084aa944b178c2f0840f0d560062511c5e30bc2103c1b54a218866283a50fc6f3143b10cc0114a1b830a19f250cc6810cc1285e095863d0c21285636f802294271b5433e4a118d12197a428c88110a1283e0e28022941b1e643c34a0b822a03ca504c6c112e9281e20284fc940b10143b34a038e6a09f427c4a0182ea0a3a4ffc2fb05f2008a4fec5b90e6d27ee37187930f0d27d602b805513e927e63f689f790c6212a4fac121024626a64d4800093e70bec2b5878e93e3036c06249ef81520a324f6c28d018613e24f5c08909f127a6216802293cf047411449e58ace278e2b2802293c316ec39b49df8bca177c324810a93bb13f44edc46b13b311a400449d78a4200624eac2b51369274e15a82b3003127460ff89cf840200224e6c6770cfa069c4e5c4050031272604089b4938f1e443c549c58f221d9a4e1c3eb0031270637787d38dda008a3e4c7d30f7700443dd87c8937f1b042f847b58f6a00024dec5c107e619ea4ddc5c10b8600224dcc00100221ed443687c6936f21142f749b58d4a1a8c00c49b383e60a9414649b185b61dd24d7c391095126b61c389ab87da0d4a4d4c01b0f7221bc3e949a78fa6006a4d2c347068619d24d1c4651343119c004499f86c2122a4cec0990031) (q (ReplayFast.packedGroup 6 0x1792637c0e305151f3e00888310f9d31b62a4849298d71cd41464c6981060022633c50712893196393840b0e592e0e2218b83166d2186430886310711ee6051801880031ee40004ac395860a2a631c2ab0ed1318607580e90515317e43f870698bb065c1454c5b824217c262cc6cf0ee5315e0c2828a98ab10d40114c53871212b2628c107158d2f0e1008bc2989f0e242544c4d8ac21e3a625c4630e6d3126058809701ad034606880870189311e324875097031c14422cb811089311619c83330142035a621c87310b931061b285de987f0a4c145809b13992ade34e86768d6f1aac55b46b58d6a005c35b4b7580762dd261ec2fb138130ee36485f09873087c015884a986f04c41214c358c4e2d5a619c2db04e130c64d88775185f0b544744c2b826e092a612c01500261ae2611c45d0a3a1dac5908c1b89ee069c04d8a05003130262d9838f0c210c1605f80c3144d0c0e182801d0605301e5c189b0969316fc5a44bcd979a1dd2435c5f51093212443588850ee92fd61cd842508661ca25f7c1bf03112fae298852f00312fa6295852d0031056e0ae815b07a52eee195831b04852ede00a8017058929ae061830694bb1e643a749fb88861b0430f86830e09212e10f821b014a012a419c9110536249a3f3c40b08a11ab615d8bb6883b094c1d4c2d104510e9e3278b4c840f27ec3cc8a5d13f61e6460682070dca06dc3c385570d5a193c10381b70dca1e643c3855713f630343568c090e5614f417e82ef035627fc1678c1b17d2308c20e83a711ba2a4c1618b1f0e7e252a1d3c799181a27ec6118be918360b3c4ff820703561b940db82ef05fa1e1c29e85570d5a1074604872b074e232c54982c3163e1cfc47643a78f3230344fd8c2317d2306c16789ff040e06ac37281b705de0bf43c3853d0aae1ab420e8c090e560e9c6148a93163e02a45f743a7840e0bbc1d3825311290e9e08e8207036e1b943cc87870aae27ec60686ad18121cac30b853d05fa00741678be9092208a43f387ed1102218c4208833109617cc39f8beb0cfe2a4c05483750c2e30343b58b1f0a02029c469892f128e0e9c2e480f5044608843a68735163a12b21d3c3a9074e160220ec6170c8230244b3892311ea25fc48688bf0e562a4c129811d0d2e2fd4048822913021dac3f487ed0a0221d443187f51056212c26d8b2309b217c4037826f083a0f5c14c87c8840f27ec6118799181a008c2b582f105fe02d405f878714d6301c1038c2b177619044504bbb8f322fa4617875104d630945dd4c2f8e62193c3a8826711b6268c35380fb0bc130b639f88d2985727ec011856b017e289c613c73f11312eee5a0872f0582079a103c7990ad61e1c35f80bf144e0bfc17889fb13fe0b3c6118c0d177612c41ba8abf073a0d3439b8c27168208341038c170ea2185c32788a1114630a4448889517cf094c5f34c278d7e1a9c3878751049a099c6138afd185222445f388a298531cfc45b4c2791ea25fc49b88bf0c462f9e08e8be70bdd306e4fd87990ac2118c3c5878715c61b9401180bb017e13e427f84b10a42306a5f4c9fb0f322fa2612c6a71141308e4fd87990dba2f0454c86350f1215ac610c49f18032a743094be997d2300460fc6e5183b0be43c449fb8ad227ea60ac56b0ad2008a5f4c79917d22d043538b1f181530362638a9097d3303437286e30dae1e645f48c150ac2118c290878b004602ec05f84ff0962306e1a483f6982b2fa40548799181a1b8c37286dd182a005c011856b0f1602d405f8a6b144e14d260acbe90152303437286e3040a0b1460a8c198ad6008a60bc6410bcd30563cc86e30dca304e3c582f100452fa66068be9167d304604d801897d31a9c3ac8be8980f1c4c6034c0d8f321e1c3c485570ad215ac6028c0d0ea21d3c2638c1104c20c040db86ad8e4e1cb4356845098230814607826a981b1e643c487870ad215ac60285570c8219346048c0d181f0bf40114c0d860206dc395876517ee2fb4605c7430e8225225f6c45b17d9302638e8c0788a210243b34c0585de008a600c02313fe3002601c02305fe30062b5878a97ff130444d4bbb977612c25fec4f909f60d3c1fb486d813613f23e8c86d0fa12fee1a183f697f313344994bf7814a2a4a5f4c79911522fa45f9c74111412fa63b58b3f17ea1cfc5f58bf317d12fd656488da97e72cfc387876b0dba1afc3a784b3099a132c56488dd11b6234446c8a9306fa186c04d8bbf0a7a14fc59088d697e314fc5df4beb967e1dac5f48beb15262fbe22d80a517db13042444beb959223525f4cac911a52f9e4fc822897cb1e443c34be383a61c325f0c2170bc5206e435881a97bf1b9c3c34bdd83f21cda421c86b10852f6e4ed8736979b2f344434bd98f3a1d4a5ebc7af15312f56135875497a71ebc54a4bd18ce613fa408c86b10212e2e25f8b8a979f011410e47f190161fc25e6c9f70bdd2d16002803316892f2e3398292979300e40454bc78b662f160f88736978700cc1464bc18f261b743c34bbf892617bc5dec9f710452eee1ce8005000e0d345dcc2030e6d2ede1588300976b2e9c4024bb38c322abc5b0877696d312e45b44bb196c21dca5d7c2cf04852eb6317860e9757173c39b4ba98e162e9e4318860974b12e45d1c37d1743110c1d54b9f83ee1cda5cec45b09512e6e2d981070c66) (ReplayFast.packedGroup 6 0x1b426d4de1901613826efc0bd007937766e884fc9bb702f427e4dd983f6375e1f980089bab04e430a4dd38266090a6e8c099005a01226e7c099091937363fa88009b9704744c54dc98c622a8a6e3c69d0ed9371634e85e485bf27dc2fa42dd85be0b744d34dc387fe1142633c50f18cd37062d98ab29b7f141c44e4027804e12526dec7330c1d36ee1b385e69b730d9c2434db786c2121a6dac7531b67191c2684abd8a962b5c55e4d798a3a1d9c3b5845d1af2306a6d8c8e10d9223726d7c76b0ed21acc4eb4dad8a8a12526d5c5b30b6a25d46d4c6cf12ed369e2da85e09b4b16cc69883971445368e07481869b43362c4da82bc9b3f24b416888fe9b3b12c46cdc55f004536661cc80229b2f22946cac6c3114d364e18881d3114d36462638d209b1f1b244924d8d93061b0c4c04d8b8a462c026c4c4c707a5072e38387050396340a6c3c6410ea136162e1817b0ced360e14b80c9062536062da86a10bc935fe2d9862d0bc135f634684410e0935e615f8a59140a103c27e8d790919306e3b58767183613e2611c9b50ed121b628e876b0ece069c22e8c2310da1a7435880190136029427e848d1af710b45fd486d8a3a1dac3b381a708ba308c43680a50032281427e8d79805a337a436c1a708ba1474244848d099a103c1b68019068621b26bbc11d16cd35d636a860c9ae71b0c4d847d98fb2222a6b8cb6b114d35be491862f124935b629e8051144d35ae4938d698ed21dac29889b49acf110c36187049acb13043a7443d8a0a10f42c04d638bc6177c0d2810a9ac32c6422848178d3a205c5f587669abf04745964d5d80de26a26adc62f11452c4e4c884431275205e35985b50ed2068c0cc85e50cee19ec1b0842f16250f7e1ef88170f6d356631786411a72110c4c54d57907616026aac7f7105a2c8c1374d538d922a845b54d518b6a1a743b387690bbe10346a7c0a90a69353609d800701c2288a6a5c4931a932e145b44d479a8e251c25b89349a8f12d425c892e9a8b28e43b94d438f82222a6a0c37d177d34fe32085e09a7b191c3a74d3b83a609541884d398c5e191c49c4d3785b608aa69ac8830ee534ce219839a9a6316cc317860c9a5f1a9c2ef4d2d88be0d841a94d2b8b66177a694c2df05ba1f22693c7330489349631a8750937301c44dc4d23899a348631d874e9a2f345c298852f136a29643b44d1f85fe008a68ec97312b214fc4b34d159a2a2262417c1d3105d346e3fd88511a332c8c3304d178ece1dac15f89b49a2b226c25a889e9a2714043efc67f0ecd1f363e687de9a23235c29f88d4928b251c4a2853f128534366868d0f12ca15244ab4d0f8a8215144aa4d0d92fa258c29f897082ef05dc33c4d0b89160d042564d09884e10c41e84d0780120d342564d0585a20a6c1884c3f830a30fa681c44108761f22680c0470572087267fc0b701ad33f635b801919f70da42f24cf9837e070c0794cf7826a185267acc790ce933ce010842d19e319f442c818699df229c45189fb112d33b6060806699d7229c5f1888c99d310c41d14cdd985e3372673c2d505b623a2617c77719b630ba672ccdb11f62d4c47c4ce3932a26644c78ce18d82197a66fc0bd011533764808adb11cd1a2e34589910d12260a65fc5b5195232fa66dc2db0eed33662b684350ae6007406086fd0bfe12b266bc4350dfa335600e857499a7170c2b8c1f50e6d15b62b8801f0ad9334638b871b0ce9333e22f85c10e6d3336060806299970d641e54069818201a2664c5bd0c1928265048976998f07d439b80e70435331610e822303ea0432661c88d1983094c448468b8d061a2c4c04cbf88ba16d41b083f3091a19d442c84fd0d3e267265ec73d119532ee00380ef07ea19f265cccb70a72121a65bc48b014e121a65ac1f708c21cda654c51b195132ce02e824499630d0c1ae8cac994f000c0fb8ca6995f00540454cad8cea216435e483d81c620f2655c619118132a6272851f10b20062653c045194b087c10e81a30219326e22e83f307d613941b684869713133431d8754962b0b441298310955f23ac418c1fb106122062da845d06c221d61f9835290d31334433c6470ea9216633a819b0cf920f60cb810a906307f4004482f85a2094c08e822910572a3418848298f562c52412c619155d20660d98c9a803720c400d47cb90b21f2a3e6c8590f991d164348744901721d441547f590ea1fd23fdc88110511f6640587fa805320f401447d7907a20ba3eac83d10491d1643387448843206421040298fb200a200dc7d700351f2e3ea801a80231f2c00847cd8f9a004250dc5c314352dd601c8b74968b11ac5a24b0588d62e223d4c7a9160931f62da8c7c9877186461d4c098c623022651c64914ed30ae0fd8c2a950b07cc5424b178b7e2c5a509c5bb1425285e2df8a169943191c5b74c638f4a318a64fc265158d31461318c5097f710045fd4c9d8c921d5264dc19503d532660fc8c36992f02a429d8c95802e0b32649c3f109ed32461f8867a991f0aac5a34c8d90fe1dd2645c72708521cba644c1a10675321e1f885bb0dd219d2642c9db09ed218e1f8843690af218c42b4c838cd613f2429c87510a5320604b833498ff0d942f34c7d8d3e19d420085de98f702f41464c798d321a6c00c4c7782fa0a2a3e8c7d1003531d60cd818898e7155c3c54c718802))) (q (ReplayFast.packedGroup 6 0x3f06234873693d711ac4f54aed86aa2bb27dfc73508ce3ef602582209f770fcc27b4fb9868a1cda7dbc34d07393ed61a683a29f6702241484fb193ee221c59b4faf8e9605a27d6c57309553eae1a383709f53187c5994fa7811213f27d2c34706d93e8e1a38f249f4333b401e4f9f98c204ea7cec037006a1cda7cdc3d11ce20f4a7ccc69f06be19d421983529f2f0b847ca809913653e5612b821c9f27193c7c8c2610ea13e3e15881f305153e36340865e9c4326947104f8b91ce245c6af89109f131f041884f87848e3b541224dcd814e2c3c002804a962b0b4458a8dcd04dd3e160c2867a9ef7087c10d80a51ef53e0e0f98f8184363dfe15682af00313df60fa85b9043e086c2f085e3014a103c7bdc1a700313de606180229eef18f45284f7584ce00327b9c08101553dc62688f6f801a0f327b6c7d711113dae0e2830b003e1bea7b3c45b1ecd3da62dc85e49ecf13042434f65882202a400c4f639ebe14b45f48a931ec30acc3b44f5f8ed61d9c15a8a929ebb26d4161876a9eb704bc3074f598ad63d5e178878a9eab1e5c7a9c6f305de1e227a8c79d14f13d3e2db85b900113d365c58a431e9703040304f4983ea3d1e0fb80089e8b183c306838b026e00227a1c045008e0232744c45d1d122c827a0c4611e7f117c0044f3d806e3332286c24f04511106220850d1e09144606585110b053cee39a8243048e3ce605f80629cff0f4c73f83ce9e6f02940244f3591a2238446a861f06fa2efc799c6c111bd3cc61148f2f823a228a796c8ad11ba232c47088cf105e2332795c9e712b53ca60e887c89e4f02a404e828e9e4b103c1b64f238a921dca790c40507ed345e3d28d169e3f10041fa4ead83323ab278ec19f03d53c6e04d808a9e330b045f54f17832e061a78ac2bb01461daa789c09f066d3c4605180d69e1f02740464f0d814e012a785c5bb0c293c2610e822104ce0432783c443180d3c162a285809e071e543b34f0181aa16b277fc4cf1a413bf632787569c831ec47204efb8b761bac7524ef98dce1e2277bc0b900c53bd62a48b529de71c4c2d64ef18f463bbe267874e9ddb017c1254ec7827a070c7634ae580a22b92775c54909293ba6265879b0ea53b9e2a487769dcb14fc24a4ee386fa3a0a770c7a50ea1393631e8e4c9dbf13dc76ec4350ce93b6e37685650f1d3b660db81ea8e2f1e3c38b878a9daf2ef424b4ed5838204f20d8c873100106b60d881ad062137162da8dc49da71e6454c4ed185620882767c7ad15313b360e98ecb88861c2a31cc6390c1d3b260c182929d8f06ec33b4ec5838a0c22761c18305f20a4a2a5c18905210b5e12782d700ae08aa1bcc54b06f2124a3e3c24f05a21f1a760c63d0ea93afe3a9874f0c9209aa75ec6c314313aee09d86149d7306ec0c44eb788ba123275ac21f062e0882759c7f104593ac618f85aa9b07015c24a42d385a6360a757c7971621024e18a809306213ab613d81869d5715443c54ea98a7e2da2753c12d05d20922752c1830ced3a8e16c82289d43030c05e828e9d3f131474ec7b11529294e2628a529d37059c0b581b503d53a662d687470b513a5e0e98b149d2b0df45bd4b85964a2e145b54e938c1e1854748c63b07353a3e1738e8d8f3a1e2a745c6510ea93a2621684fc9d0f02ec1804e29897a38a2742c6a10d3e0062741c4971d032ef42f943ad958a0eb273fc34b084a0e8a4d4c381070626a273ec2c105860062516c7690ece0b041618a2c9cf71da43b385e101522ba273cc40f0ecd39de436851d0ed61d9c15982b51ceb103c00c4e73810213f2738c341074539be1468199052539b614d882e9cd72df414881bd18e939a608385e09ccf07fc0044c9b88ba38c42898dd109f2326c27e4e398a4e1d9c3b581a71c72006420585a70b620ca4732c0b701a938e605080a51c71398e12d8a33048600ac17a80629cc30bdc1454e5f8d421a7c10d821f1cbb029400c4e5b8806006272cc2ff00c535d62dd8d749caf096c1214e55908a1c1a729c0b900c139462de8e4f8b7e0022726c13104c2059a725c489091602a45404e499a0228a2723c5d90bb6104a678c73319e139162568431157d390e2198abe9c83132c5224b9186d22e4271fc54912b138f60f1872a9c771ec45224e398f46149c24785b10b56109c203874f0786114a71bc1a7058938d65f6848b0a4a38ce1d9834106d938c622e8513091138be12687529c5b133c69e4829905214b45804e2b8ab215540114a7b8d6229ea714c45b091137262d98dc8935f24945c5891c89931324289845d1b71130e26189ae9c4f18d43aa4e25804600246e9c1fb1ba5045e08b85f09c470d0c710c40106d9387e6e8848c9b8318c46e04e1d86fa0eaa70dc7c1107d207640e83aa9c33117428e84889c2f110c45a4e158bc21794323836a9c27116c22e8d0c9c230d9c2454e0f8c2e1d52706cba70e11207640e880e9c1716d4704c8310e6d381e2608e058c5e1d52701c63b1545380602c82449bff0b5469dc2971a7537f616a87769bf7109422a4df999be13f26fbcdd117d937d63d288949be713346dc4df197da37445904ddb9bb613da6f7c6950bbd37b62f28deb907a19ea6f1c46b0f9b07f439b40cd8a12378a057c5830b0202bc06684410f99025625c844316d202542c34de9887e1a143824de783f637962e187369bc7) (q (ReplayFast.packedGroup 6 0x91a38dc021003e006404683f10e3607b435a81a88e371c8c38d81a894530ae45144e7597da3d9c0528e749387270c27c513988ba2c844e1c4f70102270a89bc7310cfa21646d1513588d60022899c261001944c62608b9c98ef0acc63b512f8ca2133413087549ccb16c473285a6a25b3cec0948008a25729ec2eb80a5091d2b2658f8ac91e3144a6266864d14b93c663b48f190ecd449e17e907aa24b03ec2f14bb18d9e2ec459651238d3e18bc698860f210e03a433e512181f2086a88fc76b15921d9a699c60f1a66184288ec45b113506060c08022a237066c3b451198c2a183c318839aa22f1bcc3c44cfba22e0b041618cfaa22f1cd4110911108f629ec3b651158e4216aa889c29101760232888c735008e0882887c2a9054e0062886c63115ed442e39885e506d211e4884c9d30ed9441e3b58767056a29ea55bc731156d1f261eb87c899f71cc400c8a7b19f544163988a1b0cee27540d384050d793d8e1598bea8f4f1e9c7b151038e621bc43c784310c2944061708242a1ff023400c80bb056643f60bc828aa1f71ce487cc73d11b543de3c4878b037e315287ac285212943ce36c86db00453c3e148828b01763c3a878c28b051a05f4877c081003118de31b86df21db0e3c30950eb8a3e146c00c50e98a7e2c92873c1a30221439673e876921c7069411050e18a7a1e2a86fc7891f32092a86ecbeb0d75436e398840f0822123286cc1071cd2178c86bc40f1ef543564cc82d91251434e479811d12e943462dc85b3027d433e16c822a979b1b2430f8bcca19b16ac2d7840908a5432e5bd89f9045543262ab8c730f0e0bec51084a9095e431e2338060981b1eb460650c58346430e05482caa183069c0d282229edf18ec7b750bf936a19da85ec2b5056609e400c89d707d613ea779c7111de53efe12386111f7e183a85dc107043d42e66218704a16f10bc23184ff149a13dc85ac09d207142ce015806098f7030c63d50b185b20b6c4958c9f122942be3998611199242b60e1813aa15714942948018a15307f40018a3304b600ac65250a789722c92852c77b16c217c2851c6c91fb630ea850c51b09f9427e16c877aa13b0614784509b8cf619d40df8186a133019406250978cea425c33c4cf58dae33d433c8789212f170c84ac1bd030d424e0f8825b0439424629085231cfa308a7aecf5d0ecd36863d28da0a11f1a9c6208e7aa11b0d9c6dc85df0bc632dc2088af0a11727dc44386c9166d422608e86230be53bf613487af1df92ef65de84989bbf1ccc39880c11bbd421e215834907e942161f580190a3201ec27c50838c7a183a840c05d049541fe07d8cf8a0fb0014031507b8de61e3a81cc0b9207141e604f80d4a0ef1a0c46f5071818641c283ac62d0c1d41ce318860ea0e302ec27c506f81020a42836c38d095141ae36788dea0d3030c82850678dc61e1a832c05b0011418e05f803c82bf057c00650618846370a82fc4530b4d41765d38706a0b7159c01150598192340a82bc4c71f4541560958166a0a7131425450518a9e008a827c6cf1fa141363798022a0970fcc1cd504988060fda823c4b50a7e1602822c7411219410e1278255115d410646788cd05363cb281fc0bf060140f627f84f7013a022a81dc0130a7540e6019808a97431e2c7df878686af18941ab84bb174140de30d8619127940d616888929e67238479988dc98cf17bc30e86191189142e63389470a1625921ddc3b50776104a819d03109fe13dc04e84090a7540c621183ff08a940be16484ff09ee0274206853aa05b04b4121502b814a0b32814c261052603a409e502781823e62812c2fd2039408e17882fb12560a5c48a50218ad2407e3768786a03b1bbc3c4481d896a18641be835708862074592501b838a1be280cc3cf07a2101c1b84fcb836e05a27dfc0bf1441303e17f8c0e9f33070c0114da580be12aa1f0c5c107c132ce22d8fbe8def18bc6d246f583fa32ca29bc6f500421bda299c533002a14da1f0c3e11f31398e0fc8e629b4b37246d24cb1868e32c265dc7331975342e22f8d0a97231aa45c84cf3886a33ca683c7311a0d3a5630f8e949f0b1b3c3ba4cf78b7e33da785c5c31f093a9e3738f0a84bb09747534e6183f23982696c5b71a59368e0dd8da29f4710ac7e545d18ba23e8a756c0ef1d593c5e0718f169ca700cc7295017879e10941e94af795ee008a77bc0331ded4056155876aa0270b6c114501180060404425500f868a116c1b5480f86fa0eac4db880ea01b07fc39b500b8f4a1d9a804c45b0e6d401e2a085070b010d3e1a783f4a00b15145a9500383f20bdc1215001800601227ffc1f1109630e40018f869ffb190451b4d678c56359a7fdc29b1d2d3fe65f6802b144d3fde16c850c9feb03ac09d4eb39d66213a7f9c79d0e9d3fc6071810c9fdf0ac43b64fed830a19da526c46314993fae09482429fd30b441154fe785ce1e227f1c0031fc53f963cb8ab49fc703844254af58dba2bd27f0c48f0912117c1b64fdf952a01227eec00500913f6e5b0877a9fb3044c0794fd783e2395a7eac46317b936b625a8dac9fa70384086468f8d1e1eda7e8c2d90c3a047442485f09f9f1b0c6468c349f9b150456d4fcb86920e727e4c6970ecd2b76410888515b93f1e2a48b2499630d846584f29839a3ca27e2c62f0ea13f0e18480e90525) (ReplayFast.packedGroup 6 0x1222900c1fb2402011c07e8018a41f0264045520b8e36482c5c29219241d062e009818aa437190490b521988ba007c010830b242316e49085217a3b6485639e921391ba235446c88e511c2422c902521183f61cda907c01f0e362e14003800306da00540458e88965f258c4c78b2f1281482e5c2845d0e36007c001856509ee3a24217808b0132482a906c3c50911482e22e84890e8e1e1a904ce95240f21144fd520591ba235446f8e9511a146ae30a80eb0e6d2e1600391ab0b72176c5c283e31c2947ee460890f124a34ec46e50d3a1a622f28fcc46309512e168d585db0b721c6c010801f000e000c8fc830b060e07ec8fd8e15002a005c04584fb0a7a157c2a784350cea062c07981152016191c320861723b6475468a8b850e76480e4a68bb112952e165c28962a40328a48ffc257043547f61e283b3095147ee0fd85db0b7200840038c870c6204dc1b580f3002e062a8fcd1ab0bb616e438d801f000e000c8d491f78116005470a51ab8e36008400f800700060dc4164836f002a0f1404591a906160c1c52287a5236d46a62b284fa8e3707fc8d5845d13fa46ac74482790eda117438d8007059e185c326863506da100478591a909ee14f42af88ab115247ac5af91f38e72474a8f4d0fb23d147ae4428776a3a726044ac897f167624da8dec9810d9e25fa8d5c71b000e1934320836ea353159437191a88e3707fc8d5845d13fa07fc8d5845d23763a2413c876d01020a1438d800323d6157c216854f1e1647cc1e2865106c6122400c91bd23a547d608e8bb0a3e7194c8ed90fb2243099c89051db927e476c4cb51f184ce086a8f7c739130d47b639c8982a3d746ac22e8e8904f202041428007000613dc1f1836d00320f14328848923a603f402451e9930a479e3a088e2a3cb047485251e3933625842a2897aa36346c44ac51e192ea15144ad51df9332257c2a28978a3a700840d481ed193e01228ddc5bf0e6d46ae38d81ff000e0b3c30b91bb0b72191c2ed862f06d646ac200853d0abe153c78591d30eda09dc0798d15022a476445188ab0d921dec4428b5f165a17d449d91dd86fa25728e9c53d0c8e18bc8e951db933625844c9897b131a422c74a51d992be475e4cc898b1322471c3678bbe970b25f44a08953131e143c5c251d59332262c5d88990a3a722a468a82cf236622ac3bb888523a320848e6d1cd0925473e67788a4a39b228c8e5c37d112d471e4c5837d1279470e0a080f2a3771c6c0ff8007059e185c1b882c906de005c2038f0b076618ec32891b90a7a46ec39891b5237e3fbc3b6811304ee03cc08a91c12386471c8e4c981176225fa8e3d0a3238b252c3a188dca387262c4c886cf214947064c3874111c946fe4c2873f12a146ee27e8279237546f60738736a3771db48db51b99e1614dc21b51aba372176c2dc871b03fe001c1b591ab08023c2c27d8537050a180407951b98b7207fc62551b18a8a25ca38dc1ff0042001c17b85650e3616e432385db0c5e192439b814108ba03cc1b58285080213ea38dc56523620b9c0ff800323723a2422e828504f2020427b873707c610bc0738fa50f0e194438d51b98aca46c48dbc8a9236b1ce439d8948a3671cec4a151b1a35e0f8c88451af89f609e43b651ad91d623ec47c88f713f623ca8d5c5db0b7207fc003836b0802101c27d8437050a0e7c30180f2a35313dc22e837106de101c1d98436a34f0ad400c51a58782101c1b551a383e637428d0c1f30cee1a6463c906f9efe41ba8cfc0bf01720a4a8cec1c10611466e28f8beca333190c5594fbb88d23eea8cbc10704c6088a8cac853108d464e39885b3095a12ac2188fb6a323101c20685b08d5f0b0435787689da307cc768518f88ba3a245fd84fca31b3d24110518b8a3a11746d787670d3a29ec04d80a51d1213f45fd848ca3131cac39281b3032a19140f3505581f241528c3c6e70f1d46167a48736a3071ccc10f51818b6618cc07d8a22a2ff07dc0fa917295db2e9c409870515da0eaa82cd059062945f62d986330c1d26e603689b88c7f0e4431f510d8b6644328bdc5b30c6242328b7c0bd03f20a4c63d8199031145ae2b5856922f204e48b7873303f645aa8b7c139049645bc2538cf6a2f307f4011813921010afe15f8a7aa0db12fc836517781ae0ce28bac48b196e01222c8c5910b16121a876c6f121d918e636e8638a2e70e5c004517180be41328b7ceed21024134728916ba2d60022776c2ff1dd945b617982f5004545ae1cb8614a2d30b841465167886a030c507516580ba119c258516385d60ba401151618dd61ba401151438e5a1c940d081e6934315ac02f82ff003a30ac3059143134212c28afc3f3213545760f88259186d456e0f882590e454176341905ca2b3008c17e8f990f1d455e0b48167033a07aa8aac6ed0f1d454e00c8369090d45462de8008a29f012c009810ca29b06740f4463f8c7e184a8a5c42507354526080821ea28f04e417e8242a09b1bc48264e47843e08746528e47145145160848f7b0bc9450e60a84650961421617b878e9543154c8424585954216128a0c0eb01ca059289fc1f5001144f620887a5227a0cdc051801903360a3c1458c490162080428b808ca27b10440d08019013a3c9c14681b303fe07a434b81888f7309a4199833503be1ee289dcc1f0f121b8c01147238262)))) (q (q (ReplayFast.packedGroup 6 0x425c1b6523f88ba13dc27c8e23241e483218cc6430f9a48e4919845d004207140de81b71c8e269471083eb00120f141d983c30912483c022802b00862c8451a8019247e15d4328810f03520c6473287a3252d0c663d88318a47f01140db81bd05de1e0c3b392970ca2043a91cc2c92416391c01189db09ee33cc21a8fab212f005c84b5231802e426a723c1c502ee425a3e6c6431c8e1f34918876d05660ad400c840106be4912918c6431c8e1f3491883612486463a918c6431c8e176c3e692392506173416786170c8218bc324864725423e9c91f8bdb001211a4011925f0a9e14f42af9277244648c48ed888510b62d7c958d1cf24dd4a465b08f8497b707e45ed526783a61b043418e54a4bf27ac93884f6a47300840de81b713b62fec7d384fd001209e4040835f252147de011842d1f4f11ac7d347cd8f9a47dc3b3831b0ed947de3e692831c8e176c32191f725120d8422e836706d21904317925f061600840048bfb08a60e749579267256215d426587b124714ac65f684c1005612b2933c62f24ce44c4265921aa4bf18bc22e82e91c92390490d84c11b36497a957ca2916ef07dc5bb4e4983e2095c724821aa55b1cec45452aba4ee1ddc442888716be2e9c95491ad0e7625344a58d5f116d4aa64c988fd131a357c4635277a4ee266a953ce5309614a96111920f09f93e2e4878f8b11614a7e94f89529d630c8475852a188020d0c1b5527f921e1b2448951f78f9a391c32182ef0b9a276c8fb4f2b91de3cac45c526f92f225d44bb88f3247622f28fbd28313c649ba3e6d2831c8e173432191f706060c1c01089db17f649fc3b684fd01361f34045527fa3ee190c4ed83031c8e173493f83610f9a002294bc04500860b1c948c1a9003149fe948928323ee0c1c0e083031c8e176c16786410c5e191c94b92a124fe1cec94e52a38e7a2352950c25b25254a7e4a084b712c54a764a9892f129e250c4a5929b86fa2f3294cc995128226644b1898f06fa1b045df529783820c0c2a6921d146649f294ac04100794a4e0f88c39048d4a4694191f7060e00845fd864319094a3e5b08b38a51b26543418998a3ef391c2e6864323ee0d8422e918f0e6e4a2e01c8008a3ef47dc3c18767251322a4943c73b11314a1648e8919124a3a544945283803e2fec9055281852e09c293ed27d24ff25443a188e2a4fb1cf493c527b8e76241293cc73b11a549de39d8952a3ef190c8fb89db09f213dc05d8bfb24e7008418051f79c8e176c2e6864305fe49bc234846b24e247dc27d526f8e6e13e427b803924e1391e723926f0c86463c044828324e549d622e8736a4e711748df527186860022937ce47246649448c78767241e1d1c70c526da2e612b2935c1f1043d49a6004802b1f0d499e22e926509f541ae83588dca4cb483c244526380560022662ccc523d1498671184f6a4bf12ac5ce802300ba0e4c004525d808a002292dc3b324a9496602e8008a4af2fec27b525586820e6a929c9930d9e2632928c8a9249f1ce4450524d994a47a2925c3c3080e1142924c10f03513aee31e8ebaa48f12ec4ab524593b613f4921c089001149061418736a47704744df4e479c8e4866164864313b613f40448283237f00241a387369c8f0b2490586432476391c8df900b060d46fe164920b247d391e164920b243249041858307248632bc907825f0ca246fc87d81f11c8d490e16489dca4830b2491fc023247b15946424319863216c291dc2c90c86276c27e91b7003a32bc31d8b751e361db2907c02d241d48e63a9831f0b61487600e8021046e12842ba4caf86de0dcc0028caea4330f0c2038372970b005400b82ca8e370ecc1a0836e8c871c6c321923300462e1491c921d243148e62dc85db245d48665c2871b0c8648cc011918f04f21db422e808103fe06dc0de81c523d246ec00391af243244843298363003203f40d452198c9a1cac203836ca35f1d246634b858e36190c9198023036e06f40e28a9d08ba001c8d785b90bb60d9c33b80f324322fec0fa81fb231e13dc5c2809b012e1db491a8cf70c8219243a3874d067648de454873d208148d624f839aa467030c05d8b20a457074c491423785d208dc3d98752a43311740019219231d1a2e345922b13093c1e42085c9121a260c47a898112e624dc3618f0690832104918ca4f0eed46be8d7921d8b8648828d7c01d0c8611740038003231e022c9078015241a0db2321c71b000e48748d785b90bb627fc9178023010e030c27d8bfb07d606141b586770c62190c37e522f83fe0704916c17f01e548a617d8022a35f48740ff871b000e0dc4164836f002e46bc0618023153a05fc32891b71fde48a47ec522b93261a044cb52298e621db413c84fca35f46bc8db5227917e25fc4c088f51f0a48965b08d5ea43f2534476891b1292253c4a588b70d863f4290ec0070006487439885cd06e20b2400a8df909ed487638d921d0c8e487a911c7770eea477c36491e0a44307140de8676a43f1c6c90e83c5000e0dc4164920b002a2e1400b8003011613ec90f84fd08c615d432881131d3a0c0c54b87a3236d47be8f7899aa43f000c04584fb0f061d9c8db521d800e0dbc1b585b90bb600542008b85970a482e06180bb09f52e160018023153a022c0de84fd0e6a03ca38dc71b170a482c1e2801f08ba000c7449219a41e) (q (ReplayFast.packedGroup 6 0x173418c840d0476138c061822f06b60d8460292c124b6153c28c858b0a2e16240118019037a06dc0d4927d152e28a4181525b8c5e030c2ba802124b60c1c5e2921b16071e9458152c18186138c2a692c313ae4b04970cbc525bb226496dc743111d4b564a9874311c94b0e29d80a7015249f45e2822304ca0c0a54fca9f16d548c628c80189923030c2af8a9d0046071430a4c05846e08bc1b08007000a08ec18c84e30b9a1e0c2b28737181e080c5169288845f08ec061831909c608dc2ed85cd1922144c1b3848508fe1474117862f180a15d490d925b04b649aa602c0c30abe1cdc1ce9231095908be18c8c9108fe08dc11d80c309c617343c185650c921d4c6028737045e4b0a960c30306162c0c52c8323037a06a211dc3190476001423492c0a59f096c7ff52c9927e25844c689972536266a91cc94d12a63e144a54c93814e02a4110423b846e176c18c840d192211742898367090a11fc28e9239192618bc964830324b608ec1ce84a924354b26317836708ba176c16792c9243612a41ba92cf127e26344cb8bcd13354b3e965873d11c223745e688d0a5971cf447252c99c924b3a92dc01f24b54abe12c926aa4730c64648851f046e11742e692331c121cdc5e484ff17f610bc01087870f3a0c0290ed20511c1465e4c9893f12c2263474a89969d6b28a48cb4e47838a1e1a649c641046d324611b85db0b9a0c642068e14863f0c7c19085ae84773ad411d913e8e3703cc004423b83ee3ad211bc319047608dc06184e51c8e1c6c62a89a48e3708ec18c823709ca391c0618c9321d6324428e85130e36103490e8575060e002421a86791e2e4abc8f4521d8186278a649c40d16163eac0039238846f1c6c11d8319081a38cc64983c507864b2422e85130a3e121428e90eb06b2487432682372596007c00e80bf01764ad46c28009007a07dc8f452cba1d6117418581c51b0a4b5211bd2cb0ca218ec11b81c5256a0c1c64883f11062097c76a84ff2072091a11bc8631b0a008c9108e47001208dc96d52cb9bce4b2a648c17b0046170c64852d5a5ba0c2a965c0bf017600240fe803ca43b0c6411d8c9325920d641e183c5081a38cc90e92d505e20bbc96552d588ba4b54328863b25c207143c083010ea602ec13584ff19a619b4971ccb500114b86875851d1b0a1e1c3a48009194e48da96fc29725894b769108e470012019c96dc73309da00f214ec29d0536233a96cc03d00114b5617f82fd25971f4c4318022a5930b24585800508d24aea90ecae30475324e20692c906e51c6e11d83190e36030c272855f1c8e008a38dc46306321034719871b078a12a238dc463081a0dcc23f84a884770c642068e330e361174289848508fe14748758c932596030c90e85750042109c21a830706164b1c12f8a45063608ec1ac8831043a47a211dcfa50e6e07c411d861521f6476a90ed2cb01860c64649871b21d6147423f84850a2611742068e330abe2a742568023038a4b5490e830325b20d648f48f4904ca28a410e52d99c663e941b686150e6e00140038653040609a496bc1031452088a96ad2cb0abe030c18c840d1c661c6c22e847f095a008c0e285132496324c875864d258e3e9493a823d06054b2e64983190e3643ac28e847f090a144c20692cb06b2193432891e9259e09945148ca725a7088c968c0fd00114b3e18192cd8f662a5a965c319081a1c6c964c45d1c460db400292baa58f1ebc71e525b80420c2a649c3190e361474875847f0a2611742068c9301861e0c3c285610aca496c54e924b00461d4c0de81b705fa0bbc39592c7000a001c1ac83470e6e185410182670ca54b1e1b686510c764b0c2e280e703520a5492792c5922a23f4495898d132e20bc46352c38e6e4b0c65a826aa58700240fa826a99271c6c22e831919260014960c3432575324e38d845d24660c64875851d08fe147c206836d076647e464992c10c9a194431d92c30f3a1e1c21784ff16ea022a961c30103da20c439b85c516b203b407880e700c606a451982c6a58348cc01152bb8c8613fa919c01f01762fec27f4c9386321c6c28f845d004200745fd84ff011618ec5ba471b86321034164871b16163eac1b9800508d20f1432191b70a2e13fc0618c93246615d4010830706164ade3d28a44a46712b439b9231847a2c72649c469000e00143c18565181e1da43e6ce7d1771190e04e80bb01150c6632187cd0632324c2e6922124620d8491992c1257948c6649864725760c643e692a1256d48667bf82209927486491983192576324c8fb87cd0c864acc91852c1a3ee0022918ce23256d324e90c845d06321f3432181c5037a488464992310e6602241f58e2305220f147bf84890086006415991e8a57f1cf447052bd93d6002295dc6430f9a0c6495cc9eb1f76002290cd21906314ade8b39230a56b193431d86fca46319d433c8731050a13f2649c1c5134a002218cd23124661f3418c85cd2442190c1b092392442324c00452318f9a0c642e692210c8648c4941c0c3247333cc01152318f9a0c642e686431f76191c7104c9388d6324c011520d8176002423584f89c434a84918836a86330c6432187cd247248cc22e923f250600140118e89086a483c9068e20a507190c3e692392466117494192b386b20022941ce2309fa022c00a8013212f3e9484d4e219c42) (ReplayFast.packedGroup 6 0x4e3447188310f894e3641890418e7a41029c5c92505a223da9c4c2d111294cfe48a873d11994b7e3778022a27f32d489f52478d9646da755c90d0e7e2412365c6470b9a2c3c95085db1c2a005420f873708d61b2c93e4d479a8e24c492389428f8b4b7c49547bda67e2632365c0151f7a2e14132884a883f1cd427e8ddb1791052e3cd8eaa8017074c08e8253083a1fb43f787eb0f7a27dc3ea880302962c9c005841f0be21f1436587d0a70f1f0469d53858d922e6220ec11d08392e8e9648c4d08660e72150c98d12c2265c4bd8ba3127d0a7614e82a111994e0e6a18b98a703118c2a684f6a6ff37f46c78772a60b4aa45b09304a48325d4485924112412cf63bb8b3d0d9e4dca9bec4ab26f710c41ce53798e7a23729b5c6830e0d3396672936b12214dde2359354a6eb00cc0045077a0ee23826cfcd9f122d4dce48782d512494dbe060936ea6e30b64480536f817213ea9b4c55326d213ea9b6d3390ee54dae5a98912a643462433b5023a6422e64811890aa6d302c42d64edf87e23b7a9b3c1d703511c6e0c0871a9dbb0fc476e53658a8a241a6c7cd8f12514d8e0f8825904353886950836b1c4219d433d933b002a000c99e801f0df94d8604d8bc8a62f4d7c2a9931709f14d7e1f8854f09ed1c6e33b8f990e354d767cc8248a3bb262449d8b1323ba0eaa9adc4f909fa15945fd535992ea2b4c49a535791a223645d188dca6ab008c9a78008a65f1e3c99784fa85430a844804e1d91d623cc47784431c39320604d8c80a6a7241c477891d05a23caa9a8c8eb164a23da70ec8eb1c3a23da9a7c7350266092a9a6c94b1286251c853892ea6971cd467c89da9e2702947895349a676008a9a3cbfb265e15943c6534592520b4447d5341a68223b2915d22b117d26a60118cf70011048e091805513514d0e2e19262a6830b4448d533f8a1e25d299ec08b030210d427d533b8cea06fc33d5339a6721b2447d8cdb12254ce64878cdb11ed4c6633c8021030d4c5e00e86fd262d48fe27b83f1091248fc98c9337803a1bf299ac10304354cce39c88f4a6630764199530f8e7a2362117c22f231e4c3c244532f885e2fea828c55320a14cb6117918f0912159c907532b92020b6447353298fb209ba993d26309594c962e181810ced4c8e2e1817b0cf54c5e03d8085262e0062990c92d123a2cdc490531f80324c760218008a63713dc98784fca63313e44ce802d262f3614004531592ba25dc59e8aa8a627090c004813300454c4616d88eca61f02f4907530d8272092a712c55f0ac61bd4712530b922a0b6c47e5305922a26344c988fd0d9e26c2980c90d05aa248a97ece2306da103427b52ef922a0b5449552418d9e2e6259ec91105aa249a560c51d16150c660ee872a846f144c585422f89ee48fc00f8bfa82bb0c64206822f158211a41a1834718aa48cc0ae85db06c22f7459e823700264bbc011830918c614ec2a79240a5e346fc3ba8b6125e146fe8df86c90d862622978c775110e2e9c385898b127a2b4c4af51bf93161b3c4c8423793ae0064053921924f905761178ac118aa11a4919834706820d0c0038005063210349808513090a11fc28e8359046e2cf40ae802325fe4bc48ed91bf03e643ea978cbdd1d761cdc21a92fc82bb07140e082e30c2a1ecc32992f102ba1d4a978d21923d108de1178ac108d20d1c18c930117ba43ac2428c5524660d041a180070c9e4bc49828309054e08dc973810f2613099410e423786324c04875822f158211a41a38bdd18aa48cc1a1834125e24c1418481e3000e001411b91bea60b193c0db873725ce08da978c2f925e24bd4506842900454c061178ac118aa11a4919834706860c6420683730ca211a459e9301260a46da983c54f086d4c165ee8c6305660c2497c92e70e6d4c064eb91b6967b11a497a9240958308bc18c840d25f62cf456085cd0bb618bc3248e1508ba43ac976928295832cf418c840d25f608bc719837106da117428e90eb078618ec0be930125061ccc2e18ac109da0a447bf91e8a6070bcc0114ac18cf2071495a843515820022980c2f905f6218c0114b3d863210341178b3d0b9a176c70a845d25d14bfe6cd9130a5fb0a0c27f52ed85f20b9c0f692ec967b0c64206822f06e20db422e84850a3a43ac31d91e903e6486407e8b3ca5cf07cc97352fb8c8219341b652f9837a06dc0d4454b85e607e42a552f789fe027429d4c55868e0d0c234867b2442269414284ff0186315297ac2f913c5490692084fea5e705f433d52f185f20bec01185650dc610da977c1b725db08dc39b52eb861248ce0619232a5d3274439b52e783fe043a972c7330b864b62431c5650dda218a964c56123f148660f99218a50748840be8f478cee19ec1f886fc861702fc0114237850209d40d4422f8632103416782370b9a176c11792211e8e4a0c320862f0c8e385422e851d25820c2c1828c0525874a6c39e92c8a537239447088dd11a24a6c46a52c188ba3822941c007250608ea95dc4e50cea10d437e5023966e241a7a3c22f046e173491085db0632103495d823b0c8218bc3248e1508ba147c28e87371062301481182f11e8d408e18090410e7a408c9625041a082238a95dc4e50f0a19d292dc21b044607dc0254f47979229f4011423b88d208ea602c73719a63d1a11dc00507e64aea117c2370bb6))) (q (q (ReplayFast.packedGroup 6 0x4d444774d85830a0a4a62ec23702ba07cc6c28ee3081a12148758f7f18ba4862913c8f512460b64913538f83e61cda9c3d1bb00113b8e6c2845d046e3b8c7f792509dc707cc9d04d859b0a2c2c3238b0e9b0b3b8c1e2836f0bb608dc0ae8d851f4e07cc3a6884a824f008c09390449dc708dc7f78ee3236d4e0607a85c8a65f13c4149523f92b622e448e895d209e23ba8d9c94b116e246c4a6904f11d942c6043855309f53b8e11b815d1b0a3e9c7f781f30c2e17342ed86410c5e19243238e15193e00542038fbd21623b8c71287b3152e1cdc93b846323b646a699e923f0e760b6448d4ee39fde07cc5d187371a8e4e044ed91a901e604549c387e500a246cc4c689611dc624fa8d9cd470e7646cc4a58ee3125d46a613f817f265e46a482d5387828203a467c829309e21e3a9c0cfa71c4942c67d38fef1c4a4e041cf814b0a6e4c1c64f8fa703e649dc99e9387247e0b64858873b12354e1e3f2825b26de4c4a99ed277237e4a743ba873b110a2d7c8cb523f91da48b639d88fc90d7249c49d898912ba23e41be886aa08b48b40114e259e160022710c67526761bf26c2c1f308020b247bf85db05162df490c8089133a05e4938423782ba17e4365823715821d9c3b687470e921e843d187a5052a38845db837106da117470c822f0ca218ec98d80a5247e10b400c853d1b0a4ed4796904519ce4dfc3a0888b130622fc9c389229b0b389466b85751b0a20c40608f869c4308dc3658ac10ece1d1c3b68e7d0802388422e931b1c31388611b86cb15821db41618e7d0802107c16082950ece1e943d087490bf205741b786510c76388499e873726364e4c8c1533d8c7619449da86170e624cf498cd21f0e7e4c569809226a48f22f4490882f11e5388620f8e20846f1b2c923823723d218ec711836d002a103420f863d08ba4ee4241874d237632926e9d36f00c508de11b924708ba1b2c2fc8dd30c9a4bec7118015002e10349dc84c109ee13f46ed8cdf0aea000c5ba80210db24efa66ac02119a947869c79023262a337436791e09ba708dc92386cb0bf2374c711836d002a005c206845d2772130427b84fd1bb6335c66f857500064c645ba53bf830e19e29dcc45d25a74c6c2444dd38d9647a49dc924706c6194436582651452329c6e9848525a643aa6e9d247078a11742448dd3275d4ee636591e90bf208dc3658651078a1ecc54b83c3249e4eb64c68985132e231c49588fd27471b247e8538fa60a22145af8f8b0e724eda6e9d24706c60f1422e8489008e006402283b3046e1b2c2fc923f1ba6334c9934dd38012335c6c243c3a74e266a11bd24708ba1b2c11b84cb1c620f0c31d8dd2a62f04e412143c3a48e132c71886cb046e11741e1864d1ba50f0e92384cb1c621b2c11b845d0786374e711931a8787491c36585f90ca24efc1e18e41277647021e1d3bf0ca20f0c92384cb1c621b2c11b85f902ba470498b8043013e16c42d487490a9e154c01180091ba64eea98bc6cb248e132c7188237275e17e43658651277e470492383630786132c718823708ba057491f931726be14f4011938f19ba4ee444287eb275a4e8a9c7c4cb271e38246e9873324d14efe92384cb1c62011422e86cb046e4e649d7533d8c76193499d8b7f0cea426c33d846b256a007c99e53b791ea0b6c9134e219cae3f4c7ff46cb8b9a1b2c710845d0a3a462c3b683690e6e1d1c73e8489014a00bc02452c191f622bc69d88e89c431b2c32386490c5e19042ed85cd0bf205741aa86171c2a2c3c9508015002e402c71087670eda107c3d18295058a312c6a392c1276a4edc485890f12263e2c8458906a76f46fc618888511161f048ee898b1182249474b88f6a3bb20445af926f23ba2ce459693b7277b471c4af53b796be204470e933f023a0df445c53b5922e263c4cc88c9125a20bc47f52c18fca395c0289039022a13ec29e9299237e1dcc442882116be12542f8895a8d97192431786410b9a17e436593b725824ed49ddd38d277324544c68997118e238c47e930b023a1b244d8825116c92ca639e88d111c2237446c88df165227ea9dbc45d230921ae16c886aa76b4b2c4cd53b3a71a22a29d8d30513354ebe22e931b231e2fec00f920ea75b1cf446e93ab915a233c20e88caa753249c47c8989105e230a5bfd33b1dbe2dfa3e2d1db274e46fc3e29022a74f245c4c78999119224b473688fea743173439b539999a600229c7c7491cc91f16442888716be2e9c95845f982ba4e3c3e2862f0c76388c1b6836f002a103422e841f26361cdc24485f927314e3e3c8886d0ece1da42068b0b13ae068c2e68e148f8b057492387c527420f149c78bd9274b09948f453a3a08a23329d0c45d1c460db497e8015081a42842b385652636337c011848916ea1bbc9ccc7470f114e3e3e2815d248e4e649c791e8a73f25fc9cec74111b94e6e3a48788a7331e6438b8a5b8f12159c2b28a5aa71f11749c78e2306da194c00a840d170a099c20f931b04394e3e454865108ba4e449c78485272a4e6439c897ea73347b439c9397917e248c73688f4a72b07c412d926b0e6e4e4e0738ca4a7231ce4486538f878a11741178489227f334c92e47c5a48e1f1445485db06d21e7489f938d8e7a223a99fc93b247622d289fca9504ca28a424182228f8b491c22e85cd0e6e1924320913f267e) (ReplayFast.packedGroup 6 0x75c5228337027e06640e3486b8c923b7c4354069831a138c206815d0c82193432792fb06e6001423f84850a3a296c03485631a1647a49ca806094b71e6452d4069831a1904206864d06e6144c28e90eb090a11fc97d80050c9e18d427384e30a7a057430b93e327ca47a49ca806917a63f6a9f2d2991cdd4f8e0c68641081a19341b985130a3a43ac242864f1f4a4bec31a84e509c6057430b89a5137a3b7466886bf0e3205f40cc81970aea02dc19b91e9272a088c12688ab27c3408c44287eb16be4d4c9ad93c8a7b725ec9eac73912e54f2648188b5127223ac20e8918a6b72b4c4515349837e06ec30a532d8aca159c88b802294030acc50052ab90762da213fc1ff02f20a4a0c6c27f000a11a41a183470542063427b51158ca647a43f28eba99df022c9078f1b00263c22657c4cb22290a863b684fd1bb61cdc13e8f1a831b32bc13f8343068e3174234800502ba4d240c685650ace008c67782a106b246da902cc35118d0a869ad8cdf002a15840a583550c2e0dcc99684b30e8e445c92782a099df052c2b083550c2e0d6c1b0862f27a508be677889e831b4d24657853d04fe0d0c1a38c5d02ba4f6c00e822f031a46dc1a184690c2e176c1ad862f0c920d7c93e9205259e4a9693b8ce5110a2d7c7c58ce7255548161328a292549063611791b7045e4f6c1a3834308d2001c002835b06be008422986490a9a14f430b862f0e361e7c4428b5f232e4f2429e879f110a2d7c29b84fd19be004c0c681ef038e045409f91d5178a1cf490253c989fa1ec466f93d5012e1d342d8422f868611a4002836106b24f2411753df8ea6098403053c986c211a49e453db8a7a414466293db27ba1ef63de91b6a7bb157c2b180228f7b001c324862f027a0d6c3de8fd724354f6e828834308d200141b08359045d331621a86fa845f13f46ed931b045e337c78d919b0e9a004c662863d249e476a9ecc55300454d2613f846926924f6293cd38f24f14d261a3836126914a169428926a7b346dc9d093d783e649f29e9c8991a8e1cec1504d398e7224da3dec3470682001c75d92770f3e2214444883b236e185c5af926f06aa0d6c6a391dd131634e44a587bd16d54d9e0f982a504ca4b4a435c347000e185c1ad862f06be2f7429b871b027e006487791bf02ea221444381c716be2e9c0e4819f232e0a2c0f992bf0e0e1a0c4c488c311f2047443552d3851606cc1994edf8bb60d7c8878edf003132be9e98cae9bf3158c97f4caf84fe0d0c9b3864d0c8211a40028caf06e600546fc4caf82ba09fc002846906860d1c62e8caf26ce4b4c31a864f0c9a190429e861727ae13043a38ccd14b63f6e8f791e10fca3f6a9ebc27f08d20d0c1a38c5d26ce19041174fdba3de43ec7ed52d38c821ebc8db92d30e9a13f49eacc8119bd4d9e9b393d38f421d9a9e8c641236d32be3d6876704fe0d0c1a385530a9e008c99d9367195d3f6e4c9893f131a258497786cf1fb62b4a657c34308d2154c326864127a232bc27e53d18c824f26265822e9fbf3c4c7ef536784fe11a4320834726931cdc94cc1f323d1326e3b986cf1935445688a85a8967b2cf43b951c39efe0a2a87ec2a71dbd43be3bb8c9b16a6435276fc17526cd326e4938adb11f131762348ddb1dbe4d223dfc009054e315a38dd29f25310f162658c9a84ff1efc11b8c5d0e3643f49e489eb09ee13e492f90ef14062fec13f91bb034600848e192fd078a0b228e1c5cd0c92470a9e4d0fd0e361efc11b8c5d02ba35ec7d384fd04fa4f2463187670f221d1c3a487a10e6e4e8400491bb01da090c30b93d106de194456253d19e6e38629e7c9591306261c8e9908b12e54f364c48995127625744bb8991237e4f2e8458ad2a79308dc87e87bf0e3635ec27e827d18ba4e848f443c5878a3cdc24453c78f32307a8e1cbdd238543f638d87bf046e05749e3925f21de07fc87e53c79af649140ff828b272703c439b536f92ee25f48698bb08e371efc11b939326de27ac27b84f91386280c04381a307e200242e1871aa6df057411b936f248a057411b936f0f7e2f2c9e2c9cf0e6d4e4e11b815d18ae4e4c95e52b58dfa4ad43178e22a7870a1c33d53c193a20a329c9c15d046e315c9c99244a77f19ec1438736a72713cc4e7828ca6df3c2c2798d8497971ccc2798bca98af07fc62b51c184fe19ea6c2c1ff1b091e7e8df877286331b943cf8318a1df13dc27c840121dd46e647c82d9124d4116043829298bf2d4c3618c5e9c3b10c421a8614938b07fc2df9045026a008a407c17901e51efe11b845d08d61efc1648e250f7e117462e836f0ca21934164939308d6118c39a823702ba185c40789c518c61d9c3a491b926de38728dcc0631c3b0914562d1c1243e1cfc91349c58f7e31748f4480f8f7e31744e291e88f7f117423582370c8e4a84712873108ba176c70a840708c64e4c323839f25421924320846b0e6a08dc62e815d06aa185c5628c630ece1e443a487a31a8e44d43df893b131225744ca8977162646fc40747bfa426351c3df808726de13ec122853d115647644518b5323ba22123dfcd4700c6091445591bf114647744428f850ee6435429e91b9208a04544df884d0f7e387416c874312352b1662e845d24f90a861508ac5232d4e4e317863b06dd435686a88faa6a3249416c88f6824f1cd439881269dc7)) (q (ReplayFast.packedGroup 6 0x13fc29180051f56057430b8ac52072022c00f8e211dba1f948ea873f2366254a8ead315130d2b1611b818d081a1b2c1b9837108d202dc3de82bd0ca20b244eb8fab0c2e4bcc5ee873703e62b123dec237236e1b2e005815d254a271c0c692a50a2e08dc8ea86cb06b6002c23483410a460d0c27f90390962103405b82bd0c920014045801d03da001c00f89d70bb6173428083551c42063c0d48e7d24264b548df87bd0e86251c2a28942a54b4754365834308d208dc005818d081a0574952814b25ed4a960c6840d001608dc2ed91d50d9611a41a1834106b602dc9528649000e00142e6815d0c2e13fc04e90390116006429d801f003a02c4710813d031e4b1c3d890cd0e9a0cd40cf8338a58f07b40d48295058e28cc9da9305267a1cec6738904a54b414c97b52799cfa3ef2925cce71b3d480e45c895b16da23ba8eac5db0b9a08dc005818d081a05748ea86471c2a052c3c592a108d21e4497b51e18e6a13ac73751dd928e110c49751d58c82176c2e682370016063420683550c2e19243238e1525420014234834117ba13fc04e801925e6470c93e8517057a4a9c6a392131146226c45591d50e86251a8ead1dd0a8a221487751c39efe07cc7de45f9916e04744764237801606340ae845d0a3e1214875851d046e1e2c38b878f0e92470c8ea85f9000a0d0c27f808b003e007437c89bd0332065c11191e88e33040c10f42378016063420691c31c6644c428987190a3a147c22e861723aa08dc0028343068e0d6427f808b003e38849f151d5831a10348e18cd18a3a43ac242815d19a1470e0c690eb08ba002c0ae8361046e09fc044800903fe4e8238cc00b031a10343208e3322624bec002864d0c9e388c289851d21d6121428f845d02ba185c27f871919a240e4045801f003a492c37f92c723de47843f291e899a347a4435d21903e6065c8e147198c821934711845d001613fc0c6840d1c6644c43278fa525f6144c28e90eb090a11fc0ae8617134a26f499d92f319a21afc36c87190332065c01180b127ca47a454b8223049a493c4354df98e7246c4455486ba7c2266a420d2f309da21aa13fc4ff04fe39bc100927089c718bc31d8372816f1904326837280d3066433d400b831a139c272853d081a057430b8069001615842af8563016e138c32386510c763eac0118e21108246dc15e8c4b1dba07c44e793191e0d21068db8a0113ad138e05b800b0ac6157c2b0854d00d2063427384e509c614f4206850102ba185c1b985cd0bb618bc32493a10046388442089d7057a28049708df89fb7253c3a188e09bf3273c6fc8f07931e23244ca892d11fe245c91d89f9083937e64e790ef110a22243f58b5f10764f249378b6b14b722dc4a588ed023a480a4e7c8c5131623ec08e91d49083192431786170a76029c054884124fa2f1411182652549210693b861703f21e7c4428b5f25521cf493c40b7831a139c0ae90eb016e0d644e740b7831a1474875848508fe002c2b185610a9a01a427384e509c614f4206815d06aa185c52d8e3306da3e946fc84ad000a1cdc99d868b016e18f49a48fdb0e921ecc96b91e9272a28a411180f51e0e1ce42e4899b26162102783c987121a23d416d8f06a3db47b44cb52d7a21e0a3a7edc7530466018205bc65327be1d243d992d723d1002e034818d0a7a14040ae83550016052c05b89d70a3a0af43c88a2d0ed21e2415981990d7e17e44de932d0f7a3b7279ac9590e82235276fc9490e82234a5d4c94f10271cfc4c147bd8c2e19243238d4717521ef49a687431e6a23723decd470f7a208c410881313ee20dc9ab93590e862da44974ba992be250c4ab8931117224745b5844303a62ea441c4bbd95a60df45de47bd9316471c5df40b7816e46dc0c6815d0016052c05b85670aca01a427283550b9a18bc32380232676185c9e9458d8e7222a205bca5b24a1002e034818d09ce138c29e840d02ba185c05b89d70a2e14749a08cd5068e16341b983a50ca218ec95d87bd057a3b7439b81f11a2a228c9b793191332258c49688c9122e002c47f4edd9816234c39f88da857b1e9415e47bd8c2e39bc54281f918c62b122c6c18d016e145c4eb9341068e001c66a851d00d210342ed862f0c924aec2c6818f160607b40d48e7d25b916360c680b70a3a01a4317853d0c8e185c28b89d726820d1c66a92bb0e36351c32484e702ba0d5473781f911464774442879e816f01a40c6853d081a05742c68edf19aa02dc1b88fab06e618ec66b92bb0f7902de76f8cd5031a10342c68e3300d2138c24290eb2682001c1a38fdb0c7a02dc6628ebb272a47a205bcedf031a43ac9a08359068e1634034853d0a0205744d289bd1dba1afc0be8199032a15d405b93e527cf22ac81188891076493c4bd893f12c22da44cb53e5866e1d241984fdb9dbe0634875934106b21634034861719ae3f6c9f1d1db0e724f3c4bf5341831a139c0ae89ce9fb7063427289a50cf205f411b4edf8b1a063428991b68b1b01a40c684e50a7a10340ae85cd0c5e191c2c68cd719aa19d452d87bd06d5296e0c684e702ba0d8487589cf846e21ae13f89cf1cdd163632386490c5e1734034818d09ca138c29e840d02ba185c28985890a32153c2a9858b0b1a0dac00c8e210046001c38d85370f3e22145af919710d6296c93e8a97267a1cec9a08f8a94b7) (ReplayFast.packedGroup 6 0x244c48886c1296f244c4588b57120152d621783f6a967262ca58c92911f6107446254af9312249c47c841d118552b653d876d0bca068c16252af820e4abaa55c0070b6e2ee2a54cc250ed949ce00f9272a94f007c00283ed011613faa52c6c11f1930466e384f90346304298cc3bd2632016c0115319a6320022a51c9d70ec6040c9b154a1970a0fda419c83327514fa6219842f27d1527e00f801d0df152760d38220a9373a14333851900f613ea85bc433216d2d160198b4509fe100c27c526988ba49a43508d812933065c4de526987e63eec934915ea92f1ccc2e7821aa92b040400454938a3e43ac7428d81032e19daa48c3f110b1522ea45878aa91f1e2c0e28d1ea91b0e044fa548b838a118ca398a21216e008aa44c90d0536248aa35c9cd03320b2aa0dc01508222d42992c37d264310744fc9088a3670bec71ec00919eb11aca0d43198b6a46ca0c3c5b50dae1a5467a946b0cee4c949908e3d0632061aa43c0b1241d521620184fea90717e411488eca9034f9c011546996423adc05d920ea8930fc4a2447938f2651a289dc2f7227540ee273903aa8ff00141fb547d99a2271aa3dceb7194a087c07e90eaa8f3252c4a18ad3125d1c5e231856128c64f9c38b86e528e6008aa3bc2fd0f1151ce2b080bf017651cc27f5475917e248c20e88f4a8e70ef495240d38aa2146406985aca8e30be4a37cc3f001151b60be9466a8d751a42b2845099eb005400b8cf4a8d31b5c3c34c5d8b820fcc62e4bd18e6202245e88fb2a8cf19dc3998292a683004c9a054658416333aa31c5610f0d33d667a801890eb11a443a4cf587d633d287ac78321ea13faa30c51d08ba1dac3b382b11cfa103c202945fa6363ada404c8091f0951764da852328b727543b55459891250cc6e8918ea8af05f47d9545593ae1d7c0ef8332a8a7068c0cf8160a8a30fac4e941d58d4a20640ea90bf0cf610bc37e536590a63e32641c081190641ba131c263057614744eb852324b7040c92d5241a6ca4902a27c3e307ce0e8a848d0911eb95136172944b85c6008aa24c8592271511ea1590eaa25b11a4235912ca88b06140795443813e028410e4c4f989e3d229c2c893112a4e1445354418a2a112c2d3543f8e7225426e1c73912c11cae3958dc30cf11a6634c930aa87b043407380e3284d203e0ff880ea5f713fc05392faa87707fc1484fc9837a0a325a8c4f716a213ea5fbc17505152c7e28e8b1f1f921d9c5498bf70136463c75b5439a21e0b8c19b543796b250d61008736a8671174243543193ae1394273942f856605f4979873305213fae0fd8feaa85b443c878542b855a040c0f9821aa2bf001c2e0915e81ef03dc0bd81a8a85317041f98858a6170fac785506384024c2c8318022a84f41bc1f5867aa84b17041f991b31d4a1b2aa11c08109fd41be0f9906f0031508639884e925e5507e231808904024c2c53f82930ac650760c18022987f170c0ff8c3ea837080498554198da60e0c2f75139a1d644e298cc5c107e64c62a0bc1f31efe43c28d3d0f118ee469aa0ace7d0ed9504e12b81f1071a0e248b186f5262521d62e08874a823275c4e1540f87d6104a7f8c1971fe15036058940b812e0352a04c8bf16da23d2a03c05d0712002282ecb9903a64174443540593162cb44c85145802e4512a01c0451d6d5006a00810913ae371aa00c1a30d3a16d40808e7d07d6426a9ffc9d70ed92c4e4c8897716261c129fec913136223ea9fdc01f0aa62ff29fbc857110d4d5e2da83f326ae3eec934c4ff013a3a127a3c1f10bca087c2db85b924d1397e2ec8e5e9d8f3b1c9fb81331e8d0ef625883bd0955387e9f690eb1c3d4d0622e9340a7f3276c5cf8008a683011c9a053f781d23b1a9fac1f108c62f142db85b90b9e49a48c140b78bae02da9f9d10f22d14fc63bb877321aa1b249a8516983f245a29f7d0eb1d114fb68758b20a7d70fdc7d353e986a600227d5cfab24794f9e2b29066a7c724fc1be8960a7c30a0c1f684fe908316d40d192831082371a9efc2b313ad4f4e08e8d5f13f23a8a7d9c2011f654ed67f7810913ad4dbe234935787e60d4c33a84331c414d36785818501e60fc433b81c30df94d06875848c938f07cc04489c713d54c661c48352a62b11a427c84f701020f9c00c530b811227ac737828d09fe43ac91880a925f7100c29d49ad935a002297bc2a718c2203a0c6c83d031a042a970c73505254b1e793853a9d4b1b6c75252318a2a48c2952cfa3096146ce1f886d90ce944560849218a07739bc8754fab87da00226fcc3ed0045334600b903a958b22f44bb8d5f11e5271e27f84031efe1ef65be8291037a0622300c1a3059906360d1828e82bb0994652400b831a103405b862f0c76002c27185130a3a147c22e863d1c4618d40ae861709fe1ef481c89c7230e1e2c3c7868b0e921e74300824923da22a439c88bf126e24344b9892311ea110c7fd8bb517c5271e05b863b031a1034271851f08ba18bc711800b09fe1ef481c836d000a022c058801d003e3e940038e332262144c28e90eb0c6a14040ae89c7134a26f435f8199032a4f949f38df923c5271e31a863d0c7618bc37d91148f7b02dc0c6840d09c618bc66846cb88d2008c04384fe846f110c49840b7801605743de89c70f7a0af40058237031a1034365837306e211a432880b70592))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c35a800b26824044243848b001a140428d80451d1a482414a8643001246bc5e4c78b0f0e49cc80d4643a94e11541e58fb506921cdc27f86431792527c3c752098d164b143ae887710f21fac5d394b91caa52c2746c26517b12f9e22e861719a62f9c005836306b21af40d381a516ee00225f3c45d19a61334243848b008a002411d88750f1e0dd435f8e8d17ce22a472ac739272e24325f3c913118a23ec494934517cd0cc6069871d1912185c198920904ca3952904d1ef23aa1ce49d64e5581a6117438e8653099a0cc435a800b09160114243851b001a40449a0868b1912185c3a987b31452331c00494a708aa0f2c1ba8389069213fc624864327ca072474f8f471caa17ba7a3d1bf0d82265274fd1df139d0cc638e865308ba0cc4005836306b21af40d381a516ee4e62198c71d0ca6133422e848b008a121c875901119a600242e08ccf04760fcc9b7820b041e13fc0d0875318920cc43d94c8981a6096c0f88c89016e19249a08e49228a43ac00c8f6728063a7c165821b02023e1c00483e71ba53a7e0f8825b228a43aca018f672682006474f81010bca1014a6b4e9f83e2096c7c38e9f00c539262e785cb1e8d32260f880d308ba1c746448a0f0e6e392435a8b5900164d0490085c501da28cc72c8e56a40307c439b94a706a2303c85a87e49c9307c422e8cd31f0a333c32892fd1c921d1c92e848a9c931e2c3c390250dda347a644c1f104b6117464486b50016404472484cd225e121c2458a97194e146c3d992011f0e3a7c031941322613a7e0f8801d05d604f472b4e4999121ad400590110c2e194c74f8e4923b5404622e85130996121a74fce9f1c9313047b38a970a3643ac3d981031c913a7e39c93ce991307c412d845d19a63e14667865125fa0024a01804521d6040c93540d391523a7c8db8647016e1c74808929f281248240a5879b0f0e406ca4f8429085e49cca6480d304ca3a74514801916a2525c084859d19121792a04d1f90e8e42da904c6470e3a48228fec94d23fa24ba94fce9f0e3a46dc808864927a249ee39d927aa53b22f44798e6d124149eea048904a02346dc5d5c64904b607c47ff901113b62eaa904d4db114a537439d91fd928e48244a14e9f91524a7423191fd236e1924323871d0c2e4a7c93b91bf24f63a7c8298375244a4fd43418b7b13ee2d7c443885f186252e29fac833122149ee8df922527ea49ec34191bf0e76538e47691dd180d4fd639d894ca44b264446288fb244a4ff294fd1b70c924a7412d93f4875b0eb42f7529d915247f48db86490c8e1c7430b929f2539538634188a4a9b71cec4a7529da53a49da94fc25b03e2536c4cc8963253e25044ca837d29c23a52a6dd4dd29b6538c0f8873b267a24144a68943059e0b549ab837d1cae246c02881151d3a12cc74154df83e2096ca6f54e3a37e07c412d895f129e24f48e384b715a6538642687d5092e0144a6fd0111f0d536e93b91d7279a536ca6ec73b125d536e34191bf0e76251c5c18942a6af28cc3f28115059e4a444df51d79a8e257c8ef91d6a3fb46dc05b871d26ae47f445453578b6a118c9ab54d984ca52860fa9010a3fb46dc38e88ab23fa191c94ec73b26224a72a39c06700794d5e9ab8cd327f14c662da85e526de04049fc51fd8b6a02dc12d81f1178a397c2358469292a1792507c4630e3a47f432891f90e8e1e2c85b878728e6408450751fd88c61c7432984c7077a12a462790b5071a0e245d087370f3a1d240f785c3294246ba0f7d263194905763298463098e12a41c4838d189e0ef48fe8f8519a61cdc85a9319027e498c336867302ba0c0c0e381ef29ab06740cf8220a90f133c54b4ec783e23b1c5198e57017e48841835409929e22dc4768e6d12354f463ce878b0f0e0bbc17887d295f31e7457c4a5f81c23cea38ec8a30e3a2b8c455864d27a24a3c52f8896a51f13048fc4a5f91261c749e88a5f08ba193c32091e91f0a226c446837d113e4a3c448531381c2002256cc37d15b14a3e5758b612111458e0f89163262547e623194d509553e1612d8cd303e24e5439b8f870b82498a38ec8a30e3a1ebc3a394090c9a185c7c289151336264c49f925312562e644428b5f16722b4c1ba91f912c13e1638e87af28121904326861727a222ac9478739126e3e141be8958a51f44c41ba87391f0b26049478f848e3b228c45486170c9a1c74320864f28124f4439c9486a9af392428d84fb1ba6022c05d87e4a90f261c4c0890d276e47a454b84c12362474c5b08c589f0b26049808f848e3b4f4422e85130996169c243871d001532be002806094bf11742898a5f099632bca438488a6234c4448254d589523e8c85a54d392c61b3c4ae506ba0d62392a68c93b0d9e25028ded1bd130d533e4a686cf12a5532600f80150a2a0f8c5a854098c9e190432686170f321e2c38b93e70f0e1afc37293d108ba008c17f82f1017613fc1ea94cd2812241c4b094c9240553364bf873913195026a658739121a5324a0454c58fd62d7ca6254cb922a24fc463892b264a23f2a64c847109e214c3f894af142251d2a63c73f12b1531656993c8a987117428e8c1aa16f1e1c85b878aa9831ac42908766a16f42dc80d50b589ee42d427f4c4385362d5c621875ca97f275c27486a526452146428885aa97b1f0c13854bb8d6603fc2f254b9921e) (q (ReplayFast.packedGroup 6 0x236c34088dea66f2dd41de52cf91b622b461a88cea4831bb460751f984d6475e2688752877b001423594b509fd098e0ae808b0f221e2c5f286af2122406c21783bd0a42471473e91d704c64d8c5e451d7811605743c886af21222f943c5901b085e0ef48e29269259e2f221dec7910f161d9c61283bca38b14844eb8e7d1e5b06943b4415d8116057479687a30a2e2d1ca6087670d3a29ec896c09b01422ff427d84230b593cb6045815d160619243238641016e26dc23191f90e9a1d1c6d78c2718360a544eb876503463da42f287330b6e002472b8f2d1d8f1d0c44c4e5780ba3e1a4dbcb030c82192432386171cae3f6c8e292d50d923b1c48388b11206242c480837d0886074c4db885b0e153b1e6a38ec7179a23543a18942979b2e5c1be8545179a0b544904ec7925e1d0c4684e578c8e2c0c3208649016e185c5d58d8b23ae3c1c72b9351118225d44928d5903a64bc272bd1bf279a2e0c44290ef186249026c5c69d2631309e6d794c11cf92d465a385171b162964502840b26d22d42605cc2711412ea64eb85230a42098415e8a5903be515419d82eb01ad05760ae8edc903b302c46d415d8116185c92d881d1cae05743288ec711461abc5d48263225905760ae927992961cfc4bf481d903a228a92dc7a30a2e2d1c3b38e7d080a102c9b4941aa25b44b49e742638f4a098c55a4ba9975242446d087a31a8e44b449b898723622e5c4ac512da7321b24896890712064f2c485512d8d924dbc6184ba98d5e2ea2763c2670ca2022c50785210a46275c73e925a903b0574133865101161abc30b93371d8e395c9d3881d0f46145c8968c1a903b3d1c9e7939924f24e8c40e53a79cae0574763808b266e194484887a31a8e4e9c49b8987260225cc56c8958a74f022c84887a30ca2185c9cc93a7103b241c48289031216151440e53a7a1221e8c99b86c924f24e8e5cc936f910a2d7c39f9478a4f31b2448c891d2796248272bc08b0d5e395c4c14ec783e21944045846323f2312c3a3909118362d64290852313ae040c93c4e5781161abc39f894e877b482c5a8415d81161abc30b865302ba395c9b7926927463b1c23183bd098e42d4254834908560fdc00a8521207213e29d1c7a3099e2d1ca208e7ca4d30af43d282651b160aec55a89d721830694860926904354dbe4cc9225a37e489272bc15d01161abc329939727464dbc72b53a383e2096c04586af0ca6118c62592cf077a42d4073835103dd4e5e3d19486a6df1abc7a393370c2e4dbc4838917121a22c44858911120215140e9868118bd4dbe44a936f11424e5c9ccc73f12a54e5e5cc8887174e2d5c9a2c6811149395e045933703e2057435786530c2e244c4cc8929132246fc5cc888516be501459c811506ea28cc8548e57017e018c23184c709514cde0f8825b057a1e9455a84111ef606944eb415d81161abc0ae90911b421d243d18ba914be3b1e7638917121a22c447393a312013b1e99b86171d8e4d149b7c8b70e7e22fa9a2d1e50e7e254c9d188eca66f25cc4be88bd11e64e8c49051e5930e46c447a811d223f094c5b34ec7925a247447488b31b1e339c2a291e494bf368435781f11f0a1cc423584691d8e00243518a5f1ef51abe3d086af13ae447a934c02f0095022e04588a2a40f238446c88d1243a481c46f520986fa2ca28edc45d0b6a49a47044f2ba40627e4795502384a22242415c82b0a19022e454808b27193a7e015917499132c846e88eb6941f118c27c84f71f464a9a42ac1c102851c764cb86c913350cc64c186c9130d075e00f9336838f104435e40d383ae071a045c0d308ba022c05b8331141e0cc404580b71912034c38e90eb0212360442a874904ca2f2242ac0d321d6022c05b81091b02146c3238331251e11742b893410c92322438e861717ce482402280090b6e529c2f283a10cfe34b41ea87c510aa4fd44c9485599c21b0442a8b8396be531490147c59226257c462893d238e23ec99089288663034c04580b720224d04324864719121c7430b928f06622e0c13287c497071c7404580d3016e4d04323928f0662185c644864920223a7c7a393b108ba15c45c19403090e3adc27c84f728d21d1c62483d5001216dc39b820f04220cd42f293a720464fd433f91af9106214c6704b8381a6117404585710e3a02dc9a08647251e0cc430b8c890c92404474f8f472762146c875810917ce011424087530f6628a40049497294e17941d0867f1a5a0f545c18ce110aa214c5af885d24de46b44fd933e9707265449d895d170625da2b8c5b90ae12f9e084918321821792198c0b71d0a4c62045c0d308ba1c74198865104ce2f9c8d7808b141f121ca3487470f15022e38e80d319120cc45f3865104ce46bc8ed868b0e324d04507845d21d6003c94f8009294e0e84045873306a60f544508739132e264c8cb919519c1022e22e929f0e6e4cd41a8945309fe050c00e808aa53f07d4663873701da514a904cbd91452120411151af88ba46ba8edc45d19a6099c507865126821c64321800897cf0cc432880d30e3a185c5f386b50016404494793cf0e72476a5f3c2670ca2117438e8be7235f388c97e800b09ee0d7435e848521812f9e328928f04ce11749a0864327321c66a0181f7008a1c64875464390ea529c1d043319912034c22e871d0c2e194c2668331141e) (ReplayFast.packedGroup 6 0x4d9e2a9949aa6c316d4a49534b85c64d9a4d6c9db135921ae00b886aa5eb12149d74c918b7a3242906c0c324194b9639892e4a4b711a49bb512b8eca44aa8c0c007230142be00390aea08f140c8234d51902e3542627c735189d12de25b8b24a4971bbca384f478bd23d1a8fbd1f713d508ee11d8fbaa46b030c97a512183ea448273ac1a71ce92d2e2df8b4aa1d3116c83650738b6641ca86ec41121b941fe2dc907ea14312e48744f9788ba428278ac1f11f2d0c961928f14a43f04e46cc51498b7252ea7b2c51d28653cf6398934a9e3f10c491a4dcd83ea45226d3c4851b992e462d98b90979b09f49b044a5894a3cf259fc3431e3d0c660d38f6485931a746d342339fd604a417e9156840f151c0648582823f047c2f8415f8d2a0c6207bd289179a022c07b91af181503de59f9289179a022c90f820701ee459476e40f788c6487c6d084c7095612a43aa874f216a0e2481883eb04660b246c4913304d6394c0af815b09f2275c3b1875f01ee06a40048673006a312a119c5b50d3a3854625803504660394101521f9b421e8c28b925b168e1d9c5db89b5013602843a784fb0b5a133c1f88452a2cb16d434e85df29d21782103c08b25122f3496e91af22ca368459f88a7040e224c52fd1d51145081e0459289179a46bc848820704b607c4a028a5f294613e427b93cf07d639f410e51d59a2a226444d86c91862221444f882116be1b242a28dad09260e0c8ea51af8b6a1a74a0085e08fb30b545cc87d9250144b6398846914453aae4c78f070c4223225e6ceab251244b43d28207167e2f3423184f909ee0f5482b903901361db433f88ab114e228c45291af2709415e255905709612f366058eab251244b43d18b3f01162f3496e825b03e250143aa84f909ee2f149e7903124d6087408385d51cfa513c7b85165840e22aa5e6c8931136081c59f9289225a1e8c3d2924b1156488c44288a71a2a302c755808b25ba22443f587a30f4a228c5e687a5112a225c20e888d020e099c8b28c7f8ec231fc73e51658436088c39a93cf09f13c1620286b89d574b7489692890ebe1d8c4eb85210f462cfc0458eab021217842f387310e6616dc8f8821b04420dac006874b279e13fc8188bfb08560f42755d2dd225a4a243b187a30f4a2cfc103808b1e0a45947559337114e4dbc90f53998e7e248a9b7c73f1141487e8df894b129a252490f86190d02294426394e2a66f4e644c34f058ec6148c28087a30f4a22ac8fd8893237e34544538f05113147ee12d81f1280a1cdc10e8b5900953c1644d8c31111220ec4428b5f1042227c2a28dad1e0a124c21d91d5914622444508619291a17c2821c4c70956501c25448cda08624143a188cca087492c618888511161fac3e091fb20861d0c9d550439236234c8219482a25b4a240458b5123aa521c96e4b518a2e496c5a38767034e2d445db912d058947961148890a3ab4a249b79289167e081c0458edd169a49a48d291e50e9e131c314873f23a948964cc9225131547968d288a30e7e248c8f288bea34b487c4a94b3fa5121e84045874f167e423e3d08daf0d4e423c3b385b713ae068c0cf8c17234a1cba59fcb3f25113bce290852313ae2a4c3b4819f16831cbc6458450967f1abc76e479399ce22aa103d28901161e443a8820725ba4244132825b1791081e9448be50f221e2c0e293e70f52303c1808207016a145c7798b3e840f4a243d486af040e022c3c8874f17ca1e2c0e2830101761e4c3988b40a11f53043538e7a968313448478edc8f274f9c3c98c1b09fe52ac2908523266e0fdc549800706a21f345a0550d9e9e1cdaa85c26524f942de045879d0e9e542485b52a596c634da85bc787216e1e2c81086ef254954263c3878b27ce1b949525507820e4d8c196816aaa0b5414311861f1189541649e86211169540e47e841d118d5406479841d117953fe43c8ba7239d53f620285de9efb04047be54fb915653e63ce8750a9ef3cc44464f2b92b6257c45c86211e5553d62678a8aa9e7041c1338f7d02d6059c0ed8142a64b224444b93251119502e2d6940b09f553c62da86950bbe1784a77d2a11bd550fe448943f111d53b62da86950bbe178495081090202426aa75c101144553a695094e7a6763c5c33d54e58b6a2f12a6ed2730f1d536e00f949f0f1e02ec91984f909fe334420186bb07ee535e2db85dea993028c06254c5912a0b4444854b981ca17820c5c7990f16022c3a88a0d0dc61b9457183a7028252e4398873508d611a40048101144a062c07954b9817648cc27c84ff08060fdc2db87370412178aa55c4f909fe100c1fb83bd29550c7e18f84470045521e12d8750a8f3022c3a75453898a1d3aa20c5af0b4e028c05980d48b4b07940b4816b01c2050c0e181c10e5a169419c543f849e2252a0dc11d1119504e94e8978a54b118c2638023017602fc95284fea81350fc4a4540583e211ac2348f3b2626212a9e7c02d0132012a8b2c25b0eaa131c8b253cd919234dc457516583e20874053804b000a459402e86f5073a28cc0e0801f060d4f2e3aa93b184b647a29d3c5451135413e4b9897d117a24844bb904f11e54e8e20884090e5d098e268875682bb188c45f408b8116057422e886d0a3a1d1c2448b21090e026400589b5275d0576131815d01161e449b7cc2725b9098e1318edca6d3))) (q (ReplayFast.packedGroup 6 0xf8427f80891c495586324826721b1557e4ed8ad0a69b16d40f98101030a4d34350869f20dd4ed60f98c2705625514aae955f2ac21d7c290852313ae4ed47de8f8308d602247d98749150a05d4975d2eb0bcd55861588fef14f61ac4359808120de2a14735817f0612030c00f8bfcaabf557415881f304b62eac7be821b276a29ec0408e6aaabb16d434e93b52ab7179400585e0aab3275c0be92f325063b2e276828e95bf187c765457f8a020c4418a82950afe2b7c3b65481a78e0beca4048418d7e423caa29559133246fc2da869d10815566aa2908f0d7e171c36086c91e8e538c2da8841908219d433b92a102fa06144ef55478e86233a87ac5b527fe27fc2b286ed29220fc43c38a1b0cfa276c87a53ff9d863b6caa348418d3a16d4aa286470592177c1ad83651082274c9ff55579cde0622aaac26b0ea1553e310888c9ebf110caa74ef39de63d7aaa9c1f9048555462a2909eaa9f3ca43854381870217ba566cacd00115536847927c936f19044db554b8e7a22a2aa4c56705f61e2aaa3d537004555163c88daf2a8753044e9554193fe54fe01185670f1554f60fc8b4e97270b641278b92aa771b042218e950c3e2e02a98cbe30e0a1b0446153df8ece4f7c3b4524baa6227fca9b80231d87492c10080891d8554e600e85672a6a46caa9bc01d0ace021c67a8d85001254d61f986caa4971bbc0c1924b0b8254ce1f9867caa63159476d83f10dda286c4ed923d09fe33440e382850cf154be6c28008aa5b33440e34a938f423d7c290852313a62a4c3b4502983f20914814824a85af236c39c88e28247093c3f5882105ae14341158123092554ae3bb8773059e1afc61f4fc18b823f02a94c01d010e13e427f8403192e334429d8291014e418ca9283f7000e0622a92c3f3030a0022914d3c70f324f9c82d8799278e48a43c55523899e191c3ab4dc39b862562a90d269236d520e449888f29064a243d18c26aa374a8471055158eae3dd47cd54c7899e219aa41d279111e03dc2a8853d113246dc35785170f461d9c3b58f5d184a39f420588ab237e520ca8a94c6a9071e8c28b876b1cfa28147ae80f70aa6096c9e99482aa2b1e4c3be8885104212dc39f8937099e3992a89c739124547560838f7d1bdd447e34e9401235e02dc2f24def82d6059c0da8142936f16d46f74383936e0e0a869cffd1141407680e8022965f1cec4c649b7965e26da482c9050e762452597c89924d24ab24dbd27d16063b721c1c8a30706224a409c5650ace544a1c1c0f70a7a3b1c44c95152a3633545358383102623544b1891d12be096c7eb87e505aa37f43648115110a428c5af89590be2185c30f8621290e3df449888b90f66276c4db481381ee546c66a8a6b1026223c7eb87e514bf04f40018ccc90275454a8d80f719aa29ac409853d04c23fac4478fd70fca045402889db14be25f449082d51bfa428c442897310423274259849494bf014429e84b5092a208c41089f7110a4dfc39d899b136e250430f8b2e936f030466a8023085a5474a518ef709f9204e470892912f226643f282d51552014444288211b590e0e76388992a2a546c07b853d255a0e0c46a8963123a257c47793f1110a1fac20e88b923aa297a1c1cec71132546c07b853d2a420e0c4be892111e622f4869911e8707548476380f711325454a8d888f255a1e4c29e84b5102626dc8d795231d564fc41c188850fd620845af94af09260e04a92952791664e14474552599862e4c4485523933252c45b193f0aa433b1c44c95152a36223c956881323ab099c07b8cd5136e041c7be814302c63c740f5821b03421ccc73448139d8e2264a8a951b10264754455551ba55a1e44a8d551f8e7e25caa8ec2670ca21d42a8dc88f184e4dbaa8cd4e51f09545e3c18023025a092412181fd00c5545695686af211e3b72a89c0232a230bf4a2a54cba9962582a87c619186a21145b6550784b64f4ca7254e984d219443ab54e3930e1a744ca54bb8ca21d3aa55c61f15a550160ed9404a9371b244535493a91a008a3f3c72d0fce1c9aa46c2ef2039520e27e8b751e3551c601182ef28ab1e643728788a89f23ac41788b49f2319447c8508f8f421904847874ea86700140038202a85f102c22a5407804607ec607934f0e6d50163278726a43718bc90d505d8d864172911c7712445456602f91589f9f1a047e74ba98a2e2ea271cc0031c712af63d18abca7a7118ca024e578006395a724c5cd1c9145ae17e916aa27b030c89e47658eca318a9d7c6a5285d186e30d8ad299230e5c64853858c4248ea972c5c125c93d1e3808f469ceb0c6473a508183fa420278ac2af1e29205e8c5881690531b9ca3185bb1df22a9c3c3856b27091eae3d58828a7571b9c3cd87870aa216ec2ad878901864e1654e8615004606f433e9221080a421a3e6c9d30f99486e323921a830f057c0c34c8399060062877c77121dd418e0449062a24716fc891520784ae541a5d4c7a5175143fe2f492069057093c4154ad989722b6271cd0ff011d2af62658e3887070e0c55e4ef38a2e3bca72bc1fd1cad39262d98e48a2c7095c8b153778632515297bc25527a54ad621792b4a5a70b8c96947bd83e61ef28d5c1ff25ed45ae379916aa2df16fc8d55105830a441289ec01d22dd1d963b2913ca1cb005c8724441896a1102735c1f31cd5) (q (ReplayFast.packedGroup 6 0x24b44cc88ff1192538c4209506a13f46fcab391f5213e562e4c588e1118a4bdc4c851f5924a22cc8fa8926a13f427c16c8885110e1fac5d3822b16ae093c456556791f223a447d9567115d56265d387ec85430a843b683e713a5561eabe8008aaff057c231873704022f749da86492afe131c02689d12b06283c2b180d92b0a29ec7b9c2b51ee556162ef876d06be274aac1c52313ae29ecac0c1050bc155fe32484630e6e08040ff8bdd0e9e0024026957d0ac6036403084ad0682177c53d87610ebe3dcaabec463095212ac1a495599ca613fa503c15f08c655640f98cd315a21cdc7e08c830012507c0448bd114fe158c8b680231d8a060c7d98f7f055a0fac5038678aab3556476e557b8346044aabcc1a5022555de23184a91f4613daabac1b902d155ce0d382ccaae3069c503545da8ba4f7aa18c46303fe080400483f3286226d43af8e72a8633174a188b86aab3556493e4b7f8b6a2dfc9d684fcaab30f842da869d13a655643b64db39d964bca5b2cb650ee929de3d787f287071ebc3278a7682bf0e0c0af95211b6555be4c38331166d5596173879d0556405429087b98f721d92985c33b05ca3c426d9cedd0707057c9858ffd02be4c2c13283830f3a36ca1c1c15f261609941c181f3054a087464f81090202559415281f307c243c400c899d05ca0b8c053802313bb0fc44ee530b82be2c0c93e43e1a6160f829d6c0811d090f864ed83e0a6171a7c985524baa72008a0afc15f1135058e08391f082bf057c96e924b02c548163cc83a6a12324ac4c988fd118e1b04a874f7185ee3faa0b1c38325ba058c0af8f71212246da8fdc6c11149471677b8292a12307cc15887910ed21dac61289d7238a066c7d98fbc9ee3058c0af92dd21224f6ca048f7123de1a2c8df85450ee6221c5d3873b125626149028996a34b3d1ca8740fd8006148c4eb80fd1f7942460af909125ba0e0c158912123f6058cab791a4a3f7424496e83830562096c9e98cc6a123057c84891b6a34308641484f718f663dc2848c16302be0e0c96e81f3056246845ac9091275a02047de8ff11f1e0b3cab191fb2adf1cfca3951fb82be058c848838325ba46845ac82b1275a02048fd5563923625244a78953129a3f3c45b51fd92e625e44bb8fcf117942460b1838321224b728d0c38325ba07cc8fe838325ba0ac40b1815f03e646849d680811f7a04340d28fef09d64e3aa39c97f1306261c45f8621244d50f68df877aa75b07cc3de8291002e004c7f891c2a3430e0c848c2b103e6099c8f8821d0206559234cc1f30b86061484891a10db2008c04382910d323dfa5e8c0890e622f4475c84fe82c74b740af816324971abc8db51fd88d61cda848c6db030646820b1c16325ba0e0c0af924b0f2242420b1c15f07064b740b187310b82170c64191b6a3af3fc408681a31f653dc6133951d23ad320e1588c8328ae0022641c9d71fde1a8c641416387064b740af81631ee246da89ad3ad13353dc60c2800303e60ac47c79121052202044da8fbd250650f20b1c38302c64b7275cc3eb1efd281e35e81c7140d058e0f987371f8244d20afc38302be48a40b14bdb8ace46ca597c6a91881058e0af838325ba4ed45ed8eb9165e51cc0b18647255a47f24e3c6c12ac5058e2dc85b70e620e0c96e93b51e9e058c4e38ced002e33447d389eb085a0fda4e3c5b90b6e1cc41c181f304363e0c3aa82ad09a2271c1b28ce90bce102c7b84163811207cc8f88267188e0ab44e385650ace1e0c0118293036606ec0b15473965e16e43988eb907064b740af8bdb1e9e04241c181f30112271c3de8567043251ca597c38325ba057c5ed93b503e61cdc23589db020255b432380b71ed219fc59791fcaabf0054aaf4b2f913e2cbc39d8997127e54ec4c9556d8bc2178c20791c32abf004c35d4eb987064b740af8bdb03e6096c17b90030fca557c2db85b91e9e498c044886b1d720a4aaafd2dd0706096c9e98bdca3fb252c4a791fd12a13156a9d891897b74ed487a444d8b6a07cc080944482bf0e0c96e93b503e6057c62a864117b61134aaf87310b6e16e47a7808919da39bc355810919a20ab490692f923ed33b60f989c7011233b43de82150079557e0f9956b2abe001c0808a25002a324c157808120de2df40bf8309003e0fdc905555faad6557c916556b80260424512522d9efe006404087bc889b4b740af8c550c820e0c7be9569002e557c39885b70eaa13449168365089a041c7b88ce9138e0022ab4c1f31efe3e0c10e81092acb4f3c3de555f8d52557a844c37d2111557e2ef84012abd2f6e320838303e6096c7be875517b61cc42db84d1245a041c08485d5001a3e1c77b8f4f0f7a271c7bf8ce9089a0f32916cf831b6b1aa41b28c1698ab057c1c192dd276a1ecc62a922d114655946da89471236253c4a688b712a2151434186212acf074c62f5565925a266c4cc899511fe23249468f472ac71884a83d385257721145ab4db59b6a227a916c2671b6536d63d9854521de22145af88a71b66099c451922d114a4e144464db39b6a1d4262aca971b66521a0afc38325ba4ed40f985b52a0e4aec320815f136e1a5475285e102020424ab194171efe006462a830918f60024235804120c5558e1f5955f86be103492252bba5ba0e0c0f9934d2abd0f862da869f07d64cec7108b7f2576) (ReplayFast.packedGroup 6 0xf417a916d23ee157c97d43c3915633bc47183c30f9a03dc29e8dd9110a1fac47388a30d9217e4458873f28e90f0e67788e30f9a23341e192d51332447c75548cd99de0034471815f0f9a03dc2af853d1bb222143f588cd11ce228c5bc84c70c8e1d3c3d991af1126339ca5783d106ea553cac943d187a20f3c203845496f3238c3e680f70a7a376444287eb19de4f24a3e815f110e2e9c4668b5f11461b247ed824d253a2de405b8d8b113249ec33f931925614a763e68cef01ee14f44718dd911463f6c36488850fd64f24a3e815f110e2e9c466855f08c6127c3a58c27113249ec33f929d25631cec982529d99a616d4a8d92b0a4f752dc3828443253a25ea5bcc6c9279251f4231874f0f6646bc9378f8b295e2b7c59c952703a60dd45bc4fdb82be1f344718cef01ee14f46ec88850fd6221c5d388cd29424f24a3e8b5f0d923f6c05b8d8b0f661d4c24f92b124f64c12958c5b510ea4fe26c5c0b70d924f24a3e8463184e362c3a3926f1f1652bc56f8b392a4e074c1ba8cc316f32de49e64fdba8fa1d443d991af114a49bca938ecd111923367ed88a30d922332473d4b3122517e698889490bf2428a458c901116224347e888e6a23f16d488f4cef82be33bc2638a8b25b94a4e448914f845634dc9b84dd9a67230bc995877a9a7b2eac93e4cef91c6302c00792dd1757192413391d491c7057c47187b31756131c54b8d3d23d12eae5d588e30f9a03dc29e815f19de12848a791b729be37628a7c15f1756238c231951924f933be47195a09757238c3d995a5236d238e0af846319de238c26392dd03e2096c7ff8bab1896395c9ca80e7229d238e67788e302be1f3407b85630abe14f494984a11bb247d68fa8a32a52733bc47187cd01ee14f46ec825b1756194c3aa4bab84b62eac3aa4dd991564a4c6ec89470e862362949d547123537664538899237e51f43cf8887174e225c3a18ecd115933be0af8cef098e281a677c26102be1f3407b85630abe33bc250800f1bb2192476e927994ae47d654e87e49bb3008c0968fcb049133be13087cd11c6057c07b85630a7a118c9ee8c9d0eaa1d4c09693370c2e46fc93c879f110a2d7c2f78375095a017476e94a303e24a4c39b80f90b8a33bc1a884fc91c7057c47184c70f9a03dc50384630abe47d42da869d1896378c6ec8e20940f098474548e38f9a057c23188e3140e47d67c28edc940f057c3e688e301ee118c9ee812d1dba334c0f88a571f824962471c0f70abe118ca7285b50d3a45946258e21016e07ec27285e513be068c6e347cd82be118c50387cd0f664ac42639277236e47d4ad588e303e615c439b8f4f11da14f49f88885110e2d7c5d3947d24de49dca3e91cf255151f6a82898b118218ac49c450f939e4aa4287909e91db057c231947d141d238e13587510c2e238c4a5891b129a22dc47692f711a556b616c8b6491c7238c39d892a91c74e344c988e3131a231c97b88fcab571f348db87b3188e099c93e55a98b6e0022ad3c189051d47d60fc815f25621f343d98a0708c63f542db85b90012022402e803d2b4a3e1c12d91f5014e013aad2c261188d4ac63e692b1236d568e23184a909560e341c48e53209313fc82484f8a563568c50387cd0f661d3c30b86470c9249dcad2853d1ee622144438b5f174e4ac495455a582be1d3c323955988c612a42558fa32ab1568e3e695a18f662a5c93e47cd8f9a302a424d1bf12fe248c4c188f5126e0b6430f8848ab3f13dc21b852108b1319e8df8f73110a221c5af8ba718ce2494aced591131155f623184ab2afa394c03084ff09f2007c8244d079a0e03b4125559b879e0d1c80c5599924a2ec449355978c5225cc4c18981126e22fc5a9887f1d99254e4a589532b262532816c1f905e640b2acac73f1091564e9488b38909325fc4c08849167156464c588c12b1f1a0461a558d93123f44461558b849e094c45655878e82232aabfc76d0826274a9b4d36911c14ed6127822a908323d447c868111f51f3642087cd0b7216dc39993b5140e057c263800923ea148429189d7161e274c53d8daf1f661d1c0cb85e6a3eb022423189eb1f4e157c25083f7007a00540274f21820a179a420c7cd0b7216dc39993b5140e057c0048089108214f42af856300463c84a83826b10ce1d548c9861700a222ac7b988850fd622448fa82d9198608aaa83c08908c60174179803d051a538e052804e9e43057c50387cd0b6e118c2dc8009011221042af8563004614f439993b50c9232743a7824d04c2541c7d38f2129c5541e4eb876302ea3ecaa71c0890eda0ad4027803d00a222ac7b9888529c622427b9d43d1ee64d42a71c7eb219e22527b9d43d18b246e2420c463095212ac5a2842b09fd1f3644c815f08c61cdc10081ff17ba4ed4503957f1082131c02687cd0ac603644e893dd29c629ec2918f72a9c714f4150850113ae139c50082cf115650f4a7188892a0a20ec4ba898b16d624e23e6c4c708c6283c29087cd1b5e1d1c6b1927106d613fc1a092a6908355fc0af846317ba1cdc10081ff276a281cac3853d0abe4f74420850113ae139c50082cf04d6219c3aa86171156538ea1e888511122d7c41d926f112247d4ac5909f96d64cfc49c484188c61cdc10081ff00122f749da85c7054219fc53d808109fa2fec1a48d63095a185c028909f131e)))) (q (q (ReplayFast.packedGroup 6 0xf0e2b0802305f231343c58f9903723eba174cd5f003e54e4a6d425d88c6357caa2856105ee2f7467a95a883cb07948db81e50a1e0f0a0f2c3c302be0794581894a83cb238c0f283c304ba1ea41c18ba905d247a451b8617115247bc39c93b712190ba61e1825d02be1ebc0f280f70ac6157c12f82e897530f0c12e87a91ffa49f212ec3c304ba46dc287d2691db909760f288e301ee14f41e18b0304ba17e4287425d87862c0c0af81e501ee158c2af846304be097472b927d22c616dc5e2425d84be3274250825d0045238e0af83c31b42238c8db894baa163282471c3c31b4246dc0f283c302be238c1c18fc90c8253c2471c15f08c616d439b83c31b42079493e826519a607dc47180b726323a142ec82b90446029c6eb931a91c7057c1e181e501ee368423185b50e6e49f40fb8cd304ca157c3aa849f00120fcc43a8e2106be177451482231b4e4c6a2fcc00f1a790ba601181dd05d2311215ec01500261af20f2c15f0bf2158c2af82bd11c607941e191b7098e118c6508d5f0c8e314c3a782010112008c195c32b1a0d17e60af82bd098e17e40f295a29097533c4a542bd91c646dc0af83c303ca0af447185f9109614f428787af0ac6157c2318d5f0c823ff43a784a115f600249ee85b705c607746b18d610e5a0d7c0df943918924b5a57dc2010112008c01e8a5ba9c6341a287d47d24ee1e7c442888711122d7c5d3883b24de4aa48d6850f14b5212e1e18ba911c607942fc91b702be1ebc50784630c821d44425831d05ca0b8c9d180230a762beca114ba991c6057c0f28a0f19a217e415e83c308c646dc6af895316fe16dc004808919ea13fc17184030312443c7d94b7f88c6357c39b81f30216178405b89de92a7104435d45f982be0f0c47185f916f2254c2b184c703ca118c64d8c5296f3131c23184a909560e341c48c9b08c60024931941f05c6418a4a9c5630abe512ca0f45f991c617e48db48b185c64f722fcc15f03ca238c2318d5f11620f8456882010bf2158c2af83c32896057c0f288e308c6357c45883e115a208042fc85630abe0f0c88780230306002414783f309ce2dfa2fcc15f08c617e450748e3857a07941e1815f08c636845818393286e0b9417188e3098e366cabe48e383ca057c1e182bd07260b942318b031b4250dc03082e311c60dd46ce48e387861ea415e947d07260b3c6d0895307861ea415e947d07260b3c5818da1266e46fcaca42bd87860af44718c51236d238e1e182bd24f9212e0af84631abe334467a86f500c2415c25884ff0012020484783410a761d9620885de8deb007c00e808700121b2c0c4840325ad1abe2638e8a8bf314ec0408dd709fd0af613487a5057a0aac80a89d726ee077c98541e587860b840f2839304be057c37a846317ba3d3c8db43938f4a1d9480a41e582be0f0c12f8a8300be0b8437a846311c640b47f5802300120fb41c984ff09ee02045d4853b08121034208843710ea14dc3d781e50c9e1cba1e1c5f901ee14f41e1884b0d5e2de46da88a3250e3f6a93cc11d11653f6e4cd8fdb24a72d8c66e51a1921654044904fdb922a540c4954fc988c619042da869529da1cdc2f084c70412219a6dacb790786212c357815f0c9e294413384c7001e47548db4b798786212c357815f0bf203dc2b1855f16f246dc0f8825b0c823df43aa84a11f0d2de63278a51094249e2425cedd2a9a0f0a2fcc3c3109619340af84c708c62a4c3aa8b790bf207cc39b8db5236d3bce0f98fbd0102341a6dac1f3098e118c2da85710b6e568c004855f0ac602240118d071efe084c6da45f996f2212c1e1815f098e19343aa85f904d5357e2dc900c9a0f3f241484b7982be212c26383c30c9a1d54549846303f23f5412d91331abe2de4acd9437071a0e24004916d01e20a2c6838c97094e13dc81783f707fe36225bcc1f908c616dc2dc8b789abf07e40af846319363f045bcd0430012541c9ee484b91560f0c5498ef302be17e45bc8de508c607cc39b8fd11fb6212c29e88cd110a2d7ca898d5f1d49212e0af8463286e37940f987371526283caac8cd1211e171407380f1109641bc3a5874d0822102488fc72f0e4a06e40f3508f86a20d346c54ea59d4a24da7edc8ed0a7a23344428b5f1abe225a562c975117a188c5624d5f911a22944518d5f112123b62dc88ed1e9d3f464c6892b118e24fc929899311fa188c5b682d925213bce0af83c3152622c48db4eb99d7219e2752c93929a222d47e888ea9bcb118c0f9873704b6395c7ff80e7001216dc9ca8ff1279e46825bcc8ab1bca2de42fc889511220b6475288dd115a234483588df023a188c3ba8b6116593a964518897111a3a944524b7987862a4c0af8fd502be118c454873d0e72236c2db85b900122de4044805d20ae13fa752c62325ed357e3118d5e9bcb0f0c0af88b11db92de62b1855f03f2008ca8380088bf317e40af83c30c9e2de42638a511db9314e004806118a5362e23192a709fd33be6698737197b2f440044b798bf20f0c3278b79236d326e0ff8de496f31e8477948e384c240b49ee45f982be0f0c84785f9098e2a2c9d948cd99364d443bb45f982be0f0c327908f0bf2003ca7993b28977225c25d88989163118c2da89b70d2a4a8475293bf27ba13fa3e6ccbd11f917e623181f904c23f5481685b70b720024044805d0dea) (q (ReplayFast.packedGroup 6 0x169477e41db81a2057c3d381db236d31360f98b7d051602040448ff11f7905760ae897e989309ac3a94af3834a470a558c1e7032a067c14549b7a4624c523d4cea311291c9e62992e109f1113e227859b27f517e63278a3083b7057c06887ad0c821ea40ed854f0aa617e401189b715e63b140db81bd15621c9c355906e95e7312404093cf0d6e21ac00c844f15e62ac2624c1f316fa0a4c7bf81b3156123b60db872c8dff001c6b145f981a2057c3d387a90bf1076e3d480d10c82057c3d387ad0dfe076c0108449061233d462488ed0a2a14649188ae72aa9312622486410f5a23b428c92310d6e078464548ed8b5a503406a84f9014231aa0edc15f01a21bfc47687a903b626dc0118c490a2a14649188b0515cd31263d689eb18923bcc08081091899314e4f5817f02ea313698a800898933dfc157844f1e0126de32087ad2aa9076e0af88ed0c821eb4007802303b62ac44db851901022ff24dbc1db0c821adc00c9405020a3e640b248ed8f5a26dc34a92a1284a2c3c1b5844f28151bfe320815f0f4e1eb400f801d0e9e312447686ff0a32166c35b8724989326dc471894b25422c3c90547a981a219040af87a70f5a5694a43874f29e21ea42a785530b12008c1798c4914fe09745e18afa9893129492d425d83f22f7453f85b7011209747d347a982be03443d695a50c821e9c3d48c49004211248a1842f2816145428c92310d6e1cbc0ce8c17144a0d1c1b54c4982be03443d387a92606311667a8a7f00c6496a068c15f01a23b1ca41888f2a42057c763948316064a225d4c2692661283e3d88e3b05c2097c2c983392aa606d401140d182be283c28b80d10a2a139c2a9854f24fa07cc7bf8d070045283e5078c0a96ff1e8ca2e4a0f82be272c944425d87ee39bc12e49cb8f46550c3b540d182be0344222c1e5236d034e50389cb0bbd0346507815f088a0794068851524fa0994a50956881a3057c22281e501a20b9417180d313b6536493e40d393d6357c27b8df9001103464f5815f088a1ec46518a0f0a6e07945bf80d11e9e034a068c15f13d60194068873513b62ea49e7927d04ca3732069c9eb1abe1cdc27c84f724be04fc0f9808701020a1c62280190012034c6fc4c45802e10144ef4b7f93d607e412f8a7f16fe554c5418469001203a48cf4a0f82be07948db815f088a311462483f107c2283c39a944d285931267dd89eb1c4a4eb427d4c4587c216d428c92311d0a05f494192f309da4b5a573c109238527ce91889c2888b057c0f28445236d167677b824a888b16740af844524623114624830913e61cc44ed80ff245d27ce0af84450a2a27cc2ce8c4518920c240108b0503ca2b9a624c15f088a48c428a81f918921cc423484eb13b605e407f829106323852624cc45059e057c222851503ca27cc6af8bdd0b6e002404484ff07aa31246268c51131e258c4a08999132a266c9468ce3232a3a52628d1bf0ee931364428b5f232e1cf490e4c4984b655a2622c15f088a48c40f28cf523c22b9e6af80090b6e24369eb8736888b057c0f289f3121a2b9c234839f0e6a27ac4f985370b3a057c0f28b7f00122ea404084f5188a0a2c0bc817f0032008c2229306988b11a43988c45059a1804ab980171c29311639a87312ac249dc8d48fd0975313ec7378293254205fc07180231ed20f8c35d4b7f88d20e7c39a89eb02be2dfc04084f513b22ea4983844500320dac0bc80ff0516069c7b44ba99dee4d525bfc73513d60a4c4ed817f00c640a2573cd5f24be13e404084f713d616740af80090b6e0fb41f3931508a6281c06a8e9894ff357cad48bdc93e7057c0f285b513e614649188e8528424bcc9418d5f07e638f24f9c15f141e07944f989da941f3eec4f58d5f0011281e2f181a50bbd16760af81e50b3a46da2d0d1bf15cd16760af81e50f521684503890d010e33d403280c50b3a42c427c93fb25420f9c39a840500120a4c0718f68940f057c0f288e313e60024235820115a127ce9a6927c9297238c0438cf52a5d238e00e801f2a6916860af81e511c61684486c2cf267916860f287a9010e33d47a78065018a033c2d0873508d20a4c73780092462006407190b1080a31c22d0c4f90e6e16840f98ebe91db021c85884f927f64a8439894fc91c7007c00e86fd010e0f8447180cf016a3a14a36801891c7007c00e86fd010e16d41f084530b5214649188e8502fa4a0ca3347a9810e00740fc82f520520a4c7378cf5051a48c498a8dd30012549407493fb1fae097600a82cc83cb1e8c28b8b4727be405415a89d3081628142d690b101a9057e0af846303ca158407b825d098e4b24255838d07122e843c8879920660f0c01182f9189a33d47cc80091abe40bc03084c7140e400c00687491b1109760af81e50ac203dc747825d0f321c5ca84874e8a1f0b9c3c543c3803e27cc17d9537293d0ba600f952884bb057c0f2856101ee0ba412e91b685d315843c88be528ba1e2caa482f7203628842178d8a84bb057c0f2856101ee118caa28d5f04ba283c66882e907861ea4287924a8f53057c0f2856101ee55145078cd10786254c0c48b7f1e9e23b464b8fb28a1f118c5688edb050629fa1e1d5450ac20be47618cf512a63d3c5bf42e982be07942b080f704ba118c6af95450c92556400782e9078600840a191570e96518c21784331b15) (ReplayFast.packedGroup 6 0x362e307813501d241140114c4581ee280c4f58afd088e115c622873508d20e6c1b780091a7a1bec3938c531e7a13d4abf8f8f2af134f630a89a901d241125e8c8a51b2a22aa57ec0f71a7a2bf407b863d1b16275c8f087371b3627441c58bd10c2204bc3654d9b8a42274c4eb8523136a05f46d94d8b81ee326431e89eb139611a40048a1702560dd430786bf1a2a2b5e44a889f112222ac44d854515ad36263aa83bf02d1272e39b84f709f2272c4e84a0394061cd48d386a307d61db48e084fa94071cdca088a031ac31a943b64c9984c2326257ec0f715fa34f62dd8e51160a14844f54afd81ee111c57e8ced93ae4784622c73703e63b725e8c9d7069213b43068a010df52b5e56b955086af0d5c49d4b87936a2e1a57ec63d13d6169423484f709f2272e1a480870ecb18447cc860c8b4b0e6c50b8008888f03dc2d9862f088e118c7ea8d5f0e6e080400491730c2218346c590af025e10bc1f986fa888f03dc31785b3088e1ecc67a87510b4a007c0108ae717a20e3c4e58af7142e04dc07086e92ada09aa2d2c0f70c5e111c3d9875119ea16cc5e885a515fa09ac0f9873708d231aca0b8c4506ca1d92635c62f0b665254ab64c45a82e0d9434f8b19281d2bf667a862f0b6631147a2801d12961bea2d2c4470f6603dc67a8bd10c5e16cca8e8afd19a2325c63589530bc2177c07d85a498d733d462b800907160d6c43a4afd99ea03dc31785b315fa2de4043802318d604bc6af84f70c2232161a4800895fb33d44a58fbb00462bf40044bd181ee134440a45198b660e6c5e88a22888f03dc31785b30a32007c0108ae719de111c1c7910d085232146768f6f13d60d944e589d318c132162d9958302563212223c0210b66111c6768c8e99df10bc215860c99db14844eb89d323c22f747cf4c8f93d613dc234931322592b9e30784330c21146607b862f0b6614646768ae72aba323a573c62f0b662b9c4eb8a0723c20d6c9744ae796f2020453d85df15ce1db2647d45d0d3a0b246478763107a3b2c33d4ced8b66560c6478b79010e02040118a7b18d6177c6af925e991f1a746e385df15cf0d944e9451981ee18bc2d9851919da323caae8ae699db03dc31785b30a42275c8f08bdd0e6e281c1b59255215d323e2d989eb16f2020453d85e10bbe561492a8bd1a62618425bcc4fb17fa1004a7e4ae78d3a0b24a7785de8a3303dc31784478b664604ac189eb00124c54359958481ef03440af855101ee052c17d879b1d1e2b9c26789ff088e169c2d7851901a92b9e0af80d10aa203dc0f291b702be03442a880f702961e6c573948116f12b9e068815f0aa203dc0a582fb05f23a3c3cd8787004610bc214940b168a145428c923108d62b9a5bcc15f01a2154407b81e502960bec747879b0f0e27fc376842f0852502c9188b450e6a11a44ed84eb161e03fc0bc8f6915720a425a2c4ff01120a0ca864af38896008a476d4d11271112e130902c863f10ac1e441db802e14544e140d182be03442a684c501ee07940ed8e3b2ab22de4ad141db82be03442a680f708c61314255905303ca0c7c0ed81f30e6e0d34225838d15163794476913516fe07cc67748ed8e6e2b445a28f4e8897057c2a680f703e6118c82984c52aee3e8c28a8519246213fc7bf808925a23ef218fc54d098a3034aac854d08c6414c6068fa309fe1eb42628fd51f6e503422485ae83b7057c068854d01ee079493e40d182be03440ed8ec72906223c3d882652a4654820edc15f03b61ec464780d10896494417187b1099e548c83482e305ca0c7a225c15f01a2076c26787b129d20e4c928815f03b61ec471680d083b7057c06884cf03b61eb454843e19d8a23b418441db82be112c6b08d891b360f840ed8af30b422dfe39c947295e71e8c28b82b10ed5076e2258d891b360f84068815f03b62bccaaf8b7f1efe1aec573819b1f652dfe0af80d1089636246cd83e115e6191c28a84051f4e3672579c64703e638f439885b91e9e531c0448ced055a042468392ea87c3057c5bf83e117a234f47bf86bd0026515c5794d3d8a2a0fac8588fa71d8a0c2450d81bd0012170433e4bd183e634f42e185c1001202245e8854f0aa6008c76281bd1d72341a1f0c5b507c234f4350923120de060c33590b1061134f691092831a7a509c184923108d654948584d9b9ac2112c6cd8c4d056246da6cdcd89089603446cd8da69ccf00341e94e3d8bc2177c080810906ca48b2712c6611321374e49388c31b6b18845ab4da78c8e07cc0af94c71b3a000c23580891cde33b26cec15f03b607cc7a7873713b60404ab645a1931a266c4cb892b118e23f44c985a116c24e126cdc3e1282d3626225815f01a2133c9cb825b10ce46da6b0c44b02be53d40684d3da4424a0c18492310aa6270a671c3e70825322e08e8b6498e3341c7d98e6698d7007401089db01f6049a225c15f01a2112c63592508897133c3d185170ed60ad44e9844b1cc931ae0af81db27652bf60ff907f187d2ae6aaf9572939716944d647a784022ae22d2c35b0011076e28b89ca81a3057c06881db1d8e520c4478ffd2a41076e0af80d103b61e9c0f98c9f054a099410e8afd05c23ff400793cf05223fc432785a495fb4f3c4d947a781a2057c3d3927c82bb2bf40ae8936865f1b3c45141e38f5a078c91885ad065e1d422d2c7ad04d2))) (q (q (ReplayFast.packedGroup 6 0x276c1b2873727c20022174c0f705d21cc42dd89c31b2a0224194d48516090ba619480f706e609fc17481ff000e0ca407b89a905ca1ecc4e484630e9e1f345588e3d0c1e0e6c1d880e1160e46da3e6c0f71352021c172801d22da07fc167818505223c743e6920b063219ea3e6c2950f6603dc3a8824d0e9e12cc23183eb1efe2b7488286bf0f9a0dd456b47cd8c22285c08a8a610eea22143f582290f992b763a8874f000e000c28c826b142e04ac07d83bf02c927269c7952885d309fca26832901ee0ba41b9c62f236d0ba6194827f01ee26a41b98e3d13b6021c9c782e909fe0d244e84373810e238c004846b06e526a63b28a9d1442183a1b9d38f09f213fc64b840307e614ec00480a70402341c831432981ee369c13f80f706ca0ca400381ff22da46ec62583731562272431e862f0c760e6c4d4861505ca021c08a80e905220ac475c49c984fe03dc19481ff23760dcc558860f153a0b9404389c89563071437d49c981ee09fc19481ff189646ec1b9916d059e045409580e905220a5415889d30a422de427d83d5139229864cc892d11ca23fc77988c8939337e445388a50d861a04291c65f27ee1dd21b9c1ff217a52fc0c2876d13920a42194c36513b20d94194873717ba0a0c27c84ff0a460dcc0048349188a07144f8c1c10c290dce5c3800886cb11aca1a4329801211a439b87bf0506148c27f8b87069238f213fc0f704fe18d45498cf50652118c7288aef19da0dcc1b2432984fe2a4c67a80f70c6a3944194801f00421b7c5738af70c1a0e54212800903fe04ac0748c61052602044f887af0e5a0c9c3a849f18c6a2ac45fa86b7236d1bd68f1897b12c224ac47e8add09250ca65498cf501ee18d44f887af06e607fc58b8023010e0a343f98751065242621b9c7af152633d407b863506e6002423487bf19a21bd43b280230716077437087e693e32a4c67a80f70c6a0d940ff8b171b16008c36a80871cde0a3414980e913e200540548bfc93e30b344e5cfd7135b01944f84365952633d407b863506e6002423487bf06ca0d2436584ff0dc20204307853b036a104420487288f7f13dc27c8087190a1d921b9ccf51d3231e4004808113b629821b2ca9319a203dc31a86110c1a00243708f9908d20624043938f192e0a3a13fc0f704fe1c9c67a89c306ca118c1b9801f073212c47ea806086e703dc1b2846319da0dca1abc97713220d5c4c0437381ee09fc393836519ea270c3df89ad08c640bc1b989cb09f126b62318cf501ee3a64a9684f71f76199ca3747bf88c61c9c67a862f1abe272c8b984f90f7e38f21b2c0f704fe1c9c67a89c306ca26b457491b693570e544d54ae9804233443178ae715d2254c2f085df01c210340c492c695d31ba461f8d31072a00224e1ce5101ed26b64d680f704fe1c9c67a836519a2254c8db862f0bc2177c71e8341081a2744004910f18dd26b61b280f704fe1c9c3df952d1d311efe3938e990d3e3a14a1680811e4e1cd433584fe8e4f0e4c1ddc7a514f10d9613f89eb1b2a0eec765800906ca111c8db44ed95ce318488784130852109430643659d9627ac07b862f15ce33bc9898c61191e178c1b2910e877709fc22389eb01ee13b439a84690f7e00244d686b5138618ec71e8d8b0c161bec0dc8f3d037e1c9c14584f5054a443c15383bb022609a40b449c384fe111c3df89ad0d6a13b423489eb08ae0e6c57449ad81ee13b423489eb0f7e09fc2238c6b24f91efe276827f088e27ac07b894b1bca2762276c27f13d603dc27b84f9010e13b401187bf13a24e1a3dfcc53088e4c541a482a71c7a38b4145862f25ce1ad487e44ed84fe27ac7dd87bf1385111e3d2901484ff03dc22389ad08c62c2c13f8cf52a5a40bc7288c4d190e13b2676c1ff2375313607b89ad08c609fc67a8e51088e40bc585952d1d3213b6806837399a200248b98353080614ec7939349031109fe07b89ad1616118c223852113a609fc1cc84a90962131c5e18e5106e509fe290827f0b76367213fc9d70a42118c6cd8bdd18962c140ff89d1139645cc13f84ed1c792c2e23189eb09f239444e5c73717ba07fc8b992a6935b03dc4d687330b7a16fc004808919ea27ac73789d6935b272c010801f088e03dc626863b071e2bdc2148efd19da33d44d68007142e2c2c7b749ad93b640bc4d64ced9dfa111c6764efd939603dc010801f189a18ec57b8429071e111c4f58ecb0012285c7b78371081e3b747f791b69bf337e447a4ef383a620aa6fcc9232362562c5b34c4d9396111c62691b706e703dc010801f0a42275c1b991e10e6e07fc10089d127d20e546fc959e989b272c7658c4d088e46da765c021003e11a46fc84f6989b27ac22380091dba0ac48908c4c9d8f23bc47985452acd3ae645288a7112a330c45586c31dbe4e6475c95ad2b0d3ae68d895969397111c4e591b69d33252c77d80229c7b184430681c30df538b631e812f0c212ba607b89d100120dbc39b8d3d0df61c9c6298f3d010213d4145841315d1379661f8db38dd6008a4e5c0f71396369e2dd8d950a4236765828e509b2b03dc4f58e5095fb0e2c85749cb939614842238afd13a6313476e44ed93ae47846cd835309da2804622c6fb1d75280e46787411245272e57e844701ee27ac5018c450c76272c39a84690012362c37d8c531e7a0a2c1598f8f0225) (ReplayFast.packedGroup 6 0x118c1ab800915ba15d21abc4f108c611a439a80f70a9e162c4ed433785420b8c6d0804f01ee0cdc1ab862f0b12111456e8022888b03dc02782a105c6368419b83570c5e16240118da10c5e162431e85191c390d5e18b87650aea0e5c974433781ee36842a783370c5e162401143378a9e26a46f2854f09d24f62171c2a1009e03dc19b8727088e0b8417184e70046331453084311d760c5a19bc0f706e6013c07b8317004626a41b783370e6a4cba19bc0f719da03dc02783171352008c1b787a7089e1d9415080090a760d243d88357066e164c3a743578542443c28a84fd04fa1cda150c04f01ee0a8431a8a93062e0d5c00381ff162e008c2b18087018631ec14980e90c220e6c93e8f7f165e46da1b2c4b50de90d5e1508a9308890c5e21884350c190a8602780f7062e0d94150800703fe46ec62584f10b1600740618d850df6362c7488d3c85430d944ec80f70b1e0d9418b804f0a7a4e3c5ee82a1003a154c2b18087018600242d686fb09c63aec317863b06ea0d246ed852113a63a840b68357266d16b66cd8a8889c7163c5ee804f062e0a842b1855301ee0d94004801d271e14f437d8e3d0c1e0dd41c583490276351c6ed95830a0214844e98ea102da0d5c4b1897d1332352c4a043579a8e43bc40e888511062044410885309c63af41ab894c89c7124c4af42a181ee013c1b287370b5a002401187250aea45cc64893490542280414789d70d32274a150c0f706ca139c27982a106a6103c27147258f46145c5a389d3179a1a661f384fc8b5b002429d87650f46145c1a48b47179a13f22c7c317009e03dc486873508d2118c27884450b16007406182931b0a03a437d8e928b17008c0bf82931352071431d839b19ed162677d86eb030619f427983f32ae231c229dc57522e61d92276c9d109d7555c14944e98dd6060c33e87a71bad113e0dc81b50c1d11262c785950e9d0dbe0dd81bf0c1d0c762c4858b0e9d0c5e02780f70042387421884350c1a18f418b873717ba3fd218bc021003e1cd44ed84f1026e3f0a131c1891f65079613f8008809f098c0f280f7009e078e2d991b6809f098c07b804f062e18d43d686df089233bc3968725034248c42d684fb03c6503218bc0f704c6013c22781e509d213ac29d83730f6207fc00380f715ce1d443a780e101d2133c896836f0d6a13b418b831d03520a4491880810d320062276cae701c233bc8d5923109d91a661f18ad48a7703dc13181e506e613a4003800301ee098c027844f0042007c0f28ae7026e03841848c61236e31ac55c85e08a332f7409d444f95ba0fc4374949113b648c427b404f84c603dc02786350f5a14642748003000e07fc58b8023010e412423187510e9e133c22785a5073618445a480e905220a4c18b80b504d616b428a8f7e8a331eb431a86d51aea076c4f989b708c614ea0edc17d0d3619da027c26301ee013c274800709d6118c0ed87b114f21a64317863b0736252c01189c5269655ec28c494b83fe001c001801d05ca1bec69e46999c7a14ee3a784cf073514660ff80e101c614ec30a41db81ee14640ed82628a3313a40ff804f01ee146434c89c5003a021c37d829101d2183a34cc1ff01c2038c307853b95620a2a28cc4eb01ee098c23184e9000e013c71e839b03ca46dc13184cf000e000c0f280f718d62ae42f085df01fe18041d79231014216a2275cb0b09d3098c0f2844593b62432174cd8d130d013e07b8263009e076e3178444809f03dc13181e5009e076c27591b701ee079417489a9016a118c00380030a324d9c2678f0b0bc2177c27480e10b520ebc30844eb830a07fc0f282e91352021c14880b508c6001c50d860d0c1e4414274839b01c22c1c2678329875e16a2174c94b1bc9076e585804f93b603dc174862f04c607940ed89f3009e0ca44f5945700460c6477d43299b6600241f98cac809f27cc009938f03ca013a174c26303ca03dc4ed81db13e64e3c00982e9009f00744718009009e418a174c9a919ea3a6400486a107e6008c3758cac84c703dc1748a9304c61cc42df85bb1ca202244f5827f09fe334401083e3170d09fe044832913d5098e07b82e90c6a09fc2758007162e14ec00f86df15de2b9c57b860d026e452c18487af0e5a0c74131453b8d3203dc174863509d607fc0038a9304fe26a417280871392118c6228c4d073646dc5978b79020214ec0539218989b07fc31a861101c203a414882af144a46da622c2e9152649f225ac4b512a12ff664b8bfd15d3005464a469989d60ba4549869924f912d64bd84b512c113ae4ed82e915262432174c0f705d2008427587310b7a16fc2dd8009011227ac27f840315d22fd66688b878a7606240548fb295d30ba4275873101ee16fc2de8009011213fc215842f0b6627ac20185bb0e66008400f827f13ae274c7d98c75032e318c18487cd0c7a17f48548edc8f9b184c11a821b1db913ae17480f70f9a13ac574837301ee2b9c0708c9f24f92b761f88adc961707fc8dd80f6960b1b0c2914ae989d61f341748021003e09fc07b8309026e0dcc5734add8dd2286a275c7cd03fe1cdc56e844709d6298256ec27f0f9a03dc0ff87371896000c1748021003e0c2409b8ae715ae2b7413c84eb0ed61d2479d4add94c213ea56bc42f08562d2a530c1ff0a42275c4e989c382f20a423e6c27f05d2)) (q (ReplayFast.packedGroup 6 0xfb400181ff0dea008c2b2877b8f0e10bc81e46f58f3a163c1f686f508ba1cdc0ff886d01ca07d4001859305de052c3c587890ac206e43bd87270e9e133431b85e10bc6557c9a3847f083d1dee78980488deb52340118565203d0fb622e87370b1e1e741f680390dea1dec2b28e890f0e146c1de477b88ba1e742c783ed0e6e00e437a820110da00bc65a80050b26008c82482ef0ac215443c4833903721c9c3a784cd0c6e358c23f918e8e4f117439380b70e7f1ad40054727891a122c7888b8e8deb523401186e18aca29f21f6c58f08ba1b842b2800907da3a3c81e46e18b1e1e7437a94930dc11c965c08ad28deb163c3ce8af905da097c2b08789199a4d72370c58f0dc209a47748023067309a43ce82ef175207643c58339014233fa370c45d0e6e164c2c7879d00460bbc004814b0f161e242b081b90b2e0e842d68a690406559431b869986c2358a31bc8a911424e743a090fe8b5b11743298d2d016e139424684871e261d348bb459786b2133474691748b27163c3ce93e728e1163e3ce85671ead162e3758f5a8b130e6c3b2454b9446358c085801706d514ee09882611f7e30da28cc7a30e9d0f8e3d18b5087c333bc1a4876486af1bac33e42e989fe13dc04e94a684c703dc0278263003e159c17d80872a923a3c8c3814b0f2233d417481ff23760a34149846317fa03a415789ca85d3021c17d8567003a007c5ed84eb08d207cc27c8bfd19a2569a131c04f01ee14ec13183e103f20bdc28c8357000a02241f187a7051a159487b80230f22451c761825b05d1146617b85bf026e4134801939b0c1d0d5e027853b07c20bdc0fc80f706ae14642b28023228e1d2488b43578a760f8402780f706ae159401186f3001204e42de860e8a77013c07b879d05ce3a3c88b89e289c7001c011839b0de633da1f0c04f09c603dc1f0862f0aca008c17c91170f2246da1f0c04f09c6159407b853b07c2008c17c91170f4e1e440f1836e8a7716fc0ff802313fe1bcc6c543e184c6013c27185610a76159407b80230de6276c00485bd0c1e4e3c09783e08a77013c271856501ee008c276c6f300120e2c66444e384c6013c07b84f107c613b431784e30045146607b862f04c60f8c728826307c603dc02784f10046013c07b86f113b600244d58be5205d0f8e07b804f09e2000c235808913d6008c27f86f107e20f8c5f28bf489e30be483d44ed81ee0d5c2df804f00461bc45738cef0f1e2bdc07084ed225a2d12276c02301ee013c271c6f1088b2f948db43e189a22f521abc04f01ee3944195c00905c626a483d802285c71bc41ca860c84c7013c0a580f70aa21e6c0eecaa513fd013e07b804f05c616f42df85bb03ba021c061833683bb03dc131863503ba29dc27181dd04c62a4c07b863505c616ec2df85bd0e66013c195855f1ca2008c1799178865715d466a80090862109c21a808923ee184c2758cd10262079c2a583190e51077607b82630c6a0b8c2df8731009e077419587af070628dc3a78e5106ae157c2508afa86af15d466a84d1027618da195c1dd04c62a4c07b863505c616ec2df85bd0e661cc40278e51011213a401086e119aa341c174831d0c262a74222431d894e127c01e82150ea90ba65748c9727d5077607b82630c6a013c3d682e903ba4142174c0f7009e098c31a84490f5a153c1f082e900461e9c0d98b0885d303dc72882e284c703dc17185bb0b7e16f439982e904c60b8412f931700120224275426385d203dc17185b30b7e098c31e8e5123ae327c76e426385d203dc17185bb0b7e16f4399804f04c6157c1ab8009093e3664044874f06561d52131c31d05d203dc17185bb0b7e16f4399804f0aea33540048431086a02248fb861309d604ec1348a791dc20c6c6688262863b0ba407b82e30b6616fc3998731009e15342a787b1141e29e40338e510112475c011803d193e296a174c0f705c6013c18e85fd1ca213b4174855f26064202174c31d09c60b8c39980f70b7618ec2d98e51011216fc0278cd509d60b3c31e853d1156558c39f82e889db03dc18e82e309c6394404485bb0b7e1ccc02784e919aa341c07b863b05c616cc72885fb0c7a16ec398804f0a7a46dc15889d3056613b42788fa7059e28143a384ad00a222ac5e882e92ac64e64ac3877b110a30b428bc7eb276913c607b863b05c616cc72887a702da02243998e6f0c7a16ec027853d09da3e9c1ea88ab05d22f4476f93992b0e229416c877527ee198a174c92305d2565a276c9d7192d13a618484ea89c7013c2a780f705c61ccc72880890046341c07b82e30b6646dc3d1851713a612d65028fa6863b03dc17185bf0b7a1ccc398804f063a12d42188009004615d404484a7093e341c01e8755042a538a25ac31d01ee0b8c2d985bb0b7e16f4399804f06ae008421a80090c2602248fb84eb061204c411a91d70ea21ecc3b187cc863b03dc17185bb0b7e16f4027854d0a9e0c741cd835786ae2a74558861286af0d5c0118613001211160dd87a686af33140df87a700110c7607b804f05c6112418e854f0b7616fc2de8733099e1d3c3aa87a30012008c0448fa71a0e35ec1fb83d31eea2ba2171c0f705420b8c31a8a93146e49f219bc01d09d9077637081dd161231942cb943885c7013c17180f70186021c1508727136649f2171c04f01ee0b8c19b846908d6) (ReplayFast.packedGroup 6 0x2dd481e49b780463e64aba4813a3d2022c22e82670f8a007405d915727da4a7c0a147c5a4e60c0454e8fca87db0ce444a80d90f2222a444980d90f32229c22e87910efe0fb492885b5195237cc14d800f11462244417888d17564e321f6c5650ac203643cc87910f360ce440983ed0c9224343e288a88f9b24a449386830f99243622e84cd1be60d9c846851b1f6a11541e447c581b21e6c3cc856106721e442b287c50b2d204e19c80d90f361e443cc85610aca47a43e2d25107da061c279c00f17550fb600683ed11261f1445443ed88ba13343238df31f36146c22a4187899a2a2a073c8a71caa228a06cc0e7030e0fb406c902504c21d444f2808a87db039ca2e93ff1026039a06cc0e70672117443683ed01b21e2c3c3808b0dde1d3c18080bb09fe13e4336851f08fe034c8f440d981ce15942b3901d0aa20ce40c3856701b221b41f682c71376003c073845d0f0a0c0448681bd036e16d439b8ca90cee19f44e28e8509e600bc055490d90da0fb48f447d390da47a21f6c9b7030e039ca8e8267169a1d4c623808b0aca159c1d083ed2039061e0738187204a1f4c3c58edb20b51f4e81282ff121a1f4c3c3490d85fe278a0c3c0e7030e51749ff8813987a48d43c34187830e132c2a89478830f0ce4409818710da48da409c9b701ce24340068812936f35942b0948b0f0d24363c587891db6159c96f481388ba039c669886d030e0ce49398813099a1d3c04585670f0a0c040de890d090e1224658925c921b43ac28d84e51952115433c87331f6a0f2c18c81a51595204e19c927308ba039c66983a1102616d443ac88125c5204e0c380e706721174329874f07da1e1c11d86ef25fa0c0481f9469180a02ec24092e487db117466983390ace1e1418081bd07da204c40ece23031619e2409c875280600221f6d0eb09ca32a424086790e660694a4e4187a452039c571881301ce2b8c2a885672252061c36b878927ce2c7c19c890d037a06dc3958c7903164d048f4418b9c46174433e40e7867211740c5801f004215949f3878b0f0e530c51086bf085210bc97f84f709fe43ac28983ed05ee2d141418279050a1cdc07391e90353099ca1540e7a9861ad40f681a901ce1714006881d099a332a40ed4cd0d161f3438b89972122261238bd47d0e2e1e9a3e6c9290f9a249a38bc7170eb64f523d3c73912b11d6e59588a68e2f24f447589372a1e22d21f6c18b0aca530c19c93e708ba1e1c21784f70a26007c010878b14424bfc35f8bc90116521c3a78751099a0984a3e8597132e24ac463893f12f6465c4228ecc83170fb40c586f920b61e1a0c5c18b0e2e35920c5c3ed0316347c409878a83170fb4aa083ed06721174486818b240a54fc2d6c3010f0a02ec27f9049000a001c1a88bb883170ce41f6890d0b5a19043a8826b2a7e0c043c2818a8b5b0ce41f6890d0d7e2c7c89485ad08ba05743d380230ace1e2c04582cf24661d44a34824d0a02146c22894cd103a2e0c4018895106619fc39781c90eb60c42486ca0d0f12159c18043ed867216b41f69129183e5444372946328aa06dc3f3864f112a228c44d9325112520ce3ae87392911207643b8b8311451e9ea65898c8c6f174400545ad88ba144c808855124ad0fb61f6878928c606dc17e82f9067211743d387370b5a13343a787530c6e1944105826a8b5b16b419c886d115227243e288928f4f0be417e85ad10da1e9a2d6c86d0672117440e8737196a00bc2d68636903b2d6439388a9112624343e2c81d0f8a20cc36088a2921b003c5d585968c6f1d3c22e8e190916243439f43ed837e00747cc81c50d7e11741f6894b136e1cdc31b84cd0e4e1d3c3a986b5001645d4105848a8c6f11744db801d0d7e07147cc81b9037e0fb44a5878b0ac233341d08637280e1f94124800904c247a44e5c3611ac61d348ba463788ba1cdc4a5878b0ac20ce44548637139207cc2cb49c9929622a4007924f138b19245d59141040518de22e881d03e607fc31b80091a5a0d8427984e5091a3cdc14749b7803a1afc0e28f99037e0fb43d3894b88ba1474a30876b1cee3cdc24647a791523d3c92743ed8f16158419c87a710da252c65a8de3136e0fb44ddc4cd297526de436826b0ea6133440e494b90da1e2c2b08b590e4e003c4a595a517560fb24a5cb590e4e1ccc19c886d0f16158429e947d103a437c7eb805100562434259938d131a24fc5de8960921b11743a780b70915207644988a90f8a20cc34187cd0deb0a6c37a47cd924a248462a891c8f8b1f144c546f5914620cca3e94131706217c4fd944f12310ce63ce83390dea1dee2b28aa48deb1e7419c8f530b27163c0114339903a1bd42c9879d067215947478787216e022c3768a690e9e16b626683ed8b2e22a219cc33907da207437a85930b1e1e7401182ef291a1e2c3c48b590ac206e42d687278c8e28ea2d6c8a90b5a29a42cb45ad91521c9c0228597a6f21cf487f43398b1e1e7422e83390aca3a3c3bd43398f9a0fb440e86f50b26163c3ce802305de0ce43c58789001a15840dc8fb50b2e00242dc85ad099a0f447ef87268b5b194c486459787da1e742c785930f9a008c177878b0ac23ed43c481b90dea0ce440e845d0b6e165c2d6890d94d218da40ec79d2aca35e23e6c9bb07d91bd628984cb0aa2052c7588ee887db163c3ce845d0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcae22e8005040202248d9806713d6120401e431f801216f419582fb05d3021c4d6412d80b21174760812d03fb4e3c0c7cca71ca104b67b291e881cf016422e887501ce16ec37389e11bc62f7400483f319e22164812951121d61e44658945e81cf117402c887501ce098412d812d0b66378c4e58008825b039c02c845d025a388c0c781fd0aca159c92a82e90a364ee4011874b10cd0ba67d289e50de637520fece2307da4bf42de82e9181e1cdc3c582310e9218420c7ce2308ba016443a8bdd0b7a3e9428d9244825b096c1308059025a063c3a5877b10ce416c2cb8058831f117402c8875021e3d94243848b22ea146c6e881fd0056063c2b2856700460bf4986418f800a0ce422e9049077a0084506818f03da1ad494b412d84b6016417b81f9025a1d2c3bd9549110104b622e8f65090e45d481d8cf481cf117402c8875001e039c2d9862f178e378c004875106c2358c18f86e081cf117402c80e710ea04b471192f50cda11fc8c784f71bb648f477b890d24aa1d443b287831a4d19b671387551c321cfa096c45d00b2039c007812d0cda15942b3890d0ea21e0c3bf8023027236f498b490d8ace15943a388818046219e17e91168cdb117402c88750672449c33687510f221e6435a871703da08cc9a08ca724020022119c2c710ce0f0a096c05908ba1d542458233025a15942b38ccd23ea45d243ac1fb2375219e0c7924890c718a4409c707259e1d0491547178262455a336c0590e8e165e3bd948f0f0d08ce02c845d0eaa32dc245812d22ea07c49009386825b07f46f1802b0bfa091a073c2f717ba07e42df8245228e3bdc27540d9917a22e45b488b480b3117406c879101ce01642b08a27025a41b48218c0f22b248447eb91e8825b01642b091310982039c22e928f05ee2f741a68ba280b3039c06c87990f221e6c22e8059225e165c119812c8c8739c41e84597899a219c32383672266405c486405980b2036412ec7911151016602c80e704ba16d46f1845d1bce03642cb877f197e00222cbc0d908ba16d439b80e70f22165c8ed83611061016602c80d90f224ec4073405984ba117407380d90f22016418f82339f0a47a202cc0d90f32039c22e879104ba165c38b87551bce1e6c40982331f0a0f0c00b801308b2190c1cf8863001207f46f18f87216a016433680230e330bf43c7423381b21e64073845d0f22165c38b87551026379c11981f10e32211666780089027117497e847f1f7508ce19c80e701b21e6422e87910b2e1c5c00782330f360f0c00b801308b2190c1cf8863181e27144188e0100111c5e329831f0115165e17b8ec319363b6c925425d81ce03643c8833908ba04b412e92110b2e07c412d8bc50b6e0024022926b043a04242ea93410595165e06c879b0f32165a370c3c3020a05ac0d085e68787117470f425d81ce03643c8833908ba0bdc0fc8a7f011233d45558565207609748c79402825b03643c8812d23d10c7e2b285672a2d04b6073845d03e2096c39b8b59063e03b40048351078604b41a3934113ca4804a2384f6878704f40e18ed51f0e33343c7431f84b607c45198e590485039e06c87911152039c06c87990f220c7c2b084c107861b84ad1831f0ac21304aac46e188ba3b0c64d871687db0d0497e431f81ce03643cc879b08ba0fb437084cd0c8e0d9c846890d0aca3d3c04484ff20620c7a370c0e707da03643c890f50dc11c5e3d380228dc303643cc879b07da165c22e80e71abe03643c881f30e6e16dc5ed8f4f00ce2b3a1f6c3392a260fb407380d90f321e4422e871719361b823d3c45d0f4d1c5e8f4868b030e229c45193330e2e26044e388be8f9b21146da4717911a47eca8743ed81ce03643cc87910f360ce422e83ed0f9a326c9ff87830f021c5c4ff47a78aca1bb438bc3f1289213fc2e092428dc31c5c761845d0dc2008c2e085650dda512238bc01f2a710fb607380d90f321e4419c845d001e0fb438b8ec31936050c3d391e88dc33b0c5ed80090046022437047a788ba07cc0d482670e6e43ac8ab87470c6e121a38bc8a301b21e6c3cc88a727aa225c3c887990d161e9ca9d88a487db0fb437acbf3111d0fb607380d90f2211740f9873707da3b0c64d8ccf17b6008c2b28cbc87db03643cc87910f36228c34588a7114a1b0438b40e787da022c06c87990f220ce422e86f509824a3cad187c501ce22a23e2c5b52119039e073818723d11bd606c879111521bd492784cd07da022c06c87990f360ce422e8df306ce2434846851b0916007c93985b51e9e483c1de878e8deb0ce444a800f07da022c06c87990672117440986f511021f143c789c9293e16d439b887509fe4fb4333958093930fb419c80d90116003c40988810f8a1e3c37a87990f36165c76d92de8f8b117493987c501764fb408289c90b6a1a842f049c9817648cc82485b7140d1f16939845d06022a743e281b70e96059408293ed21d64992440c6f501b21e643c88339208121d62da807b010a3a14a5c82028deb03643cd8799001e0ce422e8bab0ae21bd42da88811db60e8443a48818b6a32d422e857124e60e8444080088deb229c45193f50d821bd4449481381b21e6400783ed0f220ce422e80e7102627248f449d9800a001c1018cce93931e3c0458267138a0074a4f915719a6050a4e2c78f011626dc76d842f09fe) (q (ReplayFast.packedGroup 6 0x46ec075860e81cf133422e863b171245ec06c92f50912139c9e5863b1712039c3998fa081cf008c3078cb5025e09aa06cc4cd08ba121c28d845507a63dd48f4403d8072133402c863b0e9e1e6c8948b8908ba33b406c80e709e2079400f86f1071e43b457b9085199204ec39992bd001205540448067079e121401e41e588ba09fc0c5d2b308ba121c28d800908aa0e2c1e440e781b2117402c8ced0072133431d874f0aca159c3c1802309da0804044903b231e121a01cc05908ba00e42b08a2722620e641cb80e7021e27848c38035060a08f4030410fa16a0fdc82480152071039e02c856122620e5c1cc845d19da03640f2403980b20ce422e80e7007216ec37380d903fa15942b3810f004649549a48d31031619da0fec6e70b76461c336823b07363a9c306916f03823aea087c03901b2016422e89e10dce16ec2b285671952138c246931b005e375a06cc05908ba278464d8ec304021e9c00489e52a6900e607380590672117408780d90b6618bc39b81fd04660d84174866d209249542c480390c2200742d28ff485d315942b385888467117450385e321d60824072848d005e080a0fec45d00b216cc39b862f19da55149c7820100120d8450385e30bbe358c875814f091a18e4aaf804881b3039c02c833905d208cc17480d9021e039c02c845d10f607f41f692fd000a001c2de8737215e099c10141fd821e036443d82e91c46039c02c83390aca159c92a87d327721d2c01186f303f90ba602c82e91da60364711810f00b2117443d886709e24bf42de82e30d95219e08780d910f6117402c8ced1c4615942b392550fa63e9c433487b8e92002c73b86b490cf45443b247d38a3614747d286b500161d92174c05901b2388c087874b0e9a11fc3bd95491f4e4954728876481b3039c02c833905d20364119c7990c6a1b740fe8a5c81b31174119848b05d2043c07380590672036433687d322ea374400290488fa711741dec20b008a1cdc8dd915081b3117411984870a023d941749011021e039c02c83390a7a15942b380d90c7a099c3a791750efe0014011839b025e184a06cc8a70d1618a406c423385d2404408780e700b20ce43a5874d0ef621b434588a703fa1afc37982330a02008c2b394690f1507f63bd87870f12159c18081c103fa26a2119c23311510ba622e82e9077a122c19c8f65021e039c02c87d304ce47a2431c0cb06251f4e135938f0e7f011472843bd80b213c4087874b07790ba608780e705d2117424384e721d6122c02c83390e7e18f4133874f22ea1e0c100903a8e7f09ac10582ad1a0e2792174c5670aca01643a582e90de62792174cc1d004506ae0f99219055a065c148410f80b2117408781ab0b6618bc70283610e6e11fc8c78039001203ac57392550c2106ae0878059063e117471187d308fe120c6ed81ab09ee159492a82e90ea221b439f42e985d2138c3c887470eca1ccc92641ab88ba043c7118059063e1f4c23f8ced24be48f492a81aa8fa71d4c3aa87910e7d06ae22e805919da388c23f8fa713ca1bcc17c8009265a1d1c664410f80b20c7c22e810f035616cc3178a070bbe1d448758791091a1aec202931a835701640d5863d06561d42119c83310f22e9c11947bf8c4a2cca119c89f112e110c3828625114107b61a48cc88357016418f81ab021e0ce422e81ed0eaa3d94243868b114e140444a88a9067220cc43c8ba700b20c7c314833901ce19b4774845d113e1cf44478ca70f7e08cc00e878f0176412427f80070b7a0d2475d47bf89c6008c81e80090de641ec2de834913e107b602c831f0356043c0f694690f160cae3c8925083db043c02c831f03560cac00e86290672039c3368ee908ba140428e84810d16229c44a81ed0e8e1e2c3c380bb0d7e13fc1ea87bf118e264c4c28b5710a23e323dfc629106621e45d3885716ae2c4c50888be83db22a4453868b0c5220cc44f8879174e07b4a3d87331fea183c119c6bf0e0a2d5c70b41ed90f22e9c35a868b03da08cc43180070b7e1afc370c39b0c190cae19c805901ce0cac336c6f129b90cae01186f320f61e1c0e087470c2626a42de839a863f1e6469241ab867201642b2856705d214f40878ee901ce117431481ab1eca121c3458501114e0366454883301b221ec490891d2556246206cc833113e21e443d887d174e20ec3e080d903a62cc44758ffb120506ae02c85650ace0ba4271853d021e3ba418f9341194e337c4f2800903561e44a3041ab80b216f437981ab096617a419c845d0cda1d1c88b81c10c2a0d2427e850121d60644195892b0e7235ba336c5bd08ba0f8427e850121d606441958597aa2624aa195c68b114e22a4419889f10f620ec2c185810192032c681431f863e1f4a087c05908ba33b408785b30c5e1cdc9c78a070ea208046b190eb07861dfc8be8fab0ace04bc011410f821e01642b2856705d21174676832b271e329c8a8432b80b2279417c9117063f1e448f442e98c7a3b043a8877f004604bc84181fd8c2616f478f410f80b2043c096c6dd1419043e073800f025a0c7c22e80591dd207f422e805919da039c19c83c30b2e1e4419587910d6a004c08782e922a24bb2174c4f10f1e1bc417480228b2f016427883bd8ef6550218fc05909e23ba419c845d0c7a1d443c8879922ae04ac1958009063e16f4171851f0f7d) (ReplayFast.packedGroup 6 0x44c2567d0b300c21224002852f06d92b2e32787a11ac9290e22d848b22ea00ac002868f944e4dec256463f9e9a290c5c5802b00b638642b98d09086a055431f468d8d1a1a3a560c4cb0a312ac60708d3295230dd469849518f5e2a42285c50b12de25ec2818950897712ec44f4a938ed21d9c1598be895130c6478c4a7f8b7614ee31e853a94fb33bc1fb4a79818215ba1adc38b06b60f32530c01914f6310252dc7330e6a0d4a1c3c389070e15be2b780390ae9287e208853483b304bc0ec8168942310a421a85ae93af04047a047e3808e096c55d926b043a176c054848e8fc3099468045438f4228b2295c2bb0f4a1da2092c7a30ed21d9c2958e7c803707cc10e8f83008e2bc2000c1250fc21f8c000801b0a860dfc249441f8b6618bc573841e92a716d434e916512a610cc2ff86fd1f464cea4a9c5b50cea19dc1a48fa3254218cc2f280e3107a45cc23391848ef703bc3998cbb0cee101433e45938e6a36da2c7c0eb0e6a1ccc573860f0dd6199c6ed80228aa31dfc3c080c48a2b12a425685690ad600d400480230dde32ea1f1c5b51d0a179408481011cb6426a1b9c51d0a4e24242a0890a86d752648af414b84663d9c07b40fda2e612c2069c0390abe0e4471e4039829603f42a8879b0f0e00e407b877b291e034a0a5c0fd0aa21e6c01c80f70ef6163c2c940d3807203dc07e879b0ef615442c7812d04c64eac1f1814b1d0e0dac069895286d703f401c82630aa203dc9d583e306e5034e40a85b301a62de426784ff0a2a48c4234836b140d251e08485e08e331bbc38c46058c6639a22d6c2f70f15163e37987868a4316cc8c2423d896634846a340fd807203f494441b185363fec0d8875c847718f45a64139a582232a087cc931f7903f601c80f702721e445f2878b154a1b9c50f80bb021e284407e410f8c5e16cc6d794c116f20c6473d40fd943e181401c80f702722f943738791154a1e2c5e0810f0e6a11a42358009142e08f429080fd158211547b7823a81fb275c16080fc847700e407b81390f221e2c50f82ff0b1e043c23584690012181450b91f8821f04e43c8878b143e02ec17f858f0c0a00e407b8be50dce1afc5528bc104c6043c60d92330b5a13fc4eb83d520620b043b4867f047654747b7423ba6de25344a78949128e24bc312823b1f19287e01c80f702721e44552810f0045181601c80f702722f943738791154a1e2c3028a1f0bfe284405d874f0f4e11a41cd83b112a61f4c4eb8b78847b1d9c3b5823d2415293604390488c5b16cc316860c9477249449c8ecd118115862b089a6944346844ba4a1188c602fc05d87a71499283e074813a940316fc65249f3812641624f8c10718fe4d8a4f2c1d10d0e1c1a4f1c6810d8e05c45ab8851143115860498566888b04c48be41e38b7e04ac573410f827200e407b826320f61bcc0de8a0d17ca1e1c2228463021e16ec49592210cfa18bc3a3952d080a1af425584f9002640e2087c139088a118c01c80f7003a1bcc131907b038215843c38be50042043c255874703c626a2222c021007203dc379813920f6070400e82630ac2107c22249cb8b6641d24e4c90b11e60b4449045478a8e360a2c5cde91ebd159e79487bb05320c422b0c0050b7a185423483492079107e2d9911884bb18bc2d987648273279420f873b027200e407b856104ba3be22b2c5bb0c7a162a2b0c03901ee16ec37785670aca15840e081bd13523a9c33e863b209504e601c813901ee1e747a941398aca00e409c86e501ee51543cc8635038206dc54c86130fce0edc58442e9911a189c450413992a600e407b86f30aca158431785b31a620ba43078139025e04d46b192550762271e1358e0492a74dbc20fc03911310ba601c80f70de6098c2b385650ac218bc2d989c71a6226a41749255222e11a41f085df140e1e4439b955f12a6107a0c5c18b1215271e2d990730c6204d43b289db071646124e2c9730e8223624a3d1dd129d0b8e3b582e30ecd12de4ba8947126a12dc4ab49adaa3e251a495c01d0042461c2dd89a88f4f1e9c27f490d831239821d7c3af0e5122060dd828a90fb0bf409981fb049521ee18c90e290cf192c8924833805e00223e9c6310b66281a3d3c42b06924122365d49f01761e3a336c2f917ed18e62d987368b4b228c448923b1119165ea0a8e7d21c513c60848d8089db16d450344e39312257449d861b130103fe2dc80ff0bc10fb653d80190eda068c2f043399312257449d9089118505fe0ff802302fe27fc14542e3984a38da13fcb751e3652a466f423d834e3c1211dc8510e09034e2d98cef17f6177caaf80d28467175c00541fd923223ac74b88b4831723cc1d4892081cf01140d540d98b6602161b08d5f278901662de82e2807b117428e848c8073016401c803d0ac22e2a01ec039099a016431d874f0f2211748bd803d0b761b9c4f0860d0c1e0e2c0758009196a47a201ec03d00b200e45c4863b0672039c04286f10cda43b411a878e810b039c01c805908ba13348bd863b0e9e1e44894868b007a1e6c5c4833901b20d6497a9049091201ac280818b010a008c83d82cf0b2e22a4419939110e20a6ca5e418b899a117431d917b031646ec0fa91e883cb531444940e78072016422e84cd22f618ec3a78791225200f43cd8b89067215942b3877f01b20d6407380090b7e))) (q (ReplayFast.packedGroup 6 0x2cbe18c80a90b821794034c40d068601a400c4b1f88be0d8424683190bc92c5e2a2853f11fe00e44784b0d88b62fb424583690a71164e22d8cb50ae21cdc9c7800906c20f8c2c945638982118c7b3848915de1864859856317392c2e3648b098c3e1bda57dc23320211bde7d88ad28a9734c41cb8dc90b6618bc37b80e1029e152a228c4cb1c61079e228801703cd2bd6009853895e3333c9714acfa10e19d2565c03f249d211602288448dc307b47278cef0dc1289628388a89397099c437c86f120b00fc928490183ea46ea420c36f0cf91b7e2a4889c8a170a4414580bb1d8911c6167828b06c9062e1cd914b0042062a1b2cd9f0f264caa150c8f105b2247a01fc03f0c5a18d41b285b3020235fc388874f0d4e178c94484750ae100fe15087ad007d0a862d9863506ca04042f181f52ac22c5c0038a370e9e0ec45118d6522960e6c0c5c6df228500fe1b281011afe1aa4353867f0c6a3df412d824d0b6628940fa8c93162e001c51b87990e961c444e5811501d200fc37b804717d900fe649803f008e22ac244822124321174709829519ba221444187eb10e6062c4548dbf0eb900fe2d985e306aa288c88688ab1a2a2404150921900f2142c686803f10820b3c238877692032264482879323ca1fac442873b23c633721b2cacb0f424a2456587ad0f320d942d986352ad628dc5c8836108be00642ef8cb7008e4d044558711096613043a5848d1a1a34c418c8375003608740f8890119b92b2e1b285b30c6a521c5a6875115960d041a58b07157f082439b4901910a2084249889a876f1e4c11443658b6618d400481f72ac2240455f94870e9e2b2c1db84cd099e0ec46978364876f452c1cd8acf02762b9a1b2c6350b6600240fb9561157e521c56583750e9e240451b84d1076e2b3c09d8af506c92b3e2278b08959716cc586862c957f1e842d98009196a4a221b2c89911561cec1b249018b6600242338b9e90930a6c3ae4841855e0a2240dc7ad28a501de0fb8077252911c6442881b08e2226231fc64f14a118665778abf003e42ca28bce6f20560a32274cadb05b2145c44243b591e6150447843738912122c206836d000a0d0468581e380c2017606084a880b7130402e8a5100b61bd20eac7ff149e200c3f58cdd1ada453a0b0d0ef110a1fac4488ea304520b6c480405f88b612b425480c1159d016e02e8af10f2213043aa82610f46016c31f800f14a21e94565845b02c216cc1b4836103aa2fb402f8a27095a10c40f1810501f64c7a0f1c3610b66116c16485e11af629ec3598af9008618e42b98009228200740f541d597d61d7cac0405fa4c642cc07d81e30256007416486fb22f9016e260805d0eaa09841268af10f4a1e44565805f02c20d9c1b08aef00b62fb40bbcad52165016e729805117d61d8c3af810501fe178416480090e66016c0bb8d0709d105de45591bf15ba0dca0b0c05d15e23d9c5f5875f1e41017e260805d0eaa09845288af10f4a1e44565845b00be3d9c2458f6522ea14bc5f58dd100060014015802f264e289c39b8375210e14f42e293af02c1017e02e84c114a21d541308af11596017c4248a35071a1e4451387a306ea05dc2b980bd060a0d8c1ac87a503aa274c9e041d5944e14f442481d5146905de29e884906c61e943c884c108b6386457c85631ba235ec0b0943113a643c4683830880bf130402e875504c2294402f8e190a3a37c406090b280bf01742608a510eaa09844248359049a2bc43d28acb08b62bec89883b500be004c2988bed1ff23cdc93190b3003a07ac8a0817686e730c4995877482ef14c43b687370b86309202fc84906c62bec898908706ea43a472983590f4a1e4400c805f1ff2016c01a802302ee1d8c683830280bf394c02887910f4a130422d8009009212243b1875f2646270c45591bf00be1fac44283731ee505de898837521d201443c887a508b6000c7fc805b006a008c3af8e6f0e6e22ac2e281770d7e017c3f5888527e20dce618837280bf21048a788f711ea23a430c805e95f701443c887a30f4a130422d853d018242cc0308573091200843b18309178622ac6ec8add910a1fac94948498982290c56e8aee9083435449488e1276a23ea187d1bf109221043b98775061e24842a0891e908322144438b5f174e17bc4c589751272262422186810e090c3e16c90d5237223c4475884111e615042218c5f061e16124e1c1ff1385017e02f88850fd62d7c2f7935111ba4ed447b405f8ee62e641b9405d8c7a2bc432886490f4a1e4456584c108b601747b38a4317d61d8c0d4810326c6017c51384ad0a7a07561ba81619156228c45088a711261e4c5d9405f80ba3d9c5f5863d098219445218af10e921d8c99a873302064d8c22d800f253e06a465b86170f4a1e445658b1d003a03040a1913102c20dd40ea88ab1146224c45287932b25017631e8af10e9219443248aef15ba2bec0f8805d17d61d8c99a405d8982116c57887910f4a192432887490c7a2bbc02e805f161612a40f887a317da011c58f8e7d266a006258fc40f06ba002c7f780090ae63fac0108a6a961738cc1a08abf001214bc20780211fd63fbc1834afb8c921bd257cce190a3a3772577c4c108b62bba578c4c108b626ec6b287530c9218f4133826114862b74577ce45144d2b76260845b159e2b5600f80c1157e) (q (ReplayFast.packedGroup 6 0x13c00d800318461e843c887a50f4607cc1588163032e0034136803b1a0e2df41038dc70d3a16d4568800302c604f40028031006e087451987490e960c242ef801f0c862c3a01dc04f032e09b461187a31a2a1e4402585e91a1a0ac40f98163001a006c3d087a500fa00b401d8a7b043a3fbc12d87490e96140429a8409081a0f4c56888ab113251f47b991d9110a22244108b5f107612dc84f8ee284db0ac40f98163001a065c027801b0006308c3d184670e6e2b44103807d006600b453d821d1da23fbc3a4874b0baa14d420483d32325081e0f982b105221ef4009826c8097006c0f9804b08ce1cdc10385b31145081e02581f30036119c39b804f0006308c3d182b100e6081c9e78041052209b43de85bb114509b600b819b0a6a3fba103c04f0036000c61187a303e60ac47848017002614d42cb4073821e006c233804f18461e443d287a303e60ac40228b770982016c18293951fe20c24148802100663eb2025c89b18461e940398197009622520cbc01b184607cc1588461008a2ddc10e81090e962fac244404b98461e8c3c8801b009e343403988ab004a00143d0826d1146012c167852100762a12039cc230f461e44027801b0f421e941588df5021e0b3c03988aa809f006c002800318461e44027845d188e27ac7d39403190635ea087c01b000607cc1588a85005a21ac78440739a1a0094136807300973454025889e80e7001400181f308c201145bb821d1e12099c12d874b002e06940cb81ab0912142c03580830a020c2401083f50cf247f445288a7200a220c405807309b622ea039cfcf1141012e44e8ee7110a220c4448821101620ec24988990a22140c823820709b6136420b8073067e1f6c453880d1d520e1200dc01b1816308c0f982b1009608743a5810e8097012c7f786b30d3a0ac40f981630036098c33f8c230f421e443d293cf0522341c5be87bd02da0b3c00385b929420404074825b0e920c2451189fd017e11b451788a3061e24b44cc899511923d1c330885117790c3e8df87751106221c4298ba70cc2374c712410f856207cc0b1800d00963fbc34e801b04c619fc61187a10f221e943d1821d1da2096c3a481010bba174c004873708ca0d2c68a8d0d17020f3ca3e88a3115646fc7b98ec723b222145af933f15a6480a00dc04b1fde308c158810f14f61ac4023801b1da21d2c2ee848e821f043c0258fef18461e840f982b1061e0f2c23d875b11fe006435c8047213923fe611840f08163d9460e800d186e1d241e9475b984637d47f7867f0f421e443d287a310321ae42078f671eca121c60e873108be30dc3a48629157634cc4559473114646fc91f8ea50eb6413a40cc9b50d46011c7f0447b83e60ac40dd80e918ea3c2402389b48797308c3d087a5103207cc158874b0e8e133410d801b001e038c7f886a3031206ec0b4430f9846043c0258fef0cfe1e843c887a50f4607cc1588f8f05220b3c05d830f043a006c7a186a3080a103c22e84f71ece3d9429e8cd50aea1d1c2668309198a10c466380091cc6332408a83cb12fa26644ca898f12c654ec4a043cba37e50f44428b5f1146228481b85f0861f07cc14880bb04b63dd43a4874b0a160c248ce8021285e06a4398845f08b611743078f9b1e863c9424741a9890e1224207899c821f012c7f7867f18461e843c887a50f4607cc158801700261a940cd86b30352006c7c78291185a37d4006825b0e921d2c0438e5308ba3d9418487371f4a0084728864307a251cc51383750a7a319c47f8999119246944c7404b98461e843c887a50f4607cc15885010ebe311c787804b17d614c40d4852f02fa065c0bc800d043608845ac800904b61d243a5847b187a179c39b801f18f637d41a685bd08aa44c41e5947311462294827810f1332258c4a086812a75043ea39815d061e48fc1be8ea48097043c07181970012012c0538c45043a16dc3a48fb90bbd012e004804b00320874784840d0e92535a611c2b10ed6308c6208039188f14740274c2385621da43b5841117f607cc0018c4518460064735802d21c9311600980a71e11310615887690ed610445fd81f31e1e066c5f58019021e029c0718f08987b07cc0468d0706122df2616c1f3056230b261bc1f30562086c10e8ca71fe2011c616d1131f1d30760f982b104ce448499a821d0036011402386a31cd6023400e80bb03123e3a60dc4c1072218ec5c58bfd9a120f425fdc1f305621da43b58a3d14f61acc04e8c9302021ef25facd33069618425edc79104ca14ac15d8e8d1fca2f6c3d584cf0ca52f6e5ed83350f16028c67f4bdb85e20bbc788833b034207a25e4c79d291a40847ac802297870b043b44bc1926e1a0449d4bbd8d8236d25dcc69d0b6a37b2319c6330b6618420cac19502c92ece4da876c97533bac2a48d44972f15245cb424984be0bb412442138bce1d441098768974713344a84353890e13941a94b8f971e1d4a5c8c37d211620925c7c7550c9e1eca261c48b081a2fb21a2c3912032566c1a28cc90c22130c0e18e2a8fcf07c486c41e78fce079c8a14765894e03043b24b879fca14ac5c1cc25143d01760f881f5163a45cc02e4b818b6634c45bcd0ad0c212dd608385dd1ccd2d6620682211926121429a4b51911a35dc45145af8b4e16bc5a3c0a301a92d161308c9c80d30c6405485c100d1) (ReplayFast.packedGroup 6 0x84c38088990e761d0c67288851106222441087f51016214c41d8dad18ea224c220889d06ea140c06690470b0610ec06383351ed634c48df80af11f234e415140af914a2c8c05741e5a9ce33bc59f41499136052431781e5075a521a0f2c3ad029222ac2d9862f128e205409284d114c20b0c00a8751049a29a411d823d147a309c00d82130f761dac33f85010af22e041ba846d113e079435f860f0f12070429641e583ca223418a8c748af32e542b84315903e208c413880b10a62e9c3e0889503a61c2418a8893114a22742bc8d188293049400d82130e0205241d68a3d115633e43fe83cb0106406c5f280c30add052607b812504261c040a48649020e56944f882c90f221c6c4a0861f131d0526109870102921e941e588aa829305241d6c791115505260928d1503e2096c07b801b04261c0451e94870c2e191c724871b19f22f145f482cf172a0a541618f8714f601443b3850117f60eb4693896b117605245f843ad941225d49ac837d1dad05262218d2712d20df436083ad02923a0a693cee5104220dc7544bfb920624d4499893b0a7e3b944108d5497e32fec493891f124a2484360837d17e12fee0e98bfb06fa125c7c4882697f725a44ba83111c363aa238dcd0d0e352d466618b50824b1e8c0928d2f058629ea3fec649169903f63c581c5001a1ff412d8083207e1be42d9862f1a4e15c45cf80fc8ffb0714a508751134618bca4f87cf0601084e10988a68f9f39245e2421398164a2410992dc8f771d9c6a787688a8716e408542dd93f217c2015cf0d000a00ac9be932684271a9c3d086410a86084a151c7bb05ba1f3c3fe82a304e201bc5fd4d398d0e05bc3304bfb8f6e1f3c69487d10ffa05c4151826e97d31da43b58a7b0bb2324a3cac79505820b0c53d8be88f2b1e546974be997d23c0a5accb590ed911b601c85b30bc22c1c3588a7b068239f4511918517f60e442364bfb83ee01041104a3d97f61a747ae8a3d145a02a41f14d2f8ed21dac3598be8928f1acc4a34cbb8ab632ea693c5b313461194a7584c71b920e4437883d09a3f18ac7664d0ba00a21fc6b34d0180a22ea267cc79119eb1e2c3c4949f19bf10d42b74cd18c82521a5a9c87f16a521ce3d28ca2871721cc3ae435b86b60e2c22a84291a6133360f981f724e2426a665c5b50d2a34fa65fc64923aa32742f183c7001d07a619a833b036e07a2597c5b50d3a28f43b380a90032068c5978e14940b16d450294e6997b3b3443f8b98940b1a744e985330ed91a8e3518767140a10345dc4a618c8e298265dc55d00451fe65698b611e451f5e3eb87f8995b001c2df8d32995316d42ef85e129ce20f4653cb3f085e19da647c0d91ac528fe3aa87530c9a1eca37fcae70c2234cc92a86fe8db3000c5a48f4508661bea36ac631160e1f4c2d987a519462c0c39b8a690e4e36445ca810a8c73268c31c46978f461d9a103c01f040d0ae634a8c790d2e1b6c33486d90e221c5436b8023017602d415c8c8f0daa26148f38c97147e0c0a64bc1f305211b5634b8c790d2a1b6c36a86d70db2008c15c80b501761c4c388870f0d360b3c39c91b521f625fc4c38047060a02ac4ac90ab12e62b6449b84cd2a2932564fc8b6c992309ac0b2800f077e0f1c52d4c8f8e1e1c44a4391e885731c4438782b905d60bd4a4382c6857347a415782b90605321e3988677085e19ea642c73108ca118c641c6770cfa10141fa442b885619f260fc7870f12307c7bc4c75892614fc44e4c7185e63b22637c01f00420c1a635cd4921412f0e8608bc298cb34e449f4c558d5e003a629c291051602ec1844c4d8d923c8a622cfcd11393106612876898332a9c3c59117183130f64308580987322742a0889e8a672264131853300364b6a3dcd10f0f4a1ee261bc51f01ed30b62658a85184712246db931c983b096c7be810717c207c47c38abb00c612745e24be183e2096c7c3801d017e04f47eb4b7d9efa07c49358b7d1f0e00ac9318c391e9e0d842f14b7d8b662c1c86b85e0968f510c06b49b7830a50ea433d157003a26da230c46108be0024398836710cd2a4e05980aa851316fc09a8cf90c1d05e600b81791efe0a223b2c4ad0eca12a2542d0ab22a52a062f085df02122a0251cc0470a52122202ec5b30c7232d402e47db804604ec70e405d80ba1f6a517c8ab113a2ea444d49638b761b9c25b8ea68eb716ec20290870eb524b60d286bc91ff218438448c98c1a054430a48518c1a4fa471e480d8c1e2b9c37d47db8e6a07d493647bd8f4a29a23adc6670c191d5e03d84fc8cc71e743f9464385d2229a2e9d31b234613f2057cef5111220ec2a488831016033442987f50d860b6c13980af09aa198a057c0af0d0e19822d3c11516c9165e00291748a6b2d1c2d3452d81c204ea28ccee714723baa288c92d0072247a25bcda30cf911ee1cb8830882f43aca2f440f8046156c80f43cb97b629a21c2ca9314f614b415a876a85631ec43ab426d8c8e21a41b387271eea0f4c2cf8df3091e1cc45f041978f361d3a087c40d1cf5039e2628518810749cc3c484350f1501ce1328a5480973aac4cc403b881e121a00dc2b103e6308c3d187a50f221e8400d8003000a012c2f4803b021e065c230804500e60874784825b1eea1d243a580170916039c1b680830c86081e0108308832f302c01dc04b0bd2)))) (q (q (ReplayFast.packedGroup 6 0xd7e2da869d0bbe0b241b0835f068628123e4c61f112d1eee5d5826718a91e8602d802a8f2b07c40fb917306391d0e1ed87c88e5f16ec77c86e717be030c2b7808319e610c45a5471b82ae132c55e87528dcb12e444f46a786fa3a04592415782ae00ac3d08ac88d4711bc0154685848a297c12146058ed22edc3dd45ed92b62ec44ae405f895212b402f80c12166122a2ecc8b511722c9446045cf926e1d0446845cb8e82233a2d2c91f05aa24222cdc8c3116a2cec45c45798fd647aa2b0c4cb005512be266802a82af055c37a44ab91961d0447a446d8f12030c3c34441804615bc3728a0c8783030c3c4416582ca09aa193ce3f12cd055e3d086410d4e0f043a887670ed202a40cf8327003210342048c1702ae447a087c10f0ecd0f0635386410f421cbc3a787670ed2166c9d180a9168200641e081a3182d10ee3ce8fe687a31d0444743c7a32238ca1dad0cd002a028c82f40b383e2091454380b3168d0eae7eb8f3914650e3648582d523f90d6e4cc891312da257c2a48dfc863b2de4306431583ea3332187cea90547218468f423d85a21fb43f58ba710062cc459386850ac1084e3b58a1f0ed108361618c40805700ac60541e3a0424094601402b80564b7207ec8d51a22151401c88e481a31a8c59740af96c22db203bc5b304ce041c302816b034203f2015d289005601dc1098701001e1ef4068825b015e041c9b182c101f902be0f180d104b602bc5be8e571e9e30720f1c0d1015e01dc0b189a3178d034605787bd00ee058c4d1800f04261c040f180d10b66251c07e8b81024b0e5c8c240fd820e3a6a068c0af00ee1ef40f187510f22003c00d916501ce03dc5d5812480ef02bc00d82130e02191c65084c701ce09341328f7504b6099c07e879101a2034c0f58375071a0e247a4820d15a208f402884ab0ae602f48c28f4f1bbe0c7403b821714f62d642f3423d86ca084c380804b15ba3142106c36504261c0439889a302020b242f0804b0cfe46fc62888a3110a0c3c5af816d141617da0f5cbfd07a212a4257801f218d034e263864716e20e446e4842907a10346650825b098e191c00d80d1235e16cc06995a283c703f43c88267005602bc0b189a303c603445c083970a41078e057802b01ce006c8b280fd0f22099c44f8213113207ac28188ab0a820a8c44b40fd815e00ac6138a3d01fa16cc10987010036099c3a784c728fa039c259824d111a228c1098899041a078a07ec0af00561d3c263816313462afc07e41eb921225c448f893312d622ec36181498c5632f2092c2130e022264a3e823d1e0e46fc0928503029103f6057802b0e9e131c0b189a3096628f46138267049a039c00d82130e02178451185e30cfe1ac41aa83411cfa2e04a3e876b0a02049475580fd0a7a084c380947d047a226444881eb041a4e2c48741eb84261c04a3e889903d61fb43f789f71076427a07eca3d003603f45f241eb84261c04a3e93c9045608a42218051096214f42c08837107220445d383ab114617b43824163800e16e4a75402b805616e40fa810129421d245f482c314f628b42f2402b803600ac126874904ca096c51e816303d508f651089f924dd07ae44c8647097618bc07b86490426356c10681eb11190836167836513921e2c29e820d206a2242106c919124e247ca9384430a06355c42641eb8c2e084c0f1c891023a279c3f689f7137e22920b1c62f0c9200ac12d8749147a099430b801b04261c043ca836503d63c1a015c0af14a602bc4d1862f01ee192432386170036084c01585b50b6e172c2e78e49292e460c931852b052a464c3a387670a02049475580831f6e12c429e88a30426006c0f186c11126491c00d82131132058c426884f10761fc45b593c883c74ea448841639146084c0b1933f11d5058e109889916d620e45d3888d1a3e2db447441258ee20d9411e402b815e268c31780f70c92191c30b801b04261c040b1873703ee002418a83c70f221d1c4558365005608340928501047a254c0f184ac847b084c3808899237e3144442888711121fac5af8ba7107628849e48a3b16d608f45b683b4841b39f4106876106b5049611185d90ed900ae4d1820f0056371c09243c783ee10ec1e3820f1e1a1daa1e3c223078e0b0c53d8766887717641068768878f088c73e831906b70d7c2f2431585761e9455a852b1e1a176411142a38e022a7c672423d8426226446088bb116a15046a941eb98a222143f58b5f1f161694a574163815e268c5e241499212247c4998cbd1175049661c82130e0246fc44c8b3d110e2e9c44f889d1476140c6a98896815f02bc12d81f12942049431786491c922f847c38063006e1cda092c0af04b6528409281f10292084c3809487157613444f88b7d001a04240b18a61002a0b0c10e804100120d6c60e41638ee2084c3808d150b6616d407b91bf1f0e34343b98051110a208424a889a815f05243b881250036084c3808d15113602bc1b2889f0a8a2aa44428821112a124c1ba81630b6618bc6988611128e04540e181eb047a2d9c448423d8c5e09346618e05020e2e6c0b583c709a1058e0a4889b0036049468a80af113e15143b88365155222144108493112a228c1be8891112e2d443238267020e547463f8cbf0e66058a057c89b024a052400d826505761e945818a3d113e1dc4686830d1a2a) (q (ReplayFast.packedGroup 6 0x199c2a680232422107c07b804d08a1107e0038135083d0136742809f0d4248c49af88fd00721a7c34e8695009a37cc80884cb08a649542d88d310f620d9496148fd91fa098a489cd8522ce286a47ece8501021a8422e90eb09fa0fcc479c9d115a1239601186e915ed1f6624885770a7e1f648ef48c98b7621644b148518e66091c0768f86901b06dc8a647db8a6229ea3ecc03912d91e567118cb11e4a19d209fc0e1027d1bee2dd86e71df24eac5ef872f08da0be43ed856f085a286a359c0c31351076602d81d8808b03dc3aa8233009200e457d8869008a290c90d4353a61e25ea15bd3791319011607b845d0eaa08cc24390eb0916012401c87530d6619043d98c9d0c2e287c02282b7021246fca4b821b166a2b1c2f281f50116489433f80090a7a0d4c6728375110a221c5af8ba724de1c145898b391ab11ace07b8afb03bd0d8e22e90eb090e12248c78363133918fe2668a3e87c325d46d4897c865b25dc4c4893b0dee2572191c4c10c7d053662c814d1671077e024925083b313046b2875504d21eca0a6c53d06ea44c2025c02b009200e431e83e1099a132c00786b313962d3413390550d161ad43d981d9064605340b5804b054a47bc9278993130a265c4bd893f11fa245436184430c4a301a025c04b03ee2f3a025c6b9020643ac22e80390012012c0ef8eb7068213dc66288c883bf43ac22e8047090600644d5845719c5053622e803903be0cb487586b9101a053410d8b7704463d2402585d28d731ccc5e78e5086472c6c191915c875718f413083aa8d6701248f4465f919e0b6447245d191e62c5c47743e180923ddc8f443c38ee622aa1d5ce4d16360674088404b80720f9c025438d85821d343a38bc2858b07d43ca427f86760ccc05a8f1083db09847604049809200aa0cfd3451141012e02581ed1c9e29f2044c3971991012e21786fb296a007472883e08093055c01c846f08ba1474024886d0f46067c7b28f67007a1d1c266931b07aa02243b6867f009629ec359804700860f0c29e8cd5198a1b8413f8995133225f457f89412a76263a13fd1bf0f3e220c429865f1149012e28e845d0092067c01e931b01121db4202815700963744162894a8097055c0cf8f65099a003c024886d0e8e1474044876d08ba00f498d84050d7206943a581a102d618a433f83d50f4a00e4a018f7b198e2cd442883650096489458288a48113067c7b284cd001e147422e8049007a4c6c436874b0e8e3d9c04487a30f4a055c01c876104fe179c2e89403282a083c1f38737001203b48dd8167075618a402588a3071a51cc9128ea5172248fa2e8c51d08ba4c6c6e8894b176e0b16744947e84ff02940d182190589067e044804910da1e8c3d2851d02ae00e497a918f1c322fb403587470e96133477b800f04fe0da44f585d10ec239f404d9213058a0fb40d1819f01fe1ccc0b58f870fb1174601c851d231e27ac1b0800f00d64bd422e876d0ba229ec2ee873700fe088c0049213242203ac0b387d98096224c8df87d884ff012497a8e19099a14748c7845d02ae388c6ed84f704fe147422e804925ea38642668e2309ee21b43d18bed1bb615bc3d2803918de14f48c78ef70e961d1c035835502ae0c5c39985d11f4a09143b68295176e460c07a88a500720d9445590ef11061fd44508a23122630cc47d4a2391061fd444288430d0217243128271120527ae28e845d06c20da42d98d3307da1cdc075820180fe0022044c0491bea21b2027c157114d012625a87a3009e147422e8157007227ac2608089007a32246e88cd51d1215d4838820100923cdc4a58013051e357c0c442018a3a000c100494b80923cdca544089896a27ac266874709821e8c28e804f08ba055c01c918f01020224043894b1c4613dc66a856f198a10c45118ced19920022511cbf3242527ae28e804f13d5287e01c88aa93d71174a2c494b86d229ec8844851801216f422e8039007a21441a485d28403117401c8089040227ac7448cd50aea41c427544b58072311c131876b13a612d44a541dd83ba1e2a3dcc791202a318c17384110f7128461488d070311282e8838beb0d663d82019c1f905ee16b43c48435293e1be486f81bf1cc20a4c15a803301190e163d183849413190452e4a058bd2233c45688e51b6227c616c8c8a939f1e4441449bf822655ec796495391be233c4708fcf11b514d606a8a11085214d229dc0d5016a43321dac7350e6214ea06ad0cd076a03524a3cdb51c2e54c2488cd3b1119243e2b4906692131e449d948c19346060464247ef981e0e645a5446785c62e0c30243e388b600aa1afc96d0a82273a01ac7a102ae16d434e80e70c5e00d407b835f01a21e443d287470f461fbc1f189a308ca119c46092a11b8a20f4643867707ea1bf400a8403003a07140468d852959230623289a30d3a2ee4785900f161e2edc6e347ef8d3a16d47d18bb91c8619d21f1c4a9095a030466c8573085a19d21afc03501ce16d40ab801b147a1e443a4874712a652844d18ad1178a12a425681f71e9500d6073862f0d3a055c260845b102e2b443c880351ece290c65b801b07c500d631785b506c22bbc01a800903f603bc030867b0cee007495a40e78d3a1e8407382c906be1fbc260845b0eaa2b4410480e51066274470c8ca88fdf16d434e85df05924594950801b1bd5) (ReplayFast.packedGroup 6 0x245e4eb8cfa8127189c0e98b27012627cc3e8868d17c524567428a80921703048b049078d061b0c2a0890396a62cca2aac453084a15545ce48fd9dd213042b748e58f221e222fec5fd026e23267a08736918325ec221899682c350fc0b041d5844a0752406c039113900ce01c80328a2b00e428a47e38ee24fc23f0c15719f11dfe30f8b2a8e4b187c392471d9e8230b220bc45d082d1c660ab8bda876f08941db46cb817a1b2a370c62713c507be7a481ee83ef3d040fb46a18dce23222e9c7350ba5175e22e8af8866f31a419b459993464c9a2c7c9db24bd0e8e0fa83a282f307fc0bc457588ba4f4a2b1c1f918e1153e3738b5a811f117c6db407d9b420122004c07d001100c60188008805b00b40044025804a0022002c005011d0236002808c8007000c046406180060182031c00300c515367428c868a530a2464344f5914e22544468d3b112513be010801d0ade1c62267c96f12f614fc4b044af92e225b44b4896512661b247d4446b944a3aa2050c77326fe49fa04bc0a1012e26da234c897113e30e46b844518f623bba226c95b0c4222e220fc79d1489103e5998b5712310d6e135886880cb3e740324303913a14fc44f4289806e1a749d94041a04a0bfc20740378d423a1401b873503ea010401581f78a5230b2067c1810fd620849a98b251145010601b81f10b6a033c01b81f503ee00240f981f10e6a010402186a11d0a1a7434a867f0056011c1b0848b091a133426085010632028c0f48181115211a443b88951092224a0f4c2650f3a07a20c0ccc311290506477896112b6241c45c8e6d123900de020869f0b6a558401b81811efe0a2420f85b50202113461f922f02810a2637786ed0cd2008c17d828a84071e6c1a582fb05f2103a0c0c0370b6a558402082031cbe1d24132869f008616d439b8083069e114420f87890f0e19f40618180840700dc2da87372ac2010c742869d0d2a19fc101824d04ca0a241ad841f0202058c888845b052a229c96284691006217c43b875d112a07f418188a283fb07f44814303913e141c2218303117511a63f5882114424f249a988a308c712e41be8c7488a316d4377866902820e8c20fcaf100550e8e08080f286b701042b0819686971e6c3c587890dde32ea144c0410512133c0cb4289840609942da9561006e010434f869505120d2c93984af001a3e6c804802a86af229c7fd888c86971a5434f8041006e080c13282890b6a5584006873706960d6c3a58d0906ad0d6e393802a86af1d2c3bf8f9b0ad623021a5c5b52ac2003401b80410e6e1e2c8aa878f0e961bbc3348f9b16ea050407989a2840716d4ab0800d006e010439b869f0d2a3dec3aa94f91efa1d442ee89a30f362bc42688289079a0d2c1d18ce904050a2622a8427040749cc8aa40378b6a1cdcab0869f04b6397c7bd8f7d1f0e00dc60e40419d0a1a7c2da820303e63dfc144825b166a397c10e804118390cd62a488ef05b22472181c62117c50a262da82030d3e3dfc1448303066a00ac65a8f3e866b080c194c1f315a10c0e0f985b5030a040462b922f18a50a2610181f31d0a1f84015420380863a1434f86950056011c45582030fc209945148eb50e6a07c4434822328fa17742468cb70a5212cc2608d0d26da22144108b5f11463b8c2ec811d16da17cc36493bc840700ac0218e850d3a1a542da820303e2096c3f18e5f09961ecc3a84203915619fc1b282030f661ff4393947d11460a2491188a7110a221c36487eb174e49ec9e442898982116c6b285d7196d080e45580470a52132c13680cf091e38a42eb8755049a22544518365040622143ba86c906b5080ea3e87eb16be239c9a993c90d922b4a067c267020e32fa03fc8bd0a8222ea026c33b101a0cd2021c6a111fa010c026869d251101362da845d009a32d4067407ba6920d5a021c5b505120ca422e86a111fa013470490eb005e00e4742862f1be61cdc181858f040601fc02193ed0912466c03d857486531a7493e430387e21ba425b8ae680f73a1403d875709f2199c78f8d3085131a5445380f70d3a00bc47e86a11d0a19fc875804d06060a249ee8df085130adc01c88ab08ba37cc01c841f05120ca220fc6c908a225ea181c6a111fa0134875845d00721a7434a802f1d0a00846f9839d0606107c4cd897b131a1c74228c961161224fa20fd37908ba1a8447e804d1d0a43ac6f98039005e19fc194828925950ca648b890312162c2c483430388ba13048cd85631bce4c9a144c6c908ba37cc1448887174e1cf49878fa911a10a2622e8773136214f45908df100fe17449088008819f15c4004404d88ba0fcc1b08416805f1a8491888fd1d0a1a742da804d00060014235807f09f24d7c616854d0aa603dc3178b9f0b121cdc77f802f0f62166416380aa809b1a8491885b5009a00242348fbb07e6414461680f70c5e0dbc1ab404d91fa00e4742869f065201340fa81011ef6099412d8303019e03dc0238450819f04040fa85b50e6e18bc1448c4b08ba13bc896806511ca033c06243298d4248c447e8e850d3e16d44ce807b08a203dc317858f0e6e13d448a86e9226e2b9a026c6a124623a142da804d08ba118c07b862f09de13ec1f886670dc22eb4698841f099e03840118b07019e0ca2277c5530a9e13bc48ac02303020d5a026c6a1246213f427c935f1542))) (q (q (ReplayFast.packedGroup 6 0x23945f281e9182a3d543c8855d016611b413f838d06021ccc67b89a30c5e18f40c0820d112618ec16780410c2e1d3410a805f21ca3c2414a8467114e48ac0e98c2888cf0c4440088050fea2e9c4d6826f114a229c32c8b30871b0e5c25185fb230908563a68217042a082c8598cb30e6e17ec256427f953a1afc4558be503d230547aa87910aba18f431780b304fe0bae2608c4884ff1e44020804908cd07a654e88ab0d7e23943c8846d17ca02cc31e862f008215bc0f486f4821b2fac18c810c83d300843c8804100360834356808319fe1dac3b481e904ca04360d0827e816722ac35f8a9d0f2211b4a3b8be5182a14f430b80b32b4a3e4431e82610ea612cc08682eb022a0e3450288a30d821a9c4ae438d927a262c353895e85d707c45a78a1f094a018c2e28bc4821b0bac08640b3953a1afc47282f717ca1e44a3b8c1505da0b3c29e804101660e3456b8a3f112617a43178d6f130625cc4ac893711b60b8c48885012556201a56bcbe50f2211b4a3b802308623054020825b152e134456b865313e22d2c7a04ad79c92245c5e2438d8c76191c086c97f13021b044c140b3953a1afc5f2879128ee305423685c7016618ec175825b152e0834266838d1ffe04347e9806314650bae3a08f328167171c5f2879108da51dc011843111ca0bdc60a82ed0ca62d2c0598f4113e20f42059c791008201242688a9708cd01360f880b3009a0bac5a34aad89963a7254eca3f151318bc9284a3f914e47ec4514a0592721b0449d49f98c3217362e6848a93e327c49ca455983f23f0422e8bdd1bce4ae4921856309fa3a24011920d17951196262846520a612b42ac8cae93db18bc69549e9898200aa4c7c443200d13e64c78d0709f227a427e498f810e27b2026c2bb009a086a28bcdd10a2d25be2d781091c96122c10e83611e9116be10f85af0445144629f85450a21232e6268b6118751eae1b38647099a0f4c1e7842508a91e6e93a82628f1b358c2f185df01c21c445d645af8e662c7c7a442c197d60b042d746198b72263a2d7c53117d629ec08485af04421ccc7a485b186c217922d7cbeb021214c453d84850bca45244c74561915e23ac68f88e88abb1e1c3c482f91829101e4fc89e6832f1dc40cb43e3a6d622921e3c3e3078e1e8c8f443c788b613141e39053095a1564203853b216628fa203c45b078e414c2ac83e3155a1574203455b9fba40042cc4407898a3d9c71490790b6246442aa43c7898a35941f1845b0ab6101c5568a8920f215741e38f668abb149c8f4455b88b6131471a44079aca0f8c22d855b068238cc30c80150bf6101a2adc4c51aca0f8c22d8a43196e17ec1cb8407a00220cc39b43e388b613141f18d650ea6101c54b82670a4a194c29d85578bf6049229dc45b098a414c25685590a6b42cc657836d09150f8e3d19250870b0104455434b814a0a3a101c19b051d065e46788dd1196562c50240d5a7e222143f5822d04560b6493c9350808315844b780411d3a1eac9d9404192de15840cb86470f3620544cc80d504060d2c02082890b6a49cc9108cbb0a7503564b78561032e191c3cd881513320e142ab855b01aa1574a4f853481ab155c4b78561032e191c3cd899907c62a2482980d5084a16ba2adc5610f36156c86443858f3615844b78815114622544b78561032e1924446889b12de15840cb8647112e22944b78561032e185c4cc878d11260e14454830b114d1e36452837d26421e6c2b0896f1332065c30b8a9d0f1a00aa54ec73d0616238454b88fa8617499c74a41c5838a0c2a4b7d24f115225bc605478d92de22a22aec78d24e614ea2adc79b05ee16b43c48c730aba32ec2ad81bf15ad0c069398301153a1bcc30a4a3d8d062ef2068ca3d01a12b768e6889a95af07e48e290de9593408c447425d8dfe2afc010801d026a162412e8ac78682358a55fcd4d0dfd2af63118896955b131471d4aa18c7a2ab254fc5bb03f22f7477d8f411e16061456b916d0046467c6154a8f96ae21fe43f8f22930f1ce437bc97f237a24dc4c386f712e529060288a40951315646d24a87881a3e9253ec4c104b6290a538c00b202129ae2608bd283bb1e640ee8427183d29868b58c1494bf2d2c92c82410b7a185250aca151801294e1d080210dc610948a1486f84b621ba525cb6315d528fe2928bec8def1bdc4ac4689914a1a2445040b9947e02e40014a3fa6ea02e404644bd897a0e6425446d38da6292a518c8291df20bb439742b184be0ac2516c4cb1d9d28a63d1871a944b132c5384a238996085c08485dd2156123a0fbc5e11502042408081f6943f096c0f88243146602fc83e49eb84b607c409b89ea93e307c443a87370b7a49724f5c2431466278e05f806293af132c767826d0689101e2658e9d08b63d9c51c8e65080e1552073c0e70dfd26ae3158be28e1b1a0c68546cd81c2042a346c62508863ca47af870d0d9a1f44346499d8c8e2aca020c041069526663208a30932b290c1b08543a4b22bba22ac367285e115455985e7002e150a2cac6c90b29126662c888510422d7c24c8ae5151d1f9e3f392af1efa263e2db925c92fb1e647c94971974244c24b7c79b0e35258e577848a929735a45448f5c8d0b335453586849283539caad459584aa27c21a2c4c7151600346c88b710c760e4455d83cf03d60d142ca845b20a5) (ReplayFast.packedGroup 6 0x3f5c17f8062898f1d443a984c70ca526c633e842d19050856672854104291d9605c84ac8dbf0a940f9850f25a630522f9ceb30be510a66dd83c9820a2faa1c8c6310b660e44551861107922c1c070842913461d9207ec0fd11b1159600e801f071e314a251c6df11350efe4d885d10ee508e6020863d0dce3d442dd860d0aca2c1411c80391136227c454938d113a141c29f83750c7a3ddc4e584b3114e31d441088370e722da44508897077e01da11cc60d0472128a3adc5bb0dce183c30680390e6e33c43ad90870cee005c6d14b058b761b9c3068c151b32461c182802a94ff07e453f4b038e622fd257fc2c1091a0da41b08e7d23192bf62308db895f318642f14af783f244024edc1f1057647fa375c25b16f9043e3c8810e8b331ebc692452d86b2121a1d8c39708c908063188d2301121c446e041e5990202e2073c69d059216ec0ab859903ca1b0c41e80e7137a080401541e58b761a742ef82c9003646bc0f240e78d3a0b242dd86c3107a19dc4de86eb01ce038429689db1c15039e2dd869d0bbe18441d880e6921716ec1cb86150952242c2564ac7958e42ba4b6c96d18da257a572c1f11f292b5e32487e6959f14f49308c88954f0fcc4e84aa18b6a556a359d31d09190c5e18b86b2953b0d8423a8e08952305b40748baf04dd173639885cc950f09a464e4a6b8996266251fc20515922232502c37d093128062598b96935b43ac81d8e6f1ca6289a4d5c359133b3f74245487fa4860a422c7c48508fe25ba2bac9db0b1e35ec27e425783e2095c2ba89e090db376c2b784f680d31224245806906d920e64028f631ad12016a2d87668eaf276c05480a50eae0fcc96c45538a26021c2a98b208e33001c2e1850a86d7068c72e414f8b6a556c1b5845d1c12053c100c45d00721cdc07288331c32122c3d9800b0e9d053e260871910da16d44ce955b29ce0fc41b5839b07d61174454814f0e7a223c0848101003208049f6414f8b6a556ca7383f106d600e466a8f170cee1bf43178fc50c2230140a7826a8e3316d44ce800f2ab6539c1f583f106d6117401c87b30e961d1c28e940118221cdc1f6876d19aa20c40728ead002619dc08586bf10ce0454455943f06ca2d9444846c793b6490c27e945109f10cd63b9877505430cd415046c5916623a44928d8f19151b0e2da82c90d3a20f42ef8ca70cf51b063238ef08d5b07c457e8f488d4f030458e465980c607ba304c36111e517ee2608bd714d6290a29ac45b098244c425680c10a6912965ee81f9199e3d040c2850b190e12922ccc7a3102e03422a5c0bb000514ae0f98af1030a27344db450b8cee19ec21783f4894b2ba41c7444d8d7e365c567860c879b21fc38541c18516142c62981c10c1d0e3e8b6828a86e32d8c4f3433b889a480a199c7b119450c961338c9c83d31c9c43487b304ca09a40d8c00d0f55035e3d2826505760ccc19d80b5064a035a0aac26b14dd04be097805881670bec19b405980b206c451f80b30d7e00ac927808983d241ca02cca3f01661afc02c8bd105fa22a202cc6bf016628fc04481b111520e3c5e88be508ce23943c884cd01861d442b7802108620c5c8768059084e16fc09d8f5102aa020c1e685331cf20dc21c7c1b1147e365c05986bf0b6634c41c788ab09472f9435988e483d313348bd83671e82038458341b18112226c0d88bd103d2022435f8a3f094622a45e88039113a1afc4538a3f011206c45e881e9094600e444b889f097211ac41b882118ea2a4492744a397ca23943c880c30ade10c40418d31070b006c37a41e9912e227c0d886bf016628fc5e882fd001e089c01c8089114e110c1c288a5111a226c44e88a908d61a0c0f48838870b06c444a42fd97ca23943c882fd01861d4401182350862184a113ce4d154204c41308b1b0e66090c0ce8ed8836328fc6cb81b11ea222aa0d8c0b3147e02246cb81b1044e22ac2d986bf0c1e34c4132823d24aa10c475793b2847b178c0708d62847310c45f242278166365ca7d41b19b2e02cc45583010de9022651f80b30112365c35f88ab09464942097cd970709022605980891b2e04bc6b2879d115504be35f80b3147e02242d9860f1b2e53ec132854a811302cc0448a6f0055022601584a517a228fc05986bf011206c42d985bf025e184c1c8822724ba4eca113c45b09822fb4543848a825f16fc2d9845b0982010430484a90b3230545f6848b025e10340068c1b06d906c60598bd1147e1afc044860d0c1e06c4513856b182a402490f812f1e9209aa0d8cbd108b628fc05986bf01124ba4449860f022a380c02088a7114a1b14363824d00a208e40d892630256227c44a889711222234a6281d30c5608f411341b189822f4422d8a3f01661afc04492e91126380c30784a5008200e445288a717da122c280840d0a720db4aaf85e1029e22a444a8891111a1a0c0d844a5947e365c05986bf1156128e233879117ca23942368aa71841119e3c8874e871b130430c848b0baa0882180c26529f109fe39f879a842b25b4361896a8167365c059420d8f220104024871904ce1ff45c38fe5021a14aa0f4cba7135502ce51f863b112e2a7435f88ab17ca07a460a8f55112a2a7435f88ab11ca2f940f48c151eaa1e442ae80b308da09fc1c683010b7a1ccc3178cf70c7a0834500925d1815083654e86bf1156)) (q (ReplayFast.packedGroup 6 0x15d400687ab28fa16842d980e7025e01241a882311f8a29bc3aa87910dfe22ac686823d0ee611d444587c101b2189e44982d509e908c60ab85b300562b0400687ab04d613cc31384c10dfe08c439b46278b6600ac3a78ae106c238221a8c35111651896247848b17d645247a045758dea15d403f461d8c3a189c655461d918a18744c545758056055c4508575099a169e44b8625114d15d630b815714a2190a03fc8a900fe493a279cf4108b604dc581449588263d0203fc02b00fe4ecc1dc8267030e2b5c279414784d221a40078ca30772481c5d5407f91521cf430b83d5005601fc25984cd099613040a3818b0eae51f42d084b7092a0e4445c4495860222ac1328f7d14d200ac2a28b37110a2084249849506ea01446968b8124ba298c18d8ae4896f00ac1328f7d1e8216cc35f80590c1e24549c78013096d0e46498862b12bd062e51b888e828f00ac03f84cd11520e44455818b028e22d43b788c4831700ac26084cd0e7a185c3cc8575115a234431188dd0b661bfc36e823d0c5a0d840c54575899a00fc4468abd11450e46015807f099a22a439e83d5072222342ba8919119e188c01f89248aeb00ac39e84b3099a132c260888d111e185c01f84c90aea15142d391cd104222143b988cd0d7e0a242da86748b4f00fc12d81f11efa3e1c77b83e68aeb1c8449a44c99262188c4ad43e784b607c401f8f8700a2151424a8821110a2aa46fe82cf11263f5c09e81bb05250e460a3888c86a324643158928828f00ac2668089912e18ac453407f91521cf430b802b00fe010451289991156051c1b38351099222b447088cf11ae18840e988dd1b820e44044867f11aa1afc7918887174e1c2421c8e66828f01fc4cc802b11521cf41f3947d0b420da41b08897111a00ac30b87550b6607dc5118abb008222ac4cc8a25049a0f5431590d5125223ec2ba8893028e1afc097860f122a44dc51c414791f64ff45b2888b028e1f04682457580564864023925d122a006409785a7101d01fe454857500fe229c44b876f8c5622323abc935117a18ac4bc407f915215d439e888f007e01fc49a88bd0e43188c4ba407f805622a439e857507ce0d844478f490c2e1d5455d803f14ba22ac3a787af06d2093403f87310b6a18642ea848924320884280889306ca0a5409f87eb0eae4f240288aef26a62b64451413f8fee21dc13788a50cb61d7203fc6170e9e1ebc52e8abb0eaa3d2409f803f005622ac1268b17008e1c842448c93186e027408092d900a21d5c442807f26a229944b4407f8c2e1d541268abb0eae2214448876f00fe2b6c459476f8c46047449985a312311d5e3f58757112208b486792788eaf4d4411588f68e4300ac58b8047007e22ac7a08e1302020e8c6659219044205b4466889306ca0a54994413f807e00ac45590d1027e2c5c0238c93243212244498e13223a30bc44287eb10424f2451090a71145168e7e68b631d450f9e30b87550e9e168c32288ad11a20f9c31188dc8c8b00ac161848b196e186458745a38c2e00aca3e8b070b420b0c10b848a8b4322b4468862b11c115d630b85538e7a0d4444744ed86ce1044204815b1b750e0e1c1896112f600ac130897d1336478c56c82cf25de3fac0fc8f4115a212644c9445784b22eaa209c12b19590f9e2d9878c87b313341a843b9820e3ddc1338b9b090616ba12cc64504b21f9a1a8c02b06ce0b0c245861921190b0e01587311e8204042f140c380560b0453d82c301850bd624790011e8108562698541042a1dca146c02b0f2e291c3b482738a5e2962029c3d71a722c8c26a8052818729ec0158917008e030a029c7b71a5209cc0b881730fa2014c3da41938fd21fac3fa880b100609c413780cd0622064c79483d91371080e015941506d200ac48b82c1090e123402386191502179408481010432006492e876f082634b439083b90b46109422b40c381861774246418da48615d2061d111008e2bfa043c1f90406008a00fc45d003a021c00f8007051a06340f984eb018613fc1a88736831b0a34024818d23d10b9622e93dd0f4e44c2146c01f08ba238c1f985c11bb643ac0be92f3034e3a82101c2f509d5007e0438203164214740c693ed0072274473782e5003e05f42b282ad23d1080e00f89d108ba030c060903b0406376a00fc9d1010e007c22e8a4d01860a4c9c983368407021c1468e6f07d636143ab8018831b021c00e845d1abe063487593ed1bb6030c101848d09da0f9c1f980190312029475044ed9abe23cc19b420388ba0d84479918e831b021c22e818d06c2274447992331cdd063622e8d5f010e13b4737873303e6281c324818d0bca069c10144ed8072154c043801f08ba030c17a82e5060a2c84276851d0c5e191c320864903ae4d8452685a10b6e4e3c90a44ed803e281c27685b7149921fe2db85b910fd2cc61238245022a2cc227cc45d09f12d060f4802a963f006c4474863963e226a14fc29f10c503466a8864901a12cc616790a493cf0514a3e8b30930b260c0ab898484a7094c4f3459592fe248c45f859511b52cee39c88be9663526c597c11d0ee622145af85f52396226a288c9210a222472595cb131312187c49d4b27910a2c7e5af861b11412c6e5b488a6962f1904587c6b715012c263118ad2960b3c2c201871893c7091c4f18242954702f466f42ff9466) (ReplayFast.packedGroup 6 0x2b040ab802507aa0464686810f19ba228443388850c0e182c42187371e92296c1aa835d090611fc73e9415044619fc9c041198a3a21b2087c365115612cc4498d0d19ba227c4508885110620843fa880b10a6229c44e80cd11361464249837508320cfc30685bb025e22940298a1881bb024403f81570056292406e801b13e2061c5a6915d22b6003c3c88c6f038a089a06ec07f0de9030e1d5912f001d024603f802b1582055c3988f4108b6024452489eb09e60ed409b8b491e6a13343078ae706ea119c35f88ab1c261dcc442888b10421f0424d805118560b3c8b684f5111d024603f80910f7a1bd2048c02b08b602442668b03022a125422e807f15820604061826b111e1d443a087911a3a23d44918b671155030e015845b0122133424a8f411606038408a847708e6117c39a87311582055c00d8221043e224c14a8e7d0e960fec4a58767025e19fc06188ab01061624056889f02ae04bc449802b099a224445381810056116c01280dd0a220ea43f687eb174e200c59981fc81bb06040158f4101ba117444a94c5113a064c1d440c3830200ac3b88ce71c261ddc44f88a716ca221c5d38560812300ac22e873100fe2b040ab802508ce1d3c3aa88ab1c261e9412680c30122006c449836519ba4474442888b0fd61f0444f88a7112203ae1148895113a223408a81191d2e074c30782990d7e27cc1e640918186024206cc7a504d5030e52886f481231d3c3d28bd480ff055c1ea802b0b6601d4321807f06ce0d8409380910e6a3d0422d84751606125409a80e908ce1d3c3aa811501c21b0c45587a5049a178409783350ec2222c2388c530f822d9409c8892812300ac2d9807f06ce0d8409383d500ea02442988beb08fe29ec3a787550bc21e94082826a812300ac03f83690b660fb404887a51601024601585b300fe0d9c1b0812707aa01d4048805b02a902461ea8075005616cc03f836706c2049c1b483ed0122036439b8643158234cc08a80eb021e1a740ab8893114e030c3c8876b01061c2414a80ad0c562252087c02b06d20fb4009864300ea055c84d810f018722ac686816080ff0f5432180750b6600ac5608157004a177c50385e30cfe29ec358869d17d604bc7b3807f026237cc39b848d196e030c1b584b31a5a1dac1ba8791115634343b98885110e20845d3889f092625b45998930826316cc39a8f4108be03ec0708d3310d21b54135407f80ea00ac560815700fe13cc1da81b080ff292401585b3140e2fac03a81571be63824908800f1a5a358c03f839504c204c4433412789e63822061c02b0bbe281c2f18a7b17d603943594085805617842ef810106c24b8a03ac075005501fe0158f41088a1a6470440258aea01fc1ea802b004a01d616080c3040500962ba807f0c2e00ac1188025099a1c9c2308db90ebe10a2012c07f046200ac02d86171582225c01286e511350096015807f0c2e2b0401288ab010a224c2ba823110e60d440ab81950d3a04bc5cc8897111220ec44187f5110a208402d80491a1a003c03a812704c2228c1e4c5b316aa113c38b4195810a224c015807f0c2e2b042ba823110e60094455835100b6055c1ea86431a1a37f44428883111220843fa883b112e01d40158b450966049c45185b3153a27b2093c61f164a257a042c02b00fe185c5608575046221cc01288ab001e016c0ab83d50c863434390812f010a1dcc2258261168a221438b88211146227c44b846317fd021603f815707aa185c2ba8721025e00940158ac10462016c3218d0d0ada135443988ab001e15fc3168883110e214c5d388a7010a1cc439a8f4108be125407d839f0a6e178c2f083690cfe1d8422c8b2b086e1984093816d0ac902160158d5f010a29ec3af8c22810b357c0158085032a121c1e485e6832b16cc39983690baa274c3b68beb0f1a050c0ca8c528f1b4be45fb4085805602142ef4721805616d434e85df1e161be61b08f4125d1190e015845d0a3a01246ed84fd15a22f346e3457f805601fc30b8ac1113e185c03f857504620094455802b158221cc02d8d0d0c5a222c3e0888910762214a1f857f06a118b6439802b00b6055c3f190ef0b66125434e80d90bbd15fe01585750966208403f86171582016c686857f0b6a1a745ff85df239a11d406c457f805601fc30b8ac100b634344558157114e01fc2ba887302ae43bc4438ba7005612cc452812f104222741ed83d7112e2ffc448809516d2151c16c8f290afd1356015807f0c2e2b042ba823110e60094455835100b6055c8c588172b4a3434877888311121fd441d8a0b00eb224c1b2889b111e227c45388972502227426a8ea8804b01fc2ba823106a221cc015805b0c2e2b040ab80390f22119c40b87512b4a282c097824d1126020c45386430cfe29ec3848091003a02b423686f90b6612542098737286634cc0128115111e0a5c316841b0ba20b444158229039a1fa43e587f50fba09c426b80748e1315bc0118e470f15190e015876717d611fc790462d911e0a5c3158891052e0b443168311035a229444e81d10e8518b640087ff0fea2294138889d09aa346a315c62b1121161e47f85868c57223c168882b03a20734452874311390d464398894846300ac03f861702ae15d411887a50e4e35943a7947d0b661bfc11e836908fe29643b54231805601fc30b8ac102ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c5608d2f22561a5a1fec3d500ea004401583fd089e130422d8a4301ba4e845778ad51639113e02d81570d8206c21fec02b00b6055c1fe88690d8244cc3d543fd8056116c90884c11329032e06583fc889b11341b08a7c87fb010444f40cb8f22104c14a81570056205c50588930e4e010400880cb0cfe39d43f082cf025e004445188a7112e110c1fe872512b90ff61fe889a882f01043f0879102ae1c2480d846c81970044451801107aa1e44065802b0e4e104c3b38beb034601d420b84c1089e2bbc8c985e4889f00ac20d8a6d09821c9c00883d5094e34b475f844d88b629f49088542888b158447d441b92e2289a20bc41700220f5432180410f22032c01588171416224c20982950a0222945f5819100ea055c46a891d0fc225544af82cf082a14f426b8be52502406c3fa808310025694488441780220f5432180410f22032c0158727102e282c4498413052a14044528beb0322055c097807509221f8416783fd1266234448c853f082b35545af811f09b61f5c94043fd89220094569837d0972211c5df87f5038a09bc221865b0e49032e3cb83fc8193032c064858a882700ac3b487db0ed50ff601583d7851a29ec2988b00823f0f5c1ee802500de26e403687430da2047a1fdc64b0a6229ec21443ed9e8212321ecc6c9151d0f3608e85a28787116c5e243b7802e2bd21d5c04315410ea62da804312810db649b89231d2e2ed468f436b814a3f72139c681114101fe46f87411301004603f862f00221bd20cac02b0ed209cc3b3401180fe00ac008862f0e8e132c0ca925106a33c640d0c0d7156a06845f542378dce33c20cac02b00fe18bc31e801109820c3c31a87470c760654104c01b24a1065601584c124a20604015946112963c6433f823682630bdc2ce8aaa824b49742444119805614749dc401180fe18bc92881250ea601fc31e802b0c5e063c31d863507aa006c03987910f4622ac098830f03020d9444881191a1a082466e83fd110a221c44487eb10422e9c41d88a70456004488e889f00ae228444a8897012a12e41bc868c802301fc31d863d005604943a987a300e618bc0c78131061e0f5408c801b0f220d9431a8891030222ac6868cdd110a1fac44e8893076e045445388891076220c405820907fa19fc3ac820508de1cdc7a481950bfe296c1ae8e7d282a14045f5848509b60644111806d0022539c9a28744832b19fc01586150cea0d040ca8bc1090e227c2808ea8823300ac22e8118841322ac6868208861f27c44f58f40841300ac039801b11260f540c0820919ba221c5d388a7061e1afc42c867517d62062187c0250e0a227c0fac443112d04c6015845b13e21cdc8bf805e824b01fc31a863d0c7618bc015824d0e92099412d81f5003651844a58f190cfe08dc22d805f0262049211bc89300561c6c104c12f004a228444f8895298a229c44e888d112e226c45284b908862ccc29f830f03a60f5c1ed86e110ca161c28487c10192159c4d341f5951201fe0fa807f24a107d60fa807f07aa00ac2d9803f0772021433f805d06a212cc26582c30e6e4e3c2b88bc71e920c741b08375140e178c20b820904223f1424690dd046e22ac37388410eb508de19e803f004a0f543b887b31a1a12dc45383c3110a221c4108ba709261c1411b8956858700ac23a82c286a300ac0fa83b9067a01742d980850cfe00fc03f802507aa1d5455d824d04ca082c39a8f4108ba2c0c16180e1022a0da423e92190442069c35d91370d7e1b9c4558365223a2d9447488fb115e2a3c478420b80561cdc7a4820b133d017622d84c100b90cf61ec802a84631ba433e4227918e080e39e88ac83eb01fc9d94091a57e265a03fc07f01221bd2087c8e10e82261207ac8bf0e8222b206ecd6500b60364537409391ae1d044b340918f7a0374048807f00562b040ab802507aa043c04984cd068a348c356846702321cdc8dd88ab1a1a16f42dd90ef24ba2214245848910860d543b188a7044203d445093450b9106564ac891d11723f3c4ae4093821e024403f81310e6e0b14048807f021e04c439b8f4901ba07d418e83410036224c3de802b1582055c0128093091a011c105820f0ea21db45d987910cfe04bc4558c31113e058444b4093812201fc08781310e6e00ac049820b09021d52049c02b0a5e39f428083d51582024408c807f021e04c439b8f4901ba07d418e834106ea006c3de8157004a122c25980930f221d2c3af88ab1a1a088c22688a711420654a7393448127006c015894b1e3219fc0ab812f00562fac0c885010302224c01281950836347428885d1113e071444d82d118ea14fc4118827117625ac5d387c10dc2024a0e2c7d912bd06560ab889f112e064e4538443187a2cca0b0c88702732e9c59988a6826300ac39985bf0b7a063c92e81310a5e2fac1b690e50e96122a098c02b091212343a58f250ecd046600d802b0a3a012427b81190b76334c679410f8036024403f83d50056016c0c384130262043c28e81df09ee16ec679410f84ce055c0158187001e1ef4098802122ae105400d80dd169a1e441b288ab14a212cc02d8893012201fc5608d0d021e337444f88a10d7e1ba430388830e6e1fd440588531e92229c44e88a5067a226c0668a1900a61462098cb4d0f2222ac0158187001e2944133805b0f7a006c06e809100fe) (q (ReplayFast.packedGroup 6 0xac22e851d023213dc25984cd0a7a2b72038c01100ea009c08d802b12961e4445588a30d921dd444287eb004a2d7c2f78375011a0cfc20c8887174e220c405801b112628a432a8d0d113a228403880cd1afa0a641ef408d8056252c3c888ab0036345c02d845b098212b47c2805103024a4a038c025110a220c5af87f50be217bc137827108320cfc0d780df00e23572014c1d7060d009e03a81570eb200440158049010e009c3c8808d0fc20b3c014811f0cfe3c643b4876702f6043c03f80931e6a27149b482950a02224c34086870a7e25fc20a8922832b4e7c0a8c4072709047e0148011004e023420b8075010e1f8416787910092055c097802500561bd400d889324e62a5ca4384b3099a194c08f88a700561334259812f00222ffc0ca81a102a225a429f8974834324cc29f893482a307c41be861b108e21343fa87d5092e014452b815123e20a5413884d70efe25920cac8a3004a05fe6a08896823f25fc4ac8d1d1a8224da014c02700ea021c015828d00521bd2046c0270f2201d404381570056359420d8c15011a0a341778e75184a239467f81b927c9023603a8027023e00ac3c8841b0ad615a460a804902ae157417c81bf02f639d4612817f051e0a2c046928a82f700ac3b48f630ecd047e3ac815700ea047c087802b00b60124049807f004e1e4420d853d025e009444982e30a0209cc0658812823f009c0158791083601d4008805b02ae14f42608049025e009400d80731e322a5c449867f1cea1dac280817b023e06464c588fb118a3254a58417b8056247c4748d6b124a22cc5b688471016214c68c411f913a047c4bf89890196564208fc11f1302230ca8788f8823f00944468b570197346c42d402782ae01d4043802b004e130406580730036016c0248011004a229c44988ab025e047c4fb88870ee61dd45cc85a50a82248208fc8ab1146224c01584c108b604bc2f785f106ea04545ce84ad0a7a0304028937f0ae6221463787eb1fae52bc1b28181244e549c7e793cc819700ac03a8087004e130402d88ab0092055c0978759002200940878093138a03d42a0879f110a2d7c06592b709562db49cf40cb80fe1e7c4438ba70195021e514802a804f22ac0248157025e01d400880250056343401380870f3e22143f58b5f0236006c0c388a30bde17c420c833f114e229408a88931156047c91383650302549c7e793cd26a627d4457411f84b64d5c7eb8a1f017e196208dc0750de9032e1398812810f00ac266805380e61bd2013c0491a1a22ac0ab812f00ea1d64012802b004e1e940ca867f0052043c03f89c51206173a014c7a50341009e0248d0d1156055c0978075002200943cf888516be474c9428741114e487400d8893004e1a042714027804a34343cf888516be474c2408887174e35f4441885310161fd44108889095e2c4c3838b330e0a0f741ed80cd13ca19843db8f29164624c40b987b500de15ec0298027005101d60ab8011004a0f5401580750c86032c45583fd08c6343415f84130f4a05ec097846f0f3e221444387eb16be2e9c043867f0ebe03fc9099285090212bc58988a707ba0f6c599840f126224e445a8b93168a23aa07fc3671be6191c73f84610019021e06588ab057e104c0ab83fd00220f54321802b08c634340bd879f11161f044438ba7110a2d7c3d280750eda14042978beb0322046c07f808707f606c2043c8ab002234343cf88891076221c5d38883101622145af87eb0a6e04bc2b6802507aa00ac90992850902116445382c9126224cc49c893b28322dec1c084db17260dd4035811f11d634b421b88931062341c04342c988862da42c2895b12ba1b4c064411b825e22ac00880250c8e19243a492130902046c462895f127a2c244c5411b80224a14097802507aa00ac51d85ef0be2166c1ba8115023a09540e98d1f023634b4222870b155e090c16789f282f7104c3d286430056118c68688ab00ea055c2da869d1b8e388433a867b05922fac35f843302f605f432487731a5a3d04449888b1c12339c3e08197114e28fc48886c4857f0ff406583d50c8600ac2318d0d00ea055c008802505ea0afc237869d059111be01584cd0966343445580110f3e2214410889d1146226c7e38896857f00ac26684b308c622ac0ab86490e8e282c40b88932426476423782bf032911be0508885111620845af87c10bb237fc94242f5852a0ff406583d50c8600ac2318d0d115601d423784710c920bd42da88171a2e4cec5dc86750cf61d241b486bf02da3ab43b989d31192220c44987f515220d9413742f588e2192432383fd01960f54321802b08c63434455807502ae004490982f50a5e29644e980a1110a222c5af87c10c4e4a1217ac1570c8e00ac23192130c9211bc455900b0f3e22144458b5f0f824a140ab802b0c4e274c15a836905ea121a238c46f052a0ff406583d50c8600ac2318d0d115601d40ab80110e9e1e943b182c908e61e7c9098471110a222c5a28b5f0f824a1431389d306d2121c39885de89034d644ab44739be61cc455944718e9e1e9406588ab02ae0ff41ea86430056118c68680110fc61d541268471113d0b262da933b0cf60b243908f1688e3004444288a716be04bc94288a3112200944428b5f0bde10644438ba705b2229444b80c9101111be015912b0ec21d3a231c5270996) (ReplayFast.packedGroup 6 0x5bc3a1407f82ae1d6401584cd256e1e940398a551a4226ec255810f00fe093407a82db0329062e320818a839f1e646684159914e2c2c451404d82ae096c4ed87a501ae056402641cba39a06be25c889682f70b6c0a840d58ee2014406a853d288105de0bb8aee829b336c6b68d36815b016c9d94091912a227c44888a3079a2272042c93f0e7a2342013c25b02123e02008c02711520044927407589961eb454b4011810a0044448402590be216c5af8a4f02990046013801107aa00ac03a85b9242207ec22d802505123c2c9918675267619eca7380e9199617941b4847d08f20064048809504be0b1c014824b1dee2a4c0314029a48200a204ac1fb13c5024612d8dcc804b00ac03a921108b607ec2dc81af004e004401288a902f6082c097809104b604046e6821b008e11dc23e87531ed2451433f8f7b081608bc121841f17760c6c4558e13022a1f94446832d0f3e229c2f680631762317c4438889015a24e44ba81cf174e20ec04a81ca8487096c0fd82cb0f66400c17b80e903cd08be0158047025e001c00881af073e07ec013802507aa010474e88ab0a6e0b2c4468e63022a03a40f382cf22da314421b88870a7a2e9c4538b572b31079e8e287e4812304bc39e802b044e234446a88dd01220df40f38e41165105ee015826115ae05ea105c64100ea009c9d9825b02022df20f3c73d11a2237c46a88dd0616233a03ac075004e096c9d94075805600440d781b9004e009403a8649168a2b5c0bd85b505122a742ef417b80562d14265817b242e4e340158b45099612cc4c6893f27c60e0a0bdc02b168a132c259803912fa04bc9c6898d127e25842678d4080eb00ac00881af03723d0401383d503ce132c03a85b71a5a0d845e2873717ba0e846b18021086610c4320874719e21e1c90b4075805600447a088311c123e1c93180750baa49ac0bd4075805600440d781b910623e1c77b926300a23d0470485b5073e079c26584b3004e00941ea848d02f639245be909317ce521c05490eb0032102403a88ab1a1a08bc14c820b0486263214ccdab12ae35044ba4243802206bc01581b903ce3d0470485b510623e1c0289263091a14040bd8be721d63924a4383d5004e0e7c77b8b7d212602a400c840900ea22ac11782950966082c4c4895b12d23b945d4881f0cae0e2a117c4b3005624c44768ba917f1082e7c38ef700a200ac26584b3041608ba03ac79d00ea4314121828d852606ec275422f825e12cc517420ba90e29dc3cc88ab1a1a226c1be83e70932249a0f3c02b1e821d540f388311c124e847c389f91d3e17320f3c02b0b6e0d845e2859683733d04260844d168a06e42db8361178a290a0dcc83124b23e1a0d7c02711521ce40d788a0836349745f0907c835f00ac26686470aa506461b383cf07a610947da8e7f21190216042817ba71a064208fcad515dd021608f80850167191c19e4085823e02141128011016504662068e330a6902ce0078bab111902be59d88c6810b009c059808511521ce439e889521a6223a042c027115202cc44a87390232089400883d50056021422d84c1179222842da82890cea1cdc71081d7163a10cc25640858022228c39e8119028a00340138011004a0f5401581af0f621e7445580af0b6a0a240bd86750cf6223c35f8cd702360214597808b1a1902be39c93db1b860cc4057956e835f00ac0d784cd0e4e2a548f441af8056223c54a8a6904ca194c2da82890cf6046ca7385af090617920c8c027115104660139251004e22a4012812f02322db45af885f01660514006801100561cf444a88a5111e2ab40bd822e8233004445140b38022228c0128011004e0464059812f027e08946608145001a04745b6884f0fe23a8c455804102f6229c5b68b5f10be074c3858191118224fa0c8cb5f10be0f8a0bdc02b0c8e0cf43d5413fa3da533434592bb16d902ce01392510022009c11293b3023233040158641067a02cc22d84c114de22a452e8645041622ac1b485d515de1ccc30c838d05b248640288bed052a224c11585010fd604fa059c011004e08949d98641067a00ac5358119198200940bd85b70b7202cc45582d91e5e3a8c5b287eb07c2221455494d312b502ce186814503224f1c0d086e3016611020d0c799141a079c213914283231e641128cc1061a0514449808305a21104798801d0fda079c4fb86bf16da228a0bdc011004e051418693b30c820cf40158a6b07aa021458b86a9008e06440bd8a090f32294c1618d2d2309064601581f324320404464417b91560b640a280270022089445481191982224c798829b0fd21fb43f587f513ee221413783390cba0efa08cc14500220f5408c811f0b6a0a243208ccb0cf6021441e411f804e494208cc02724a2009c008802507aa16d414486750cf61afc454816d061a0514112802b0e7a223c08d88930322074c08c411b83e60614464411985362c52049c8cf151e2352046c73d0a0e41dc62188ce80eb303c3c08783086d01c625581970e821652013c157114e00ac514802700ea0044038811b059e00ac68b801b1296224c3c888ab0f264dcc98082d50d923f5c08a8c3b13ee221c3b98e130a22016c7c24071805628a444f802b004e046c4a5879111560f540088d1711461b240128775110a2d7c2f7837510421fac03a808d012601c444a40938036))) (q (q (ReplayFast.packedGroup 6 0x12fe0ab812f009207e43ac80870eda19fc224816d0cc2249c4c889891b6a2cac89788c28893112414544b79fba1232019c1570f2200ca25ac375238e44c44af42ef94fe0bba258c12f11563c8c79a44af910e2e9c17c89c48957171446444a783e2091c7f18f86891f123457f83690bba505223cc6950b6a19dc8cc867520c2462222ac5c31fd910e625f8e10885716dc2d843ed90721d7c561817d17d50f5e3cb8f55154a304a1e9c79707ad0676298819c817b315c6c280bd0136000a077c6e70b8627848b780ef08561dea00ec0bd003908667bf83690bca040410c83ec8703192c23c435b9e8214b409242c383f20e3c158c381052508061708a631e2a02e44d941c383f206fc0e1856305160e0412541ff83fe511206cc6310b660364266908c81b3080406c8461001a13341b387d30c6216cc312848f21560b0a06cc6310b662acc23083670fa62c1c25386cd20e611dc1ad80d91812116c22e8f41001a40041e9843908aa28a435f867f2abe1b9c15888ab11522274453873d040623544678f2303a63834443435b86ce1c4c73340d988c218c425380d908ee118431883670b660d6c00682c286b711dc31884a708c201041f3835a894f0d9c7a08101160d10be33d867703ae10bc7cc41259e820492250c01f18ba274492182931d125072040c8390a3a02044e886c6845f16ec117449f8106105a20cc41902ed085e537845b0982290c245821715f10f3e006864710d213341b383e703220f3c135845b0712461430c8e1089371d6404381570f5613341b382c1122e121a06ccb8901b2348a03dc5d300f5020628e80810ec2317203dc3f30b763eec75b8cf3068201ec011449783e22782249c8710ff611f600884d88217042c6dd447b8b721ccc41e810b10fe0eda239c517091211cc2454479820a36ea239c40d0a7202744f742f186d20d841b3845b00720a242da873705e2145214cc8690e4e44cc14c4471830a315c574871888df267c47944639ca641946cc89a906de0a3a228c9c704bb16cc3178a7304ba1ec43f944498a960a42220c00d1eea42ea1e0c79901060f04220425184a222ca1ccc44907321e3a224c6f10de645c46078023185626844d18eed08f612c21cccc0f0fde0e644d18a5f0961090e3cc82430b590c1e4ba8979117a18844bb812f0d060c1a222c7af1b0d109e21d879d04be16b457b8a83086a409a199c65314620b8a06dc09f01b5079625a82ab03c9021e04388a882f723544ae895f11de22e44ad8a3f02f50976199862f144a0972212caad0055106626087af0bf604643a741ef943e07ba20acc1b17162dc431d84488827116c4f8406188b62e7425680c100c1103e5258d36880f1334745440581da220409e43fd95f628921f3c64708a225445a040ff899a03fa1f1c3f50cf10f863e38a8d1fd10f7e0dd8a0e81a70d145b78f7501a50f7601c81f11f0a0f7459a821f069e029417b90030fca04f405c8d8487bb3e143988ff107ba3f5c3c0867d0cee101449643dd81c204f21a7c73103e200e459a821f014a2e14a3582cb1ef61bb40cc834f0cf50f6e17b8c3e80c3018465781ee877f1e6431a86dd15320b24506890f0ad6127c50a42c98f3229d2163ca6d1aca09a4329411f88b6130402080390cfe1a2c16386ed0dde008c60a811f22623d9c5218fa31f6e0edc669938f21350b1e345867f008200e416482c708b613041df438d8082016435f80390982116c16483b7038e0e341dfc40d0806290c245867519a6170492e438d8082016435f8039058f0b1c7d2879487171bcc6b28c150bfe44c2046c73d115a023446c402180421e3a00ec01d05f613aa1c1cced0b6618bc647413b8b6a18bc3739187125634c45d68c7d210e19d442c867d22464254842813a838b07144bc4381813602e21bec5b50512178219fc0f708ba546219ec9750636256a19cc8bd063622e2198c627111d053e00885228087010c0a7432d91360c6e2a2853f101a22aa181c89f06064e9c4554317a1722122185c78b0f0e0bec3718708860f25d44bc88bd0f9a49ba131c1f30c5e18ec31e82630f36117431b873f031e1d342454303913600e418142f9881e2ccc45a408188ba14745d980811ce62a9c27c42f1a10e0e742198674833b14bc5f5851d13a638e44e141698e6212220b3c167033a05a2109c769184a084a0b8d3d10f3a0c041328e8d05ea13343298ef905e205c447e42f584ca1e740208a670a1e1b7c551843a83cb097c54182e103ca45a2177c1f9003616ec54f88c90d4a04dc0c28fd885db27a496642c99ece2fb4577879519624d0a0bbcf6702ee2fb2061c3b510ea030a163c45b09823d9c65b85388587281c2ef83d305862c6435d42c38bbe0f4c1e7869f1bf503ee2da864904720a242f085df01f61be215fd13303210a660158647099a0d9c0c883d30b3e3d9a0dac5b50512129203bc1070c92099c0b3816b036a01dc78e8b351bdd09265af94aa84870bdca88913b018202f4814422f845e2f7a0fdc62f0b660c5c3178663060220542d98ca31ea630640fd8abf02763fd411e8475237508be18b8ef8841701040ab82ed171a29144728cf5182a12840e1824883f716cc31786ff0c22305458840d1902e03420caca5b13a10086010801d0add05c621684310d4105be2d98ab10bc101be364861f0ff101b6036806f02e2) (ReplayFast.packedGroup 6 0x3dc4122803309d602e4009809b121900ce0198025004200ac07d92508067009417b8021193200ac3c888390065008601282f7005607e4010805901821e4447284d517d620e421a801d056619b401140c1805601647a08021004a0bdc213804103f20edc06080a901e23f5c3f280b9052606ec09e89e109d5030617b81f91cc22aac04e80b9049606ec09e89e103110166010802504860bdc2138041005607e40ce83b700b2038c06080f115561b2c04e800281e302a416640c1804a0bdc0fc8fd701e21f9202ccc570b8606145154021804a0bdc21381f900b2008406083db18ae36140c289c10136467c3f28127aae611c2060c02b004a07e4010805905ee109c0208f41119227845688f850a2e11cc5f6848d099a13bc7d2813d15d204c2010c02505ee010401581f901822324093802124b20d1c7b340219dee0a4c73784eb17de0082093c025005607e44648f4100b20bdc21380410fca091428b847317da12343a583470b5a1e2419b8cde8183009402c824305ee07e407180c1049621f4630902901361b2c00140c1804a016412182f7084e00ac0fc80f11fae145c0608bed00c50306a4f80c1210903c607482b118c1038e0128243008222a421382f7005607e461585bf026e33b480490031fae440c53c82c30b5a04c407187491572178487d405985ee0104015879111ca1354267883907161bc466f8a79185644f2012c0251152006c37a8025115200ac0fc80591192006c2d980f1089e21a42668647057d03c601288a902ae07e401580591e822b4409788c90b66079404388ab037234342b680f10f3e09842258649110a003c5af9157114a04544518b2d0bee1f2425a40f1804a22a401581f900b223242d98f4115a207940438d0d024d024e45c89311a3e257a02cc025115207940ab8087005607e4003819d012601642dc89fd1c26116c07880ff0252049c0c2852903862ada093c8a902ae021c097815711561e7c4428b5f250a221c5d3947d114e120451d859b1a3e225a078c0d90c5e049a02cc093005607e401288a9033a001c0f2801b02ae021c44e80f105de16fc676812f08b60ed40f388a702ae18a402c816d0fbd079e0158025115203c467685bf05de024c0ab863b0db22b9c179836f05864d3a0b6cf3502ae2714455812700b21d245e0824709723402078c0930056009445480f100b604a6130809481e30094454801b010e22ac44e89c50a8203c2089c1ed2af6358408940f1804a22a40f2801b1406024c01288a9003622ac0ab816d0252079c07880f483db170c0ff4129910e2e9c4418853005607e40ce801b0eda04a435285c3022607fa0f3c1f9056a09e405c824a82db54ac3cf40f181260094454801b01e2170c4db957b03fd03c601288a903ca006c0ab88ab03f21e7c44188871116214c5d387c102520a540788293059e254c12a8d9281e300ac0fc80f1201205b2094c02b03f206740f281570eda309425f4093804a22a40f28157010e2274455802b03f2045409b80ed01d204a439b8e1308b6024c0da81e72a5610bc44189d51016315c4db8241046a01ac27083d50cfa1afc59888a283cf06d44548157115604bc3cf95992392229c2f6888711962e9cace41b59152055c30e898512fe188445f4093804a021c01581f9115203b439b845b0ada03a40708137033a001c0ab910703ce03fc8858537073e1d84358838f08b20fe421b4025804a097c0da8093088a2bdc0f381ec8403100c65c41ed84be2a0c57b82e1005607e40f688c90b6e4dd414641ed81d23184149919f0552000a0f3c02b03f20a242da88c9030a10ba0dac025040243ea012c025249d063e405850708f9009e25c889a804b024c3ac802b03f2009414485b5094a23241d18101199500963ac80271156024c44e802b031e07a43d995a528fa00940d9898b1312241c49c41b3914a1d640d982ed271906ce455889d28fa00942a0879f110a2d7c59c8887174e22342b69285147a12d2012c979124225dc4ba88bd0d0628f41ec802512ad063e013889f0056063c12c938c831f00ac320818f09822aec9c6418f915622742a0802b0c82024c0fc938d04b62aec7be84b31e823e1c02881b11dee08741578f7f0d6e0da42468409031e1dcc3bb86bf059e1ca40f381b309d5063e44288211dca226a049c0930056036431784f30b662f72049c09321f5016602c84af0961024e01387590056096c43782010f6629b411d830e804f1d64455889d005607e42658e410e72009c0f68a2d0126248c26b88bf130643e412d8b89031e383c1e38959151e1afc0978a9f0236232415e89cd0891024e01584cb0c5e2aec0f680d909e60e0a013c02b1c82132c3ac88ab113a1cf49278b4513320a64a3e8027119e23746d888e1115a06d40e9907711be1c1c0128092804f00ac2658b451332390414c947d113a22ac0fc825b157639241d1812f004e42ac38e81011b9a3e0c10d836904323d9c33f8e630786223408a8549114e2a3cacc43c38786257a013c1f9002e009a1e1c02b04b607e446483c3012a256c4ae80e926ae467c03143a3805607e4144811b119210bc1d141c383861bf226bc02b0cfe2a7c344424385ee0b2412144d58f2216b20e1c2f30385133e3c88805006507963d281e482db01243ac8087006634340ab88ab0f3e220c429812f02da22844528a19009d)) (q (ReplayFast.packedGroup 6 0x3d0401090ab082202e400c84cd01460e8403280c50ada0b243c48239038e044e3a38ac6820b0094335809713a234b407640fb8ada0312078c83b1536227a076c09703e61bd205ac09703e602d434e86f4816b0094335809713a207cc05a8cb101e102d634a91e8813b009404b828704f627440f98733000e30fc018818302fa3d040108d17087602742b680b500ca03b42418fdd013e031401183ef0cea03c6078819481db008404b8733000e30fc7a0802502fa00c44e881f3013a019421d856d050e060c076848d01f619d41f483ef0032532401140fb800e30fc7a080ed091a008404b8733004a05f401889d103e60274032843b0ada345c14381830cd610440ca80190146031401180f1872a0a248f440ed812e27440f98d1701770d848f440b59a2e02e41ae8cb1134a02d400c87af0912028c3a7871f27c902e62438cb90822100c33a40b59a2e0d7465889a500321ebc789871f0e9d027668b84cb215628943d8848709123f7465889a50e3e3c4a04bc007187e3d045688385000e30fc7a08ad124a102065f591e88063060c0be801f227243ac011842d1d1249141438fc0804b001c61f802500621ccca9989d08063333c9218292804b001c61f802500620166667802d052500c6012800703e627447ee8dd10695009601880250822100c33c4025800e00c479380248063001c61f8f41091212342668609103900960038c3f1e82006401292e9217e076c658848d0916132c29c4025800e006443587330b6a31dc8f440078042001c14182850176333c0128f41248600b4464800915a200c402c80970102038c4da852f040e0f8a040c007050a00947a08283199e00b44648ad1004202ec0188059012e00249218081040e010429c83e521b619e204bc169091a133440e40818062008400382850506333c0128f41248600b400480bb00b223245688279010219e486d8019034a08848f4408187ea2cfc201848c8063001c1418025199e3d04568802d04f2345c98491e8804b001c1418ccf050a326c2e1845d0a96005428580251a2e513401882b90dd20a2415e40319936116c01282e708ba22ac003854b0506513404e8097113a170c667828500d6286c4d883d5084602e468684e11016220ca954025800e0a1464d845d0506333c2e1854b002a142c05d802100b2320c4d8820715c6038c07d4007859e008444880250062020464d85c3030a26dc22d80c101da1c6478584552442321c00b840107fe1afc8b38023289a27fc05a8ae9115602e40ab8d0d114e3b6437e877d13da221444387eb174e227c0038113022a182c7b780f11fee094411440f1919e234468f88ac800f326c22d8007142e04ac31e839b1b1207b4266815a81db02044db8185193600c44ea80ed289a0aa42a691e881db02044db89d51936116c0c285c3000e00c4012889d2ae603b407889ff0dda26c457180fb857a0a2407d813a81e322a418188ab2a56220c0c7835281db02044db89d5006255cc04b8ae9004a03040c285c3000e0084020820707ea320c4898059057202e40eb82bd01b2114a060c18506322c12040c03100423d0404080ed199e170414080c109820c1402c867d06860d2465b855b091503060768ccf050209d42e08031004a227416780c1145220e40718d0d11561ddc441880b01e214043af867b07aa1362078cdc70de903b60188f4111e61bd2071c7911071030601893b28103020468b88a9289a00c466785c107de0a0433d8231051243ea040cd171e8223cc92840338982130a018c1f3199e00cc1529309136e00c489f4033804a227400d88a9059e008401987311e82116c08d89b71efe0abc29586bf22ce016405a82fb11561dd4441880b01022c14785821907aa0ffc05c830309b2141c9ed40b9899616a2040c69f24a100ce0f98ccf0042326c9c78329227e4b6405f803300b202040be82771e11020664b867921b63dfa02cc9c11d8900ce3398c971efe100c200848c804b008401c845d003e326c0198309004a06f464b8f7f07d63e5a019c45d289a27741f8851b21d613fc887817d22ce0a443999490804b117464d80811152007c01c80211d8a009427e83f311e61cf416b402588ba326c04088a921d650a447990fa804307e4015802108ba00942ac8ad10a3a4942012c021009222a4012825b271900960128021009207e4015845d0e6e00e40198869099a2e243aa83630c9a005c35a8a710c7e0b8457b910f080900ce0fc80210056117439b803303be16e42d981b8806700ac01081f908ba1cdc02c8025006616e42d985b710a2011493180b90ea2030423f818c818300840fc802b08ba1cdc2dc85b7248600940248039091a146c28f90eb27e606ac3d986b7182e180423d40b9809239249d940598996404431b87548067008402488a9004a00ac22e803313e243ea019c021009222a401c802502ba261a012c021009222a401c88ab0056007c0fc912f04c22bcc01282e100661d545378751001e12cc26583030f66016439180c121d6226c0f0816b0e72041405c893681830094015912f04c200840198a6f03f2007c579800f00b2117439b953d01da012474492430b6e494205cc97f140a260202cc2411dee059c9f740338c92077a012c44b04c200840fc802b08ba1cdc00f8feb048a13ac921834d25fe3bda010c1f9004a0bdc01082610896) (ReplayFast.packedGroup 6 0xec429083c680d700840048041115600ac5568a2d000604bc2658023001a0cd43ba845b082a0ec451384bd22620b3c51c83c71ca62a142d9862f055a05e42314009803622a401581f30006002417a82a504ca22ac2cc86b9025e1e6c44e889f009715040c78d348013006c4548021004600ac0f98003112200244558acb025e1ecc691806b0096227422e801f04c61e6c6768d650e7e16f40338acc80d725dc4bc8921117a1d5c34182d9191a2d5a025c01b001222a40108acb1156000c2a090ef031e220a004c023004200ac00d88a903e600e444e8009113e01ac0258079800604bc18188a729c2229c0c7885d111a022417c406b913e006c0048003025e00e444e88a9004600ac06c83450d120c0c0c7885d1142223444a8c35114d012e02e90090e7e0162011c02b0006008c00d8f770772061c4e588a909661304265804b0606227c44e818f0a0e229c41a80308047008c1dd93b280b3130422d8372806307d42c04025822a1ea2011d3b300560084a1f863d000622440ab804900b604bc011879111560cd444287eb0f52045437a85b301b245f43198ae7001e125492a88670e962b82011c02b14161bd200ac26b1f89002631a86dd025a1e649e38c1f03ba450c18f872d0862054c3094007a50e021a001c02b0042001c01286bf002a002422e889d1e82315c6c2809b00d6000c0118d1701c626d44558e131e160cd41ea8de11105008e001800700123d046c2845d18ae026c03580bd113a005401288a90062008c9e8807900b23c2a03cce8521f5016645583030d7e0f5404084e08063001c0048f4118ae361404d80311d0a4942018c8a9000e00247a0845d18ae1cc40608219249d000e00380091e82361422e8c570136000c05880c1017a132c51485a90b561ec40118f7f08160ffc78540239b0a315c04d8126801300940038c9b004600c44e888f325d2002401692430cde0a2c02c8079145242ac43591e880f3082403c852f23d101e64e9853880b300c44798209193600c4011802d25d205a4266800f002a490c0128c691382132c686848d06aa22ac00389d10cde0a2c01085bb21e623cc35f889121ce47a441c8d170e961d1c19a88a31bde22144f39505114e204445e88b9174a22d2018c023000e333c2e0828700b219ec1a180311e4e373a018c023199e0a1c2e080590cf60d0c1f483d5193600c40f9806b00f212dc44e8015004a1afc280853901c622ac68684dd01033db43b940798046333c14385c100b219ec1a181f30996267202cc023199e0a1c0f9800700b23c9c4da8e8523d1016666781f30046016424680991fb90166667835906c201644da9299199d016601286670cfe008c14380150d7e001c739809700f2132c4e090f3115634343b98887174e227c45088970f7e229a011cc9b004a001c0108129199e07cc01186690cce0a3c0d3831913aa01641ae836100324b5c35e8111014a284c36d87110e2a1c3c244814319221d4202cc36b0919008e00380250252333c64d8059013a027c245848d0102132c0114081810220e204fc35d020a0062011c4cd096600c444e8015060600842e08065199e07cc01286bf000e140423f8539076e277c1f4933b032a0dd421983a10dce22ac01180c70ee622144448821107631b42c18956813b001c012812900b2044a018c031137902063b18beb02fa0a3a02cc007004a04a466781f30b82326c00a802100b20294053809f051e12843b68065030619c405d808080470c0c35f88ab0ada031401186e90ee6228c6e18b2718c9020600380250252333c00a8195196e10cc26584cd0742008c37380fa80b3001c012812900b20d0c3388f270919016600380250252333c0f9801500b2133404080e30a9e1bb41d08d2d23d1020600a8021000e009409485c100b2019426584b3193619ec018889d199e09ec99d86bf115615b468680810eda02ac45480c70ee603c4444408188fe028c0ca80c51439016600380250252004c66781f3091211bc0404015804a001c010845b1936016400a80090251005622d84c1196e00540764059813a116c64d8025000e016400c8033016a046c094c9d116e64ba208dc45b00b200640198113999e07cc7ee40b5805a333c2e083e92785016604e845b19361304003817d016a121c5f68059020b1ccc4e8834325e502d6003845b0982027405a82b302fa005c01081051cde1ccc4e892f3137a0d242328538820b001c22d84c1013a02d415982ad04fa2b448f440b582fa0a2c147873313a24bcc4de83490ec9027622d84c1004a001c332803b0cd239d49c792e9051e025c00c89b518f23a146fb809d1ba2122a04ec4c108b60d641a083c70952139c1db409780263c9c0d44025800e008461f8f41004a05f404b873313a2027426080b50076006465b80ed86b20d841a085348077104401d40b58cea26941f48cb700310276012809713a207cc3998007187e05f404e89a513be03b204ec025012e0a1c13d89d10e66001c61f803103063d0401080b5004604141a0809d145223941f689b50ada123404f80650189027604b89d1020a0d040128183016a008c04e828703e61ccc0038c3f006205f47a080210236123424384cb099a0e840328fdd01b6031400a856d05921e2411c81130d79046e04b89d1020a0d040128183016a008c14381f30e66001c61f803102fa)))) (q (q (ReplayFast.packedGroup 6 0x744558265004221a49284021800604bc00980090042224444688a328fa2cba00fc8a90e76004c004800305ae234c0f49212803b004c00480030f3a0b9c67a401b8036163400d85c70709006e00488a30056006c455804100722274009801f02ae44a44548303003a25644b98937031e207c850401d803e055c454830d003622ac01591290012003c00e8457271900763cc86410ea24f1c0098041061644a40018021034209ac66f878503e601ac00e8c7b10d616e408082af19f9007e015801b1156010401c889d002600240018021025e007c45483031142019c4ae895712be063c423885d067627ec03c893080cf006c4558039008200ac00f88a91142000c09780090042019c03c800f1756229c44b861f241101e632480130012133407f886906ce11842768cb880cf006c4558039113a0c34020802b003e22a445080130012000c010830700f20034019c4cd0c8e064200fc7911416228200dc02b0026226c0108891061a007c45480870036093c01980211122000c00f88a9009222740048013010e0b640ab92231106202c3b88d0d114e11f42808887174e04bc033814f130203fc595401b8036000c0ab8771002600240109213032e236c1fd80fe80cf006c00181570ee20c340098009004219fc03393692426065c07f86470851019e33f80030092227400980090042224416c81572446222c3e08883101622145af87eb114e1dc4686812f0a1a11f4090850102461db414a831106262fcc381857d01fe120200fd38d0042025c94380030d121d643b88009003e061c1e7401f861a008444882d90132221404b928700061a245af80090026003c5d5801f025e51f404d848124060c0c44b84b923a1007e0108003012e1a240049287001e2eac0f9801300d6225c00f830d0042224416c8099110a002404b928700061a243ac889d11462d7c0048a6b0042000c56288210ee2004c04e90a129a6019a04ec6231119026e2658b5f0fd6008444882d900260024001832504da228c129859a80cf1dc40048021002607cc035844117560f3c901935b112d007e22e801f0e6e357c03385b71599026639d877100120084009800318a21dd491c88cd237a29ac18140978042224416c800900062294197814e80d7011c30c8b16805b132445c4013802600b401dc15724a100ce00488a2805b00cc03588a90036025c2e580970076004c001812f005a00cc03588a900362714024889d001206d4015802111220264455854106be065cac68fcd18ce13a43408a41095d0266016803300d622a400d802b0042020204bc013000600b4019806b1152006c004802b004251cc040c79105d501ae0198003025e00b40098009004222443ac87391246260c45f897f0c4204fa01dc033005a00240018013004201045bf8086806727a401680130012000c01987590092006c15587a5088e0e4c631808704262fac1828c2508b60b1c0cd803b135611242554033802622a439d9409002600cc55691e88067004c0198025113a007c0018021007601acad183630abe4f741538175289a0a2a035c01f0076002401081772ab222c44d6403b88b6002401081f313a22c7425683890682290a019c45b00260024010879d1d1e0b1c2b5803313a22c741c384ac806710ec7478c15037e0b9c17a845b05260a2c6e88033221d00b6009802b00b64942012c003025e22a4455804b27b5008e02d954a802700ac260801308b60d842458cb70b6e4e3c7ee401388b6357c00940198982116c347401380462744260845b0006009493184890032004c0548a108033116c01292630066006488a845b004a498c0198019005a130424589d1004200ec9d084c114de03741358a25161900ee260800900060084448805b0c922a1c4548b0d0e7a010440d88df20d6197c4559077029d00b6012845b24c610e400784c10912122c019802313a200240018021016e01144d682e5119206ac6b28855064206dc2ea8164804b008c4e884c108b600240018021144e12b496c843124ba4c741ce872710d20d9c323844f0b22009401c836303d20f3c3558380804b36e41db853909da00ec08540238982116c0048023005a4dd421c89628047116c6af400980d618bc01580d90b660024011802107063d0422d8b03026a08f41b484750e9e1d54012910f06423e7a012c06b0c5e00ac0048023070616cc06c845b160608f423a874f06d200841ef845f1e8205bc39a80970102009400180990f22557c55c8448813307044e987b2812f0024011802b08ba0e0a044c157276502060ab88a900124e32035c0090de90096010802b09960024011802501b21142012c08721f600260158003003607cc4548009099601ac012889d04fe38c2035c67f0d1216cc31781f6804b00844488009008222ac011802b155a06045168003099601ac877888511061fac405808908fa140404080970b6618bc04780251a65025e0158009145a229c01088910012010445580030046006c454802b145a2ab4097806b21de221c5d3951305b202243148b57029e230a044c01b00560024265826d24a101ae2698009008222ac0158aad145a132c01080230bd2000c29e854900d6221c5d3808904da275c4d783270542257445c8fcf12bd02260158009155a28b4001812f0046020448e88b912be0e445ab408180560024516802108b6) (q (ReplayFast.packedGroup 6 0x2e3a04dc007113d02666ff86c927050246414872e810f001c043889e811f1e4406840879146226c0438089114d021e01c889d0a7e021c454850718d6225a043c70128fa00e444e8791112e1c0429f90a1088631ac4118501174e1d9c33f8cea80f3225424888a30012224401288a700eb01e4484807480f300e4451802528fa001c94484bb0f22078c09780870cfe227c4a38bb500f1021e00380030c0901d6012807480f301b444a802525121e440f1812f111e00e444e80031126244444c82cf0a06438444b80310546223203aca6d1aca1134329406d804a229c44a888d04b6228c012947d0006224c44b8067115601bc454928908b629bc03687cf071901b6001889300ce22ac01c889d03a62b7c42f885d16be202c08b806c80df096c3c88a6d0ea6521c26384a7093a1f3a036c0031126110c283831700221a4434985ef00f2137a033c6c90291010600187ff03aa293c07b8c44804b228c44a888d02ae22a4943803b0c82000c44984c1141222ac16a8a6f049a001c9d9825b1122019c08e88a50d9e2d9200bcb431129001e00380031126010445584cb002e28b43d680250e9e1d4c126809700ea22441b2806d005e1fac4428c2f0a7a022c251402fa9ee224200bc0870eb2132c00b8097064a494200bc4cb010e010445580031126024404c8895002e1cf401788a70406168482e88df0b6a01bc22e8e310a260eac047873701ca20ca037c1d3008222ac24880031126021c14d82d5113a3b9c44587c106220934702929a805f005c44a80990122223445380411156132c0178abb0c5e2bec44e889700de228a017c0031126021c14d804111560b5444881811d2e200c3ff87eb149e3cc46b98ee70c5e16cc452889d005e07da00bc0970132005c04d889a802f02640018893008222ac44a82d5012222440c0809d118a257c00b812f16ca01746e5409d911a132c0018893008222ac448911d147202640c08087112a0a6c74b882f0ffe07544ad8a4f0c5e16cc5cc8915025d026e22d84cb03e22aec12d8e490e6d02460488099a49e021a048c4cb010e0104455826d01b21cf414c8196802f024422d8041115613141e385b5012e28e454280170aaa026448a84f1112218bc577817701aa1d242c7409988b6539204bd38d010d024604384c50f5a1cf40368891152e223a036c02514d6303451680870eb208940bb85250a760dd4a6687590006224c39c80af18ca4c844914067844a0604455815711521cf4112888f02ee22340489251186e16d458b4025899617e2004c2250012226c00cc0410072000c5e4845b0982007c012805b02ee0edc00c8059038e029c24285391486100c669913f0b82426a00cc4c10c920bc410b40098012000c4498039113a0104112889b00ce04bc00c88b5127624d449e805b1152141c341801d0f3a2464168829b109221e443888570f863384330806d04e100762608a6d1aca099c0bb86490232290a00cc067098200643ce8e8d17b20b1c13483d3044d0066033812f098201040018893044a00743c8805b08ce29b445988c3117a51f44628653049a0b440bb853117d60b0453d88ad0ed2068c215801900a2432c11583e106f61fb45d380c8803b019c0978041007222741128003112622a444a801d12ee25e404b850102ed025e341861f05360b4418b8849087e21dc43c887116be2e9c3e18c5b16f62794138807986ee26e200ec8a90a0e22a409780031126007404b80790c3e229a04bc8a9044a1a2c3dd873d20ed01e60018893109204e443c401d918651f446284430039019e2608a5d0c9e223200ec683062d006e0018791093d0026004853d003a006c3ce889b023a130451391311aca38bc02883750c2e08b403387ed025e0b7a00dc01d001214f408e81450082089400188930606130400d8a27226222a4028837500ce04bca3e85f5109e2d7c3f8885f296228849e489fb295d019e08e81450f322824717815d0be50076004853d028a010411293d1004a0c0a004c145044a000c4498009003a007c012891d12be20bc0a082950f2235a2012c00308b6130401285b505120bc48048cb709161794072859313b220ca012c45b003e194c537805904d6519489f401f8082000c57187990dae0f0481084790f12116c2608c15037a06dc40e872b196e31e200ec0091792226a004c1450082089400180091152055c3c8812f00361f8420b82cf24e63cac1e58ac8803705140ab947d025e1e4408e82250006224c6b2865307a6006c16e94b08037055c0a287911aca194c1e984c11c5e04bc02080031126089400d801d124e52bc49d95891a3d00760ab81450f22359432983d3098238bc00188932712054200dc22512ee27240a840098082227c44d84c1028a0894004801b003a106444a401d8ca63fcca89401b807222745048013831e21748e740098006224c01c889d083a063c3f440038012552c00f801b003a004c00181570092111c3dc8393025e227428088ab1a1a0b3c3be8883101611f200dc01b112a007401285331132111c9564025801208149d9801d0036225413487a5088e0434631402184d2295200ec0870e7a0026004801f084a223a004c01d003e223c0ab88a90026002400182f51ffa28dc30b864d130d007e00d8894803b006c44a8b1f003a000c00f8c9f0042041c01281df1139008601580130606) (ReplayFast.packedGroup 6 0x5294a3a400b8eb2055c09781b516d90016015803f000600140c384cd001a002c019802f04b62a5c55d803d014a1934398809501c203a4099926b166a011c4e680290fca018c0eb879107b900be01f8005030e002c01b8005030e0604005803f000e000c0ab894b0f2222ac1b2802f244500de04d800711520c0c00b8039113a141c01ac035105a11f201ac8910006224c3f588a3111a107444a4017800e0c0c01b400b800a13340c3803f0006224c22d8035007a005c0058157014e22a4455804f1f82334c092913f21d6122c34d94d5014622143f580592999028e326800311263374618853d0d7e0ebc89840598e7251d2027c00306ca22ac4488181013622742a088a319ba0dc4446403d800a00d40c3803f1f0900d626686470f89002e00284cd0016005e7a48c4f07121a9c51a400b800a133422d8cd306b6061c0038ccf227e122c6528017006a0edc43d8039001602a201ac00321863c2200bc003112200140c38181001a133401f809b000e252c28e87910e922274455836503d6150445186c506ea02841e68885118a22fc5af8824800b00fc0028157002e016c22d803519a6194c7c2805914de519492e4017807e228c04d803f000a005c0ab894b0f22007c00188ab000e099c56b81f1199e00f4027809f80ce225a01ec53d1a1e384c97e913f0079019e36480a1110a092444d401f800622ac007803f000e2eac1b288972446221445388a30d92218a00cc32d0135005e0018893000a252c3c888ab02ae00fc04d8007002e06041b28037112e1b1419c81c500ce0cf200bc15703e2005c48b8ad0802f096c3298f85014a1d5423b809501c249aa002c019000a00fc0018017013e02dc00f825b039e3e1405280a301c20d3a05bc8a9013600e444e8507000e0c0c01f88a3016e2a5c4488897114e31ac00440b797fe02be0038303112e026c28380ab98d6229a04fc7fd24a1005e00c8005007e026c45580170ffa0e9c6e1815918c900660028003007e001c2608a6d1aca2a5c12682670032009445583650ca61b1402180af1139001601f8007000a1ecc02f809f013a009204fc005007e001c3d9800f002e115c9284017800e0c0c01f88ab0006224c04d8037067e227400b80698136227401f88a3110a208444d8065a142225a01bc8ab00060d940c08036805f2d8c017405f9156000c01f8007049a099c12d802506ca0c0c01bd253005d001601f809b000e000c01c889d0f320014133825b0032225c4538141060611ac25c80cf106d00163cc803f000e001402f80030eaa00dc329810301f23d04032848b0912388c20681c7212d01961088844806f00e400180370b6a04042ed94e71e820804243405f807e1d1c92880370b6a040408485df062a2bc2002c03f000a1d1c1be9250800b1e6401c803f000e000c02f80db008e01a459a821b00321ccc39a8f4900ca001404f8cb10171027e2a889c080d3011c01c8003170a083c1658ccf1ef6066438c925c80bf16bc10f82230e6a2e14034403f807e027c05586bf02ae04bc2dd8e03006a017c60540ab813e00fc0ab800701561e8431785b3058a034c05b81630c7102c604d889d0a82001c00188930ee6222441d80b10a0611a2058c0b1129d02ae01f81570156229a02fc45b0982016c0ab8345120227c402c805f072e4972058c91b125e052445b405d80ba218401840ab9816027c01f815700b6130422d8345016202ac2dd84970e6e017c30182c48163000c449803f01621e44455809f00b6055c1a2809b009222742a0805d10b6293c3bc889480bb18a402e40b1813e00fc0ab834508b613045368a97077a016202ec19f05f100fe01f805d113501862ab806080bb4a24454805d249d02be0c092891152026c28388910006224c00883570006224c40188010fd6202c7f48d6d09b102a6454873b000e1ecc6b28898813f226c01fc02b015200fc04f80391156001c22e800301360c6c44981df0b76125c4808737185e3d24444883b114e01ec280851d16d21ecc691889680f70fcc22e8ddb00f500fe04f80391156000c04d8007077200fc02180d9009222a44538897114a1c34446409f8006026c449889d013e02bc44880a901760ee431780d901ce22a4453889708d620fc3e080b1111902ee0578891013e2274001809b0636224c928894b0f2222ac1b28aeb110a220c44388891042202c5d3883b114e228406688950176225c25c843d06f2151c34640bb815e224404d800311262bac442888b0f821fac04f85bb030e18ec0c082e901d502c67fd8894815f027c2dd849103e227ac578409f813602bc25984b91eee2254452888d112e02a406c88a7013e2282057c491015e014405889eb22b63d045e3830e8163227404d831b0006224c44a88a50152229c05a88a9016e2284058809f111902de31785b3122e0b0439b848f1e9208441b08b06816b0a6c341850709261d7204fc7010d0204bc61a809f10b902c64528003113a026c11d89cb030e04bc45388970b4e1a040b09251042a0eb2057c89d01363b944108885015e08ec4e583b9025e3c8c19588aa815f124405781f1061e27ac2d988c8815f227404d8ee5104e1fc40018893112206047f488948157116c26085bb12164612054c1571209029e89483bf004902960f88ca503623e1a051ca3305fe07ba04fc01126c90276003805b0982))) (q (q (ReplayFast.packedGroup 6 0x22440058007004617a4004802900b61ecc00e40298006003c4488023002e12442f4800911560014005809b2b16065c02086268047228c0098023001e0014317873d01ba22a2011c0130052008c3a088be8053002c45188a7001e2244127800311260a5c16880170016026c69d88030ffe1fac39e8a4f0e8222a40a6836d1156273c0974017800a00ac056802b001e00140aa80170056003c0028647010247a200bc00f001600144558017005218ec32390fb00e2043a014c005001e005c0aa802a802f00ac00580070ca20762007c6a31132005c007802914c20e62014c0291145003e01488a3000e005c260800b001e22a43d98815249d003e00b800b001e003420a84c1000a00b4017812f111e026c455889d0a822254455800b0006224c3138d430ef100be22d84c10b7627847048397121608fc256402d8016001400380030092175c7b280431c4500a60148899002e0014260805b168a47a2014c0050006224c01488ab005a1b2444a82d5111e2e646a18910805b002c453402980520e942f48017000a002c44a807500f2253a014c005005600a48f4800b002e13040028007168a00343d58084805317a400b800b000a000c449805b0052113c03c88d1123224f445a8099115500a600b805b0eb200a400580050006224c455810f140603d404c888e80531d6400b805b001600140018039113a1e440f1841b05c614f42808029001600140874029801604bc0028003112622345f98019919e236c46f93690196563a00bc02b0026002c4538019002e00a4ad28bf2802f00b400c800f225e002c0028007000622ac00b802f113a012428e845d0086225c5678066805f000c455800b0136150404f40298f22552a007d12f001e00a2016c019225e003c451802984c2002c002863d0792030a012c9b909c1006644a8005111e026c44d831b003200940058003112622ac9bf8d430c4d0096002800d0032021c0198bf28033006400fc89b1156225404d831b0016001400188931bfa222c3e083308033006469180d90f2222a400290fa803300643178617001600140038003004a1cc439a8f410bfa02543a48091003e0ccc4df8beb01e6066488d4025803218bc01c8007000600942dd84ef0dce27840778a31046e1e443a38e230171009604d80270c2e002c00280070006007c3c883330a023cd418d8024803f002c0978003112600e444e8005000e22a404688a68033026c00f87910032009e0d7889a803f0014279800b000608bc3a784b300320bf443a86f1181e438400f82e30a020096005812f01360174453401f8b662a746b14019801600e444e809b000e22a445383030a0e00c40c78834802f22a439e8013800a223a005c089000b001401f809b0006224c005801704ce004c00c802903be227400f802500b622a408f88950a0e53fc424402591320064014936e803f027401540198026005c191802a8027001401f8013000622ac00b8019167a2214410801f0016026c0038025113a225c013889b1f8e228a014c01704ce002c00786491efa01da012c26702be2b5c0ef4013802e002c002803f0136001c01c889d240a00944548303002500960028017240a04bc01f80070016099c04d8791169a1d4c30b84b309a22ffc451831b02fd007e00b800b000a00fc01288a902ae006c00f4025807e005c005800f1756493a00bc007013600fc005802f115200a4012802d002e00e444e8507060600d2016c02f0052005c0e79250802f00bc4548007007e002c01480250606001400188ab002e2cf402f88a303e222145af88a5006e2aec259803d005a472c24c403d807e0014005802f115200a401288ab000e005c0018303167a22145af88a5006e228c367806902be17c439c81150dee28cc7eb8a1f00d61bac77b8c6f212629e48628b8507ee13ea01bc6170c8247ca014c02f000a001c001812f005600dc45587b3005200f42608a6d152e0934448836528362d9201ec029000e00bc01b87b3007e000c4548005001600ac00b825b03e206cca438685011500de01f88a3005e00e444e803f001600ac01b809b001600fc01e806d113500f601788a90016124405740379152026c01c889d0a0e2244004831b0156225a017c00b000a00fc0178891006e006c24888a3001200aa01bc003005e22440c08005007e055c09788ab06ca2d94a0d88a2805f00fc451809b000a012444e802f0f2222ac2a0800b007e055c0978003112622549bf8885110e20845d3806d00ca024a017c02f03e2096c005803f02ae521c3298e49122e1cda017c00502ae04bc024800b007e001c01b8a9709a201bc017403782ae1e44017c0b11155002e059800a805300fc451400b807e228c014889d0d46002a014c005007e001c001803902be012445588a90c7e1a2412d8365114a1b3c0a7400b801600a444c84cd152e2aec30b864d06560014097825b09a600fc04d8007000622ac2a080a1110a2d7c2f885ef022a0dd45198fd718de02fc2b9913100c60292014c00b03e2096c2698005007e001c0018893030e2a2c7c886af129a246c4a4928909661e444a1894502ae22ac4258ba90932253c16a90a300a217ac9ab400b8016061c44c400b911a134c01f802b001644a4027400b8022224401f8005025e00a40058b6d0c4247b2014c005007e000c4498847109e214c3f894af11ce) (ReplayFast.packedGroup 6 0x227c00588a700561174004801103e2005c00d87368023001c22180090056000c0028015074a009c0058001007222ac00782651126224466d8887111220ec2c08501003204bc00d81df002218bc7be831d06ea1dbc576401b800a16cc0ef4019805611740048003000a16ec39b890100f63d2200bc009000a095c0004005800a228a00ac00511460004004802b09820994537845b1c0e3ddc2098060801f00ac000800904ca000c29e8013001e130422d8a6f22623a344558541113a155c0454013805600240008aad113d003e000800900562ab4181400d8056002400087a505760b043b54005801a001445585e9000201f43d2800f00262272006c00b000e17a400288ab114e0004004802b155a227c36488a91616226c006804b113900360158009001a4942009c0051156002c45380010012001c5008a94800b001c00588a70bd20004004802b155a099401c889d0f3a3a340028a6d113e2ffc45483030a0e31aa008c649028d003e0058001001200ac5568265000e0e9400188931a2e1e943de80d7001e29b430b81c91122257c4ab82db08864bc2007c001001200ac556804d0f79001600480010602002c002802a801700040048ffd0075002601583d11142000400487a52765002600383a50012000412e862f1aca1fcc448800b111e0044007873d0a7a34341eb88a88023001c1d28009000218bc6b28fc5049a1fcc4488003194616cc37f8115111e224c80988ab07a6552a007c0010006224c3f5873d110a22a40ab8d1707a604bc5ae88aa80170004004862f0fe6328c00383a51aca16cc37f811511223f14126825d0006224c01c88ab05b6404c181857880130004004807d1152002c00a873d0315002e0048003001e004c008889f0016022c00a83a909ca052a00ac009000201f48f44013801203dc00383a500020ff41e24011801200e445580070022004c46a88dd16162382009c00100fa552a008c009000201f41a9400f8012003c44f80f700020ff40ef400f8002002403e88a90072001c1d28577242a002407b8007074a130400581df0466290a005c009007222ac000807d0aee03dc0018a6f03b2097c9dd40098d4622640058007074a0004007801111561e7401393b302ae345c105812f1122229c45180090c3e0c6c6a04011801e002c00380031126004444882db002622a439e88d515b22372009c00311260044448800f113a002c2a08007074a00040ab8d17114e04bc01384431146279c5cb861f111a2574603887304e5004600080131a2e055c44e800b0a821e7c4438ba71106202c5248617025e1e940038011114e13646898b328027000412f800f1152004c22291e88027002c0039379257e2c2c951400f8002130400792b72765003e005800f1156224444e85410982001c1d28a4315de01449d9800311260b6c00081571a2e2954097824d254a1df2007c4c10922001c1d280010f3a107c6b28a43112205dc08c800907a60ada005c097113d001e0158007112e003c005800100262e8c2668073155a07a49284013899a004c00083e723d1004e00088ab0006224c68b844f00fd002e000800b001e22ac2668001174600540398012802b00041f38dc28027000c00088931a2e4adc010817a801f226c26680011d1a1e74a74872701ea1334000841f11222e8c746879d0e4e348c5ec824d1792228c097845b0e9e185c5b6811d109e1fc41168051146a0e241d98cb70916400441984aa801b130422d800104ca25bc0238a6f13f2164c022400b81b2348c5c487a52749001e0008007001a225c266800b0936014a005c00d0922002c01992508017000406c93a51711001e0008269080e225a002cd170419000644a8019001e2244009824f0006224c00388210fd6026c002800111560b4400a831b0452002c45181cb0242194409184b308ce4eca005c0011156005411c863d0006224c007889105a2004c12780070fd608a408a8039113a026c18d88210016001445388a5016a22a423384b318ea0dd431986f4800f026c00580170006224c0078007000222ac01c88a7113a2244009824f052e0b4400a87f7100620b413782d3053e0c440e881cd0e7a22a43c8808300321c2418d846d0d7e006c11c88a516461d0c0b98d030a0a0094794837f0841006e00088ab00261cf4454801d17e5000600987411142000400cc0171135000600788910136004c127800311260a5c1688015028a005c003831b15d6103c44288831116015c02a8b670fea1cf43e081ad04de22a406f8019000212cc0d783fb15f90006410800080332bac44587c1049e0a5c0d688851042103c02a805705a234540004015802e005400f40018246000200ac02b002e003c00580050136001c0018039113a229c00d801901b200543c888a9053a0c0c283818f100220d40fe8ea9254500660028a030036002c00280170006224c00780070072229c44e802301fa236c456873911521e4437d812f05c6140400c4023801600140018893001e229c448829700463a5c07a40238036000c0058005002e003c453802b0136201c39e883b11521e4437d8d231e6a0b8c18d850116d2173a00dc8a300160014001800f0bd248dc00788910bd2000c449800b000a005c453802b0f22007400d8d69052a280c41780f4803b00e400b800f000e023c00d40178056225400b8491001e)) (q (ReplayFast.packedGroup 3 0x3d440fd8170800700040158009155a227c00a80131122002c000802b001a345c007800311260b6c3bb8889107622a4008889d000e141c58d40158026224400580010056003468b8009155a003c001889305b61ddc444883b1152004444e8015000e0e944ab895f004e263a009c02b001a00142dd8009002a27ac0f888c8801b001400480170476005c0068015000e0e940098027001604bc008889d001e18a400c88a90d16141c0c94019801200ac0008aad06a1005e009800b025e004444e80010f4a1e7400b88a8801b004c005812f0022227400480050002003431788a90602005e02588aa802300240158001155a) (ReplayFast.packedGroup 0 0x400383a5001200ac0058005001a000c455879d27a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  intro h12 h58 h60 h61 h64 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3615,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u121 Z1261 121),(R u70 Z1938 70),Z2627⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,Z1465,Z2156,Z2754⟩,⟨⟨Z880,Z4077,Z880,Z880⟩,Z1581,Z2329,Z2859⟩,⟨⟨Z1043,Z4148,Z1043,Z1043⟩,Z1760,(R Z2456 u64 64),Z3246⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1320 u122 122),Z1979,Z2654⟩,⟨⟨(R u70 Z673 70),(R (R Z4025 u12 12) u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2203,Z2786⟩,⟨⟨Z913,Z4094,Z913,Z913⟩,Z1620,Z2363,Z2902⟩,⟨(R u70 Z1099 70),(R Z1797 u67 67),Z2477,(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z453,Z3775,Z453,Z453⟩,Z1365,Z2025,(R u124 Z2684 124)⟩,⟨⟨(R u71 Z730 71),Z4042,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R u124 Z2252 124),Z2807⟩,⟨⟨(R Z949 u67 67),Z4112,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u65 Z1670 65),Z2385,(R u58 (R u57 Z2955 57) 58)⟩,⟨(R u71 Z1153 71),Z1836,(R u121 Z2531 121),Z3339⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3829,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R u124 Z1410 124),(R u121 Z2100 121),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4059,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1561,(R (R Z2302 u41 41) u61 61),Z2839⟩,⟨⟨Z998,Z4130,Z998,Z998⟩,Z1727,Z2420,Z3199⟩,⟨Z1202,Z1879,(R Z2589 u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3619,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1297,(R u70 Z1946 70),Z2636⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,Z1475,(R Z2166 u122 122),Z2758⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,Z1585,Z2333,(R Z2883 u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,Z2462,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3733,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z1994 71),Z2663⟩,⟨⟨(R u70 Z679 70),(R (R Z4030 u12 12) u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R Z2217 u123 123),Z2791⟩,⟨⟨Z926,Z4098,Z926,Z926⟩,Z1625,Z2368,Z2908⟩,⟨Z1105,Z1801,Z2483,Z3305⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3787,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R Z1373 u123 123),Z2045,(R u124 Z2688 124)⟩,⟨⟨Z749,Z4047,Z749,Z749⟩,Z1530,Z2260,Z2811⟩,⟨⟨Z959,Z4116,Z959,Z959⟩,(R u65 Z1679 65),Z2394,(R u124 Z3096 124)⟩,⟨Z1163,Z1846,(R Z2564 u49 49),Z3373⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3854,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u124 Z1419 124),(R u121 Z2107 121),Z2730⟩,⟨⟨(R u65 Z830 65),Z4064,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1565,Z2307,Z2844⟩,⟨⟨Z1002,Z4134,Z1002,Z1002⟩,Z1736,Z2425,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z1212 u72 72),Z1884,Z2594,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3654,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1303,(R u70 Z1951 70),(R Z2644 u123 123)⟩,⟨⟨Z633,(R (R Z4017 u12 12) u76 76),Z633,Z633⟩,(R Z1479 u125 125),Z2170,Z2767⟩,⟨⟨(R Z896 u66 66),Z4085,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1609 u64 64),Z2342,Z2887⟩,⟨⟨Z1057,Z4158,Z1057,Z1057⟩,Z1780,Z2467,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3756,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1350,(R u71 Z2002 71),Z2676⟩,⟨⟨(R u71 Z714 71),Z4034,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,(R Z2222 u123 123),Z2796⟩,⟨⟨Z933,Z4103,Z933,Z933⟩,Z1634,Z2374,(R u121 Z2942 121)⟩,⟨(R u7 Z1127 7),Z1827,Z2487,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z474,Z3801,Z474,Z474⟩,Z1377,(R Z2059 u72 72),(R u124 Z2693 124)⟩,⟨⟨Z775,Z4051,Z775,Z775⟩,Z1535,(R Z2271 u76 76),Z2819⟩,⟨⟨Z981,Z4121,Z981,Z981⟩,(R u65 Z1685 65),Z2411,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨Z1178,Z1850,Z2573,Z3382⟩⟩,⟨⟨⟨Z599,Z3873,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),(R Z2139 u41 41),Z2742⟩,⟨⟨(R u65 Z837 65),Z4068,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1570,Z2315,Z2849⟩,⟨⟨Z1019,Z4139,Z1019,Z1019⟩,(R Z1744 u66 66),Z2431,Z3211⟩,⟨(R u121 Z1246 121),Z1892,(R (R Z2616 u49 49) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3683,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1312,(R u7 Z1971 7),Z2648⟩,⟨⟨(R u70 Z664 70),(R (R Z4021 u12 12) u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,(R Z2195 u59 59),Z2782⟩,⟨⟨Z903,Z4090,Z903,Z903⟩,Z1616,Z2359,Z2892⟩,⟨⟨(R u70 Z1091 70),Z4164,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2471,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3761,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1356,Z2011,Z2680⟩,⟨⟨(R u71 Z723 71),Z4038,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2228,Z2802⟩,⟨⟨Z942,Z4107,Z942,Z942⟩,Z1638,Z2379,(R u58 (R u57 Z2951 57) 58)⟩,⟨(R u71 Z1146 71),Z1831,(R u121 Z2523 121),Z3319⟩⟩,⟨⟨⟨Z512,Z3823,Z512,Z512⟩,Z1403,(R Z2063 u72 72),Z2704⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4055,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1541,(R (R Z2297 u41 41) u61 61),Z2835⟩,⟨⟨Z990,Z4125,Z990,Z990⟩,Z1721,Z2415,Z3158⟩,⟨Z1194,Z1863,Z2580,Z3408⟩⟩,⟨⟨⟨Z609,Z3877,Z609,Z609⟩,Z1457,Z2148,(R Z2750 u125 125)⟩,⟨⟨Z873,Z4072,Z873,Z873⟩,Z1575,(R Z2325 u125 125),Z2855⟩,⟨⟨Z1035,Z4143,Z1035,Z1035⟩,Z1751,Z2444,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u121 Z1255 121),(R Z1903 u69 69),Z2621,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1263,(R u70 Z1940 70),Z2630⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,Z1466,Z2158,Z2755⟩,⟨⟨Z882,Z4078,Z882,Z882⟩,Z1582,Z2330,Z2872⟩,⟨⟨Z1045,Z4149,Z1045,Z1045⟩,Z1763,(R Z2458 u64 64),Z3247⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3721,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2657⟩,⟨⟨(R u70 Z674 70),(R (R Z4026 u12 12) u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1507,Z2207,Z2787⟩,⟨⟨Z916,Z4095,Z916,Z916⟩,Z1622,Z2365,Z2903⟩,⟨(R u70 Z1100 70),(R Z1798 u67 67),Z2478,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z454,Z3778,Z454,Z454⟩,(R Z1370 u123 123),Z2028,Z2685⟩,⟨⟨(R u71 Z732 71),Z4043,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2254,Z2808⟩,⟨⟨(R Z950 u67 67),Z4113,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u65 Z1673 65),Z2387,(R u58 (R u57 Z2956 57) 58)⟩,⟨(R u71 Z1155 71),Z1837,(R u121 Z2532 121),Z3341⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z3830,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1412,(R u121 Z2102 121),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2303,Z2840⟩,⟨⟨Z999,Z4131,Z999,Z999⟩,Z1730,Z2421,Z3200⟩,⟨Z1204,Z1880,(R Z2591 u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3620,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,Z1298,(R u70 Z1947 70),Z2639⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),(R Z2167 u122 122),Z2764⟩,⟨⟨(R Z892 u66 66),Z4082,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1586,Z2335,(R Z2884 u64 64)⟩,⟨⟨(R Z1054 u69 69),Z4154,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,Z2464,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3735,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1997 71),Z2666⟩,⟨⟨Z682,(R (R Z4031 u12 12) u76 76),Z682,Z682⟩,Z1511,(R Z2219 u123 123),Z2792⟩,⟨⟨Z928,Z4100,Z928,Z928⟩,Z1626,Z2369,Z2909⟩,⟨Z1110,Z1820,Z2484,Z3306⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3789,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1374 u123 123),Z2048,Z2689⟩,⟨⟨Z755,Z4048,Z755,Z755⟩,Z1531,(R u124 Z2261 124),Z2813⟩,⟨⟨Z976,Z4117,Z976,Z976⟩,(R u65 Z1681 65),Z2399,(R u124 Z3097 124)⟩,⟨Z1170,Z1847,Z2568,Z3375⟩⟩,⟨⟨⟨Z580,Z3861,Z580,Z580⟩,(R Z1422 u76 76),(R u121 Z2109 121),Z2736⟩,⟨⟨(R u65 Z832 65),Z4065,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1566,Z2309,Z2845⟩,⟨⟨Z1003,Z4135,Z1003,Z1003⟩,(R Z1741 u66 66),Z2427,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z1213 u72 72),Z1886,Z2604,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1306,Z1952,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z647 6),(R (R Z4018 u12 12) u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R (R Z2191 u41 41) u59 59),Z2768⟩,⟨⟨(R Z897 u66 66),Z4086,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1610 u64 64),Z2356,Z2888⟩,⟨⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2468,Z3292⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3758,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1351,(R u71 Z2003 71),Z2677⟩,⟨⟨(R u71 Z717 71),Z4035,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2223,Z2797⟩,⟨⟨Z935,Z4104,Z935,Z935⟩,Z1635,Z2376,(R u121 Z2943 121)⟩,⟨(R u71 Z1139 71),Z1828,(R u121 Z2516 121),Z3314⟩⟩,⟨⟨⟨Z487,Z3803,Z487,Z487⟩,Z1380,(R Z2060 u72 72),Z2696⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,Z1537,Z2276,Z2823⟩,⟨⟨Z982,Z4122,Z982,Z982⟩,Z1687,Z2412,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z1181,Z1851,Z2574,Z3384⟩⟩,⟨⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1454 u25 25) u61 61),Z2144,Z2745⟩,⟨⟨Z840,Z4069,Z840,Z840⟩,Z1571,Z2317,Z2850⟩,⟨⟨Z1022,Z4140,Z1022,Z1022⟩,(R Z1745 u66 66),Z2432,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u121 Z1249 121),Z1895,(R (R Z2618 u49 49) u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3710,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2650⟩,⟨⟨(R u70 Z667 70),(R (R Z4022 u12 12) u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,(R (R Z2196 u41 41) u59 59),Z2783⟩,⟨⟨Z905,Z4091,Z905,Z905⟩,Z1617,Z2360,Z2896⟩,⟨⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1794 u67 67),Z2472,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3762,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1359,Z2019,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z726 71),Z4039,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2234,Z2803⟩,⟨⟨(R Z945 u67 67),Z4108,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1639,Z2381,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u71 Z1148 71),Z1832,(R u121 Z2525 121),Z3320⟩⟩,⟨⟨⟨Z513,Z3826,Z513,Z513⟩,(R u124 Z1405 124),(R u121 Z2093 121),Z2710⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4056,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1547,(R (R Z2299 u41 41) u61 61),Z2836⟩,⟨⟨Z991,Z4126,Z991,Z991⟩,Z1722,Z2416,(R u58 Z3176 58)⟩,⟨Z1196,Z1866,Z2583,Z3445⟩⟩,⟨⟨⟨Z610,Z3878,Z610,Z610⟩,Z1459,Z2150,(R Z2751 u125 125)⟩,⟨⟨Z875,Z4073,Z875,Z875⟩,Z1576,(R Z2326 u125 125),Z2856⟩,⟨⟨Z1037,Z4145,Z1037,Z1037⟩,Z1752,Z2446,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u121 Z1257 121),Z1905,Z2623,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1269,(R u70 Z1941 70),Z2632⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1468,Z2161,Z2756⟩,⟨⟨Z884,Z4079,Z884,Z884⟩,Z1583,Z2331,(R Z2880 u64 64)⟩,⟨⟨Z1048,Z4151,Z1048,Z1048⟩,(R Z1769 u3 3),(R Z2459 u64 64),Z3257⟩⟩,⟨⟨⟨Z368,Z3722,Z368,Z368⟩,Z1322,(R u71 Z1991 71),Z2659⟩,⟨⟨(R u70 Z676 70),(R (R Z4027 u12 12) u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2209,Z2788⟩,⟨⟨(R Z921 u3 3),Z4096,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1623,Z2366,Z2906⟩,⟨(R u70 Z1102 70),Z1799,Z2479,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z457,Z3784,Z457,Z457⟩,(R Z1371 u123 123),Z2039,Z2686⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1528,(R u124 Z2255 124),Z2809⟩,⟨⟨Z951,Z4114,Z951,Z951⟩,(R u65 Z1675 65),Z2388,(R (R u58 Z2972 58) u60 60)⟩,⟨(R u71 Z1156 71),Z1839,Z2537,Z3351⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z3832,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R u124 Z1414 124),(R u121 Z2104 121),Z2727⟩,⟨⟨(R u65 Z826 65),Z4062,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1563,Z2304,Z2841⟩,⟨⟨Z1000,Z4132,Z1000,Z1000⟩,Z1731,Z2422,Z3204⟩,⟨Z1207,Z1881,(R Z2592 u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3645,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1300,(R u70 Z1949 70),(R Z2641 u123 123)⟩,⟨⟨(R Z628 u69 69),(R (R Z4015 u12 12) u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),(R Z2168 u122 122),Z2765⟩,⟨⟨(R Z894 u66 66),Z4083,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1587,Z2340,(R Z2885 u64 64)⟩,⟨⟨(R Z1055 u69 69),Z4156,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,Z2465,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3737,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1999 71),Z2674⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1512,(R Z2220 u123 123),Z2793⟩,⟨⟨Z929,Z4101,Z929,Z929⟩,Z1628,Z2371,Z2910⟩,⟨(R u7 Z1116 7),Z1824,Z2485,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3791,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1375,Z2049,(R u124 Z2690 124)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z4049,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1533,(R u124 Z2263 124),Z2815⟩,⟨⟨Z978,Z4118,Z978,Z978⟩,(R u65 Z1682 65),Z2409,(R u124 Z3098 124)⟩,⟨Z1172,Z1848,Z2570,Z3376⟩⟩,⟨⟨⟨Z590,Z3866,Z590,Z590⟩,Z1428,Z2112,Z2738⟩,⟨⟨(R u65 Z834 65),Z4066,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1567,Z2311,Z2846⟩,⟨⟨Z1004,Z4136,Z1004,Z1004⟩,(R Z1742 u66 66),Z2429,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z1214 u72 72),Z1889,Z2613,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3658,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,Z1958,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z648 6),(R (R Z4019 u12 12) u76 76),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R (R Z2193 u41 41) u59 59),Z2780⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,(R Z1612 u64 64),Z2357,Z2889⟩,⟨⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2469,Z3293⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3759,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1353,(R u71 Z2004 71),(R u124 Z2678 124)⟩,⟨⟨(R u71 Z720 71),Z4036,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2224,Z2800⟩,⟨⟨Z937,Z4105,Z937,Z937⟩,Z1636,Z2377,(R u121 Z2944 121)⟩,⟨(R u71 Z1142 71),Z1829,(R u121 Z2519 121),Z3317⟩⟩,⟨⟨⟨Z490,Z3805,Z490,Z490⟩,Z1386,(R Z2061 u72 72),Z2700⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4053,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1538,Z2285,Z2833⟩,⟨⟨Z985,Z4123,Z985,Z985⟩,Z1693,Z2413,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z1190,Z1852,Z2577,Z3386⟩⟩,⟨⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,Z2145,(R Z2747 u125 125)⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1572,Z2320,Z2853⟩,⟨⟨Z1032,Z4141,Z1032,Z1032⟩,Z1746,Z2433,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u121 Z1251 121),(R Z1900 u69 69),(R Z2619 u59 59),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2651⟩,⟨⟨(R u70 Z668 70),(R (R Z4023 u12 12) u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2200,Z2784⟩,⟨⟨Z907,Z4092,Z907,Z907⟩,Z1618,Z2361,Z2897⟩,⟨(R u70 Z1095 70),(R Z1795 u67 67),Z2474,(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z417,Z3763,Z417,Z417⟩,Z1360,Z2022,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z727 71),Z4040,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2250,Z2805⟩,⟨⟨(R Z947 u67 67),Z4109,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1640,Z2382,(R u58 (R u57 Z2953 57) 58)⟩,⟨(R u71 Z1150 71),Z1833,(R u121 Z2528 121),Z3335⟩⟩,⟨⟨⟨Z516,Z3827,Z516,Z516⟩,Z1406,(R u121 Z2096 121),Z2716⟩,⟨⟨Z792,Z4057,Z792,Z792⟩,Z1549,(R Z2300 u61 61),Z2837⟩,⟨⟨Z992,Z4127,Z992,Z992⟩,Z1724,Z2418,(R (R Z3182 u61 61) u64 64)⟩,⟨Z1198,Z1869,Z2586,Z3446⟩⟩,⟨⟨⟨Z612,Z3879,Z612,Z612⟩,Z1460,Z2152,(R Z2752 u125 125)⟩,⟨⟨Z876,Z4075,Z876,Z876⟩,Z1578,(R Z2327 u125 125),Z2857⟩,⟨⟨Z1039,Z4146,Z1039,Z1039⟩,Z1754,Z2448,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u121 Z1258 121),(R u6 Z1915 6),Z2624,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1296,(R u70 Z1944 70),Z2633⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,Z1471,(R Z2164 u122 122),Z2757⟩,⟨⟨Z886,Z4080,Z886,Z886⟩,Z1584,Z2332,(R Z2881 u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,(R Z2460 u64 64),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3724,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1343 u25 25),(R u71 Z1993 71),Z2660⟩,⟨⟨(R u70 Z677 70),(R (R Z4028 u12 12) u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2214,Z2790⟩,⟨⟨Z925,Z4097,Z925,Z925⟩,Z1624,Z2367,Z2907⟩,⟨(R u70 Z1103 70),Z1800,Z2482,Z3304⟩⟩,⟨⟨⟨Z466,Z3786,Z466,Z466⟩,(R Z1372 u123 123),Z2042,(R u124 Z2687 124)⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,Z1529,(R u124 Z2257 124),Z2810⟩,⟨⟨Z958,Z4115,Z958,Z958⟩,(R u65 Z1676 65),Z2389,(R u124 Z3095 124)⟩,⟨Z1158,Z1840,Z2541,Z3372⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z3845,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R u124 Z1416 124),(R u121 Z2106 121),Z2729⟩,⟨⟨(R u65 Z828 65),Z4063,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,Z2306,Z2843⟩,⟨⟨Z1001,Z4133,Z1001,Z1001⟩,Z1733,Z2424,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z1210 u72 72),Z1883,(R Z2593 u122 122),Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3652,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,Z1301,(R u70 Z1950 70),(R Z2642 u123 123)⟩,⟨⟨(R Z631 u69 69),(R (R Z4016 u12 12) u76 76),(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2766⟩,⟨⟨(R Z895 u66 66),Z4084,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1595,Z2341,Z2886⟩,⟨⟨(R Z1056 u69 69),Z4157,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,Z2466,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3739,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1349,(R u71 Z2000 71),(R u124 Z2675 124)⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R Z2221 u123 123),Z2794⟩,⟨⟨Z931,Z4102,Z931,Z931⟩,Z1630,Z2372,Z2911⟩,⟨(R u7 Z1122 7),Z1826,Z2486,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3792,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1376,Z2051,(R u124 Z2691 124)⟩,⟨⟨Z769,Z4050,Z769,Z769⟩,Z1534,(R u124 Z2266 124),Z2817⟩,⟨⟨Z979,Z4119,Z979,Z979⟩,(R u65 Z1684 65),Z2410,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨Z1176,Z1849,Z2571,Z3378⟩⟩,⟨⟨⟨Z596,Z3868,Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2117,Z2739⟩,⟨⟨(R u65 Z835 65),Z4067,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1569,Z2313,Z2847⟩,⟨⟨Z1013,Z4138,Z1013,Z1013⟩,(R Z1743 u66 66),Z2430,(R Z3210 u122 122)⟩,⟨(R Z1215 u72 72),Z1890,(R (R Z2615 u49 49) u59 59),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1309,(R u7 Z1965 7),Z2647⟩,⟨⟨(R u70 Z661 70),(R (R Z4020 u12 12) u76 76),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R (R Z2194 u41 41) u59 59),Z2781⟩,⟨⟨Z902,Z4089,Z902,Z902⟩,Z1614,Z2358,Z2890⟩,⟨⟨(R u70 Z1089 70),Z4163,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,Z2470,Z3294⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3760,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1354,Z2005,Z2679⟩,⟨⟨(R u71 Z721 71),Z4037,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2225,Z2801⟩,⟨⟨Z939,Z4106,Z939,Z939⟩,Z1637,Z2378,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z1144 71),Z1830,(R u121 Z2522 121),Z3318⟩⟩,⟨⟨⟨Z493,Z3806,Z493,Z493⟩,Z1402,(R Z2062 u72 72),Z2703⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4054,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1540,Z2291,Z2834⟩,⟨⟨Z988,Z4124,Z988,Z988⟩,Z1707,Z2414,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z1191,Z1860,Z2579,Z3388⟩⟩,⟨⟨⟨Z607,Z3876,Z607,Z607⟩,Z1456,Z2147,(R Z2748 u125 125)⟩,⟨⟨Z872,Z4071,Z872,Z872⟩,Z1573,(R Z2323 u125 125),Z2854⟩,⟨⟨Z1034,Z4142,Z1034,Z1034⟩,Z1749,Z2435,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u121 Z1252 121),(R Z1901 u69 69),(R (R Z2620 u49 49) u59 59),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2653⟩,⟨⟨(R u70 Z670 70),(R (R Z4024 u12 12) u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2201,Z2785⟩,⟨⟨Z911,Z4093,Z911,Z911⟩,Z1619,Z2362,Z2898⟩,⟨(R u70 Z1097 70),(R Z1796 u67 67),Z2475,Z3299⟩⟩,⟨⟨⟨Z421,Z3764,Z421,Z421⟩,Z1362,Z2023,Z2683⟩,⟨⟨(R u71 Z729 71),Z4041,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2251,Z2806⟩,⟨⟨(R Z948 u67 67),Z4111,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1653 1),Z2383,(R u58 (R u57 Z2954 57) 58)⟩,⟨(R u71 Z1152 71),Z1834,(R u121 Z2529 121),Z3337⟩⟩,⟨⟨⟨Z519,Z3828,Z519,Z519⟩,(R u124 Z1408 124),(R u121 Z2098 121),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,(R (R Z2301 u41 41) u61 61),Z2838⟩,⟨⟨Z994,Z4128,Z994,Z994⟩,Z1725,Z2419,Z3198⟩,⟨Z1200,(R Z1875 u5 5),(R Z2588 u122 122),Z3472⟩⟩,⟨⟨⟨Z613,Z3880,Z613,Z613⟩,Z1462,Z2154,Z2753⟩,⟨⟨Z878,Z4076,Z878,Z878⟩,Z1579,(R Z2328 u125 125),Z2858⟩,⟨⟨Z1041,Z4147,Z1041,Z1041⟩,Z1757,Z2450,Z3245⟩,⟨(R u121 Z1260 121),(R u70 Z1935 70),Z2626,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
