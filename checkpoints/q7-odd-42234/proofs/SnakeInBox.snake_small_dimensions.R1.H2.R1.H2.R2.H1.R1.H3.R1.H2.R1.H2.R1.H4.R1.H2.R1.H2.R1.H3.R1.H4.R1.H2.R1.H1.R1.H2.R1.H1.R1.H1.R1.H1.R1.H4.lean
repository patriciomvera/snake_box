import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 1794259) (lf 141304224522429) (lf 128657893703776)) (node (lf 102815008792731) (lf 121510733455517) (lf 3522857) (lf 102815008792731)) (node (lf 105015777091735) (lf 66528037642343) (lf 1572871) (lf 105015777091735)) (node (lf 141300197744829) (lf 8855513644349823500462) (lf 12482723892) (lf 141300197744829))) (node (node (lf 253969) (lf 14161600663) (lf 1148553160883421374) (lf 139654889193596)) (node (lf 14832345237) (lf 69825498701915) (lf 3490121) (lf 14832345237)) (node (lf 66524279021593) (lf 16712016073) (lf 12214255633) (lf 66524279021593)) (node (lf 56629748359235) (lf 9445818463007429755056) (lf 128655075131446) (lf 56629748359235))) (node (node (lf 1187977) (lf 14564270233) (lf 141303956250849) (lf 1187977)) (node (lf 53328528777241) (lf 17114587343) (lf 3285391) (lf 53328528777241)) (node (lf 68723570860085) (lf 132507057873101) (lf 16107044881) (lf 68723570860085)) (node (lf 128656686547147) (lf 2089207) (lf 13423345736) (lf 128656686547147))) (node (node (lf 10671562903) (lf 999920078253801626) (lf 3260685) (lf 10671562903)) (node (lf 130854635831471) (lf 2007273) (lf 3383707) (lf 130854635831471)) (node (lf 106115691405471) (lf 69826572574767) (lf 136349643374616) (lf 106115691405471)) (node (lf 14966989007) (lf 1040509) (lf 119860995244116) (lf 14966989007)))) (node (node (node (lf 319495) (lf 121510599237843) (lf 1153060608667254972) (lf 131956831289446)) (node (lf 102265185861787) (lf 139103322218709) (lf 3506485) (lf 102265185861787)) (node (lf 135252279746710) (lf 66527500754985) (lf 15033171975) (lf 135252279746710)) (node (lf 9445602264933327044768) (lf 1974385) (lf 15704342580) (lf 9445602264933327044768))) (node (node (lf 1302673) (lf 1108007568621060246) (lf 141304359002305) (lf 1302673)) (node (lf 4228128799) (lf 15101321435) (lf 3539285) (lf 4228128799)) (node (lf 136902151184537) (lf 131407546245323) (lf 1572881) (lf 136902151184537)) (node (lf 126457663258823) (lf 16510779602) (lf 139650191573046) (lf 126457663258823))) (node (node (lf 1543675923) (lf 136903762026697) (lf 9482761497348356702400) (lf 1543675923)) (node (lf 123708011454621) (lf 1585320401457348688) (lf 3252619) (lf 123708011454621)) (node (lf 106115557187741) (lf 16980517101) (lf 16912449553) (lf 106115557187741)) (node (lf 15906480331) (lf 2023607) (lf 15436611686) (lf 15906480331))) (node (node (lf 18143619768329) (lf 53332555817045) (lf 3244303) (lf 18143619768329)) (node (lf 132504104607919) (lf 1892455) (lf 12214255621) (lf 132504104607919)) (node (lf 140200686117047) (lf 132507192090831) (lf 12214255656) (lf 140200686117047)) (node (lf 16040714443) (lf 1040491) (lf 131955623329876) (lf 16040714443)))) (node (node (node (lf 237585) (lf 9003002018649834406036) (lf 141304358953151) (lf 131957099724906)) (node (lf 10805813403) (lf 139103053717709) (lf 3522871) (lf 10805813403)) (node (lf 31339772813337) (lf 62129453998121) (lf 16912449543) (lf 31339772813337)) (node (lf 46734412128323) (lf 13577312604388730732592) (lf 17046683700) (lf 46734412128323))) (node (node (lf 1695903) (lf 15101272277) (lf 141304358904033) (lf 1695903)) (node (lf 10805829787) (lf 17114603743) (lf 3473761) (lf 10805829787)) (node (lf 105016045559963) (lf 15973834954) (lf 14227767313) (lf 105016045559963)) (node (lf 12101532530700077006856) (lf 2072821) (lf 119859250413626) (lf 12101532530700077006856))) (node (node (lf 46732801122323) (lf 122610379350219) (lf 3416479) (lf 46732801122323)) (node (lf 26940786663433) (lf 141302345474265) (lf 3449251) (lf 26940786663433)) (node (lf 105565801365660) (lf 1135039063399416012) (lf 10200875032) (lf 105565801365660)) (node (lf 15906480325) (lf 25233924152) (lf 16913006716) (lf 15906480325))) (node (node (lf 101715631349911) (lf 68725987057749) (lf 3424537) (lf 101715631349911)) (node (lf 1387141674337476628) (lf 13208364209916567142438) (lf 15704342533) (lf 1387141674337476628)) (node (lf 105015911309471) (lf 140203907735727) (lf 14227767336) (lf 105015911309471)) (node (lf 62128917192783) (lf 876603) (lf 123159932829786) (lf 62128917192783)))) (node (node (node (lf 1286289) (lf 14564352199) (lf 1153061708850118878) (lf 138554572243056)) (node (lf 10805813397) (lf 9298154428528259072156) (lf 3227973) (lf 10805813397)) (node (lf 66524279136281) (lf 15638257865) (lf 327697) (lf 66524279136281)) (node (lf 14295834821) (lf 141303419314353) (lf 116560447045686) (lf 14295834821))) (node (node (lf 139273) (lf 15101272265) (lf 141304224751841) (lf 139273)) (node (lf 14966579355) (lf 14967070927) (lf 3457383) (lf 14966579355)) (node (lf 104466222637210) (lf 68727060930605) (lf 15033573472) (lf 104466222637210)) (node (lf 120410416455883) (lf 16712130791) (lf 131953878499386) (lf 120410416455883))) (node (node (lf 10470228117) (lf 122610245001371) (lf 3547567) (lf 10470228117)) (node (lf 7315267629) (lf 9445746397715736690848) (lf 3187075) (lf 7315267629)) (node (lf 69823216705591) (lf 69826572574823) (lf 12886147096) (lf 69823216705591)) (node (lf 6375989319) (lf 9445854497302812360920) (lf 131954818023496) (lf 6375989319))) (node (node (lf 7969822186296669536392) (lf 139103322218715) (lf 3277089) (lf 7969822186296669536392)) (node (lf 1396149973103861798) (lf 135255904026855) (lf 10200743943) (lf 1396149973103861798)) (node (lf 140200551833775) (lf 140203773485263) (lf 16643981352) (lf 140200551833775)) (node (lf 132505178595533) (lf 68726792364093) (lf 136354072559706) (lf 132505178595533))))) (node (node (node (node (lf 172037) (lf 186923151433796) (lf 1153060609204256988) (lf 138553498501216)) (node (lf 120407194837147) (lf 139103053766861) (lf 3309873) (lf 120407194837147)) (node (lf 104465954168982) (lf 62129454243913) (lf 13422362631) (lf 104465954168982)) (node (lf 106115691389089) (lf 9372026984762365821102) (lf 1572916) (lf 106115691389089))) (node (node (lf 385041) (lf 14966907031) (lf 141304359002361) (lf 385041)) (node (lf 14832607389) (lf 53332690034719) (lf 3539273) (lf 14832607389)) (node (lf 106115288719513) (lf 136905372803273) (lf 12215001142) (lf 106115288719513)) (node (lf 12027628456416746422278) (lf 2023669) (lf 131953610063926) (lf 12027628456416746422278))) (node (node (lf 1319057) (lf 16711884953) (lf 141303956250817) (lf 1319057)) (node (lf 10625473221738958618640) (lf 17114587295) (lf 3441009) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 16980484331) (lf 16107315312) (lf 68723570810925)) (node (lf 7315497029) (lf 17114783927) (lf 14228652116) (lf 7315497029))) (node (node (lf 12282175639) (lf 990912328639266970) (lf 3293453) (lf 12282175639)) (node (lf 62125695688745) (lf 1908933) (lf 3441023) (lf 62125695688745)) (node (lf 140200686117051) (lf 69826438324327) (lf 138548666662936) (lf 140200686117051)) (node (lf 16040730831) (lf 1024107) (lf 123159530176596) (lf 16040730831)))) (node (node (node (lf 581639) (lf 134705007239381) (lf 1139544861982818492) (lf 136354877866086)) (node (lf 119857371906203) (lf 123709890928797) (lf 3522869) (lf 119857371906203)) (node (lf 135252682399894) (lf 57731273269289) (lf 15435874311) (lf 135252682399894)) (node (lf 9445602263833815416992) (lf 13577312605488510992464) (lf 16107044916) (lf 9445602263833815416992))) (node (node (lf 1433745) (lf 1108004269683425430) (lf 141304358969585) (lf 1433745)) (node (lf 4228112407) (lf 140202833862875) (lf 3318163) (lf 4228112407)) (node (lf 105565532897432) (lf 130857723322570) (lf 1573009) (lf 105565532897432)) (node (lf 1646665) (lf 16980582645) (lf 12886425658) (lf 1646665))) (node (node (lf 1234000593027235859) (lf 136904298930329) (lf 3195139) (lf 1234000593027235859)) (node (lf 7084274890716363292816) (lf 1585320401457348640) (lf 3375481) (lf 7084274890716363292816)) (node (lf 139101174472891) (lf 16175177933) (lf 16912621692) (lf 139101174472891)) (node (lf 14027432133) (lf 2039929) (lf 15705047146) (lf 14027432133))) (node (node (lf 31338296188937) (lf 68725987057755) (lf 3260687) (lf 31338296188937)) (node (lf 105564995960976) (lf 1612349146718330950) (lf 12482723845) (lf 105564995960976)) (node (lf 140200686117039) (lf 132507192090799) (lf 12482723880) (lf 140200686117039)) (node (lf 14966972615) (lf 1040475) (lf 136353669906516) (lf 14966972615)))) (node (node (node (lf 368657) (lf 9002984002601856041108) (lf 141304358887647) (lf 136355146301546)) (node (lf 10537361557) (lf 139103053717661) (lf 3277117) (lf 10537361557)) (node (lf 66524279136309) (lf 66527500509225) (lf 17046683655) (lf 66524279136309)) (node (lf 11953868503918561476612) (lf 141303419363561) (lf 102266795671606) (lf 11953868503918561476612))) (node (node (lf 1695919) (lf 14564368585) (lf 141304358904001) (lf 1695919)) (node (lf 12819112095) (lf 15101321375) (lf 3490145) (lf 12819112095)) (node (lf 104466222637210) (lf 1941613) (lf 14228267092) (lf 104466222637210)) (node (lf 128107668906183) (lf 16980549845) (lf 123157785346106) (lf 128107668906183))) (node (node (lf 46732801155093) (lf 122610379350171) (lf 3449251) (lf 46732801155093)) (node (lf 10920940896786378440712) (lf 9445746397716005191888) (lf 3473785) (lf 10920940896786378440712)) (node (lf 138551150198940) (lf 1957999) (lf 10200973336) (lf 138551150198940)) (node (lf 15906611405) (lf 206716307046456) (lf 17047224446) (lf 15906611405))) (node (node (lf 6789122479188201341064) (lf 53332555767837) (lf 3490073) (lf 6789122479188201341064)) (node (lf 169328549208084) (lf 135805726957799) (lf 16643981317) (lf 169328549208084)) (node (lf 140200551866551) (lf 140203773485287) (lf 14630469672) (lf 140200551866551)) (node (lf 53331750395977) (lf 745531) (lf 126458467762266) (lf 53331750395977)))) (node (node (node (lf 1679505) (lf 16577667223) (lf 1153061708850118846) (lf 139654083887216)) (node (lf 12684894365) (lf 9298167940976408625308) (lf 3227975) (lf 12684894365)) (node (lf 31339638497305) (lf 136904835915977) (lf 1187880) (lf 31339638497305)) (node (lf 14295867589) (lf 8892402629997261095088) (lf 119858981978166) (lf 14295867589))) (node (node (lf 270353) (lf 16711950553) (lf 141304224751809) (lf 270353)) (node (lf 12819095703) (lf 17114587355) (lf 3506535) (lf 12819095703)) (node (lf 12617998490) (lf 13429788191944845393964) (lf 15435874321) (lf 12617998490)) (node (lf 129207314784459) (lf 2040055) (lf 136351925076026) (lf 129207314784459))) (node (node (lf 14228357269) (lf 120410684874907) (lf 3178765) (lf 14228357269)) (node (lf 4228259887) (lf 9445746396616225063072) (lf 3219847) (lf 4228259887)) (node (lf 11732696719070832476190) (lf 62129856897103) (lf 119856968712216) (lf 11732696719070832476190)) (node (lf 7449862223) (lf 9445854497302812360888) (lf 136352864600136) (lf 7449862223))) (node (node (lf 7969822190145161576584) (lf 123709890977949) (lf 3424553) (lf 7969822190145161576584)) (node (lf 1396149973103861782) (lf 135255501365446) (lf 327687) (lf 1396149973103861782)) (node (lf 140200551833759) (lf 140203773485231) (lf 16912449576) (lf 140200551833759)) (node (lf 8855378520966094717072) (lf 1711436585126035516) (lf 138553095848026) (lf 8855378520966094717072))))) (node (node (node (node (lf 73735) (lf 186923151433748) (lf 1153060609204256956) (lf 139653010145376)) (node (lf 120409073885339) (lf 139103053766813) (lf 3391797) (lf 120409073885339)) (node (lf 135252682408119) (lf 62129454243881) (lf 14227767303) (lf 135252682408119)) (node (lf 141300197728441) (lf 9372026984762097385646) (lf 14630469684) (lf 141300197728441))) (node (node (lf 647185) (lf 1108007568621060294) (lf 141304359002353) (lf 647185)) (node (lf 8117414157133615939732) (lf 69825498701903) (lf 3391829) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 1117024664621465800) (lf 12482723857) (lf 136902151184567)) (node (lf 15503794375) (lf 2007251) (lf 136351656640566) (lf 15503794375))) (node (node (lf 1450129) (lf 123709622493385) (lf 141303956119745) (lf 1450129)) (node (lf 123708011454623) (lf 9371954918371161129118) (lf 3457393) (lf 123708011454623)) (node (lf 68723570810909) (lf 15906726093) (lf 16643981329) (lf 68723570810909)) (node (lf 13758980293) (lf 2023655) (lf 14631305306) (lf 13758980293))) (node (node (lf 12282224791) (lf 999919527894007962) (lf 3162383) (lf 12282224791)) (node (lf 62125695672361) (lf 2007237) (lf 1187845) (lf 62125695672361)) (node (lf 106115691372719) (lf 132507192090855) (lf 139648178307096) (lf 106115691372719)) (node (lf 13893198023) (lf 1024091) (lf 126458065109076) (lf 13893198023)))) (node (node (node (lf 40134926082057) (lf 121510330671253) (lf 2089087) (lf 138553901154406)) (node (lf 1286173) (lf 139103322218701) (lf 3359031) (lf 1286173)) (node (lf 1515577) (lf 66528037642313) (lf 16107044871) (lf 1515577)) (node (lf 4765294659) (lf 13577312605488510992432) (lf 16643981364) (lf 4765294659))) (node (node (lf 1695889) (lf 1108007568620961942) (lf 141304358969569) (lf 1695889)) (node (lf 6375596055) (lf 123710025195679) (lf 3408225) (lf 6375596055)) (node (lf 136352328261814) (lf 15973843179) (lf 13422362641) (lf 136352328261814)) (node (lf 12101532530700077023300) (lf 2040053) (lf 109963645616186) (lf 12101532530700077023300))) (node (node (lf 1220629) (lf 9150593986187708924056) (lf 3219847) (lf 1220629)) (node (lf 56628540153895) (lf 1585320401457250336) (lf 3408249) (lf 56628540153895)) (node (lf 139100906021021) (lf 139104396091597) (lf 17046683665) (lf 139100906021021)) (node (lf 14832771277) (lf 25233924200) (lf 16107700336) (lf 14832771277))) (node (node (lf 10330428896601853558792) (lf 68725718605909) (lf 3522835) (lf 10330428896601853558792)) (node (lf 1387141674337476628) (lf 1612349146718330918) (lf 14630469637) (lf 1387141674337476628)) (node (lf 140200686117023) (lf 140203907735783) (lf 1572904) (lf 140200686117023)) (node (lf 16040714439) (lf 1040443) (lf 138552693194836) (lf 16040714439)))) (node (node (node (lf 630801) (lf 9003002017000365523092) (lf 141304358887615) (lf 138554169589866)) (node (lf 12684861595) (lf 8265136760400524181660) (lf 3277119) (lf 12684861595)) (node (lf 31339772715033) (lf 16175145191) (lf 10200743953) (lf 31339772715033)) (node (lf 117111747322053) (lf 141303419347177) (lf 12886392886) (lf 117111747322053))) (node (node (lf 113261375897744) (lf 16711885013) (lf 141304358772929) (lf 113261375897744)) (node (lf 10671579287) (lf 140202833862863) (lf 3514795) (lf 10671579287)) (node (lf 12752224443) (lf 68727060930667) (lf 14630469649) (lf 12752224443)) (node (lf 8560262142083443769480) (lf 2007253) (lf 126456320278586) (lf 8560262142083443769480))) (node (node (lf 46732801187861) (lf 121510733439131) (lf 3482023) (lf 46732801187861)) (node (lf 89464347826477860678582280) (lf 9445746397716005191840) (lf 3506553) (lf 89464347826477860678582280)) (node (lf 138551351550108) (lf 62129856929895) (lf 100065759117336) (lf 138551351550108)) (node (lf 8707854109071898132676) (lf 206716307046456) (lf 119860189937736) (lf 8707854109071898132676))) (node (node (lf 7969714099905612644488) (lf 68725987057741) (lf 3522841) (lf 7969714099905612644488)) (node (lf 1387141674337476628) (lf 131407277777095) (lf 16912449541) (lf 1387141674337476628)) (node (lf 140200551866543) (lf 131407411994831) (lf 15704342568) (lf 140200551866543)) (node (lf 62128917192781) (lf 2072701) (lf 128657491050586) (lf 62128917192781)))) (node (node (node (lf 1679517) (lf 14967005383) (lf 1153061708849987774) (lf 138555109113976)) (node (lf 14832378013) (lf 1826911) (lf 3424585) (lf 14832378013)) (node (lf 66524279119913) (lf 16712081641) (lf 426001) (lf 66524279119913)) (node (lf 116561924391109) (lf 9445818464107209818288) (lf 123157516910646) (lf 116561924391109))) (node (node (lf 401425) (lf 15101272217) (lf 141304224686273) (lf 401425)) (node (lf 14966579351) (lf 14967070879) (lf 3539303) (lf 14966579351)) (node (lf 12752216218) (lf 16175177963) (lf 15436226662) (lf 12752216218)) (node (lf 129207314800843) (lf 16712130743) (lf 138550948364346) (lf 129207314800843))) (node (node (lf 1237015) (lf 999920078253867210) (lf 3195149) (lf 1237015)) (node (lf 4228243495) (lf 15906709701) (lf 3391869) (lf 4228243495)) (node (lf 106115691405495) (lf 62129856897071) (lf 128653061865496) (lf 106115691405495)) (node (lf 14027448523) (lf 9445854497302812229816) (lf 138551887888456) (lf 14027448523))) (node (node (lf 7969822190145161560200) (lf 121510733455565) (lf 3457321) (lf 7969822190145161560200)) (node (lf 1396146674501730326) (lf 135255904018630) (lf 425991) (lf 1396146674501730326)) (node (lf 7084410014100092207262) (lf 140203773452495) (lf 17046683688) (lf 7084410014100092207262)) (node (lf 1745107) (lf 141304224719069) (lf 139652607492186) (lf 1745107))))) (node (node (node (node (lf 188423) (lf 1531274456545656852) (lf 1153060609204125884) (lf 128658296356966)) (node (lf 120409073901723) (lf 123709890928845) (lf 3473717) (lf 120409073901723)) (node (lf 1107989974287310998) (lf 66527500755017) (lf 14630469639) (lf 1107989974287310998)) (node (lf 9445602264933595480224) (lf 9372022478413690945710) (lf 15435874356) (lf 9445602264933595480224))) (node (node (lf 9961593105864873607174) (lf 999917878626533526) (lf 141304359002337) (lf 9961593105864873607174)) (node (lf 2214846487) (lf 69825498701855) (lf 3490133) (lf 2214846487)) (node (lf 136901614297241) (lf 1925227) (lf 12483436602) (lf 136901614297241)) (node (lf 15503843527) (lf 2023635) (lf 138550679928886) (lf 15503843527))) (node (node (lf 1712273) (lf 136904298930389) (lf 9482770504547611443392) (lf 1712273)) (node (lf 106113677893785) (lf 1843297) (lf 3482023) (lf 106113677893785)) (node (lf 11658900734477227884572) (lf 139104127639757) (lf 16644186232) (lf 11658900734477227884572)) (node (lf 14832738507) (lf 16577781943) (lf 15033958496) (lf 14832738507))) (node (node (lf 100066162573463) (lf 1810525) (lf 3211535) (lf 100066162573463)) (node (lf 11215841098488869093392) (lf 134156258181316) (lf 425989) (lf 11215841098488869093392)) (node (lf 106115691372703) (lf 140203907735787) (lf 426024) (lf 106115691372703)) (node (lf 14966972619) (lf 1024059) (lf 128657088397396) (lf 14966972619)))) (node (node (node (lf 13422952585) (lf 9003002018649834406084) (lf 1720444884026638398) (lf 139653412798566)) (node (lf 2214830101) (lf 139103322218653) (lf 3424567) (lf 2214830101)) (node (lf 31339772813353) (lf 66528037642281) (lf 16643981319) (lf 31339772813353)) (node (lf 1613893) (lf 13577312605488242360368) (lf 16912449588) (lf 1613893))) (node (node (lf 1433759) (lf 1108007568218308758) (lf 141304358969537) (lf 1433759)) (node (lf 6375858207) (lf 15101321423) (lf 3440993) (lf 6375858207)) (node (lf 1531963) (lf 15839617226) (lf 13422960712) (lf 1531963)) (node (lf 12101532530700077023240) (lf 16712114389) (lf 116560715481146) (lf 12101532530700077023240))) (node (node (lf 46730922074131) (lf 1794139) (lf 3227907) (lf 46730922074131)) (node (lf 56628540203047) (lf 1585320401323032608) (lf 3424633) (lf 56628540203047)) (node (lf 139101174472861) (lf 16980484301) (lf 17046839422) (lf 139101174472861)) (node (lf 14832738501) (lf 206716307046456) (lf 16644571256) (lf 14832738501))) (node (node (lf 10330428900450345582600) (lf 53332555767885) (lf 3162391) (lf 10330428900450345582600)) (node (lf 169328817668149) (lf 1612345848116068390) (lf 15435874309) (lf 169328817668149)) (node (lf 105015911309487) (lf 140203907735759) (lf 13422362664) (lf 105015911309487)) (node (lf 16040845519) (lf 876635) (lf 139652204838996) (lf 16040845519)))) (node (node (node (lf 9887797121271134814212) (lf 14967054547) (lf 141304358756543) (lf 139653681234026)) (node (lf 14832345243) (lf 9298167940976811278492) (lf 3547567) (lf 14832345243)) (node (lf 66524279136297) (lf 16712016103) (lf 10201735192) (lf 66524279136297)) (node (lf 13758963909) (lf 141303419314385) (lf 109963377180726) (lf 13758963909))) (node (node (lf 1187857) (lf 14564368537) (lf 141304224751857) (lf 1187857)) (node (lf 12819095707) (lf 140202833862815) (lf 3359079) (lf 12819095707)) (node (lf 104466222637210) (lf 68727060930637) (lf 14630920282) (lf 104466222637210)) (node (lf 8560262142083443753096) (lf 17114800375) (lf 128655343566906) (lf 8560262142083443753096))) (node (node (lf 117108525703317) (lf 121510733373595) (lf 3514795) (lf 117108525703317)) (node (lf 10920940896786848227336) (lf 9445746397716005126304) (lf 3539321) (lf 10920940896786848227336)) (node (lf 1564735) (lf 69826572574827) (lf 102264782405656) (lf 1564735)) (node (lf 1695823) (lf 141303956185305) (lf 128656283091016) (lf 1695823))) (node (node (lf 7969822190145161576596) (lf 68725987057693) (lf 3178785) (lf 7969822190145161576596)) (node (lf 1499191) (lf 1108016365787996358) (lf 1187847) (lf 1499191)) (node (lf 140200551866527) (lf 131407411994799) (lf 16107044904) (lf 140200551866527)) (node (lf 62128917192777) (lf 8389501021) (lf 131956025983066) (lf 62128917192777)))) (node (node (node (lf 13691486352) (lf 14967005335) (lf 1153061708313116862) (lf 139654620758136)) (node (lf 12684861589) (lf 53332690034767) (lf 3457353) (lf 12684861589)) (node (lf 66524279119897) (lf 16175145161) (lf 1187892) (lf 66524279119897)) (node (lf 1630279) (lf 9445818464106941382832) (lf 126456051843126) (lf 1630279))) (node (node (lf 663569) (lf 16711885001) (lf 141304224555201) (lf 663569)) (node (lf 14966841503) (lf 140202699612367) (lf 3309933) (lf 14966841503)) (node (lf 1548349) (lf 139104396091627) (lf 15704662122) (lf 1548349)) (node (lf 119860593524939) (lf 17114783975) (lf 139650460008506) (lf 119860593524939))) (node (node (lf 10256524826167014998022) (lf 999920078253867162) (lf 3244301) (lf 10256524826167014998022)) (node (lf 16040583343) (lf 1941737) (lf 3416479) (lf 16040583343)) (node (lf 106115691405487) (lf 69826572574799) (lf 131951596797976) (lf 106115691405487)) (node (lf 14027448519) (lf 9187586568371679461560) (lf 139651399532616) (lf 14027448519))) (node (node (lf 1269787) (lf 139103053766869) (lf 3506473) (lf 1269787)) (node (lf 11437260579666835849238) (lf 1908841) (lf 12214255623) (lf 11437260579666835849238)) (node (lf 9371810785588483047582) (lf 140203773452463) (lf 12214255668) (lf 9371810785588483047582)) (node (lf 14698586323) (lf 141304224653533) (lf 126458870415456) (lf 14698586323))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f429540698e2a01a411a8546893f0c5c1ed4209808e011417f867480d30fac2a78517041214e412882670e3e150c03482330e3901a626984cf0996131c26884e1093e12bc2468233078214bc11787130caa07dc0cf86e3059e06bc20e806902ae14ac25a80fb0a451c7e1f5854f04120944212871f09a6131c25c8233078214bc11784190caa067c1a9836d05d614f238fc42504a2011c022871d063e19d238ec52f0caa0f0438dc71307a91c6618983d488d7009c23584c108f2030a38bc3eb0a9d1c56104820b04360ea2389c7030a461c4625a852a8cab0bfc183830d0a7a19542a144b588521aba259c4b50965136e1e78625061a14f429781fd09b5100609a84010036006428f8155086610bc21a85430a8e0a6c14b81ff075204fc1e183bf0a4614f4089864e8e1f10bc022804302d204940c4470d8e060f3a33fc3bb075e19fa385c54b0e130f842a747038226147a128c7030a9e09441f0854a8e0f0f2437f407b80860104031812700f50946128802d005209fc14482c48e0b0d5417547038032006c15882bb052e09441d9870187821bfe0fe83a884a3006c00c825105620aec14a46fb87920ea2374c53f07d2153a1cfc047008a0e7c1ff839a85530f141d4425180360064154829504a2153c37d86e88dfb0fa429f46fb87d214fc37cc343065d1bde1d583bb07511bd60d2853c88a70c34378845307991bce02980f28de307dc164448f89a2123a377c3bb0cc10aa62a782a907d614da376c33f070d114610284510949115e029845707a51bae0218041021a047c28b806300f51ba600d801905360aa414c46e7819a146a372c11f0a3d1b8e214852a88a7114c267407580b601d2370c05b00f91b7e023804506ce0cfc1ce466d878219b236ec42508051b6e0fb838a8db3055c0ac81870296149a22ec45d004d1b06022804302261b042954655808e011421286548d930ec4364445b88b6005a35fc3e907e21afc2a746d782c604d236ac163030d1b4e1ea86d1823a146a367c05304091b362a784350a551b2e08f83d08d931b0c2a546c18d82148a363c3cd00a6115e26a845704091b16189851a8d870f8c29f46c182d2062235fc1630a4d1af602980f08d0b07fc12f434d876610f435e86ad069a1a1235ec3b3080e1014149869e8d77007c329c28d0ca51ade147801e8d67010c023853904760b621a7c6b3069e1ada35cc6b3069a1ade324801f0d6b053c20346b38c92100a358c11b001a01ba357c16908391ab60a7801e8d571a341e646a9898e127a03cc07b00f2026402d46a78ce21332352c3ad07bd125623584c10929000e228848500050b360fb82cc8d23080434846a384020ea21a5c34b003d120626b80d308b31164240447b89a211ea350c19905cd1a7e1a6801e820f0574083469d82e604da34dc2c10d330df420c4697834a0bda229c453095d1a5618e83d88d27137c2424691855208a2143c2870516007a239c4b508e519361dd864c8d1f0ebc1d4432386460f62346c453099d1a2e0cc820e890f134c22582ec88fb121c069845588aa11f2344c3c302151a1e1488293003d1a16148840289bb137c26e4683877608ec22283d88d030ebc11a83de8cff08d41ee467d847e0f6233dc2b1045119ae069847d08aa19aa33cc2bd045d19de1a982f888a3114426683d089171164245467586920e82253c4df090a03ca22bc457094d19ce0798489894e12d4244467189be129225bc2eb096e132a337c4cf09a2130a336c2bb045d19ae26983d48cd3127c26384d28ccf04941ed46658852100a001c00301e5198e09283dc894306640db447f894211fa330c31707b1128622b84a08cbf0d0c202465d878a196e0d286568cb3069417d449b8992126a32bc31905f519561b6839e81db03b41e9863d8c7a121218dc3c5034a0c6c17d44b789c212da328c1c70ca119360fe8235045118c60f686308c870dfc0f680348c6b0ee41d4463181be00d2233c4670c020fbc2f8864d0c86195431884670c020fbc2f88655010a0f8c301864d0c860e9431a840a8cab04ec321c4670c020f8c3214653869e100a328c1c90805193e31f86248c9b119c30083e30c060fbc2f885390c930a0c142801e8c8b0ec41d4463d89be1332225c4c70971033e067844b0001119e322813b0a7218f4302864908ce0cc419686450c8e180c1f285f1037a00d40ba813c8c9318f4302864502ee04f2323c14d068d18f6322853907c2180c323813b07c2180c0a6863c8c8f0cbc1a3814d0275191629c8647012a1914043862f08ce18141f0863d0c060d1c197462f865a18bc19846458c8a191e29c864d010e021409a8647065a0cc41a381bd0c0600d41f086488c9b17c41f28603026a191c325c343065919260ba86048c8f02dc29c80df006a0de40f48605065e0f841f586030be202141a346458be20f94321c6030296171a320c3cf0c7f1334228848501dd18f629c83eb0be206ec00f446786f60de401a445d88ce113600b844d08b918ee1aa82ec8c7303e4265863789c2123231ac5390c670d3c00f463187d2181404280870a7218c401a82bf04ba06e400f463187d218140ba81348c5f072400f462d810a007a1a3c347003d18ae1d9840a8c530c041e644db834a0892225c0270896136c233462788ce009a312c301079d161e2c383010b15188e2ca81130b05) (q (ReplayFast.packedGroup 6 0x1a3c2b481210aa91a3e08c81170aa10d061a0832c89b30f9c1f185b689930f941f185f4898307bc162802f017a0e1417a822a85030f9c1f085be801f010400740a184260284107427d84fa0a0224bc3e5092b0f9c2d84475803a0222140c281003d11be21f849488db0f1c085444f8982113a000c4c90001118626c846e8097125c025445f892e11d2025c46d0095005e22f8016889f118400b4001889e00020adc35902b5033e00480ce8c7f10f435c40038226000a02fc00700bd030e01d80c281cf00f407341a38016068a263c321098d0d6e21d835a80f7090c03d4465875e119225ac3c3096907ee02381fa81d7011407540cb8086032a317c0a302a913860d382fc86b70eac1ad44df878a1a5a268c3bf0835115e05c813686830d0400f402788ae009a255c3c1056210720c9c1af036206340c94463802e12ac231426b84d617821a7c3b1069d12662648498892b0ec435d435b829610120adc35b06ba009c24a815a844f0e9c11344cf827e03ba263c3bb047e1a92262c3bb0d4912e615d8420894b04f409a80950c5d12861e382fa893b18fc1e8428d851a1ada0c0c18503020412248c3bb024e018c084448d83ee0d54181833507150c8e1dd823f06451216161803488e305e401a446583fa08d4108445789b21192218c4210832058c224429788520a5a1cfc423076e1062124c3bd07510836124820c85370dcc20c425789a211c2024c0690092151c12b82010ded095e12b80490a8e006400d823504760a6a152c42f07b9095e03480490a8e0eec100868f04a201242a380470086006400d84a10535082e268849c80930124105870a809f0ed41d440498416013c2a18257078a0f24291852b0a9e01a413c853904fe14cc38183d1099e134427184d3098e12e426684df094a14f427b803709ca099c21e84b1073e131421882ff081e0a9c15282eb05da0814101818d0092033a218c39f05fe0f3426584e1091a1c0c07d4401892e124212bc6e700d1082e027854300d208041e0820b084a1b7c242420b8a96082c027854304a210c4360821b86ce1b0a105c01900360a6c1da8069036b0f04351404f80d2013c0da827f0a96082c295870b0782086c0b18158843710040acc3e70a4d013e0da838900d213dc0218041006e00ac272802d04ce14cc22b82790a721b6429186c9078a086c1e0853d070a153c180862906b2133426984cf0996137c26384d109c2129425c84e3091a0fa429f8159081e0a9c15282eb05da080c102818d009a033c024804f01f6145c086807282b301a40ab81590a4e14ac258814b07fe095a200c25108021072373c2010c891b8e1e486a28db30f24364c0690402191422b44858d920ea222bc533036a006400d8267053608e411e852f0a2e147c18686c687fb137c24286f30a3d06d6034825104ce0ff428f8201079208a40318517036a1bac1d483b508ae14ca330c35306590ff61fe854b036a094429186d90dc614f4386852309961384246870307c614fc1e2805d0a461c241b986608dc7148c36c805d036a01a410082510dc60894376854f0e060f3c26586e709c20d4c24686618cc21082373c19f0dce148a376c19f0a460d6438686e789a6131c25c86e705e11b8e1fe84db0a951b661fe854b00d20804128822909b70f0438442578656095c09b43fd836a01a41008251079a134c26384b909b6153c1fe82270452067c1e2853d06b20baa1fec06904020ff41e4864487fb01740da83cd09961384246852307fa0f1429e87030dce03f21fec52309b6153c0da83cd0996138424687030a46017407d852300d2080429584b107fa0ea226dc25100d208040da83cd0996138424683c10452017426d80630a4614ac214841d052e19860ab80fa89b700a403383c10e2106d618681b50a5d1316023804506a60d8c1ce833f0a7d0e7e0238045005600b41cf86ed074112c602280430db101a6034853707ca152a250c2d9088a14aa168c11d0a3d0836190820c836b011c02082ff06021bd40da420d808e0104250406980d214dc325807d87de14fa035c4c7098901a603482d100d6151c03e8387076200ac016838307020efc211866080fb0ec4015802d07fe0d0c1c18381077e1982035c2d10a860d4c0348251008e010c020802b003200b400d84db06660ffc1a182d907060e0429c8295077e01ac03e852f063206da03ec65503ee0e2c26184d1099e1c6a035c0430082099c0c78199041a14bc32a81f70716130c26284d1098e127426784b103620f54167806b021a01f428b44db8a6e136c38b46b3887e14aa353c3cd0ceb1a9c10144db8cea14f41688543076201a412880470086006400d83bf0d660a542958429080a04fc14b851f0c7e136a359c42705b119d601682d100560ba41c38380895f0f041124387805a006c0df832e85a314dc16883670e2d0b461a48047008a0b4418a84af07410b461a4835300d209440238045008600ac00c802d003614f41c3842505b20e8414a82ff063a151c28d851f023a0f4c26984c709720bac0cf83c1041307f4112406984a2006400d8069058e0b4435982310a8e0a641688267046214cc11c852f047a145c37282090a860c3433a42098dca0822360c3c1083111a623480268413082433ac4570a3d12de25b83cc852f0434360851e80d314dc00c801b052a0a5c11b8068895f) (ReplayFast.packedGroup 6 0x1f41d8854b04e20f9c293852b02ba1b7c367851680fb00ac014802d0df6080429b838700f911f60248019076a07f41078215046e0162083c543063a151c18a853d05fe0f4c26586370a36033407c815709a6112c024852b08fa1c2c1e08433020e106a23ec1530762199421e84b10a9d054e19983490dd1041e1a982ec80eb012417f802b005200b42458547062e1e1428d87230d9a01d4295853d019a00b401580290e4614cc03d81530a2d01ee006847d0de501d61d685230a561c3c359854e8083123c12b85330a7a146c1dd8043008200ac0148019005a1c8c366807b019a1b9407e851700ba090c03a407b8a3600b401580290e461b34034852300f6014c006806d0a5601743878125020e1afa366c10f0d99122e17f802b005200b4245868d0f0e0f52374c04f0a95122e245852a89b70ec4201448b89160ccc26d854b066a14fc0d584db0a960e241f0854f065a0f2c1b9832489b701a402483b10cca136c17886d182961afe097852689b701241d886650dd1122e26180690a7207dc17f804f0716152c1a9852b0c9614fc1aa83570a7a153c1df84290d7e106a0dbc047008209040db43fb8852052c16b415986221bd2027c04f02b203de016802b00521c8c07b8523021e146a07bc02d005600a439180f70d9a146a0acc02d005600a439186d10a8d054e09484da809f05642a383e70a4e0fec016802b00521c8c027853307ea12a424583e10a56153c217851b05ae054c09f81290e56145a26ec17302090fee016802b00521c8c027853300d214e413886cf02b2151c027851704861abc094852a82b305640348539009e14cc13883e107a2153c26684dd07f614ac09f86d68e27014c08880f089b7090c357404f89b607f402746bd876a00ac014802d07ca1af233bc67707151b96066800d08f6034a370c3ab080504261e18108831708043364153808a010c00c815303151b56331871100cd1b3608d807a8d7b0ea40ff85368d6700ac014802d07d61b8c29b46af8086010400c86e083130f0c357406980d2152c0c483e10d990626034854b03121c22034c6b30312153c389873900d208ec2a3406980d2102409f8739047a08c428b85330dca0f4426686930d7a147a034c27900d118f608f863c85af011402186d483130ac416b41538312058c0a947898d8a0f323c3c6d10e451e160fe83af046a083a3aec1d30eb91e0e0b6841c8f0310a41bf877f82d6106a09cc0a3012e04e23bec74109a51dee0e281be8ef3044c3204777877e0bf2352c43f0d4903d6029811f01e91dd6032810a87ef0fdc3534425884a10723b9c379057e10823b8c421072610723b7c26d0409012e028804a8edb0d9c224476b81be05fa3b4c12b07b91d9e1d38418890f033408b84870e4d1d9621384188ec709041144457817e115a39dc2310e751d861a2801e8ebf1014201875d8146007a3adc157026d025609e809502a91d661c5866f079d1d5e0b981348eab119c1f985b28913050413680f1091208123a9c3c105820df42104751885e1c423a7c43509551d3605a80668c4f0764057862681bb03ec06e80fc8ccf110c333474b845607ac0d44749807e00e40d8852c851b09e4034828c8c7b014c365863d01e11d1e18683cc8e8b11143314077824601da3a1c28f080d078616a82db03c207ea331c3bd0cc51d06035838a8e7f014c358473d807e00f41c742d78086011c02482d68e731ce4021804704a20b6a39dc1fd04211a9614686a48e73010c02382d88e6f0e8c1d282248e6b0f1c17e473383fa1a2a393c30f079d1bae0f281a88c8b0f14322464984821baa0fac3b30e5904be1f383ed025e188432481f48d6f02d404446498876174a0fac3ed0c4204bc39983ed0c42153c09784470e4e192435b41c383ea070c1c547278c42153c1f886b70c2e0d0c3934733887a174a398c3f10c2d1cb60cc872c8e5f0ecc396c1fd0466083a395c11b0d791a3e01f868e8e530c5c262472785e21ab4392c1bb065d06be0058005035e140a35dc09300b1129e266804d094d137e18c84de85e30ec41a1840a8323134c22582f0825f04bc140819086c30d8435d46a1876a1a82391c51f00691c8618a82f884d709c413544e98e4203c213ac3bb07b9000e00184e883e709d40f94667875a0c74333470d82461c32345c3b50d151c8631e83d08e3f0144102470d82ae040a0c8c1910d730fb431041918d6e0fb42e983ed0321080e1dd82430d7106462a7834e81af00e401e80d680030f442668671004e11a4313845b0e1a0644000805108a106460c882028dd70f24375407b8a4601ec28b471d87d2172a38dc3bb0cf91c4609483bb0e211c5e02486488e2b00340d8471386861bf2081c06302051c4612183dc8cbf0ec432f470d84e609bc2264659878a1962381c489040d19ce02986730d9d1bde18b85c880ef018c03b429387660a4a37ac1f706ae0e2a376c2350a770eec1ec445d8a76142c22e46eb80c608a20f9c1f305911b7e031812302051b6630881f70bad1b2602982690409199e1de86668d8704741e846bb81c60e3a35cc12707b906be0fb81ae85271a941498291068e1ab420245378a6e00d235bc3ed07e617f2352c403080e053c1a344798186113c23c457f8ada04742c145698ad2045c08e857e8ad3159c08985688d2f0fb41f585b08d1f07d40f8845c8aab))) (q (ReplayFast.packedGroup 6 0x7a1fec14d003d0fee2038403029a0f521fcc0b50279006600c875c87ef006435243d5803218ca1e9c0190ec10a4e00c8292874300643af434180320d021c3c0190d0d0d2e00c834a869f00641a7438380321a7a1a6c01906990d4600c846e868f00643564339803218fa19bc0190c61007e00c801e866b00641a343038032191a172c309019a18e41e7427d803209f201ac01905860b0401a42dd85aa0b640e681fa85af006415884ab0d8205dc318806704590b4600c841b0832010405f8470854b0894117824100cd0a5e0f4820104ca062c12e8287812e1ada13dc59f0b4a18a42d1426d847619ea135c019050d0946106862104370f942fe420d87c20fac2fd41b78c320f8430d41b1876e0a920d6c0190376007c13d808304bd06ae1bf842081330264065418787d616420a9c1530b220ec41f0858e82a70ec40a9415987c616220a9c58f0b06058c1f38580828b0dbc20c410983f60b4a083c23b044903fe00c81bb0c5903de0e381c081eb099412e80970111039e13585e304da17c2071c019094903460bc8092815b0b04055c3790831024e1bd841a811f037c1c04075803205ec238406980ca08a2027c0190909012600c8093003d011e1848486808b00ec235404389de1172020c3c10d3500b61b9877680570eb437740298032190c17d4027803200d200dc45f0951006600d854701ee00b401580290e460064297801b0a8e08342998321075a14ac0348539004e04a428b80530082152c027827106660b9c0c787030de5010600d85470a5600642978321075a012421d80370a4e01041db867c806f052c20340278036151c00c84c70a5d006e28d802d005600a4391811d0036009c2a580430d8613340278333006e14cc00c852f05ca0ff40db8516808701a429c804f066600dc299827105ce063c33a802d005600a43618722806f0064350852e804f006c29580370a86009c293802d005600a4391811d006e150c0208429061e0ec41ea84cd0d2601242678406808301a40974037808e01140a9843d0741009e29583fb029600b401580190a5e0e2401380370706137a01bc04905e1009e1c4854f005600b41c283e9004d006e016802b0a5600642978069063e0c642a1801b0a9e0e140978527006e152c0a5804905e21bf201bc04f015a0ccc03a40278a7e041c196401b804e0064297831f0a8600b401580290e46047418c853d0e4e132c31b82ff0a56011402180410a46033407c8157006e152c214801b030d00de00c852f063e150c016802b00521c8c08e83190a7a1c9c26586370a56009c0208523019a03f407c80ab05fe13dc01b83e702b6121a020c1690246145c020854b07ce149c04781850269023e00c852f005a00ac014872305ae04fc31e8533033211f2020c3c302d200642978319063e00ac01684b50852094426d841b020e0e02013c041011e009c299408f8a2e0064297831f0a8600b401580290e46047439384cd00a61a4c016802b005203cc3914041803214bc01382410d5d009e1da804900321cb4297401b827e1de200cc52b008206ac00d8027075a067400c8153020e0b741a8843b0dd900660138047008a006418e844307410066047854f00321bf2056c335009d0066047802d00560b44020801b0356067401383170092006411a8465098a04a402c408f804e010400d81ab033a0eb438040278a3e151c013854b011e153c056854b076201a402486d1081502b603485390666054c08385430a7e07dc186874706ae1df2047c3b100d214e4020818f0caa0a5c024866502a60b74047854306a607dc1ea84d30d5206b40cf81070a7e0d5429e83bf05ed023e03485390666054c2a181f70eb1009e2a38047008a013c1998709004e150c219821b0739009e0278333066a14fc330830d00d214e40fb804f0f12134c03584cd0d260ce419b803709ca009c22983f904ee118c1c7848301c6039c08e80ee804f013c1868339066e01a429c81f70082063c3c484cd09a6132c26a869300d61aa431b84b3071e009c0a2827707ee0b3c299808f01e2044c29183c30d79009e18680690a7207dc020818f035a07640cf81b109ee00dc015802909ca00b4231845b089a120c07180270c4e039c15180ad023a1c54068853701fe145c100852300c619b2071c0e30a3501d6196853e808301041d685470d8a01d402083b10a96013c1998047008a14ac07a8543074210cc38440f580820ec42a583ad0a8e00b401580290e4601a429c83b50a6609c402783330da6133429583e70a4e1354259869307460e2419a86f10a7e0a740ac830302c6107409a813f030a03d43bc85170a46018c0844303805600b4168c3850659056602083b10a96013c19a853f06660cb41b987088083056429e83c500ea0b9c0a985430082151c18680690a7207dc199874709a601ac33b415980ea0b9c0a985430082151c18680690a7207dc083853f06660d541c586ab09850106034853900ea0b9c0a985430036041c1a8853f06660124015802d0f0a0b4429e83810606146c1c3854f02b2010426143878776108c1cf83d9042e0ea2168c0750776006c1738153020e0d44015802d05f60be41c18423075208641ec410786660d0c374407d8786137203ac0750a860c742a3851b05a2147c03a854302a60c742a380690a720bfc1e984cd0ce2041c291847d0a66) (q (ReplayFast.packedGroup 6 0x38e1bd80e284fb0adc13e4105878e041222ec43508b90d461d8835088d70f0426241ab877e06aa136c3bb04d902c621980b088cb0efc3c04369867a0da20cec343033910461dd824307bd0e760d4818a87330eec1aec3ad0d450b3e167835d00890676173819d065d0e5e1de83de8727043c339436b8b6a0fb4307434f87da174a19cc61906b2188218fc3b7085e18e418f8418831310bc0c4431f86f60de407042ef821e1632143c25d050e0992170c1e9038105461d883d502a2102a15fc0310a790a5e018802f070109f621a878284b707b414b4255876a1c020d9c1b30b6a16e41aa85b6828b06f419840e982d603860b6802681630dc40b5841e8123038404880b105be03a2058c0e1028a02461d8834904a90226058809101110516070825b028905f6059817c81ef097c07b826484b70e541c9832d07e1094e1e084b8845b18cc30a41ad878608b20a2c20105760f0412981450ee20dc401382bb017602dc13283c1035a182a071c17501c503461e180d084b30f9c2d542558e2e1b72129c2bb0d8107e608980fa83ab057c13e41558016002417741418162024406540e182aa05040fc834f087e07541a180e083f305542e940e181c214fa0aac14103aa055431683b106860cbc0dd87170a3d077630886010db20e2a0eac15509b106e63468628836716d42dc856b008e164a0d6c22f036608a20a0c155035a18842df85910282187c2be8591023a0bfc32041ad82aa14ca0b3c11d0242154a036c11b00d9055616f80e0826307dc3a040f987c21742074c2e101d2038407c813108660554042813d08221a8a098c16702ea058c098851701d6146c1b781dd0739059e09e8085010e05540b38027057e06b20b3c37102cd03e617180f9026a04ec1cb8411010a0ea400f825b03a903a617080e8828b0afc0a240e981c203a4219862f027604d412a859c835b0dbc20f40e981c203e4051862f003e058c0e6813d01d2094c043846b083d03e609d8135010a05d40b18517003e03ac1b781f90739038607c80e10e2e0bc40a681618e4a007a070c16101f20ec407081ad04f2136c21f85d2835b1c5c277416181f20ec4070871709b613bc21f871c81c303e41d882e305fe05842c8861f0e2e136c205839707260e6409f814d0ef2007c2d481d5037205bc070416181f20ec419c871c81c304f4070846481f303e427b832f037606f4196801f070a0214297813c81ff1854382861881f313dc07c8369035a009c043813d02ae05c429540f981f213dc0d68369065e096401380bf027903e627b831f05fe03e41b481ad004e021c19781bb003e0dac09e84dd01fe0fe40b88161016601cc2b0436b803e028c09d40f981f213da0d6c36b065903e60d680f907c218320d6c369065a0dac0d6427d82c2009a0d6c46504f903e617f83cd099618dc18f81ad06d217ac371856907c20cb42bd858f0b4e0dac0668779004e03e409f80870eb517ae1008369074617ac013808704ca1bac39b822f00c209322f5c52f0bd5182e375822e8bd70dac0714369837a0da419541ad84020cb419781e906d606b4013427d84fa1a122edc71d0ba5158630585eb0af2176c2c685a50ac218ee08780cd00f501ce0078072820f0eec08346338c66180222dc3bf08b518e61db841c81d30dc421980e883d707ac0f782fc8c6709c42f3463186f6009a316c3ed0b55189e33487148c130fb42dc45e387da16da2e0c2010cf1168e2de85b304e216ba0d0c0570421033e0d080ce81b30e3c06c838a825b0d9c20f4073825a01ca1d3c3a702150d8e1f385b8862b0efc18a40e981d20e721abc36306b20d5c30343638c120d8c308459f8de21702291c2bb0a460cdc36045238576148a2cec41107510b9608b82e48b2f16bc1f685ee8a9f15fc2e7454b88761c422a3c61307c618720e2c5bb07da187a0cec1c50339150e35c85bc8a7f04bc2df453d806605f229cc0cd0c7514de31185ce89b313641f683e90b6d136639885be87e313642de83f10c29145e0ba8177004d13de27b85168a670a041f685bc8a5f037c196452b8afa187c2c8811d0afa183c30f82e50b51145e28b86208a4f187430c86150af6169c3068355008d148e10084ae8a3f0d1c205451b857e098228bc3e107d2185227bc3e107c6185a277c40b0806052c223448d8b2e168c2d0859f091a1672274c1590b1d13961df869889bb021404f813a87f302ec1fc4351887e1d0c1a841cb8396073c16d448f842a0134274441786d20dac013431586e61082168c31505ed088e16884170826042c11182fc85a30b4424782c106fe013a247c48f08420ab6156846c891f05e40bd848e88cb021c013421388ca199202cc21301420162263c2b50ec9122602985ab09121742156c065055913160bd87748327069c0b7c16f02e2009a0b3c0e901c10036006819282cb059c0b28026896307bc05f80df004d12961bb8375004d123e013837d09c1026e04d80ca89170de42104487803e066c10742ad86fa0dfc013422d82e610820d6c2ad0359074e0e98139003d089e113822c81ff07fc34280ff04b90c8e2218322890b0eec11a82088907109c25541198ab204642ca447d87e20fbc2d8447188760a4a237c4410d2911ae1b7802688cb101c0a7c14f07a911761d38767083602fc15a816b004d116e1bf841a889b0adc01341498292) (ReplayFast.packedGroup 6 0x13820dac20102ff0cb419881c9037d015e1088057090d02de09d8135016e05fa0d2c6cf0ce212b42cf41a3808218e422d804e833f17141f785ca831b0fbc308417d848a1a2a07dc0fb05a503f6003800901fa13fa0a6c3b704fa10b404980ab804e0ad4055405d8762020c24182b100ba0d4415f817d05b9020e04183d5051e0534203418b885a14ea0c0c34302f3136c17381cf056d056611d863c82a70d542f44145806605fa024c20f04220744024412d866a102a093c2690ce5046609583de81ff0b4c16c80fb813a032a07bc0e3035200c403340eb86a61082073c3e907d617d2071c23503fa0eec071405983fa0ebc02c40e38e961932067c4450ba502ee1c582eb03e207dc0c681a2814f039c2fd860304d217b2048c3ab0872020e146840280e7078c0f782d880c70de41b981a880b702a405380fa8097016c0a2805b00c6012c155807300960aac10083c10956017401380bb016e1a440c5826504721baa039c3bf0535018e02d814500b6012c21a855304b2020a02dc04b0556016c048806304b61b02031c05b00c6012c15584ab00e6009a057c5570e261602048c05b00c6012c15585390112080425586c1004e0cdc29181e9031608f42b04089878605cc20e40838096109c21a85d080c7012c155805b00bb12ac06f86c080b7012c21a85cb009610d421383e30ba1012e02583b706b9012e025805b0b76181c1f3861c80b70f0407182bb0c0e016c02e853c80b7181c2a3804b8576016c02582010cc2012c30383f080970954303805b0402038c15d804b030205cc0d6875306de07a40f6825d0316099c03180830112157c2c58053023e1142044c0e3030209540418587060202240ac83e30d8e1572044c56300ff1b1c2c7404b8c0e016c1e082bb009601761bc83690861012e303805b0122058c129836f03b2022410083c100b600c415d86070122058c152825306de09543a981e904ba099c041827b099a161c183818b00ba099403f84e909ae012c265863709a6112c035867106a6075c39e8467015e12341f180ce815f0c1c27a85a70bba03fc0bc81f9015e114a048c2bb078202240c5805d0c0e016c0488253083a0dbc224409182ae06d40a9862307a2132c31b81f90b290226303805b0782080407182bb03da07940d381df04a610c41328163012202141a580eb0735016e1e080e3004e131415d805b01c608041e080270c0e14e407b8089023205b409681c1033e170405a825f04ce09ec26686710d2608a41f38126833f0aec071802700b6181c12a853901ee04640b6812d04a60d4c04481c1033e09ec2668671045a06941268301096d09361f3860c845b168c114c5570d9e16020e0c2550bda0f9c2d740898782080403080890739046602d80f70576038c10083c1004e181c14380bb016e062c12f81a904ce02243328119099a19c42ac86cf0b0506961b1861881ef016c15d822c811301843b1405b85c20aec071802700e6016c1f840838bda0f8c2f34073840202ec05b86550315016e15d80e30782094c2128381055a038c12982bb078210941c0841d08520b84100802704aa070407b818b0452022404181a5049a016c03942e18576038c01380870c5d08b61b983bf0832038c1708395089208b417c439586e6192a176c2e50af50b860708314850f10843b6841c825b10cc096422d86e60e5206ac0cd01a906061e181730a6505e630c830105d9044e20e84e501c103d6186830f0add038e1cc82bb01c60f04303861d01ea05ac210837b07c6184a07ac5cf01c7038c1bd80f50972094a07ac2bb01c60dec30383c10c81038e15d80e301620dc40bc859501c60aec07a837104a602c40ab85c905ca15b207ac0e306e20f0439040e38c0e0aec01980e3005e0f04320820101ea03dc23a82e081c705d4071837104a5038e303817505760f0420e84490302038c303811303b318641f186108227181c15d817504aa038c3368253005e0d4c31983010cea18a426684d3099619c4035844b0c6e1cf429386150b420564067c30104aa08b415d81130e3e13c41e0820104aa0bac176819f03160a9402e82870bae03ec0ec80af815e033a293c3e30a4d19d62cc80470ae119b615d86070c66038c2c3460787821b9a08bc1170af5161e30683e30c0d09ee1e683d104f6044c2c34669829604d2143c611045a0a1a332c2550b85195632a82648cc300c40de80f48c831904210465583ca03da329c58f0ef2169a0bcc3c302f1191e2148292860f0c0418385d8830306043ab46438a2e04d21cac3950659046608c83d08c8310640b58448850f184c30084530bad070614381c101ee007435b417982f2108231fc16b08b518f61d5843907b118d61bb83308c6705d40d5462f840203da316c201075a18d2305c3ab087600da2f5c1df05b116e61dd823b08dd0e9e10f83a682df05bc1d3459d82c61072093c58f0b4e158c088c1110de501be029806e80f3018c09380788b1b0f8c2e545618e9a09922a9c0e30a7905161bc81448a671dcc299453d8a2e14ce29980268a7305dc299c087027914ae1f386b88a370d0c30b44dd8b6e009c049c16b012510ae215837108350d561aa85e689730cf429741d383a60d6a1e3c3050a7102b61e080ac86a30ec421f83510ca60d1a03dc11b00f50e861d6876885af0f0416b42b787620e82014c3bf0051)))) (q (q (ReplayFast.packedGroup 6 0xe3406d807f059602a40b5868e80ff0e3406d838b03e20a8c234849b017501de1a1833d0c32187418083cd09aa12cc269806b099a19c42f680fb014e0f4c03b80c70312163a03bc34301f617ec30e8603067a186418083d300fe081402686190602144404683330ac601dc2ee86f103ee1b6c0ed82a3059d01de120807705da169a095c34301f6053c21a812a82d703942bd414f84a21d3c05680e8829318a430e414187da16c209bc7450ba5034619083ad0d05032606481e080530d0c01480d082570d0c068c0fb04a100a616f83ad076e00a41ec842f068603ec0d24029876e0eb411f824300520ea2027c3b7085e024c18f80ad009d003e0078248815703440bd80aa824f0edc216811902ee05d40554119885a0edc31c841b06f60842080c6c30ad503ee0258343018a039e29582810b79037e31a8026819704f42588330818b0f4c042813b00960d0c1cc8345029204fc2a785d107c2187c05bc49d0b2102760ae8668812b18641f281b7009617da045c39901160246264816d0c29022e04183ad023e00dc2e5811f01060eb406f8037884600dc0b181d28107039c30b83ef0bf901e61d584390105018e1f585d280bb00cc10083a500ba152c3a8825080bb01742e3809d0b99003e019800f00f1017602e83a50402171c21c81d10106047a02ec05d0b8e0e24174803304860e941dd808b07ba024415886390d82018c047807303da0252031c2b1015a018c16e809580e2089a045c201085a094202ec09501160e9405b810900b902de1dd815908720e94041831706d5022e0458201034902761d285b880f3090c0fe8078812b171c045c033074a1c44094844508220c5c2ff4033805207f40458201012a1594019857d02360192045c20103fa022c1f585e081170e9410081fd00520254045803307d6156c04e8267014e10ec203814f080502761008573023619ca04ac1870b09022e2c181fd0052022c04a82010ba6170c2ac85c50b9a09a40f340958066171a045c201021200a412840658c0a17bc2fe81270ac900ce0198351013900c601880c505660b72020c3ed0b6900ce11d81fd04020e941dd8033043e0abc045815907be0104032408b8052022c04e404182de04aa019c23b005207f410083a5077600bc020812b07ba10e403280cb044e06a40198145012a02da065c3f900cd0106017823b074a0eec18b8118805f00bc18b80408167026c03981e301f5028e04d80b305b90106017804103fa08041dd8159094208842368193034500be0178439013b00a4048c20104a101960d180418ab2160c08d856c805f08ec1d2802f044e0194020809081370b7404e80ca812308ec1d283bb07ba04340fe820101460b540a0809b080e0242051c23b074a0eec1ee810d07b200a40fe82010146032c16c81cd01160a62051c28f012e028c048c137034500be0d481df006203fa014c3a5040202440b581ab033e00bc03a82c10d8207b401480418776089c08083dc805f067c048820102d606ac017851705821b040bb806703da00a4113402f8122067c0b582bf02120804048804102d606ac1dd802f0742023c10b86c083630b041b786c0833f0804048816b035608040cf80ad0ba2145c24b41ab884606962e883e50b8906262b186cf0bd905b61f785fa82d7024410083bb02d60b04245819e82d705ac04881fd040205b40c486388347170c2ac8583091217120c4c42d0846029c2e185590b0615b41c9859482db05ac04883a50776085c161802708561da415881fd0122080414e84230826029c0da84c90c32158c2c78603034a17b20b5c3a701220eec31c8421084611ac2e8858d01c30de43184041877601040d1875301c206ac013846b0776024409583170e52086417d40e1843a104c17e4041808210540708075034e1cd2070c041082a0384048812b0e5103861dd83d704320bda020c04100ea0e941dd80910256127a048c42f01c20764048842f03fa08041d283bb031205ac10b82c305820f640d8802705fe0434049816d07de179c2ae81270b1105b62ad85f30bc217542c2859b0c7615ca0b5c3bb085e18e40b6816b004e02b42ce8201023d076621783a5077609f43a7823b0562117436a81d8831308043aa85f0812310bc1d28663042e0622045c2df012207f4100802f02a2136c133808b06b6047a045c5c70212022c2e685c30b0617142e981e7854206920a8c201005e10ec0cf40df87de1712045c55d07de156a017c3ab02120d0c0b4831707320744211843b0df2072419681bf070a00740e3802f01be022c09e815083af1bac37c4179844a08ac05e84c1058a079c195416987760eac37f83ab033900a612183ab0776108c1cf863902d2172437b802907b605ec0954169884618e41cf810907560ba40b481d1011d05a602580ad033d02be2c980af0b5d047e23e85b707e617d2084c349063a10dc1d58178813b0b7400e809d0211038631f804101c2068a081c567023e15442bf8569021a040c0b4815d0afa0fb42b5405d88460eec0ac823b03f20c8402e41d183a2075a108c2b5089907e621683bd095608ec158817b07ba1d9408081d9866e089a0ebc3430cbe1b84051801e83a3194437c41cf87760c9c1d683a903fe073c0e8851b0c4107461d683bb075207fc10d41cf85ce07243bd832e828b00c40a241c9865a07a419741c186ea) (q (ReplayFast.packedGroup 6 0x68419a403983360d1a01bc1950e5d00c60a18778802315a42bc82ef0b4900160088478800300140088000805f001402240258022113a011c01108c5005e008801680430cbc0e3809a802b00540544009886606c4004401b87d217d2005c26908a100260588026800f0c3436d400589f6002c28580070a1e0014189850305fe1962002c0070a1e008c005850b078a001c28780050e32196c2814005801200142404007800e0434005850b062e0024002801b0a220424047850d09f6142418d8503062206bc23f80d28037006c1f285068037002c316850a800f001c1cc8506800f002c2858729047614241d68317082213e41dc86810a0a001400380210952117c01784fc8017006c00580250062140c18584fa804b055427e84bd080212ec23980250a0a00dc27f80fd021e13ea01bc01b00160eb40028007040613e4017c4fb00a601b2012c4010036002c33f810d01fa0494280401b8a1e009400d84fa804b13ec011c11d09f9006e1848009000a19aa005c4fd0a02002c289804b0a0e10a41f285108017008c287801b0a02002c286843d0049002e011850f0012002c180835903221892011c0230a2610bc2804023804600961f08510804710ec28040218d9213f200dc11d09f5005624b83f30bf5004e19f843d09b6197c1a381c70df1004628c851d0036151408e80210046004c0128011002a028c02183090179006e294801b005e153200dc01b0a920e6429a83ab006e0fcc292402f87320fac29a401b8a3a006c2a080210046004c0128011002a028c0218305007a00fc01784c3071e022c1ac854d009e14a2017c0210046004c0128011002a028c021801b0a820c1423d80ab0a42124401080230026009400880150146010c00d8541060a00bc01c820b04ae14b401d85150e7e14c405d87488073095c01c803b048608d428a8531023601ba017c23f0036150419083ad0042008c0098025002200540518043060a00f401f805908f6130c1c8838f0666022c1ac854d009600ba02cc0ab01ae1484086839680370eb429484430042008c009802500220054051804300761474191852d061602cc3a4818f0e22016428a85310732014c29a86b100361dba059c0210046004c0128011002a028c02185290a3a0c8c296830b0946116405586670a4102ae01080230026009400880150146010c01e8039021e0352051c0a30156022c2a240ab8cba14b418980c8814702ac2a0833d014502ae28e80cd0a9202cc055854507720be41b983e1005502ae08e830f01561c9a066c0b307620604294843b087a15142a0830f0193147408e80bd81560f3a059c3190a5a0c5c2a282ff0a3a04742a287190157134c22a80d681470d9419640738c4e01ca04cc11d020501ee21f829280e307c414f82c880d30f34337839080cf03ec196406588060c0c203403387620fea018c321075a1c6a017c2e7032e026a015c02b00530c841d6808b00520b9c0cb8399013500a6014808a8057017401783ab0056022c12181d1073205a418b834302120eec0eb815102f100be0178591005600c42d485650afa04541cc806480630eb40198248805f00bc1dd80590ba604941718680805f00bc07b8030805f00bc045403183fa08d41dd822b090a02f4033402b847600ac30d844101c500ae067802a805f0c5c0e7402b80f6091c0158389075a02640178069006202aa034c247075a07f43a2806904d601c203dc3ad047604dc11d802b0c1e02642ef85ef014615942be83110b52033403d859081570eec1d040a3875a092c2e9812904e9026e196832f03d206fa04cc0d10ba5023e1dd815880f3087c1d4407787ea0942039c31302420f3a02cc23500b101c6017823b07761e1439d809905b6072c03b405d87320942017c05d08721114017807080bb00bc388805d00f201c607c85d280bb00bc1a780da805f0b1c1db842d04760eb4064818b07ba0c84017805d04da01c415884af0bd60b72017c02f0562053421683b704760eb41ee802b0192106431c808f030601ca017c23b075a062c190842d076e03240178127023202ac01482bf0a5e0844051402f84760eb40c58321085a00ac1db80c90562047c017812b052e02ca017c2b104760eb40c58321085a0edc064802f00d2041c04d81df01fd047e11d842d023e0b5a095c41f057e028a08fc42d02e612aa034c3c9056601a2075c43306da058c26840e981d200d420e40db81b616aa071c31d075a14ea06dc3990d2e16fc02780a081570ef4055811881930eb423740318062019c07140bb831e016204fc0a9013e0286050811e815316f4073804b092d027e2d58343087e027c2df869704f210243928346813f0fdc1d1843f064e09f404f40a784fe0ecc28f84470805028602584d8813f13741bc84c680ff1aec099407783f6077c157820880930d0c2e8834307a60d1419e8077076a07f403f828b04621cec0be8049013e032421a813b0a8501fe03b833d068600a430c860d07a60ccc03f860303fa0ed430e8301014e02840cc85dd0db606e426140a78c06187418082330292177409884d280ff0ed419e83430e020ce203bc33d068600a430e86190c1a0c0407d85fb0a9214441e9808d066617b40958603079a029c26984d500d6112c2598251078201dc0ab807f01d60a7416580a907e6056a03fc3010d4e152428884f50716) (ReplayFast.packedGroup 6 0x1bc0504007806200a4002834300de0044097859707a216042d985570ad6014c26684d309aa0c3c338806b08e6001c00e82f104ce1b1a00ec3b1005a04fc1a381970039001e2b5830f0b02014c275832707ea192c2d683530e7e07dc00380a30182008a014c029000b00142aa83d1099a1a4c01b803a806700cc2cc403b87d2018c2f34037800a00c4097855507a2133434983eb003e0ec4178805b027e02ba002c0050aaa00c401b835707d601d402e809507a2134c03583e900e500de1f58064800b0d0c0168005007607d401b86f9010a01d2002c1fd005a0fac03a82f1000a0d1a039c02d01520772037c09d0059018e00783e90aba1bcc2c4405b805a052c039812c8023059c008403186a200b6018802d011615fc1e884cd00361a4c1f785cb068603bc02d83f30b55016e00d83ef0b9604fc04840478546016c16540338bca15c42f48153008d00b62e983eb006600b42ed833f014e176c016807707fa04ea030c3ef0c2d01661f48600804f009c030822e8007000c273402d805a00ce2d58059025d00b602c802d0ba60ec401983eb00dd00ce02c802d00660f54031807c80db0ec4019806f00fa0f5202cc5d30bb601b41f5805880db0fb404f405986860ec4036832f00b20ff2036c06d081501961d8806481070e1c1a183b3081604fc1fe819b091d01de0418077082d02160e4808481530ecc19980a9051210fc20140a9869a10341d983330bc60e1c021401d85ce0bfc0764005803a0cd4002408180ea0ecc021815f00ea013c013808100f60f52053c059065d020e03d8340800b019c02c8005010602e406f402584e609bc0a380250925028e13781c3040d019e1ba806680e701ec09d406780ce0caa015c02b001901be019840500e60ff2015c3e90055007e03e801e80cb015c154401f80e6007a013c06f00ca009a04bc405080601cc1a3409581ea15dc18985d88117022c2c140918392190a045c01508520ec4045809b0b11022e1f7801a810f093c14a4085849e06fa002c2630009020e12e80048103097c002407d850a001203dc085000901de043800480eb09fc002407385060012037c2bd000901b613c800480cf06f400240658572001202cc1bb0009015e1008004809f07fc002404b8766015a024c0750d1100fe1898072806b0ec40ce4003800600d201bc291006d0046081803e801f003c008403d801e00f2022c00f0389010e00784ee807f003c2bc4035801e13ca018c00f0b9d00b600784468057003c3094019801e0c9200ac0150122012c27b401580320944015801501c205dc09e800f0032005400283e504a200ac07081770c3a02d409a813f006a0f0c2d3802d006100d6007801904a200ac00a800507ca0dcc0708177026a04fc306861d06ce0254180810b0ca500b600781170c3900ae00c800507ca0944198817f03ca0cb401680488033006402580e7010a03140b0401980ce012c0738019037a0ca409e813b0a5e075409f802702e2003c29b804b00561874018c49d0b1d00ae007853707c202dc00640198096039c0158261065e006409d402b8096032c073402987661c1a010c0830145003e1cc8005001e0fcc06d401b80960012007c08b00360eac1cc800f00420c0c19a81350276025c04080650c16108c014804e80430e6400280210dc2108c1f5802a805303843b5400f875a003a00dc0590089003e014800e802f036c2dd400d8056187a002c5c5003617ec264803f0be6001400d85fb07ce16c412881630629001600d85fb000a02e405f83e7027a16c2002c06d000a0b1401f85f3078a07aa002c03f0be60a74021806d003617ec03785f90b0a17c4276807b006a166c1bf84df0ae6175438c831309a6132c26a83e700621aa431b84b30b6207cc07585f708a607dc166827104ee016c00b80050932003200dc077003600fc2f9808300da04bc2d8814b08ad006e01f85f300ee020c2fe83c500fa010c2fc806d0be20b140d381ef05a2195c2fb85d50282114c0a5826705e2006a041c465006901de01f85f3014617f41f685b100ee006a03ec03f0be60a74051807d0105028e2148465077e044a03ec29d007e17cc1e2807d0bfa01dc0a0407d88520a6a03bc14b007e17cc09a83c50382075201fc0430bf201f403b815702ba00fc2cd407780ee17ec334807c81270f04056809301d101f603e80770bf6028421483b101370d0c32f83470ca20cba047c38701130ec4214821280ef125403b8089001217da044c585011204fc1f086d70bf9022602185f900de193a004c3c10866002401a83710efd002621983c10f06002203ec6970bf901ee03d83bf044501ee03d85b10b8a12d41f385fa80f70efc3198173011206b41be802700fa042c05a869d030a1712036c5c500f617f41a885fb07ce01b203dc351041901be02185f90b0a04742b9406d809616c40b1874e80bb08cc399405987320f94021404f828a05fa022c05d0ba2013c045402381b2008a01dc471069a00ea01cc237070e00e201dc325008900e614981fd00760ecc3158039041d00ee1d9803a808b191c03d847107660d0c173819b014e026a021c0430b8a10ec217825080871714022804f0bea010c1f185fa80870f2c021404587960944021c5f901160eac0e8403f85ca15ca01ec03d009617e41f78612807b10a432f4023804612fc19d403b87fe))) (q (q (ReplayFast.packedGroup 4 0x177c0fb803f031e001c08885ee800f00b40a583b100ea013c040807f0429001601880010c0a16442b286cb09a6112c26686710006185c2d4861b0d9217bc0fe857d078e1914307400387620004018802d068614fc014804300061be40e381c9010e075409c4003800e003c00085a90b2200c42b286cb099a1a4c08885ef0a7e07f404140018002004400080310006138c346806f025e04042c0400380020fac002802d000601bc00c83e90046178c02083430039006614e801880470d64386840e803b048c03381650209006602b86488007000401183eb000a01bc00c80a08003009c00083e90c2100060008031025e009c001865d0365000e1f5801f005a052c0188027001e0fac00283b100860f541f480c700f616242ba80a5094e1c9a000c02701420fac00f802d0296003c011803107a2134c03584cd0d26000c04a801d025e009c1f5800507620fd4021833307aa0fa404680c700f616242ba85e70bae1b640ee80a506c201a41af804d01ca03c40128001054e114a00ec01d004f0fac014860907d600a40078031025e15ac2c08727099a1a4c267801f05e10066325803500320ddc17a82f3094a015c01340298762007c02d402387d6001403a804f046e012a00ec03100b1001e01c802c800b001c002801180de1822003c007000a) (ReplayFast.packedGroup 3 0x1141f580288003000401684290036024c0c6802d00020f041d88003096a0b0403c8048800700b400084290126022c04c80030112099c1a8808f00361d54019800b00aa014c02883d10996135431b84b3000e0a7400283ef0b41001e04983c10b3a0282002c0710596011c01780c301ba11dc230805e80070004010802c8003000c000803100de14fa001c3b100021644018861b005a003c00280030afa14fc393814b099a1a4c079804d000e007c205400780da00b40a583d507fe031c03d80a4800700040018060800b000400186170b52164401886050c36159436584cd09a61a4c22580050afa14fc1e3860f0cba)) (q (ReplayFast.packedGroup 1 0xec40058004801b0ec4016843d0135002e1f580608013006c01e814b07e6005a002c02d087a0012003c0090059001604b8383003e1ad2001c001001a) (ReplayFast.packedGroup 0 0xa8001005a002401680050026000a002c02b000300040038001001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h61 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u121 (R u107 Z2102 107) 121),Z3200,Z4142⟩,⟨Z609,Z2362,Z3515,Z609⟩,⟨Z1354,Z2652,(R Z3953 u32 32),Z1354⟩,⟨Z1617,Z2855,(R Z4049 u90 90),Z1617⟩⟩,⟨⟨(R u7 Z285 7),(R u107 Z2211 107),(R Z3263 u125 125),Z4167⟩,⟨(R u70 Z677 70),Z2385,Z3658,(R u70 Z677 70)⟩,⟨Z1395,(R u114 Z2687 114),Z3985,Z1395⟩,⟨Z1749,Z2911,Z4072,Z1749⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u107 Z2258 107),Z3307,(R u71 (R u70 Z342 70) 71)⟩,⟨Z752,(R u107 Z2425 107),Z3823,Z752⟩,⟨Z1488,Z2782,Z4007,Z1488⟩,⟨(R (R Z1901 u69 69) u97 97),(R u121 (R u107 Z3037 107) 121),(R Z4090 u32 32),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨(R u107 Z507 107),(R Z2326 u125 125),Z3376,(R u107 Z507 107)⟩,⟨(R (R Z1158 u83 83) u85 85),(R u114 (R u82 Z2582 82) 114),Z3881,(R (R Z1158 u83 83) u85 85)⟩,⟨Z1563,Z2815,Z4029,Z1563⟩,⟨(R u71 Z1993 71),(R u61 (R u57 Z3106 57) 61),Z4114,(R u71 Z1993 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2144,(R Z3208 u125 125),Z4154⟩,⟨(R (R Z627 u69 69) u73 73),Z2367,Z3569,(R (R Z627 u69 69) u73 73)⟩,⟨(R (R Z1372 u83 83) u89 89),Z2656,Z3963,(R (R Z1372 u83 83) u89 89)⟩,⟨Z1638,Z2859,(R Z4058 u90 90),Z1638⟩⟩,⟨⟨(R u71 Z301 71),(R u107 Z2219 107),Z3294,(R u71 Z301 71)⟩,⟨(R u7 Z694 7),(R u107 Z2409 107),Z3715,(R u7 Z694 7)⟩,⟨Z1420,Z2729,(R Z3989 u32 32),Z1420⟩,⟨(R (R Z1795 u67 67) u97 97),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125),Z4076,(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨(R u1 Z370 1),Z2263,Z3316,(R u1 Z370 1)⟩,⟨Z781,(R (R Z2456 u44 44) u64 64),Z3854,Z781⟩,⟨Z1510,(R u114 Z2790 114),Z4011,Z1510⟩,⟨(R u70 Z1941 70),(R u121 (R u107 Z3041 107) 121),(R Z4096 u32 32),(R u70 Z1941 70)⟩⟩,⟨⟨Z532,Z2330,Z3385,Z532⟩,⟨Z1198,Z2594,Z3909,Z1198⟩,⟨Z1567,Z2835,(R Z4033 u84 84),Z1567⟩,⟨(R u71 Z2000 71),(R u61 (R u57 Z3116 57) 61),Z4119,(R u71 Z2000 71)⟩⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2166,Z3244,Z4158⟩,⟨(R u70 Z661 70),Z2372,Z3579,(R u70 Z661 70)⟩,⟨Z1378,Z2666,Z3975,Z1378⟩,⟨Z1698,(R Z2885 u64 64),(R Z4062 u90 90),Z1698⟩⟩,⟨⟨(R u71 Z312 71),(R u107 Z2250 107),Z3298,(R u71 Z312 71)⟩,⟨(R u71 Z714 71),(R u107 Z2414 107),Z3761,(R u71 Z714 71)⟩,⟨Z1457,(R (R (R Z2752 u85 85) u113 113) u125 125),Z3993,Z1457⟩,⟨(R Z1825 u44 44),(R u121 (R u114 Z2977 114) 121),Z4081,(R Z1825 u44 44)⟩⟩,⟨⟨Z431,Z2304,Z3331,Z431⟩,⟨Z957,Z2473,Z3861,Z957⟩,⟨(R (R Z1528 u86 86) u90 90),(R Z2803 u86 86),(R Z4015 u84 84),(R (R Z1528 u86 86) u90 90)⟩,⟨(R u70 Z1950 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4100 u32 32),(R u70 Z1950 70)⟩⟩,⟨⟨Z559,Z2341,Z3434,Z559⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2619 u59 59),Z3929,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1572,Z2841,(R Z4037 u84 84),Z1572⟩,⟨Z2019,(R u61 (R u57 Z3123 57) 61),Z4132,Z2019⟩⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u107 Z2198 107),(R Z3258 u125 125),Z4163⟩,⟨(R u70 Z670 70),Z2380,Z3635,(R u70 Z670 70)⟩,⟨Z1385,(R u114 Z2676 114),(R Z3981 u84 84),Z1385⟩,⟨(R u114 Z1733 114),Z2903,Z4066,(R u114 Z1733 114)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u107 Z2254 107),Z3302,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z727 71),(R u107 Z2419 107),Z3789,(R u71 Z727 71)⟩,⟨(R (R Z1478 u85 85) u125 125),Z2768,Z4000,(R (R Z1478 u85 85) u125 125)⟩,⟨Z1880,(R u121 Z3027 121),Z4086,Z1880⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z2317,Z3339,(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R u6 Z1073 6),Z2486,Z3866,(R u6 Z1073 6)⟩,⟨Z1547,Z2811,(R Z4019 u32 32),Z1547⟩,⟨(R u7 Z1976 7),Z3099,Z4109,(R u7 Z1976 7)⟩⟩,⟨⟨Z577,Z2358,Z3472,Z577⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z2642 u83 83) u113 113),Z3943,(R (R Z1344 u25 25) u59 59)⟩,⟨Z1578,Z2846,(R Z4045 u84 84),Z1578⟩,⟨Z2040,Z3178,Z4137,Z2040⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3205 u125 125),Z4145⟩,⟨Z610,Z2363,Z3550,Z610⟩,⟨(R (R Z1369 u83 83) u89 89),Z2653,Z3955,(R (R Z1369 u83 83) u89 89)⟩,⟨Z1619,Z2856,(R (R Z4050 u32 32) u90 90),Z1619⟩⟩,⟨⟨(R u7 Z286 7),(R u107 Z2214 107),Z3291,(R u7 Z286 7)⟩,⟨(R u70 Z679 70),Z2386,Z3660,(R u70 Z679 70)⟩,⟨Z1407,Z2690,Z3986,Z1407⟩,⟨(R Z1768 u43 43),(R u121 Z2930 121),Z4073,(R Z1768 u43 43)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u107 Z2259 107),Z3308,(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z760 u32 32),(R u107 Z2427 107),Z3828,(R Z760 u32 32)⟩,⟨Z1499,(R u114 Z2784 114),Z4008,Z1499⟩,⟨(R u6 Z1924 6),(R u121 Z3038 121),(R Z4091 u32 32),(R u6 Z1924 6)⟩⟩,⟨⟨(R u107 Z510 107),(R Z2327 u125 125),Z3378,(R u107 Z510 107)⟩,⟨Z1170,(R u114 (R u82 Z2583 82) 114),Z3883,Z1170⟩,⟨Z1564,Z2817,Z4030,Z1564⟩,⟨(R u71 Z1994 71),(R u61 (R u57 Z3110 57) 61),Z4115,(R u71 Z1994 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2155,(R Z3209 u125 125),Z4155⟩,⟨(R (R Z628 u69 69) u73 73),Z2368,Z3570,(R (R Z628 u69 69) u73 73)⟩,⟨(R (R Z1374 u83 83) u89 89),Z2657,Z3967,(R (R Z1374 u83 83) u89 89)⟩,⟨Z1639,(R Z2880 u64 64),(R Z4059 u90 90),Z1639⟩⟩,⟨⟨(R u71 Z302 71),(R u107 Z2220 107),Z3295,(R u71 Z302 71)⟩,⟨(R u7 Z703 7),Z2411,Z3756,(R u7 Z703 7)⟩,⟨(R (R Z1422 u84 84) u90 90),(R (R Z2747 u113 113) u125 125),(R Z3990 u32 32),(R (R Z1422 u84 84) u90 90)⟩,⟨Z1799,(R u121 Z2973 121),(R Z4077 u32 32),Z1799⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2268,Z3319,(R (R Z391 u25 25) u41 41)⟩,⟨Z786,(R (R Z2458 u44 44) u64 64),Z3858,Z786⟩,⟨Z1511,(R u114 Z2791 114),Z4012,Z1511⟩,⟨(R u70 Z1944 70),Z3052,(R Z4097 u32 32),(R u70 Z1944 70)⟩⟩,⟨⟨Z544,Z2332,Z3386,Z544⟩,⟨(R (R Z1210 u84 84) u86 86),(R (R Z2615 u49 49) u59 59),Z3911,(R (R Z1210 u84 84) u86 86)⟩,⟨Z1569,Z2836,(R Z4034 u84 84),Z1569⟩,⟨(R u71 Z2002 71),(R u61 (R u57 Z3117 57) 61),Z4120,(R u71 Z2002 71)⟩⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2167,Z3245,Z4159⟩,⟨(R u70 Z664 70),Z2374,Z3602,(R u70 Z664 70)⟩,⟨Z1379,Z2667,Z3977,Z1379⟩,⟨(R Z1718 u50 50),Z2890,Z4063,(R Z1718 u50 50)⟩⟩,⟨⟨(R u71 Z313 71),(R u107 Z2251 107),Z3299,(R u71 Z313 71)⟩,⟨(R u71 Z720 71),(R u107 Z2415 107),Z3762,(R u71 Z720 71)⟩,⟨(R (R Z1475 u85 85) u89 89),Z2753,Z3994,(R (R Z1475 u85 85) u89 89)⟩,⟨Z1833,(R u121 Z2978 121),Z4082,Z1833⟩⟩,⟨⟨Z437,Z2306,Z3333,Z437⟩,⟨(R Z975 u18 18),Z2482,Z3862,(R Z975 u18 18)⟩,⟨(R (R Z1532 u86 86) u90 90),Z2806,(R Z4016 u90 90),(R (R Z1532 u86 86) u90 90)⟩,⟨(R u70 Z1951 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z4101 u32 32),(R u70 Z1951 70)⟩⟩,⟨⟨Z574,Z2342,Z3437,Z574⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2625,Z3933,(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,⟨Z1573,Z2843,(R Z4039 u84 84),Z1573⟩,⟨Z2022,(R u61 (R u57 Z3124 57) 61),Z4134,Z2022⟩⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u107 Z2206 107),(R Z3259 u125 125),Z4164⟩,⟨(R u70 Z673 70),Z2381,Z3645,(R u70 Z673 70)⟩,⟨Z1389,Z2681,(R Z3982 u84 84),Z1389⟩,⟨(R u114 Z1736 114),Z2908,Z4068,(R u114 Z1736 114)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u107 Z2255 107),Z3303,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z729 71),(R u107 Z2420 107),Z3791,(R u71 Z729 71)⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),(R Z2778 u50 50),Z4003,(R (R (R Z1479 u85 85) u89 89) u125 125)⟩,⟨Z1886,(R u121 (R u107 Z3028 107) 121),Z4087,Z1886⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z2320,Z3372,(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R u7 Z1118 7),Z2487,Z3868,(R u7 Z1118 7)⟩,⟨(R Z1558 u32 32),Z2812,Z4023,(R Z1558 u32 32)⟩,⟨(R u7 Z1978 7),Z3100,Z4110,(R u7 Z1978 7)⟩⟩,⟨⟨Z578,Z2359,Z3510,Z578⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2644 u83 83) u113 113),(R Z3945 u84 84),(R (R Z1345 u25 25) u59 59)⟩,⟨Z1579,Z2847,(R Z4046 u84 84),Z1579⟩,⟨Z2060,(R (R Z3184 u58 58) u64 64),Z4138,Z2060⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3206 u125 125),Z4146⟩,⟨Z616,Z2365,Z3564,Z616⟩,⟨(R (R Z1370 u83 83) u89 89),Z2654,Z3957,(R (R Z1370 u83 83) u89 89)⟩,⟨Z1626,Z2857,(R Z4054 u90 90),Z1626⟩⟩,⟨⟨(R u7 Z287 7),(R u107 Z2217 107),Z3292,(R u7 Z287 7)⟩,⟨Z682,Z2390,Z3708,Z682⟩,⟨Z1408,(R Z2698 u84 84),Z3987,Z1408⟩,⟨(R u107 Z1780 107),(R u121 Z2933 121),Z4074,(R u107 Z1780 107)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2260,Z3309,(R u71 (R u70 Z344 70) 71)⟩,⟨Z775,Z2432,Z3829,Z775⟩,⟨Z1500,(R u114 Z2785 114),Z4009,Z1500⟩,⟨(R u70 Z1938 70),(R u121 (R u107 Z3039 107) 121),(R Z4093 u32 32),(R u70 Z1938 70)⟩⟩,⟨⟨(R u107 Z519 107),(R Z2328 u125 125),Z3382,(R u107 Z519 107)⟩,⟨Z1176,(R u114 (R u82 Z2587 82) 114),Z3900,Z1176⟩,⟨Z1565,Z2833,Z4031,Z1565⟩,⟨(R u71 Z1997 71),(R u61 (R u57 Z3111 57) 61),Z4117,(R u71 Z1997 71)⟩⟩⟩,⟨⟨⟨Z161,Z2161,Z3211,Z4156⟩,⟨Z633,Z2369,Z3572,Z633⟩,⟨Z1375,Z2664,Z3971,Z1375⟩,⟨(R u1 Z1644 1),(R Z2881 u64 64),(R Z4060 u90 90),(R u1 Z1644 1)⟩⟩,⟨⟨(R u71 Z303 71),(R u107 Z2221 107),Z3296,(R u71 Z303 71)⟩,⟨(R u7 Z704 7),Z2412,Z3759,(R u7 Z704 7)⟩,⟨(R (R Z1423 u84 84) u90 90),(R (R (R Z2748 u85 85) u113 113) u125 125),Z3991,(R (R Z1423 u84 84) u90 90)⟩,⟨(R Z1820 u44 44),(R u121 (R u114 Z2974 114) 121),Z4078,(R Z1820 u44 44)⟩⟩,⟨⟨Z421,Z2275,Z3320,Z421⟩,⟨Z907,(R (R Z2460 u44 44) u64 64),Z3859,Z907⟩,⟨Z1517,Z2793,Z4013,Z1517⟩,⟨(R u70 Z1946 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4098 u32 32),(R u70 Z1946 70)⟩⟩,⟨⟨(R Z551 u44 44),Z2335,Z3410,(R Z551 u44 44)⟩,⟨(R (R Z1290 u18 18) u25 25),(R (R Z2616 u49 49) u59 59),Z3921,(R (R Z1290 u18 18) u25 25)⟩,⟨Z1570,Z2837,(R (R Z4035 u32 32) u84 84),Z1570⟩,⟨(R u71 Z2003 71),(R u61 (R u57 Z3118 57) 61),Z4121,(R u71 Z2003 71)⟩⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2168,Z3246,Z4160⟩,⟨(R u70 Z667 70),Z2377,Z3610,(R u70 Z667 70)⟩,⟨Z1383,(R u114 Z2674 114),Z3979,Z1383⟩,⟨Z1730,Z2896,(R Z4064 u32 32),Z1730⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u107 Z2252 107),Z3300,(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u71 Z723 71),Z2416,Z3763,(R u71 Z723 71)⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),Z2755,Z3997,(R (R (R Z1476 u85 85) u89 89) u125 125)⟩,⟨Z1850,(R u121 (R u114 Z2980 114) 121),Z4084,Z1850⟩⟩,⟨⟨Z440,Z2309,Z3335,Z440⟩,⟨Z976,Z2484,Z3863,Z976⟩,⟨(R (R Z1533 u86 86) u90 90),Z2807,Z4017,(R (R Z1533 u86 86) u90 90)⟩,⟨Z1952,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4104,Z1952⟩⟩,⟨⟨Z575,Z2343,Z3439,Z575⟩,⟨(R (R Z1295 u18 18) u58 58),Z2626,Z3935,(R (R Z1295 u18 18) u58 58)⟩,⟨Z1575,Z2844,(R Z4043 u84 84),Z1575⟩,⟨Z2025,Z3158,Z4135,Z2025⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u107 Z2207 107),(R Z3260 u125 125),Z4165⟩,⟨(R u70 Z674 70),Z2382,Z3654,(R u70 Z674 70)⟩,⟨Z1390,(R u114 Z2684 114),(R Z3983 u90 90),Z1390⟩,⟨(R (R Z1741 u66 66) u97 97),Z2909,Z4069,(R (R Z1741 u66 66) u97 97)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u107 Z2256 107),Z3305,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z730 71),(R u107 Z2421 107),Z3792,(R u71 Z730 71)⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),(R u114 Z2780 114),Z4004,(R (R (R Z1480 u85 85) u89 89) u125 125)⟩,⟨Z1892,(R u121 Z3029 121),Z4088,Z1892⟩⟩,⟨⟨Z474,(R Z2323 u125 125),Z3373,Z474⟩,⟨(R u7 Z1127 7),(R u114 Z2579 114),Z3874,(R u7 Z1127 7)⟩,⟨Z1561,Z2813,Z4027,Z1561⟩,⟨(R u71 Z1988 71),Z3101,Z4111,(R u71 Z1988 71)⟩⟩,⟨⟨Z579,Z2360,Z3512,Z579⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R Z2646 u83 83) u113 113),(R Z3947 u90 90),(R (R Z1346 u25 25) u59 59)⟩,⟨Z1581,Z2849,(R Z4047 u84 84),Z1581⟩,⟨(R u121 (R u107 Z2093 107) 121),Z3196,Z4139,(R u121 (R u107 Z2093 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2143 u44 44) u58 58),(R Z3207 u125 125),Z4153⟩,⟨Z622,Z2366,Z3568,Z622⟩,⟨(R Z1371 u89 89),Z2655,Z3961,(R Z1371 u89 89)⟩,⟨Z1637,Z2858,(R Z4057 u90 90),Z1637⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u107 Z2218 107),Z3293,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z691 7),Z2392,Z3713,(R u7 Z691 7)⟩,⟨Z1411,Z2700,Z3988,Z1411⟩,⟨(R u107 Z1789 107),(R u121 Z2937 121),Z4075,(R u107 Z1789 107)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2261,Z3315,(R u71 (R u70 Z345 70) 71)⟩,⟨Z777,Z2435,Z3830,Z777⟩,⟨(R Z1505 u32 32),Z2787,Z4010,(R Z1505 u32 32)⟩,⟨(R u70 Z1940 70),(R u121 Z3040 121),(R Z4094 u32 32),(R u70 Z1940 70)⟩⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z2329,Z3384,(R (R Z521 u67 67) u73 73)⟩,⟨(R Z1184 u32 32),(R u114 (R Z2588 u113 113) 114),(R Z3907 u90 90),(R Z1184 u32 32)⟩,⟨Z1566,Z2834,(R (R Z4032 u84 84) u90 90),Z1566⟩,⟨(R u71 Z1999 71),(R u61 (R u57 Z3112 57) 61),Z4118,(R u71 Z1999 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z2164,(R (R Z3236 u59 59) u64 64),Z4157⟩,⟨(R u6 Z644 6),Z2371,Z3575,(R u6 Z644 6)⟩,⟨Z1377,Z2665,Z3973,Z1377⟩,⟨Z1693,(R Z2884 u64 64),(R Z4061 u90 90),Z1693⟩⟩,⟨⟨(R u71 Z311 71),(R u107 Z2222 107),Z3297,(R u71 Z311 71)⟩,⟨(R u7 Z706 7),(R u107 Z2413 107),Z3760,(R u7 Z706 7)⟩,⟨Z1428,(R (R (R Z2751 u85 85) u113 113) u125 125),Z3992,Z1428⟩,⟨(R Z1824 u44 44),(R u121 Z2975 121),Z4079,(R Z1824 u44 44)⟩⟩,⟨⟨Z425,Z2276,Z3321,Z425⟩,⟨Z916,(R (R Z2461 u44 44) u64 64),Z3860,Z916⟩,⟨Z1523,(R u114 Z2796 114),Z4014,Z1523⟩,⟨(R u70 Z1949 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z4099 u32 32),(R u70 Z1949 70)⟩⟩,⟨⟨(R Z553 u44 44),Z2340,Z3422,(R Z553 u44 44)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R Z2618 u49 49) u59 59),Z3927,(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨Z1571,Z2840,(R Z4036 u84 84),Z1571⟩,⟨(R u71 Z2004 71),(R u61 (R u57 Z3122 57) 61),Z4122,(R u71 Z2004 71)⟩⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u107 Z2197 107),Z3247,Z4161⟩,⟨(R u70 Z668 70),Z2379,Z3620,(R u70 Z668 70)⟩,⟨Z1384,(R u114 Z2675 114),Z3980,Z1384⟩,⟨(R u114 Z1731 114),Z2902,Z4065,(R u114 Z1731 114)⟩⟩,⟨⟨Z315,(R u107 Z2253 107),Z3301,Z315⟩,⟨(R u71 Z726 71),Z2418,Z3784,(R u71 Z726 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2767,Z3998,(R (R Z1477 u89 89) u125 125)⟩,⟨Z1851,(R u121 Z3026 121),Z4085,Z1851⟩⟩,⟨⟨Z460,Z2311,Z3337,Z460⟩,⟨(R Z977 u18 18),Z2485,Z3864,(R Z977 u18 18)⟩,⟨Z1534,Z2808,Z4018,Z1534⟩,⟨Z1958,Z3095,Z4108,Z1958⟩⟩,⟨⟨Z576,Z2345,Z3469,Z576⟩,⟨Z1322,(R Z2641 u113 113),Z3940,Z1322⟩,⟨Z1576,Z2845,(R Z4044 u84 84),Z1576⟩,⟨Z2028,(R u61 Z3166 61),Z4136,Z2028⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R u107 Z2209 107),(R Z3261 u125 125),Z4166⟩,⟨(R u70 Z676 70),Z2384,Z3656,(R u70 Z676 70)⟩,⟨Z1391,(R u114 Z2685 114),(R Z3984 u90 90),Z1391⟩,⟨Z1746,Z2910,Z4071,Z1746⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u107 Z2257 107),Z3306,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z732 71),Z2422,Z3816,(R u71 Z732 71)⟩,⟨Z1481,Z2781,Z4006,Z1481⟩,⟨(R (R Z1900 u69 69) u97 97),(R u121 Z3036 121),Z4089,(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨(R Z496 u43 43),(R Z2325 u125 125),Z3375,(R Z496 u43 43)⟩,⟨(R u71 Z1156 71),(R u114 (R u82 Z2580 82) 114),Z3875,(R u71 Z1156 71)⟩,⟨Z1562,Z2814,Z4028,Z1562⟩,⟨(R u71 Z1991 71),Z3102,Z4112,(R u71 Z1991 71)⟩⟩,⟨⟨Z580,Z2361,Z3514,Z580⟩,⟨(R Z1347 u59 59),Z2647,Z3949,(R Z1347 u59 59)⟩,⟨Z1585,Z2850,(R Z4048 u90 90),Z1585⟩,⟨(R u121 Z2096 121),Z3198,Z4141,(R u121 Z2096 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
