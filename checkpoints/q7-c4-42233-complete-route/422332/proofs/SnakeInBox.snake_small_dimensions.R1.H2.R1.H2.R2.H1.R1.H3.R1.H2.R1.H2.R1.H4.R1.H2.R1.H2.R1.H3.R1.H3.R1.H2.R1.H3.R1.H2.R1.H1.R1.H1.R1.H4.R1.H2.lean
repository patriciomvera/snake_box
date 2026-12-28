import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (lf 7181000739) (lf 15906480331) (lf 59930565173323)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 120960776315076) (lf 132507192090799)) (node (node (lf 6107160603) (lf 15704580202) (lf 6107160603) (lf 6107160603)) (lf 106115557138589) (lf 53332555767885) (lf 1711436585126035516)) (node (node (lf 6644080675) (lf 14227767350) (lf 6644080675) (lf 6644080675)) (lf 117111478853827) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 73733) (lf 3342681) (lf 73733) (lf 73733)) (lf 4094009381) (lf 14966989007) (lf 62129722712109)) (node (node (lf 5570256915) (lf 11274616837) (lf 5570256915) (lf 5570256915)) (lf 3557072917) (lf 66526426865737) (lf 1657386792661942320)) (node (node (lf 4093878293) (lf 12886089792) (lf 4093878293) (lf 4093878293)) (lf 8523341871) (lf 123709890928845) (lf 1153061708313116862)) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490512067) (lf 59930162520133) (lf 3211553))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 117108525670547) (lf 15301910628) (lf 117108525670547) (lf 117108525670547)) (lf 8120623145) (lf 15101272277) (lf 974931)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 141300197744801) (lf 69825498701855) (lf 141303956250849)) (node (node (lf 25841275035683) (lf 131955623329876) (lf 25841275035683) (lf 25841275035683)) (lf 119311039013061) (lf 16040927431) (lf 3309867))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 6107586627) (lf 8855504637150434525356)) (node (node (lf 10134659209) (lf 12080701492) (lf 10134659209) (lf 10134659209)) (lf 1414163271698956314) (lf 12765570287955624935450) (lf 16712007896)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 97322144410151951708749891) (lf 17114587343) (lf 3449251)) (node (node (lf 10920688686960707141640) (lf 139653010145376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328513094859710530) (lf 16712016073) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 14832738501) (lf 61030076801067)) (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 3691421747) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 16644104312) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 68725987057693) (lf 16980353213)) (node (node (lf 11476967587) (lf 15704342582) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 9445746397716005191888) (lf 3490067))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 14966972615) (lf 68726792478797)) (node (node (lf 10403111059) (lf 442373) (lf 10403111059) (lf 10403111059)) (lf 12617949348) (lf 15101272277) (lf 141303419363537)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 96114251527134608588390430) (lf 139103322218653) (lf 141304358969585)) (node (node (lf 99517413499043) (lf 119860189937736) (lf 99517413499043) (lf 99517413499043)) (lf 1646791) (lf 1603340847750594596) (lf 3457315))) (node (node (node (lf 7379454313395251101828) (lf 3359083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468971) (lf 132505178595529) (lf 130307900350669)) (node (node (lf 14295670933) (lf 16107217008) (lf 14295670933) (lf 14295670933)) (lf 8120705065) (lf 15101272265) (lf 679987)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 869299194305052832) (lf 12913288357932668928030) (lf 9482770506747171700960)) (node (node (lf 10846928735012479320070) (lf 123159932829786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560262142083443769540) (lf 15973810374) (lf 3211569))) (node (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 48933972369429) (lf 1957999)) (node (node (lf 14563942549) (lf 12886007872) (lf 14563942549) (lf 14563942549)) (lf 4362575917) (lf 14967070875) (lf 2072811)) (node (node (lf 106113677910173) (lf 109963242962996) (lf 106113677910173) (lf 106113677910173)) (lf 111063963566275) (lf 53332690051161) (lf 3383707)) (node (node (lf 128104984289447) (lf 138553766936676) (lf 128104984289447) (lf 128104984289447)) (lf 1679437) (lf 132506789388489) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 1597573) (lf 1597573)) (lf 128654538793122) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (lf 3691405347) (lf 14899937478) (lf 16040943791)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 123709890978005) (lf 2089087)) (node (node (lf 29139809902627) (lf 17046683702) (lf 29139809902627) (lf 29139809902627)) (lf 7822338331541218279556) (lf 9445746397715736690848) (lf 3277077))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 11879686309) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 13422362629) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 15101272265) (lf 141303419347121)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 139650863194286) (lf 9298167940976811278492) (lf 141304358904001)) (node (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (lf 48933703852101) (lf 130307766132933) (lf 3309861))) (node (node (node (lf 368669) (lf 3506539) (lf 368669) (lf 368669)) (lf 11879702695) (lf 132506252353741) (lf 132507057823949)) (node (node (lf 30238650327059) (lf 16912523388) (lf 30238650327059) (lf 30238650327059)) (lf 4094058539) (lf 52233044189211) (lf 8523800631)) (node (node (lf 10805829783) (lf 109962437656616) (lf 10805829783) (lf 10805829783)) (lf 1153027620231053472) (lf 15101321423) (lf 9482761497348356702400)) (node (node (lf 11745419427) (lf 136354072559706) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443769480) (lf 15973531814) (lf 3391797))) (node (node (node (lf 9961593105864873607174) (lf 3375481) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 12544200349672429731908) (lf 69826572574799)) (node (node (lf 118757994446996) (lf 14228185172) (lf 118757994446996) (lf 118757994446996)) (lf 4094074909) (lf 53332555817037) (lf 1925339)) (node (node (lf 12953329821) (lf 125356405981236) (lf 12953329821) (lf 12953329821)) (lf 55531042021443) (lf 53332689952801) (lf 3178765)) (node (node (lf 1044931881915957412) (lf 138554169589866) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436448837) (lf 128108474212521) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 7449731143) (lf 1941613)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14899789974) (lf 1974385)) (node (node (lf 6241361947) (lf 12080783412) (lf 6241361947) (lf 6241361947)) (lf 69823350956063) (lf 139103053766869) (lf 1720444884563509310)) (node (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172896167501956) (lf 6778806307) (lf 3244315))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 10537312403) (lf 14630469637) (lf 10537312403) (lf 10537312403)) (lf 3691421737) (lf 1777865) (lf 9445818464107209818288)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 11806208975238779502624) (lf 53332690034767) (lf 141304224751809)) (node (node (lf 8412526037914533249156) (lf 119860995244116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12101460473106039095304) (lf 129757943210148) (lf 3424553))) (node (node (node (lf 1286289) (lf 3375473) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 8855446076609906966672) (lf 139104127590605)) (node (node (lf 1237139) (lf 1187975) (lf 1237139) (lf 1237139)) (lf 3422904347) (lf 52232909905947) (lf 141303956185305)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 5570601027) (lf 140202833862815) (lf 3219847)) (node (node (lf 3288670247) (lf 128657893703776) (lf 3288670247) (lf 3288670247)) (lf 58829979623499) (lf 15638241449) (lf 3408183))) (node (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 12544200349672429617172) (lf 13503584176538449985582)) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 68725718605909) (lf 208915598770268)) (node (node (lf 8265006124671624773776) (lf 138550545711156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55531042086981) (lf 12986944728738600452128) (lf 3293453)) (node (node (lf 25841543503907) (lf 139654083887216) (lf 25841543503907) (lf 25841543503907)) (lf 7315628109) (lf 9150666052578913616040) (lf 3342661))))) (node (node (node (node (node (lf 286727) (lf 3457353) (lf 286727) (lf 286727)) (lf 10994736874783114616866) (lf 14027432133) (lf 59930565173291)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 990910679573102740) (lf 17114734831)) (node (node (lf 6107127827) (lf 16107044871) (lf 6107127827) (lf 6107127827)) (lf 139101174472885) (lf 68725987057749) (lf 17249050861)) (node (node (lf 6644129827) (lf 14630469686) (lf 6644129827) (lf 6644129827)) (lf 125907571876035) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (lf 7315234853) (lf 16040730831) (lf 68726792478821)) (node (node (lf 82814444134824463330082835) (lf 11275378728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661720085) (lf 66526963769417) (lf 1657386792527724592)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 8523341855) (lf 139103322218709) (lf 141304359002361)) (node (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 13490512067) (lf 59930162520101) (lf 3244321))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 117110136283283) (lf 15704342533) (lf 117110136283283) (lf 117110136283283)) (lf 4362510377) (lf 136903762026697) (lf 974899)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 106115557105825) (lf 69825364451407) (lf 141303956250817)) (node (node (lf 30239321546787) (lf 136353669906516) (lf 30239321546787) (lf 30239321546787)) (lf 128107132035269) (lf 16040927399) (lf 3457325))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 6107586579) (lf 9298240007368015970476)) (node (node (lf 14563860629) (lf 442375) (lf 14563860629) (lf 14563860629)) (lf 1414164371210584090) (lf 12765561280206010400794) (lf 140754200363224)) (node (node (lf 53330676293661) (lf 139649252048936) (lf 53330676293661) (lf 53330676293661)) (lf 13356277955) (lf 17114587295) (lf 3482023)) (node (node (lf 97318121824421) (lf 128658162139236) (lf 97318121824421) (lf 97318121824421)) (lf 129206375243971) (lf 16712016041) (lf 3440955)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95669055742114) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (lf 434227) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 120407060603027) (lf 16912449543) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 68725718556749) (lf 141304224522429)) (node (node (lf 11476983971) (lf 16107044918) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 8302034753247350751392) (lf 3522835))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 16040714439) (lf 68726792478765)) (node (node (lf 84672462880915) (lf 1089590) (lf 84672462880915) (lf 84672462880915)) (lf 12617949332) (lf 14564368585) (lf 141303419347177)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 140200686117039) (lf 139103053717709) (lf 141304358969569)) (node (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (lf 1630403) (lf 1603336999258325028) (lf 3178789))) (node (node (node (lf 237585) (lf 3391851) (lf 237585) (lf 237585)) (lf 7449600047) (lf 132506252353743) (lf 130307900350637)) (node (node (lf 117110136348821) (lf 16643981317) (lf 117110136348821) (lf 117110136348821)) (lf 1405189058732671016) (lf 16711950553) (lf 1666396739890462770)) (node (node (lf 6375596055) (lf 98967321215016) (lf 6375596055) (lf 6375596055)) (lf 1153027620231151792) (lf 15101321435) (lf 9482770506747171700928)) (node (node (lf 96218610196643) (lf 125358956118106) (lf 96218610196643) (lf 96218610196643)) (lf 7969930299079227113608) (lf 15973810342) (lf 3309873))) (node (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (lf 62126769446959) (lf 51132995624981) (lf 69826572574827)) (node (node (lf 14563844233) (lf 13422362631) (lf 14563844233) (lf 14563844233)) (lf 4362575901) (lf 999920078253801626) (lf 2072795)) (node (node (lf 12953329823) (lf 116560312827956) (lf 12953329823) (lf 12953329823)) (lf 1613893) (lf 53332690051153) (lf 3178761)) (node (node (lf 128104447402121) (lf 139653278580836) (lf 128104447402121) (lf 128104447402121)) (lf 5167996997) (lf 132506789388457) (lf 3309887)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 6376005711) (lf 16040960235)) (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (lf 3691405331) (lf 14899937430) (lf 17114718415)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 4362592311) (lf 123709890977997) (lf 69826438225983)) (node (node (lf 55528088969251) (lf 109964048269376) (lf 55528088969251) (lf 55528088969251)) (lf 8412634141899923931268) (lf 9445746396616225063072) (lf 3227927))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 12685025453) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 13422862408) (lf 46732801187861) (lf 46732801187861)) (lf 7986470967) (lf 16711950553) (lf 9445818464107210014928)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 139650863194270) (lf 9298154428528259072156) (lf 141304358772929)) (node (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (lf 12101460473106039095364) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 630813) (lf 3342701) (lf 630813) (lf 630813)) (lf 12819243183) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 1252017190627065862) (lf 17046683653) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4093992987) (lf 51133398278219) (lf 2039929)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (lf 1153027620096835744) (lf 17114603743) (lf 3162371)) (node (node (lf 783718705347707014) (lf 138553095848026) (lf 783718705347707014) (lf 783718705347707014)) (lf 8560262142083443753096) (lf 16175145189) (lf 3424565))) (node (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (lf 91880723694654925561987088) (lf 12544200349672429731860) (lf 69826572574767)) (node (node (lf 118757323341960) (lf 14630469639) (lf 118757323341960) (lf 118757323341960)) (lf 8389107765) (lf 68725987057755) (lf 139654890078426)) (node (node (lf 15100813469) (lf 128654940913716) (lf 15100813469) (lf 15100813469)) (lf 46734412161093) (lf 53332555800609) (lf 3195149)) (node (node (lf 1044928033423917192) (lf 139653681234026) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6241787981) (lf 136905372803241) (lf 3424579)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 7449862223) (lf 62129722712165)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 33538661834773) (lf 1777753) (lf 1657386792662171728)) (node (node (lf 2214830101) (lf 442385) (lf 2214830101) (lf 2214830101)) (lf 4228309039) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 55528894308389) (lf 125357211287616) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 7181459523) (lf 3277083))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 12147925139) (lf 14630821978) (lf 12147925139) (lf 12147925139)) (lf 8120623157) (lf 2040025) (lf 9445818464106941382832)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 106115691421873) (lf 69825498701915) (lf 141304224686305)) (node (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12101460473106039078920) (lf 127558718357668) (lf 3162411))) (node (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 6107603027) (lf 139104127590573)) (node (node (lf 1302679) (lf 11274616839) (lf 1302679) (lf 1302679)) (lf 1414164371881738282) (lf 50033349713947) (lf 140754200363224)) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (lf 6644342851) (lf 14967070927) (lf 3227907)) (node (node (lf 3288670245) (lf 131956428636256) (lf 3288670245) (lf 3288670245)) (lf 58829979639883) (lf 16712081641) (lf 3424567))) (node (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 121510599237829) (lf 16175194347)) (node (node (lf 1946378259) (lf 15301640199) (lf 1946378259) (lf 1946378259)) (lf 68723570810925) (lf 51133398294557) (lf 208915598770236)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 97926681079912863791333380) (lf 12986944728738332016672) (lf 3326221)) (node (node (lf 3020251171) (lf 138555109113976) (lf 3020251171) (lf 3020251171)) (lf 14027432139) (lf 1925227) (lf 3162439))))) (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 14832771277) (lf 59930564976683)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 7084346957107568115856) (lf 120960776315028) (lf 16175194319)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472877) (lf 53332555767837) (lf 17249050845)) (node (node (lf 87650737709102135901454371) (lf 15033172022) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125907840311491) (lf 123709890896033) (lf 3293455))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (lf 7315365933) (lf 13893198023) (lf 59930565189709)) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 1549304248956297300) (lf 141303419363565)) (node (node (lf 6241624093) (lf 13422960712) (lf 6241624093) (lf 6241624093)) (lf 69823216672815) (lf 123709890928797) (lf 141304359002353)) (node (node (lf 99517145063587) (lf 139650862661696) (lf 99517145063587) (lf 99517145063587)) (lf 13893181639) (lf 59930162274341) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 12147990677) (lf 15704563818) (lf 12147990677) (lf 12147990677)) (lf 8120705077) (lf 14564368585) (lf 811091)) (node (node (lf 6375612447) (lf 16912621692) (lf 6375612447) (lf 6375612447)) (lf 141300197728433) (lf 69825364451359) (lf 141303956119745)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 128107668906181) (lf 15637995687) (lf 3522863))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 12470404363979179180050) (lf 9298226494919463764140)) (node (node (lf 14563860617) (lf 1105974) (lf 14563860617) (lf 14563860617)) (lf 1548349) (lf 12765570287405265141786) (lf 140754200363224)) (node (node (lf 10625612834976808796176) (lf 12080037940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 13624713411) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 92919941079177) (lf 131956697071716) (lf 92919941079177) (lf 92919941079177)) (lf 981897982156300482) (lf 15638012073) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 128654538801323) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (lf 3557187619) (lf 14967054535) (lf 17114718443)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (lf 1135012671898615964) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 93469629776035) (lf 16643981366) (lf 93469629776035) (lf 93469629776035)) (lf 125908377215173) (lf 9445746397716005191840) (lf 3178773))) (node (node (node (lf 1351813) (lf 3277149) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 16040845519) (lf 68727060930661)) (node (node (lf 1220629) (lf 12885426181) (lf 1220629) (lf 1220629)) (lf 12148048020) (lf 16711885013) (lf 132507057856721)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 140200686117023) (lf 139103053717661) (lf 141304358969537)) (node (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 1695943) (lf 13134568224772871192612) (lf 3195173))) (node (node (node (lf 368657) (lf 3441003) (lf 368657) (lf 368657)) (lf 91277957943850287122169894) (lf 123709085556937) (lf 139104127639725)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228358187) (lf 16711885001) (lf 8523817079)) (node (node (lf 6375858207) (lf 11274731560) (lf 6375858207) (lf 6375858207)) (lf 1153027620231151776) (lf 123710025195727) (lf 9482770506747171569856)) (node (node (lf 11342766243) (lf 128657491050586) (lf 11342766243) (lf 11342766243)) (lf 8560226109437932765320) (lf 15570878630) (lf 3326257))) (node (node (node (lf 253959) (lf 3539315) (lf 253959) (lf 253959)) (lf 62125695672361) (lf 46734814781461) (lf 62129856929871)) (node (node (lf 87970997764232) (lf 13422878792) (lf 87970997764232) (lf 87970997764232)) (lf 8389140541) (lf 1810525) (lf 2089195)) (node (node (lf 15100813471) (lf 119858847760436) (lf 15100813471) (lf 15100813471)) (lf 46734143692867) (lf 53332690051105) (lf 3211529)) (node (node (lf 128104984289445) (lf 131957099724906) (lf 128104984289445) (lf 128104984289445)) (lf 6241755211) (lf 136904835899593) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 7449747535) (lf 15906726059)) (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (lf 417827) (lf 14497136790) (lf 17114718383)) (node (node (lf 1946378261) (lf 11275477032) (lf 1946378261) (lf 1946378261)) (lf 8523358271) (lf 123709890977949) (lf 1720444884563640414)) (node (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (lf 8412670170696942895236) (lf 7181475939) (lf 3162395))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 15906250925) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 10182836931262867980292) (lf 14227767301) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 93696104730988573316399126) (lf 1843417) (lf 9445818464107210014896)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 139650795946142) (lf 9298167940976408625308) (lf 141304224751857)) (node (node (lf 6641602578041397330052) (lf 138551887888456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135164195684672269221896) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (lf 16040468655) (lf 8265082710607389065360) (lf 139104396091597)) (node (node (lf 1252030385236402182) (lf 17046741118) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 4228276251) (lf 51133398278171) (lf 8121147481)) (node (node (lf 10671579287) (lf 119858042454056) (lf 10671579287) (lf 10671579287)) (lf 1597507) (lf 15101321375) (lf 3187075)) (node (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (lf 1663051) (lf 16712016101) (lf 3473717))) (node (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (lf 91882494649641645356941328) (lf 12544182333624451366932) (lf 69826438324303)) (node (node (lf 118757994446984) (lf 14630838362) (lf 118757994446984) (lf 118757994446984)) (lf 8389107757) (lf 53332555816989) (lf 2072701)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 55530505183301) (lf 12986944728738600517712) (lf 3244301)) (node (node (lf 1044931881915957384) (lf 136355548954736) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7315529805) (lf 132506789159081) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 14027448523) (lf 68727060930667)) (node (node (lf 3422724115) (lf 1187845) (lf 3422724115) (lf 3422724115)) (lf 4094074917) (lf 53332287332425) (lf 1657386792662171696)) (node (node (lf 4093911069) (lf 1187894) (lf 4093911069) (lf 4093911069)) (lf 4228309023) (lf 139103053766861) (lf 14093884494345342271550)) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (lf 43435608825923) (lf 7181459491) (lf 3490077))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 62128917192777) (lf 110016824881924623227781164)) (node (node (lf 14295408787) (lf 15033475168) (lf 14295408787) (lf 14295408787)) (lf 4362526761) (lf 123709622493385) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421857) (lf 53332690034719) (lf 141304224686273)) (node (node (lf 8412526040113757855876) (lf 125358553464916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 114912455614661) (lf 129757741613220) (lf 3195179))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 10671546515) (lf 11275395112) (lf 10671546515) (lf 10671546515)) (lf 1414164371881738266) (lf 12765570287955625001034) (lf 17181909224)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 5570650179) (lf 17114587355) (lf 3350935)) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (lf 58829979607107) (lf 16175145161) (lf 3277113))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 50029725442067) (lf 15301927012) (lf 50029725442067) (lf 50029725442067)) (lf 68723570810909) (lf 68725718605901) (lf 208915598639164)) (node (node (lf 2617548835) (lf 12885426230) (lf 2617548835) (lf 2617548835)) (lf 97926681115943859833552900) (lf 12986944727638820388896) (lf 3162383)) (node (node (lf 7181017131) (lf 139654620758136) (lf 7181017131) (lf 7181017131)) (lf 13758980293) (lf 61030211084363) (lf 3227975))))) (node (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 15906513101) (lf 61030076801099)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 118761551593620) (lf 16175194287)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 68725987057741) (lf 16980484317)) (node (node (lf 11208532131) (lf 15301640246) (lf 11208532131) (lf 11208532131)) (lf 125908377182403) (lf 141302345474209) (lf 3326223))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 16040714443) (lf 59930565189677)) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 1549304248486494280) (lf 132507192107217)) (node (node (lf 85837127663781805736280084) (lf 14227767313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672799) (lf 139103322218701) (lf 141304359002305)) (node (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 13893181639) (lf 1603340847750594628) (lf 3424547))) (node (node (node (lf 13490266249) (lf 3506533) (lf 13490266249) (lf 13490266249)) (lf 4228243499) (lf 123709085573321) (lf 139104127639781)) (node (node (lf 14295474325) (lf 16107044869) (lf 14295474325) (lf 14295474325)) (lf 8120606761) (lf 16711885013) (lf 811059)) (node (node (lf 4228112411) (lf 17046683665) (lf 4228112411) (lf 4228112411)) (lf 141300197728417) (lf 12913153249393756454942) (lf 141303419248833)) (node (node (lf 10846892702916925472774) (lf 139652204838996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 128107132035209) (lf 16040648871) (lf 3178801))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 62125695688749) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 10805747849) (lf 12885426183) (lf 10805747849) (lf 10805747849)) (lf 4362575925) (lf 14967087323) (lf 2089213)) (node (node (lf 10625756950164884652048) (lf 105565196386356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 13624729795) (lf 1843297) (lf 3547567)) (node (node (lf 128104447402149) (lf 136354743648356) (lf 128104447402149) (lf 128104447402149)) (lf 1053955576194228418) (lf 136905372803301) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 128654404575394) (lf 1695823) (lf 13355938164705535279146)) (node (node (lf 663569) (lf 3359103) (lf 663569) (lf 663569)) (lf 450611) (lf 14966907031) (lf 16040943823)) (node (node (lf 86871888846994) (lf 17046683655) (lf 86871888846994) (lf 86871888846994)) (lf 1135011022027194524) (lf 105180088500219139439820828) (lf 1153060608667254972)) (node (node (lf 1351717) (lf 16912449590) (lf 1351717) (lf 1351717)) (lf 125908377247941) (lf 9445746397716005126304) (lf 3227925))) (node (node (node (lf 1613957) (lf 3277151) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 1712209) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 12885991488) (lf 46731190509587) (lf 46731190509587)) (lf 103366241058964) (lf 1777877) (lf 141303419347153)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 105565935485086) (lf 8265136760400524181660) (lf 141304358904033)) (node (node (lf 125905692598437) (lf 128656283091016) (lf 125905692598437) (lf 125905692598437)) (lf 1646665) (lf 1603340847750348836) (lf 3227941))) (node (node (node (lf 630801) (lf 3457387) (lf 630801) (lf 630801)) (lf 11879702699) (lf 132505178579145) (lf 139104396091621)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 4228358171) (lf 1794139) (lf 8121147447)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 9445602264933595480224) (lf 123710025195679) (lf 9482770506746634698944)) (node (node (lf 11745435815) (lf 131956025983066) (lf 11745435815) (lf 11745435815)) (lf 8560262138234951729288) (lf 130857454583974) (lf 3375413))) (node (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (lf 62126769446957) (lf 51133264076821) (lf 62129856929839)) (node (node (lf 972865490509791368) (lf 14227767303) (lf 972865490509791368) (lf 972865490509791368)) (lf 4094074925) (lf 53332555817045) (lf 2089179)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 55530236715075) (lf 53332690018385) (lf 3227913)) (node (node (lf 792726454291169416) (lf 136355146301546) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315497035) (lf 136904835899561) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 1712273) (lf 3473791) (lf 1712273) (lf 1712273)) (lf 417811) (lf 122060287819926) (lf 9372026984762365821102)) (node (node (lf 4093878299) (lf 12080021521) (lf 4093878299) (lf 4093878299)) (lf 69823350956087) (lf 121510733455565) (lf 1720444884563640382)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 6778806339) (lf 3195163))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 12684992677) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 10182981046450943836164) (lf 14228168788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362526773) (lf 16711885001) (lf 8892402629997261095088)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 1581121) (lf 1826911) (lf 141304224751841)) (node (node (lf 8412490009117514285188) (lf 139651399532616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12101460469257547055112) (lf 129757943210180) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3342703) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 8855378520966094717072) (lf 139104396091565)) (node (node (lf 10671546515) (lf 1187847) (lf 10671546515) (lf 10671546515)) (lf 4228210715) (lf 51133398212635) (lf 206716307161176)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 140202833862863) (lf 3195139)) (node (node (lf 2751782949) (lf 125359358771296) (lf 2751782949) (lf 2751782949)) (lf 58829040083011) (lf 15638241481) (lf 3359031))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 118757994430600) (lf 15033171975) (lf 118757994430600) (lf 118757994430600)) (lf 8389107741) (lf 51133398294605) (lf 68726792364093)) (node (node (lf 15101075617) (lf 136351522422836) (lf 15101075617) (lf 15101075617)) (lf 55531042054213) (lf 12986944728738600517664) (lf 3260685)) (node (node (lf 1044931881915941000) (lf 138554572243056) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7315497029) (lf 136904835670185) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3277145) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 14027448519) (lf 62129722712141)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 4094074901) (lf 66526963769429) (lf 13577312605488510795824)) (node (node (lf 6241394717) (lf 12885426193) (lf 6241394717) (lf 6241394717)) (lf 8523341879) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 88253503491431971867082756) (lf 131954281152576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1468216364241534982) (lf 1876069) (lf 3178785))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 8120705079) (lf 136904298930389) (lf 974947)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 141300197744829) (lf 69825498701903) (lf 141304224555201)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 1062977070777794724) (lf 3244331))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 10805764245) (lf 12080021511) (lf 10805764245) (lf 10805764245)) (lf 1414164371881672730) (lf 12765570287955625000986) (lf 17181909208)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6644392003) (lf 14967070879) (lf 3416479)) (node (node (lf 2751766537) (lf 138553498501216) (lf 2751766537) (lf 2751766537)) (lf 12175256455500821782594) (lf 16175145129) (lf 3359035))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 6107144219) (lf 15704342535) (lf 6107144219) (lf 6107144219)) (lf 106115557138605) (lf 68725718605853) (lf 1711436585126035516)) (node (node (lf 2885984291) (lf 13422362678) (lf 2885984291) (lf 2885984291)) (lf 112713432342723) (lf 123710025212121) (lf 3211535)) (node (node (lf 7181033515) (lf 139654889193596) (lf 7181033515) (lf 7181033515)) (lf 14832738507) (lf 61030211084331) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ee41e883a96a3187437c4a2b9456183233ec0930122131c5b3457f927219f435c45198afe14645b58a7f12811b6e33486190d71146636d851916c215fc29b84ed16d625042568b5096db1a6c447c88f112221625a8c91d128a2db43a18949128a1b845b786f916a222025b7c93d0c5a175449a4b6d923a25244908ac90ed3223c3b4888115212dae48e857f16d3024c04882bb123212bc5b3c0c901ed2d9656786fc96c72b3c38a4b618db625245afc6d112392d762bb86fd16b72a1c41b470d94f624d228cc57f00ee01cc28c85230ac91b6e2bf805d00b2154c2ae85310db62474367870d12811b6e36d893d00b201742a9855d0a6224c42bf853709da1c344a08761124a15fc25580970126024407a80f7091e11fc1e5476189461d84392c43d094615d2386c72314fd1b6e2bf86db128212bc04980910e1a03dc0648a0112391b6e02c805d0aa6157429887250afe12b436d470d80ba157402c85530a621c9404b809501261a0c35c870d06a52d661b583ca8aff017402c857f09ce14ba5abc1b103ed2d562ed86dc96a7127c36b47618ec21b5a5a8c769111e1e1a5a7c09701220ea42f084b707a12d3625b86e090eb127421e85748aff15fc2c088750dbe25023edc8770fb52d2e44c876508e121d643a8b49962e246243ac58110ea24745a3c09501260afc5258920968b02b423b4b43812a024c5254b41862a1c6243ac05d00b214d42a585328ec31d8443a4b3f84e21a7259ec37708e12cee335871496731b0436b4ae595ca16a259bcae912812cd62ca85a88fdf0c5453b47678ece1fba2d2c5a509762502599cab10dfd283e50788429663178c48a4b2f887a1a6a3afc43d0d45169624d85a50ebe21cc5944b2d92422cae15f891c96531b5c593c6cf12392c961ba85a696471cec38748418c461bea2d2c5a5122a2104590c941163f0b0448e4b1b8b2a18941bc85a69083210449c85951636169c30c86230c36251458f893c8e6b176c39a86dc963f025c04a87350bb61af258dc4b7095a24941bb89288b4b21040c78939012a02442d28b1b03ed2c762ca861b0b4d2c6e2ca85df0b4e186c49e45a58b4a24e23abc87f0ead16962d28841031e165404a809103ee17944928b13095e24a2510ca2100e12c6630d8b128ee31dc402b4b1785762472508ca1110e92c5617986fc96270ddc2d3475585e61bea3a9c7550ea52c462e98934961f169c586ca1110852c2e2d3884508e12c260fe820109be137407f810307ba0f6450e480590fa2012583c36507fa0e5a582c6fd11022c0e3b4888f14352ace2288ab290370c1c40d4b01880e100c2db4aff8d0e07442e54ad9875a2b6257ec10909d52bee204839095f300741d585c90b9a1a1c0e94af788120e5a57ac6870d75147e37386eb13fa14ec4e8451d8a3e1472579c32b0d161c82578c17701e92bbe264859095db0c0c1554aeb874e1722574c6cd0dad2b9e141834a95cb289436b4ae3839607ca570c8730dad2b7e44a8add95321b5a401c86110052b6e1d2849695b31a142e44ad78bbe1ada56aca6910e52b4e25d86de95a31be4567ca6311012b3621e849d07752b2e25d86e095931b4418b8718958f17fc16f4aa788262a9a560c02700462b023c3c31f0e311d76038875d0f0d2b1617982dc958710f42bd4815902a221441b4ac18a0611e23b1c76310060eda55fc65100c92af631f86b69577175445f47b990ee1ee255cca63107d2ade2f186e0956b0e342db4ab38ca21af2550c65515412ac65078816955f0ea42e44aad8e2a2aae53188349553097404247618ec220e236dc5db0db52a9e20a87148fa322143e84aa58a96124a551c88510812a8632b8064953f0ea424a4a9d8bc21b6a54dc3a9092d2a663b088748f2b21f43ca45f78bee1b8254bc71908361c5a3cbc87f0f2d2a56141835095270e3c0324a9185da1bf2547c65b00c92a362f186dc95171bf4544c873150f22144414a8589662a0e3a286da950312b43704a7f895a1b7a528c0270046294253ec4ad14f717543704a798a6e1c6253bc53b0e3129d62548553092529ce2af849894e30a0c1a94a6f8cd2172a40dc30500c91d963b2881a94db1cdc36f4845908a218440c4a6b8ffe29a6442881494cf1c5c532c87114c722444474a618c5a22fa52fc87510ee217252ec4f30df9296e401886110f11ece43787b294b31ce436e47df8ed21f7a52bc7390dbd293e1d48a4e94ab175436d4a53875217323fec86f0ff9294622d8474949f12ac24a4a4d8e6612c42a9859094970c0c1a94a498966291e2ed8a458e821b6a521c5dd0b9d29061bb85aa947f1cac51ec4cb0dbd28ee17f80649473116c3654a378b7616e4205865300c928d62dd85b908160e42514c42b145128ce34a842b010928c62ca861b0c1928be3668716945b1654311860a94572204424c891109128a61308084944f16543084a25908222144394a15942a002a511c7631089147628e806494431dfc50fc0570eb31d643b947538ea6002a50ec00b00ae1d4c43e87708faf22443eb4a1b8da20c7c38b4a198752124250bc37713552856038875710fe1dfa509c77f00e1284637c8a0f8ec2221a506c0c9090d28165028a02940f0b144be4a05940a281c0d88a0b92fa2826164894c940f281416082bf0362253a502c2a9140728044be82c512c9280615d82bf12cd) (ReplayFast.packedGroup 6 0x7e482801e90cf23c400f486591d2007a431c8e5003d2186486801e90ab23e400f483d9212007a418c911003d20a6480801e904b23b400f482391c2007a408c8fd003d201e46e801e8fe723d400f47ed91b2007a03dc07b003d01e603c801e807f00fc00f403d807a007a01cc039003d01f603e801e807700ec00f40578fda015a3e6c7ed0f9901c641880708eef21543bb475b90aa1d6a232c86f08c9002e437800a8f5f21bc3d7479390de1e4a3c7c86f0f1d1dbe437876e8fe321fc40347bd90fe1ef23d6c87f0f591eee43e87ba8f1721dc3c5436190ee0d823c1c8770f051fa644288648fc3221441247c5910a1f823c4c8910f111f0e4488822849b1fc412640a38fe2028a3d4c7f10fd1049e41e81268ef720f43bd47a7907a20a2113c861044d061643081848d9721b4365479d90d61b2a3c5c8670d951e2643186ca8f0b21a43654465902211921b0c7f306c109363e2824c844f1f0c11341858f5206123c1c7a70309049e3ce812681471e2c051477b8f12028a038c78500e11dde3c1807080af1dec02b47758eea015a3adc77700ad002e3ad800a9473165451c4a4b8c5a292a57cc01715f12e7e3668b9e95e71b445fa4a338e622bca21fc03f1465034e01980d284eb023413a4165811605920b3c08b02cd02de01180b684e70234139419f804a067a0d0c0250341035601980d4838f00d40e341c9806a07221cfc037073d0dee013837a808b023c21f402180420112021c021008511060478440816b008c05a4b4d8bda2d325dfc22b17c52bee04b8bbe957b174c55e402f805e2bea57bc02f15ed0e560178394809300e40244455812e115222cc09708b1115e04b8456819b00ac0664287812a0a1a142c095050928a601f8a2883a700f40e94391805e0e420dec02d037905e60498178872f00bc1cb4393805e0e4a1ccc02f073106ee01681ba836f00b40db41b9805a06e20dac02d03692ece1fe8bb2960f00bc5834c098bde1b82603c6490b71301602380f498070eb42e84c01911e1c5a5ffc17106a52ff621684210d752fee35a84230d792fde132869c909f2184427484b808e03da3e9c8770fa51dfe442884a8ee72fe433a80710efe21fc3b98bf70c5618a402b4883910621ca3bec4510b1d1916321864500c90df63be807086af0ee41dd835706f92fe628482fd0df92fde37d86f905fa0bec283805697eb0c9c5f9c5410e311de602b88310ef12fc636285a697df04e42c54bed8c3a1bea5f5c4f313712fa635a84070d752f3e5e7869a97cf2cec5678b508eaf1d5c005475984e6015c3ac87c88fef21bc3fb47f590fe1fd25f2c61b137d2f8e0c481ba97c3011c0764bdf8cd20e6c2e44bdd911e1a725edc4f30df1220e44288830df52e7e29d8b9e97b314dc38a4bd7885e0f2a5eac2e50df52f4e31686fa97a31a745e7c6fb179b2a1c42d4abf871616da32fc653157d197632e80630cbd1fee43e87fa97970a3c18f82dc9793286c38b8333862a25f2198c33300fe0cc25e3c8871072142437e811d0aed2db65b68a1a978b14b429580649787149c294806497830bb44ce4a35946a00bc2dd4bbf880e1152585c45b093a2c2a432c8650d952ef61bb89a89777069c2dc4a6b88e229ac1db4aa9807a2aa25dcc49d08b62cf25dbc4ad090928e61bb8a390b4e288c4344bb582b212623bec87d0ef92ece1b283e6968f1c9c5a3891c9763188c37c4baf84e21a8a55ec097012a19ec55e4bad8c5a0ddc5d5c6f9174f2ac4238481790ee205a525c6f9141e16a2421c87710851da639186de8a6b14bc37587691496250402c805d095a12cc29a4769923a251452589410a5e13b43b48ba712312ea639686de974f1bc449c8ba70dde25225d3c2f3160a19ac15b893d16d224823b4c769149619f44a04b698e861b7a3b4c51914962504297891d128a025c049805900ba13b429a85910e821cac3a2894912421b4418b8b690ed21c5a5b4c93d0cd62e6a400c8771001292e5258b68974b12ac50c4b6f81920aaa5b4cb6f123a146404b809300b201745b48535096a16425d1c097012a186435c86bd0cf6174c5d1893896df2dbc48e4ba38c4624d25b7cb6f127a016402e8b69057e14d43a3892094972dbc49e80950126247415f82bb1242246439e8a4a96df2dbc257852f0dd62dbc02c805d174312d429a4b6f96de2514297851909da24743678491075224945d086d709422da44944ba190e622144418b5117371bc449c4b6f923a2dbc04a809300ea01cc15f82bb124224641818b89866a0d225b7c91d16de0afc4904b6f8e4e2d1a297c519012e024c02c805d16de2e6c29785330b222e245c9c73f17252e6e5cd8b94973f1b5c532871497372e6c5b786de973b0c441a84b9b8e0a2dbc28c80970126016402e85310b222d844a0874512421b842f18915058619f448c4b99812e025430c86230d6e19ec49c4b97839a172a5cacb6112812e4e5968940972302a42494b8f8cd62db459d4b8d8dce25225c5c8970d42217e430885e97131cdc2c84b8789422e1636b8ad508e12e0e2eb8ab49703179c35e4b6f896a2dba5bfc1b10bb216ea5bec5d30d792dee18a871696f3186c59a4b778bb216da5a3cb17168e24623c0c78100e12dd650886d696e72d4454486d696e3174c2db4b6f80b20174257852e96d719a435c4aab955615da5b0cb691239)) (q (ReplayFast.packedGroup 6 0x33140828051022a080c0c882a4998b001404d82ef04052aee25688e3123614fc2a082f3051613b428385090ad215ac24280ad15761c5c44a88970fa6217c15281db0d412aee179828b0ce6284c3708abb0df6221c440888b0fa6298c41d8cc305de321255dc6350c5a2aec50f4cc18572262a3eac4ad063e1c4c4c588e30faa2c54444885f198a18b46604cc58d3610f4261897e9987008c01282a48fab0c7c454856b0a12141c48d87130a7e326c60987d51989207e04686a08fab09b431a87d510be1a7a253c7771936207c3de84a71992329a65fc08f011615e240ecc6118be1d0c65a82f3103a225444987d3150e2c542768cbf05e61bec31682b9095a330666086e08877023c21d4cbf8516131c24280ad054a066c53d89e4903b1e1c47187870e321c543a183370da632fc59d8671095a330c443888111161f4c3ef883b12360c84191846705e6326c1be87bd103a331c28484a719930144145811b02260a9417081910405331e1be881d08ce329c66284a78af215dc21e84a6998b13b42838485115202b41778a1e998712b437082f30df618b4660c5d5130d32fe3c3898a996b32d462f8c6112c21ce465ec94f056e253265dc5e1155d310e266886a8a03284c3bb85010f4a310a65cc43d0d4132de16189a2996b32d415c898e996b317c630873918970b0c15c897c85df0a2c1778c4a99670c7c4c74cb18c7e16da3c7c78f016d32be2e9864f0b7132a627a8ca8995b27bc2ca89e6995710e430f869a995303fc26f4c438876310a653c165194b1ddc3d24c0f806e00c460788ea994725f439e898a9943175c5574c9f82ca10ec2bd4c6198ba3182614c43b1851327617a86fb04320b6a60ac6731829326e191832114252a9e553841907710fd638c832106461bf437c857518b20bd41fa8a209213033c24942d5910e22043e184df09ba040c16a841712121e2a64cc3fb08a9325e48c8013002e00544114c95896e28625f5c50317d524466068c590aee0df408d8910992704d407b4c9189e614ec58a8acf0e3120b63cb81048a1f143c3ad882c900f00544034c8f802a20f2646c7c505b910de283843699170c7c4a64c89815a0a92643ca0f0df5321650f8c811425320e18f898c9897065c1524431886215ea1ebc32106460a2c179853f0e261e04509800b143e312c1eb86290b36182a640c53f18b22a9c2838be30af531fe301820298fb02b45db4c7b8776248a63cc38d090131de1c3848098eb0a2c44388810fa61e2c3ef82dd05b6060c304820300a2065c08280b1054931ce05982a498e3117c058847298b314fc62c4c5f98be23f4569897698df25cc335897498db17745574c6b87521742634c5990b2e1d5a419c2c31331151e3ae88330a8d319e4ed866b13b1117622e845f0ead31961d58a348317062c1054c63934a0c4c4c84c5f95a6317c630c8fd12bd317e5698c5d85720b1c4c64a9f89722a7a62dc35b0fd13166553857498af0ddc2d74c5593ca19ac4f14c53933a19ac4cf4c51833616a2627c45d0b361e2a626c017002600f21f7c60d07de1842625c7970f7a080c170809b0209312631f8c478ba616e2622c3ab0ba1310e0b285789883066c2d74c3f8586265261ec3a90bba30ee33d85c8987319ac50d45018a0a140450f446d8d8a11b42d54c3786b60dea54ec4b71539295625d8a54986b117422f8752986717544cd4c3191fa25da617c46300152e3e30d843d171d30b621e866b0d3530ae2cd84610fd130a60b2857c984f12bc2404437886e15d2612c18f0b712c065808454984727b421e89ae984320542384c1f907615d260ec4ef08e5306e4498714983309c43af4c17883e115260ac2690d41304e1918321144130460818a1c981f10f41dc4c0d811e022c2bd492d925a005c00980150fe5302e14587e890931f0c4248b090c192fd63c387e911252f8e0b2875b0f492efe280837908e124262cb890892231e7c0b2490d88b613bc2ba8577154e1ddc3d281650226046c26f8473102e209a484c599142924163f883e09203240416482c5129524064a782c712cd23f647e82c1058e259247ec94b0576253228fc51f13b923e64ee84f313a123d62b08563002d23c6210842907a110ee21d8435144123b6544884091d3032c18082aa91cb2624311898691c3255c251895091bb1b5c36686cf132123664f084f313a9234612d825f031923260e885d0918b00fc01d84949183276427989cc917b0c5418f897c86671c643c38332916722cc45dc9f30c4627aa45bc78713162cec4c448b393e627ac451c5950b4d227e44f89ed0c4627923c3c6d10f0d00b6016802b055901260488048913f187431689e2910b21fc442862d13ae13cc4e54891890e04e4240488590fe1bec179896f09e625b2437c01910dd21fe58a86f90c5a25c243ec061021d21de01f803d0ba121a60c4886890df030c436c2ad055608dc0db44c3898621ae2f086e08bdb17b43704869845606d200fc8c9003d219e45b886690cb22bc43248639156218a430c8d110c1215645e8854907b233441e483191aa20c2414c8c51051209645988249047229c411481191822042403c8a3100d1fce45d87f28fdb227c3f64039805200e2042c02d177d012601480488043022401040438112010a010c0310041010e0188042802f005c0424015802a0212009c0130109) (ReplayFast.packedGroup 6 0x5c01d4c8b8cf6172a644c5dd0d6532061b5848098ff0e3c5b84c7b811e022463d4c758a861c52136c36b04d931ce2288592957705dc07b419788b6137a0c1c5230a22274a08ac469157631744ae8c8b022a23f4259895e822b236c450891305e60a2c08a88fd12be060c38c87970e2e2a5c335895b18e6221c44087d30fbe0b6c16e81490eee01c4509879b0f8231f4152856f0162041422d878b18d229ec4ac418385e6224c5438b150df613e430e819712a9045646d88a112260bcc145856711fa257c0c18c7511261e5c38b8a970cd6256c639888711021f4c3ef82db05ba05243bb80710f221f0463e82a50136045405b4c7d82fe08541014c7391b622844898c730de225520c1c9531142244c179828b0e32225444987d3150e1f1458a86fb0f4a0b6c16e84ed023218cc316850f0ef213543d8878b0306068463e82a4830306040d04c5d88d2317416182b9122225f263ac2f305162a1c3e28b150df61e9463982dd0c6604642874c3398661b82639c5450a860bcc1458b150f4a134427e84ff05ba287c3d48a1311361e5a630c62d0d35317e27e84ff182530fe44087c309b930de3d4888c957711a46308abb171625823b2c7650f3930a61df836307252aee6308469157632dc5c5c4b314d92de62c685930842115a55dcc61122211a2553c19b16f12a3e3a286de92231d1451e490d82ee1632482cb1d110b2ae459d481f94461e1240ec85f0d35203e047881e8f2f0c84303c6730e2d17b632c8a8e8a3317b404980970a32164a2f6c093012e16422b7c28b05e231ca280c4b1143111a662f8415129611a428087430add140623485ed082a25ec48b88df114a25bc4a589750f2e14dc29d85410a7e25b464a8969087a1404303837d0fea220453187170cd61bc44b946078ce609a430347f58f4a1ee43b885070c661be23dcc5090f670bdc37e47978bda10544ba846912f625bc3cb843d0f661c6444b885f0f721a6c31689710fab12ec53d47b992ea1c644498a870cd625cc25d86e10baa1bc444247b3882a14044bd47a585ea1e8631a86fa8f2f25a4280871911262a1c261896b0a062d3443f45ed882a317c4bc84690e7217b2303cb8b0e2d17b64a5856f92ce0af44b24501863e2592253c36507fa0e4a234cc31082b00841ebc96306bf0ae44c8435b96b615e2177c76f0ee90b5622d847084db02b424441fb895612020b3c4af0909014665281668043008402889568323060c63f405185722612010cc6118be32d4010805112a6140c58a888114c6322c648871704da07ec4aa4051804232d46308c5f00a20644136c95d0e8632f20c8cc9112aa064438b81fb8cd6065e378895a8323228448982f30516225444987d3150e1f1458a8bf90df60b7416d8c9d09da141c30e862d0eea1d6c3bc87af0f361f040c88105000a026c0d082a4832301bc1018bb702fe3222028cc8b004332d41798c610516317c3ea8021192201443a18c3f0a062c5444388810fb61f7c53182dd0e322a5c38b8149032e064402ac91f057a246a028cc9105e60a2c02885410a7e01542818b15110e22043ed8a630e2e065c0c881c98572246a0cbc033006a0ad44714191851622043ef82db04920b7444387d3198601c43bb8a130f821e6c63a845f08ba04140c88c7280ab0ae44c0405185e61c644498a87162a1bec2818beb1382187437889be804322f418f87430042077c4c0891b11c60c7c29d898b05160bcc58a88870fa6330c44087df1112217c40b87130a7e0c841918c9b0f021e5c02880b10166041417080550c6a09b40fd869f08ba002c2b7878b06b611c202ac28b162a22043ef82f3064602cc29f8c9b0f2e14ec058810505c20c843bb87a5110e1f4c661888b10762224427831507ae30a40c184690f15014666182a503b606440cd845d08e6126c2b7849d0d4217b2010c2f3103a22044458a6310761c543348cbf004213cc02888ef120621d4029ccbb11d501464408a630e2a0a2c44387d31986222c41d87c30fbe0c5419083230da60144486845b0936127465482d50f1613742808c9f06be181c02a89051935014638a87d3062a0c8419189c1167619c42534021863e238c40e888b107632fc4408a630e2a1f7c44387d30f720c54190831f06460bcc145805300a201540cb82ef082a244466080b1093a1e8464d875d0f02329c3cb880f0ede1ecc2bc810500421104170826d03f607240f047a18ce2262a20ac31f03bf140c4c04053903a222c41d8cbf1102298c38a828b05e6221c3e98cc31002205c55d8cc1082a014c05982a503be06440cd87a10fea326c62c849b193d1fd640b87f508ba1e2c61b84768f431274553847308ba326a20ac71505160bcc3e98cc3062a0c841918cc51902126c280819b054a02c4234878b18d21e8464d8165082a15e2640cc81194e15da280cc9f0a0217b2662c49d086e3212660c31f13012aee2848aba997f249c2818cbe993f19c42f6c9e50bda26c255dc5070a06304c33889c0903b0c54190832305e62c545fc86fb0a0e140c45a892711de270431a862d18261d6c4de86710f4a1c5444c883b193e126c53d47d5996a1bd46308c5f0faa1d3c2ed8a808fab318465a8c5f103a1d0c3ea8cc1057214fc2a0853b066e0bcc145891b11c62aec58a888711021f4c3ef8a6305ba0b6c38b86730cd601c43bb87c10f36))) (q (q (ReplayFast.packedGroup 6 0x353e5cc867d12512fc60ed875e973314644988d4f128a2e6428186f9110e210c40b8b4f0a3224c424e837717e211c26a7cb9512421ce403a80730e220254049833506a135365b287169a97140c37c44318a7e10c25ccc62d127a176c5cc4d498c46165442085a905ca063c1544b95923a2e546a0c2bd122934e63188770980319ac6008b3e9a6f13cc5688d309a6707dc0fa8187037534c629d8ac8972b247467a8b5f857e2502595c6730d4114be2568ab68a3314644a08b2b16bd14665af852f0a3224a45db891d00ea01cc03b80c917270adc64b4b11812e025430c862316221ada5afcd370a3224a4490874517292d6627f84fd143d14be28c89290a2214ba28cc519012e024c03a807300ee116c29a892d096a34c228cc4b516b22d7c4908d4112922e4c4a28093012201d403980770a321d144a085351a6624b427c8d3908e602b407b4d398d9a29a45704b5996be24845c989451a82252404b809300ea01cc03b849b0a321d144a086cd0a6a12842c58d33124a14dc49684f908b62d64409881714c6221c38a8d390cd2328449a4b59812e024c04880f701ea02b42478b5908ed351e28686fc9a8b142c1b9847096bf2d7c595894096bf35044a483151a8225245af8093099635044a48535012e162c29b871911262a1c6a240598126024402c80f701ea033605280cc9a8b024c29a80970996162c5c9894500ea01cc03b854b125a350e27c8a9084df176448a426b84d609ba6a0c4b5012e024c29a85530b1534fe3398325145d34f63168b749a770dac2db4b4f969e249269ccb93128a14d4049807500e601dc2588cd51a6624f4496862d1a4d106e17686fa8827104c20d869a972734dc39b8b929a6f12d428c4d358ce6284a699c097012634c62a5858a9a5f0ddc696c6d7144a16aa59cc81715322ce42394d2b8c4616a2694c62d127924163668904961f18b45874bab8c3a2eaa693c4f90df115fe21e83770d3633142d3424d812e025430c86230afd0716192867304d207141264d2581921212691c2830d69215e15682a9026e215a690c2ad055216e42dd81370816215e11d80648ebb1d7442b42438486181a68fc6f90dfa18cc17b87709a3b1e9c44c4d1b84c20cd404086969a3312b42404d17881a04ec0324c2f88c230ba094c4eb029e04a40874d15814a1212689c453097a1622688c5df1a1f073c2e54b258c6e2c92685c91d002a004c00b88629a0b1cf414186bc9a03144466948a78942229a66ac4530e8e164a667c027004a16ba64ac05710a618ea51dc3c5005d09be1378a20801b003451d430b801a0c2a626c00d192917b600685ec97af00346674a93801a2a4a5e2c00d189901ee006807a80f3003403c403b801a00ea03ec00d00f900f6006803c918b0034462403f801a00fa5e1c00d1789197e006865e954300345e14645801a191251bc00d1541206e006881a90ef003451b4065801a0192433c2e5054921562058392903b207443c483d825a043a3f6c6690ba100e601c87270e7e1fb2412c00d10ed08ae115820a8fe7003468247ed801a01e401d803f00fa1bac68040399a1e342c181803917ad14760d882b080730034276803f00f600e43f682a9055608c409c8287178614745e2806503da06c442a87f310ce2bdc202881108b60f3436e882510c620f41bb849d0d9e2e125ebc00d1a1e342c181807b0e1e1ba466a86e7050e0aa441881ed0dba06c441e8bd71021343e0068d0d00f201ec6844131860604c2686c3030695342e00687ed0dd61cf41818079007600fc03d807d1a160a0c1408d0d0dce1c3c5e18d009a1b193c0db82a89a171cf41818d09069504c609882aa9a131b9c19a4bd7803e20a433586cd0c3216545eb88290cd628bc18f886297af003401f8039112a225c4218a9910be169c36b869b06d60ec424d8bd68d1b1a342e84d07818a0aaa682c66910ed340e21e8b6c9a03159424c4a1d8332064c50e447595aa11d267fc5f30dc51a9e353858e99fb05bc1a84cfb88961aca5ebcbd7104933e639c8ad299ef050c0a2871899e305bc2c548a786ee2c4c3628474801b00344534ceb89f21bf265cc45b09f211ca55dc271197123562818b14919b177c2e542ef85de010a457c7af034122ae3358716801b003445782b71155208e38c8a970a8d1e860cd8a4a882b19ac518402d8cea0df2015c2fb0f41004639e8ae6801b22ac0068011114d00a628586f8802300ac01482bb119a003e2658aba801b33c446a88ab0da20044007800d005a208c20a8ceb119a33d625d8ab699e322ac678800f001a00443968ceb107933ce54386f899e333ac56988cc99df128c5b94ced86060aba675c2bb114f00b44534bf386462fca674cb0310e1339e25c849299cb073c13b826299c712d42494ce190e2298c5bd45a1950e1be453487e90b4211c266fc17706a133762e485cd0d0e074a66dc5970b321d4a66cc0f701e605e60a8817899af1e244404cd586121c3c11c82a899a712a42424cd1833a2cd2667c64b0c920192666c06100be1992185c30906160192665c1b10b7133262ca866b0b4e331e59f8cc59546216a40fc81f0b4d330e49880150026215265fc599051a1e2a65ec2fb0c721bea65dc599051a1fa265bc72d15a532d61b78a1c95271214243813b152528ee4748a3a994b17c402383ce993f0e240fd4c95802a) (ReplayFast.packedGroup 6 0x7da490c04703e9247612f805b80b2016a48ccbeb0df122760ea889c922b186c66441158e220452010c2990041235e3138cd0913b1c4462e47278c5a2f42386c0251439045614c811480431c44010467d894234ba2f7c08b194d1466366871484df194463f42578b2a2c62115c6871a21064610c81908317095c0c54189831208aa126c059002a004c00b8864812b2bac03b409180b21a4c21f80730b9901de02c8013002e00544124075817a02aa039c0591551016e00a8bc480b3016402d894080b301dc03a8073162e0164137891480b30164492824d126a025404881b10be207da137c05b1641025e05682aa80b72d3c02cc91d00b2248403a807300ee2e4c02c892100b625042f78d40810f02b423c405d8bd6332a02dcb2d00b3016c02e83af00b20e4433e808680b31464498824d126a016c1c38929093a025c4a4808706d601d4039807704de1d0c39c893d128a10f402c85030c3a24e4378892d08b6308440e426f849a24d452a8086812f093449a8087012e025439686e70dda251449c80590c3218745c0893c810f021c137894500b21c9c386893c8e4f09bc4a280591656021a137c087168e2502043c94904de2464393893d010e1cf45a1408792921c9c49e89410d9a146449884a311ae021c44e894500b21b5c4398871150e298c55e89390c5218ac56e8a2f0e2a14fc3dc8c1295bb01643348b10957b2524393893d049a2af449a481d8a7613cc2ba472792821b3428c8931094601d40398077087a2ba44388a9914c61c9c4a28ae100b109be28c89311282128c1378945168e252440e8b29127a2b745744b29928a093449a8097012a1cf45be4add90e2298c4a28b4715b9207628c8931094618645af8b57127a24e421e8ae90cd62072137c05904de2ca449e8b2b8e622e8a594c0590e1b1874376893884df1464498894100b2128c46b8087113a252436686d710e621e44388a99150e217c5318bf904de24f421e86330c6a2cc45a487710a820df41218b2a84df14644a089490d9a0a6401085191262128c4a486cd0dae21c453180590c32093449a8097012a17ac35b86690e19016e137824d126a016c02e85b70c322d7c5ab893d1272198c5ba8941165221e442f8b6096eb09bc5654b618a3224c46168b8c96af093449a86190c8e2d5a137c24d126a09bc2e9893c96bf093449a86190c9e2d5a137c24d126a09bc2ea894084df09bc54c8b2896af01644a24b298a3224c42518b2895c318743198635127235445a4426f84de225428c8931094610f403a807300ee2b844a2861d0c6618d449c86ed0de22524496853b16931464498889516621b3441c88d7010e22745e3857b0e2a287c67b8d3496631b3429f86710e292b863738add92921b34393c6e90dce252428c893100ea01cc03b8939167614ec375892c84df217428c8931087a016434d86a3128a09bc37489390cd62d1c4a4426f849a24d4490827104dd024e25c83d280b3024c0488b3112821c9c56e89290a3224c41268935166225045a68925093a140c37a807500e6016c03b805d015a01645a48887102e32e423c892d06d61bc42dd85bd0bce198a02cc0ad15ba24a428c8931049a24d4598894100b22b845a68925093a0254049807500e601dc15383530e5a1d0c5a48949127a221c444843d102e217c34d8cb90cd62e6c4964b4995ba24a428c8d4b12612b865ca892080b301dc03a8073192e01645704b3195ba24a428c8931093e140c48e86cf16e9016656e84bb00b117be12689350bde02540488b56964f03241564add95ba093449a85d916c22a044a04b1f83620aa256ec67d12822c7c48a470d9436247233ec4ad049a1c322d2c6d108d114d63968a7e849b01d403980770b4a252429a8b270e5a2484126867d192e2d2429a8add156d093629a8add0dc22cc429a85a512922c9c39189450a3224c44948503049a2d7c679885a96bf14d42d28949164e1cb44908729127a09c456e86e1049a1464498875f0bc224925a4c2c312292c9e5698534849b16944a48b27049a2e22593c5350b4a252439187291a52251256ec4bb0a691c9e25d80f68a6b24742d2894915ba14d43938b5f124114d603b807500e614d45708c968a6b2d244a2862d128214d459386d710e62a1c6a74b99815a0ac25a4c93d128216944a48add0e622cb256ec941012a024c5cc8945049a2d2429a8b2d06a60b9437d891d110e1b3c56e45358a3224c424d849f0a6a34944944d4f8a3224c437d86f905ca140c5b7892899031314064884a973316945c64b17962e325a126c5a5129218b4126893c8ebb0ddc2818b0e82fb16640be85a88cf31d7433c4b898dce251259bc5950c362b922d2c07700ea01cc2d28c9717322b8658b89408b4b2e644a086cd166e24a46a98ae100e601d403b8d4f128a14644988b8909e624b43788d4f128a24e43118595166e24a45c484ed15462e644a08d530d9a2b942d385a519012e265438d4f128a1bf41728b95171224826a9c0930122126c5b34b379732250436685191262127c56f85191a9e251449885031732250424f8b991282146449886cd11ae021c03a8073113a01dc59b887310f62a1c41d8bb10f7224e41fa8d518a761bc44964b3797322cda6a7cb9512420c0c5c4c711012a024c03a807317112e665cc89291a9e01dc03a8073192e247429782b91229)) (q (ReplayFast.packedGroup 6 0x1b3c4c8841713161b9c4c787250c3a3562392c6cf0d9a264437789831b0626146c086e7131e105c4c58725047e238c48d8bdb1112220442f87c306521fac6ac4329829a104c19447eb8d9e1b344c886ef1306360c4c28d810dce263c2798725047e238c48d86c109ba137c1ed8147065301c43f583289b071b3c4a68cb50d9a264434a85530e421ccc164897c8e4b32d436686cf13221a546c0897d0e4a2ce62a987330e411c96367841713161b344c88d8112fa1b9c4c786950dde260c11f88e3130a13cc59c8ca112fe012421e84a311fa360c4c086ed131218745a888871112222c40b885f107632e434d87250afa19b40a2811b0bdd360e25780c9194e03dc242838f02e214c259cc6cf0d9a2644373898f09e6105c4c5894d0d7e261c3168b0f17b60dac44388430b5231440cc819312ca335c36789870d7e105c4c586cd13221b9c4c7862d17b6221c42185a9031e22043ef84f3161e238c48d88a90d86127c1bc8371167202b415882e518220b726c0c6cf1411354e4be82c51aa625926aec5d90b95304607f8c10996b1b3c20b898b0d9a2644195897d04ba0c4434a88e3123622a436186bf0b9617441d4897f0dce1bb44c786ef13120bb44c18bed110e220442187df05b60b740fe820101fe040c164894d0bb2261c58e8b251969356637689889aa70dac1bb8cd79302329e0648ca68dab0ea46a944178d9e1b344c886d512fa1a0c20b8d6314660cb46858d5d075a2b642e884910bbe074c0c380e319ad105e36786cd13221a0c636897f0daa25f439885370aa6158c2b0855d130a342c4c184a3047e09ec37684170ba62c0457a44178d9e262436689910dce263c27988e3123622a436086bf130e23945d8888111161f0c424883b09ba32a426f84170aee04042f74ba784ba074a59ec6c116791b5636686cf13221a0c164894d0bbe172c36782c9129a07340e785df058a259436a8d81130e1b344c886830d8231b42e4897f1abe35dc2b180db01761b9c24980ab131e0bb425784b5021a260449a8d5906ee2e9a6c0c6cf0ba60b14164896510ae2532628c6bf18a10f962eb83e4998f2a9c30d8cc69aff0bcc3aa8d7d986e0b726bdc2f317d935e613b81ee919b1a0c4664d77875600fa6bacc45007535ce2ec85cc9ae3154422b4d6f84a61ae26b6cbc30e1d20c60098017106135ae348868f127135a634286871271359e35d86b3046a0a126b2c7af0ee9358e34187310e4135861388bd09abf0eac1d68013007d357624c83ad00ed356e032838f0901356649a86fc9aaf2a1c5ed4d5584620a1a6a9c5e50b9d35462608b950909353e0d582ac9a831a4c34a893891eb23d424c4d3589522612697c2790d6d34ae0bb80f0955b2ab42bc402d8cee00b2682c5df1a090dfe36686d716a6126c25089d7135a0dfc578c9590582261a1bfc6cd06fe20464cd83cb857e261a1bfc04715e205dc06d884b018a0dfc13b827d127201941d28551088e0f2c204858a86ff011c57880d902ee212c062837f130e033c0f781bf16550dfe0d681a500ca204422683a106fe0f2a694c4f909c5348618082ff00c9345e25684909a2308b41064c5f820631a25acc1a505510b4644a88930efe1e2c168860c8a331b344398871150e298c3cb8b5918be19c42a1851898bf0c8c3d28c5f06fa347a5acc87114c61e5c4398a870f4a1c6454b854506fa284c5ac8d1e99ff082400a40958bae0252679c3d9144128ae2ca88410c4628aa66bc2ad11f9016602c8d1699a30164690430b80b20c2a2f6c0590bd92f5e02c8bd695270164549401580b20052009c0590025005e02c801691eb016447a4bc380b22f0a32fc0590cbd2a8602c8aa08c8b01643224a3780b228da40dc059103510fe02c843e90ef016443b4a2980b228a2032c05900c9332602c851b0a2e0192653c4af090d32660998b6e990301642648c810192121c0b982ad090a10240d68064801b03240064c8f8dce1bac4ea4c7f8b2a34aa63cc2370375317602c8017191d215e02c81b1199616ec2058856989b128436b4c218b1a16442028456801b01645b782ad001a2fae11b813b06192f1611d823905611a9e2818bb08d4b1a94353480780b2005c4034ba3979a1a6a5cdc25f03a512f62428489097a0e4a5cac0590a42149403243e580b20e3463c85b70b762244206823900c90d9e3a18cfe81f710941b383e48147287c3ab80af01f6028a529c5e514a524f60aa893c8d5f1634357858a972718744b94b8d8ba6172a5c4c4a106ee0eca5c0c043076d2df62f288f0924317d44904b758e8e348a5b1c1770b212d863dd877096bf17d435e4b57865a0cac64b4b4f85020d4a5a4c15d0b1d2d1e02c86b50d660a042288aa110361c3a5a1c41d19312cb64498a1a96570c7c14782b49653035c03c4b218df21b445b14b198d7e2c3a58bcb7b159e106a588c8871086169a0f9c1cd03e52bae18f8ae18fd215c6449871c824f140c5d88889109e28c451688810f86217c44388431116188c2ca8b0f163616a434d869d06e205fc10a8435048210ec50987f108ba1d5c1ef8103015e32a417b8571024d2b762148072957b106c554cacf1681287614789649293335c37c4945856e2506161894c865f0564197493d8152043a49cc0590026313249acbeb137613e44e4493181b6124a494c3cf07a2100c1cb4925808e) (ReplayFast.packedGroup 6 0x12bc6cf833506d6039c1c0807b1a2a293a073cd910e920cd4129825d062217e40958dab0e3222544498843150e34946d98db7031e0b940f7835301ce1212095c9e1136e27f409584a31b9f289446e4d138b5e26b44f189d7185a2792680cdcf09d51b6636c854b09d20cc436c87471b3e344c25384eb014e340236cc3310dde13a46cf848d066a020c13082531b9a374c23e86d89ba7367c19a825d04c2121405385d106c600fc24780749ba3357c49c849486631bbc1984dcf814e12126cfc0811b3d3736274808300fe2ecc27580a702cd372e15582ad05ca063c6e446cd8d9a27ea6e4c89f1b6e221c4218a990b5e23744f34dc58d86038c6bf89768db3126c1b58dc50d721b6419f8a078556177c5038dc79b5611a26c3cd850516361c44f8d7e9b8b0f0c20184549a5b06e411e4a0793d627cc2ca8d2c940328044c682b7134128065008a069b7f26546dcc2bf130113a66cb8db902ae21f41e284e9092136e66dc8b0709d612346df4dc38ab6005a6e0c9eb138e27cc4db89ff13f227842ca875c9b7f05742ad8017002636f61ca83c511892c7639e86b8825727ac4f98b1d13f1029e053812a9b770a2c6bf40a9815204ac07b4db984ba09846cb85d09b6f227c37d4db581c627145a989de9b5b26bc25089be916722cc4ff487d872a0e6400d887c9b470184031830c9b2f0efc1b18394891b365c6cf801504b201cc24685b30319367e0ae815709d61bc45d9448d8de2098424683bf119112366cb8bb30dde098403f8da3003a00641b5839300c2018c2018d9f021e13ac29b88c90a9612342428dad0bc603240de4da9913e36a44f44d038cd6340a6d6c6eb031e0c446d685f9034a36c46d58719112a224c4218a871b6627ec4f489f1120a27da6d9c89f0b5e1bec17989709b6327f46d7c991057625ea6d6c25304c2177c35c81bd0e9a0cfc5b74dab81c61b444c64da993e2186c4fb4da7934a0afc4c84da39b2e368c2eb8d971b460efc5838da1002a09844644da58e8e1ae26b9cd73138d368e00e8395072216cc1fe8d9f9b3e36860ae815709d5367e00a807304b206326cec08101060cd2095c12b021d366e4f48d9b13ed2b161458ac49b372c744f8447588ea1b5a6ccc3c5077e12426c9cd931379365e04180810dde0cd26cac5dd072934b64bd89fd12c627ac071819b1a5936364fa89ef138636344ee4adf95be1c626c9c50313ad36464fb89ff13f627c448289e89b1f26f44e389bf138224144e14bab975627ba6c6c5031755362e2818cee9b1317140c64d879b0e27ea6c2cd8512ed361e16289a29b0b28044b24d8388060e421f9c3f30a1d2cae3688b2a8d9b1bbc4ff86f113e227dc33589b5099e360c44a8a9915d2126c25184a10926277c4e281831a02037c3664d838dde27fc50d898e9b030184031830e981303dc6048048956b1d1c5b145e98bd22ad26b9c49f0a96278218dc31b063a284a6acc5550aa220c600a883098e71d1c6394d53880610242c94d4181c618b45724d358506177c0fa46cf857627f2071c6cf01c52fde35c86b3049e08a42f5828495df01946908d068dab06940f946cd8b16120420bc40308ad0ca62048d2082c7114c57740e391c6246c36186d5082e1b344c5899117ee038c4c08ba512fe350409f8d53131e34d42518163087a0cdc19686ed13121874377898317b613cc44488811116217c3ef883b0ebe1a6c2ba857d04ca0914336832902c20d2417282dd01fe17ba69ac6d50d9a26445fb80e3130234d41774d418d9a264436a8bf701c6260468583ad095e12425fbc5610ac6342a071c6d501c60eb468586cd13222fdc1968d5897ef350407183a912fe128420b898b0daa0eb4685839b0d9a26446a9898f1ab21bb437789891306187427c86f9110e222440b880110be32e40568d730e6605bc39083510cd22fda6b9c97f130a10f40b580ed00820ee26accd4102c6338c4c24d538d9a353e37389909a831b5407183ad01b6342a071c491082e262c36689910dce263c35f80e3130e12d425c89850eba25fa071c0e30931294e0e68d7291eb17242e885d903a5038e36689910daa036c0718d410b9217442ec81d31a9e23f2392c4b50921058e367816312fe1c942f28aaf0d9e058c4bf83a90daa1b344c886931a16158c6a9872514a6073443180db11e9354e06e84988e4b1b3c505432f8bb2069c51a41638d9e058c4c38417075e1b543668991065e0eb41d58d0b0ac60bbc4be82c5059225944a684af0362176451a432f8ace1b4c1978d0b0ac6036c24c432f8d261584392832f0931058e367897d082e262c36689910d7e0b141648d5312ca058c276875113021d7465ac6e7131d058e367894d0946105c4c586bf161e263c0b18b3d167226020b1c4a30d9e105c4c5843d123622a435f881914d2288c40188370b4e0eec2be862f0c62058a59cc4af194e0324242840917860c2c3f5c1ad05610bbe2488493075a036c49c416382c60bba3a8c4af1a491c9639086e70ea11b56367841713161fac4be86cd13221a5439281cf0daa25fc6ae89870d7e1b9c4c7862d0836221c4218d530b4d1fae65a86cd0d9e264434a87eb167226123f5c725039e1b3436789910d2a17441cd8417131635744c386e7131e18b413b86d512fe1bbc4c186bf09e62f6c21e84a31496221c0c78801077201040f747258d9a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bde18a89928e971304692410d821a1bc437780190e96176457b4afd9b4e27f257bc75117211d2e2eb85b30bb237643a58d7f014f11a40538537116e2254449889715322a1c42f8af713de26cc6c589fa95ef36d436b88e11b5a0aa416082e517da262a053cdd309d6029c156474b9ba6152c27580a7055a2e4223ec61d0d390d3e08a8974845304544b9420d972625d2086c0190ba600642ec810c829f056c1a7410d8de202045d9807500321bbc106838f0b6608a42af84eb15fa04340aa806500f212646fd85c50e92053c116818c8453006437786f1041a0e340408bb3071e115c3a582291bb2157c2758afd021a055403280790932124c2e2847d072e11a21a7c15509d508360408bb30b66175c1c8807f00c608342af84eb021a055403c8d89093108a62a78af709d5053e2758afd021a053c0328079069e08a40c645838b060d3a431c2c110c52bde0a7858e927b33fc0c6490584660c3a464c2db028e041210fc6a1043e1a6a462c2e105ba091c101424d849a0afc685486f9aca067a436c47502462e12366c28f1319123603b88c910490296052803a80331bac00c43c5930e26244c6890513150f0e50d898684bb262c15d897484b7043403c41298c5a1d5200cc6f10031043e5078754803304a403a825b003210242f283928033097400c85e5021d0efe0d682a8821f0e4c20184a9094e0efa00cc5e504ba1bbc1b583931166006429b83c3093611f46c88dd91c02372c08786d687871d242af855b1bae34946c081ed04ee0d2a0f6ca011b09043e4398d95091900661c9806106d61bbc45984a70e920974275893d0926126c23e8061127a03e403184990b8a17041d686cd1b9636040f6810f00320434009820f04c609dc45e8d86821f043c6bb807f041a06320f6c18f03da37241a58dde84bb17941ca425b825237ac12d8df704b90efe2a58d0084bb17e42a583c3078a21bc2c581770e95096e12e825b0bf20f1457b84e71a490e5e0d4818d045a0aba12dc39700c6231412d81bd0bf20efc1e28d99092a157c2ad8dd711a20dfe06c803a84b723142e186690bf20efc1e28af7085a1a5c12d849506fe0064052886c86ff0dac29b8d8f1b5236f40c6818f1bb22c1c7008715112a210c3ed8a990b5e0dfa583c9fd1ae6373a462c8c504ba152c57bcd990bf123162fc83bf078a381c57b801911892bde1df8b0715ee20944648e09014e3812703c5f9077e0e5c0308b0715ee21b400c8e071c13157c6cc4e07904a043c4648e05802a156c2754deb825237ac2fc4e0385e60b82462c495014a2312094c6f1025137f605382ae943b0a2c50e41298dd604a42a58dfc9b4b1a1c13d8da49c03279c4f789fb131a188c3c38ab9114536565518d949bfb1bbc09485dd0bbe0e542738df59bb21d442344dc39966365618f8dfe916726dc4fe88b313c2038c51184a31be9281e4f589f313fe22cc5078bb0825304a42048a3b1b8504a650386ef02521d1c6fe886f878a0f0c2c441298bba3654253839309d6018449e85df094e3764024849308fa11a4437812901d937fe6ff89869b9f27f46e788b29bff262447288a2940f281c2ee8df71bfb129c1c9839509d6018449e8dfa9a0313ac2c5814f1a0137ee2548aa49bf30c544cd4a0786d61bbc6cc84a707260e5403084091b4613ac49e849308fa126c5034df78a222bda6f5c3c5077e37aa6fac8790dad37ce12c8253047937c64c382bb12e137be4f989b713c227e44fe8cef13fd37b64f989f913fa2dcc4ff4deb8aba12426f4c159127137964c4861d131501d63788074947711ec51d4de38bb209766ec846880eb01d4273825d06c6378c3778de49bcf25d45a889729bcb12640ac8d1b1b3a01cc2e84de1827204ec157425d84ba01d46f086ef0baa144423f85b30bb2376415684689bc7174c12e4de184ba01d42eb802e96c71ccc5b14ddf85e60bb44b34ddb9522266a6cfcd9f08120e6423d849084bb376c0ae807504ba11ec2048c290ab601cc24a893904c2377661485d09adf09846b74ddb80ea097423d84091b8730a42484d9793ce27ec58789f484bb01d457b8d971bb605746e1825d04c217426edc0750812365c1cc8d9f878a124203ac6f100e935ee01d849680eb1bac03a433193de27ec4fa8d7b12ed01d603a85d506612e466ec88fd1b8912364398871150e298c38c8d9f13fd0cc63778075091a2e441988dda9aff35fc4ff4ddb9bb217642a584688663123403a86ef06620cd412e82610b6617446bb80bb0559362e4fa89dd0c3a30b26bfc9f3138e27f44db89f91b1627825c8cdd906620cd40418bb304ba09842d9831109d6029c15680f90ba617642e88d7f1aee126c5c84dd981c636ac4fe4dd78d2e01da6bfcd7f1bab27fc6c6c11512f135fe6bf8d8d0dae21cc3e28ac518df31bc4bd4dd387fa0d941c84d7f93de27d44bb828b0c3a35fa6e6c93d09d536ce4ff89fb12c225e4071889c9b1b36346d986d71b8b27f408a89769b6721cc4388a8714c61c5c6cfc9f313f235ec4bd4d8d81c637144f7861d13e9345669082ae976f25dc14582dc8db3038c23444e993e618744fc433181022ecc6d041ef85160b9c16e40e78d82038c6c689fa80eb1bac2748d9f091a1bbc19886d9066a37342a58d9f01ce0cd412e8d1b176e029c2e8848f00ea35da095c6bf0da2169c4c340e78a6e) (ReplayFast.packedGroup 6 0x9541424e1f8c4625ca6cbc6fd0df6365c3118d929c3b275c4ed89ab04ae276270dc2b7057a252a70cc9871312186c4c54e17835e16fa70ac1af0b710e6620583989c27018402f86629c23017c0d9887684d710f413586a08bef13342fb4bf5851e2fd2707c5f110ad38363a3827b0c7e1a0435a4e0b8d762bee57d86b49c132b3c3c34459880e1162694c27d035e249268fc4c902da1632683c38b00c91416059850508e51dce33b877285a318741684c0d8f4a347a600c61b180130261808d0694ef038c53b4bab88b634a21facc0d07e9028e22e80a2872b038c1ca415581c62eaa054c155015121b6071886c88eb038c23a4b4d969a3022572c0e315c9227614c889c970f038c5c34b8581c62e12197c01d065d31360718c4c968f1d1c5a34b3781c62cda69ec0e31a7919f6071867c99df038c677476181c61d825b9c0e316e5380e1458e0296a7038c5a946d781c61b5a32bc73d0cad280614c8a009ab3154c6ac405984760162703c09b1189381620086609c03186c2bf4dfd8d7a2fec22a4cd1835633426fdc4cb0dc137de0d58a348dcb132c3724df58eba1b145d64ded986e2f2a3b2c76508e137ae206866687870f0c4f54de3883a0fec22b4ddf86ee26da5d1cba30df100f60c3803c9a932a8c5438d489bb71a9c6ebca0f1145373e15c89769b9b0cac196810e9afb0a3c176841b062635f26e5c99d057e2622096c12d00c937260a9815901e9371e6ed8dc38df21bf431682ed133d36f60d282b09b6709f41a44d9f86561c826ccc68b1271365e07389f09b2b05d42c74d919bbe1bea41ec05f107935e626480c502e6212a5e2cbc519910ca66538d8b06522dba0e5c1cb1af1363e39e870f06a605c451b4d8b898a34926c4c28b0f11195e32b83050e1d330e00b8cc29b0f249c1bb8c7a9aff0c4418a8d7f13413616047808b0af935fe40d80109af72c943628d4491af235c5078cbc9ae7141c31b86f89ac318e417a86fa9a8f264c25089949733063c5cc423d8e8e29c20d1c1a3040e08f268bc17706a5344e3a3816f14e1201e009880699af0bf46a3437986f218dc2d34c638e8e058e0bb8162905312a424042d191260b444144c5d874200fa614cb7b13292eae00d86d69743286c4c54b07909e225a568c50d0a161dc2539c2ed1ac1240606282b091c325a415d897e917b25ac15d8980907b032c41e48b385e60a2c16d488592fe128466b4317862e27f235cc6890d7121f65688716907b33242444829950e2fb2392c589068e162a087c01318b901d625a8ab48037362c24f8d128033006c20480750032175408785b39852345a00cc6ef0dd601d400d86f100320d8c6cf85d3070e0d8c276836b0922126c2d986c101c6270c4fa8bab13f516ce24d85d3070e17642d9840909da37b43928de117411c966e28db3069e2dcc114455d93420be44bb44e7917a318a1e2c9bb087a269a1cac01f16e620a21b2c9af09462762095c03f1af5043e2ea85e10731029e1a380f680eb139c00dc01906ca0d8c00d86eb00ea13ac08785d50bc2029c43e410f86c6345a03ac55d00ea14dc00c86f1003600741ca854b0baa17841b583990bc6018c0db8dc1021a36a408782a905ca04aa086cda9021a27da095c9011b6e22dc443884302550e5629b836b070e178c2568d25021f36a4087835e8703178402441df83be2612086c9f1136a27144f48d8513bd039e1ca89d880eb176c00dc01900ea36641b284eb06c6006c24c8491029e12bc43e401b821a0d9437784eb00360d8c2d98499029e039c6f1410d86c61c92073c83d1bf9029e0a78a7280eb1bac29b801900ea0dac37786f111c2029c6c8854b01ce0e046c785e5078a1afc071810d1b2d0f1629b8d8f160e22141e28d9505822d4c4ab40e78e920dac29b8d911b520d8c2fc88b30ab6157c00b81cf0ba219a412a8dd9110a1c5407388951b1e2a646b940e78e2a361c4498a8706960b946db40a78de21bbc2d98383070e152c2ec836b01ce35fc2af80a681cf038c07389b3138612744ee48e18bba152c2e9836b0de21bbc45985371b12177c6ec8e011b2a1b5c6b988e11b6b0b044c04d9590e621c45518a631b861c626c5c9a7094626ea6c4c6ef0bbe37d26c3c36b1b0e126c69281ec9b0f221436b887310e22a8c5438a630df61c645e088a31bf136162ca866b0afd22164f789e713ea186c4f789e713ea22144514317931a0c5c4d04d738dae2d4c689c4a11355282e5058d01857e0b044a74b93967619ac5ee4a3b93ee19ac4ff482581ba27021cbc99b0c4626721cac503137d043628189dc80331bac1cb86ef00320dac1ca85e10bb6178c253839300c2102451d84ad0de236a41af810d0a6e043e41286d10256263c0878964947717841c98409095a3492480c8951126225c4218a8710be344c0c78bd50551209645b8229112a210c451811512e10d7e4b1835f12f50e561cb80190bc20e521cbc5d5003104366e6849281bb27dc28189da8033043420480190b66175c2ec802f08fe144437780dd13fa0e5c68a8dc6872f257c4d082ad058625da06ec6ef003204342eb802f0a2211fc2ec8a3b081216cc03a80e301ba345423440dd8bb2240466482af046608b42738493092217142e083ad04c60e5c41280dd00ed2aa65548a909723377c37e410d8dd60432367c6cf1321043600c85d30219)) (q (ReplayFast.packedGroup 6 0x314186480799d6266c1728a04879f0e841e7400d9a4a329c204800c8fe7036c527468d89461b5a2d0c71504961c6208ac5db0bc604521cac43d09e62e8a126c40b090104ae40a8bb8821f18b45ed4077935a186c4d7401797ca26f200ac31114f1004e00f88071ad2043c00b80150026218a01fc45b0b41007e00f8d69049a043a00fcd69021e007c4188dd10dae21c45318d0b007e286a02dcbcb042e080a01fc66900ed00e662c85ef0aed007e02d8d0b0dde24b40958cc3002a005c009803f0d1a1fcc00f839510c200e452143959ad2043c6e884f30729290e6b4810f0576325a3f9c28314861cc42ef86831c1504ae6b4810f01c6374400b8015002604ac57487f310e2298c5ec8c0c9ab313e45c3412b802e00540098d59096a04aa752c4530bea0f426b4c4bb1ad13a8e29b87869c5f1b4408a4d3188b62d2c6984dd1893635a600a8dd09acf126c2404a9b89622a6a63bc4030812163a620c4c118ed0f3e25c804701b603641e7803e9757271c28189fe973734d416a89d295ff382c7518d6695f7177c34185c90ff30eb41d584930077036c06c8aff007518ee57a8e370d0e2bea2e6c48f02b6109a245c2e519d50fde29d887482f312b464c80c9188203cc07b873902f10dee4dc837713a6171c7178bac85372e6c2e6428d953e31b406d8d6882431d0c569409d92561bbc4a34007950e29a422d8ceb0df211c4112812107ee1dc43ad80570f221fe4429863b000e02d414d828d09161fa2003c007013a16841bd463b94d2116c23883f70fc20ddc1b6863b051a02d404e809b0fd218045d5428d94d211c41fb8c71051a1d4a60fcc1f113131062638c99141a329c69284090a61283e37c8a0f18813a8e22a806305090bae0ff82da85d30bac1744ea193fe14ec4e94e9f91b227fa74ec1df131d33761b18cdc9d3725f4176898e9d3323944c748bb917627fa69cc9cb13a6188c4e64d35936a0ddc4f44d07934613e44ca4af59c6e2bd262ec08305092f862ed8aca8b13154c2c44b7d930a14ec4c14adb89da34621dfc3bf00c92afe3178d38926b128472449258586258a36cc64f0bd11aa636c89fc8b8f24d44e989df09de2712245ccdb0b3618ea146ccbb051a18ec212c59d0fd10e265b780c90e160c2c1c4848a878738c41e143e7884a0f9a227cd291a0d0f361d18383079906ee03285ed157d00f60238e95050634d4492805b02d600f411b8db30972372201ec04701ae0a0c69a8925039a113c0b58e9500ca06ec2e3803d07460e0c1e686a91cf20d4c0ac813701d91aa635488f48b8f02e45f0444f80c2018c22781bb0716197c2e383cc81af12e406b804701e6301405d816b16fa2b6c74c8497074204aa56dcb7d01ae2b6a5bec04716fa035c602816b008e03cc05d8e9918ba035c24a4e99834a072c00a493982e2212a494c30305510f3e00e81a519a22b8c00a83a51251035e25c80470bca3a5406b8939074e0f442118aae81af179402386d50972035c0ac816b00f2212c1d180c507a20f3c2018e979a4236cc0324e95839e09dc0fa4443874e110c1e64e93810601fc13b81f500e60d22748cd210fd601925f0c0d702d62f82747c5d70b6d3a36211842d0b21326606584c7193203da1e0c5b717f61af41e08b009d17116c4ea4d7581b235d2744c49301b63032743c75512d93a163aa89649d0721c436b4e819c9222526efc9c71bbe27aa73fce6b138539f60d985b89997041446241418bb2332a028c1410226014273dc4a116e500a631980289cf305ac1a84e7793020af44a9460f8efe183a329c6530d6d39d64e289c11a7a26f2739c5d30b9123360e688cc9ce30aec4c54e2385762622606c0131c452b463d28ad118190e5600b8394977f04141704845977e211458d4e6f90e61b5a736c37708e939ae4d9837713cd285e4dd8a1713ad39a64cf82bf1315399e15f897e9ccb0afc4cd4a0990ee06bc03247ad857e28220cfc7ad033d09ae655826a85d30ba450f43958026005434c839482670d2c1a88d21047604cc1874b918a062e42731c61b04ae09c4662ccc50ebd34b62f28d2c9cc326c458989e4878b0f144e04e1d9c3a26ea521c683148537760398ddd1451397e4b0862d12b939760d781f09cb7175c2dd4e59835616f272bc9f10b2a27a272ac97312ea2fb44bc4e5386fa1fd2728c6c905b92436260890c9c9f09fc0d681f69c9b03241584905869a24141a84e4b910e392654c86d68b6316c400c4e47932625fc15e89509c8b05ac1a44e4393de279c31189fa9c83073c6ae4d2d839e173a5aac72916a908461088d2c9c7f25044b24bc58c5a261a506c4c71a4a03245e284c7141a00643704e3d8c3235ba687c6911a1d38062ca8e00975f2f345d74e3b8eba261a57fcaff00292d965b287149c7310a421685c89c6f095412885ca9c6b271c4fc89f313d6095c4db4c6798ce2702719c9b10cd626ba718cc5513d5171e2e386b69453109c0398a290b952c1e335861b0b2a182e3058b070e2d388e00b80151c4538be3628b0e9c5b17342e4825f0d2d319e33589be923b319c4f044278b9a24742e44425884e10942e4442b8b9610ac2e64e2b883e1642714c7410be61b925c9c719159e1bea510c61d172516ee2dd82390b6d230e46188ff126e2882713c8bf11f624cc5104e25881a198a711c03f00761262710c6bd0d66) (ReplayFast.packedGroup 6 0xe140324285850a1ada6bbc73b154238843878451061502fe05f80789ad30ef46c14d2d8aae34b26adc4cb14f50a1e1a6835304a60a1a6acc95315772aec4478b7a9a5b15640094d138f4e1f9a61fc4bf14891a062f98a808cff19fc3408012980730fc37c468f8d1e300a678c15d0025333e063813b09090dee362845b1392273c4e989a90eba272a0f5c7110a7607ac4e789a9093a0dea664c9b1177227922b1c56300252c8629d8b209987030403c4c0d8a82394a5f2c7471b29098e37880fb0c2d074600981d119fe1a441314bbd8aaa33c2468c1d111a2172a5c4c3ab16b312442a88b33892a17342484885972a356a380c5b90b6e06cc1c780648a4b032c2928484891b175c2134475847206da213ce39084d11be29d8e08873314ec3c3424b8df227fa10ac53b137507ae4f589d70a76272a06cccf503ce3484203840100b201ec06b86430e062f5c1cc86190de203620f4cccf117d036669083e905ca035c14c81d503d2008c06c8b3303d61b5c439887915462a1c3e2885f0df6250c48589f7136a27a44e98d351626315c22d886d0d8e165c2cc886f042a086c16d82e10d3a1a8c0808103049610cc50a41eb93f6274422d8c0c81b302b406b849b01b211d423789fb13661c0424e888113ba298c0bb858b131a14dc2a9878713f9036624d89c3003605dc2c58d2b02b635ac24780d90aa20da424641e985ca035c0f581e9110a270c4e2801b0df605dc2c588810a6e154c53189c70f0e2602442c0d703d211d44fd89d11cfe281437d845b156211da23ac0d7003612840bb858b136a26a429b86fb08b6154c4408be514c61e1c44241e983d22ccc22d89d11106274a0f4c1e91986220c4e141eb85ca126c0f584751667270c4e2888391061b5a23ac49b03d2116c25a89cb06f626a20f5c9f7139e270465c84f91665079e15580bb03ce2d6403c41e78756079a0f4ccc3181a1b5c23a887314d232e45de41e783d21a3c0f382a883d3190c30985c90ba2178c0e781e903d62e240098dc902d60cb41a984b50e912ef65de89ca998727ec4e28d3508e9325e3478c818d22004a0f3c5c903ce1742606c9f513ce28145d689b297cb27f44ea89c7136e377c6ac470380c2017c18080c50a3a199a321c7030dd2190a381c30305061cf451b8a71026a363a321c7030c852e260e781e91c8a004a321c6e7171217641818aed055202ec11c81a500f21984702840b0c852e26494830317122f941a5827703c61a5e2e5842b0d2d2f960a98bb59b3a28a25c4c353069a078c68d85ca907b260c2778984877f05745da407b80fa102c200840d107a0efc18182a9034a01ea5a4c73f02de2d241a64afb8cd627d2544c9cb139a2cdc4e743bf80fa102c206883d16fe0efc0e681a5031a29e430a865c94f3177c14181f0907b030c24443bf80fa102c200807b8c8601e603c807a80fb23a469083be80f701f403d80128c8735dc1b446418cf62a244f08a7915f6186431f86410c8619144ff8b8910e62a1c20d8bdb0eaa1bec37c89a513aa25ec1728bab050629c41a5883d02d236746ee4b8993c227f43468be495f729e44c885df0cf627f46918afa94f31ba44ff8a890e9a29e430c89e113fa30f44db868d10e62a1c5ed86f113a929e62ef828307f62a2433d86b70b92107c636845487f719ec03186430d6e0fec53c4a8993fa2e245444be598da26da5c4c7471b4d29e653c8616951326444fe8a8905062bee15f89a4951326442ef867b13fa1ad435d86190c7e1904322842f0896114c4f589ff136e08ac00985c907362a24443880117120afc6d889c711d22692544c6fb08360b9468989a494f3062c6454a4382ee13246024a05938613e44e84a038d0e1a1400949498e7e206c1a6493d93f62d944fe492d8ac2158c1d48d2d0025218e065806490c31a0c63648078e5e154c390430d8992011c752405d8c9e0172102c18703a500fe4be8d011406081401f8b39134500fe5018205019225f46808b27035a35444cc8b6f05ca00fc4cb830d09e6264c37e8a890d1900fe5018205019225f46808b27035a35444cc803f134a038c378886309ce264c496868c840b00fc4d2897d1a02280c071899510c2268c40386f109ce24b45a98204925b267443988711a92298c4cd88ab10ae177c4cf4807932a21844d18997061a116c683899309421b5c5c2887306ee2a1c403486192fa340450180e30dd21bac4ce8997061a2184147845b13261e242508e82861b265c01f89a512fa340450180e3061a268c374899d10c22ce44ca845b17ea14dc29d850113310c364cb803f134a247c47388ad061a1b5c28c828d133d0c364be8a031a021bd424d830d132a127c102c2051331219622d8948861b32041868b6e90c733246c5403f8dce081401f48618b2a266c418c5d910ad00fe37789971406268c4cc803f132a2dbc257830d819234942438409027614c201fc4f312fa3404501828f01c62d4c24f845b10e62e1401f836b16fe266a102c4b512fa340450189a3001a265410286ef0dda265c4ce8d070aa62bec280899f1cf6264a102ca03001a25f468089a301c6269410289970de6341c18685370aaa1544199801311261a44720822b150e370c4cd430d8922124c1d583ad01b2036c43281a5039a24f2102caa50a96036406d84911aee0eb40d281cd031a004c15682a9040a))) (q (q (ReplayFast.packedGroup 6 0x178c39b80dd0ace151c4c3897f129a3a6c48d88e3131e260413889750c5a0ddc393888711022234338867310861f7c3b385a706721b1c02882dc8a8f1b4415e895912a2228448988db12c2254c72f89751afa0ddc55e8b17110e052433886731086284c2a38c5f0b4d24962598a6d1bf624442f18d5b147e375462c8971134a24944bd49719c5e25c262cce3f12f930c627f87749843154c5b4c4911c5630825afc2611bd125d6316841a92e31c444b889750c5a2d7c6c88b6918623a143688a8f08d12da64b8862d0e222da44bb80e3096a11a25b4c4ad09663b3c4b74b5f92e21c44443881715322d7c24d86d712ee12b425b84b312d625a4234896f0a062cf25afcc310e22252c4b286d1057a11a4547896695c71c447654773910e2254579877295b72a8c54385a70df20dac56d43cf92a2264c1618968800f13e400343a587420e94023849b079e03cc07a80bb02da06945718dd08ac712b45b445618ac2158a44fc45316bd1fce5ca890c872f112c35c414f8dea227c77986f51d32053c15f8396829f3c4462c8ef7029e127c2518efb0fe63be20a7c6f5113e053c34188bb0cd23a6467486d698b31bd444f8f111e1a3a6430c874702de3c1414186bd08a20aec1a98d211c3d053e78686f5113e18640a78ef70e8e31622acc5591e11053e786889f0c321bd40a788bb0e6231666918eac829f1bd462c8d390ace3c440408f0d0dea227c30c8ead05061adc0b5803d16861154202814f1b42157c662815f172e096a62ccf131e22020478686f51d32227c62c8ead007a1a3477c4c598a7613cc071887110f62a64531883b178e316477a4f13913e128c6368ef89e233c34782889f140617241d68f0f8456004a77acf0f15e63bd2787c6370c52278a786c89f0bbe3c1277ac5a11de93c2e2518b9e8d731cc435c4f058dea3ab267dc747140633ec7824f09865a358a783c7470aa21554782ca03002609ec35a442585221092781c1a514f13c0624a849101b6109a77fc40508a900ee1d583ad00753bde77f89d69deb3bd44f1863911853bd631586231c4d3ab677b8ef51d593bfe31189d89dfb132466a4efb937e188c4de4ef9935e188c4d64ef792c23bd66d48e9905823bca70fce1f12e13bce5f08e429de31d1c690834d069605d414080648e4334b43904eef883e1722128c5511ddd081634185d3188e1cc45c6825104093bbe2548eed875a1242775c40907253ba62ef82831a461adc3a38b428633151418c87189dcf05dc3a38a949beb12746fa4a47897e291a772c18703693b8e1d4854b092129162f38a44899b133452b4ee1887a2cbc3518413048a0df267bc6310332315a54dc87706022402512c68d144a228a3f6c55501b62a6a247c537091e1fb438a4c378a8233dc2bb400794d2001c65c4bb797ae1c020a6c149029a2eda18dc755186e22ca175c28f00161d5c3c0831b05d512c61d484b116b118560d381cd0b7218540c6415b82b635aa76fc10701553afe4ef843d13ed337600e8cdc97eb1b445fa4d7f8e6a35fa1b9c4a106e52b0e3688ebe8187128c5614079818601e2083c10700f102e605c8078817b02f403c40bb817601e204cc09900f13b764aa84f912a53b6e683899686e7116c27b837317093b664478b2e9daf02b465c4b7982ea2de260cc94d183225fa5e6cbcd0ebd3b565978b3f132539de73b89949da706ac0c6472b86a61cac1a64ed197562782767c7551a9625aa6eac9ff1baa1b444c74ecd910e2a645a94ec98f2e09a45ee410b821601e26e1ccd1017e0aaa060c0790182334a6aac1770992162a698c30316dd2c86534887316a504d6206834d069604d411a806494a7294c47a4769836606ea395c2531aa90d3e02481eb83d62b4a0bcc4f31641037662180dd0dde273c56585d50bc627944ae8049069e27dc569872d0e56267c4ed84f31b86221c40b8cc9058627040bc8974869f12ec621876901bb27e44c584bb13620d3c36f8acb156e175402489e503d6270406e83770e721cdc4cf89db093a34c437589ce83d712ec69281790b0e2d9a06ec4bb156e25744c58ec913f2262c18f89b113820d3c48889db093a037425d8ab7159617544f2837713ee012436f89f91d8e07ac23c80ad01ee0d1c15541eb9026205c53188870e321be40f586f1113d0d3e4fc8ec719ea0d3a765cec7069d3b2615e899e9d8f27e4368898a9d8b05745144b0b89de0ddc5854cd981923362643cc870b5d33161d585c8954f09c430d8cc5154d38ee35f86d112fe262c71d898e9d8727e44ff89b713d63b0624e8bac941f0ddc3168a0e9d7f0c7c6484ebd810205bc2aa8c2096b72d6c6754ebb93ae276430d89da9723268c4ca8b91133133ce1ed8cf28f3b0a2c3ce4eb98a4e206a75bc27b1639085610a89b89d6b255422d8952998333044e34d3189de34c2745c2c312a502ae0558078906725bc419895684bf3a2c4e3425184be094435a4eb382ee1d1c1a94eb184f60cac1a84eaf8d6e0d143594ead92b6188c4ac4ea99d522a82755c6691a993aa61828b4e9d4f05dc39e830306a630241408a3715423812752c1770992164a57bc9b1135e2bdc4554b238a462c8a741c66b16d90a6e14d85c89cf70b8c68984e29ca71e9c4284e05860637de39f870e9bbb1c8c54e4c1f983e2d02649c0c51925365600e8df69b07347426e43858b6e) (ReplayFast.packedGroup 6 0x92a0eec9ff13f203a43168afd028a21e442f89fd03f626dc48e89e10ebe21cc5438bdb13aa200c55181dd0b2a1bc44f941dd848a27e421e84a313fe18b419b894711a635042d38b2504360dbc3dc87f50eb21fec0ee83b908320e7a0fdcafd06522bf4074814510e627fc4fc862d150e1d720a2c9fd13c21a345a989b7138e0ca46d840e993d603a430c8145170605144f589ff01d213a44fe8ed10bae27844e3849f0c3216dc1b58b850de2097a0a2c9fd13c226dc25189f90d1a10f457e80e913fe21ec41d86350c660cdc4a388d304d21bdc3b0857d028a07ea134c9ff13c227f44db868d10e62a1c1348ed10df909a64ff80e909d227844fc89fd136e1a344398a870fe227ac57e82690b62128c43c8803087a0dac1dd86350c66251c4698679071a1db44bd8bf9143d19e657e804303aa1aa41c6c8e9176d09a64fe89ff0c6a18cc13484ed1da212244c882bb019225ea134c9e113fa26dc346887b107621cc543843d094627fc19b894711a61d842be81450dfa07ee08e8be281d3278407481fb138e27fc4fe8a1116a507ee07489eb071a27fc4fe89e104d227545ed888715321a344db8a07093607ec44885310cf22e0a503c9e113fa27fc13489d51c962f6a33cc06113fa038c5eb840d03f637ba134c9eb01d20e344fe80e304d21bc45038def0a2e07ea134c38d13fe27f44fc89e1128e243c5c189b7094610f467787610dae0ecc2db887910f6176442f883b12c62474209857d04d2051433c4a07871a27f407186f11bde396c33140e99da227ac1c684ed01d207ec4db43b38dae297c35140e993d63b441c689e10e922bf44fc89fd09da120424d86d710f2217c3af848904ca126c4fe86d710e62a1c4ff86fb05ca03a41a9438d93fa27e44f0836b140e3a7c76885b1071a26dc251843d0dae21e442f8803123a2f7c1d94a0793fe27f450388870df1281e4f08a99140e0e3434689b6940f2a644f08b53138d27b630c8e8e93c7166414a87888fe33a7c37e89fe87d7255444e896c86f318dc586837887c318b437c888114c6221c40b87150e321684338814714261fc44f183eb06e20f824f1cb0f08ee026c63449af959e349a4d2cb291dbd0d7e621835e8f43221c4218c50878f03242a3435f80920f1c4e381eb06bd0f1e3ea8467078e1e847688ddf140e2784378825f17c23b0a3d0c96319f21e844d243c7878e29244fc43c78d3208ce621805082772a140bb8351069a36041198065027604dc2c9800f078e01224a5c74508d1076e63f81db08f924764fc8b2f13c11e8615e89908ebb1d544bd473798860d3a1bdc61d152503ce0798aca84531d3c54640f386f61cdc079822911b2314a114c37b0f420dec11486d1131108a62f0875d06f6178c19b87370bc201242b38a8b045123662568a569183273c33589cc8e6f1cdc1bd87110da23b1c33589888e6f0dec63380f306f6178438886eb01ba19ac4e689af1182314c5698737123a14ec61184ef093a307a460ccf901e520ce2778cc886f703cc1bd872315a50f3e4e689a912aa272c4cb8e6313710dee0798b8b13e627e42ea8e310b2a186c2f089b70bc6258c02480f30dd6275448e8b0b138e131c52b89a515162a9c4bd40f38baa0dec07987a10bc20f3c3aec05113b10f3e1bd86ef0baa38c44f885e30bc226bc32e80191b52159c1e784ed1a32039a1e7c9ed1bea26fc37c888710861bbc4f9895b141a25cc628822886f717546d485e30bc20f3c3ae89ed13e2278c4d78833147e14d446089d9137e0dec760483393c627344ad89af0092244448e88c10df2221c40b8bb9137e07ac4c482b912e51d761e785d51b5217843ae89d313d2395c4da8a3b147e277c585853513891d761e78cb70eba1e8633580dc8ebb175471885951b5217842f189f912c626dc02888d9123a2ec4525888910be2fc21e7ca6d0baa36a42f185e1079e27b44f889e3135e256c4e6899d153e27621e7c5d51b52178c2f080dd0eba20cc1e7896112aa253c4a58bdb1112217c15b8c18879f1e845528abd079e13cc4e58aa712d92a964cb84f313451e86552899b1346259c2ca87a0954b09c45528abd93d226d45538978954b0f3c549cbcd16a11d762ea85e10bc601243ae89df13ae165454585c7142e2c3a3aec049152625844a889590b2a1d745458952952736a40248a9313a627a472b89b516162a2c4e24a9380922a4c4cd8997132616545858a8b13292a7e087843d175d2a4e0248a8b1232222442f82bd18312a2e2638c9919b129b62f0805081e729b42f086eb0cba006468c80f294db1bbc4fc85e11c6227cc2ca8cf512c61bac4ff84ed01e6292c0cd8a0d18dd03ce3778cf50dd6370448880f292e3031c2414767930a278448e8a1a8e4f0ddc45145b38606161e39582a886330c641be802d18e9151e15681b315260aaa259c0b7000a381a246ca8b0dad0c265e18309178606cc1578bc3036614b42f6847f0b790ce654f84b901b6123424841d795c625c45e240518966249436f8acb00a2349465380c90b0e16042908b4d0b6501466ad8acb122228fc2f1805101e726944c882bd12c5014656585e3009212cc36f873712220374028899b1326253c4be89a30c5a03cc4d18887112a1be450d8edb0de2314a079c99506ee210c40b87db18ae169c0eb86c51656033c55280f31db62d12028ca3f09ce)) (q (ReplayFast.packedGroup 6 0xf5e1458a870eaa053c2fd87d105e60a9400c829907ae37c44f3441799d602da1ebca8705e61bf4091875507f2008c00787c5051632f465d875b0ef21e6c3c887c10966231427c8532848f060400c8e7113e9060600787c50fa22a1c179828b0eaa1bf45f6802b07f2105c23385a309fe060415280230b11060600c80df1bb2168c3e28a8705e6037c5f6802b0dfa1d541fc800f09fe00943bc87c1048e13543d8828b0fd206040ea889d07ad168e2f982c70be6168c543801901be1d5431682f30dfa37640158bed0f8a18e22f9c299150e006406f86990eaa186431682f30dfa105c6ec846707f200ac5f6800f0f8a1f4414588cb13ce37142ec85b9031e0a9409185898eb61de43c887c10965105e00c80df0c6e27f46d58a87001e006431b88cb01be270c56887bb0f2a335c4fe841705e61bf43aa87c50fa20a2c44e85f3054a11ac05885330fd2162416e4637882e2a1c06f87550c5a00ac1798bed0dfa1f1407185a30c6e271c44e86398be60464701824702fe22bc3df45f3804a2a1c3aa862d05e61bf41fc802b17da003c3e2828b0eb61de40eb879b0f621f043f481a1048e02842f946378b46009454387550c5a0bcc37e83f900562fb400787c50516335c56887790f2a1eec3d88247058e068400285f382fe2322299ca8719ae0bcc37e87550f8a0a2c23580b10fd204140a385328b47038c54382f301be1bf43aa83f900562fb400787c50fa20a2c14c82a50046048c3ad87790f361e443e084b308d602c43f485331b5e1626190832303222efa299c8b3158a18dc0c84417950e0bcc00c80df0dfa1d541fc802b17da003c3e287d10516133c67584ff140a271c45a88ef0eb61de43ba80e30f221f0444e867904d32a1c17986fd09fe1d541fc800f0f8a0a2c299826886bf31f4459424785e60a2c16e8e03048e31f2134c1d70fd1037e00c8a010032037c1af8269150e0bcc4fa87330dde154c37689ef0c3a1bfc2768a05095212442c48481077a107c20b435f85e62a1c1348733053223f437e835f1a5a0e5e195827719bd0d7e27682bb0e661bbc14c8983121a33ac45e40df84d22a1c3aa861901be168c2fd814f06be1cbc14c88fd050617ac1cb86b50d16004c1968cfc86bf2a1c06f82f30dfa13b413486ef003228143978177121a05467588d2c81bf037c0a88019056e26320a8c2c501bf037c54382f30dfa1d541fc86ef0032003c14589a1115a239c4cb80e30fd20544376899c82a31674315835e81bf2a1c17986fd09da09a439786ef0f8a1bd414580df1db6265c26a82dd0aa612a453a83110b121634403844b02a2366206fca8705e61bf4377801901be0b1450240df950e0bcc37e84ed04d21cbc2a984a914ea163406f8cd28bcf12d449845b1920e232c50a45a384d2006437689ef058e256c2ef85638ab233ea1afc7c51856180c1af453389aa30bc0bf8e0284d30bcc543853314ba1bf4377801904d114ce3778a8705e61bf400c88f906cf0aec4c1435f98220b82134c8f90576261200cc0190faa2a1c3aa86ed029d075e1118d650301006613481d70faa006454382f30dea27ac1af87550fe218b44fc85f3187d09a60eb8019150e0bcc13489d519d6271a134c1d7150e1bd451f85a283af0064134413b9c723b1200cc01903ae0d9c09d8019097e16c4543899f0eaa18b461943678032291c09d4019827616c41b380190ac6266200cc3670032179c540813a80332a1c17986fd09da1d541fc861917f229741b38699027616c400787d10516053c2fd85331336272c45f8743192a088c15280ad0912006436e4533950e1d540a785fb05e61bf41fc8bf914ba0d9c09d85b1001e32f431c88b9132e1de43ad87c10f221aa40cd853312a91aa623387c50fa20bcc145867989660a9231cca870eaa1bc40a74367950e0d9c09480dc8c6f01bc082436782760d9c4c386d1022a2a021b3ca7d02772a1c179813b06ce18dc31c867911aa1aa44ed8bed0dcb1bc44ec46a98e8629544eb467982762a1c2cf863705e61bd433c46398c6e04ec54382f30dea18e42cf86798de2365a31cc7d5137918de1b381d78e8a29545438299150a176c2f181d70ea90d9e09d85b1150e1bd414c8b91150e0bcc524899f17da1bc44ce413b8b622a1c37a813b1db62c5209dca870c6e2a1c31c874505e6295433c81290276176c372413b8e222a1c17989c10276231c4818ec709f20d9c37f4679950e33ac4de46398e8a2a1c5428a550bb6272c09489ce8c6f1bd42d1c5c716290d9e31186370c72003c3e287d105e60a2c6058cbb0b2e168c60888c50ade2d8209dca8708b6270458a87430f8a0bcc37a828b0532171c26a84bb05ba0d9c188813a8b6333d44a24533898e0d9a007c00f124e10d449f891b057214bc48944cb8c5a0eca1c0c5df1a45003e5438b150fa20a64281892f086a24fc29980ad0996003c4998a451249003e2658a87053216c448982c3123e003c1c08a828b63178c7148a8501ba18b46c8453380d601a4033804f00960134179828b054a132c53d8e27033613a667a8912886b0aec48d41818b4606021acc35918b5106613d874702ee3acc1a880591add0e36031805f0a6509a6377825f99ea0d7a125c4c91dc509160a2899083f710d429c857483bb264406b81458582258a074cafd13f227fc074862d028a21cc54381dd1da2) (q (ReplayFast.packedGroup 6 0xc0c1548187001e244c035806900ce013c025804d031e06c459b8e26803f007c045c435122d007e00c892f04d2007c388809d0dce250c27981191b09007e00c892f001e244c06b826901b2348400f808b1285007e141873d00220d4c6ce817102d6115400f8a371add036600c892f001e244c06b82690506022c4a183030e7a19541a583531b1e36740b584051ade007a045c08b011e1b5c43c887b100620ec63d857d06d6140c65389268033038c00789130032246c15d82bf122e247c0bb80d905061d1c7738eb306220b94690830308a2250c0eb894703c2163c29b815d172638f419a41e189da10345b58d4c83af11443a38eb1065a34b4009858f081a1ae206cc93b01b2251c046808f0dce250c1d9861d0dda24da06cc00f122624ec035806900ce013c025804d03ae19ac49b86e901b2250c0a081b91c4d075e046808f0d422c0c42c41c98cb238120dec747050621cc4388a8714c61c5c1888a951de20d2c0b782e50cfe1bec0a785eb1565061e37489368303032459381ad1aa1006600c817f923e0afc48d40198936003c489817f12461284493891b0576245c00c8d250a4a1484748417f801e244c48d82bb01ae245a044cea919a9003e0e4891712360af448f817f127e2f8449d800f009a01ac02780690096019c46181d51886248c1a78927122224bc569808d0e72250c281837a80ab23b436b40198942088a007c055128607540c0800f00322b2c49f8089011e061c0de86d710f2217c40181d707360ee41d4892283af30ec2e48229127506f649f849b037a248c02484a1124e05dc5b341bd89360ea455787ed084e35ac24b41b9811a023c2654187925e09a449786d710f620ec6c284f30595006648f8019059224fa00cc1811595003e02a8943011a01ac0348067009e012c047804d030e24ec00c8e270c5a1a8c02a8943122e003c42d4019830e24ec00c891700aa250c0c0808d011e16e430c800110b61a8a0c3c019030e31244994187922e01544a18187037e06e400787b68373066c046808903c1061e0c08c8a8033245c0c081d500d601a4033804f0096013443481d71c4e06e40de818700c608e400c893b0cf6098c2e7401980aa250c0c0808d011e18b41638019127d03ee31f80fb1961075e0eb89168033172c334869f0032216a0ebc2c70faa24fa07dc67b0de2185c1fe80fb187501560c0817f127e296402a41818dd20134027806700d201ac02581d71c4e02344a18181125e05fc49f85db0bc224ec491862d0ebe216c543810f05971bc449542698946127c4918329124d06064a18181009a013c033806900d6012c0eb8e27011a023c2ed85e1127618b4351885d10b6200454382691246126c25f8d8684d32a3c20d891e845319a4407415b87561744248815b0929088e064892683af17540c0c93f02ff0b0448d4147848609ca08cce491071041612f864081bf11e45cc846c813f278424f89c680db09f4032400397c208a2000c0df0002006436740018032280400c8181000227d404f818f0f8a2a1c17987550dfa18640368105116605fc20b8a870eaa0bcc37e83f9013e088c012800f0eea006448380df0516075c6ec826900061fa2082c09f004a2a1c3aa82f30dfa0fe4111800f000201b43ad87dd0c3200640c089f5066e0c7c23582ca80db00640c089f50f8a0bcc37a828b05320444284811913ba0b743a3817706222412000c3370f8a2a1c179828b0dfa12cc000850902320b74188853280032a1c3aa82f30dfa0fe404f822301c6009400787c505161d6c3ba87790f361ebc3e0850f004207540eb87e900020f5c001800502fe0b6c17083230209000e04f8a870eaa088c17986fd07f2003c01287790f821dd43d7875b0f361f1414581a110822314050810500de051c1af4001800201b400188f7034229744208cca8a1f027c0128a870eaa0bcc37e83f90446003c3ad879b0ee212cc07187c505160a642b3874702ee0b1c0eb87e911fa2a5418888b3158a05fc05084d50a1e04140368c3489670604738446b831e105e0cd8c4713cd0f5e04f8a870eaa088c17986fd07f2009400782691861091e0bb8eb30247112c5fd86bb17fa0164352409f8fa20a2c17982a50046060400787c5150e1d5437e83f902460f5c2cf809f048e1d6c64a879b0f2211ac07187e90c060b6c17081470136105c082446b801e060454382f30dfa1d541fc87d105160a9401183d70b3e048c1238c95013e037c00c87c513fa36ac4c687e9063e180c459424785162a1c06f80190f8a3274235828b05e62a1c37e87c5193a12cc2818311048e0b161628533853223f415d853289671f4414582f3054a1f14543875504320b8404d8c9d028e0c4437e8123048e0a6425982c5057623f405b878d0f2a041452e8533930a3b9c4be44b385161f145438c9d01be0064235cc8313f9027e3e8828b05e60a9454386fd02461d5400787c508d6027c2598219193a0b840a384d5020a1e3c3cc44b3813e11ac09183f900461d6c3c880b687af1f4414582f3054a2a1c37e8123004612cc1eb846b013e02dc54382f30dfa1d541fc80df001e1f14145878d0f221e543ad8cbd043232744f582e10646135408244b3950e1d540a785fb0fa20a2c17982a50dfa048c1fc82470046006400787c515461afc07189e7187a32f44d9875b0ef21e443e08a410965) (ReplayFast.packedGroup 6 0x2243a3898b099200d44c78107132222a40718537065226042a5898308b613e40a8898702c634841c5822882c70aa415581b303562bbc05d838b07420da41ea83e31bca300a0a8c00f006213e422d862d18061be44408a630f862cec1f084de811300cc16084c902ee0ca40a8808913150546019869902a214dc16081071322132401a898f02ee035c071816305ca348417f844d0b2613b420683ff16ca19a433589890c2e062c6354163827a1cac143834d1be6057468584210a9a0e342c94151899205dc06b859102c611346908586820f132401a817701ae1bbc39981510aa62d8c2c6844d1a422dbc08341518e6605dc0a88162827b0d4c11a82868113022466a4107871a0a1a019c0d70652254c019849b093e255c77180d700660ca44a9849f12ae140406b89550066126c4a6832912a6127c4ab8177027a05a44b1803512c214dc08380e301ae0ca4019849b12a6127c4ab803512c205dc09e8cd512ba05a44b189551d6a3b7429b85550aa2004c0d7834904ca095412781b51442256a0dac94d036a18647048d26836b185c1ea8d830f0d06be188826104b21c644498a870fc22d4437c84dd12b618641ea861682d31ccc2a9858c827b00cc24d80d70652254c24f8957006a05dc044813d12c61bbc5268733071a11346908286827b035c4a6832912a600cc24d849f12ae00d404481770a0225844a985370a9616044aa838d050e041e1728e0919d502262298ab50832014e2a88555002500d60bb80d70e7e02242d9403381ae0ca4019813d006a258457682a9181202b40d480650dae21cc53486eb01ae041c0298407081a255c39f8ea4806b00d41948e6f01ae256454381691a7a1be44ae8c3d029d05a64ac816912a6140c125895682d3003c01889531142038c4aa8edd1a7a001a09ec033055602ec05680d7006a256401983290552063c23a813d0de2256c59b895d0bba2be209ec10714d239ba083ceb512aa254c0298cb908e6255c4b084ed1c09014e4a989551d6a307201ac0d700660aa415581ab0176175c1d1829a80670ca40198d2101ae0c0c4b082e51c960e2c4f686fa8067035c181896105ca254c4ac86d710e62a1c37d86fd1cbe13b4281895702ee3bf2018c3fd006600c401a832911cd00c60298907006200d447380330792237c03d83e4806323ac01882ef11ee00cc1e488df0e9623ac018803305de23dc25483c911be149401a88e70a4205dc0648b671d220122018c031120503063468037800221ca018c8eb018200c447b8033095200dc2aa8930806f23ac060803111ee00d44738cfb0bbe0b2c46d403191f6014c483827112161a344398a870062243c37786ed11e6053c5ed403180a6241c01984a30d1a21c4018803710f2200c1dc842f076e0dac5318873150e04f4083837b11b60f5c65388de827b09c44858053120e038c334867b0e2a23fc2b58bb0820f00d44738053120e1adc14183e48183174c62380c1020e280c09e816915b22c020b4c0330ba616dc1c38c4704de00d447382370d6e10d414180651b8606d2083c0c1058e00cc2e985b7070e311c137803511ce02045808237027a05a446f81070e0105a601a88e7006604f41eb88db035e0194083c169020d08de2e9803304de00d44738053120e038c6908eaf0d06105c23440c18ba60b1c01985b7070e311c137803511ce33ec11b8065018204f60d381ab11b60f5c46f41079986041c09e4237806a239c0b78747050208dc1a942c78066174c2db847f08f600d4473803300a6241c2a388df058e105c46d443580a6241c2e98e11035e237c16388da884f37f4387828117850ff646f83c991c6014c15d890684e3014c48383e500a6241c13883c8806b014c01a890684e32ce4019c03307f900d615f88e2806721c43eb803304e2243c01a8b2b11c50ff64778053120e0ff462688ea882f177c029890711c60aec46f81b115350ff6165835f11b50b2e02982cb120d09c6029890704e20f9616588da87af014c163890684e3014c48382710793237c15d88e285df014c177890686f7014c48385df0bca240c17788ea84e309c41afc5e5075212e4780427191de0d7c37788f308b6014c4838031006e23ac250827114d50d7e37788f309f21b9c485427186d60ddc5bf88fa80a72b4c029873911ce33d447182bd11b5014e25d805317c2240a029c053156e236a029c90b03aa014c473872d121e21ac475804904e223cc37887d511f618b434c833911ee23fc0798c2d0b2a380442d8adb11dd09c647187d511f60ce447b84f31bea23bc0f582b911bd014e3ea88fb121618b434c833911ee0cdc138874f0dde23cc5ed888910be2cfc3af866900a50ce63a0823285df0ebc251868d14b6303a165c2c111c509a62f581b1060221da114c5d707522abc1e484231665088e2ee8af483eb12d45b141b98bea348a0c3c9cf0e6a27420bfce0b083e1aea08ccdf512fd03661a2809d83ea07dc0e68c78811f043c4d6408d8ac20bba00cc62d13ad003e00c893f001e13a2045c3a9067101ae327881b164501a625583e480cf39743f9404f8896004a026c52118e5012e3998c20803f0a0c490401982fe006402589428033022c0078913003e24ec00c892f04d206e449981b1055234840dc8933001e244c046808f076618742ec8c07126d012e00c892f003e24ec21a891704d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c296816d0dde0b0a001c0030dde05b42968b5513b5000e2338a1713ae266437a825f17c2000c4ed89570a5a2454372816c8a5b266427c845b13561f544eb8bad09361b842f18957057a2612053c6f50e221a64053874f15a5029e3ea856b0a5a221c40b884309f2116c4d5846713ae285c5d6862d08ee126c2d780ad156e1b7c0c78049014e0ac22b5c4f9135625bc3ea89d7141e33d44ab452d89f21be431687d513ad0b0e3a786dc825714ec5558786822b2e2c028cc4300a1043614c894b022a1b8a028c56b0faa0b0c4ff8be10256274c3788051021904ae161856b17c227dc4da89c50faa27a4267857713be171c095852c8aef2f84028456b8a5e263c39b8a810bb60b0c4ff86d11b1914b64ef89c50b8e3a8443a42c398862d544fb89b5147e277c37782c313461cb429a85c7138a127452a852c858728fc19b856b0a5e25840248a8b058515ae4da8a3f13be271424e86ef0b8e27dc3ea852d93d22e6c40c8a2304ae1bb44f842c3858625e2266c7bd04b102ce27e8214816302c4059845c82ff0a0c2ef817f0b910fae1968e7887a33b545978950879f031c49c43a78a5a28da1a7c0471926336219cc3a708920f420edc87114c6038c5a0416d8faa33d40b68a3f13922f844e781db13a61c8c19c834f07d62a741e743eb869e27345f089cf0faa272c67a89550672265c0798cc70e6e25b21a7c6ed02d9076e0b686ed17c2273c3ea89cb0c5a33d44aa80f303b629cc4cb41db97c203cc4e689cf0faa272c316816d147e272467a8955069e246444388891086217c0ed434f8a6a05b219cccb702d907ae3398ec882db05b44e48187867228f20b6c16d0faa272c1a789d30c5a097c67a8955030e25b41f587a11d0d061e0c389b9098633d4024818703d626e21c4c67104b10d3e0c389b911b2061c4dc899719ea2554161896d098e29fc1c4834e830f097c4c186d10ad60c7c37486d3030e1cd467a89550faa272c4e680f3180238044cb84cd135115ae4e984670ace171c3ea89cb17c2273c6fa8c431351151e021876f04a914ce19286068a4b3054447879682db2f844e740ef82da2ca407744278db2109a07dc5d301f514860c585c30c2d146640d8df68a1f31b45d28a4f0bba1a142e644278c9e1cf413785d3103601ac21344e982ba2b72142c0830d120a1226bc07909090236257808c899708041eb42ad819206c415644bf9c4237f462e8454897b033c15a44b380be194c118887689571a0c5c64495819212bc2a3447f87ae0b8a1f7c0cb1a290c261848750836f08e400e81b6850f03cc143436993de388c4b9428795f627ba135c62b0c52085208ec4950dce27f42b3851f13a2232c3e287e10efe11fc30683ef0c2226cc31083dd07b60a1c1b48295112e226442f883b023a13d426b832905c5047621e8579023a040407f826b07e5047617082e3023a0ca224ac6e713fa159c28f86bf0b36167459d88930fc211fc14389b288ff1dfc518808b13cd0da63bf87e10e2a1c6c35f86c106460c843088ca9082d0a1e4e889dd087a0da44fd86e713fa11fc1438cab0c3e0f64307885a88ff188410f885b10b21dfc531860d0d7e1c521b4c61d11f22e8a143c8cb0dce27f41eb847b07b611fc27a8ca90d821b242318b3b155a0a1c449811d06d2323223fc215065209c438d829711261f14171447b89ca13841d084f5046911d647e895f1b9e2632236c37f092500d641c803488d722543c3445d84e20852226c24f0429003e00785b087e7003c5f14031801e0fca003c031001e001a21dc031001e208a18cc031001e0c6221ac031001e1dca210c031001e3b82175c031001e0baa20bc00f006233ca174c00f05d10ffe0078abe87fb00c40078c0c87eb003c43743e5801e2b42135c031001e09aa1f0c00f0eb10f5e018800f18210f560188cda805b00c4007802c8793003c0188518824f003c0188126814700c400780a2876f00c40078848874300c4617438d8062003c386437d806211721bdc03118d10da6018800f19350ca6007803118250bfe018800f19090bbe01885ee859700c421d42c780620fd2143c0310ead002e018800a84e300c43a942598062003c50942558062003c3c0424f801e00c41be424b8062003c3bb40718062003c0384237801e1d6a02bc00f00ad08d600787748453003c50f4215801e1dc20efc031001e2c220dac14f0df106be30b83ff04c505a62ee84b082c72e5443184bc820f260410a8786812f05ac06d80f0811302ec1bf80f0807305744984035806216845e38038806712e401982c1006a035c0448b6f02c6025c4c1810710e605a437582c1130a17745438a691302127c4c78e9d1a96186415580ad08f20dac2db8c3d11c905a637786d30dd61d242c3409780660b0401a898516de260424f84ef08b61b5c4398a6908e6025c4c780ad15d9058e01982c1006a26140448b6f1302127c19b817102c6263c57680ad02d2262c6518a370dd61c3c4c184ed08b611cc56a810682d300cc1608035130a02245b78981093e058c4c782a902e206bc3b4818f02d106be0c785d702d3261c59b86e91311058e0b08033058200d44c2808916de260424f81df020e21ec41d85770a6e286204bc0971971041e01982c1006a26145a9898081130ca401982c10606263c01a82e5130a260474e8ecd0df900d628080330582) (ReplayFast.packedGroup 6 0x26c21e8c6ef01bd005e22e80170e6a1ba407940178faa005a1c5c47b09e2138200bc45d0e6a037422e840d085a2b4c6218cf50e46043412f86d11436225444988971132205c3f0885f10760f4400b86f101be0f54277838a87ab26546ac89a6871714ec22d8875032e2fd41c58ca9135a040c1ea83fe802f1bac00b807701be13bc1fb445d98862b2c2f1804900a2000c0c38a8b1ced10b6297873688470004449440d99ea061c4cc8957057a04321ecc5a504bd0b7e08082de84a714ec6ab8c1a849b330c4d2424b885a108c2c54237881a093205bc0b70549075e12f89fc82db0f741ec845c81bf05b44e880df03ae265a05aca69154611c423c86c508be02d43c88237044208942d641a985960fcc2bd40df81be170a0c1c24b105d0466177857c81bf037c08c86e91399046608c80de82eb00b450d411982ea05b44e889830232147418180110dce36741df8f0e82eb037c0c189c9139e260c18185b1191e1c440ba85a28233037c0d4818313920c0c2d885a30232160c13082530622060c2fd81a913aa020c4c1816d13a2038c4388a630e2e230439e83a91c16177c28e45838306272418185b10bf606a44ea81191306160c686873d118233a42d1c16d11ba27422c1c16d13a209dc28e41a98e22323c06f4119875226a408c8583030627240b689d1094617ec2d189cb01be165418182a9031e06a433e8a8915ca26e439e86191ad9168e0d58ed31a220aa22c1c3ab1352260c0b689d10a3a20c44e580df0b2a160a08cc183139205b44e883ab075217144d4811912aa073442b89cb0b2a1a3443985831a92274a2c1c16d13a20c0c57682a900f2063c33e89b8823305b408c89d08a3b0b044aa4183930605b44e88183057e265a1e3c4c1078d0d9e1328b9c869f1d1c3be85188547174c5a340df81be274a0baca65187101b639f881b12920d2c0ba806c830705b44e8818306ce25b211ec633089907263a3844b08a2004c6908a33065609ec2c141bd80260eb447a418381be274c49489d3037a272c37489cd0e7e0c0c0b689d1031e072438781831372168c59b8ea7139d07260de818f13961ba44e6816d13a21c1c11c8ea7139e198459b840b0936168c24089b8837b1cfc1818929036606c455081bd1c0a05d4327872a837b019455081c881bf05b44e8834f0b86037c0de81811371075e15f8982837b037c2e1816d13a2260c15f82c1132e25542d181770546273c7738283047a348422881d703790a8e0b689d11306170c15f8997006626a46268873154614744e583770c5a0a8c2d7451d8d3205b44e88983057e265c06f81770b8600cc160895508ce1bd40d88b7f0bb20504632870317ae102c2e48d2100ca3a5c13e8d1b0e66345a0dec9d512aa0a0c06f87470b8605b44e880e30dae06f42ef86ba837b19a40de40df82da274406f834f92aa0466160898281bf05b44e485c313a21bd41a789b90b8e127c06f89cb0362173c4398a69150e1bf437c82e50c32147408c85bc8b9f05b45a989d081bf05b44e889c9069e26e424f86f50b8e1b5c4398a871522265c4e4816d069e26e44e8849f0dae21cc5438a6915461bd42e385c30dfa0b9406f837701ae26a206fc0df08e10d3e0b689c90b8627441a789a901921a344398a870baa173c37e45d589da1d422e7c2e505550d3e2e180d7098a0d3c6c545c38b8625b22e6c5a9053b0a7437d45c382da0d9c4e841c785063aca0bec17d038d16c60b689d1093e2dbc4dc45a382da2744250803313510a8e316816d13a22a8c5438a69031e1bec45382e5015a0a8c158896c81db02e407640918bae04ec650809102b2339a0f9c1a70bb207ca2d0c67b0d6d00d654c85770069131e30c8e84824313cc3b0411580021ffa086c115098e2adc09085b112ca168c4be87431316045429a89910b42131c52b898f129a17544c3862d021a1e8474245b1822a1cdc29781148b4704542638ab7128116865408114824329fc08acad31302000c4c7872313221f5439a898b022a2614621897f087a12742d08983107a2df42ba8815024116864c080030dd6263a2c4c0ad09050b1e41c8887112a2f1c163433b8c9e32bc2e981b31aed0c2e0d885ed06162402196c32b065a004c19d80590d71161e03887ca89ef0f6427b84dc8aef21ec41d887114c630da2b5c2831a2d12de1a486b1069908ce009844b0aa201d2001c00304662924001438b804e008c23b408f953a12dc1d484910e3e24b2001cc431596023c56987290e5a1bbc0b680030a0617542f1838b0ad6221c40b8121057a391c5dc89588ad7140c6e3452d9a7611c2235c50316b621d21c5c503133e266c6fa899282330dac043408f8faa000c08c816d1886023a090c97f1772261a047c25f0a761bd42818be11c76023c38c838b0242222c41d8875063e25fa090c10f02410e2e29d88331316205c235412184be14ec38c831f130d023e28188951126226440b8a87107620cc43a808e8233310c001825f0a0604841c58be10de203cc5d08a1b02310e2e09080030a06224c54386f90c5a2f8406e41218006140c0908893150e1bc40da412197c21bc41e140a7963e2dfc1c58d208007310c00181210a5a276c2b5816d014e1bb44f0456b8de214b600181210976000c2968ba913c114b623387d51c3a20fc53187110ecd0b0e18f887c80071bd40018be10baa)) (q (ReplayFast.packedGroup 6 0x9b43f142d38516075c31386250b2a130c16986c1052e0b5e18f847a85a7075c3138625098614bc169426d90861f4c2d5826d05490b4e1458595052e1e743c5832106461e9c4268ca9082e184416b84e4852f1c74570889308c21f1416e84cb05b507be2cf85830d3e0ff426b842903ae14ec25d84ad0c4e1894261831503de224c3f7871b0d821b0c33a86770bfe17f4367829585b60b8c174829683df10a40eb84bb062a135c26184ad0c4a189c0f787e10f8a14ec33a86770bfe17f436884f50452096408084e50d920b8a0f7c2950b3e160c382877f0fc21f1421481d709760c5426b853b095a189c312859509861c6c44a84db0c221b4c10084f507160b6416981ef0d7e1b3226dc429095a165430284d703ae14ec25d83150f8a136a14ac4bb095a10a40eb859f0b06189c312859509ae130c30c851d0d3e0c5414a870f09da1aa43e287e10efe1b44369860509b7136c36ccbf508f5136e36484db05c51b4e30884dd040211841ff46d18cea19dc2fe84e1020203fc226429583ae12ec18a869f0a3a189c31284d709860b9438481ef052a224c3f7871b0d821b0c33a86770bfe17f416d86cf8fce1e9c65484e504520a5e0808258852b0c54313862509861f1414b821505be0a5438d42df8bfe0b7c0164295912a130c18a8297052a1b366c5840c852f1f843e28ca901fe394214ac77f0fc21f1431385950d7e1b2414b829502da184416c84e48d7f189431382350452165416d82dd0c0a07fc100810107ae0e8412c836f073a0d820f7c1d709760c5431386250b2a135c26183f70516187435487c505b607bc2ff84d50d7314bc57046a983ae224c199461d85160c5430e88930fde1c6c36085ff0bfa0b6c68984dc8c3b0a2c3e287e105b607bc0ef820108c20f5a214c59f0dce160a142c6931ce610a420f8d630509186e25684790c360f62142c1410ba63844142456b895a187423c4187830e07b2196c4ef01e5061e1fb832d12de061c346896906be23f20c3c32d12de0f444398a870ad61bb43738979030e2f6c0da861910c21cc4341817f040915ae4398a87065a0f443738979030e1bb46f3444b9dce11d2196c32d0e660e5c25a81770bce1c847468012865b0cac6968b570e6605dc354844b0b1e0cb42b584748d532d5c1958d2d0d521ac60bb84b500951aa622384c916c50e5e23a8733072d1a963d6847b057a13c213ac0e315bd05ce0b985150b15051e0a382748a63390452944cf899e14c22b2c4cf0de5096e267856481bf096c06f410b8216037a28bc51701bd146e28d80de8213042406f455f8abe037a2a7c54f01bd15362a680de8a97152c06f45158a2a037a289c51301bd144628880de8ab7156c06f469f8dd6037a17cc2f90df91a2e00e83ab0535078620281e0823b1bac08e463b810618ea123c747048d1a060308b78801b12bc00646799cea0ff2311c6231bb5194e40883d88c8314d445b40f3894203ca31cc5eb141113de22d84f68163008c058444f8e7e3aa21fac5f1089d00f62f2803c804b00941fa43338a6a0cca262c53517910f3e26283ce8673177419c413580b204d230ac5d90c2918de2f88d28879b175c1e6460f89de2ee2306ce6908f1181e2958c9e8bf3192c73e45e78aaa179a082c6ed020917de6e584ac8be7238420645ef9be20f622f1c8bd07f90d961b284ac8bc336bc0eb45db9b5a12b22eac3631ad100fe01f84ba8b9f0e0c65244eb89d6037a2e3c5031be90da635b86b304f6117205cc37f0171000e001836883db000c0f64475800611d208ec003023917160018afc81d3000c07445c380061b32007c003001d16c60018cac829b000c0a645ad800624f22d2c0031cfd168e0018e6a8b07000c721457b8006373218bc003062d1576001855c8a6b000c6d5452f80063762198c0030661147e0018dc48a3b000c28f44f18006257a26bc00313b9130e00188ca8977000c4d044ad800627ba23dc003131911e600189f488bf000c3a4445d80061d32216c00313f5103600189b287fb000c4e143f7800625da1ecc00313cd0f5600185f884bf000c4ee89c304be127461e89b284bf000c37683370e9a27744fd825f03ae0f1629d82b98de2037a12fc0031386140c19b825f0cf630f44d982ed0dfa221c445881710762cf42ba89e7085e18fc5fb80fa84bf000c4e185030dda2aa40eb418792f213cc4b7410d80f2135c7758486820f1a344bf40f386ee2e1200bc0170ea1037600189fb13de28ac4f340b9817202aa047c68b0025014600188cb13de040c07f816c802f2dbc5938b3917d5000e0478be1002e33e406e80510faa000c4de862d05720ebc0c383c51376005c65b825f021a2db407986f112322b3c08342b9802e023c62189a7000633e4028408f802e12b45d483f71502178c04742b78a7e0ff2047c0170a6a29fc216894a802f0adc67a84bb01ba005c53d808e802f043400b818707b1023e37686ef01be0ae404782b7081a1b9c1ea42b98a5e117400b8967021a0ae44a7445d8a5e005c70d810c811f130c22e808f132a000c23c408f811e117422f84799bba014222fc01700063a2c4b5408f811e117600b8187021a097c36885f708d10ffe1eb838a856f2d5400b8187056e11a41fbc25f0da2043215bc73500a2000c00b868112d6265415b898087ab03cc0288da900060e544d3407780ee) (ReplayFast.packedGroup 6 0x4bc03385d3188e0b7c70881ab00f23542097c0090ad610b429184a91a4a019e0f6811d00121864033856b085a148c28c838f1051019e30c811d16e20024254811d0012186403387470ba633ec0b7812f169e2e52097ccfb02de1d1c783858c80cf002408e861900ce075c035c5d30ac5019e1c7806b085a34841fb800111261f6423d87870a6e24243a3847b165606fc23a85eb0506019a08ec0090c32160c30d85231646047428c845109521c9402986871d6d04762548523090a03240f640b9994e0e1c2578ca71a4a10242678de1025e06ac05c408787a213bc22d85370ac2065c26e8ca9047e040420b400982da0f6400481d70c3208c404385d3188e12ac34185b71ce60a1420f811c850b12cc35b81e31dc908c60b683d90012075c30c80870282174c62384ab0d0616dc0d58ba703a639cc1428e370d6e04761de8b00810f00240eb856b0dce10b2010c4bb0c320504352400982da0f6426b84ad0c3200241fe823109e200841fb82d305ae047472c81ab06d6311c2dc856b08f20a1c2eb842d081a1c44297847b157630e425d889519da205c04341bb8ba633742db411d82da12b400483fd00420fdc16b861907b2135c08e80630366311c2de85b90ad611e414385d7085a10341c8851d10ea0d5441b82cf0d3d04760b684ad00120ff416b83d905a6135c26182e70ad611e4143842d0c42187c28e869f08b6047441b889310ea07ec38d840d0652175c08881ba823b1a7c26187e103be0472173c16d0b8612b400483fd0c320f6416982310e220b9c2e985b715b22ecc2b2868b05360ea42ea802f05c2157c06f84ea85cf0f6430c85d30b6e0dac16b87110a3a1a7c22d847110261f0c26e86010a5e1d9216bc4d70a0613bc34f842c85a70ff416984d6804308c4388852f004108c60b683d900120ff426b84ad098618640a083f7046215ac23c842d0c42187c16b84bb0a3a1a7c27782e70c390b5e388852f095a08c423c861902da00242b5842d05ae22ac44a87d307b217642dc818f0b6e0dac16c8bbb0c3e18840a083f707fa170c261856f046a1dbc1748083098608d43b7889510021c4423c85d903aa135c0218e95008e103424e843d076a0e6c71642e983aa135c02183fd095a11e445588950e220f642ec847b0fb60dac34b81bf03ca0ad406782f905d2103217cc383037603b60b880ec85d322544008acd08f108c60b68711046214bc00482d70c320ff413784d70a060a0c1ec861902820fdc2ec8ad905d219a435b8ca116010ba61798d4c84df0a0c1ec85d9085a0704682873d0b6e0f0434285d5166508c60b683d90c3205040f6400982da0f6430c8231001210b42b5842d00d209bc174807d05060fdc00088930ba62b6458086b70cd2286c23d42e9988e1c4417481ab0a5e11a2174c71105d10bc62b280de85d301a42e98ad916020b7c297829b08d20b84126870085c3280c1b48d5e85bf0e1c2db4009846212b4388816d07b2135c2138479050e1a7c29d8009059e224c2978714859f187c310811d0c0a0b7a004c16d07b218642568231084e0a1c23c862105c20e3c1b5869f09ae14ec034840d09860024230859b07ba0ba427882d90c82019444a889302220d843f0811d059e0e741c581ff0202093a174c4d700d2103438884c30a5e0f742cd8461001214ec21e86210e2a149444a889306c21f841ce838b1952040412782ce85c30f64388842705c216dc2ec8b6f0a5e147a16fc4c30fc20b7c08e42e18606206c1c785b70bb211d216cc5d91c2908c6118842d02da0b641ec42df84020ffa16cc30903d908c60b686190ad60b6427683d90bd21c4437a845d04de174c6238dfd04620194063816685b312b4314862b0ad612ec0b683d908ce170c261861905b20fdc2ae82f9110e1f4c62584f10bd609bc62386390b6e063c0d38111070e0a9404c878f04690b6638886f508ba01a40a08c4704de174c0d984be85a71274045840c859f188430f8214858f015c429863c852f11042ba428b8a760b1a136c02d0e2d084626b849d03370a34206416d8b3e160c28e84ad0b3e160c214819b02d907be2af855b0025066e0cd81d683831cf41c0419b8b2a066a0dcc35f0819066e23d8bf508b61a7a0b6c4290b3e186c2c184ad07fa07bc0dc816d0516066a0b6c59f0c3607bc1fe8583095a10a40dc816d03372dbc1fb416d8b3e186c2c181ef0e7a1864256842903721c3c27683fd0d3e14740eb86270c4a130c13682f1042a05b433a85ff0da200b4194882b02021ea4171416d8e7a1c3c5e182810a5605b42ef850f1bf905b626182f1046a085414c873d0e1e2f0c14084ed0d3e147425681d70b2a13c40cd821102da1f8c3f287e70f8a213c3d388930c220f6c194871d0d82137c0808051049e07043c142118d3e080416683a10d7105b6256816d07b6289c428884f0f4e225c26e84e10d820b3c38e416d898608d410a84ad0b3e0ca417181030202093c11f821102f60e840b68a271ca61372136c2990e7a1864387852b09da1a7c28e81d70c4e18942ca84c304da11d40eb84c31afe14bc14b426d8cea17fc3688d1305b106e61fe869f0a3a1cf40eb86270c4a135c261861905ca1c2418183f705160b4c33486750bfe0b643f387a704da13c40dc817e85b30b8416d80ff065109b60cd86750516189c31285950da213d410a832905be))) (q (q (ReplayFast.packedGroup 6 0x4412e89850d1a21c453180850bc2038c45582d683531a3443d883b10e2298c43c885f087a128c071833702461d840618161023e050c1a4826507661a84318862f0ce606a2091c5410a7e1c4c350821f0486161c0a34085996a0f4423d801104ba00542f780ff0be625940f686f5010a26140bb8733072e345c13282f30509021625184f31a79004600a80ff0be611ec2f7896508ea07b41418eb3130a128c00889910dda000c373898f05e60152008c0ff0be611ec00a81ed08ea0a0c759898512ca1a3443980111b1e021201cc87114c614ec2798034802311ec07f85f3002a07b423a82831d662614346887b107621c45318873150e128c276803902c205ac2be842f024600444c786f9036a186433f8ad6824707b423d817109da11d414183110682048c51b8b1d0cd228ba091c47b01c6263c38b86db0df100e623d80ff0be600540f6847505063acc4c2868d10e625940918352802b11d401c80150bbe262a075c74710360c1c51b8eb908a236746b78cf1069d005617280ff0be611ec2f780e308ea075400a898509461a3421e887310f221c4543880314c6036450e86e70bc22cc45f98797049e09543b587fd00860eec1dc8359073d02760718b3117e61e5c17740158d3207b400a881b060a3ae437385e1008307b439f847b02ee03fc2f98475096a06cc75e8d530b1a11140098c270a6e09dc2f18cdf09420c4413a401583da00e407f869908f605dc17285f30bde263c06c88871112210c54c885f0dae126c02585e1002a000c6ff866b0762318200ac69901fe07b423d85f305ca03644438a990dae126c0bb8c4d1302012c2f082511102298c23a80150082360422b404184a205dc23d80e30e4a2ef42c98053068a0cfc0e7869103a2311424780bd1a55005623a81ed00b22e5413e822d002a160424885c1035d005607f81ed08f605dc02585e101c62da400a8cde807317bc23a81ed013a00e40bb816b02e20d1c19e8343130a0104501838117d228dc0994039813a17bc23a81ed007226140f88041152a0c4423a81ed0506261417280ff0be611ec071868d10e621c45438a6301d637f440d86190df6263a075c47503da0a0c5f486690d061c5c2f0404181fe17cc23d84a300820b940f6825d0d1a10f44398879150e200c06c83bb10360dac1bb89810a5603aa0f8c0ff0be611ec251804105ca1a344398879150e200c0f8825d087a0eec1b583771302036438580eb891203ac24041f183da2594091c73d010b00044c740398bde11ec23a81ed007209dc0e781f1031e021463c82c70896337c091825c858f01fc0418a28824707b423a827700fe020c17280ff0be611ec39f833f131e33940e8862d0cd2000c6438bcf0762015201cc2e501fe17cc23d85ef03da00e439f8747131e097431686fb110e2a6436b8c4d093604564c0805304a23a2201cc09d008203fc2f985ef12ca11d40f682c708960a0c0918311002615640ae85e100720b3c2c7890d085e11442f1881b06ee263c08a83ba859f0b9423d80e309da113c02c898f1d561ad201cc49b007103665e9898e813b11d40f68e9501b20274132828306860b3a16bc6e900050b3e2f782e508f6097414280ff0be60b1c4c284a3087a0ecc3748e18858f03fc02984b516d10a8e24d80530b190a1607f85f308f6263c31686fb110e222454c885f0dae1a34351849b130a10bc029859084f30a142fa828304f21ada142c685007909e6224803c84d705ac501423188b6127c2778b2108e506ce39f8aa10b2503fe1af8474803f11d40f6844b18c60c34274801e816317ac13c86b480f304240af406b8a26145403240678ba633ea010c4b50a961632004c0090c32008405880ff0b0601ac25680ff085a18a431585c300ce0ff423d84c303ae14bc18f81b309f2047444a807905ee286c3c38a9704d619dc2a2824e8433126c49841b381fe160c01080090162019c30c854b03660862112cd2108a201d210cc7470ba62dc40b48cfb02de31dc31c868b072106ce00480670a9603fc2c180210162186428a8be508a6174c5b88cfb1ba605b608484ea822f12d42c640ff8b86019c1fe847b095a03fc1ec85b102ea1a7c0b6845b022d05d6373852e82db0c7c0d941178f16225436587a90c4e1894261816d05c60b6c08b8101042a1b9c0ba81d682db05b40d9c6e703ad03fe37a8021001202c434c85c300ce0ff423d84ad098618642cf86e70d3e075c297831f036605dc10c80ff07d2113c28c416d8f1622540b642198c32084c112821915420b6c1a787c50a6e15c20d9c669054505b62ff8a1a81ff116c16384fb01fe04743f1882705c6181427140b18042002430c861b0ad610b40588e0506062a84097c1b3055102c623d80210c3600242b5842d0dce075c18f806707fa1a7c22d852f0e7e12b423c861f0c42170c261861907ee04bc3e7847502da0a7c03c878b189e1674058416d85b2176455085b90e1e063c433412f8fbe36242cd859d0c0611fa08ec45b189e1e2c2ce86030c020f5c73d40798fc6225403c402183da11ec25d83130b86019c1fe8009095a130c30c80210b060f642d8861b0e761b9c34f86250c4e075c297845b0f161e243f18895102601e4172870f09da2a8435283fd04fe06b444f82af0b4a2d1203cc2dd05b6040407f85ff03fe085438e8543049d019e0048619023a) (ReplayFast.packedGroup 6 0x345a040c011030e0aec2168479098607b41e8840f01060cdc26b8081081a021404683fc810b10f42798bdb111620ec44388171112127422d88750a0a32e42388c711a8a15f429e82a1053e0db4177816507e61e7c133827103f2089a040c08301021a4c04a406d88ea02140dc8011010a0fdc01b847900da178430c81ed01862f5c323842d078a10f4088852f081e0cdc060867302121be4440888b14c620ec57982ef0af1042627982b8818701b401b80850022178414384790a5e186418f8ed90e2d02ce1d6842b1c7206fc25e8498810b00dc0368619002207b415d825d010a05c407f85f3011e191c6378078811f10f4251856712f2117c34683b310e609945438bd506a5021601b825d00220aec036861908ea07b45eb8c6f0bb201e42f980470c6e0fd4221806480f31a3452f8b2e80db004403c82bb12de0944036405f80be02ca036c1ed08ea004403c82bb12de01b44bc81770c32178c042800317ae023c2f98c4d10e62a1c69382b8811f011c2f884470992212c4788bee80533134439887910e22a1c42f8a630df600a4061869c810b178c0088079057607b423a896f00da25e40bb85e1006e0974452852f03aa0cdc2fd866b1c26021404780651c4a0fa42228d550b1617cc24d8c4d16e621cc43c88710a1a2a1c42f8a6317da11f4061cd3f043a0f82047c5e10cd614bc23a81ed0c6e09f411d85f3069231341888a6680db196403640858a6e153427c8be680f311d426b84b50bb20eb4780406d81060204684806c80830c1c5ff4037818611d2008c1ed066e11d44b280ff0be6004401b898b050617ac020899107a21bb4398800307d6012c30c864f0cbe1944099811106220cac009840f0d121aec2178079048e261203cc98f08f6128c2798bdb11160c6c6dd883b03fe040408c404b8e620a0c6918bfb011d010623a8011006e262c2f581ed050603fc025856700f2010433486b702122c02020c07901fe11ec0258041131e11d40088037131607b44b28117010a0c442118a2e822f07b40b58037131611d4787810988ea004401b898b018717ac56c4085931e17ac14189650692030c56c8084818711ec07180c188461c52042c5370a7617ac115801301b6057c2498499021212bc1d58d8100ca0e4470b4079809611ec020898f08ea004401b898b0bd6038c0f686190cbe05c4061888114c62b64115801301b602145178253062207bc03c4085806e262c0088041131e012c0f684750c7e000c32f817102221864141808506920c4406040c3898e263a060c6770cea11ec4b280e3143a3a141798c91063636ec4408b930c1205243c48259014220b2042c47b01fe010402586190be6128c4c782e51105012e23d8041131e11d40088037131617ac0f6828312ca038c4c282c502ee1d1c7598311059e000444987190a6e045a020c71108ea004401b898b0bd607b414180ff0be611ec4b283371946193c35a869f0cd201044c282c502ee03ac75940419e1611ea01bc47b01fe17cc0208037130a012c2f0868d10e2298c07188ab000629dc15c404b88f603fc2f98965006e2614346887b107621cc543843d094622a40f6833707a21b9c4c784f302422fe40158bdb0afa14f431983f2806f11ec0f6817701fe1a644b2808513221b9c4c780370dae126c0254085808211ec4b28085131e03045178669006e030a08ac5d9096a33146ae81cd08d9030e00880ff0be611ec23a86d71c820452060c085131e108c4b2408588f607b40bb804101fe17cc34c801101c61ba439f80031156225454c86d7189a126c4c08523184e24342c9838f1ae1010634c847503da0c4404280c10dce01b42f080630a4e0102060c011010a03fc2f9847b01c611d40ea81ed066e2614251868d087a21e4438887b10be200c531883b01821d84061811f0286059437387a30bc21dbc2ec8b3b0086000c1dd86471a7503064c2847b01c60cdc0918d4e810b03fc2f9847b12ca263c04280c11309021623d81ed02ee0c4407f85f3002211d404286d7189a126c4c080d91b6608ec16c41a98b16115c20e824b0c2d036644280b3818e3542042c98f006e259200ac4b51711004607f85f308f6259423a81ed0bde0054008825d010a17840d4817701660c441a683490e7e09dc06c811588f6126c250811481b3263c23d8ae910e62a1c17980d8816711ec0f681a902ee004412e80850bc2005423a80b30e7e345c132827d04ee2a84151870f0c320ecc217858f0a6e09d2059c47b0022097404285e10bde2594071898f0c5a02cc06ac2f3172502ce23d801104ba17bc4c7862d0166224c5438e84816711ec008825d0bde263c3168965016605246dd40b388f6004412e80850bc2038c38b8673152e259407f85f30bde06a44c7862d035e159c454847503aa07b419b824f01aa216c54380d90df210ec17e80b2835f11ec1098cbd05f606744438c8710861f4c54c836b06ee16a436b89810d8e126c5ca80fd8b120a9206ac0e30e2e19cc54b82550f26093c3e382590c5a051c351843904520bf437d88871116210c54c86d7087603541d885a7190e1b14363837b054203f43bd41a988f6004412e80850bc2005407f85f30bde259407188a908ea07540f689850d1a21cc43c8871150e217c53181a9035e263c38c862d1ae632f45fc8541084208520d4c311035106be23d80ff0be6)) (q (ReplayFast.packedGroup 6 0x2cbc3748286825b01cc076852f006e00441fb82890fd21ba42d8412588f2135c21e83f70c320754216865d08be04cc0928013025a08fc0e7869102c217441cd8001026b1ffc41b8893077210c45798546824b020c1d68125092104b621683f7002609dc0008893025904ce03f80db092604960f7881d1aae20da08bc47902ee12d403c85fb010210b408b83fd023f046411b866682331864109831f00020bcc0948dbb0636224c5c988870a662a5c0a48cbf099a080a040c64d0101045e2068479085a2eb427684f90a9612442c583ad00d903c60ce814681db00dc37386ed0cb901e60bb80790cb902865518a870b9901e639f80950cc2101c0d9407381fe004415d8187014225bc12e85f300e6186403c80e58dd231ba050c07308ea07b40bb873f012a12d4040caa10e7e06cc340840700c901ce2f980110576229423a818712f600dc12e85ef0c3207540f6833712f200f44b780730102126c2608d3d0bc61434014408183da11d401b80e304ba004415d818712f625e419b81d50c3217bc45285f3007a25bc0bb80730102197450d8011057607b419b847503aa186401b85ef030e25ec45285f312f200f44b788951126225c54c8a8710be313434d85e3085e09440508bbd1901020630c84ed00b237ac43e83111b6501ce0f6801105760cdc23a81d50c3200dc2f7825d030e25ec45285f312f200f44b781770cd2020446e8c4d0936178c128806d0142220453180e500b237ac11c822f012a36cc2c0849109260eac0ac837f00e60632072c18712f60296751858a8143094430c86f909da2ef400981cf188a2154613408184ba11d400882bb030e25ec3398979114a00dc07185ef0c3207540f6833710e621e44388aa3150e217c53186f90df6049404086a30c3211d400882bb030e25ec12e8979006e21cc54386f903da0cdc0ea85ef114a00f4049c42f09da21c4531896f02ee25ec3c385370142162a040c21d07c2051c59283750f9216640cf85ae807b10f403c84a30d1a0ecc3398d3d10e614242838a8707c2087437d40378c32004423a81ed01020aec0c3803d0c7e2f5c323864b04ba05c401b80c7079e17cc0478d5112dd00de23a801101020aec0c3803d0c7e097432381ed17ae05c432480370c32178c04980a5014217ca052c5d9008e132474a81f308b2004c1e68b2901d9028604784b512dd024e00882bb12f211d40c381ed02e20974452897b014217cc22b8093011e1284626831112de09d429b83c902e50286023884b180a07cc05283a30b9d024e00882bb12f211d40c381ed02e209742f98457011e31344b78873150e1bec69382e502e60d242a78277002500f60f68475002200dc04082bb030e024c637897b0c9e25e4050865f02e2044401e8651000619dc33a833701ca004c09f82ef01e217cc2f184a108ea004415d81ed05060d2422582e512de140c08b853716b903c601e832f0cbe17ac33481590b9233146ae8c6503ca03b2072c475012619a472040a1895e197c063817101e2333c44884b70b6a05640398a788127024c2f180a100d217ca050c0930bc6004404082bb08ea07b408c865f0142061c4bd864f12f2197c06385eb050618640bc851b091212142da838714f207dc0e680e5021602aa08cc3af08ea004404082bb0232024c2f180370c3207b412e811f00f225ba08fc1770982047c32d865908ae06ca08fc4c102ee384c2ec888504fa08ec72e85bb069207341c3807302b202f407841198126178c00880810576186423a81ed0c7e2f5c12e83cf0be601e4050c05f12dd024e00880810576229423a818712f600dc30c81d503da0cdc23380a10c7e2f5c323825d022205c44bc80290be617c404940a18142004404082bb030e0c7c4bd40a188ea004404082bb030e000c4bd80e303da028412e88ab112a042654c80c1989a02de1af85f2812712e40238093018203dc00980cd026e3a4a050c18712f6038c30c82830c9e25e4517887d1126140c543896f0df60b9475940818b3e004423a83f7051202042f0852f0212193c32f863f085a0c7c0018111098618640ea800105e61d546dd831b11262e4c443814903fa08040ff8717152e1f4c12782590c121e343d5878b03420df405080b68213042421683f70846020408c84790a5e1784008831f023e135a096c4d706a20c4408fc8ab0e320f14256411987ee0424040842d002211d400088930a5e178418f87190e2e14dc3348114821300dc23a81ed0bda1964183810902321cfc2948d1704ee004c5a481591486115a08cc647010200dc08483110bc207b42f68171050e0c1c23c852f0c32135c38b889710be0464597840c823311d40f680470be23a4c0608012821302042f08647000607b400885ed02e20a1c18384790c320d241328bdd1871030606d809389723012040c6e703da00dc2bd847501020a0c32887310265020623a808101861582040c61908f207b423a80370af6020426b842d07a22f6c444885f08b20424132827d0182102c049875f081904260f68475006e15ec08481170186004a08bc16b1c8a036c11d812d02bd04260f68475006e15ec06180131b023912061c6951c81024e02385f1012502060bb873306a204d413b80131a5a347c2c7806d880e115a01bc61908ea07b401b806d0dce02042ab8733012a07d422280c18dda198a04ac27d0476) (ReplayFast.packedGroup 6 0xdc4bc8081003e097436b849b075e020c029805f00f102060c3808112f5020e0f68177000a162c2178bcf0c5a08342f780d91882334c03180bd040e06a203cc0110576061c4bd8025006e25e403c808189da2c1203cc02500220aec0c3897b006e25e41d781ed02ee007c12e86d70936038c03c806301b217bc31686fb179e22042178a6317b2162a03cc23f0106229403284570426162c50e85370a960c7c3c38b05172613fc27e8893042a1f143dd8bcb05b6064426a8ae0803f009401b847500220aec0c3897b12f21b5c24d80e3000a07b41418061003e112c3a381771d660c446a68a2f09da224c6678d670b1a2a1c18780530df608b413080b1029e129c30b406180220aec4b784a3051a17ca01bc011057600140f680ff0be612bc346896f02ee1cfc29184811aa61462012c47500220aec00281ed0bc600dc4bc8025189a17cc5a986d712de126c0bb8a431096033409c80610a3101b600882bb10e2298c0c38a1b12f500964388a6300220aec01b8979030e25ec012805981ca286a01bc5e3006e13e400882bb0dea009402c8873150e0ae472a405988ea03042f1403788ea178c37e8109110d00962f1847500220aec0f68283004a3acc4b7849f008200dc4bc404185063acc4b7818712f61cf46c7835309da0584095869e804b178c00882bb030e25ec012896f093e01044bc831f04ea013629d869e8083178c00882bb004a25bc24f80378a061232012c5e300220aec452818712f6038c0f6801f089605dc2f9831101d612844bc8e4b0df61bf41fc850d143a1b5c13a887310e21f145318bcb05b632745178a97029209242264005802211d40f68619006e01b41418081008201642f982bb12f200144b787471d660254172804d0df6178c49a8886800b016423a80110576061c4bd81ed00da01044bc88a5006e17bc14180810be6038c30c81d5066e128c346887300722a8c54386f90df635cc6a584ed0a12178c039836b06de01e4322800318fe08840128235000a11942124079818e1222039c5a70b5e1664110802480b307b423a806d008200dc2f78619085a01cc02c84d700f20f4437680031bae2f6a03cc1ed08ea01b402080590a5e178426b842d07ee18640088079063e0f1406a407983da11d4036804100b214bc2f084d700e610b401b83f7098617bc30c8011066e000c451883f108e288c4218a631076222421a8715197a1be46b98bf90ad21c5c192832705fd01660f6847500da00dc25a82831d6601643a380951dce05dc0208c730d5e164c332815d0d5a1bb45da404d82ee1304026805f00c901ce23a803700da07b4141808106d61694039874702ee3acc2608095009a01644b8806480e700dc23a806d03da0a0c04085a506d6010403986ed199a12bc03c83d080e707b423a803700da004414180810b4a135c1b58041085a18642f0852f095e0284078864500e503c6063831f09061c6428d8d571125028601b847500da07b414180810b4a12bc05086ab01db14dc052c7f91e01028605081ed08ea00dc036828301021694020823b00b20dac2578483018e0c3a050c1ed08ea01b41418353069605ac2ef8ad9145101061418a370e7a0102040c0470bea34cc11c81f680f308dc267848080e701b4039842d006e16c41fb85ef0c3211d40f685e10a5e028444985df1e022b6411583ab0076004c24980970a6e02f438a81cd14dd01ce1d38c2680db00dc30c801108ea07b4039847901fe103407685e1022e126c036800300f2340c26b406d83da11d407f80ed022e14bc2f0803700e610341fb85ef002202041b585a50b460ec4374842d00da135c00086e9085a126c1fb828908f218640ea833710b6224c59786a30a662bcc3388125049e221c3e387d3028e084c17d819d1bd603f2036c42d093611e430c81d5066e159c08f8133094a1b14036882101421f3442d88930d4604dc0a382131bd50206076852f0bc200dc07f8073081a11e41fb85ef0c32004423a81d503da0cdc09686c50102135c21e86e9085a04642998af3014a216c59781250d4619c4443824f10861f1c07885ae814b2a8c0524119912a224c42180a5950e0a742d740818bf6045c24d80ed0a5e178401b80ff00e611e41fb85ef0c32004423a81ed02ee0204216811f0bc604cc0368119014a37ac449858b150e349c2a541338aa23bb2052c081085a05dc2fd847900da04646f580a4823f020421685fb023e11e2096c0ed0a5e178401b80ff00e6103400883f7051211e42f7861908ea07540f685a7107e288c5518a631112216c299812509ae02042168133103d049623c83f709860cdc21e86a30dd210b465e8d7317f20f8208bc1170dd201cc07f840d08f207b423a8037022e020426b843d002203b42f086191d06000a040c177096a020403c4117822e1b14076852f0bc200dc07f8073081a11e41fb85ef0c32004423a81ed085a19740508893024a04b4128806d02660dac09b8511063e1c6426c8dba826f094425a8177177a162c24180130a6e09dc0e7871902b60c440e880bc82671b142d38a23111204a2096c5e308b60ae2092c42d08f2049426b411781da14bc2f0803701fe01cc206847907ee17bc008847503da045c26b812d085a049609285c7095e0ff2096c07301fe103423c81ed08ea004401b85ef07ee03b42f0852f022e135c30c812d10b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1423a800300122ddc01e402183da11d400280251d721cfc0bb802080bf01442f0801f005211e4206843d00221ba400180091d0501562608d53090101463738028807b007c206801107ee0a2451c85ee805300a400f842d08f20fdc0f682f3007a0f64028805f1112015431a806102ee1ccc376800303fa0c6c1b3822680c3007c23c842d005200f41ec81ed00be015431a847501860fdc000883707a21034261833709ae13cc04685e305a607ec042405f8dda0cc202ac01f00a211d42ec80c3000a015426b8bbb0055015600f83d1081a07b419b808d0bc6116c279843d11021f7c44387d3102e0fdc000883705e6130c24e856f1a8a11ac2be814d07e5014623a85d9000a309201ec01f07ee10b423c862d0eaa2224427840d0b3e0bcc01483d103da00f45e8839504ca135c0bb87330dda0d4400180dd062228b446b820100a236ea01ec01f07ee10b423c862d0eaa22043ef8887108610342cf82f300520f4426180110dda000c2d88c7f1146235c3368b25032a0dbc1eb8dbb05660c746c4846305d500a600f842d08f200441fb82890986001423a85e10a5e00a42b3803d0cd20a1c339867100aa17bc316831f00020bcc0948dbb11262e4c03c888680b3343c2e581cd005501562ec80550c2e185416c8d0f0415015602c8dd300aa0b645ca40598b7e069c687802a80ab130424282d9018e221201ec5e1003e10b41fb842314360042015c4b500a600aa01bc537096a00ae00a846c805314bc2f0801f085a11e400883f703da11d426b80290056150429f803704b2108c299403783da007c1fb842d0bc2135c23a80110a5e00a4015803708f2103421e84c3007a1424283822905f618d45e7403d83da007c1fb842d0bc2135c23a80110a5e0cdc014802b006e11e4206843d098607545d186330c6a08a417e8bf91a9a2224440885f14c6048a01bc53b05720a1a015c479081a135c21e842d098600dc0158507007a08a417d8635063e2e4a01ec47909ae10b4211803c808319cc1c4403d8a662bcc1c48714805700dc2bc8aad106e20d43398671150e298c01586f915e608f201bcbf90a120d6a014c4d7085a00a417e8bf9022637b2014c4d7085a11e42618337005215b42a0853f05de19cc192887d0c6618d41f9402989ae10b423c8337006e00f444a8893112e22644008a8710be00ac41d8479081a135c21e84c303aa00a42ba403d8a662bcc38a867105dd00de21683370ae60bcc37e85ad110219cc3388a6315e60bba014c437045208d428183f30eda1f243fb806f008609cc1ab862d0ebd007e020825d007a178c00f8011057600dc4bc82f705ea11d40c3897b114a07540f6833700aa142c28186f706be17cc626802910f219cc42f83e101261a8a02ac475016e010412e803d0bc6004415d803712f211d40c3897b063e229462684a104ea21cc4388d3d0a6e2a1c53185ef145e34fc33482b7022a25ba020c03d0bc6007c00882bb006e25e417b847505ca229400281ed05063acc4b7849f0a0609e42f980410bde0ddc34680f310e61b141bc80b4808307b400882bb08ea061c4bd803712f200f42f1801f05ca0a0c759800504f2177c4b7850300820bd4147831f114a038c7878e450276055c5b88b011ba61adc2d083bf0cd2000c1d58a1b10fa18a40178895023a13aa020c6851dde1ada01ec0110576061c4bd831f007a007c17281ed08ea0a0c75980610bbe004415d818712f609d429b84af014900f600884750576061c4bd831f003e0b9400281ed007a25bc0208a2f0f0e19a4637853709820d7c12881150922124c03683ab01b60dfc13b81a319fe2e5430b84a7184d010600882bb007a25bc26081ed02ee097400f803712f20bdc23a818712f60b940ea88951126210c54c8a8706be09440368ae904ee073c1a482611c8231142f7887f0c5a13b46b3836b07260fa4039403d88ea00f444a8a990d1a02da01ec25d003e004415d803712f20bdc17a8475030e25ec45281d503da0cdc69f8af301fe1e1c04e82cb0be614dc15b84af0922128c543839b026900de00882bb007a061c4bd803710e2298c02c403d88ea004415d81ed000a007c172802500c2010201bc03700220aec0f68475000a007c172802512de2d4c2f140258e7e345c387827d1541007e012805f0bde007c23a80110576061c4bd81d503da0d7c2f9805504ba00f4637405580be17bc00882bb004a25bc23a818712f607b4002801f01020d7c2f9868d10f620ec251866905061adc0e0842f12f2207402a82b90005009623a80110576061c0f68005003e19a40408b75004a31bc26082511a1e01b2040c4750bbe017c2f7801f00220aec4528475030e25ec07181d503da097463786730ce217942f9803d0ace1ba44bc862d0df6221c4408a630fbe287418f8bcb0f0e01e60a482590876040c26c837b0f1501b60298e88807b0cdc4b786e9114a25e4316803c80bf11d42ec8025003e004415d88a508ea061c4bd80e3000a07b419b82df177602f402f825d18de19cc374806905b225e42db85f31aa20e3c4b7806509461a34088817110e221ec0478a63107618cc31a8af305fd017e012800505be11d45dd80bd003e19a400882bb03da0a0c35a87470e7a01844bc86d710e62a1c37e84ed02cd007e036847500220aec36b801f12de128c05b401f88ea02dc00882bb004a) (ReplayFast.packedGroup 6 0xa601f8303004a148c5918657146e19540658163036e0aba010c03f00220004753804c80230044075802880231ba4373869f00860ff422d84d709de12b401284f108f6130c0eb853b002211e406c80a117ea224c44d81030202166c2ce87e109ba077c1ed81c5001d0046010803f002200a2050c4ef0a76065c68e8b3a80431ba437380430b6212b41ec81d700860ff426b802509e211ec261869f09de116c29d85c300421e2c3c286770cea209c27b8ca903be137426f83dd02060404007838d03860612021c6e7008600a401f804d00231cf4181864f0e1e009465781bb16e206ac008802e80870134374869f0d320094021895912ae258c4ad894d12a614ec2ca845b17e9010e06082c100850176019801a808726144c48043130e260429d84ef08b62d4c5cf88450aee19d4016880b00b900a63738469004b05d401280010dce00fc39e830315ce29c40988153146e1c3c15481ad1542035c014402580020284062804d0dd212b401284d700021b9c0eb851d01ba0f6423c8b8f08190316026803f00021ba400485b10dce009426b847907b2075c14383fd0afe035c206404d8dce013204fc171018a03da026c04d048a027c0508000813f01344c881450d3e000401f804d019a278407c89c7013e116c2778b8503ba377a07ccb390001013602680010612033401f80330dd2006c36b887114c6036434f40f1930a0b044ab40e58a6e124203bc2cd11550136066803f009a1ba41e1889515320004181803316de0552026c0cd007e000401986e9009a006c36b88731546387404080e50d3d0136374803f000200cc18180cd1c9a063c078804d112a210c54c86d70d1a0d9403b8b34809b013432040f193b23aec3b38ab9166903ae698803e81cb21c4531839881bb00fc303807c81b3190429d876681ab270425089b0819b0094000803f0e7e02da012c0250001031e4e084a106be26c2012c03f06060092060c2c1132102f6160895c816f05dc2d940258c860092059c9bf198222aa025c539009502860a08659061500fe373803e8127010c15f8092810719ec5c64061987a1032021c981093e261201fc6e9007e018402180a105a6028401f80610d3e12ec041804303ae0ff422d84d709de14ec25684c30c9e2dc41b58471062a204c53187df0f861fbc38d84f703be1b0c33b867505290286021803f00c202cc34f80830086193c01f80611b4e139c6df8b7106d6028405ac45b14ee13bc5a540b38116006a021c03f0086135c03083fd0d3e16c422d81d70a761b62021c0431b4d02c62ca86270165017643d883b10e629a4277849f0c1e0a5a021c05d007e26640308995093e010c36b887114c60cca02ec0b100ba2d4c02181da816706642d440b180ba010c03089811592225454c868d0592269c1af895280bb00fc02e40438162150403080b5132a127c4ce8083007e018402184c5112a2a641468054808725f44cd89950cd200b43b582c11a02010c2ef835f0b9201540598992816b0f2c05a803f098a225454c805106be017a05ac0b10a8217dc030803f010636e424f8669005a1dac15f82c900a2010c2ef828d0b92017c4bf80b3873621e41bb8762816300fc050c05d1331027629783170e2d024e4ca849f1331017615f8984807f1ba4041805d007e018429780830b861a7c25683fd07b200240b48a39081900fe37484e70106369c02e80010d3e01840b4803f057e261c4c0898912fe116c2ca84a10cfa03cc73682750dae063c26880ad10e621c41578aa30f8a298c1728b13158e131202ec00100ba0cea041c083012612ea041c083012b0d7c505409381060d7c352408d8a961242042ca99010a36e2041c6e9010502166268e66810717dc2e28535010618343358061010a12ec5bd8315112a225c3ed885f00122cfc27885c308f60234047c1b1000102362ec80b318ca38b2042c08d0cd601840428995189a023c43840858cd60afc4c08ce11899020e0308083010a00240eb83fd0b460f6414388a3107e023e53184c4810b038c0428dbf189a02367338992810b21cc5518e3510e2298c4398aa315ee19ac4558df904ae30a2041c06108f23b1c4fc899f118e26c44e089e5189a12841bb859510e621c45518a6301062c6c5bd86270cee1a7c22d831910da0852041ce61138102064bf898b1312095c4c0406f83061522030c06103d901b61b588a280c32ce4028405f857e041c4c2405589762664346899280a31a9450584ba809714f412c402188f61c4429785c315d5007e3938169081900462eb83a90535001627c8864800311d40f6802105060014000873107d6177c025400181fe11d40f68021000a000414185df007a000e61d83fb182e1682000c1ed08ea0014010803d003e002429785e101fe0044000838104d6000a000c31f09ae177c14183f70e7a10b400082f31b762b0c5c9866901f214dc35b8ee90b9213ac2028c16800700442f0801f063e07b423a8005004200f426b85df000614bc07f828307ee0a241c086bd1bfa2a541a9866914062d0c2018d81080a05740ab8c270dea13ac2f1826f0a76116c2ca8ae0807b177c1418ee716ea091c5018b5f0aaa338a014c73d067a367419a870f1dfe35ba000c0011659008623a835f003e00a4028805f09ae14bc01084b5000a07b40bb873f08ea009475c881b00aa178c6a986e9003e)) (q (ReplayFast.packedGroup 6 0x42401d80a7055a17640a08b7f036228d409f813508160d8c0328d210a6209f468d834a80770004001818f01d20754071807d00ba055443c88711006298c01d80dd022e03e4066812d01d604dc5f98a970f2e151c1dd403b8002000c0c7807d02aa21c453188730efe2a1c02e80e901c6042c008c2b900ed000e0018da700220004505803b0bbe017c25a803f01fa20c404b889301da0cca01dc0010bbe35e40778645008d00460018da709ce041c00080951416005c0498831007619a4008403b8002177c6628b97017600ec08a82aa8077177c01d86bb0d6609fc05f80ca80773bbc22a40119d0228ba001c00101c6000c1228033009200b4008874702ee12d407a4011800200cc01d85d3032a05d40418aef0ca204ec008403b8002000c078802d048a0cdc071800d00ba1b5c4398871006a00e45438a630a7e0ae4073402d81820b040804003800203ec06b8129007a017400189e1020a27ac09289f3136e377c51240038bbe000c06d803b14061722001c00101ae02ac07d81d500060374080811701f20334096868d016a09d443c8871057214dc2a0880314c6044424c8a1b005a0e6c3b58b80815700040e68f028007000407d828301ae177c00181710156280c0098cc51c16343c0e780bb14f20aac0d6833f041e3392055c0e301560eac66284990cd214dc2af8253029226ea055c001017602ac06f818b9c9605820b8c5df15b100f601e817082bb282c0ae81639a8e0afc0b1415d80020c342fa83a481fb0604000405f81fa0afc0804017802e282a02aca9900be0152095c0971cdd005e00b800081eb03d406d823304f60d4c1a882e51a420c440f08c728253000425a81771dce071c094815d066a3484228841918e504a60008225038d00e60718038806b21c453180350f0e04a203ec001095e01f46928409194d039e0a787b9036a1bec095850301ce141c17a8bf3116a062a0cec8310001019e00085d301f6019c1028d950356197c32883ee832f000434185d3198a39cc0a081b1119a030c32f8c65049a357a0c5c215065209b20c4cba7100d060e0c186f882df3c040d88c64815305dc2a584b50152162c6f184ea82db2c7c000413f80022f5c18081e6821721cc534819714a2067203fc3c7000101ee30c818880cf000407d85d30e6201fc255402181f6174c2a5868b00f6019c275810b0cbd004600085d30b6e374c6ca80fb15b20a6c34580211602004409f855f09d5019e2e985b7032a1d1c033854f02de05b463b806481f700040a081b104d2240432f407f83a601fc31d81c915e9020e2e98195009f03ec0c58082809b1cc4027804c834f07540cf8a1b0101067e0b4814f18aa319c7198d7b033d020604083c2814b1e5c15b4097829e2a8c54386fb17820bb44c9899b0e4e265203dc7470d160f9c22884010b1e05bc67d403d8002177c03d84af007a032405280971c72096a0d1c9751379068653081e8817f0004322867b0bbe08ac56c8b97198a004c05f89a482af13e40ab419f86ee01ca054c4b502ee02a40bf411d8aa6140203bc1b51b6e364c08e80e700ee10520ceca9901c603a40b583c913b506662f284b0832f22d44e383c9138106567088000808f000422984c91c1e011c72783d30816032a077c00108a617742648047061a1b5419c83a3032a02ec0774195940634bc009416d80d6153c0b6419188362f6c4cc40d581aa06120c7c0330001063600084c1019205dc07b81810091062622d852c830f15f429e83f2830b231c01489c0803300644ed4183883604c2006c00d000105fe0bb84b501e905e645483c9131505d624a800082e714343d94171800203243a8851b0a2e3a420b5c4f3051505a614c800082cf18cc21c8ba282cb1ccc2a984a904a2124475e8013087e367a0a1c323028500ae2ec835f065e00aa0b1c97f094226020b0cbdb0df213e44dd415f958222d20adc4f90df222043e184de82b30bdc27f86fc82a72b64430873102a50246341872f08a60244111872082af13cc4dd414d8aa628cc0a641538c7615ec2b08d62829b179c1194149935e1c520a3c4b516b200ec01241458ba603ec31f8e0d0312311a0a1c5450e31004600882e0827f004417840b9802202e209dc0110ac904e6008825e81d30044074413780223afa006c011001904d6008870282630044683412d802234d2095c011175504a60088e9c824b004445d4123802219e208fc0110b0504760088824823300446cd4117802232ca08ac0111b45044e00888ce822300444f841098022117a083c01108b90406008898e81ff004421640fd8022268a07cc011138903ae00889f681bb00444ef40d9802227fa066c0111369032e0088664818b00444f440c180222582027c5df0d06156414186bb0456013a05bc5531749000e30c8003029d02862ef8619029e19ec5ba405988a63222026c6830e6205fa021c3f30af900a607180290dad00fe33d85df00b100a60038872804b152c249401f8a961402008c6e70a5e009401f80110e7e000400f80b6804306ec0178b70803f008400f864f007e004439f86e71d722a84227828102de16141a58d6f06690086008803f003e193c28c84510e7e1c3c2e98da50d7a014c1a1834e803f0044000801f007e1cfc01280b6803f0044000869f0dd2008425685b100120f6401483fd0b86116c3c4883f003d) (ReplayFast.packedGroup 6 0x2cac3c980d2803300f4001800d07fa006427c83d9051a169403086f9110e210c01f88a3095900fe02d8047007d0186001804700b6047c01fc03f00a1017e001803d07fa13e4554405b800600640068047097604e400483d900ca066a023c05f029a00f4001805b001a0ff400c84f900be0a342d282d5008e205c44386ff05ca0a340e380490e8e3acc0bb817f04f60d3406d833480bf00f4001804700320f6400683fd09ae018402f840c80c300f400184d7008e11ec00683fd003213e422d83d9187a218425685b103ae14bc35380050a76094c44082930522300c33b867514c60f74579800e80b7000c01e8047001a0ff400c84f908b6126c02c8747051a05340bb85a500b602b423b8817110e1bfc1728eb3069a071c13d80491b9208ca02dc177051a03dc094804880b3000c006821107f9011e01e8003023e011c050867b0c321d1c02c80490dda075c23d8019001a0ff40bf805b01b606fc119868f0ba235d46d28cff08a2098a023c003023e1bb429781d7001a0ff400c84d7008e0182032c003007a0ff426b805f82c22ac430740198006006425d83d9001a0a342d282b9001216c4026401980be152c3a38177096a01d42c6845100d600641408eb280bf00f4001800d051a169426b83d907fa188c15c84ac80bb01b400b405b807a1d1c0bb817f019e036c59582330fb209ec543848b06a5015601e80430a161434114404d807a2c4420d4047800600f402183d90c1e127440b816a8087000c261403d800603fa01dc4f900f61be201cc545064e1c62000c09f000100ce72c8000805b1d44000402981720002013c10d00010096044800080473654000401b8282000200ccd210001005e6538000802b2dfc000401185520002003c1ab0001000e0038a0b000e017c00080111c1e0ab40d88015002e000400183d109f2123436b82e510e60ac45348ed6802f005400384a11cce351a00ac0071b7d00460038a0b000e000c1e8805f06be005430686530c5a005c00881831a8e0214443401780020d7c003805f002a1834329862d0302005a00ac00706be017c00186ed029e005c00c815d00290066000835f000e017c0a780170bee03242608d51090a121c3f584ed06d60b9437f8887108637fc4518e64802f001c02f800307a2064402a88868023001c36b8873150e000c1e881851b8e00440984015800e04aa008cd430345001e003802d00020044003800307a2005c019803b007a116c27c84a1002a1ccc0bb8019170e12341b582e5027a1cac2de4019802a053400140158002001c00b803b006600f4250800307a213e422d8011066e03c403380150d1a2e1c090843d031612341b9887b004e14f431a82f71076010a00bc1750023001c016800700060f44006818f007600f427c84a10022005469e8af08023000c0a68001001a001c19b800307a200cc078803b0022006c1188699004600a2003c19d0002001c06b807d00060f4400b80c501f20334358845b065a037200bc00101ae001c03e833700061ac4008c00307a2006c0ab815501aa062c0918d3d10e621ec3198635003222fc4d68a87107610f40908173030d001e00080d7009a000e0038a0b000220c4008800706be000c0b188dc8007001c02f80030c1a0d7c329862d002221cc543809703060ae2008c017000f0004008800d000e000c1228033002a009401d803d189a00e40008049096a02a404f8513006900f64a882c112fd00ee6da895280730054016817907920b044504035800234840978064804b00040168245066e038c078805d0dae21cc438803514d22a1c531815f0149005605e898a802700040bb85f919a212d404f808917ae0e12008c0010006001c01983d5009200440bb84b5002a05fc07b808901b604cc0008013145238dc46882a706910046006800301d2001c19b80e3031e006c0aa887310e22a1c3bf8a63005a03c401c8010800f000400180d7007a00ec0bb802501c6001c08980d90202045c06280f9025a03ac066828f0942313413a887310e22a8c3e28a63023214cc54b82b908b6050c1b980f310da093c268821505c6085c5e540258002035c2ec814116fe06c4632813f026a102c2988d1b1d2d001e00080d7007a00ec25a80070bb205ba003c00102d2035c01e81d50006001c4f589c7136e377c4fc862d094231344418d3d10e60bdc2858aa300e5001e000800301ae00f40ea80e3004a1b5c4398871154629a45438a63000e06841e482b9016602046db8173033e286a003c001007a035c00180250dae21cc5518a8710e2298c53480e3118e270400381730572069c6db40258002000c06b803b096a00f40ea8337018e011c44a8893112e210c543885f00b6152c0468025057208641d583ad1b6e004c1bf82e5034a072c0708dbc80b7016c69384a10c5a26b202dc1690f4a06844d389bd0c5a1be437d82f709fa01cc1d8869b0d4619cc1f04047800200f400180c701ae038c02380b30bb6128461c897e808f00040718003007a031c3cb80d70bf6011c25088b1135a25fc316828f063e286c15c8143000a349c020859906f622043de81030fbe016c1714047807612d40718003007a031c3cb81d5116a33044c089bd0e3228bc54b828f0c5a14dc15c8143008201c43da8047110e210c3ed817d12120ad2023cd610df2056427e8228807b03f401dc0010006))) (q (q (ReplayFast.packedGroup 5 0x442338069081a30b40188b6c8023000401e8043000e0064001800f001216c41ec852f08f6075c1438c39063e224c168887d160e2a1c1ae83ed1b6e358417b805710120f7c2088b6c801f000400184ac800f000401e8009000615aa000c6ed002a014400d8037002a012400784b500022f5c00d8029006e004c00a8049001e12d40bb817f0002036c64b8035004a00740038033002200bc6e984030e4a185c1048052804b018c06d8c97004a35d41f18520802700540248013001d00de00785d7096100a603f800e803700f400c800308f6075c00784d7057213cc29d8787112a224c44c8817150e20ec00d840d10ea00a41fe401b800600f400785d700d20ff4169803a801f1bb40018043007a00640eb83d90c5a005427885fb001a0ff400d840d0b4a0ae422d84f91a4e008c58c888711021b1c2cb859902a207ac42188170fbe150c2a28cf718ae11dc1278071001e026c05782150f82059c63e871305c5006e00c8003007a075c00683fd07b218b400d8d271102298c23d803f0f0e135c29b85008037000c00681d7003200f400183fd07b218b400f83a909ae352c4408a6308f61e1c25c80e4802b1bb4004803d000600e400d813f097614bc23d808f0bb2075c01b82b9002a34dc58b84d70cd217240cc8c64802b00e400d8bd7002a17641c38d0f0c2a093430981bc8073000c00c8043007a0ae41ec81d7006e17ec02383fd08b6349c443888114c61f7c23d852f0b860c7c01f853314361e1c4f18039152e010403c87bd17960b8c17a8202808f000c15c83d903ae11ec01f80fd09ad00fe00c803d08de043a01bc019007a000c30c862d00360f62011c003007a00641ec83fd0b4a13e458740218afa046c29e82ee8033002400184788013003400c85d30012008434184ab012239cc0118c65011e0622010c003001a0084297803f0032174c146802303ae002425d803700bd00fe00480190ba6051a004c00900320084430819700a1002601e8003004212ec006813900120ff426b85030df2220453181d7007e00642e98021020e0034023863b15b22c045c68e730d762bfc0f18c64808f00f4001800d004212ec09c800907fa135c28186f91102298c0eb8c6d007f19a404e4021807e0534010813b007e051400c4021801a00642e9803f051a008c0ca806b0572008201fc0030032174c0a98003007a00341fe84d70a0600642e9803f00b2011c6a58887102e0b541b58cb10275011e00180190ba606540278008807f000c01e801901f6174c0eb800d07fa140c34582b9095a002423d852f063e352c43e8887110219a433a86770fb6298c6508b8d15e6008c0df82550132) (ReplayFast.packedGroup 4 0x116c337835f097213c4058819307ae021c0ad84970096033c0514005802600f40008003000e00541fe85b1000a000c2e140158006005425d8017003700040098043000e00f4001800b081a16c41ec801b09ae12a42a98491009a0eac1b5837506de009c240817b172a084c1eb8d7d08f5006e0008013007a006400185b107b213cc00d8b0e802f00040058003003200f400985b107b2005c05b836b09ae13cc58740158006003c0038015110e210c02e83d880370dac00b40158006006401e801300160f6408784d7016e0632009c3d100150046388800b800200240018007007a075c143847b0a5e002c00883fd09f20b0a008c0090002001c01e8003002214bc0eb82870016094c03f84d6802300240018001000e00f400780190b620f64005852f08f6075c1438c39063e0b4443e84d3160d002e0048001000600f400c8007001e010c008852f08f6075c14385c318720c7c44a8893112e21f43ed8a8710be1e945f682e505ee004c1fe8055189e142c1f28235100a05b42788015081a2db40f5847d08660f7c12c860b0b3a002c06881d91655005601e800700060004004852f03ae0a1c23d831f10fa004c1fe8503003e135a009c009000200f4001800f0086006400381d7050e11ec18f8c3911262a1c5f682f70f4a225c42f852f10fa)) (q (ReplayFast.packedGroup 3 0x13b427c802d07f900160458001800e00f400c8003002600040058009000a16c4008840d072a008c26b8165003612ea008c001007a004c00c8007001e0044021800307b2005c1fe84f9036a221c4218c7f000a222442f847d0436213c51882410b622c3c1b88ba307e22234440845b075e0edc2098201002a0114037880d0296170c0514015801e00f40218019002614f40934005802600f4000800f0032000c005801507fa0f6427c81b5110e210c12b840d000a047426b400580020064001800f0016001c01e8013008600541fe83d909f206d4443884304ae10341d480050d8616c4587837118fe2c6c44087c3111a) (q (ReplayFast.packedGroup 2 0xe5421784d7001a005425d8b3f09e2030c01540158016154c0fa4009801e00640018005000219a4336866f001a11ec00484bb057a13c42ec808f198a28d2004c0090016004400283370d62000c0078019007a004c1fe8b51111620ec4438817000a103400084d705a610f443a80211971004601e80130006) (ReplayFast.packedGroup 0 0x1c00c800f007a004c005800300220014206800116a2222442f80091746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h91 h107 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u29 Z1022 29),(R u70 Z1941 70),Z2706⟩,⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R (R Z2164 u105 105) u122 122),Z2836⟩,⟨⟨(R u29 Z596 29),Z3970,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1519,Z2340,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z4066 u91 91),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1721,Z2464,Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3732,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u71 Z1993 71),Z2757⟩,⟨⟨(R u1 Z386 1),Z3905,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u28 Z1283 28),Z2237,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3990,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u29 Z1549 29),Z2366,(R Z3262 u123 123)⟩,⟨⟨Z868,Z4099,Z868,Z868⟩,(R u107 Z1774 107),Z2547,Z3470⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,(R u7 Z1113 7),Z2034,Z2781⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,(R u28 Z1384 28),(R u76 Z2262 76),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1623,Z2392,Z3307⟩,⟨⟨Z899,Z4119,Z899,Z899⟩,Z1836,(R u115 Z2626 115),Z3524⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z2802⟩,⟨⟨(R u76 Z555 76),Z3948,(R u76 Z555 76),(R u76 Z555 76)⟩,(R (R u29 Z1453 29) u61 61),(R Z2300 u61 61),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,Z1661,(R u107 Z2425 107),Z3333⟩,⟨⟨(R Z974 u52 52),Z4146,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1875 u5 5),(R u115 Z2681 115),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,(R u70 Z1949 70),Z2713⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),(R (R Z2168 u105 105) u122 122),Z2840⟩,⟨⟨Z610,Z3974,Z610,Z610⟩,Z1525,Z2345,(R u125 Z3194 125)⟩,⟨⟨(R u65 Z824 65),(R Z4072 u91 91),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,Z2482,Z3408⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3739,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u71 Z2002 71),Z2761⟩,⟨⟨(R u65 Z405 65),(R Z3909 u91 91),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u107 Z2250 107),Z2893⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1559,Z2371,Z3295⟩,⟨⟨Z876,Z4104,Z876,Z876⟩,(R u115 (R u107 Z1780 107) 115),(R (R Z2563 u52 52) u58 58),Z3483⟩⟩,⟨⟨⟨Z190,Z3801,Z190,Z190⟩,(R u7 Z1126 7),Z2043,Z2785⟩,⟨⟨(R u76 Z463 76),Z3932,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u28 Z1393 28),(R u76 Z2267 76),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1634 u92 92),(R Z2407 u43 43),Z3311⟩,⟨⟨(R Z924 u51 51),Z4132,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1846,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3546⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3839,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1170,Z2121,Z2806⟩,⟨⟨(R u76 Z566 76),Z3954,(R u76 Z566 76),(R u76 Z566 76)⟩,(R u29 Z1483 29),(R u125 Z2318 125),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z768,Z4051,Z768,Z768⟩,(R (R Z1687 u105 105) u113 113),Z2436,Z3341⟩,⟨⟨Z984,Z4151,Z984,Z984⟩,Z1905,Z2685,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1056 u69 69) u93 93),(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3881,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1231 57),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u115 Z2845 115)⟩,⟨⟨Z633,Z3978,Z633,Z633⟩,Z1534,Z2356,Z3211⟩,⟨⟨Z847,(R Z4076 u91 91),Z847,Z847⟩,Z1741,Z2486,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),Z2016,Z2766⟩,⟨⟨Z431,Z3915,Z431,Z431⟩,(R (R Z1321 u92 92) u122 122),(R u107 Z2254 107),Z2900⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1582 u91 91) u93 93),Z2379,Z3299⟩,⟨⟨Z886,Z4109,Z886,Z886⟩,Z1810,Z2579,Z3495⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3808,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z2051,Z2791⟩,⟨⟨Z486,Z3936,Z486,Z486⟩,(R u29 Z1433 29),Z2280,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z717 71),Z4036,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1638 u92 92),(R u107 Z2413 107),Z3316⟩,⟨⟨(R u115 Z937 115),Z4137,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1850,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3564⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1181,(R Z2138 u58 58),Z2814⟩,⟨⟨(R (R u76 Z576 76) u92 92),Z3958,(R (R u76 Z576 76) u92 92),(R (R u76 Z576 76) u92 92)⟩,(R u29 Z1487 29),Z2331,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u76 Z777 76),Z4056,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1701,Z2444,Z3372⟩,⟨⟨(R Z999 u92 92),Z4160,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u6 Z1918 6),Z2689,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R u7 Z1977 7),Z2753⟩,⟨⟨Z368,Z3885,Z368,Z368⟩,Z1269,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2859⟩,⟨⟨(R u6 Z642 6),Z3984,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1544,Z2361,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z858,Z4094,Z858,Z858⟩,Z1745,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),Z2023,Z2771⟩,⟨⟨(R u76 Z448 76),Z3921,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u28 Z1377 28),(R u107 (R u76 Z2258 76) 107),Z2909⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1611 u64 64),Z2384,Z3303⟩,⟨⟨Z895,Z4114,Z895,Z895⟩,(R Z1824 u52 52),(R (R Z2589 u113 113) u122 122),Z3510⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3826,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),Z2061,Z2796⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3942,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R u29 Z1445 29),Z2289,Z3095⟩,⟨⟨(R u71 Z729 71),Z4041,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1649 1),Z2418,Z3320⟩,⟨⟨(R u28 Z956 28),Z4142,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1860,(R u115 Z2677 115),Z3574⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3862,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R Z2143 u58 58),(R Z2832 u51 51)⟩,⟨⟨Z580,Z3964,Z580,Z580⟩,Z1494,Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z789,Z4061,Z789,Z789⟩,Z1710,(R Z2459 u64 64),Z3378⟩,⟨⟨Z1005,Z4164,Z1005,Z1005⟩,(R u6 Z1925 6),Z2699,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3656,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1027 u5 5),(R u70 Z1944 70),Z2707⟩,⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,(R Z2165 u105 105),(R u115 Z2837 115)⟩,⟨⟨(R u29 Z599 29),Z3971,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1520,Z2341,(R u125 Z3186 125)⟩,⟨⟨(R u1 Z811 1),(R Z4068 u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1722,Z2470,Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3733,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u71 Z1994 71),Z2758⟩,⟨⟨Z391,Z3906,Z391,Z391⟩,Z1286,Z2240,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1550 29),Z2367,Z3291⟩,⟨⟨Z872,Z4100,Z872,Z872⟩,(R u115 Z1775 115),Z2548,Z3471⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3778,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1118 7),Z2038,Z2782⟩,⟨⟨Z457,Z3929,Z457,Z457⟩,(R u28 Z1386 28),Z2263,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1627,Z2396,Z3308⟩,⟨⟨Z900,Z4120,Z900,Z900⟩,Z1837,(R u115 Z2627 115),Z3531⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u57 Z2083 57),Z2803⟩,⟨⟨(R u76 Z557 76),(R Z3949 u91 91),(R u76 Z557 76),(R u76 Z557 76)⟩,(R (R u29 Z1454 29) u61 61),(R Z2301 u61 61),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z755,Z4047,Z755,Z755⟩,(R u65 Z1670 65),(R u107 Z2427 107),Z3335⟩,⟨⟨Z978,Z4148,Z978,Z978⟩,Z1884,(R u115 Z2682 115),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1051 u69 69) u93 93),(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3878,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u29 Z1223 29) 57),(R Z2169 u122 122),Z2841⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,Z1526,Z2346,Z3200⟩,⟨⟨(R u65 Z830 65),(R Z4073 u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1731,Z2483,Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3741,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u71 Z2003 71),Z2762⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3910 u91 91),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u107 Z2251 107),Z2896⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1569,Z2372,Z3296⟩,⟨⟨Z880,Z4105,Z880,Z880⟩,(R u115 (R u107 Z1786 107) 115),(R (R Z2565 u52 52) u58 58),Z3488⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3803,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),Z2045,Z2786⟩,⟨⟨Z466,Z3933,Z466,Z466⟩,(R u28 (R Z1400 u12 12) 28),(R u76 Z2268 76),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4032,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1635 u92 92),(R u107 Z2409 107),Z3312⟩,⟨⟨Z925,Z4133,Z925,Z925⟩,Z1847,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3550⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3840,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1172,Z2124,Z2808⟩,⟨⟨(R u76 Z568 76),Z3955,(R u76 Z568 76),(R u76 Z568 76)⟩,(R u29 Z1484 29),(R Z2324 u105 105),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u76 Z771 76),Z4052,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1693,Z2437,Z3351⟩,⟨⟨Z987,Z4152,Z987,Z987⟩,(R u6 Z1912 6),Z2686,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u7 Z1967 7),(R u125 Z2728 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3882,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1232 57),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u115 Z2849 115)⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1535 29),Z2357,Z3231⟩,⟨⟨Z849,Z4090,Z849,Z849⟩,Z1742,Z2487,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),Z2017,Z2767⟩,⟨⟨Z440,Z3916,Z440,Z440⟩,(R u28 Z1329 28),(R u107 Z2255 107),Z2906⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1583 u91 91) u93 93),Z2380,Z3300⟩,⟨⟨Z889,Z4110,Z889,Z889⟩,(R Z1820 u52 52),Z2583,Z3501⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3817,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),Z2054,Z2792⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3937,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,(R u29 Z1436 29),Z2281,Z3052⟩,⟨⟨(R u71 Z720 71),Z4037,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1639 u92 92),(R u107 Z2414 107),Z3317⟩,⟨⟨(R Z945 u91 91),Z4138,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1851,(R u115 Z2674 115),Z3566⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3859,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1184,(R Z2140 u58 58),Z2815⟩,⟨⟨(R (R u76 Z577 76) u92 92),Z3961,(R (R u76 Z577 76) u92 92),(R (R u76 Z577 76) u92 92)⟩,(R u29 Z1488 29),Z2332,(R u125 (R Z3155 u93 93) 125)⟩,⟨⟨(R u76 Z778 76),Z4058,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1704,Z2448,Z3373⟩,⟨⟨(R Z1001 u92 92),Z4161,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u6 Z1920 6),Z2691,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R u7 Z1978 7),Z2754⟩,⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1275,Z2223,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z3985 u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1545 29),Z2362,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z860,Z4095,Z860,Z860⟩,Z1746,(R u57 Z2505 57),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),Z2025,Z2776⟩,⟨⟨(R u76 Z450 76),Z3922,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u28 Z1379 28),(R u107 (R u76 Z2259 76) 107),Z2910⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1615,Z2385,Z3304⟩,⟨⟨Z896,Z4115,Z896,Z896⟩,(R Z1825 u52 52),(R (R Z2591 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3827,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u57 Z2070 57),Z2797⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3945,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R (R u29 Z1450 29) u61 61),Z2294,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4043,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1650 1),(R u107 Z2419 107),Z3321⟩,⟨⟨(R u28 Z962 28),Z4143,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1866,(R u115 Z2678 115),Z3575⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3863,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1198,Z2154,(R u115 Z2833 115)⟩,⟨⟨(R u29 Z586 29),Z3965,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1499,Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,Z4062,Z792,Z792⟩,Z1716,(R Z2460 u64 64),Z3380⟩,⟨⟨(R u29 Z1009 29),Z4165,(R u29 Z1009 29),(R u29 Z1009 29)⟩,(R u70 Z1935 70),Z2700,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1031,(R u70 Z1946 70),Z2710⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1210,(R (R Z2166 u105 105) u122 122),(R u115 Z2838 115)⟩,⟨⟨(R Z602 u5 5),Z3972,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1522,Z2342,(R u125 Z3187 125)⟩,⟨⟨Z814,(R Z4069 u91 91),Z814,Z814⟩,Z1725,Z2476,Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3735,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u71 Z1997 71),Z2759⟩,⟨⟨(R u65 Z396 65),Z3907,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),(R (R Z2246 u12 12) u43 43),Z2887⟩,⟨⟨(R u6 Z653 6),Z3992,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1552,Z2368,Z3292⟩,⟨⟨Z873,Z4101,Z873,Z873⟩,(R u107 Z1777 107),Z2560,Z3472⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1120 7),Z2039,Z2783⟩,⟨⟨(R u76 Z459 76),Z3930,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u28 Z1388 28),(R u76 Z2264 76),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4012,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1628,Z2398,Z3309⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,Z1839,(R u115 Z2630 115),Z3543⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R Z2086 u43 43),Z2804⟩,⟨⟨(R u76 Z562 76),(R Z3950 u91 91),(R u76 Z562 76),(R u76 Z562 76)⟩,Z1481,(R Z2302 u61 61),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z760 u12 12),(R Z4048 u91 91),(R Z760 u12 12),(R Z760 u12 12)⟩,(R u65 Z1673 65),Z2432,Z3337⟩,⟨⟨Z980,Z4149,Z980,Z980⟩,(R Z1900 u69 69),(R u115 Z2683 115),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1054 u69 69) u93 93),(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3879,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),(R u107 Z2201 107),(R u115 Z2843 115)⟩,⟨⟨Z619,Z3976,Z619,Z619⟩,(R Z1531 u93 93),Z2348,Z3204⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4074 u91 91),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1733,Z2484,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3746,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z2764⟩,⟨⟨Z421,Z3913,Z421,Z421⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u107 Z2252 107),Z2897⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1570,Z2374,Z3297⟩,⟨⟨Z882,Z4106,Z882,Z882⟩,(R u115 (R u107 Z1789 107) 115),(R Z2566 u58 58),Z3489⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3805,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1132,Z2048,Z2788⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R u29 Z1430 29),(R u76 Z2269 76),(R u57 Z3000 57)⟩,⟨⟨(R u7 Z706 7),(R Z4033 u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1636 u92 92),Z2410,Z3313⟩,⟨⟨(R u115 Z928 115),Z4135,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1848,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3551⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3841,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1176,Z2126,Z2809⟩,⟨⟨(R (R u76 Z574 76) u92 92),Z3956,(R (R u76 Z574 76) u92 92),(R (R u76 Z574 76) u92 92)⟩,(R u29 Z1485 29),Z2329,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u76 Z772 76),Z4054,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1695,Z2439,Z3352⟩,⟨⟨Z990,Z4158,Z990,Z990⟩,(R u6 Z1914 6),Z2687,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),(R u7 Z1968 7),(R u125 Z2735 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3883,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u29 Z1234 29) 57),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u115 Z2850 115)⟩,⟨⟨(R u6 Z638 6),Z3982,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1538 29),Z2359,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z854,Z4091,Z854,Z854⟩,Z1743,(R u57 Z2493 57),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),Z2019,Z2768⟩,⟨⟨(R Z442 u12 12),Z3917,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1348,(R u107 (R u76 Z2256 76) 107),Z2907⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1586 u91 91) u93 93),Z2381,Z3301⟩,⟨⟨Z892,Z4111,Z892,Z892⟩,Z1821,Z2586,Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3823,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),Z2059,Z2793⟩,⟨⟨(R (R Z499 u12 12) u43 43),Z3938,(R (R Z499 u12 12) u43 43),(R (R Z499 u12 12) u43 43)⟩,(R u29 Z1440 29),Z2283,(R u28 Z3062 28)⟩,⟨⟨(R u71 Z723 71),Z4039,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1640,(R u107 Z2415 107),Z3318⟩,⟨⟨Z951,Z4139,Z951,Z951⟩,Z1852,(R u115 Z2675 115),Z3568⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3860,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1189,(R Z2141 u58 58),Z2820⟩,⟨⟨(R (R u76 Z578 76) u92 92),Z3962,(R (R u76 Z578 76) u92 92),(R (R u76 Z578 76) u92 92)⟩,(R u29 Z1490 29),Z2333,Z3158⟩,⟨⟨Z781,Z4059,Z781,Z781⟩,Z1705,(R Z2456 u64 64),Z3375⟩,⟨⟨(R Z1002 u92 92),Z4162,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u6 Z1921 6),Z2692,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),(R u71 Z1988 71),Z2755⟩,⟨⟨(R u1 Z376 1),Z3900,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 Z1280 28),Z2234,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z3986 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1546 29),Z2363,(R Z3237 u61 61)⟩,⟨⟨Z863,Z4097,Z863,Z863⟩,Z1747,(R u57 Z2506 57),Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,Z2028,Z2779⟩,⟨⟨(R u76 Z451 76),Z3924,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u28 Z1380 28),Z2260,Z2911⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1616,Z2386,Z3305⟩,⟨⟨Z897,Z4116,Z897,Z897⟩,Z1826,(R (R Z2592 u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),(R u57 Z2072 57),Z2800⟩,⟨⟨(R u107 Z513 107),Z3946,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u29 Z1451 29) u61 61),(R Z2297 u61 61),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4044,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1658 1),(R u107 Z2420 107),Z3328⟩,⟨⟨Z963,Z4144,Z963,Z963⟩,Z1869,(R u115 Z2679 115),Z3585⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,Z2158,Z2834⟩,⟨⟨Z587,Z3966,Z587,Z587⟩,Z1500,Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z4064 u91 91),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1718,(R Z2461 u64 64),Z3382⟩,⟨⟨(R u29 Z1013 29),Z4166,(R u29 Z1013 29),(R u29 Z1013 29)⟩,(R u70 Z1938 70),Z2703,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R u70 Z1947 70),Z2712⟩,⟨⟨Z315,Z3876,Z315,Z315⟩,Z1212,(R (R Z2167 u105 105) u122 122),(R u115 Z2839 115)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,Z1523,Z2343,(R u125 Z3192 125)⟩,⟨⟨(R u65 Z821 65),(R Z4070 u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1727,Z2477,Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3737,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u65 Z399 65),Z3908,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R (R Z2247 u12 12) u43 43),Z2888⟩,⟨⟨Z656,Z3993,Z656,Z656⟩,Z1553,Z2369,Z3294⟩,⟨⟨Z875,Z4102,Z875,Z875⟩,(R u115 Z1778 115),(R (R Z2562 u52 52) u58 58),Z3481⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3782,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1124 7),Z2042,Z2784⟩,⟨⟨(R u76 Z460 76),Z3931,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u28 Z1390 28),(R u76 Z2265 76),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z700 7),Z4013,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1629,(R Z2404 u43 43),Z3310⟩,⟨⟨(R Z921 u51 51),Z4122,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1844,(R u115 Z2639 115),Z3545⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1167,Z2117,Z2805⟩,⟨⟨(R u76 Z564 76),Z3953,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u29 Z1482 29),(R u125 Z2305 125),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z761 u12 12),Z4050,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u65 Z1679 65),Z2435,Z3339⟩,⟨⟨Z981,Z4150,Z981,Z981⟩,(R Z1901 u69 69),Z2684,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1055 u69 69) u93 93),Z1958,(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3880,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u29 Z1229 29) 57),(R u107 Z2214 107),(R u115 Z2844 115)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3977,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1532 u93 93),Z2351,(R Z3210 u122 122)⟩,⟨⟨Z845,(R Z4075 u91 91),Z845,Z845⟩,Z1736,Z2485,Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3754,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z2011,Z2765⟩,⟨⟨Z428,Z3914,Z428,Z428⟩,(R (R Z1320 u89 89) u122 122),(R u107 (R u76 Z2253 76) 107),Z2899⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1581 u91 91) u93 93),Z2377,Z3298⟩,⟨⟨Z884,Z4108,Z884,Z884⟩,Z1799,(R (R Z2567 u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3806,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2049,Z2790⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u29 Z1431 29),Z2276,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z714 71),Z4035,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1637,Z2412,Z3314⟩,⟨⟨(R u115 Z931 115),Z4136,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1849,(R (R u115 Z2645 115) u123 123),Z3563⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3854,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1178,Z2130,Z2810⟩,⟨⟨(R u76 Z575 76),Z3957,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u29 Z1486 29),Z2330,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,Z1696,Z2440,Z3353⟩,⟨⟨(R Z998 u92 92),Z4159,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u6 Z1915 6),Z2688,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1065 6),(R u7 Z1974 7),(R Z2749 u113 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3884,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u29 Z1235 29) 57),(R (R u107 Z2221 107) u123 123),Z2856⟩,⟨⟨(R u6 Z641 6),Z3983,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1541,Z2360,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z856,Z4093,Z856,Z856⟩,Z1744,(R u57 Z2496 57),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),Z2022,Z2770⟩,⟨⟨(R Z443 u12 12),Z3918,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u28 Z1376 28),(R u107 Z2257 107),Z2908⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1587,Z2382,Z3302⟩,⟨⟨Z894,Z4112,Z894,Z894⟩,(R Z1823 u52 52),(R (R Z2588 u113 113) u122 122),Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3825,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),Z2060,Z2794⟩,⟨⟨(R u76 Z501 76),Z3940,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u29 Z1442 29),Z2285,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4040,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1644 1),Z2416,Z3319⟩,⟨⟨(R u28 Z953 28),Z4140,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1858,(R u115 Z2676 115),Z3572⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3861,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,(R Z2142 u58 58),Z2821⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z3963,(R (R u76 Z579 76) u92 92),(R (R u76 Z579 76) u92 92)⟩,(R u29 Z1491 29),Z2334,Z3178⟩,⟨⟨(R u76 Z784 76),Z4060,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1707,(R Z2458 u64 64),Z3376⟩,⟨⟨(R Z1003 u92 92),Z4163,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u6 Z1924 6),Z2693,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3729,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1073 6),(R u71 Z1991 71),Z2756⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u28 Z1281 28),Z2235,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3989,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1547 29),Z2365,Z3245⟩,⟨⟨Z866,Z4098,Z866,Z866⟩,(R (R Z1772 u43 43) u51 51),Z2541,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,Z2033,Z2780⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,(R u28 Z1382 28),Z2261,(R u57 Z2920 57)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,Z1617,Z2390,Z3306⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1828,(R Z2593 u122 122),Z3521⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u57 Z2074 57),Z2801⟩,⟨⟨(R u76 Z554 76),Z3947,(R u76 Z554 76),(R u76 Z554 76)⟩,(R (R u29 Z1452 29) u61 61),(R Z2299 u61 61),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,(R u1 Z1659 1),(R u107 Z2421 107),Z3331⟩,⟨⟨(R u28 Z965 28),Z4145,(R u28 Z965 28),(R u28 Z965 28)⟩,(R Z1874 u5 5),(R u115 Z2680 115),Z3589⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2161,Z2835⟩,⟨⟨(R u29 Z590 29),Z3969,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1518,Z2339,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z798 1),(R Z4065 u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1720,Z2462,Z3384⟩,⟨⟨(R u29 Z1019 29),Z4167,(R u29 Z1019 29),(R u29 Z1019 29)⟩,(R u70 Z1940 70),Z2704,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
