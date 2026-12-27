import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2472475 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 66524816023605) (lf 1810525) (lf 141304224686273)) (node (node (lf 1243022086335823893) (lf 136354877866086) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1432213955031851038) (lf 53332690051161) (lf 3440961)) (node (lf 12684894365) (lf 179225630408775) (lf 8389501029) (lf 3391869)) (node (lf 828759099802157192) (lf 62128917192777) (lf 1745077) (lf 14228267092))) (node (node (node (lf 684626317392527492) (lf 16912957564) (lf 684626317392527492) (lf 684626317392527492)) (lf 136901614297241) (lf 68725718556701) (lf 3514795)) (node (lf 10671562903) (lf 140200551833775) (lf 141302345474209) (lf 3375445)) (node (lf 12819095707) (lf 1486237360290627659) (lf 7584211047) (lf 10201636888)) (node (lf 1369155862660448272) (lf 12544200348022960848916) (lf 8523849851) (lf 17046839422))) (node (node (node (lf 253969) (lf 15435874376) (lf 253969) (lf 253969)) (lf 12617998490) (lf 8265136760400524181660) (lf 3227925)) (node (lf 119309428007061) (lf 106115691389089) (lf 15973802182) (lf 3514795)) (node (lf 123705863954585) (lf 15906480331) (lf 1080995317645164718) (lf 1187975)) (node (lf 169328549208084) (lf 66526963769429) (lf 16980484317) (lf 98967321215016))) (node (node (node (lf 270353) (lf 131956025983066) (lf 270353) (lf 270353)) (lf 139100906021037) (lf 140202833862875) (lf 3424565)) (node (lf 120409073868947) (lf 13624713411) (lf 7584129097) (lf 3359091)) (node (lf 127005875364007) (lf 7449862223) (lf 9445818464107209818288) (lf 17046757502)) (node (lf 101167352037526) (lf 123709622493337) (lf 1153061708313116862) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 35737953443865) (lf 53332555816989) (lf 141303956119745)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 106115691405471) (lf 12986944728738332016672) (lf 3195205)) (node (lf 1302559) (lf 15503843527) (lf 68727060930637) (lf 3506557)) (node (lf 12684992677) (lf 132506252353741) (lf 8121147447) (lf 15033573472))) (node (node (node (lf 630813) (lf 119859653066816) (lf 630813) (lf 630813)) (lf 136901614280873) (lf 123709890977949) (lf 3178765)) (node (lf 12282224791) (lf 9371810785588483047582) (lf 8302034753247350751392) (lf 3539285)) (node (lf 14966841503) (lf 113263389532354) (lf 7449927759) (lf 1523845)) (node (lf 132503030849705) (lf 990910679573102740) (lf 8523833435) (lf 12483493912))) (node (node (node (lf 1302673) (lf 17046683720) (lf 1302673) (lf 1302673)) (lf 68723839311925) (lf 9298167940976408625308) (lf 3408153)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 130857387475110) (lf 3506533)) (node (lf 123708011454617) (lf 14832738501) (lf 7584211053) (lf 12214919222)) (node (lf 12685090997) (lf 66526426865689) (lf 69826438225983) (lf 11274879016))) (node (node (node (lf 1319057) (lf 125359358771296) (lf 1319057) (lf 1319057)) (lf 139101174472877) (lf 15101321375) (lf 3359031)) (node (lf 1946378261) (lf 46734412161093) (lf 6778593321) (lf 3506547)) (node (lf 1035927981531652230) (lf 16040730831) (lf 974931) (lf 11275477032)) (node (lf 35737953558581) (lf 52233044189267) (lf 141304359002353) (lf 123157382692916)))) (node (node (node (node (lf 1351813) (lf 1523784) (lf 1351813) (lf 1351813)) (lf 106115288719541) (lf 68725718605901) (lf 9482770506746634698944)) (node (node (lf 7822230220957885309060) (lf 139654889193596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 140200686117047) (lf 141302345490653) (lf 3162443)) (node (lf 4228112407) (lf 5973286983) (lf 132507057823917) (lf 3408255)) (node (lf 12819243183) (lf 185823505580115) (lf 2039929) (lf 15436226662))) (node (node (node (lf 1679505) (lf 131954281152576) (lf 1679505) (lf 1679505)) (lf 136901614182553) (lf 139103053766861) (lf 3293453)) (node (lf 48930482233365) (lf 35738356228129) (lf 9445746396616225063072) (lf 3440987)) (node (lf 35736342732825) (lf 5436448837) (lf 132507192058063) (lf 14630821978)) (node (lf 132504104607917) (lf 14966907031) (lf 1711436586065690716) (lf 119856968712216))) (node (node (node (lf 1433735) (lf 126458065109076) (lf 1433735) (lf 1433735)) (lf 1423205656064065564) (lf 53332690034719) (lf 3178785)) (node (lf 155033153011739) (lf 141300197728417) (lf 6913040425) (lf 3228009)) (node (lf 99517413531813) (lf 1695823) (lf 141303419363565) (lf 14228185172)) (node (lf 11437512784544570728470) (lf 66526426767385) (lf 115457101795695841518534718) (lf 125355600674856))) (node (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 9298010295745849426076) (lf 17114587355) (lf 3178813)) (node (lf 6241394717) (lf 1459212463857270853) (lf 8120770601) (lf 3424633)) (node (lf 92919941079177) (lf 16040714439) (lf 2040037) (lf 12215001142)) (node (lf 35737953558569) (lf 104576584825608357357961242) (lf 141304358969569) (lf 136351522422836)))) (node (node (node (node (lf 1368199) (lf 15302344804) (lf 1368199) (lf 1368199)) (lf 106115288719513) (lf 53332555767837) (lf 3350935)) (node (lf 152835740385303) (lf 105015911309471) (lf 141302345474265) (lf 3211601)) (node (lf 10805829783) (lf 99135164195684672269221896) (lf 139104127590573) (lf 3539327)) (node (lf 16040583343) (lf 51133264076821) (lf 17249018041) (lf 16644186232))) (node (node (node (lf 1417373) (lf 14227767368) (lf 1417373) (lf 1417373)) (lf 104466222637210) (lf 123709890928797) (lf 3244303)) (node (lf 84628054252200188107194376) (lf 11806208974138999439392) (lf 129757741613220) (lf 3375457)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 140203773452495) (lf 16107217008)) (node (lf 1482805) (lf 122060287819926) (lf 1711436585126035516) (lf 131951596797976))) (node (node (node (lf 1695919) (lf 139652204838996) (lf 1695919) (lf 1695919)) (lf 139101174472891) (lf 69825364451359) (lf 3211569)) (node (lf 120409073885339) (lf 9445602264933595480224) (lf 8121016393) (lf 3285391)) (node (lf 1026919682631049348) (lf 5302214727) (lf 141303419347121) (lf 15436144742)) (node (lf 101717107859607) (lf 14564368537) (lf 140203773386943) (lf 138549740404776))) (node (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 69823350956087) (lf 17114587343) (lf 3309887)) (node (lf 10537361557) (lf 1026932878448541828) (lf 1630370142700273738) (lf 3539321)) (node (lf 828759099802173604) (lf 53331750412361) (lf 2072789) (lf 12886089792)) (node (lf 66524279136297) (lf 999920078253801626) (lf 141304358772929) (lf 105565330604086))))) (node (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 31339638497305) (lf 53332555817045) (lf 141304224555201)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 1432213954964668446) (lf 12986944728738600517712) (lf 3522881)) (node (lf 14832378013) (lf 13893165251) (lf 7315693645) (lf 3416479)) (node (lf 11879686309) (lf 101553901283135817486237712) (lf 1135043460841767092) (lf 14630469649))) (node (node (node (lf 756683911430455428) (lf 17047175294) (lf 756683911430455428) (lf 756683911430455428)) (lf 106115288703145) (lf 123709890978005) (lf 3547567)) (node (lf 12282175639) (lf 140200551833759) (lf 123709622460577) (lf 3391829)) (node (lf 14966579355) (lf 120410416455883) (lf 8523751535) (lf 11275378728)) (node (lf 106114751783085) (lf 12544200349672429617172) (lf 1024123) (lf 92369177608216))) (node (node (node (lf 647185) (lf 16107044936) (lf 647185) (lf 647185)) (lf 12752216218) (lf 9298167940976811344028) (lf 3227927)) (node (lf 6789122479188201341064) (lf 141300197744825) (lf 15973802150) (lf 3375461)) (node (lf 123708011454623) (lf 14027432133) (lf 1144046262788145326) (lf 10201653272)) (node (lf 169328817643540) (lf 53332287332377) (lf 16980484285) (lf 100066832859176))) (node (node (node (lf 401425) (lf 136354072559706) (lf 401425) (lf 401425)) (lf 139100906021021) (lf 123710025195679) (lf 3473717)) (node (lf 837756402579759250) (lf 13624729795) (lf 7584129065) (lf 3391859)) (node (lf 819750800968704134) (lf 14027448523) (lf 1153054011731607728) (lf 10200743953)) (node (lf 855785096552431766) (lf 136904298930329) (lf 1153061708313116862) (lf 12080185396)))) (node (node (node (node (lf 106662426886276) (lf 138550679928886) (lf 106662426886276) (lf 106662426886276)) (lf 66524816023593) (lf 51133398294605) (lf 141303419248833)) (node (node (lf 117110136316053) (lf 139654083887216) (lf 117110136316053) (lf 117110136316053)) (lf 140200686117051) (lf 12986944727638820388896) (lf 3227975)) (node (lf 4228128799) (lf 1035941177349128326) (lf 68726792429645) (lf 3539325)) (node (lf 15906218149) (lf 1008921229322190992) (lf 8523800679) (lf 15301640209))) (node (node (node (lf 147339658625040) (lf 123158187999296) (lf 147339658625040) (lf 147339658625040)) (lf 106115288604825) (lf 121510733455565) (lf 3195149)) (node (lf 6715326495144419672198) (lf 9371806279240076607646) (lf 9445746397716005191840) (lf 3178841)) (node (lf 8191210140627843104918) (lf 119860593516738) (lf 8523735119) (lf 12885991488)) (node (lf 132504104607919) (lf 14967054535) (lf 1007707) (lf 105563317338136))) (node (node (node (lf 1433745) (lf 119860995244116) (lf 1433745) (lf 1433745)) (lf 68723839311901) (lf 1826911) (lf 3490073)) (node (lf 7969822190145161576584) (lf 106115557171361) (lf 7584145509) (lf 3408231)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 62129856716849) (lf 1523847)) (node (lf 846777897163456660) (lf 66526963769417) (lf 14093884496544902529118) (lf 116559507521576))) (node (node (node (lf 1450129) (lf 126458870415456) (lf 1450129) (lf 1450129)) (lf 139101174472861) (lf 140202833862863) (lf 3408183)) (node (lf 4093878299) (lf 55530505183301) (lf 8121098313) (lf 3252619)) (node (lf 1384489) (lf 13893198023) (lf 1007699) (lf 12080021521)) (node (lf 31339772813353) (lf 52233044189259) (lf 141304359002337) (lf 125356405981236)))) (node (node (node (node (lf 1613957) (lf 14228602964) (lf 1613957) (lf 1613957)) (lf 101717107974313) (lf 68725718605853) (lf 9482761497348356702400)) (node (lf 1237015) (lf 140200686117039) (lf 123710025212065) (lf 3195211)) (node (lf 6375596055) (lf 5436416069) (lf 139104396091597) (lf 3441023)) (node (lf 16040468655) (lf 1744981) (lf 8120901689) (lf 16107044881))) (node (node (node (lf 1286277) (lf 136352327729216) (lf 1286277) (lf 1286277)) (lf 9150418326558640242840) (lf 139103053766813) (lf 3326221)) (node (lf 84628054252200188107210772) (lf 11806208975238779568176) (lf 1876069) (lf 3162463)) (node (lf 53330676293661) (lf 6241787981) (lf 132507192058031) (lf 15033475168)) (node (lf 132504104607913) (lf 14899937478) (lf 1711436586065690684) (lf 123155503644696))) (node (node (node (lf 1695879) (lf 131955623329876) (lf 1695879) (lf 1695879)) (lf 106115557187765) (lf 69825498701903) (lf 3211553)) (node (lf 120407194837147) (lf 7121298999747529801888) (lf 8121098343) (lf 3359083)) (node (lf 125905692598437) (lf 5436465227) (lf 132507192107217) (lf 14630838362)) (node (lf 1396180759429439510) (lf 12691792317210304249880) (lf 141304358887647) (lf 126455112319016))) (node (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 9298023808193998979228) (lf 14967070879) (lf 3277117)) (node (lf 4093878293) (lf 1459221259950293061) (lf 13282196226605524254760) (lf 3449251)) (node (lf 97318121824393) (lf 16040845519) (lf 2040021) (lf 1523729)) (node (lf 35737953558553) (lf 104576584825608357357895706) (lf 141304358969537) (lf 138550545711156)))) (node (node (node (node (lf 1630343) (lf 15436562534) (lf 1630343) (lf 1630343)) (lf 136902151184567) (lf 68725987057741) (lf 3416479)) (node (lf 100615582834835) (lf 140200551866551) (lf 123709890961569) (lf 3162451)) (node (lf 12819112095) (lf 1663051) (lf 1135039063399170220) (lf 1106053)) (node (lf 1071961176731410598) (lf 12544200349672429731908) (lf 16711884985) (lf 16912449553))) (node (node (node (lf 1679517) (lf 14630469704) (lf 1679517) (lf 1679517)) (lf 12752224443) (lf 139103322218701) (lf 3260687)) (node (lf 101715631349911) (lf 106115691421873) (lf 1892455) (lf 3408225)) (node (lf 87046201075363972919820304) (lf 14027432139) (lf 140203773452463) (lf 16644087928)) (node (lf 1387141674337476628) (lf 14899789974) (lf 17249050845) (lf 136349643374616))) (node (node (node (lf 927837191354318982) (lf 123159932829786) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399665325) (lf 12913153249393756454942) (lf 3309873)) (node (lf 102815008776339) (lf 9445602264933327044768) (lf 8121016361) (lf 3408241)) (node (lf 100617059377319) (lf 6375989323) (lf 1153054011731837136) (lf 16107233392)) (node (lf 105015642742935) (lf 16711950553) (lf 140754603065566) (lf 139649252048936))) (node (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956063) (lf 17114587295) (lf 3350935)) (node (lf 12684861595) (lf 8412670172895966150788) (lf 1941613) (lf 3187075)) (node (lf 792726454291169416) (lf 62128917192783) (lf 2072757) (lf 589841)) (node (lf 66524279136281) (lf 122060556427418) (lf 141304224751841) (lf 12214403126))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 66524279119913) (lf 53332555817037) (lf 141303956250849)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 106115691405495) (lf 12986944728738600517664) (lf 3547567)) (node (lf 12684861589) (lf 127007486173379) (lf 8389501005) (lf 3441021)) (node (lf 12685025453) (lf 123709085573325) (lf 8523817079) (lf 14630920282))) (node (node (node (lf 237585) (lf 12885491776) (lf 237585) (lf 237585)) (lf 106115288703129) (lf 123709890977997) (lf 3383707)) (node (lf 10671546515) (lf 7084410014100092207262) (lf 141302345441441) (lf 3424597)) (node (lf 12819095703) (lf 120410282221763) (lf 69826572574799) (lf 12080685108)) (node (lf 132503030849709) (lf 14832836821) (lf 8389615707) (lf 98966247473176))) (node (node (node (lf 647199) (lf 16643981384) (lf 647199) (lf 647199)) (lf 1548349) (lf 9298167940976811278492) (lf 3277079)) (node (lf 7969714099905612644488) (lf 106115691323553) (lf 130857387475110) (lf 3424613)) (node (lf 106113677893785) (lf 14832771277) (lf 1144045712428351662) (lf 11275395112)) (node (lf 1387141674337476628) (lf 66526426865737) (lf 1153060608667254972) (lf 12483625000))) (node (node (node (lf 663569) (lf 138553095848026) (lf 663569) (lf 663569)) (lf 106115557138605) (lf 15101321423) (lf 3506485)) (node (lf 981871590655615122) (lf 111063963566275) (lf 8121000009) (lf 3424627)) (node (lf 1035923583082487942) (lf 14027448519) (lf 1153054011597390000) (lf 10201735192)) (node (lf 104465886920854) (lf 1117015867454554264) (lf 140203706269886) (lf 116560312827956)))) (node (node (node (node (lf 1122437) (lf 139650191573046) (lf 1122437) (lf 1122437)) (lf 66524816023577) (lf 68725718605909) (lf 9482770506747171700960)) (node (node (lf 6641530511650192507012) (lf 138555109113976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115691372719) (lf 123710025212121) (lf 3342663)) (node (lf 6375612447) (lf 4899528773) (lf 139104396091621) (lf 3359103)) (node (lf 15906349229) (lf 1080978823360118928) (lf 8523800631) (lf 15302008932))) (node (node (node (lf 1286289) (lf 125357211287616) (lf 1286289) (lf 1286289)) (lf 136902151184553) (lf 139103053766869) (lf 3244301)) (node (lf 1253401) (lf 1581121) (lf 9445746397716005126304) (lf 3359067)) (node (lf 1318945) (lf 1679437) (lf 69826438291535) (lf 1089608)) (node (lf 106114751766697) (lf 14967054487) (lf 2072701) (lf 10201137176))) (node (node (node (lf 1695889) (lf 123159530176596) (lf 1695889) (lf 1695889)) (lf 68723570810909) (lf 53332690034767) (lf 3522841)) (node (lf 7969822190145161560200) (lf 141300197728441) (lf 8121016421) (lf 3424615)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 7584194609) (lf 12886007872)) (node (lf 1499191) (lf 53332287234073) (lf 14093884496544902529086) (lf 119858042454056))) (node (node (node (lf 1712273) (lf 131956428636256) (lf 1712273) (lf 1712273)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3424567)) (node (lf 2214830101) (lf 55531042054213) (lf 8121098281) (lf 3375481)) (node (lf 97318121824421) (lf 16040714443) (lf 203417839386706) (lf 12080783412)) (node (lf 31339772813337) (lf 52232909905995) (lf 141304359002305) (lf 126455917625396)))) (node (node (node (node (lf 1122439) (lf 14631256154) (lf 1122439) (lf 1122439)) (lf 101717107974297) (lf 53332555767885) (lf 3187075)) (node (lf 30238650343447) (lf 140200686117023) (lf 123710025113761) (lf 3342667)) (node (lf 6375858207) (lf 5973286981) (lf 139104396091565) (lf 3473791)) (node (lf 12819226791) (lf 48933972369429) (lf 1693419988264353848) (lf 16107315312))) (node (node (node (lf 1417349) (lf 138551351017536) (lf 1417349) (lf 1417349)) (lf 9150449853405299277976) (lf 123709890928845) (lf 3162383)) (node (lf 84628054252196339615170568) (lf 11806208975238779568160) (lf 195720318328900) (lf 3318163)) (node (lf 53330676293657) (lf 7315529805) (lf 140203907735759) (lf 15301910628)) (node (lf 7084346957107568115856) (lf 14899937430) (lf 1711436586065559612) (lf 125354526933016))) (node (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 106115557187757) (lf 69825498701855) (lf 3277089)) (node (lf 102814874558611) (lf 9445602264933595545776) (lf 7584145481) (lf 3391851)) (node (lf 125906229469349) (lf 6376005711) (lf 132507192107185) (lf 15033491552)) (node (lf 11437512784544570728470) (lf 15101272277) (lf 141304358887615) (lf 131952670539816))) (node (node (node (lf 84672462880915) (lf 126459138850916) (lf 84672462880915) (lf 84672462880915)) (lf 1564735) (lf 140202699612367) (lf 3162431)) (node (lf 6241624093) (lf 125907840311491) (lf 7449976907) (lf 3473785)) (node (lf 101716705222821) (lf 8781650092566125297862) (lf 2039989) (lf 1523857)) (node (lf 66524816023607) (lf 122610379350171) (lf 141304358904033) (lf 139650057355316)))) (node (node (node (node (lf 40134926082057) (lf 16107651184) (lf 40134926082057) (lf 40134926082057)) (lf 101717107875993) (lf 68725987057693) (lf 3449251)) (node (lf 10268893331) (lf 140200551866543) (lf 141302345474257) (lf 3277139)) (node (lf 14966595743) (lf 6107537483) (lf 1135037413527748780) (lf 1089553)) (node (lf 1450033) (lf 12544200349672429731860) (lf 141303956054201) (lf 16912621692))) (node (node (node (lf 1679533) (lf 15033172040) (lf 1679533) (lf 1679533)) (lf 104466222637210) (lf 139103322218653) (lf 3293455)) (node (lf 119309428007063) (lf 141300197744829) (lf 1612353545167495238) (lf 3440993)) (node (lf 123705863954589) (lf 13758980293) (lf 1144046262788341966) (lf 16912523388)) (node (lf 169328817668149) (lf 1777753) (lf 17249050813) (lf 138548666662936))) (node (node (node (lf 1187857) (lf 125358956118106) (lf 1187857) (lf 1187857)) (lf 103916399665309) (lf 15101321435) (lf 3375413)) (node (lf 120407194820755) (lf 9445602263833815416992) (lf 6912811049) (lf 3457393)) (node (lf 127005338443943) (lf 7449731147) (lf 1153054011731837104) (lf 16644104312)) (node (lf 104465954168998) (lf 15101272217) (lf 140754603065534) (lf 100067638165556))) (node (node (node (lf 46732801155093) (lf 139653278580836) (lf 46732801155093) (lf 46732801155093)) (lf 69823216672799) (lf 9371954918371161129118) (lf 3375425)) (node (lf 14832345243) (lf 1026937276964839556) (lf 7584194661) (lf 3219847)) (node (lf 828755251310133384) (lf 53331750395977) (lf 1876181) (lf 1187912)) (node (lf 35737953542185) (lf 120960977551514) (lf 141304224751809) (lf 116560447045686))))) (node (node (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (lf 66524279119897) (lf 68725987057755) (lf 141303956250817)) (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (lf 106115691405487) (lf 12986944728738600452128) (lf 3178821)) (node (lf 14832607389) (lf 15503777987) (lf 68727060930661) (lf 3473789)) (node (lf 15906250925) (lf 132506252353743) (lf 8121147495) (lf 15033171985))) (node (node (node (lf 630801) (lf 116561118134336) (lf 630801) (lf 630801)) (lf 101716973658265) (lf 139103322218715) (lf 3227913)) (node (lf 12282159251) (lf 9371810785588751483038) (lf 9445746397716005191888) (lf 3490133)) (node (lf 14966579351) (lf 120410416439491) (lf 8523735143) (lf 12214902838)) (node (lf 106114751783081) (lf 121510599237781) (lf 1040507) (lf 100065759117336))) (node (node (node (lf 148439304486928) (lf 16912449608) (lf 148439304486928) (lf 148439304486928)) (lf 35738221977629) (lf 9298154428528259072156) (lf 3375385)) (node (lf 7969822190145161576596) (lf 141300197744817) (lf 15503769766) (lf 3457381)) (node (lf 123708011454621) (lf 15906513101) (lf 1974385) (lf 12080701492)) (node (lf 103916265447589) (lf 48933972287513) (lf 2089087) (lf 105564391079976))) (node (node (node (lf 1187977) (lf 139652607492186) (lf 1187977) (lf 1187977)) (lf 106115557138589) (lf 17114603743) (lf 3522869)) (node (lf 1286173) (lf 1613893) (lf 8120999977) (lf 3473779)) (node (lf 1035927981128999046) (lf 14966989007) (lf 1007735) (lf 11274616849)) (node (lf 1515577) (lf 1794139) (lf 141304359002361) (lf 119858847760436)))) (node (node (node (node (lf 1220741) (lf 12886425664) (lf 1220741) (lf 1220741)) (lf 66524279021593) (lf 51133398294557) (lf 9482770506747171569856)) (node (node (lf 7822230220957683957892) (lf 139654620758136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691372703) (lf 123710025212113) (lf 3457353)) (node (lf 4228112411) (lf 5436416071) (lf 132507057823949) (lf 3383707)) (node (lf 11879702695) (lf 6107603027) (lf 7986798647) (lf 15435874321))) (node (node (node (lf 1417361) (lf 126456722931776) (lf 1417361) (lf 1417361)) (lf 136902151184537) (lf 121510733455517) (lf 3260685)) (node (lf 18143619768341) (lf 35738356260921) (lf 9445746397715736690848) (lf 3391835)) (node (lf 53330676293663) (lf 5167996997) (lf 140203907735783) (lf 14228168788)) (node (lf 132503030833321) (lf 14564253847) (lf 68726792364093) (lf 116558433779736))) (node (node (node (lf 1302663) (lf 125358553464916) (lf 1302663) (lf 1302663)) (lf 1423172670715232284) (lf 69825498701915) (lf 3195163)) (node (lf 1269787) (lf 141300197728433) (lf 6913040457) (lf 3457383)) (node (lf 8265006124671624773776) (lf 8707854109071898132676) (lf 13577312605488510795824) (lf 1105992)) (node (lf 1396180759832100919) (lf 66526963769369) (lf 14093884496544902398014) (lf 123156577386536))) (node (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 9298023808194401632412) (lf 14967070927) (lf 3522871)) (node (lf 4093911069) (lf 55531042086981) (lf 7583899689) (lf 3408249)) (node (lf 101716168335525) (lf 14966972615) (lf 2072825) (lf 12214255633)) (node (lf 66524279136309) (lf 104576584825608357357961290) (lf 141304358969585) (lf 131953475846196)))) (node (node (node (node (lf 1237127) (lf 15033909344) (lf 1237127) (lf 1237127)) (lf 106115288719529) (lf 68725987057749) (lf 3219847)) (node (lf 152834129723415) (lf 105015911309487) (lf 123709890961617) (lf 3178833)) (node (lf 10805829787) (lf 4899512329) (lf 139104127590605) (lf 3506559)) (node (lf 16040452263) (lf 51132995624981) (lf 17249018073) (lf 16643981329))) (node (node (node (lf 1679493) (lf 139650862661696) (lf 1679493) (lf 1679493)) (lf 105016045559963) (lf 139103322218709) (lf 3211535)) (node (lf 84628054252200188107210760) (lf 11806208975238511067168) (lf 15906676901) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 7315497029) (lf 140203907735727) (lf 15436128358)) (node (lf 8855301943827497320592) (lf 14497136790) (lf 14020088513050138345532) (lf 126454038577176))) (node (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 106115557187741) (lf 69825364451407) (lf 3178801)) (node (lf 120407060603027) (lf 9445602264933595545760) (lf 7584145449) (lf 3457387)) (node (lf 810742502202318980) (lf 7449747535) (lf 132507191877809) (lf 15301927012)) (node (lf 105015777091751) (lf 16711885013) (lf 141304358756543) (lf 136350717116456))) (node (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 35738356211743) (lf 140202699612319) (lf 3277119)) (node (lf 10805813403) (lf 954875284410613892) (lf 909421) (lf 3506553)) (node (lf 6789194545579406164104) (lf 1712209) (lf 2072805) (lf 12885426193)) (node (lf 31339772715033) (lf 122060556427466) (lf 141304358904001) (lf 12483739702)))) (node (node (node (node (lf 1188989886728896521) (lf 16644522104) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 136901614297257) (lf 68725718556749) (lf 3482023)) (node (lf 100615985504407) (lf 140200551866527) (lf 123709890896033) (lf 3342675)) (node (lf 10671579287) (lf 6107553867) (lf 1957999) (lf 1187973)) (node (lf 1369129474381381648) (lf 12544182333624451366932) (lf 140754200232120) (lf 17046683665))) (node (node (node (lf 918828892453732484) (lf 15301640264) (lf 918828892453732484) (lf 918828892453732484)) (lf 104466222637210) (lf 9298167940976811344076) (lf 3326223)) (node (lf 119307280490633) (lf 106115691389105) (lf 131407143297191) (lf 3490145)) (node (lf 106113677910169) (lf 14832738507) (lf 1144046262788341934) (lf 17046741118)) (node (lf 1387141674337476628) (lf 53332287332425) (lf 141304224522429) (lf 139648178307096))) (node (node (node (lf 139273) (lf 126458467762266) (lf 139273) (lf 139273)) (lf 139100906021045) (lf 123710025195727) (lf 3391797)) (node (lf 120409073901723) (lf 13356277955) (lf 8121098341) (lf 3482023)) (node (lf 127005875314855) (lf 6375989319) (lf 1085498367919390896) (lf 16912539772)) (node (lf 104465954168982) (lf 16711884953) (lf 140754602934462) (lf 12483723316))) (node (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 1432179870104207390) (lf 1843297) (lf 3408193)) (node (lf 10805813397) (lf 1630279) (lf 8389533805) (lf 3375485)) (node (lf 828759099802173576) (lf 62128917192781) (lf 1876149) (lf 14227767313)) (node (lf 35737953542169) (lf 122060489179290) (lf 141304224686305) (lf 119858981978166))))))
set_option maxRecDepth 524288 in
private def p2472475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2f488e48c5318a4015498180da01ac26f8980896f269c25b49a980fa07024d3c5770f1a26962b7897e9347148c3ca44b7896e26243c0499980d601a40f381ef05a60a143b849898afa1e342b9897f93121e6225bc97f0f121e7420b8999096e1df24cfc7050c2b187433081be896f1e242b887990afe1db42d183bd00d601a402e84b70dda1bbc312861b0e1a1c042d885b512f613ec27f8505048a09343bc879500561dd431486150c6a267c3d085f705160b624cfc5a300da01ac4cf89a18a3e157a4cfc58500ba236c2e5811508a6011a25bc57f0eda15c43cc806b00ce13ac27884d90f2a1da43c884b70f4216142ca81e703de05fc0af8770896f15c43cc806d00d6019c297855f098612dc0af81810ee2079c48d499d8522266e0af8970933301b40358031005e1e3428e89910f32165c2b289978f2a2656270877c932701f41ce49918f1a2626272877c92ff1e741de897f0b2e1e641ee83d50efa1d943c0898909ca1e324c4c57f0eda081c03e89890b2a263e2c284eb0f4217d43ca49898afe1db437789890c3613fc32f87950c161de44c6c249037d262e1038594931315fc3b686ef0c361c0437686250e1a168c2d9824504921de43ba85f90c161e843ca852311b6261e13a823a92ff25fc1ed879892ff12340368069095a112c3ce85a3077a25fc23387a10efa1614036806b00ce13ac27887950ed2158c2b2851f096e172c0c0870d03ce18943768594930b15fc3b6448d8f3a00c40168401074a112423f848d0932257c3cc897d92fa1df24c1c6ed0dc31894370856c930315943ca497f80d61e344ae84df0f2925f62d183bd00da01ac03384eb09e2136427287950ed21e443c685650ac614bc27d84b70f4206042d881e70e0a187437885850b2925ee12485b492f301f40df497780fa080c0e042fb85c20cf417d4939871224e24bac21712e7057c0bf48f784d623da4b8c21703b925be2ed85df052a22ca4a3c309128d25b61a482f692d70c1c4b484c1077614cc29880a900b525a618384c1098e14cc0b1496787b621a24b2c3db1079258e4aa89630f92138c41f496389de13843e849618a66158a4afc06900da1e241ed84ae92bb00bc018806d0a3a15924adc84909d221f24aac95510ed256600e80b892af0f5c42c4955908613a43ea48c1899e13443e44433886623024a9c36d06c6158a369c5b70dfe189436986e109f20fb42b645e3852614dc2f149518522177a4a7c149019525361ec83b691bb14cc46e494b83660b524a4c5a906ad1a3e36f868e928f14c4260494591de1bba4a1c5b10cef23ac37f43578b1a09e42e7427f808e09fc31d86d90ced0d561aa835691fb088c48946b7844623f2359c6fb0d6518fe35b8619808e186431f49418702122249fc6a30e061aea49ec2df061514b62c5852d0b9524ee07082429147143c01f41c5838a228c2da49398a1e1592490c513124124de14889029147228c330493591461a92499c28503bd24c60af84c2925f11e4496c5390bb524ae2e588eb0d7124a60ca805a9187230c386492788a612241abc3570b952496381865e924711741da49218a2a00fa325c6c10c95247e29384bc8cd319a4387867c923b1874378491b8b12165248cc5cf06c21732327c6fd0c9d245e12c823c922b14942e5491383660b6a488c56d0cba1c3c37045198a3200fa487c52f0bb924362da890b8dde24263818700920f0a2c457490588960ed2481c21103bd24061ea8467076923fe23983ba91fb06cc16e48fb88460fea333c6230ccd23e611681b302fd23de134803e91eb1bbc381865f038123ce10981e08c43188435348f183821a9c360866491df1c0c35148ed8dda23ae387870c91d311c41dd48e7880e16d2345c6eb0d1523962978562919b233432f48e38b560e3c2b648e18e1a1c4c312861d0cba19f433681bf056a02bc0e84691865e0c8417986878d221bec34348b386e222ca46fc53b06e2016a46ec53100b5236e2c285cc91b3140427c48d78dfe235638786d2918b0db4459c19900b510c62f785da846f1e243aa87330b56169c42d88730862235446b823701c20fdc2f288b3118908de12088d7086216ac42d83fb11ae23542d38873046e179246bc5ab10b6169c238887291ab169c43985ab10b611c421885a710e616ac42d87890eaa235446b88c491ab10c42d5885b11aa235e1b683f691ab169c43985a310e2177c2f3886f0bd221b412185a710e616ac42d87890eaa037c02d853b09a621aa467c2610475231614f829d00b510c62d188710b56216c21887890e6610cc01f8261047616ac42d87890b4e21cc3aa829f053a016c46288ce91a714d4468c5e90bb5233e2d188710b4e21cc2dd85db0a7214d42bb856f1125233638186ee91971ecc03e87e88d9f1b7c36748c9853e231e23d85e48d8f03841fd461f8c3e1b1a462c47708ea016a461c6250d412306218803e917f18dc30bc02b0c2e18aa45ec6ef1177186c32f81bc9173073c45bc6ed116b1c3c33448b3864e002a458c29d047522be129823c915b141c455c2490b6522a6272883c914f0c9c17248a58c6e011a451c61d0e0922861e2883c913f028c1db489d82be131a44dc2010ff1226642884d310a5225e44a87f904021f7244ac1ef03ea1f82449c89310f2220426588869127224c43a84d310ed224e26684df10fd) (ReplayFast.packedGroup 6 0x1e842c28441058601b4035806900ce108c3c08741095e0f743be876509b213c44e787910ed225d43bc47418882108c3c088e50f4216144f887950586126430583b50ef2028c4e78764855f27240f388b711ca1e843ce85a113e21e54036806b00d200b401884010dde1bc438186f30e021c4c2d885b509f609144e384490e820b742b087790a3e0abc46d49c78b421bbc38187010b6a09140f3806b00d227b44e38778939322dc4f988e50f4216144e4859493e7110416183bd076a028c3b283cf07921e24211878093931e7420088e50f42168437787030e0216d412289c9116e16443a0860f0eea2736142823a8e830b0c38f874109320ed41d980a713e628024e4c8b711ca1e843ce85a10b0a27c43ca82c3080227342ca86ef0e061c044e485b0939b01b403483bd095e0ed43c480a3141d22de45b89cc940328643c848b7916e1dc4161806d00d200b40188a0103f611243b283dd095d27363ce88e50f42168420089f10f2a22dc4e485b10e0a1bcc3788585088228bc21189cd0f112726036806b139128be45b877111ca1e843ce85a113e21e54161806d00d601a401680310802112425783bd12361bbc38187010b62272627d8564916f1dc447287a10f3a16144f88795058600b401889c9145e1e0422484990c160ed43bc809304f21df41e288b6945f23943d085850882108c3c489cd0b42100437787030e0216c42be85010f1927264f88795005a00c450081f50892182c3bc49818e0a27740e8466f8d0a19ba4bec5bb0aee17044c0878c91cb27c43ca88e50bd22722472c79d11ca27c43ca82c300da01a420085f512fa12ba472c02d006211244f8879514321e442be88e4945b1d9405187709457081c4c24a298a46289e2d385cc944b096411d4a2380fa0e8a50dc009060e02ac1dd4a1784560b4a4d5c09303a51116004807313711106161806d00d200b401889ab14361e342228441088e12bc2ff8a170f2a137c3cc4a218bd2287e29785da932f149c2e544458af20b0c03689ab00d200b40188445095e286c4cb8a1f0f31265e3c68605132d287e50d8990943b14042d84a1b805a00c42bb857d088d286626c877c8dbb1b7c36e4a178bf612ba4a2c945073526ae161802d0062285c23f849912be0f543cc89ab088d18e631c80468dc71c0c37188e281d303a40684a17805a00c41d28440939301b403589c8942b17b44a848b783a222dc2ca46bf8d821afa30dc61b0e02281e2d18a069427002407089b89417024c0e84a05853608ea501c1e913ff0fd4386461d8c3a19840de49f58be601ac034829104360b6a4f5c5a312f5269e2d185b08e1b168c2da46258c361b8c2b642c3934e27f416189ff13d627d43ce87a1089610042d0806d00d6280c312870d0b96147c2b189bd0f29280e2d0806d00d61bfc2d884fb0aca279e4f8879493af16d41fac70b0cce06f2161c9d713d627d44ff844b08020134024849108fa0fd416189e70f3119b630e866d039d279e3ce8a030c0e1e543d0879d0b4228142d889e70dfd281627f879494071dc43d085a1009601243bc82a906ae1c3431286ff0b6a091450542c393d60134024849108fa0fd43c489f50b22183c50182c3059a282a501c9a713ae1dc450089eb13ea1e744ff87a10896100450189cd939a1652501c5a100d601a437686ef0c4a186c38687010b9e16d413a824505a52806034806703ce07bc0fd876d0eca0f64045c08b0199275e4f587a113ea1e742d089ff134e112c200806b00d2280c3cc8a0503ce27b43bc8a130922275c3c48a01039a1e742d0805d0dfe1c04312861b0e1a1aec2e78483090a0d54085827e94271684035806905b60b7413a82450b9e283633b85b4940b2834502879513d627d43ce8a030f321e842d089ff08961004036806b0b2a275c2b2856309f6147c2d88a118cee172a4ebc3bd14061e644f589f50922183c3c489d7141f0f3c3b24a0d940a1e544f589f50f3a1e842d089ff08961004036806b009a012437686ef0c4a186c38687010b96173c2da85b10a3e09d412284fb0ac2124423e83f5141708f43ba4a0989da1da2503c4ff0b61281650189f10f31280e2b989a6940316d412289c7938e0b4a4ffc9eb0f42269c2c289fd8ae61e624fdc4850b6a27e648486ba93ef01a403380a30442032a4fac9a7009a0124216843708f927ce183800a93e313ac3be49ef84ea073a4f6c06900ce079c0fa820d0ee21d9405183d9019527ae016803108ce11c42228579134d27a6051894c939b0f2c3be49a7934e27324f3c6250e1a26f62d389bc938b0f0c4e249e5877e0e0424149e38ade1e624f0c1cf13bf1c4c4eec6f30cd91b3637986cc93b71c5c310839a93b31b8435049c393860e724ebc06900ce275605182190195274e2ca89d1878a1df24e7c3c9041a16524e6c031005a112422e8446817b030405e80748d471a8c30d86bb0909272e034806703ce083406587649393158c2b2852f0a1a1e44266878c938f0a143ba49c5826a12124e1c6a30c361bbc2ca49c185da0e6a4dfc245037926f629185ca9377087c0f049b986520ffa2dbc5a30b6d1a0e38c82b50c47188c34149b78a0216da4dac5a30a0216ca4d9c27503c926c609988bf917e011a472c06d00d600c4017852f11ca14742af49af8b4e149c13c88da935b04bc13b82b6935715dc4c848e580da)) (q (ReplayFast.packedGroup 6 0x12ba532c7510f02128c143828900b606cc53287810e5e133451f8511109d28de25182850ffa28dc0fd87e50f5e094c0a486b694cb095c0a382dc913306cc11685710b3e28fc2ba83e3004206040c581588e03214438088570aee15bc44c884e92a7051416e4899899a2152380c4a3051621642d08637036617f414287fd0b1a1d443c082870512016c13a89531132173438887030e0228fc27d85b10802101c42583f714af0dcc1b38562947f15741b485649133128c428828b14ad18de42888530c6e226442a49bf899a213a31bc5710996213a2fec4a30bfa18dc3a88781050e0a244a3805a8bfb128c2fe88550516216414287fd04ea214c4df8a6d0a46277e2c681cf13be289a4dfc8530bfa215426f884e918b137c42946df89460a2c53345fd8c6e128c14287fd051621642c687510f020a1c144805b04ea181c2fe860910a6215c42685a10dbe173438887030e020c243a88781098223141b98a070802101c53c46df89460a2c532463790a218dc51e88548cbf1bcc3898a268c6f2144303862b90a6135441c44a39072128c0d9885309d6138436f44a3907228fc3fe863710aa1624272884f14da128c11582230f5e1f941e885950dde1c0c32f89bf0475128e2518839152e214431b885509d6214c3c0875111ba18ac16d8143023a046409f88a387ca0ed231bc62b10722a5c42884a30ea21e0411682db0ae2213c270885311ba045c121462b90722a5c42884a3114628fc3fe87510efe1e0454c884f152621542c484eb14da214c29788dd0c02182c42c810910ae21342d083cb0b2a1bbc37887030de61c0438985cb08a6113c023884b0c6e037c37e88af0c561f945418a8715112a6627284e110aa181c4294a9789b2133c36fca4310a91b5e36f86d6949b29342ca4a7782a60602251c7810e5e29dc41c8a9710a2128c42a84eb09ca214c42781b30aba158c288825705b2051c4a388e2894720e43c0822d0ae2167c42784c109c2214c0d9855d0ac60b6c251836511c52a5e3c0872f09aa1364267885310aa213c0d9855d045a144412b82d494ef228c51f87fd0ea21e043978a9310aa162441c84eb09ca1364429884f10a217dc300860b10b2215c42685a1079629b42ca86f10de61c4c2e5844b089e212c4a384c309822a5c0ae830705a2016c00580df14ed29b60f78a6c952f16843a887810b96113c42589470986057402d8a9581be08f2330c6f30cc11b5638186d49527181c534c8531072138452148a38a3e228c54981b314d12a4e451851f1526095c3c0872f04aa00fc5378a6994d2214a549c8a30a3e1e0439782d505b208b442a883909b213ac272885110a6213c537855d0ac614440a3838b151f0d9426048a3947e1ff45478853036617dc303860b10b22154426858d1526091412982d10fca228c41c83cb145d2a4e54788530bee216430088570b42181c42a8a3f0ffa1634305884d0efe20e41e58a9303ce088c2ca87e50dde1bc438186f30e021c4c5408a918b422a1c2958a9095272a3c429860710aa20e4272884f0c1621341e585f710b2180442b85a1147e1ff42c681b30efe0b4c2bf812d0fca07bc2ca86ef0de21c0c37987010d7a1c4c5438a81124e2a4602386370dfa18ac5448a82951f2a3c5334a4d949a1bba547c5f310aa13ac41c4a8d871212b2545c4670bbd2a26282802a950f1074542c24d0b692a0e2d985b1049a106c0154a8184fa29fe22a85ce94fb094c11d4a7b80f209340df4a7987ee212a53bc0a5025518c601586b50c6129d627f85b294e7101c4254a7189461592537c55d068e158a536c57f0fc929ae30d89bc94d31774533c52310b12996303885914c7148c4294a61828e0b6252fc5a10b65297622583ba94b7101c5034a5990a2295e2938858935726ac1dd4699805618ac37e8659033d1a2634c86fd0d11295603880f9011d294e122823a94a31694527c4070b6118b6316802a949b1c0c38085b29497147c2f24a4988e21792523c11701ee0532522c5a10a0e16ca51fc21703ba28fc42a815f10a220e42678a438ae2213a520c303076528fe10b81dd02be214451ec4d9107128ee29388509473047c12148a383ce07bc3f2825305a5144628888a2946f08040f78827050a1ff251ac15f03b928ce38286bd083a16d4077848494630a644594a2f917a165250ec43b087a00fa136c03b007a09b2494c28f013e077a471c34707151ba6176883a8d83006449446a78d4e238c36086e8943314dc14e85dc941f0efc1c789c0940311ec2ef49f38eba016a4f8c12507751d663ac8737001527b62f285db0516184a31ac6fb0c6a011a4f1c29b03c927262f385da938f1c0c38089a38b4628724c0c5a10b6125f628382ed0d8b16c449a839a8d4b1bcc35242af8de61b12018c031055e278a246c2e3065100c6246803092bf09e43a04031855e1e642b9803088830ad433481d080630b0c157879908821dc43ce806d00d200b40188401089212bc30285f10c121e543d087790b42163413c89a30b9a186e30d87108e8325ec0f4898088831e74157879908820b0c200874108fe108c1ed895f0f0227dc2f886090eca1e843bc85a10aea1db445bc24900fa07fc4cf897a8e830abc3cc802d006215cc22442af80d6019c016803112fa22dc4e482af0e8211244f68a190ef21e444ba88e58ed213c43be474191ca) (ReplayFast.packedGroup 6 0x2cfe0ae81a703352cf629d805a967722e42ca4b39916a073a59bc279039d2cd614a8a0096672c7c3974b3189ca1cb2597c5a112f52cb6148890e965726a43684b29839e1c9a58ec00d00222c72593cb1f0b292c9623588d29647003c0068141024a030a590c6eb163f0f143724441801e003406680c9025a024c2204b1d8366060258dc5370a6a016a58cc035001a00440be8181031e06da55bc00f001a2ada58bc45d07f62c044914b1580ae1502589c28b0e512c4637086fe961f04740a74b0d871e100c4c94b0b849206f2178c32f05e108de11b881696130fec1ff8107067e00fa08ac61702292c1e23c8b058a721792581c5f915152c0608f80aa822b0d7c08a88a495ff057c10f817c95fb09240ff861c95f7001c00b4af98292033257bc4570a592bd617b84b895e7115c2e54af18dc219740e04aef871212c2576c38f07e12bae0df83990b292ba61e4807d1316233646681be95cf137c3e84ae58ae6290a571c9d9073d2b860a484aa92f307fc4bc463f8c7e116a56fc46908ca2a7a28cc06900da00c425645178a2e1462161cadf00d201b416184b093ab05241ee89d495bf01a403684ae95bb102c1cd4adb8e32173a56cc20503fa20ca56bc41b0a1216c256ac2e1067a0be24fcc9f9090d2b4e4fc848a8c4f189c3164ad1871e0e6a567c9090cd52b36101897895972424559437f80ca0dfa564c36b06512b1e1fb812307f9195609b86330ca90cce244833309092b1604980b4811b03e4038808c95870ce430b4ac1877a0f0454987ba86770cec1c5476d8eda001400386d894e7105c5394abf84322a221bec41b06f92ae630b8ab911492af629388809577112c54b4ab988a62aa41aa841b148e122255bc0a301912ad61ef8a929553114c5544ab38cd61c440e885cf01262412558c22f155f0f7c2cf4aad95560eec2378a9e95570c2454f4a6583a2299404b4aa986aa120a553c3c10b292a963b888b30ec92a8e17683a29543047416c4a9f800e001400c4a9d8312055a20ac419082a185a478c07d11e2264e1e1899286bb0d7445f4a9b8f1e22fa54cc4f1107d2a5e1ec8a9381460ed2202c40506fb0df42414a8f840a1652544c0a303bd2a0e10d882a95031bdc35f84828e33188c38c4a798a4e29b63128a698e22172a533c06500c212223c2c785000e001433d4a658c8618e252ac6250e21291e09b862f0ca928ee20a82ef073528de51b820b04021f0251bc7c7040a1f820fcca3703f208143ee4a378f8207bc3e1491f90de101c431491788f211ec003437f86fe0dec45f47618dd61c0c35a86fd12da242c4da475f8a02200a3aec12301c91d6e43e84e70fb51d5e00d8017076d1d56280887c8ea7148427c475189fe140443b474f8b42208a3a6c74d0e9e0f2c1e887b28e9f20f41e787ac8e9b21bc3dd83cd10891d2e27184ed10f1005603380148e9321a41e787b48e8f029c0ef47458b4a2052379c67b080e1bca3a1c01b0032132239ec1fd03791ce633482b28e63162c48f400b8e72002a387c72f0e1d1c0e39587028dfb1c9c37e46fb8e7a1bea379c7330de51bae39d86ea8dcf1cfc37346e58e5a1b9236cc7250db11b4639086d08d6b1cd435a46af8e461aba356c7290d5919ee398867a8e370a1448b405b8e3e016a00ac00d002900860068020803f017c00f405b8e36016a003c00700b50016002805a80171d6c005470f8ea2002a381c74d00151bf63a4800a8df71d7c00546f38eaa002a375c75d00151b9e3b0800a8dcb1d3c00546d98e8e002a368c74300151ad63ab800a8d5f1d1400546ad8e96002a33dc75300150146028800a809f013c005401b8036002a00cc0190015014e029800a802f005c005402b8cf600aa023c6b5008d18ce36c86328c5f1b64317469f8dd61b42321c6eb0c85190637586408c4f1bac31346938dfa1a4a31ec6fb0c7919d637d86748adb1bcc2b6469d8e061aba342c70f0d591936342864c8adb1b942b6469b8dce15b21c8c69d072118f634d83908c771a7c1c840478c7a011a319c63b008d00ae319802a8c5f18bc01546d38b461b4a470c1ed11c125ae003896a92d3001c4b449278b0a249a50dc007143525be00d896e94631634540495d80d625724fbc01b146124a610c89288bc717dc2f1496d83ea246a46fc01b11bd068603181a0826f018409b413b80c204ea09cc0610271067e031819e870701941c1493d8b4222aa471c5a111b523662d188d891bb01b447148b387be27da44cc01b12790c2e009896c8047006c1854015802a008a1c5c06d07150e36036838c811b003c046408f801e023a0dac06b0369052e034814a80430054010414d80d20532380c01b116502ae00b80aa82c700640b142f780260bda048c00f012106de03581b6829f01a40a741678032059a0b4c01902d1059600c816485f3004c17c42fd80260bf20acc01102b1055e00881568de301a452346df801e295217dc01305f518de1ed83b28bfb04d40ff82b48947041c224803d04e50b0625187510f020a1c144805b0bfa0b0431b81b311ba2a3c2b1465f8a46197a31bca690c6e214a32fc275144d18de42a84a3050a1ff4145885904ea1b7c26f884f14da277a160c63710a217f425182850ffa0a2c42c858d0ea21e04143828900b609d43978701109a0e1c44c8855146e29941608a3b0cbe1bc42ca83bd08ca))) (q (q (ReplayFast.packedGroup 6 0xcc0a78aa30e421c9c39581e9037200d400180010df609cc124839907720ef41ef86eb0a9b22f44b643b98c761cac1248aa30e421c9c0f4800f001a000c00080c501260ee43758589117607421dcc63b0e56092405d87330e4e15cc3978417140505060f483f4817700d401981b90c760ee4139871d0e7e119c551872102820e6439380bb0b12163c39d87370be2176c220c53916790e66001800104ea2ba20a0c3dd001e00340a080a1018902ee00080030e3a1cfc233863b0e560ee437d824915461c841ee872703d21c7c2208acb0b4a19ec49183b30126028405d81d10cd627743378909124a1a0437c81bf05660e642dc854d0bb61c04545454d800600042fa854d00150e6631d872b0e4e10041cc84ab12da17c439d4acb8e4e18ec39581e90002000c1dc86fb04922a8c39083dd08821c7439f846716da024c05d81d10e8219ac3378401124a1be456584ab0e5e17c457586ea96db09241ee800f001a000c00080c51202248c096872f0cf60ad4206867f121225ea38ec63b0e56000400183b90df60924551872107ba1c9c0f4871d001e00342c682790b422d340e88093018a04b415a867d11d624643688a64969b092445d43b987721cfc000800316da117433d85a9169a0e3c31d872b0e4e09e42c681e916852db631d872b0e4e0ee439f82790b1a2d34000800303d22db404981d10cde1be42b78b270dd52dc62b7873a96df0f142ca4b6d95461c845b2c3dd07692c8e1b883b29637090c39443b995461c84000800307ba119c2f585db0bbe06642b786eb16360ee405d80a116ca12ba1dcc3dd0e3e003c00680c5077205043804b1b83322a8c390800100062c8c02d8b1b0a722dae00584d30eb12c5e0198003000209d42ef86ad08c22c5a5b3c24903d22d8e30e8712917722ec3354ae984761ab2565c013001e0ea2551c7270c761cac0f4800300022a8c375858916c61ccc565840116ce1bec574870f0026003c1ea83a896cf1c9c2bc872f00fa18ec39581e90006000455186eb0b122d9a5b4c5cf123218fa565c001000618ec395872703d22a8c375858915961cbc03e8b6791ea273a574c24915d12b2e5b187330006000455186eb0e4e162431d872b03d2004c0078acb0cf615e421186fb075209241de88bd13152b2e5b1873303722b2c31d872b0e4e09e439f800100061ab413a80ad006a00cc4808579160209cc11e4acb96c61ccc393800300022a8c37585890c761cac0f48b670e7e16a41ea85790df62b2c5974b6796c61ccc393800300022a8c37585890c761cac2bc86fb0b4a1d04049890096cb0da402d4b638006000455186eb0e4e162431d872b03d20f3c4c586ed116a073c000800316c61bec393863b0e561ab413a8aa30dd616240f485790e5e294c5744b638006000455186eb079e1c9c2c4863b0e56262c377892516bb07a45854aa38e4e18ec39581e90006000455187330ade1bec5ae8b61849201f420b83c3037e199433086210e0a0e742b5897a96b318ec39587270066000c000827504f21ab439f85e70bbe11c458bc75d04852a8e056800300020f6c2b9872f154610042b786fb081a2c5c33d4aa38c761cac00080030ade1bec124872703d201f40df86650c422d6400180010dca19ce1e38aa28c77000c000863b0e7619cc2b786fa96bf01f457846738002000c31d873b0ce62d762b9870e96b70f6c1da4b598ae21cd2339c6730e6a18ec2b8873a8ce70004001863b0e7619cc390822f0e5a13a43918b1d1663138400546738e4e0004001863b0e7615d436c86730e7e14040f6807d038216842c680030002197433088b50e0a074c2d88093082e1034399867b07b6248a595c99f0b6518ee394800f00060004008863b0e4a094c0e5857f04461cd427386ae8c77000c000863b0d5e13c43724a018a5618d2368c58d04fa074408985ce8c771c9c0f786730e7e16345988b590e5a1b4439983cb0b2a1bbc38e8733083a106c2d084170056101c2c6863b0c491b46339873f16621c9c39486d107aa1c9c339873f16621ca4368858d03de0ef42ca86ef124a000c000872f07ba2caa368c72d0b421634001800114021b441e88b5703de165437688b5168e13ec52681cf048a261a04ac09503a128061158a0096b32cc4339873f0e4e000c00086e50b4207bc2c6800300022d6438784e50afa1cd25acc3c50b2a1bbc48485b109f62d1c5abc4e50e692cc600180010df615dc598873496ab113c2d485cf07e209d45a9c0cf04792d463778b4f924a26a24a5c60112952d360008003169315e43874b438c4a2c4e33581ce95f3107c2d84399877a004c0078003000210041cc83a90e1d2806007800d15f11bce1f18af88ce72c4c0008003169219cc50087270bba17e42f985f70dd6002c23886f29217242c55346f38e66000400186fb006619ec3ae86f30b4a1ca42c48003000222bc11e86d9048a07bc2da84df0e0a1cd448e857d154e1cba339ca0116261792127c62f0ce6093a500c00300022d0c50086eb052a11ec2ef85f70016000c00084eb0dc92d2e20b8a0694030a542f98a00962b015458a4b43968614dc5a58b430a6e14ec001800100161d6426587349687016c29a8b43169700d401b8b470a362d26394828b14492d1e009801109712d1614585de9687016c00180010a6a002c39a853909961d625a0c20715d1) (ReplayFast.packedGroup 6 0x11743d0877d0f0a16142d0840d071e16544e186ef0dda01ec477869d11d60e6c57683ef0b96173c174810f06b917ee5158764896f12dc2ff85fb13ce1e6225bc4b705852db60368069145b117425449cb83ea272c1068a2c96d7169c2e54b59938e1bba5abc0e104812d364ec839896930fbc27a85ca968f103450346c589fe1b12392c72505692cf61ed82c28a33119c28c4b3b80d6019c0af821d02fd2cce2d38624965b08140e04b2983661572593c25f04752c8627e84f8963f078445d81de84bb096c12e803e963b11cc06e83fa86fb0d34083803e86f3057426140ef86fa120c242837901de22fa58dc2950bbd2c662f68b178a762c2614985dc8dfb1dc400280070df92bee3008ae98366159256fc919021a2292556c1e9039d00060008b089557000456f4aa380022bea28bc0010a2d2a7e0008aaa943b000454f4a0380022ab2028c00100a1013e000804e802f000400b40538002014a00cc00100311d5e00087568037000400d474380021d0a288c0010a2127be0008a1c9243000449048f7800223da219c001086500fe000803e8e7f041c07e823e8e7703fc16c4737849216e239ac217050a28d2399c21703c51cbe05481de8e5b087c2cf472b85222c0a390c5e90bb919ee2a984ac8cdf11cc1da41d795fa1c12009c023077500361c78624800702a40f240018e5a075c39d800100060034357801309d21cd2006c0130e6a000c000800d099e1d620ebc72d00262d5a02dc45d07ed00de1c3855a806b04d4059403384f622fa008c5e90bbd003e265800a801b003c006801115fd004e0078003000215fc2b886d90dd6075c00981e7040e077c05187208027000c00085710dd615f4397800f001a004c1e483c10e421ccc4ea80330e55004e00180010ae21bac2bb86fb00b616543778909006a1cfc2d081d7000600042bb86fb0026002c27f866e806b000c00085710dd615dc37d80130016016c2ca86ef1212281c2be872f0002000c2bb86fb0802105c20687330cf6118401b4033806a00cc2bf8577055a09cc0eb800300022ba2086c10b021a173a01bc1d70bca000c01b83f708830db4194405b83ae000c00085710dd6003c2c385850e6e1cfc02d81e50152110426483b10bc9016e00080030ae21bac2c3873703ae161439f8b07001e058402d847b01521794394c4bf07751c8e264870383b60eea0ebc003000215c4375801300161c0c0eb84ed0d5d075e01a8723001e00340088b1903ae05ea391c191036d1c0e394800e8cdf27bc2d940138026000c00085710dd615fc36c8201040a1c0c3378722918f01f41cc40138006000446387030ae21bac00987590b0e280c2ca86ef124a003c3568aa30e422bae10c8acb814624ca551c57d0e5e0004001857f13521b62463c0030002004c3ac88c70dde24245518b46956f028c1ee89229547000400185770df615fc36c84fb145f168c4554a038afa1cbc00180010ae22c82463c003000215c437585870afa1cbc0078595139e136c1de87210e46087455b40138afa1cbc00180010ae21bac2bb86fb0afe1b640098011097213ec2d18a030e5608044558705123a231c39f8585164d231e007852f098605844a3805b0546231a501c003000215c4375800f1406161439f85f71659280e0078a030e530a143944a038002000c2bf86d90ae21bac33786af040a000400185770df6168c0088013097213ec2be872f0ae21bac4f78b1f149927be0008003048a2ba245ec5a70b16173245dc19502c91d860cb81648e4f16cc392c9090cfd1c762fb863a8cdf003c10b8b1c8c770a442ee400f801e1c94393863b0b1222ea31dc71d0e660004001863b0cde1ab413a800f0e4a15ec2ba85810afe1bec375872f0782294c3b0471d8c761cac393866f04f21cfc0008003001e1c9438e86eb117a17d4005857f09be1cd245ec66f0e4e18ec39582790e7e09d4545471d8e4e18ec39582790e7e17c458b466f8cde003c392863b0e561c9c0fa88ba8cdf003c3928b290cde1be438e88bb8aea1cea38ec00f0e4a000c0008581166616522dec40d0b4a16d21ccc38f081a0e7205dc0df0485003e39487270c761cac05d81b9006a00cc1cc81210246003c13c873f0bbe08ec2de8272801f000c0008aa30e42003c1ef86eb0c760ef439385890e5607a459d43998c761cac39381e915461c840018001001e0f7c3758589077a165437688b513de090a007c0bb15461c84050800d001e031408d8117163502ee05d8aa30e4218ec39587270066004c007800d000600040a783990e7e163413c871d0e1e0f642bc83a9018a1bec20080930b421d0238ec63b0e561c9c1cc873f04f202ec399858d03d2000c000871d11761baa38fc417165d1c7631d872b0e4e0e6439f82790b1a02ec019814f15461c840f4800f001a000c00083df0ade031437d8093169a07421dcca31123229921ccc00100060e64238847900b600cc3ae86ad053a090a1ccc3b90e4e1c7438f824507322dc42bc872f01761ccc393863b0e5607a445dc3c116751c7e39383b90e3a18ec05d8033029e000c000871f04ea2d642ef85e50dd617a42208b6a8e3f02ec55187210e4e18ec39581e9001e003400180010e3e074404980c5077a0f7c51786ea8e3f1ccc00180010cde1be42b786eb0b2a0f045a4471d8b12163c39d8737088227221dcc63b0176)) (q (ReplayFast.packedGroup 6 0x166c0f042098412174e23c85df0bca165c59142098ad215cc2b8856f0aea1e642c7875d0be217cc2f785990ba617944d889e710e2215c3f9880b106a11c44858a8910ca056c3de84030fb2082447849e78aea15c43cc875d0be217cc2f785991362174c2f289d303be049c48d815b0ea2279c504c7ef13fb1fac27087e293cf15c454489e7106227d6265882c93cf15cc4fa89e70f9527d62b884d115ca09242b388ab0e0a19842688acd0f69279e3e784b70f45274e2c7897c9363163c0ee897d9006132c40345d38eba165c2cc85ef0be617c42c785730ae215bc2ba85d312fa26640ee8803100e13843fd4999832e246a4bec97d1016262605483b492fb0ed405480a10fba20043fe87f912eb12dc3d3491b805a28723aec5df0bba163c2b8856f121614dc3ae887b099622223aec5dd032e14dc2c785710eba21dc40381dd043e13443ea490b805a11ec48b80050dfa006400b81e48ebb151c2ef8471151617742c785670ae615c42ba81970ea21d74485880110d21fa40ee88ad1505242e53985b08ebb163c2b986ff0d0a246c539890b0eba204a48dc571100221a40ee84d1043e1f3a485c6ff0d0a163c20b875d0ae220643fb84d103ba087c3e2475d889615a42b382430476033c07d83f10eba1ffc03981e48f33159c2b985710ade2144441879912162a2c2ef886b089611ec23884170a92217c29b87510b621bfc3428aed103624560678242921715c443a88bd8bde1e8643f879d89c221023ccc57110ea15bc441857310a215d43f685670bba17c42f985ef0b3221ac417887f115a092425b87050f6e1984544804d10091e363db84b7105d14fe2c5878c8a7b16145b744438a7a016429f443f887e00ec22147958b422ae2362c5a30d891e461e18ac08f1b169c53c465580c219523c4c5850b951e0629388bc8efb14cc1bc47718b522bda03dc36b00f51da60398b008d830a6c40d4549805a00140038758821f0a6c410406f805a0014003874280db1f5c0af888080d700b436040678c9a1aa202ec41711e100b6016877c809b07a40de404b825e26c2024c44f080e120a016c5490f1a00b43c4806d00d601740258049009a15dc2b8857d0afe1e743cc87810eda01bc1e584fb09d613c426c87950ed21e442b2855f0a5e1e8430785a30a0a1614156810f00ce1bbc37686f70ee2242449288eb0d7e07bc5188a8713522ae2472c29b03b91de6051821503c11dd605182190a311d962c28453122901be2a4878d005a1e244c48781082e15c42bf806f0eca1c144d34765805a1e242a4878d0ae21e641e0804d009601242bf876d082e1a9448e8595123615a42c3877113261e443b28b3b11c916e620b89810b0a242a037c06f009a012c024876d13121e0401687890f320f04100877912fa08043bc802d0f1226243c084170b721dd4122899880cf01ac033897480df013402580490eda01ac033806f0f3208140f782010b0e1da43b8877912ea1e42037c569009a012c024876d13121e040168789082e01bc3b2899303fe07b435287790ee21c144e9406f83ce01ba4e9c9890f0200b43c4841713ea26043d049d180fa07b40df406f87be01ba4e5c8e106ad2696229852c9323147c4c8499584f22ab24c8c1630985263e0af8985814607824bfc1a10571257614585dc8a9326944ca87950a921e844bf85ef09662572333c66712ed15262a4897e92fb1c1448e810f0ef915262a4802d0f1215bc3ce8501082e260438282af0efa0bb425a4949941a1732459c41713010ce619c8335091517ee35283988a9315cc3c044b783fe2d82161c40702aa19dc4c04155889e252203dc2e3004501a62c68b36805b00b43be403181e20ad2016c02d0f0227f4016878109ca15f43c6402d805a01ec036806900960124026838f00621e141ee8a2c805b01ec1ee802c821f01ac033804b009201342ca84d909ca13c40f387910f1a1da44ba81810ee205540f7876c805b17ec0168779021e1e8403d84b70f3a01b403480670096012402682c30c12182c3cc8795006212a45b6844b0f0a10342a4839d00ee03341158a088a9316142d086a10d4a23ac38285cb0a9226022fdc02d0ef20ef4161860913a21e62016c07b07ba00b2174c24b047310842da402f883e0ba41cd402d821e1e8445987990b0a12dc3ce82ad0b4201ec1c9806d00d2019c0258049005e00b4026803116da12a43c2844b081a0e3c4be85fb06ae173c3b88275014608543ba80c504e61b7c11c45fb91661e64389891d0bf525f64e5858500d2019c066807713a2270a459c10f0f4201ec4be827911661dc24bec10f0f4201ec056897d0b1a2a924bec06900f60f8c25b879d021e1e84018806d0952112c2d085cf0e22242403d83e3058618143ca8069006201b425484b70f3a012c024804d08ba2d1c3c2406f80d2019c01680cd019601bc04745fb821e1e842c2807b07ba272c4e9410f821e01ea28cc16503c5043e1ee806d00d200c423384a880f71d9425b879d00da01a40258049009a00c403d879907b612a422e8785081a0e3c08785710f190d7649a8398821f12dc3ce8b3d0be21e842d086050f2a1df41e3897c80f726443b285fb00f61df41ae860b021d0d763b285fb00f6263c25b879d0ef226141248b40821f13ac3ca407b879200c425b879d00da01a402e804b0092013425685190896) (ReplayFast.packedGroup 6 0x161404186ed11d609d42d485cf08b2246436c87e50fc60f14377890911de1dac452876d0fe6186e2bb861a8edb0e3c1cc85bd005e03cc30b46d98fc624543f8857d0c3713943f540bf8b4e173a041c9150fe2020c1de861b0fc60f2c27584d909e21fa43f787ed0f821df43b68b79017d186e48a87f10fc613ac26c87ef128e1fb205fc1250769020e48a87f10e461fd413a8b930fd2020c28f80bf0fde137c3f5857d0aee1f943f988e3082e186a05fc083033224543f887230fea16142ca80bf0eda251c5c440bf83ce24543f88129024a04841da83bb0db21e943f184d909e21fb43e08307097e07843ee8895036605fc05f8b8e8db308340fd87e1051e1f72041c9150fe22e240168b930fd224543f887230fea16142ca8b3d098613043f18b85032a0c2418384eb09ca1f743b687ef0fd607ec09281210afa15dc3d286d90fca1fcc03a8077010614445c5837707160d141fd87e7009224fc1cc4b93922a1fc439187f50b0a165458087ef17262cdc3f68947167a130c5c2806b0fba04940fd83b507ba1e9259bc915166e1fc25c9cb010fde24543f88b8903322de40f389150fe214c43b68125076a0eec1ee84bf0f4a07845c8c1fb0fb92e3e03a86d8971b182c5944b8b922a1fc439187f50b0a16542ad855f058e225451b87dd12622e263f68b3789b21f8a391c72308f22cda59dc5ab0c492cde391812916752c0648a88b90fe12bde0a484ae8e4724543f88723159b1fbc45cc4eb0fc51c8e391819916011c8e5668b370eda176c2fb87e10bea1fa413a89150fe21c8c57b87dd112a1f8c1e588b912d92e1e0708052970b24543f8893117071f0427887e28e4724543f885890b0e1f743f683090e452e062d1800c96ff14d42ed4b7b899a1fb25bbc1b105b92dd612c87de96e315dc3f589150fe22d8627287e2814b0294027433b86c60cea591c0dd009d28462d089810b1a28424fec5a1130219dc1ab497182b625c248ac575122a2c8c4fe87ef0bde11e423d876d14321f7a591c57513fa1fbc48a85ef08622c8c2ef49158aea15c43f587e3122a133c3f649158aea1f8c5b887e90aea27f43f786050ae21fac2b987e505da2d8448a856f0fe6251c1ed876d076a0ecc08f811901420c1c25784ab0f4a0e2420083c70652268c1ff87050fce1a945684b718aea15c43f585730fca1f8c17687f50ade1fcc2808b6f882e26045b6c705055e12d25b0c5750ae21fac5b087ed099e1f8a5b0c57513fa1fbc2b887eb0efa1f0427487e2922b15d43fa85730fca112c5b88b610a4e1fb42608b3d16da01545ba8b6f08ba1f9c1c7891496df0dbc2ba847d060e1b6449d87de96db15d45b085270fda2dc4260836f16da15bc3f985710fd614042b987e516f61db43f489810e0a1a9423987e3141e1f9a5b0cb7116da112c2ba856f0fe615c43f58b7716c22dbc3b6858b06de2df626087ec96f715d45bcc46908ca1db25bbcb7116da112c2ba856f0fe615c43f58b6f16eb15d42c5858d0fda1f745b9c16109852dc65b6844b0aea27f43f7856f0fe615c43f5851f06e62d845b7876d0b1614cc3f645d18c4a1c442e84b6f8b4628444d14b6d8aea15bc3f985730fca105c5b64b618aea04a40918b6096db1fa4206845d0fcd2cf609484c309820dbc03549fd8aea15c44fe49c78fde148c3fa49158aea15bc3f985a10ae61f9420689c7122a2cf25b0c2430fbd2cf62b985750fca15bc3f9840d0ae2268c3f549c78aea15bc3f985a10ae21fac13a85cf138e1c4259dc76d166f0a743ef49158dfe1a141f889150fbd253e117894e964706642ba8b018a6a2b343b64af785361f7a566c29f0fbd2b0658885b095730ffc1fb80fd01c52a9601c8448950701cc0714a79805a177c4ba85da94e700b40028aa28f1b21443f6878d10d528b6539884d081a216a515c5710f331e6443a8a1d90ee135441f47998f3221fc3cec4cf10851e66265879c8c571e6431549e7867e0ca217dc2fb07fe0fdc07e89b1869211224b2c0a107691e662b8856f10f617bc3cc46a3878604d43518992917b056c0ee403580fa07fc01a462b917a18ac2ee853712c918ae2b789b10bb6066429a862b0bf926c609489b108f217f24d8ca19104125962b785df0ba611ec2fe48bd8ae215bc43d87999112138442346fb83321502315c29f104117f60168007000a1bea104c5f113622a2a087c56f041217f4441858f021e202a2fec2090ace15cc2b885750f3211e445e858f0bfa26c42ed853506e20ecc1ef89650c56279c26784d510ed279e3fd87e30f5a0a4425b882492cb15c443484cf12c917f623c82750ae615c42ba85f10be617bc2cb85fd10da135441e45fd93ce213c42987fd0fca209c4568a9304921c2c3d786230bf9279e4f384cf0fd620b440184b715261ed24f3c8250ff61f8c25b8a930f5922f62b88875117a279c417857310a215d43f6879908f208244d885db10d60dc425b83b307be1eda4f3c57110ea1e6423c85f30bb614d43d0479984121e644f3882f052a0a4c2a449e78ae208243cc8875117a15d410487990fda1d7440282490ae621442b389b110d6105c0a0c14112f526c601683db08ce0ed42ed83b312eb049438047998eba15cc2ba858f0fba1ff43cc86fd053a1fda3ccc295024a11ec3fc83b507b60f7c4ba88008ebb00b415182a100d6001c00287571546)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c356853909912f3e0b981e5150609bc5eb499b87920f143d641738546000a05ec5850b0e221405e81730152266c0b08a9f12360ecc5d7c3730981266e0b985850b0e22140538baf0b0a161c26388848dcf092415a41738b0a02f41da8587110a0edc183817303ca04a418486e7000a0a5c41141738b0a161c5e98884817b002c2c2899b0b0e22142c88bcf060e0ebc5f68be702c22a7c3738bdd03be08d40b980bc97cf0ebc5f34bed8b0a161c4428bcf075e057c5f3c1e517bb208c5e8c30913ee0a5c14c806e969f00d45a78648979f16142c38885113a2f42555c999098d266e2c28587110a2f3c0af816117ce266c2c88947123624a405483b707762aac3ad857d07c92f3e5f3899b0b0a161c4428bcf17da2f7429984c897db16142c38885133614c42644bcf81520a3c0f2499b8b0a161c4428be113361f6c2c28bce97d713ac4244be98a0e16c25f3c585111616142c3888509da2f7c3ed4be5842e099a5f1c28504792f86147828d0ec12f7e0af821712ea266a478c40311e12ebe18386e6975706442b0417381b6208a005c5870b0a002c4428baf02e60ec43608bd082e7002c2c28587110a2eac0b98baf02522f7c03581db076e11942c8858107c92f7e2c2800b175e2f7c2c384c911092f7e094837303322f7600280070dcd2ebe2c2800b0b0e22145d78849060e1b9c05386c109e21f6a5d7cbaf0b0a161c00588850776076c2634bd5814e0eea5d7c5850b0e002c4428bab91e62f42582c5630ab6061c0da400b80160a8c05481df0426079423d80550bca0594394c47b01521ca249bc52f0bee1782479c21314691d861838309000a006a12fc1010295002e12f829b0b0e002c40d46c18426099a005c25f05421b0400585d50bae01bc18483ba80171b0412f82a10ec223cc49b85db0e0214e429784a5000a2e74276800a926f097c150829b08f21ab23b0c06b08f22e6212fc6c103be084c0f2825f0ec2058448d846b17311d862c387d3175613b443f425f8d82079449b81730b0e1d842258b050f6e20bc435847110be04d41e785871036097c11d4b0582c211e448d47618d82077c10981e50ec20584582891a9733058454f83ba954714d44cc47618ec21792360c59117321b045ea8a7d1545097e2b3824504be220c20389fa9547029c551847104862ebc5024aa38bbe2f2c5518b270c252f562c38bd510351b062c38bd50d812e660538467173217d42ed8aa38a6e14d45514bdb9796206a5ccc58717aa29065cc887e836f029c520801682fb05fc0be8183036d2f66181805297ab029c1378bd517af1324183801697ab029c0ed8161160e2a8a5e6c90914a12e86326870a82e7028c0b9426f8a7214ec539417384de05cc5ea821503c2077c0b082a3003201ac18284a4922f184c2ed44a5922e0eea137c58717aa085454482a30542152423c80a30ef205cc1dd8303003105ce5ea8bcd042a164404d8085126e07840ef82a300d62f5c58f847900ea2a4c1dd83dd06ca0dc4252817102e6072c07d857b0bb6184c1378ba10abd2f5e5ea809b042a07840ef82a105462f5c03544a58192030c07b814f094a176a5ebca9f08f20eea5eacbcd0b0a208a5e6c5870b0a2f34442877917a7057c5e8c7db179f13c44244bcd842a0a6c5444bcb85361792495c92b090d2b7e10c8932958728642ee853514e5099e0af81e084cb099c132803e81e309242d086810e0a1c4c15a893d12f62b7c0788ac2979317ac5454bc78b0e16244024bc5978a1eac0fa87a6978b08340fd87f8978716ac40a46c5871e1b125e0c53b0bb92efe12b8255007d09861318261007d2ef618e88be97770a140ee48e787ce1d14473437d86fa1f4426d887486fb133427387d2805b00b41be4001805a0002555c02d15552a8e0168aa28a2f00b428b4a9f805a2a7a501c02d140500160168004800f00b40034917805a245a288c02d0a2127de01689f693df00b44f7496b805a25aa490c02d124125be016896e91ef00b447b4433805a10ca46fc02d11bd008601680208e0300b4380403f805a00fa5dccbb710f615bc43c4bb78aee15c44464bb5922a1fc42bf8878976700b4217842b007d2ec60c48158975f03ec0724bad843a2a225d5c5f515152ea601680070dd527ce016847508ee27ca5d3c02d174e11ec23c8004974f00b448b86ea974b222c13c883084bb00b412e4ba3820e09ba5d0c18d0316072a5cfc417134519ee2a8867a973b00b400386ae92eb00b40f084c712ea130a5cdc5dd133207925ccc4eb10812e5e1b68b9587fe23a41fb8b9381fa1c8a5c7c19702c510e60168435087200fa5c5cb85112216944334b858b4216a44324b799112168444546ad805a001400386ac96e308b4303859e9507029c0f2493f8a761792391c11f1505020e5b880828c370dac2604083922a1fc439187f504ea020c37688eb0fe6238c29187ef0f021fb44a38b7116f21c8c3fa861b122a1fc42c280830dda23ac13a8b710fe616842e7844f0fce112c092812107760ffc246c3fb067e123236ccb610fd5186e3f189150fe2186c48a87f10e461fd42c280830dda23ac13a87f30b42173c22586d90fce1fa45bc8125127e0eea5bcc9150fe21c8c3fa827501061bb447587f311c6147c035878109861fb249fc12107fe0fec171842506511db620689808db31c8c3fa89150fe2) (ReplayFast.packedGroup 6 0x52416e4ce581b20fea671c299052e2ea2670caeb0fbd337e0308063056d2e760028b9c99bb1a5c1c14cdb8b42114c22a88a50c2e107412585b480631be431186ef1212092c01885b48473093411c403385d200ca66cc35b0641335e12c85c4848f091c15a4117822e03dc0a54cd58daa24244d18cbd11b1334e4cd87af07a220e2668c811078a204a667c6d70e29026e04d8016999b1f8c0f787fa99971f940f787fc9993081410787a484ab095411d4c8b9916223a663cbb307f533164238cc39072105c41e4c1599723052660c47516fd250e4a185cc997f01ec1d9432587f60fdc06c8325007d32f6200831b07ed2ea60028ba8986f109461b4aa787ba2a9a64bc07b0775004e0038a73002530e61438c968503038461c86c682230a0408881d29977028c1f24cb9864e014a65bc327000d323e12289cc954b00f455248a1991e0f044504c3987fe0cfc61c4cb5953a08ea139c18904e523b647687809967001c06f83fe99630ecc1ee8a1a995f20cc12487f0995b002c440858f101132ae4268381107130f65458499187932a624f82d896bb19845ae4ca78e7e1122652cbbf047d328e42083c510a132862378473000d327e42387d9193b13a443d4c9b9002105c3fe4c9989c221ea64bc1ab05b1325641f884f078e1ed2649c1b3042e0b4a648c5011031323e41c83cb109932361e088169917202413c8832991320b41ab8802990f0d9c1b98560990b17bc50c4c8380a2014c027833c99032e944034c7f905e09e440249af908220944d787fa98fb168c417887f14eb092453a4c7b84f231e6280882c98ef214426887ca98eb0144029804f001d31ce0b081dc98e3208c3ef8b2f101d31be3ef897b101d317e62f87de813f027c5394c6d8a4e206a635c1470e460fea634c2170e8e318a633c82118ba205a632c127023e0fe2631c01700321cca630c7f5040220da62fc249101d1cee082873a98bb105c4094c5b85aa0b6411586f098b307bc10387a6801f0014007854898af01cc00b4c5588ba0eca629c80f04f21fda628c16103c9280e0b08a02989f20441e58816989b0f5449142f995aa0be41a483f6989700140714c4993462062623c5230a4e21fa622c4ff1061310e40181ef0fd53106424888b09d6223a61fc471187a1c042ed4c3d88e20eca61dc12514e530e612e8240986f10a401f4c319862216261aca070fdd30ce28f84c898631e044284c2d80ae30b2053c0a7002d30be0a8826503952eae0cc8baa985b016415542fd86920bf2607c1b1181d30ae40181fb0f6930a61dd83b307be1da2613c00b1802223a19ec54300dd0b8619e82e105ed06de0db83b4984b211444084d5110d308e3c0882e854b01641524c1987aa3062610c5270fd9307e40681ef0fe930762378c1b800e00143ab4c19876a0ecc53980a717b1305e293888291370d0c1c54895912a20240f48832912b225444d4c1588ea0fda609c87d10923046270888a981f18042b04c0d8b4e208a07cc00b1102162c447407180e203e2605c5a3104130263e9887509d22102603c87d1092133c4424c05905a09243f54c0397f220342c7888497ff1d445ff887a9803002c2c6880897ff13f44444bfb8b462fea5fec74f17f7169c4484bf98b1616344024bf78c1615825f9c12902420fe25f7c7c517b7139c40c40f981f2038a48bc291122d2f3e5e7884e97a721ec44184d10fb12f3e20b8868978f0d0c17b4b4f84ea2bde0058a26801f003c35a4aef807600f41384aa78c162bda4e0c00b154d26763058aee8b13069c2c2c28d05b5002e2c4800b0ff61624005858509d6201a33cc3b3076a0c240508a72850719e4141490b8ad227023e1c8030e7b13943fd458580162f1c2c28589101a14bc4a387fb09e21f0c3be86fd11921fda2ecc5f70bb902f609182428017002c05e85890baf1cf423c85d90bae23c4485498597ba1322478c161179d176639e847908f617642ee829b05421ab22ecc73d08f214ec2ec890a8e7b2614478873c930b2f544c282a105461d824c2cbd50bca12fc54148f191e217941378bdd077523c615082a30baa1d840378053094a22b60ed84c88e7b24bc2ef872185360a8415186ac8b0f25ec38286610e79002e2c3800b0ccb1f4c27888408c4309241fa897a8acf14dc390400b8b0e002c5e98851108215f45fa4317826a0924456897e80bb056c0f1400b801601742c38bd30fd9017605e805d03ce0804103831702be26744c287aa862f01741038201017a161c41787b705222eb202ec0bd0b0e2f4c2b380a30f6e23c45a78883062e017443543178b0e02f45e9856701461edc1e4809311e22d3c441807d0ad21cac4178249037e1994310864b073e02d418b884097930b8c00b405d8ad20172478c56908ce11c443588f110bd2d3e2c380a30f6e024c40d8587017a285441783c905362f245a7886a8acf161c5e980bd0ace00245f78bdb17af2f5423d8bd697b7008c23c837117b5159e2c38bd310820e4c05e85910ace2fcc151847b0eb20eec16f83b502e6077c5d6816f042e1edc1f2882f00fa2f244418249165613ec25c8bf589ca21d25f9c58717a61d6405e84a517e30a840ad81e4894b001c18184a497df0a840ad8a8297db027c0f14be78a5e130a5eec307003509be054826e97a7057c5e980bc97af2f5423c800497a705cc5e782a10ec2)) (q (ReplayFast.packedGroup 6 0x15bc2b883b91b122fec603878d1a9620ba3c6c5750ae215bc64f891504922784382878d15fa362c6a14afd922a2bf43d74d8b896e36826b7c5650ab6064c0da4c17877235bc2b88c169adf35bc3f687c109ba1f8a6b7c4b70f6e1eb426e87a2982f20943e384e910592b3e0548a72877315c46038575077127862da8a5f0a022f3a4dacc2907fd0ee66c58c030ae215bc5fd83b907be24543418827109e1ff442b8249136a238613c81e90f4f242455946838d0620bc40288c311051a0e34187a71a96230e124827903d22acc48489250c4a35bc2da47a79006133c3fd4683906a202c60b827903d227821dccc031b460ee46d888508773300c6d183b9104e1ebc3fe88570fca366c12486828773300c6d18da717f60ee420084171a6a149c41a844b11c2172a1dccbfb18061e9c1dc8711121222de5cf8dab10591e9e3de87f310f620d44058847182e01f413c88c30b990ee66a585a108820ee426788b687731e943b187a7165e2b3c1dc444188821ed26c5cd8b0ade24546cf885110d620bc6d787b69b3f15c46cf884f099e20e26cfc56f0aea362c2b88d9f1b59365e10f88bd1b2e30726d8c82f0f6e1fb46d7c4b7110536b643484cf1079365e10f88bd1b2d367e6cf8d4b9a9620b26cfcbfb1b3e368445b84b7099e1faa6d5c981165e36a628087ea916f105c45b87e29b431eb426787b49b3f21ec26788469b17087c6c54c4b932e31fc2e748e18e2e1afc38889090e26367c13c88e11896368424248e18f5e215c3f2824911c1312e4ee8c4a9b4f369c41c83c30f59369e1df83cd0f5d36961d983b500f6363a6d1c84d0f0e20ac43888010f661fa413c8d4e9897105c6254da1826a1e9459787bc9b3f202c3fe87a7096e1f726cec80b12f61f721cac395037d366e41387af03e61ff26ccc86910da138441e44d789ae21fc3e984ef1081279e1ff89e707f5365e2378473075a246c4dd4d95924a33ea45ec297117916fe2df82409b2707a40e84d9182a612e2341c2790d05363e3b483fe801f0a5c14c800e9b1b0ecc03d83f69b170f7c55a8a89052e30726c4c0a304422c7a6c3c06b03c10536080814c93c327842e64d858a3e2ca267bccf710a1278e48d8a7313c61bf2034c9dd00d1356e0ff8d5a9b0709244bc447788ee360614f85de9aff07a40344d7d8f9607f403487fc95a72b4c39b46918d221d4a1dcc5a104f207a41dc4d518b4235426bdc0df1ae30fec251824093e717dc6bd8cc113e634a46b84d7b8bee177c6608d289ae70a846b9405d843a0172538c22d14e22dc26bcc83712f21efa6bbc56311bb23742ae4d75852635ce2f78d718a6e17726b7c397037d35b600280070dc9106603f8419073935ae03f839c9a9f09246a74c1d88e63072478c2a111e1355609480bc99f707fc4d44a6783da26a2077ca6701dd00ce2d08032862f07fc18b4ab38b1a2aca578c00b15e129c63058a708e7307a439c4cb1860e32c253ac5a314e9003e003800e949b002c52649c38016270a01ac3c300692e562388b949683002c5a04c0f801633ea4cbc58b132d2c6e2368b1a82ef06b40bb45158a2a303a62ac3d518a9162610b8588953f058454f4a8f80162a3a4e7c00b139d262e005898a8b2b002c2ca4cd988ba3552197c32f19b122560dc88949ad30cbc1904d678b8e2ff2016c18d00590ae603080630571359600c801703c1358e40c881d09c220426b0cd4310d5357e2b28a3f0715325e2b88c968d0704d434144d789ae137426a87d489af210c26b87c89abb0f8c6ac4d5b80fa18526a8c27903d235426acc2310b3d355e15285e49aab0f6c1da86370be229e26a9c60907c608bc2cf4a71836606045d8815905ba062c5384c979032206c2678810888312dc3f544318bde177c6608c970861038e00280071572110401d833f01c60fea67bccf7109d35462b680f09a9f07fc03e8d4d8c2a03c26a5c4cf1049352603e86729a8f12dc3ef4d4585da34da6a1c86909a21f3a6a0cd3f1a82112269fc34d1a7d3506083810305b934fe1a285649a7b20fc26e87d09a77002422083fe9187230c3394d3985c6006a556caad103134de4ec839a955b1f1427488108e731ce45564d3587f60fdc03d8c288f3b132c3ce4d0d800a3432699c3b5076601ec5c941898306062416c4d2b8bb634ac2ef4d3191a62ea2697c38904c934b60f587f09a572e5c37d4b9387ee2e4c1ff4d2985260a545d44d278df6177a152c0570549349602b8009064e038c1ff4d2381f600fa690c37106da0b940294d1f87ba02aa58dc5f916351116039844507fe0cfc1fd4b9786e22e5a68ec6ef1212346e503881c922f245c2f24d19823604940654d17835a0b4a68ac33f07fd344e3638c149a230a543564d0f85362b0c5cd4d0d800e1ad24d1c9a30b4620b44bd87ea98972ab43f949b99896001c4dc4d0b8542177264bc537002611c40928121192e0ffa624cc67189134260a384ac9a0f08ac16d4d0588e2176a681c09d002d1a0e34187809a031f7c10387a899ff0b044094cfd905e08043f64c758e8e31d23c4c5a70f1133ee0f781d099f3106c4c04cf78996214a67ac2ed10912a860948aa099e72efc14382d882ef088c0a88176932f169c4cb4cf180ca01842454cbf87aa32fc02d4cef8366088c305826505a933b620d850b130133ae029832899d3182c35b4ce78456) (ReplayFast.packedGroup 6 0x9be150805c81c715f423880e30a5e366c13780e30a5e0be42158d050bee0e9c217c47100b20c2469a8bd519d50e9e524806b08e213241838723074a0ed217cc0e30a5e29242388d7a84df038c297847118fa355c464806f06120eec1d983d914361da46b08cc681c711c417c84310a7214ec071842f085626e41d3826e91f703744f343a78242049469d8c5484df0be4071842d0ae623ec218853b08e214e4217842b13722ecc20085df0c26006c1dd83b304de0ef41d38c4d12c6088c617401b860e279c06e801a81c710c429d853905f211c41fd80e3163a047c62acbdd11fd313668e8d4a886310c4538c309098110c62388d9b180e292217cc8fb08e215cc63e82f9189a14e43a18a71085610b463b85390f32237c2184c4d88e231f42b988c913da01bc2168d1291f711c462688fb18aa01cc5ee4d87978a165268ecd871a3a365a6cec4eb107d366e02b8d389b2f362c2ca4d7b87ee052c6bd4d8b999a36262728c429b0f222426f887a9af70fec0908c069ae314ec49f85db0526184a659c909104222ac40747998f32001a63bc477053e037c652861285f331f417c8ad518ee32ca6b0c05301c20ffc1b1836b098a058c0d7855f031a2d5a6abcc7d039a2f2c14d85390176278a50bc13f142d352e42288871a87138443c4d3f90f214044464d3d89ca139c3e4472397260ca44f3803b0e45267e4cf87e29a73179409089e707fe0b8c2604d358a72355a4cfc249133d33ae55c8cb719d5349615085e49a2b09241dc4ccf83d209241fa8a74933f267c39b4bc9813a2f245c9466983a219a4373447588ea24b2653cbaf02960ffa641c15f043e25d451a4c8182960b8c0db4c7b87fe0fdc07e8d248f3b0cf43ce8c6381be0a7c12149c98a5e01ba3cec33d08e2318c63d8001067a31f407086c7000a0ffc29c832313921e7263ec29d127d31ee19e8001155631dc603893f000d31de29c8c75860a1302631ccd90679311e4ee8d92988b10cc2514c35892a33ca506c5a1141a172a60bc83504f2202a19ec001067a11cc5d78c07182e24ec5554c17975e002460b4baf86de2eba60bcbdd036d30260028aaa8327064c0c784c297a70c2431b433d867a00045e9814b07fe03845c34bd3867a00043a18b8797ba18da509c52310851d0e0708a130d8d0cf6000833d0e8614c40a584c107fe0c145c347438ade1d0c0008c07051230223cec449020e2d5a19ec33d0002052c19e80010ade0fdc1ff8aa501b2038401f80530f3a0bd418282e49427345450949858ff2202c64d8d9c867b1d0c000898505120a1c19e498580021d0c5e98c1701be03840358984982f15d42b78d70981315d46bd4c07836e01ac38084c297a706642a14a618b4e13e46678a268e8700043a1894714c2181c49d8001155629c44608007035614cc6bb4a618ade24ec0008aab14e229841718cb307fe14cc06c84c30892063c1a683450abd2aae00c801b098d29c61fb83fb01be34e40db4a618ade000426384c11332037c2ba84a3047d1e760008c8305f61e6618288a68e8700042b7893b0ae20bec3a18c8317ba0b9419f8ca6802f001c00b47438d8e1d0c37280168e871b1c5ee861a8dcb016402b8cb707ed186e26384c1032e150a218caab0e8506de26389990981052e1b6861a801f130c1b884c68003000466c8c97000211741ed8637001e182422e83b5029636342128bbf04760a141438da5002605241b284ae8297037c0928242801f000422e83db0ae215d42b78d8d0802003c6d284310eb2110a007c00108ba18dc03d83ff01be0f6c6c684290ae22ad40a5800f0c0a12bc1c386e50885003e000845d07b615c43cc81b7001d1e6622e863700f60ffc06f85710886087c372830318e91b963728a730f311d663028d5c8dcb087c45e443197f610c445b86e5110a1e7443e46e598061d6437248b7916e211a372c6e50e2224244c08c3512f63112515cc7d0fd927d65308510937718145388d5d004125f663d875e929316844a44185836a061411d418b831605624a1c051186e0c920d1c1a319e51e6610f89bb00d6077a3c6c5a112851d6663f8c8104f227d2372cc470b991abe08682b4886325f440243b983d207121bac299048500060008471086228aa0cdcb151191059e1818d028003325c2b7879906ea0ee4000844b08de11cc26b857117a6059c3578ca1050e06ac0cd8c030a3e08ec12286e48d5f1abc0708005050e090a372cbfb180e1e342e546af8dca1abc26e875897631e2c45f40018ade0dd469a8aa507722ec414482870026000400b8cb7060626d2000c0e100022d5a5d8c3750ade0ee451586071a6a24ec4608243002e036461484490606001c0d58d3e92370d3428d40178036005c1dd47998aea0ee42b8891b08de11cc116879916e206cc1ef802102fe06040358bb10475246e2b883b90ade08b41ba891b1a692ba63f9880b14ce1ef248dc7990c0e06cc6a048c180ae015406f804f19660cfc652437586ea15c4221cc09118234f21bac3b9043624cc05482850e8e07746cb88bd1236318c193830307fe0fdc06c856f08920d141a683750886181c57443b98772325a57ec0a30442361c54449e18352056c0bf48b79106133c43d478d8cee2782341c417116d0ee61dc856f122a15d42b8878d18062f4c5fd8d61180e2bf434183df182d2bf663b8ae48f1b))) (q (q (ReplayFast.packedGroup 6 0x2ae05584b3003221bc00988550186223420b880908e2168c0a789f31066035c29a8a4904ea15fc5da8caf112a25ec3858623056606740b888e90982024c656874082e30dac1b283ff0abe0364288414f8186006423889ed029e14e4612414f88e227b40ca88c10a8102ae00c8879029e11c40ca80190026030c43c80ab13e6035c02b82fb0f320a020a7c881099e211206bc01918b102ae00c80aa818700640ca8471018615dc6a540c38bd22b9a055c9bf110d006e06f89e6803306542388019015615445cb85bf122e006c06185bb1729030e2388b9714920a4402b819500260dac181836515720fdc1ff8b93154a0c2c06b85110abe12e40da817502da078200dc55108e200645cb8a490b7e0a44055842f018623a4051801a81872e5c5248291085e015c009836b00362ae41fb83ff17262a945d1807101ae160c0a78779042a072c0618171117510be02b8309085e0c8c5ca45bf8aa211c400c8b970bb60a942fb8d1c8aa3004c00c84710b7e2f2c1b885508b7f004c055801908e216fc1458a4912760db41fb83ff01b211241a48d208b7f11c436385bf07660ef447480930156006444b8a490bbe14d43094897802609d42bf8083112e165437786ed121222d4607880b0b462612363c0190d8e229c14588ad1491229e23885bf002602ac17d8019114e0a02456c535112516fe055801906e20c0c2df8a488d8f004c055847105f6006402b8195160e1e642dfc28b050311c400980530d8e2a941408c4516ad02ae2bb80aa8b772f5c65c42a5972e0a94524455191d232ec1d942fd8b760fda055c4710032234c4498019160e0c2429c88e9115a11c400c830911d211d42f68057032a34d417e80ab0ed216fc36342fd861223a402b809d05f9006e00983e51a6500662388195002e004c6888a490bbe315400d85410aa229cc05488e9076a313400c8aa5002622641f2857f09722eb40ab4019815223a458e8ac705c600640b94c4d8e862e42539c01308e2065400b8d1118aa177c524801b0a8217dc3a18d05102629cc2bf8897189a1652539c6871035006e2388013032a005c5398471032a006c00b4d1d903a346e275881095a71bac5694d11824a048421688e898ab06545248471002215043a1801718aa1c8c4f38c6391d2037606e8bdc98ab065452484710022150400b8013060e29ce47f83b301420f9200bc005002d1d0e0ca84710e86318c00b48c188e206543a18d111492315453980df11820fea688c29f002d29ce53988df11d133ae2698888998f201c0f787ee991b14bc2fb85da8d23168c26a84ff0d2131660ca8c63175131562f285df0a5e184a598cbcb053600442a04ae788ee34c23a5c5df125a0a2c68846e589d613b43e44325800a0c9217ec05300261b9417e879889af1d2c44384d710ed1d2e3a58ae70fad233e3758ad3110d1bae6638d43108910ce42282ed10f10c960038d6d166234320cac32508e2004c00080550a761e7449f819518aa176c02c87230b2e0ed2192c47108660c9414989f3127e3092192c433064a11c4375829d103d1bae2ef85e50a6e184a192c433103e10cc238829d00b21d0c37588cf064926fe270884491a326fc42845e3991a204a219c43308e2341467585370bc6349468d881b18b210cc468801308e233ac2f185371a4a292413a8d051026064437b86bf0dda22d437789091816002c40b87731042319c40787f705d216c40fa84fb0a0a157c31783770c8a122c0978135012e075268dcceb0a6e29240ca84c29a27139440c4ceb886623442388d7104e1234623888d119d5341600988a099d710cc2bb881d198f137c6ce4cbf9022138440c4433853a10cc29b8a488867066c2194c778582290626d87ca88670a742388c7d149214dc520432588660c9262cc4d9104a25b43fd415382a600fa468c53711a1315600484c905c62ae2570c79d0d5909c6570881c82030b5416d8bbf04ca06340808270989b1bbc4848c0b1042205c20b8c6e985f08041d3897a982b206c26c881097ab21ac26c883c976726e45fa884097232064595c4e510212b86269881a95a7210c272887694ef066c5204a1b816e1d8a216c42d07fd268e09a8ad291af168c0e246fb8b462caa343c4cd1031135e27387d4891b225444b87f0886331645c887a482f3054c0bc442d86d61232215cb1502421792178c8d711b1038e17886871ad1004e23880e30026108c65f425587c22b820cdc4d309b2210a009c5730026038c44088450afa133c43c40138b0210ac5d9842d080211c407185730336095469983bd07b2008441084310bc617dc2ef8cc1052a004a218cd1b0e0a24742ca84d71126079c1d2c1ad14ed09560cd842b17660a2c12a419b885611c4071819b074a34ca0cdc42b085a100423880e303361bec4d1857d086226e44f1c841079621aa4d1c42b01c610b444184d9108d1bee14d89a2833715cc30989ed0336177c14d86fb0e0230fc1b683bb07b2363a0a8c1af02a206024d0c3771341268e0e68bcb048614dc29a80df13c510c644b85950dde24244d1442b88e2038c1fb83fb00f610ac21849b9899a136441f4431877601cc08f8c1514e510ae07184710ae610ac2f1857d112510ae071847107ee01ec1fd842b0a6e36341dd83d914920a843b4442b80b211c407185730af2184c69385da874f1c1417cc91d0b29) (ReplayFast.packedGroup 6 0x34225aec2950526001a5adc30716af0ecc2328b49876e245c1d94b31975e06da58eccd30f7621541e38844962f27c442e4b0b8b622242582c44f10992be641e844f10912b9e43e8869089e2172570c28904752b1e14480068a87130c007854293e3137c4304053825227c2028c523110d013e027805300a2001a55ccbbf05120b62555c5330a62001a545c21903be2b7c13a8d6711b52a0e4468a0d111d29ce2fc8b1694932cec3884a35876a027604e8bdc94571bb447586ef0d3a2d224f9c5f508ce17824f6c38f1581279e41689db89ca20924e4c47b08f2001a489c22b122526fe1518006931b0bb43d6498584ea2a224adc50714a11e1609a83cd09151c3e20f86fd8a0a260235ac6ef124a080458545fd930616522ddc00b040203c22a4c5a71461001e6b680051752256c26c8548800b35b400380050b7617f20aac38f13b605522fec007000a1c3c2b886b505da261437e898d15c21e141c7895b0a92163c2b785fd0b4a103469b4985937e087c5ce8d6d09d226124dfc007000a3592238c27903d211c24c6c3bd183526162b88d0c92b7001c604434386860d242564957814223fa4a1c1f5138124fe42c8417112124ee3cc8ad110c9239641287e3072611fc3d688e50026179c41d8847198a2c342d2893512f523763a981930a66237248bc3b1024e06da474cbaf036e049c1db48e590921f8c41283930f5a204419e883b071e100c22786a291a72e3c26348c1840e06fa45dc89d060e057c5418aaa8a530c7c29484f891631e0c009879e915b2c146bb838b007a06d2453c8eb02a9225e62988228ebf1d7c40547558eaa2242449c85d0a0221923ccc84705da21ea3c8c3891add1d5e3ff827910511d4e0c989608e87130429881b68e8311a45ad47298732019e03380b881d703ac12746c7906e1fd44c688908d23314c2e645bb87ae1d5a0b9c87d02e6139444741738d4a21640b986910b7621cc363838f05670acc43346c78736105c2ea45bb8d8e06e42dd8837137616fa363c88b09c221f2348cc1310b20f1c3df83bf10e616ec6a988368b7716ec12485d58ade22422ddc859055a16ec3ac85bf92b61f6a2ddc6611af10e7e03e83c7073d1546516886510e2100c42b44779b4e20f41e387b288eb2a4c0f081df08d21194035447184923532230c14b065110be498889d051e1c021dcc479076505de0bb803e86db28d40af8974864b0da41b984ae85fb06e448a42fb8726255a00bc3b50142005a152c2a505670cf441142a584521fd442c821f101a08c43df807d045a20dc433856f11222e2c124840d07710a0612482790c3a03c2138c249055a06e44738c7100262052085c10b039d038e07184b484b70be43894215914216520f9c71303ea24744e0417390b233d443e401988662152009c01319b2006206bc1f30f75004e0b980d7002608546608886842b035c0b9847500ae006423085471516176c6958c3f06da0dc405d825a82e7035c009817304e2207a0b9c215002600642fa88870bf2035c02b8461054a0384140817281af004c06b8ba9056611dc40f42b381ae004c5d4821501be207a009c01908c2004c15982fb172e176a17dc01301ae00642308a8b1a22005a159c01301ae0064230847701762a2c2ed80170e0230fc1b6825b91d20f746c741958a0a18b205dc29b0bbd004e00c85f90176035c0ca880f042a00642fc85f508c20acc2158017054a2adc40e80131026168c3d4881b139e096c37742b3842a00642fc8461085e005c08f8c62832b006423080d7042a037c00b80e104e22f640ca427180321184138428186122c1c14d81948397142457c40bb81ae006423080bb1516176c68880170e020db461f8b9711d20ffc1ee829b0ed102ee00c85f50bd602ec0e5427185362f2c1b68371187a016a05dc0190bd6208400c85eb01ae02ec10a80df01c217f41848194817700642f5846105362f2c29c80bb0bf9035e00c846101ae2a2c0cc85da84b713fc00c846112121b545038cbd0ea5066e29d85da81af035c0cd881e842b006423083fb085a12641d9419b81ae00642fa888708c231f40b9c88109aa211206bc0190bea118406b82a1127e09c406b82a10032118449f8ab7002617d4502824502e6214c3dc88930afe2d043f74173803217d42f580d708c20a8449f8d25032e23940f381cb156e004c2d184ff19a605ca06bc0190bd617e42fa80d704e2208402a805900321184658872312460ef41ee8d870dde207460584ff19661f7c2bf8cbe81af00642fa846118fa035c0cd887e81af134c00c85f50bf217ac2308c7d053a24ec0e5880501ae22c412d894281af20bc3f680d71455072e6758882832b006423088e91a3e0eca0bac70514e905ce5268245116105c609f8d06815714dc6854019803215c405540d796ba1c12055c0130032000423880ab01ae14bc0a7c79d1ac5035e02b80131a720002055c01300321e7400081950156035c2f985d5085e01ba06bc019002600040ca8471125a272419240ab8032004c000819508e2177c2f285ef0a720c9200cc019103e004c00c885510de065423883e701560a6c5e587910bbe035c44684170e860d4429a853906e2221c309888111d22d2c05187050e0e1eec35286d7140a094c3f8807d0746132c34840d78536177c5e580d706da0bf206bcbcb17522cc4061c72902e5)) (q (ReplayFast.packedGroup 6 0x1ea410e87df0afe20642668b1f86da206a501c7c5140608143ef857f17b5280e40b83c117a61fdc2ca86ef14061f7c484857f10322e7c40b4a03902e0f042ca86ef124a242420b8271101e2f641c78815140626a43d44a03843224a405181e114062c7a5ecc3c10b2a1bbc0058bd897bb08641488a8897b32e0440a80130e9e18925e1cbc3002630325e9c8210ade15dc40c8b2b103d2e9623685de8927008c4f441a3886a10e4248849303452e5e1ee8a92946b28d41d94a458b422912140c1eb05012e4e2c78d5080e7004c0394a2b8b4e28aa238c58d08e12b4e5fc8c4a92831644569442b824610aa2ebc1cd0bad03861e5894081ab036c121404f81aa013a06dc0db009d021e043804e810b0214027408f81c2013a004c009011d039600480e4970f0a8c0354b7988ce184a5a4c07d17292c4641484b70f612ba6574885695ff0cf43dc4aaf982e22420bfc17f0fb911de6d38477109926d64e48d810009260e0548518869b24fc4394187882e264a081c34d05ae0b540818187007d25560058982867b0f7c2b7833d12aa043c3374955936a0cf42b9800110c2214c444840d12aa0e3c5578842936b15cc4298843077e21b46a985750fde08244da4aaf8ae2351443b4475814611d24dac831111619bc19e8573000221844298889071e1e4c6a88807044226143c988891062222c2b98853067a0004430838f0cde10345978d51100e1bfc47589550b9e112c5494955911216945bc801310c123ee2038b968ec316943a3c38f0c3b2c442de4141849205020f8c1f10c3917c62d2840713ad12860f4861c867b15bc1ef833d0b3e15c41188962867b15d43f784c7100e222419e801310c216942f9883103d217c443684070c410cf62ba84c7100e1fbc3a384a10faa07ac2b8856f103a1d8413a8573111219bc40387d503d6005443b8b79045e210c429833d10c2103447d886d0c12052437982d700ee09140e248fb871e23e617683bf1a6d12862b984a11aa621b23b0c3df0ade2de4263880711162acc40e85730cde214c19e800d10c11d1e26388070fde20c40f48ba5111619bc3c984450c3b03c4124861c8cdf002c443888b0b16163443f88070cde131e11083df113e131c3a38bdc898f0f7c44f8309152604a457e41db97c20a3c2638b3103b62e62337c00b110e15d4337800b110e222c2c688070b1621fc47d89548cdf002c2b888868c2304a460344a190a6128443084030ae22f6435287050ae221dc2b78b9f111112862b8814e888b15bc44442f18ae600020c5caab098905660c58159007a357a0bfc7e104f21fd20a7c57300e30004222837900260cf4000817f0462053c308800700e2251c178407184620f8c6ae845f0296329c1fb8b9300e2128406346118c2205fa222c17f00021114555861187be02843374445829e05fc118800100260cf417883e308ba2d6c4918bd30e450bc6009856f0c222aba0a7c17f07be2dc40a7417f8ade053c0bf80010efa320c0d98607045a2dc41ed89471a8200840038d7711f211cc25f8c2907f505fe3b0802105e215d400088fb029e05fc222817a8b3b004c19e859b0e460ed2222c00102b2062c01e859d07b611744918445170d16760f38013067a225c2b78263104620846248d5f0fee24242ce8ab285e300042ba88fb029e05741784761800215d447d814f03520bc60008013067a15bc3b0894717ba013c00388ff169213046508b9307b6147c18d881910420bc462448fb843e008457f897303060562222cbd308891d8647d80070ec22ebc4da48fb88e623ea4dac14b136923ee004805711f533ae18384c084c7098c009856f17f524b62d387f48337177c496819b197b0a7c003462b8b4632f2131ccd90b4618aa039c29b017617741b98b1517362814121826300e6039266cc5a70b56219a669c1fd0b1a0a02662ca2d06bb0d744bd4cc18f9e13a44344cbf9b4e264c1cd898d0f692dfe23c8b7e997b16ac4324b9d911220d43de8871173a211a313c403161a2f643da84e10f59007e313801e977b205440987a9161a1f7a24dc31f17790e7e3d182ed073d09a624d8268997710ec47b4cb987260bb44c6883b161a1f8a561c0bb04420a6c0ef812715852d0e13c8b42960b2c144254cb390ba0e3c4274c718f5e0e3c3d84155877e100c0aa4b2590ba20ec27487cc937f276458641bb922206ea2b3cb250ace02ac4df407580ea013a2b3c56708da0042631c197031e157262cc5f312b931560a4860b05b92546055895096a71694484869d0b6a0fc41228b52859f157c167855a989b14043e84b778f82081c3d18a3703f2079c5bb8a8884d309a44f74b77850a1f12134c26916ed16160d5858492a3254458d8c4c931b26343d748d391a61302629c6030b893136235800688db11ac23680069473057c26384c314722aaa5f6c21d17d928e641189f714720792622c11b02320792522c5cd12921c44206890910c2291442e4c3f8bb6177450c8c3d8252001a612c21712650a9e02b8059054d306e1c78861127720ec270885c81d70e3c1df8b850d7a1aec35289090d3a24ec507802f0b7a0fc43c580ea9813210c41f84cb10812f664218a0f10ed0aa6120823b02420aa25ebc92f17462ea614f829d000d2e8e49785df178211ec0034b9d87021e125cbc44f14211b7e36f8242972b0d743b64b8f8c16) (q (ReplayFast.packedGroup 6 0xd9c646436b8bee14bc4ae42718e0a1bfc48e88eb0b2a173c431844f10dd06fe62b811f01c902361ea83090765012e2418485066a012a02dc8110282207c02d85771a25016e6058141103e20444aa83c500162ab43ef808d0fee07bc2ca86ef0c4a208455687df0282255402d808d0fee207c40883c503de16543778925181624240df86f70d7e1bb445a88eb185e0e3c40a801310461b44387801310461ea45458141103e20444aa83c500161dcc3ca881708ba0f744918bc9076506fe5338954811b05044aa8aad0fbe207c13886ef124a02343d48d01135102360e6808d155a1f7c6058141103e20444aa83c51042016c617880f07ba11d202dcaad12aa0e4c2008c671042103440a87df037e01f43d4805b08ba2adc1ee83fb124636341d9811f19620dac39141bf92aa050455687df103e20441e281bf0fee07bc47a8594837f06fc4108141155a1f7c605881f04e21bbc48489251156203c1e18b2d0f890f0e4088141103e2f7c1e145af821a04ea0dfc821155a16bc46682710dde249427d89550726319c3ef84ff103a06fc3ef8141103e08141008d010f8a203c30581b3029224a451f85890d5909c60a0881f102225541e282710b2a13643e281e7163d23363ef8141103e20444aa83c50fee07bc4668594955b050440f8aa395462042545c141103e204454587df154715fc6894a8b8282207c408895509ca1364278881910361f142bb88211816108454586ef0282207c4088955078a165461781ef101e2f7c3fb4a8b921208e2501c1ef0da125d613c85ba92ab204c0a0881f102215f4689445988b209ec2e748c18292182c4894475843211d23aec2490b791d1600586898b2a1a1e5c086ee8ccf25542ca42718282207c54782710fbd17ee03e8cc483af09d445d41418ae2358c055c0ab0aea1f7a055c68901561ea40eb880f0ade302c41085fb0281075e3338c9681571a24407856f104217ec34385750c0a1f7c3a280ab1046075c59747458ae6204c344880f0aea1f7c03e856f181620842fd8d148d131a245b8857115591a261ef83db0f52204434487050ae6204c40b856f104215c45cf88188d1315cc40985750fbe01f42fd86a50ce615c440c4687902e15bc4108573102615d46a345fb8bf615cc409406980d21a02333c4c70fed17ee1c985fb08fe15bc63345fb8aea1f7c40b8401192e1dcc1ed82090ade2d6c4118821081a205449180930ba6203c05387f7112e16340f48c4701e1174e22e83db0c1231ac255459b80fa17ea296c38f15c511ee2b7847b103d137e0a4821905b511ee408847b09d6207223dc46714420f0e26c881a86c30d8431a42f385e61a241c142718afe15d440c84e7103d076e148821705a9061e29585ca82b70ba438786290066280446d40ab811a1fdc055846d0bbe176c15185350d5902363fb8bd3011a207c0c3815b0e261a9448a85ad0ae6319c40b88130ae220640ed80dd0f5201f43398810830f16b42b98c671026245440b856903b6208c06e858b0f52206c0c38c830d52199c3e2415b97a616b4046881f0ae6319c40b87f702b6076e0098745122a15cc2ba81db05221d74407847912f61c143528ab51779076e2b888190ae615d42e981db03be166c2cc83b508f62e6a0edc013102a028c0548bbd0d5a1a946b9870512b620720adcbd3011a207c2b988130ae2206448a88170fee208c3a780dd0f520f0c03e84b7101e086c0ad81df03ba076c40a85011729076e054800102c21ab4053846f196e31ea0adc57304ea173c227881503b6000206ec5730442131c1ef80a3151200041db8a9306de04a423e408d97a6205c3fb8271102616043ef84df0802101c20d841d102a14b41e7898b0dde1bb448488eb011a004c3a7882300161dcc13a88e30b9e1154548408d8b021f7c40b83cf13161bb447586ef015a004c3a788230afa2064005815b01ba31440b0831707ee0fec56a808d07520ebc264851f19a90c5e22583b11866172a06ec0dd08de11cc35640dd87ee0fec06e8cb70d5a0c2405383ba81bb02a406e83ba82b71dcc3ef80130e9e205c1e7898b0c2e196437688eb1046206c0ad83170d5a04244d288a4862f004c411877306a2229422a899682b720643ef80130e9e205c1e7898b0dde242437c862302b607745f7816b042e0c5c407415b82b62fba296cc4f0fee205c138881317a6137c20388150026208c3d48abb0e9e107420d85810fbe1dcc34382010b2a1bb448e88eb0b76185c13a827b114a14b440d80a3152e0f646288c1c8d0f1fdc40b827110262f4c26f8407102a004c41187a915761d3c2be88190b021f7c005880f04321a1c37688eb130a173a343c4cd151e206c5ef87c489bf09c4409857d103216043ef8bd30fee1a1c3d484df0e9e313c617880f099a206c5ef84e70f8904de08681368e3b1154086848489bf15f440c85810fbe313c0098745185e137c407881d12520864148871d15460772343c271102615f440c85810fbe2f4c40b83cf16b2262a138cbd3102e1fdc50182711182206c4ba857f0d0d25d605683c10fbe34045a8898a918309c41e089750fbe262c03e86ef17be249462f88c092eb057c109897511e509c65ec841717b61bbc4848271101e2f7c3d485ad17b61bb420b86ef121209c44078bdd104623ac0518c6d15152f6e1e085950402203c5ef8c1497b3) (ReplayFast.packedGroup 6 0x159420083bd036216d421c8c371576224c1cc845701e60bf21e1c1430c16155c1c48ab8859f0b3c391850100350b3e075875109f616b41b182cf0eaa004c2fb863711262ca42ad844b080e083c1bb8a810b290b3e07585ad059e224c1e184011922015406f88fd07f50f0e2d682cf112616841b1847f01d60f0c2ca86ef121216d4648824505122a521e1c0eb00ae16b410d875f0ea213ec10781fb036611d42af813f06760e2c1a28c6517e611cc6758b2302550b3e1b1800b0b5a086c3af875109f6058c2ca820f03de06cc6d4855f06ee012435d858117022aea0b1c44f080e168400586ed0dee247447586bf14662aa44ab40eb81d6001c3a88aab14e103ae3a88aab09f600dc39183630b5a0b3c3aa81631126113c20382ad04361d7c0d5855f06ee012435e891d0b2a07bc6d48581156a03ac55d436387962ad2167c5f7078610b20b1cc9109f61d4410d82cf050e001c555896711fa0c241ff84c506c623d40b142cf89f61d4401b8aab12ce08f45df82cf06760d141fe4967955633ac04748af81be22ba4abc50514620bf247fc03112320bf210dc9671366263c05481e502be31340ef8055061223fc55a875112ae086c3a085991159255e2d68956931f26cc4b38a9f131e07924d9c96717c216b418489b3000e0a8c14c88ff156a1d44556815f189a2b0c45680ab0c1d2b0e05485ad0e82255a556c8ff098526ce47f8b7292d31194234800692cf23fc260495789e234fa47fc9570ea22aac47f872308d202a41dd49578b5a1d44297875512ae34fc55580a90a3e2ad425f81e103ca079c13a88e30e2624742ca84f1077a0f4427280450fa123fe2d6875112ae34fc55580a9156a25a463c88ff1b521b044b34969956a16b44ab8d3f0ea22aac0548be512cf13c462648ff956a16b44ab8d3f07961d442978755155602a42d1851f185e0804203859511261bb447f88eb097e26cc46d49578ea22aac05484c70aea11d46d487410e46050414c81df03ca086c25f8c79076e12dc1eb8aba926726e45fa48fd88e611bc00346a98aba28fc2a2464d8a0221d2221c01b0b4616b443a83b108ea15cc55d8001112632cc2ba8da900fa110c3af858f0dc21a8464a8398888715cc55d85ad0002224c2068cb3076211d423f875104362ad464a89670aea2dc46d4820f189a01f400e839d01561aa4499864d15890ec62c884430b5a34fc1d885730002224c6598b3a8b3b1d646ac85ef01b90ec643a85ad0b1e162c1d8875e88871c442d68d3f07be21d43a885730002110c3ac8d590bde1d54573899687631d543a885ef158605021d7c79d028104660d88438806f182c55580370859006e3a8860b0b5a13ec09383b106120c1c2168143003604941d784af09560e2408c8d3f0b3e15cc2ce84470e7e02aa08cc75109f6182c1d88309085a050c0938ab500360ebc2578389131e12ac0508119087206c455c8818803716b41838309076a1d041de83dd07aa34fc23a801b17c2240c2c14637852a24da00dc5ad0ebe07ec00d43b18b5a13ec3a881270c6e34fc1dd83b3156a0f741ea811901522aac67580a6824f182c23284690859046623a875109f60ec408c860b024e119421641198ea213ec30581190a6200da08cc5ad0ebe2aec3a884fb085a04640298aad12d206cc47e82d91b5209145a0442d9556001c0d5855c87631da42d6875f08ea07ec55d83c50ea213ec1848307076210b44168aad1556001c0d5855d0abe182c19d838b0b2a0d1437783f912ad2ab60fd8abb078a006e2ca86ef0036255a4c7c307014d10b623a83d1041a16543778769085a255e00585a319661892022c475163e0c24486804515aa2ab2486c21d131d011623a8b1f0612168c2d6875f008a34fc3ac857304622dc448a8bcf105a1df41da8d15000e01dc08e80c6808b11d458f8ab5061224341da8045079621a42348a5c808b112c41685a30f1616b42ca86ef0dda1bdc48488eb0d7e32243aa801308ce224c3918407009616d402280ee921b11d44ab8b1f013a0ed43a88b1f156a0c240d985a30b5a1df43088007142e11a423982450e46224c1e58407121a165258fc3b70766028459849578ea2002c2d6847507b20f7455d872313821bbc5c08893163e13044ab8aaa963f0c2418383ab00362972571c3450715006e00d881895ab1d4423a809d060e16b40f3898f0ebe2b5469f8c43010a01d406d881895ab0f7c48a8b7103d220b2556c75114bb1df4003459388ea1d442c9894d81422aac6758d028b2711d42d6875f0ea213ec4a68d3f03ea164c41687550bee14bc594494d87be0eda2c9c47503ce16b43af875109f607d42c98c43105a06cc4a6860b18aa34bc2b2494d94ba1d440d9858d0b4625342e5851f0981253623a894d179e1c8c55d87510b5a13ec388871717021afc449848311fe0ddc555855e91eb06cc2af47238a0221a217ec5011761083e47a8c4d041e34fc2788ab4841f0bf447a820f0e462ffc6268aad1b512aee280884e956b140441f48f58e46083c5ff87d911ea1fcc556c2051a7e2a2e3038ab092bb15d469f4955851a0a3c00348f5908e21ec2ba84e51a7d1c8e39187d9106a082c0fe8d3f119b15d43f94723989a1404416820b03fa34fc356c5751b51083e3568475041e3132356c7d90f7a083e101820f122a34fa23ac5010f690f0e2fb852f0ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc065412589fe293a065c5dd167a176a064c0c9019615c411684450a3e1ab42df40cb879a03242b8851f088a304c2f9859f09820eac4b740c98ae215cc14e84450ade24540648837109222440b98174819308c427183cd122a15bc28f84c10612130c2b9829d04c6004c10481251392245c0ae80150a42032406545218aa22ffc2cc8b251b32189c290412589820c241da85e5024a301a271c3cd0a3e130422283ab0b2e176c60942318ae215d427182090ade004c2b9855104620a741318bff141216646cc8521183632fa2ccc8ef0d4a1aec38285b11739148623b88570f5e209c65589a289c715cc14e8445054a1f6c2778848846308c422285210ae2138a290c141079a16645eb43cd853a1abc14e84e10ae2148214ec4450a3e098c57f888b00260824430886d053a222420385750fde18842f38831026a25ec38486bf02822f2c22583cc8c43098c222888b0aea147c14e88890fde004c430820910da101c57f880703da1ab431088308bcf17cc31d43cd890a0f3442145239702214a14ec5e7053a2072222c523088a19be2b98a630a462bfc2e38575138e01f4337826302821e74392838f14260f1c5a640af815e1b9a392c52310c11c8e14e81408a4321d429088768d5f148442046ad98b20502159c40d0565022604483a883e320bc3c78bf9100a31fc0f843d787ae0f6c1d78a2c8d07169c2918b208c9b116431a8a0115e518de46e88ac8193032407f8b0e8bf72e043f2429d8bb6177414e89c88b3b136c3f6459388da0b722c7c52f0bd224bc61f87de8aaf24545c187f089c721f444584e30fb513162d082790f4e22aa23acd030769110e0cc8c3a885b17742ed829d08d90ff62ed8d0b08d90fce3d8807d10950bc6382871314622a4216eccbd0bbd0b3e13d8a7e823b04341074005800a2ad200dc4691311001600d85ad000a24cc69f40eb84f61aba022ca79076500162d68045112604741788575000a0e3c16740058b5a1d7c6d4800518f2092423a82dd04c603ac16743b18e4a16d2055c0ab06bb17bc6428b7f13690bc616e801b099e0ec208ec11d0b5a01144498263000a31e41de83d707be0f6c55d847502c717ec48a411d8ea2058c2ce8a930442028c44f801501960dbc08e8afc82c715d46d485ad008a224c131800518f211d42b98abb00fa10341e3835c808b006c17840058b5a0ff469f85730b5a0ff469f80450eaa1d443038004808b0b742c585ad07fa34fc00d800111262aec02282630a4e0e3c53640458b5a0ff469f801b07e61d5402280011126113c0b18722808b16b402283fd93720b721f9c7510bee112c5a28c9086c7104c54242dd8036193210dc43904a900166ba8b7f166a00120b1c501088503ae2c7891113a101162b98d3e803701142d6801b1a7e0d4c0a040458b5a086c3af8751008a14bc3aa858d1556042428f801b1a7e098c28288930aea36a4075847502c61c1438985cb08ae0bf42b982391575058e2d6801b1a7e15cc33085ad003634fc2ba8da904361d7c0f689a9157503ae2d6801b1a7e1d440758a8b18f103ae2d6821b0ebe1d44022852f0eaa163428f801b1a7e098c13c85cd01d62d9c6d440eb8b5a006c4ae40458b5a006c69f85730b5a006c69f875101d61814391860718f2086c3af80450eaa2aec2ba83af0d06224c45386fe81d716b410d875f008a1d542c68751003634fc27d855d0ab606741bb814102c60b742ba8da906c6167c11780ea86c716b400d83df1a7d0b762d68755003634fc35684750e4616b400d8d3f156a0f3416e889306a715cc3ce42dd8b5a006c69f80490d7a1a9458682cf8ae62aea0b1c5ad003634fc0a0875109f615740ce821b0ebe01143aa858d04c615cc2ba8abb0f3a36a455a8893071e058c23a83c7033701f45a641638b5a006c69f85751b52086c3af80450eaa16346a980eb98f225f41248738808b1d442d6801b1a7e13ec2f7855b015617bc0cd8367187d006e2d6875101d61c8c00d87550a5e3244018c5f5143211b42ed401b803631e42d6821b0ebe07d42d0897d02c600c4022416382c61c4c48e8045956a006c63c85ad04361d7c4b683bd0ea213941e884f108ea313458f809d0089083e0d082b682c7058c00d821b12fa31e42d6875f0b420d5c005891903ea141417e810d022619a46d48ab5078a160455d41638b5a086c3af801b18f225b437688b50b42002c4be891903ea141436882fc81d7006c63c85ad04361d7c0fa800b0a0a0d8c4b686ed11d603ac3aa85a312fa28c447f40eb803631e42d680130c56086c3af836312da1bbc4848893080e16d4125850501d6113422882fc81d732442d680130c56006c63c83631126101c10d875f12da1bbc48485b50496091437b86bf0d3a120c242812f0a0a090417e80cf06a60fca00dc01b0e460d8c00d87230b5a1d44167852f0eaa168c28f80eb04361d7c0b1820f1569058e084800b0a0a16b437786ed02c6242447588930b96238c648845304ea22bc17e8a871b51083e2d680eb04361d7c2728595041e07ec56a8592803716b43a882cf0a5e1d542d180eb04361d7c27d860b02860ff400d81b30aca0e2455a842d0b2a079c0f782dd04ca36a2216c3bd07a211d4234896480373134273801a87fb050c3a8860b0a3e0424005850509f616b437786ed11de242447585cb1922112c1e184ad095e) (ReplayFast.packedGroup 6 0x443cb879f04121e1c20385a50f2605e43bf81690eee018403284e1077e1e2c24586bb121225ec17e4179802215cc3cb41698f3e00443cb8209002622c40928767008601040138025045a17cc2b8856f02ba167c2b98bb10f36154429783bd0ef61dfc17686c50f250046013804100860094008872680d3182c16c856302861d3a008c353002215f43bf40638016147c2a9867b0962112c1de825b0b950046373801109c61652008c011024a1d9c373805f00c21bdc32580630eee06cc30589390ee615fc5df876b19ce1d8c03e83c90171018e37c86230e72164a008c78702d21ddc03488b10f3e1b9c0318275069a165417c86f708961afc0088cf1080e1e6a031c2b90ede1b9c005806300c20adc336868080d30ae43b786e700d21ce20b4c78702d217dc3cf877b0dce010c020802700c2009403283cb0b2a0be437b844b089e1afc3c1848b08021dcc1fd80df12ce1d420b4c1250ece06cc3c386e70aee1e6c0b4817909f614442d1877b0796165417c8a4d0dde1bb4122890911d629442d88783116210040d1844b0ac6147c46d827518b60fea0d1c1250ece06cc1c58a5719ca1dca0bcc787024a1d9c0d98d5f02d305e415c876f0dce002c2878a6f18c61dec1e5859505f205a4376844b097e22d44d541798ef6010c0208027004a11143c787250f0e068c3b183dd024a1d9c58f8309063219f4115877b09d61e4c46081b30c1618440bc821a8633068c3b1878f0e4a1e1c3bd82b90ede1b9c005877f078a165437684c311d6147c275879317ce165c513879e83471dec373805f00c20f440d1877f0e8216520d1c77b07a219f43c787250f0e1b9c02f806100ca0f5424486f50dee1a3c32580b9016e01dc04983b7076a0bfc18484690632001c3b982e703460ea2244c3d1091119f639287870ef61ddc33e876307a21e9c40e8489931612243b5481d8dce017c03086f70df2192c31180b70e72024c480879e8f4f1dec3bb867d0ec60f4415c86e700be01843bf8d870e83139437b878b0c9602e403e82fc8cfb1e3c39287870ef60ae43b786e70cfa1dfc1e285950df2188c66f859709d61e4a33ec3dd05721dbc33e82790f3e1dcc2338c7d0cf119f61ee82b90ede1b9c005806300c20adc340867d13ba23ac5058901076a1d043cf478f8ef6010c0208027004a1d4626c8a9a8e9f0e1c0034435886a26722cbc275024a1d9c46085970eed1d06225845d0b9e16a43c1473985721dbc373806300c209e415b47258ef60f2c37385950dee1c943c5806500c21afc245857d0efe105c2bb879a8b271e7c3b980318bea00c450c85350b25165e13a82790ee61e7c2fa8a191749138e1e2877a85731b9c03180610e721ddc15c85950dee1be43258623056e09d427181250ece017c03081dd03ca08743c744e38082010c0128027024a1d043b342b98e9e0ae439c87770dce002c092876701462adc3c18597172e112c23384650f3e001c2d4805d04ea2b6c66f42b98f0e0d3439c877709c61dac37381250ece018c02f80610b2a1bdc37c864b0c460adc15c82750f362eb43a842f98dce018403282f88f1f024c50d47398082010c0128027024a1d9c10b836d0e711d463a887628ebf0014526475586de25523a8c0b900fa15e43bf474f8ec60f443bd46e78dce1ddc100876b03ea1dbc1068763024a1d9c0218041004e00943bc874182be1ce654d84d90ef51c9e5d8872589ca1dea373c4e30ed607bc3b782070ec6079c56587728db700844b944e38ef612260218041004e00942bf844589ca2ec21a9c79309d61dea092c04100860094013812515360d4c26d87968573092415c43538082010c01280270ae22ec40208043004a009c09284d115350bf62bf876a85f312240c4c2f90d79055e0c48156824b04942228796824b04940f5c56f0f35049613184e30ed6017c03082fd0dce1ddc0f587250f0e04943038ab10ae61d8c3bf847700fa105c05c8ba10b610496131806300ca1e4c064854f0db62424092877306a61e0a392c2fd03d6098c37387250eed07ae0f582030ede131c3b1472580be01846a985730ec61dec3bf807d078e02e432488ef07321dcc3ce87828dcf09240fe86af8e4e0ae217ec0430082009c012857105f9138e27185750f2d138e0138041008600942bf84e717611116278877a869b0f2c3bd42fb877a1e1c1eb8cf0854b089462a418190e60f0442c4175879201f44e141738ae605cc1ed817502e6111430282a482e705d42718573030211142b7834d0a422dc441b889112f605cc382418185f60f7c01086af0ae22124222887d182205661168607036615d40ac81808d5f245441b81730e0a15bc4488521069a25ea0b9c173109119de0a4867718a91ab601089e08cef0e1c51f856314ae00b433d44df8c16137a31dc84f081a2172149c5dd0bb60a4c23642a5854a167a313c1ab0c16052462a82db005a2eaa310c89d13ee22ea1bdc37b089a120a2f3c8ef121208e42b584188bab22442d18b0a8b7f028c0f281610b2e001a04fcc73013e077a2cbc3dd003514865c5879d17f90a7614e874e89c715d43fa44458ae216fa1e6c0a10e810eae0a18ab8856708ec14c8297000d0a763ce8b8a8463163413c8a750cee289a0bac5730aea05d438288490fea05ce2b8817282eb05d42b9885882eb175444584ff0726098c15985b082bb)) (q (ReplayFast.packedGroup 6 0x2f605e857101ba004c02085a5071e056420b8393122a043c4ec8cbe817b037411083df01462a4c54481e108f22e1a05dc5ef017a02ea06ec4f701ba0e4c0a0879d00820e3c48a857102b216b429084170c0e32fa304c7e300fa1eb227bc57109ed181e352859f8e0a18b227bc15902e608dc020838f0b5a0e4c29084170c5a1c1435284f70b1a15b227bc7fb141e200a265c8eb0d0a2d521d7c61d049213443e3423787260eba0acc159046e2a2c27b4159846e13dc2b88021107a05646604237846e0e4c41585750fd2132c23b88cb075e0e4c66280408997132c43680ab02e60f7c2cf80dd1001167e2ba87e9105608dc2c688c28b2309e4250452d875e010227bc5711b31132e41e857109c221a21cfc39f0f91131e2b7814e87db235437083ed0d050a7e1c7856c82ab116417e414f829e15c464f414f8ae2211c43d814f099e220a0a7cc83029e0f7c263414f853e224440585710ae6215c3cc884710f6131c26587d91ab2053c02084e111122dc4302883502aa21c2265c571193a211a263c8cd108e15cc2b8887b09d21f640388571108e15cc42b880b0f7a01f414f83c7112216343cc85210a5a01021aac35505f23372238c36f03c204a4035429f88e217bc26385350a6e001c4e485df053e0502263c4710bde1c8a238c847111215c464c43f381f606fa1ebc5df0bb614d45ae43ab852a05c207bc0c501ee01d20eac5071581044e20d841d03e102ce1d585ad1716219c02088630416165437688b511d6002c13d85cf02260754020886304161654433827b0dde16b45c5800b0dda23ac1eb810d0b9e044c22586f70c961ffc3128397172e02cc3d843d78082218c105859504f61bbc48486ed11d6236c27b8980875711fc20a804110c6082c2ca86ef121216b45c588670dda23ac00585cf0e1e219c02088630b2a1bbc4848032853b2fdc1c383890756001a020c0410f9a15c442e826389d220ea116c52505f903262c682cf0e3226b2020c56f0ae601044328551019208b430483d70b3d03262c888290ae601042a88209053a098c42f817310ca212c2b8824919061ffc3ab80c90b1a291214ec04110ca0f5c131885f0aea1f9c2b980410aa21d64104817310ca320c5b887ff07e620a2131c57300821544104817310ca212c2b8885d0996218430287590aea1ec43f3807d07ae2dc42cf8829043e11c43ff4041808215cc425404184c61ec402083df1ab1010641d804110ca18544308607105217bc0b9866910be15d43f38b2f0e0a1a945c5829d10b6098c3d8857110ba0efc48583df098e1932334c57110ba133c41d464d91861ffa30ac57112750a762b782630f621d64430820902e60f8c2b8885d10ca132c283885f1ab2320c30487ff0eae03242c6878c84c724540dc80ad0ae221741c9856f10ca1854131824502821934382866904120a744dd8be910c119a611686690be60a2c16b86f1047919a6432857107260a74316464d80fa15c4334885c84c715bc432807d0ae22174131864d0e0a19a63528673107519362b889b710b9185603e80ad105207fc12486150e0a2cbc0b982091622216a250c58d09410fce238857307e516462ba87e68083164402040bd853617741b980bd1a1d18fe47b8c528c73144c2e2463587b2009a319c7c7104a13bc41841d983b201d2318c94715562dcc003462f964e2052028c0c900a118b600285b084df028c1378ba68c5314140f541f983f21f5c69688088c331b2c36789090e2a0ba422c8024802300445234617802225d2308c01116d1012e008804a8ba7004432642f180220bc224dc01109350d86008836084ff004413f44a1802212822ddc01119a5056e008815a8b2f00442dd4471802211c20cac0110329164e008869889c700446a7448980223542222c01117251056008863e8067004401943b78022336a078c01101e10ea60088a00849f00441274115802204521a9c01108290d3600887948633004453242fd8022229217dc0110c710be600886348573004430c42a9802218ca023c011008d0a06008862e84b70044318402b802200aa10dc0110c5907c6008861683d7004431441a380222a420bcc0110fd6200c41687d1050221ea092c7ed0fa607c444140c79a7a2a643e840678a6e27ca032c13f0142031a030c38f08060f044e1405f88ca2e5a021c05500ae0acc15440418ade218a013c9c90cf1007e008801e804b22fc008c04100860094013805f153600443cb85711762133c3bd405f80221e5c0d1806500221e5c092876703d61e1c1ed8c830ede16342ba876b02f21e6c2e380610726017c200840d0f06248c3ce80930ba6225c3bb81e90cd1017e0088797024a1d9c0f587870aea1dac641876f00ca05e43cd85a10086010401380250ae22ec4033876300be1dea033c0110f2e04943b387591aa61e4c3bb8507049207a4357405f80be018403e81ed078e019c10d41eb82f21e6c008879708fe15cc3bf841703d60bec1ef86bd0ec61dec352821b80221e5c0218041004e00942b889151a922ec20f5c0110f2e04943b381eb0eee010c0208027004a15c45b88bb10f2613843bd41eb80ca05e43cd85a1024a1d9c008879700c2320c2ba876f0ed609e40f482490762105c0d1c5730efd05e6008856f0f2d0196008879703d61e7c008879700ca05a62f780cb8a5e032a032c77b1162) (ReplayFast.packedGroup 6 0x165442586ef0dda23bc48488b50472303c3688176857f0104431886109da1f32134c269032225a2134c1b30f9a0b1415f82c70082218c04587e7095e12b41de8269080221941418867151e1bbc484898109f6156a141c28b1029022e045828310cd0a9641d804109b2218a045c50710c20fa40208863054a1c4c48e859505ba212c20587cd0446022c19e87b088f311e442e42a58a0e218430584bf0b46010443182a50a3e236c13a881504a6104c0d9822305a90a9628388610082218c15281b3075f0ebc3e642a58a0e2184305804110c6158c537826510760a94278802102361f32149c5f914e62c6c1498539000d141e020886309ef13ac41d44bf8af62192045c14907c210d4045826519d2005224ac01513a911e6266885e888301041f6886288271f34205c041075e218a1f6c4e510750fa61e683e38082218c41d857f09ca21721efc6f119250d3e200834e879b1f9c0208863040e1ec40f787ff040220a40f38acb10290f1e0d98c54875f13c441d439f8062219a13bc27705f90d7e2368612867b0f4441d40738bd610b403985df0a7611b219bc85b0082218c19ac3cb10750bb61af873082ef0e4c17c82fd055207ac0bb864513020cdc51180968417010443182ed0e0a24744e7859512da1ec410587ff0f9a243418ec85f09b220ea176c04110c6107c17687e7040230bc39b85950ad60cdc4a242ed8082218c40a831d041607d410687cd0ffe1ec42bf8bad10ba0a6c176431d8082218c2ca86ef11de107c18e856b0a0a16c218ec41f07360cdc4d342ed8082218c285841f0b5a219c5c589810e0a247426689cf09ce217c3d887cd05da1ffc0af804110c61de43f3883b078a30ba176c04110c62604382891d03ea14f441d42dd8082218c14ac3c510750a0e40a828b1605093e55584c2846f0a3416c4047808e0a0a118cbc108d908be2b987fd0453002426342218b421af43828a33090616c42da8335049d082632780e883fb1b8c42a417782ee10440f841779096107c0f8411b870e0e243058cef04ca1adc08d814700d605da0eac0051155000600084c682fb0c7420583ee82f308ac4a941698dee1afc37688eb0e39056628a89ee824b06cc673410f85a6156416b40dd94aa02fa062c60b036627d459440af88361bf2000c573000102ae12485a10e0a1c4c59785b3015e104c31440018ae202ac1048173001221442c580011096209c12485a119ee03143ac87af01ba1ff4244827907d2272a06ec60507b61cb2062c0090412000442580ab0822104c0b98851104e09242d087cb03fa07ac5b180af8b1611643b882f8815708240b9800910a2000441382490b4202ac2598cf70c0a0f6c057872d0b0e1f2a057c20902e62cbc38586230e0a27742c580090b421ff46be844512be345413c81e90eb202bc63840ab8012290a038c03d0f2100262ba80ab021e037400a8071122a15c42d68393041214840b983cd018a000402081590146300c092822f0de600240b1c007070e119455340098356315408280091a0505661c980c5000201040558071079a037400a83e3122a15c42d682090a4205cc1da846515fa300c4a78125871e16b409283af02f103160558071079a043c30280dd002a0f8c1c9894716ae301c003809d0ea60ed424a80c50dbe0502087c0dd0ae2258a06ec0ab00e215c43ac833d01ba043c2708c08821f02ac104817300e21d6419e80dd122a320c3378d5309c21fec118882481bb01c40558759067a15c448a820902e620fc26a8875190619bc4018d53046220b2038c9150ae20e4c055820902e6043c038804102b21ed464a807d01b905661c98571021e01c4020840d0b5a02ac104852102e6058c0b481590eda2e5437f83c702fa210c6048c830cde1fec508858d07d905f61c9857100e20104055820902e62e541e3840d122a26ec41281ff133d05a60b183930ae2043c0388041081a0e3c48a80ab041205cc4c683a10d4a1c143ae876d0f56141c4dd87b882c70e4c2b8810f00e20104055820902e61824176815916da1db20acc5710009043e48a85710b5a0e4c05582090a42043c11b8041071e10342cf86a50cc20e7c4bb84e90f59043e48a857107261ed464a807d021e1a941cc852c821f15c41c985ad015608242908705046e18ec31640dd800a2e5205ec27903d22aca055c57101560374009804102b202f40878a1d0b4a0e3c20b829f0e0a256c47c8842821f02ac05e810f01ba004c02085a5071e056420b887503aa21fa05ec10f017a1e8443a40bd817a274a0aeca1916fe272416e40ab81560372087c3df01ba004c02085a5071e05642b8800502c605740b48575021d058e11083df01ba058c0108571000a004c02085a5071e0564297853b11be12fc14a817d0452043a14ac5f3052a2e8a110c0dd0ae200141ef8013008216941c78159098214bc29c853b000e014c2ba810f0be62e8a087c3931b4e105c2d68599021e0e6c65c8440826704cc012416381ba058c2f9822082c711e406e83df02d205641c98da7002601042d2883102c61ee223cc0dd07be05a423c81590c6613dc2ba88e489ef105c1c08b4b0e121afc27787850f450f7e2b880dd07be009c0b4853b06f2258a23cc0dd04432f5c0a040bd817a037411088f11391088606e80bd04422f2c0a042218a7214ec0618006821f20c441684e11049))) (q (q (ReplayFast.packedGroup 6 0x62ba87e519060002070c14f001215c46418cf68133050440f408182e6223a020c04119b2018e40a850710c2018c0bb886480c7168c020c0810fce026443280e110520104431811d00c6216c14a80b38402002c6178595083a106c37688eb03e20b3c1bf40998082218c18e80e1023a03cc3ab82750082218c04c87b1175a1f342bb84e710b9026608e80e1105203cc13c82950082218c031885b001602043f380b30dda23ac16786f70d7e192c09a892705f6190c1e68099006907665cc81e481e70104431800b023a02043f380b30dda23ac37b864b102a173c22580f30ffe03043d8857901c220a4031885b008203d442540c181462a4c1dd830717a22a240f280c103b2036c54f40f5815a00d404988a281e7047402088630016038441480810fce02cc37688b5132902ce020886301c220a410080630166216a040c04110c6018c42d80e1105202043d883cf041a03cc376859481e70384414806310b602043d881350082218c10683cf023a002c47582cf01e621942ca86ef0dee247448486bf124e0be407a8a33066607aa079c8eb01e609d431740f38082218c031885b01c220a4005811d059e02043d885cf11b6246410d80f310c9086e070882900c6216c09a804110c608341e7811d0016165413886f70d7e03d61db833919f103ce070882900c6216c09a804110c608341e781b90b5a165437b86f90c961afc31182b7056a0d8432b86710d2e094401480f301ea122c2a5838307860682099c00b06310206031833701021c1448e827a810316040dc80630afe21742bd88650aa202042da411d823a0f8c3f3412f825e04ca040c0ad0082218c031885b10960f04070882907d228b44e0824b0dde23bc48485b10a16086c32086e901020e8a08ec8670082218c40a811d10ca0a0c0bb89f08507217408e828282ef17a40ae411d8082218c031885b054a038441480410d6a218a070c04110c60cd442f811d01c2219c64682be81c3018c42d804102ee219443183e9066a217c14a85950dde24241f187e70b462a1c05785c701c221840f886ed11d6002c1bf8109146218c43ff437f87e6114c17e40e182ee2e2c432804100c6218c1f482950b2a1bbc484885b15ae018c070885b10ce11540bb886507c61f9c020886307d20a542ca86ef12122e2c37688eb0eca2a1c01240e182ee0104031886307d20a542ca8b8b10b6219c37b86bf0dda23ac005837f021a038441d437f8082018c0bb886510c62e2c1f482950b2a0f8c3f386ef1212216c54386f70d7e0ebc1bf81f10836120a1d7c1770082018c43183e9052a165437688eb10b6219c5c5876505f9047608e83af10cd04760318177170a0fb4084844b008221941f187e710b6218c005811d07e71bbc376890911d6068c2e543ed80c60ebc23e8335175e217a1d7c33510be010443189c90a760de41d7439f9632272219ec5ed16321d2a19ac04110c60f8c3f3806310b6205419e884b07820cd413a828b050a219c3ff81ef11da165219ac33510ca289440a433d867a0cd6031885b066a219c1cf8455023a1bb447585ad171626941f187e70dde242454382fd015e07c21ebc65509150e7e19a811d0dda23ac4cb8866866b0cd41928860866b01042698862864b17dc16e89c90a6e2c2216ec5f707ad0a9619a827a83170c240c5427b8082218c1f4859484170ea42e5411d87d2018c42d804110c602ce19a859480c7141c031409f84f61052031c0630ffe010443182a510be20ec27887cd117622745e8881480c7027c3f384bf00c620a4020886300160c940fa8861052a165437789090dda23ac37c8623073e09e42d182e912320d5c2e3847f0166082c0f581f10d66196408e845a852b0b74192409f8082218c14a809f10c90a560208863064a0a5403188290492010443181f50a990f362bc884a873f0e7c40a43c387a22562192c84b08820c9219ec57910c90c962be885c862f0acc1f98242858f31440b0831684c7169c1ab41778082218c04fc57707da2172045c219013d018e163808b0c1605dc2a9833d10ca0c94200806304c612b2031c08b00c6219c29b846c80c7022c0bb833d10ca0c9420085a307d2182c020886304c6018a19ec5530aaa182c289892111ee10f40a382d9095a06640948373000d0c962d183e9011605dc2a9855509f6182c02088630b621c1448e8595077a098c2588325095e00b455082d90332001a131c17701160104431814702861444555847882ef05dc41d41918c162a3431f41778c16022c020886309e213643e6885f03662aac2b283c3102903160d989388117022c283886102ee064406284128323110442e41778a0e21840bb8389177e20520bbc50710c205dc0c8885d0a22095c40a41918a0e218430582630f9a06cc2b141778a0e2184305855a82b3182c0ac85c5171e2482045c08b079a064419e8177058d0cf630582c78a0e21820bbc1770ac506460c88815058b0a1c56341918082218c1c382be82ef0104431817703220afe27b886084d31424012419183220e1c19e800682ef01044318269162e05dc141c57710c905de141826910c216b41628191058e09d404587e710ce2e2c15f81ad02ee0cf6144881482ef010443184d310be24c43ff800706a205dc38989dd123a303c2ca8093077a25a41da41778082218c00585cf089612bc25683bd0872) (ReplayFast.packedGroup 6 0x33ec14a8559058503262b580810b4e086c064840105860684486839789d20ad2161c60119ad096e2a8853316e5068633082cd058615b41cb81c0819312cc1c98019043602b44ee86a50b4e0a9448583a300fe13a4140825b056a191432d890d050606842b782950586364c06480968adf180412c852d15f617142988ae28ad70a942b3c3bf0435156620086a509660d841d1455587260a940b780358762024c01a4553839a0eca2a8c47308de001a2a6c90d0a970ad4274821a8a5b18045944529840605ba290c08f04851456259835d0af20722285c1c705860afc49882b48a1312cc1ae8231099317a40ae809888fb1b943ea84f11085035e390853901ad08c613d84fd01f5018e2f5806281af0a84390830901ae1322061c4ff04f5004e00980c30fd1062600987e916021fbc061c0310fbd018e11885de80271f8c00984fb029e071c1e5824f040211f42ca86ef121229443f984eb0b1e1fba009c1c70796093c23f820108fa14243f7852f00c6112c51087f30b2a1bbc00988c918fa030a031c1c70796093c100818900c6053c2d581c70796093c23f82010016120c1bb850b0fe616543778909170200242be87e48a1711f428487ef144217a44878bab1391018e23f814f00c6100c2bc87e48a1313ac0e3447d966e1fb2127c1c7159a17dc1274447886223040fc424f82ba1f7a035c06b049d062e0af818a87d325a45cb429b87d21b1a0bec5ab02f901ce14d8072811b119404643e787ce11f221fc3e7088d0fde1f3843e86570f9c195404187ee01021fdc3fb0081141e5918040811f023c0204327864e0102069c0d30081036606c804081bf037c020447388e60102231c4630081117e22f804088bb1174020442988520102213c4270081109621280408847108c020446f88de0102191c323008113de2d6821f150d135e18388d28167168c05941558b520552269c5a70ba50bc62d082f0898f016446e41bf843e06fa079c5a501e513163058676897f0c5c34844b191a20722244c58d09110cc64d7821a85e70cc4179417d871e05f2021cae1008511662d48458895f25a460c4493851a25c2045c955011501ce0188072820700b4081448d8bee254223cc5ab0a51116e2018a0e888317a42b3443d97aa0a92219c5e3013110ae68080988827333410d440b988603ea1ffcccb03910fe6668809887db307c04043e998c2020216fc2df178d0f6e5bb82b484cf2aac498420184ce080441282670402081c1ed87aa87cb136441243e387f20102133c7e3146e0f0c0f387e1041a099c3d243db946e0f0c0f382678146099c26c8cfc879f0ffc020402387760d94011405d8146017207ac55f0ab606ac1284001800203d21e6c001157907f600081fc8787000424641f9800207e2137c00104dd0ede0008c408763000445143af80022a0a1cfc001119d0dc60008b1c8033000400c4361800210ca1afc0010dd50d760008d3e867b00046714337800234a219ac00119590cce0008c8a863b0004657431780023002166c001184d0b0e000889481f3000407c406d800201b215fc00115b10ade000874c846b000411a42b580021f5a152c00110dd0a5600088328467000411942838002202213dc001110d09c6000860c84a30004307424b8002160a10ec0011119086e0008844839b00041f241c9800221520e3c0010fe105be00087ba82cb000444040fb800221e2072c00101f2314461340638fe6101c3f440139212004c0318c5f11ce205a06bc9c90e061792061c947000d02ee0008bc51012035c419406f8002207c023c0bb008d00260028008808f000414d81e5008e057c061816100de135a023c0e5053607941218165184a011c0e340e58002030c14d81df0026016402a816f17e208ec12182cd039203ec11a858301ca124a0b7c05500b20a6c00983171735011e4e48001184a00c414d81df043a084c0f2815f03ce030c0e6801300c6087c5e58535000e042445b800500121c1448e816f195e011a0b7c5950e9213344f140478002004c03185c7043e223469f8881106621bc48f87bb0b6604d438383b10dae14a402340c3940a05bc14d8243017607940618bf102be30940e3c42b0436001c1b983710775030e0b780bb0536090c0f280c3038e01645838164818710ac06188c8838f000414d81df03ca26645cd8bcb059a2de20b7c29b048602ec0f2816f049602ec0b780fb0a2200c414d81df03ca01640cb818f038e157c44d84b8838f071c65a424b82ca01be29784c117960dbc6aa806e82df03ec288829b03be07945f8815f02de12e44e48bcb077614d444c40bb853602ea117c07d00c102ee1218013017508a625c857f1969087e315801317f5086e00085dd06be17920f4c537000d06fe40787df104230bc04c4173873e0cf20a0c5df02e607740cb89c8800300040a041738bb6342c4e4414f8026018a08ec2c5047503ce2278bcd14d100062b98229098e03cc413879d0082000411785750fca07a45728501023a05cc161884d07b6131208ec35d000208bc2ba87e501e6209c667885281e720e416087cb09d22b92070c827080620aa05dc1bf01f62812004ca510b661fa4124882a800315cc000856f029e0024572814f00121f2c2748838800315bc10f836d0f3a053c00482c101c2000405d8173160a21442c58551104e24541248a591419)) (q (ReplayFast.packedGroup 6 0xb54119877d0191054e27d80230132013409380b70aee0874061813b0506053c040848913bd04ee0e3860b050607e40f681b302de28fc16288c0824f013405b8099004613ec1ae8231084e0b0a026c0b7029e0b34141802309f60a541998127038e0f0c09d835d0462109c2ff85c5048a013459c865c82770a0c09380b7029e02045db81c70b220a52093c57b0afe0d7205bc0b7024e2edc1184127824e0a5404c80b7043a012c0e4838f0b560a0c01180310af6020416681c70c4a19ac6bf4127813202dc10e804b03920e3c2d58283004613ec12c86030aee15ec2e28231038e27bc21d82a103621b8432e812702920c32093c6250cd630e416c8ab9000e0a7413a8701190e074205bc02309f6030c0a982b5074602dc0a180370ae502de02581c9071e0d9c16685ab0c4a008c23f81bb07460ab428281f10ca6030c141804b0132054c15a84fb0aea00dc084813b051216b4324821b09ae049c250816f06e207dc00e80b70126129606d812a89430a243058aa707ba0e24255873f087d06ee002815306ce0b3402581c90a020e3c2d5857f176a07e4126807f0375122606180230c1613ec28f83cd006e15742ad810903620e241d4803f01ce18a21d1c153056a0d9c040850105060a542dd8bb482a70d9c04080c3000a012c0e4838f01320a0c0118153079a15fc3be8947038e001c244817b0529054e061800506ce0b34040804b0392103404c802302a615fc3be8947000e05ec199831d129105ee30581b3028624e455c4153818600141b3804b03920e3c04c802309f60e8c30581b312721aa45df8c3902f6051c0a943a3859a02041998a49144d0d9e06180990062008a171c26507122a9a0e8c3bb03a20eca16ec1ed02dd07461ee809302de07b40e842a385c62b22150c325059909be0188098809715f402541e1858a02620bdc60b024a06cc59480210d52065c0bd40cb977e0262025c57906b9008e011804b0745009612c809880470094040804b0196008a0b6c025010205b4264821c82db009404080cb02da071c025857f01f505b62d6814f03920a542d582490e8e01bc19a4023829e16ac07d82a509f615fc2be8bb9176a072420382dd064a0a5418e84b70e8e275c0b7833503ce0afc05181df03c20ad439082a3054205b41378535094a008c2af4079863a01e216ec14f0afa07241c782a5080e15fc25c82e705ba14dc19289c9052a0c744f584b70e8e1c140b783350d4a12cc1cd42dd8afa12842fb82dd0bb2156c1b38336894312e4173814f03920e3c1528407052a27ac38286a50ace0e6a065c0250102053c2d5804b01f60a942bf8bb9176a030c203852f019617dc18e850b13ad074e13a8b270131048e2b581c8804b012c1d180250096145409182b50132251c0e485a7054a12841c7825b03a613ce162852088c30f3c1fd833f08c103d622584730aa2120c555837701e9096e26b825b12d5128607d82b5128e13ec0e485a7054a15ac5dc81d3082e0b1425086a50e0a294c38644a1882e0e6c17382288247012c09183a381862ee20cac15f0a85048e02585c7004a06542178515074609d43be8947000e026408fc0d504860c1c08f8123077510be166842f02be128431843a38efa07245dc89470746001c141842f02be1286054873287470a9420b81b301f613ec2bf81c70b4e251c00383a30a3e0bc42af8ceb0ada0e2c1c783450a0e15441fd43a3944e252438982450cc202641448a17061b299c0b74195804a012c07d857f038e0a540ca8931050616445db4195852a03ec2bf81c70b8e14c40538283066612845dc40a781320cf445d40258a2a012c07d85750132029c2bb821d0a0a0a940e485c701f20f3407d8577043a105c2d38195048a252413a8333175a05bc23b857f004906560ca89871291065614a824917690326354855d033208ea053c04b01f615dc02580fb0a2a15d406481c902ca02642bf81c7055a05ac152821d032a0a0c142821703be22f405480a70aa2090c003832701b20c0c02089b105c906562d381950e22269451882f90c5208e4126807f03871c1433081c2832b105c28284ff0b4e23bc4848239032a07c434f830d134a28c417e430d8e261c5c36686bf0e6213cc188830f061a0e8c241848b00fa115400840c982ca03240e441d381f615fc5dc8bb5063a105c03c409783a6299c04b4575856a15ce0b2839189ba086a140c281072115c62bf81c68a2b012c2be80fa80f30afc4eb4025852a04d40e3831d03fe27ec0e2845508a601e4012403380661e02284c08f00e90e0e1c184828a070c6c02044b3877a2a4a025c04b03430594267821a81930a94227838f0a7d012e259835d0a2a1424064856b054a100c1c78081089e02642d381a10d4223bc34286e10d760fbc57682cd063e033c38d804b0529068622d821a819312cc1ae80990a2a1424118857b019209d40d084fd144a0cca27ec0c1014631442a841a189f615ec0e3816f03420a5427e8332819312cc118851506ba026428480810a060a9427d81c701921a0438981a1052a091c16680e502de13f60b085510aaa365432441618efa0a5c0b0823503b9039616680c10146154414b80e4848f0a540e385a70b9a246427e851f025e07ac28582468ab3153416644fd8b4e0b3c1d485cc8343086c2b78396819315ac28184fd09f61984064816f00fa) (ReplayFast.packedGroup 6 0x6d4403818f0506104c1e1843109b220140fc89470a2205140d981e700ce054c1694067878606d44038067031d060e14181f9031e06d440383c3036610c40f3880118aa03140c141bb8aee063a0dcc4eb082506d620984eb050506be1ee8b5a834b13ac663419b85161fda0c8c4e50825063e2098d890505060e5df87f682b3182c47b826b04b2248465d8389185a2eac61e819082a70b143fb40678a22095c3fb404b8c0206cc57d8513124223dc0bc4037837208141ed4023804608c40618bb6806731cc56781de8047012c0118153006e05642be81c9006617d4033403382a602041e680230096009401b857701f208740ac8b9702de087c0b28295006619842bf8d83038d00ce28287050e2600cc17485cd0b960d4404c811505661cc412286cb124a25e42b8415982ca112c233845d010203e44cb87110afa07f20abc53f02c9027e04783fa80cf177c1fe85350e4100de01b80250096008c27d835d0bfe17140338465070e015c2ff84ad00be097a033c1530096008c1ae8441013e151427d80370bfe171403383890ab5027e011835d09f600dc2ff85c5004a055c0d484fb0bfe17142ff809f0ac9055e2ff807100cd054e02586310132012c14c811e813f0e24033c261013100de012804b004613ec01b838700ce17fc4f781530a62027c2b080fb043606bc1cb415380ce04f60b2821b0b5a033e2678bb880cf008c01b8387004a012c27d835d00ce027e02c8531098224c42af8305036a060c25c857d0615019e01b805900ae012c01184af004a00dc033816501f2020410e85050b4e0d4414a81c900660a7c012803706a2019c040840101f20f341ae802308fe15fc10e8081052a0c741d7809f129100ce38287130065019e0118037070e13ec2fa85350ab500de01184fb006e12442478067087225a40d2856480cf008c01b848f0922112c20084fb03921174233896908d20e3c04080cf13de06942b08aab01f2019a067c4fb17560204025821d0c6205944cb809916a61c42033c5ab0ada1ac41f883ef019e13d42e882750486026201bc0670096008c27d803706ba109c09e85ab172e110407c81c9084e0e3c07d840104360dc46a2413d93de17fc07d813d000e2aac0d2855c827b086c00d849709d20ad40d7856481570c1c17240378aee012c03381c90802009414a802309f6087c10e8153020e04f40038631006e059404080f901320cf40ab80a302de05640ee818f05fe0ecc1de821b0156071c109819789ba0ad2055c59b0155063e2828731071e1b2c30c845716a505660cb818f18c612742af415783ca065c0c783b50932125c2b0413d809602a4033802309f600940ab813d01fa04ac19e809882af054c083843f069212e42bf8273056602620a9c401172e05bc01e821d03920a5404c833d0476091412e870d038e356c382406782a6008a01bc72100cd00960118025039200dc0a9c4370afa0d7201bc025039206ec011860b04aa08f2012c1bb0046182c0258025006e054c256838712aa0b5c10c823c82a7008c01b8149047900de01281bb0046182c02580370882109c4f785ab071e06c40ab81430292127c0b78159155603e40a982d503ce08445af81c682af008c01b89ef0362012c012860b02a60b6201bc025072606ec011860b009613ec1ae819b058600dc4aa814319260b5c10881430c1625ac18581570971066e1ae80250046182c02584fb091a066c2b286a9093e08da0cdc0f9072606cc0d88015020e27540b783710ae20e3c10e821f0335054e1428098820f1094214803e804b0e4c0dd80230096009465d835d02a6041c146857485770e4415a428d972e085c0628021074a00fa0a9c02319760d740dd804b09f60b0c4aa88bb12d60c2c25c857f1539009602583930376008c30584fb004a054c318828f028602a445d84ad120625ac1c4815715e9054e0dd80230c16012c27d848d051a054c5cb8217036600844f086a8851b0a3415d86a882a7012c011860b09f6054c2ad855d070e06ac1648983000d054e011804b0596065c0a980988597012c3ba823c804b00941ae42c380460e1c30584fb0a62156a0ddc04b09f6008c30581bb12aa11a400381ab09be1594247823d824e02620ddc38706e6156a093c023009613ec142812704760a143058bbf0712090c06f845d02a601040dd8323000d031630580c4824f13ec161804b06ba008c09382c3008e182c11e8bdf0366124c354423d977e0e24161857f038e0874305816f056a080c0a981bb12d212b4253812d077a0f5410d81c9003a01f439441bb8356065c2b04153977e0e24142860b17760794165899d075a12b2093c9cd0097049c2bf804a816f10942148152809b0b1416b404b809a008c04c80b7024e15dc10e80c309f6012c2128429177e054e01f81b10c1628fc2b282c51951012e14181c7016e053c040804d004602640938577043a030c02581c909f6054c13a81bb047a05bc4e886630d9e0a7401b816508ba0fec3b4873105fe0eea14ec0df08c60fea11ec60b029207dc11e800708c607442568389177d08f60a4860b035633cc1ee899c83ef0e1c22f84ac837702dc0a780810506054c13e8275038e01340118099024e15dc10e80c30c1613ec122824d0c520be41a881bb029230e400381d181be08f20ddc60b0376001c0bd814304660b5a0ddc14f0356)))) (q (q (q (ReplayFast.packedGroup 6 0x102c27d821d009200b41528087029e2db45284087878607e4026803b01aa00b416683ed054a012410e8039038e087c20584fb015a019c15684b50d861b2430f82af11d61afc38382f10b96260467684f70902173413e834c805b0f0c0fc804d0076079c01c83dd03663154016860b02ce052406a899d0a3901260f381f9009a00e401d83c303660b9c00c80490c16052462a83e102ce10d40168089007d012601d83c3064a0f0c0fc804d007200ec00c8087054a086c20580d5043a0fb408183d9099e0c4c0b28049021f1df42a88a34820700e40fc804d00760f0c16683ed00ce071c152821b08160bac06a821d043e13ec35d86b912121b5447584f714a228c401586950346172c19784f881cf251c60340d5836624843008178810f0c5410d4059810e0192026c06708620b740e3403b873e00e61e18067007600e421881ef031201344e3892d0fea14343f9857d0a220514073850f0a5607ec1568059000e042432a80ab08260ffc1e281f900ce07bc1e181b30862079c1698447048a1fa420b80d5089627ea055c2c50fbd016601c81f900ce07bc0c4804d0fea308428f8378809b01342be83fe809b0134209803900ce07bc0f383c3086209d43ef80590a22051412b810e80b3069401c404d83f2019c01c81ef031224b421883c303ce00f40c487f5001613ec0d9850d0fe6238c3c68711082e24243f485b3048a315201cc039038e00ec1e181f900ce07b428881e702de07840a281b305a6095c04c403980b20b341f68067038e07b40b7803b09f607e41e181e704f615dc10e8039054a09c4026813f000e069c02888fb01561bfc47589bd0cbe112c080810306820102055c21d043e16cc04c8245058a0b52026c57700b200e4138821d043e00ec27d83c303ce02ac38889090b660264122804c815715dc02c803904e20a9410e827b059a0fb403384fb0786079c32f82d7145202645df834100a226f447d844b03b900e62bb821d00b2087c13d82cd07da019c0e381ed02de00ec27d81f90786079c0a48039000e069c0c687110156197c16940ab813201642bb83ed09f6087401681e70786071c10f806703da05bc0a4803b0072001c0fc81a7031a1c4413d82cd01562efa0c6c9090b660264122828705a500e602c857707da13ec10e8039048a297c37f88eb031a00b403381c703da05bc1e1814904f60b3428d80ab937a0d1c0554039878607e4033803b038e07b40b7805907da0b3413d8577043a07840a484fb03ce345c01c803f12360d1c0c78711121202640e8876d033b15f40e4418f937a02ae22581ba80b315dc1e1803b066e07e40f380590366143c2fb810080b307e413d8059031e272202cc4fb04f6079c1e181f90076019c0e381ed02de0cdc02c82a5043a053c52887070dba02ac0ce821b0702292c2a740ab84f60f0c0fc803b00ce071c0f6816f066e02ac06a8007031f054c0c1c16509aa086a06ac13f142e02840c68d23025502ae13d83c303f200ec03381c703da05bc19b83410696086c26a816502a602ac0038a1701aa2bba0a9c53b06f101660a485f905b6040c0d3846d095a0d1c1c6403b89f6019c0fc83c3030600ec0c481ef03da05bc2bb805908d605242fc8167031e054c2f0418f88d60da448d84ac82cf06b40c68ce680b3019c0c481ef043a07b40b7827b0786053c1a88059055a0a9410d89c9019607241ec83b902ce0ed2065c381080e294438486bf0e0a1a941df838f13ca106424584510ca900ee065821b0076060c065827b070211fc16683ed09f607e40b583c3055a01442bb821d04e213540b2818f14d610740da418f89f6019c01d83ed11f6032c0e381ed02de0b341e181e70896063c0a583d907fe105c3c681dd84ea040c02041b5937a29ac38a841b0dba164c2a7403b8076032e0c1803d8372331a01dc2cd07da060c03381f90786079c13d81c7054a07b40b781490076145c10e80510afa0ffc0da803d007e246c1c281ba807b0b3427d803d035a032c3c68a610802103428141bb87ba12a20dac44b08be1034535403b830600e601d80390aee146a0c7c309163d05e61358178830713ec03381f90786079c0d9850d0a22143c0c1818f036a071c15281ed098a05ba0dac1f9078606cc03381e7086207bc26287e8831f0b341f681f9078606cc033818f03de251c0cdc41309b21fb20c7c1e7038e08740f6816f028a063c065846f128e0f343c68a6108020c6c1f180d90131032e13a80cb05a5063e47d89470799060e0f381890bee07bc080815385160262033c3c303f2079c1418431031e06d440381b300ce20342fb83ab02a61434287819b0201054e2fb81b3165228fc0f4406783f206d440383c30366104c14187dd0376202c0c1847f0796019c0a9851f0abe0ddc19d8205100a077452e838b00aa04241a281a30e121afc024855100810816293815283bb06d44a3880682a7019c2098283030606ec0fc818f036a201c1e1843103ce07740a984d90fee20140f2c9470589077e4a38a5c83bb0a0c21883c3027e104c0da880703f2077c52e81dc83bf06d440381df128e20120efc41309b20a0a0a9c283101606cc169815303be251c0ee4153848a11fc141800b02a628320efc2830896113c06981dd89b220120a9c57d1935034e3be8007014204ac1da83bb01be034c1ec830715de00fc17b8d9080cf) (ReplayFast.packedGroup 6 0x2c51382790e7905e659580c181820ec40b080a9000e0c242a941358af2070a099c18502ce15e42bd82010386172428f845508a60ea40bc865713821be431186ed116a151c27284e7041e04d409987fa834313344354185800604ea01ac0c1006a1ed2065caed0412055200bc27b019603ea007c827078220aa006c5771281000e00b8099002e16b45dc81a1002e059c2d68bb9001a12ec10d84e9056a01b4001800f0679005e2bb8016822f24941ca8624802f005c43e8117099a221208bc167001a005c51c875a802f15dc00b8bb280e3017c0c781ea80bf0e3c2078d6a802f00340b38b9100e215ec2ff8579002e09d4001805f046a05840198969030a0e1c29882430ac2045c2e084ac80bf017c2df4017840216a400b86ed11d6236c28f81799262031a0acc5790369000e0af80030c6101c62ff8427034a2aac49881590b8a01c413041599242170c0ac400d8aee05e400680cf819e05920bcc00d0132003404085a7050615e40e48295059a15ec01681ad071e2d0a006c00d112e0b340b3857702f215e42bd87c303a22f0c0dc41d1805a2c4a0e1c4e5107105e62ff857b084e11740bc83fb03a20a8c0e183b283a309b431c400d801a15dc0ddc87d00f71394424400d8af615dc2bc81bb00f6003441684cd105d00360068803099a2012006c5a9005a0b3413c800d0b2a12c41de838f0322189405e419196f61faa006c5a90dde1bb4475800d186101ee213845d02f20fec03d819103870eec1ee87688377059c2bd8577059a15e40d6802d0376005e2ca83bd128e0dc4063877d002d06ee2d486ef037300340dac83909ca213a0d6c42708ba06941fd8cb1011d06a62d38ad2834b109c14e419f83ea1f0a0cec45d172d066e42887ed16821eda0cccbad052e0fa20cac32907c5064622e83b2831f0e3c1778adc831b24c445d8199032905e622e84270081059e2bb839e82b303641204145975214e4216413f835235da097c4050b52172c269852b03d604bc2048484827722a4434413790560d5c400404588ce01141da412d899e01b2090c9e70529047e0a483e10869044e22882fc82070bec34584bd09ba0c02069c05f067a16fa067c21b099e03ea044ca9715121d544f4406791d20eca026c40d13d9012609f81b30aca357c4898345025204841f1403d8ade0262016c3c300920c9401640398512285a016c2cd07da012401c802d009a07e41e181e7004a00f403382a501a615bc10e80cf0206147c555853301e6028414485510111040e1e181f9009200f40698a71058a047c52e40cf827e077a033c1b311822e342628aab088611a45b2403d8072026401c81650436033c1f68039079a059402483c3004a0b3410d81c7005a01340568067055a00f409d82a4807b133c07d85a701e600f438987110ada242427b80af11660a0201ec0f30b4e28c44d282fd05f21a4c328803d13021c1c36b84f91212169c4d286bb0d961cc4188830f091604dc01483208093012401c827b0b5a086c2708bb88197138410d40498072086c13d804909aa0592024c039004601240a78039043a0f0c14982a5080e07e40a9821b04f6071c02680ad055a294431a870907fe048c35f80ca81a700e404c40cb86f6032a024c0490072087410d827b01a6100426a839f02ca15f41ff840d00720264076c45d00820fec06f8c81013d034e01c821d07da013402482cd043609ec26a8165015629aa041c3dd12d2020a055c44b07ba020e0d7847480930b341f6803900ce071c02683c3054a020c024845508a60bf401c821d054a044c1e18039038e08741f682a503f2019c02682cd055a020c024805108a6115413d821b070205ac0118a070e0e1b7417c854f0cae067a044c0df0255012613d821b054a0e0410e821f011202ac20d81f104f60a9410e821f009228c411685ca81570224243892b0d761ae4292890911d626045188268811313dc20e89f881070a9410e8083049a13dc07681c281070a9405682ad01061154229865481070a9410e821f04f602b4156808300931c5c35f8048810728c42e585250ca9012613d821b054a0e041cf80490afa048a024c483007b105c0ce403b95562cfc003403980ce07bc3ef8049078600e414482c506121d0c01e403980ce07bc04181f9031200ec0248039048a01341e181e701120b5450b81df04e1022620981f9078606cc0d24083807209140fc804d0786079c1e3803c80770f0c0fc8039048a019c0f781e7037200ec3f7404980ce07bc0cd401792d2005a01cc0390afa362a01cc03d07fe07e403381ef005a01341e181e7036600e462a87e9078200ec10f87f3082e16d438486bf0fbe01241698a17025a122c1bb855f1556066a024c1f900ce07bc0c487f5078606cc005802d04ea0b144a4851f0826157c26c836516f900ee041894a8073019c0f783c300722dd43f9403987fe019c0f7803b0fd20f040fc81890fea0f0c0d9800b005a168420b85b50dfe1c2447586bf010e104c0fc806703de06243fa85ad005a01341e184e509b2102c3f6803905a20af44a38048810f172c4d084828093112c22780d2807306cc01c8b2904ea05c4555403b87fe019c0f781f903121fd4016804d0786111c305814904ea056410f87f3007216f42da840103ee02aa01cc6ff11d63614471402d8072102c0c883c303f2013401d80d50072)) (q (ReplayFast.packedGroup 6 0x23ac377890914a2101c27d808682db1bbc48486ed116a23ac2728167808a0d8c0058bdf000a16c420887fb03e207ac50182fd08ae082a0b0c00309ca211a098c6570d5607ac4bf813107a5056600584d281d70114075415781321cd415a414d808a16ba037c00300dd05161ef8be2826b182c09a413d808a0934210807f038904de122803c826b05242c283e882671bbc0228624825f11741da412188ba28d2089c0030495039612b812080bb000c022882d03aa21ea022c003043d00f6162800702860b5a006c4ef0435000e2bb800d007a258c04c800d01f600f415a84d102ca0114001400d8aee0034001805b00ba01160f2804480bb00f41be40178b52005a025c3bd08ee12cc44f80a3043211c455f403d807a012c08980f9066a039402e4113809600f40018173031a0b32025c03d000606cc150804b021603e2072c00301f21cac19a403d8af615dc01e40d59766033a025c325000500f601e8bb3027901260a1828f05b500f62bc800319fe04bc01e800302ce06cc0b9860101ca0354025856f0a5a0cec28f8aab009205c413a81bb178620641c785d109ca2be2072c0030366042c0b981cd026606ec01680e510d21ed411787ea81cb2d842d4802d071e1394089403d8006059c09781c701ca035401e40e5800605cc04081670b4e06cc08582a5039207340b780e502671df40338551060e0ec43b48460825f000c0b381b30c021df44a380070286016c001825902430b1416c41138c122bc2085c217121a1b6a074caeb013103961c789be80bb000c50a85ed052217741b980e5162a150402e81a70b1205340ed40e582e6000a070ca6710b103765548483090a0d54014865481971654377892514ce214a04bc7af040e1f92039c59d0f81018e66483da80bf214c1e28842808b2894001c577000500d6228810b0909005e1c785fc800700d400b8003099200d602280350af22282022c003029e16ac001814f00be15ec1c7804480bf000c2bc884f102605dc46240458402199a01ac00300e600d400185eb00be0ef4022405f8006053c03985ab004615ec0c48283005a15e40e4838f01f60a540318165066a07f4370869b0cd61a8436b805f031e11e40f88277039d018e039800300c60262039cbb3000611ec031c5eb028a018a038c44d022500d60398098800715dc0018035054a15e40e4809708060e3c040844f01f60a5406580710af6071c351855902dd032e1c7844f02ad01c62bc8003054a072407d80cb08060e3c040844f052a01c40e386a30a9a05ba038c003054a15e40e4838f0102113c03840cb871e020422785a7059a0ccc06e4097806a033c2bc80350392000c2b5803502ce000c2bc816d012e15ec0658099018211bc2a8833d01c1032e0e381c90ad2020407d8333005a032c05f8713055e0d8425a40cb85060ccc0e4856901f6020415282950896114c22a80cb015a0d8425a86c3116a0c62065c1c90aaa0ec43238093116a364a04bc03502ce000c2bc81c901020a5404b83170af6071c065864901d2039404c40e9838e0a542aa855102c20262065c0fb039224942a68cfb02dd025e065803501f6059c001857903920204152857b012e2ccc38880bf013209d409a40e189fa0582038c5a714aa01c2065c03502ce000c2bc80810896038418b857b0195038601a8003089603ec2bc81c9054a059c2bd80970197030404c40978102169c19986250dc219fc38886a11476091a038c1d3017d00d60dd812100e205642d480350016059c2a380030af2025c434884f08060f044e0838f01961c4c38887170d4a1a7435f839b07de120c18f831305e5025e0388579006a05642d481c3071e002c04b83c113822954065c403071e16a42e585cf08b214ac1588155090a193c35e86bb0d4a1a741ce80e915d9025e03880030af200d40ac85a903860e3c005813314aa000c04b813680e305642d480350016059c2a380030af21bbc37686f711de1a7447586bf00e2209c415882d01c205f41e0845b090605a41aa407182b216a40058003006a1bb447585cb0dde1a74477857908b201c4434884f08060f041c7852b01960e72038c159006a002c2d486ed11d6172c377869d02ce151c269852b0d2e04bc0be80710dee1afc37788ef08060f0422d838280e304bc2d4800b00061bb447584d30b9e09d437788ef0af2205c59388a100e21fa2097c6ed11d6000c00586f70d7e15e442688a1025e20e20acc159176505e64cb886a82b304840c28159034a00d40c2815902f2169c0d6800b0dda23ac05f85cb059e206413a852b05fa068427e87b4835b32240f9880282f305640c28179034b27042bd820082f300d40c28159034a1bb447580350016059c00185790b4e02fc13a857b02f20b1c2a841a5834a13944a187fa834b1bb447585a706ae1cf20d0c6f70d7e0d4c4e24135818213f40b08550826706844344097939e139c3d9890d0f9d00d65d9818508aa114c225800b02ce000c2bc8035104e20b41e0857b04021f842ca86ef0dda22d409989250552191404b413382f21fe201ac1850896002c0b380030af204cc427857b0402270437688eb006a289c40c82790182200a01ac84f13821bdc32587eb08aa114c22585c9000204d401a8818826b270437688b500160c644014133830a112c0b380030af204cc2bd813502f208044e086ed11d6) (ReplayFast.packedGroup 6 0x1bdc35f86ed11d61bbc484841702d205f4067815b82b61f82067c6ef1212105c37688eb0dee1afc0be81690e3e033c61140e38fca04e40598826815f00a405782c101c610f20a2c70f022b045439840e38782165437a86ed0d9e23ac071812f03ba265c22a80d281bb037405e8c69177e0c9c18182f505c9038e37b86bf0dda23ac37a86cf0dde24241e082ad082e05a4386817d048a02f404687ed01a70ae4398868d09b20c02046c6ef1212105c1e086ed11d61bdc35f817d02d202343c080cf806609fa05ec28515d60512057c81700521f7c409819517a610cc4e081690dde07a4484845305f213dc05781ea80671bbc376890911d613dc019408d89ee2014019c0af01c607aa014c57d0037009c00d826f02ed006e019802702ee071c08980290036059c04082950506008c517890907aa02f200dc027005202640bb801b022500a60bb802701f6182c2a58029013100ce01380ce80370f5404680d300360cf401980070efa08d2014c113011a0b141ea8bdf005206241da8769048506260d9896912c20e2461a403b80760a1406e830318d105de1cf80270056053c1528167080e071c1928117863a27fa015c0270056059c05fc31d052a071c01183f5145d01761318b6b0506147c498402b804e03ec2a58027022603ec0158165054a02040118099038e059c5ef82cd0506086c02e8407089e29445e687050cd61aec38882af0cc206240de84b5062a03ba02ec21b022e1c1437f82af13ba23ac0c4817700ba059c126841d13fd017605f805d03d505de17584b4817f02fc5b582750a3e0ea467581eb011e0cb4652411782ce0e4c67684f703d6038c389863d02ed038e2a481a316d6017622982f88057020415281c702ce0e4c25d858b099e008c1e680f300561c1438386ff055e1b5c47588d903ba038a015c16719da13dc01581f10d1a017438987110d9a1b5446c873106b20c0202ec1dd00ba265a06ecc2509262b3a022c04501b903d60228116809b01140264079808a01e2043c045010d000e00180f483e701141b141ef800610fa0f6c00307ed011e0018046837f000c0df41e9808a0fca0b4c04502d102f602280bc83cb011431641e1808a280a0efc0450c21077602289a483b7011416741d580062ba20e9c003155d056e022815a83a3000c2ea41cb80060eba0e2c0030535070e001893e8383011425f4101800604020dcc045039506b60228c2e834f000c1ae41a5808a08e20d0c003154906560018c66831f01146374189808a1b42086c0450219061e0228aec830b011448c417d808a2aa20bbc0450ad905ce00184a282e3000c128416d8006202a0b3c0030439057e001883482b3000c3f9413f80061ef209cc00310ad04c60018888825f000c441411f800621c2087c003112103c6001884681cf000c22440b1800621ea04fc04509f101a600187d880bb115417e4059889e05c2014c60b005100ee1ea8493007500a6092811f177d009e5d9800980060114014814f001221ec0138869080e18b4382891d00ba1652013c0090052009c1af8876804f00c440c400982c2031c02c839f00520024382891d0b2a0ef415b877d004d01661cf802909ca00c44084009808a053c002800914a20dac40b402986be00a201dc969076500a60dd8003008a00a401d805910f6301404f886900d220fa04fc003008a21ec602883f0ebe0ef41e881210f69016602c839e80d30f2c3af40598006031c01d80290db2058402c8251165601a404f83bd056e2c7c51a83090aa214cc09f406982be01a4555818b027e001a03dc82b100209e4078405982261b64595807b0226027c1de845d00b1027e2ca891d09ca05ca03dc423053a099a034c0df015211cc14c8c45025501665ad8423013d00ee001804500521b6400580c700b221ec43b8bdf100600ec434883f000a0f2c5268595049a1bbc376890911d62604518841b00d1016606380290db205841cf8059027601ec2ca83bd021e0ada03dc04517be002c37786ed121223ac67684f70e7a28c4034c1f106fd01661cf803b8226108c5ef860b08ba02341ea8b5b025e28d4253876907120652014c003008a1b64063802910f621f401d882d00b221a42038c2f00bb0f2c41f40598006011443d8c05105a044c1ea883f000a0174526890907a202f43da890d100500ee00180c7005221dc43e887b0db2002c0d9803b10d2113c41f83cb02e2165201dc00317be200c43d8113000a0f5441f803b0b2a0f443da88c1146a04a4073403b8006011443d800b0dde1bb448488eb116a0d8c2d88a0308222ec422b8186805301ec06386d902c205b42ca84e5007600a402283bd107a209415b8407121a27ac47087fa805311fc01d816d0b2a13940b080c702d61b640898393104a0014022800b11561bfc475845904921c14330870b0c4605643288657026225fc01481390162070201dc16d0b2a058406386d9022600ec1de82b7045628d458f836f060e01641f3403b8b2a13941cf8045077a044c0d9860b000a023403486ff0b66204412282c505b2050c01d4069808a2f7c3fd88eb11aa22d450181670e0a24243308ab304ea230440887ad14f6126c30581b311b2147c5378b3f177e01a20b3c8b511d6059a0b6c1610db21bbc0b68909000a24f44ed4173904a185c3fd416d82c21b640b680c682e3011437b86bf0dda))) (q (q (ReplayFast.packedGroup 6 0x1845c480790cca005c03cc00300f204bc00d857d10a2328c3a24079810e0104001800100f2029c01483710b2a1bbc5c08a3c815f16443fd40a7803606642be8a3d071e1d141e28825088a1fea046c8270c2e1ff2043cb890082000c00080870512029c050808d06e2006c0bd85950dde2e0405e40a188d2050c30583dd01422a9c255812b071203f40f740a788d2050c30583d5086a12ac08c8ab8810f021c046c079025d021e02080030002006c014808d06e2165437788ef010e1edc4638850810f0dc400d80870b2a1bbc4778c7701b20e62046c60b0292058c0d5893919e5021e160806b06e21a2203fcbd310261ea420683c9037d000e00d80030002017402d406b8c1603145df812480bb11744a3805d04b601ac06f846080d701ac290405d8afa251c22e877d000e037c14e83cf0852041c17085111b2100961ee8120800701740b38003063a0a5404081c7000211fc22e8023079a28bc03d87070cfe1c4436b80eb16d6009404f400380ba059402080010036000c15d407b92121b544d3809f0802140a02ec05d00c3221426c884880bb2e2402e802900021174030812f105e214412488410a7a247430b8805172e066a030c06100f3136407840618002117402e8029147a018426c8595104a0dc41248b97066203d4388406188ba11fc37786f50dda247403089090d9e23ac5cb81a506e20f940d68597083e04544cb4073811e0f3a030c6f90c461bb447586f50d9e06a4030824901d60bb420a40618dda23ac0d486ef1212069437a86cf028a308a02ec0410002006c00186650082000400d8017000703140018bbf0852144405b4041982a0262012c35b0829005e26d84d90f91000e0d980c50c162efc0648511028e07dc07240018002002c0b381c7054a000c20381170002002c0408003059a071c0b3802903da07242b5809915d6049c5a4816e8007000416680f9003618c402b800b054a071c0b380030afa072420b80a700f20ad2001c2cd01f218c40548473076a24a42be81cc800301040008167038e02041528003080e113c00b8295063a05c44f581cb0dfe251c28f88eb00ba18da00bc001005207240018167004a0132001c0010102071c0b3804100060a542c88283015e0262001c0010052010400180730131000e04680988003000c00087e9023e20ac00b8029109a103445081ac802f000408f87e9000621cc02080291142165448e807b015e205a000c003000200a400b80d3021d005e227801702b2057c09c89c10782018420186ef0dda1bdc0b4807f0d3a23ac35f818702fa03443278154802f101c4508595010e06b42fd86ee8003000c01488a10182010401488a10b2a1bb447580010006005c5e98171128e02bc0e984c7144e147c4564017808200a445085950dde000400180170dda23ac4508171128e02bc26388ad0166147c0bf8af6816700cc05987f8815f02bc3184001800600a445080010183043c0e180cf0fe9000602080030052038c0ac8bd31142165437688eb02be076c09c86f70c9622d43be85510182074c0b6818500020c62071c8a10b2a1bbc00b86f70d7e1bb447586ef121222844a3877d0aa2001c060810901be0fec200817d01c6056c3f240e3835a00cc3fc4017921231740c740038082000c3f48873002e205c0148215109a0e3c08f840d0dde1bb448488eb116a1db40f986291456038c22588010c622bac05483b081c707841d482f908ae2daa00bc003008200a440b801700e502be06f8374802f023440b40038006043c057802902720f0400b40af8006010401480af00e62f4a057cbd3011b1df42a880ae80070ab401480031142021e2ca86ef010e01665c088588007010402c800300e7251c12d84f2800700a4156804110461f7c2198813032a16542dc86f7010e13ec03986bf000618c405489290761021e203891d089e05a40f4822080b3010401488a10b2a1bbc37b89090d7e016442c81c3134e208c27d877d0e8a000c05740599142165437b86bf0dda23ac0d98059011a0b0420b85b909f61df4043844b015f251c162800701be0f3c1fd873f067e039a046c5950fbe042c039c0330fed010601480af00e6059c0e38081054a072404c8417011a0a5418e89eb00460f34383878d01e6283436b82750896027c18d823b02e60102046c1c9054a059c15a8165004a0f3445987050dfe1b3447581dd132e11540814073805201cc046810f10e6034e0e187f50302033e0d68836811b02bc046886b09b61f3a046c029015e01cc05e808d0782033a039c0af00e6221426d87da80e710f40578073011b04bc26d806880e700a405780bd078216540698073055a02343778909082e323c38640d980fa136c3d140d38f8a136c40d40bd94822142057c029015e059c0e38081054a072420b80bd052a12dc01183cd02de1e3413a8bad066502f60e482a502ce059404c8025079a22cc07987070dfe1b5c475809f03ba265c18d844b08aa0bf41e780410d2603640d0803f065a0c82057c029015e2164087887303861fd40c089c1035a208c37786ed106e24242f388b503a21c3412286290cea02f44068111039d02be01480af01a621ac3f4884d023e20ac4508595035a1bd4376891d083e108436788eb0b2e04540bc40d3805202bc45085950dea1bb436788eb01c6033c097815f03ba076c06940cf8b2a) (ReplayFast.packedGroup 6 0x249401b803f003e1efc070880c803f000423e83710b2a1bbc48486f70c961bb44758925001e11fc00582ad02d613ac3d688390c1229ec01e81b90ca6007c0a680b88097012c01f8beb0002000c007803b08fa0f740d78d1b05822d1c37f88eb01060de428f8d03120a1e22025c00f07ba0484001403f800200dc01f404980be1d1201fc807007e000c004857d00be1d14429403f80021fbc0018009001e210c01287b90afa0f44065403780062f7c024403597be1252014c0010051003e000800f005304c427580f0801f003c127804b005a00a40018009029e00d43d98017007d00d6000804b005a00a4001800f056e16543778009029e002c2be80350a4500ce52889a7081a2132014c003009600b4004800f049e0ab40208029006600d60168036805300040a7802d001201042ca86ef121207cc37b86bf0dda22d4056800b10da201c421840714a21c3401a80288097000c2eb800e806f00dc0a7400f801e0126000847c801f000c007802d0e6a2434215400f8002003c566404580022b32019c4eb1079003e001800900020edc00780410b29003e0018bdf0016003c275883d00661fea01fc57d1099003e0018bdf0002002c007886c802f0e3c00b403d837206940f8403b8afa009a01bc5950dde242452d4029880e03bc22680710caa0ce40f8400f8066201a001ca770003000401680030976003c01481c7052a142c15f81ff15560ad4036816f17da0a6404c40298002003c100401b999214a40e3401383fe0ad4486816e801f003c0008003005a2f7c1ed81c7040605bc04c808b15be14c463a809a801f0004001802d17be001e01b8ce100c5000e000802d0006011c00382010131001e0018001005a079c2fb82910281000e07c8001005a000c00d8167038e02040038295063a07fc030819d02dd001e0e38001005a079c305813502de080c15a81b30092003c062801300420dc40e489e1074a01f44b48007007e01ac1c38107171d003e0e3800103ce00b409a816f0406003c15a401b971200040f38003040200b409a82070f6e13643d640138d5a12ba007c113007610aa001c0f9000200b400181c70026003c0b7820303fe0ad414a8029003615f4160804b00f1006e007801a8053000401681c702de080c15a81ff052a00a4215400f800602040e3816701f20004016800f01d2021a007c2a50102059c07c81e7001e072420b8023079a26143c640138006071c000802d03ce044c07d801302de080c0ff8295043610ac0968bba8027079c0518a9713d20dbc00783e700aa04a40f1851902d604b410d400f952e079c2a880e9057e0ad445e809880072e2401e80010402004c00182ad01f2151c10387bf0f6604fc3db844f080e15f423b80971702136435d8711001e121201ec001005a0804001801300c6006c014c28501b9006e215800080270004016820115d63052007c10d0089000e0c881130006000410387b5099a1eda001c001040200b40f3808880030004001800b04de003c00180010016059c009814f054a101c08b89470bee00f2007c003001600040378334800700040a780130006003c1378167063a17c4152400f8002003c2fa8467143e000400785f502ba3052007c001029e006c007811f0afa04e41c781331381003e0018001029e00a40298827001e1d12029c0010026053c12487610be22132020c57d114100f62638337139224da001c3250003006c000800300160b3407c8167038e18c401e831d008215f40e4809d081a05bc03e88d68083017404c403d8002000c07c82cd0c6211a4005842f02860a3c4b580a70131005e20681748007006c00b8001007a15f4020809d00b6014c11a80750aae000c199806902cd000e00d8001002e000c01e857d00820274029805b046a01d42ab837100aa165437786ed123a23ac02c899100fd016602c810e80ff2bdc0e98b81011901d614c872e80a7016c00d8001002e00f42be8041013a01fc029833302ce071c034c081052a05bc27181c880a7006c0008017000600f42be8041013a11a402d83710b2a1bbc376891d12122494475807f00d2147c03a830700a60eec3b4823f03aa09142de87e5011a216203ac0a501b601d403b809101fe07145a7812a80ff0a6445d406999d6036c052807501220414021405b8036000400b8003007a15f4020809d00fe0262027c8230b2a1bb447588b5009e147c0e081d715ed013e4988897039e1fda020c01b128e2aac00381b7180e33ac3be819300b60104288804f048501062af82df045100f600d8017128e000c000860b0afa010402a814308d2027401e81c902de0dc40b381c7081a01f404c8399058a05ec352896b0e0a029c0118233026e16da01ec0010006005c00d804108d2050c02a857d0c16251c04f82c502f602844b5832b014e08cc01e824504ae2efc1c4834300d214441a7406986e202cc07884f100d102ce1d3870c814f02a4252409f803615f45e983f90b2a1a1c409409d80aa020a020c60b128e2aac0038631036e301c67584c30ea606ac3be8c630712005428881010e7608cc1ee809d01ed005e001801702ce071c0408041010f0a5418e806182ca059c01183cd145e1c1c37f86d711d6027c4cb83eb0da50106000801702ca071c0208003003600a40e4806102de0dc403cc07d00d7059c353839880c3086c0358196802f)) (q (ReplayFast.packedGroup 5 0x140088047029e00ac2c0801f0011002e000857f018e00b401481bb00021604015800b13ce2ecc01781b5003e103434483bd078a1fec002801d13f900a60168029004a2eca014c02b005e000c450801f0051009e0138594805f0004113836d176500ae000857f073e031c01680010022094c11283c700561604160800b001a04ec017838f03ca06ec26586fe805f00040088253036600e45d98aab000233ac4a680850a1100b60b080b0805700040d98253120e0a2c2fb8c5a805316543778909001a0792013c6ef1212079200fc19f13cd00762258a348037000447986c112620a9c2214017800e2eca009c00107ba052446083c7002604a415582650712189c4ce401380020b8c1e3401195460002007c52f01ae27ca004c8a1001100365e784e5198500262ca86ef121200ca003c57f0001000e2c08001800e000c00081c7052a002401682bf002500260008167000e02fa000c0450052002400780070402009c001800100220034275847d109220e40a9814f002e10343d681ad01060102006c011001a006c00740118012001c100800110a600444458049029d006e27580ae8023003400780010b22201a006c0030002006c006800909da000c2eb8010803711f43108930801b0024006800f0002214c206805f03590046003820110261f14001800b000e24344cd804e801b0004006847c801f001c000883109d62092006c14f000600040c64009800e080401d400380060022003c007001e003401680110036055a008c00d005a001c074400d801a003c149800d029e0004003827b038e059c15682a50186294438287090d4a1afc00e81c90246086c203838f132604f41c089e5005e122c2288010803b15f40bb400d800e071c0b380010102003401582cd01f200dc5ef8035056a05bc00f857d039201f406180510df6091400e837117290076142816f02ce117410d837100f62f8c00e864901be02d404981d8806f00ac07c82cd0002001c04c873512c500ae00380370002059c061802b009a0722015c57d005500de006800f000e000400f827b043600dc27782b4806f117439a803700ae052c6588072806f186c183808f08c100ae000839e803f001c04c400d800e007c15a80070002003413d401f801e001c1528167003e072420b8081038e2f7c141813d0056026401b816f00fa235c12281cd00ce0c2408e4037800e059c0008081082e09ec15680ad04360e041df80c311662844384845508a61afc1eb402b8002014200fc57d0055003e00380098002060c13d40078006001c149800e800f00a4004802d000e2f7c0014009807e22e40018009009615f41b885950dde) (q (ReplayFast.packedGroup 4 0x3ec00280170046086c0128011001e006a012c009001a07241528033126a116a011c009034d0016004800d000a008c01280bb029e0ccc1668283003e00440b7847f01020264076840103ca1c1437f89dd11d602540ef40258012086c0a7800501f6006e1cb8009002200bc45d801b0152062c19e4023803e0094008401f801a002407d800303920a9420b802303ca1c14157801909690016004800501f6086c1cb8011003e008422e860b003a06cc00080350aca158c0838aab028619ea00fc45d0c16002c0a483dd154e12ac1c48107005606c462a4005801a00240018019054a053c04080fb039200145b740178012086c07d801117be0e5a008c00701a900360b38009800e00b400380c7000e0e7c003801700120044006814f06d600c402380bb02760adc2038026801b00240018371003e00344f381b5007210341068026801b007c004801700060dc400889e700720834013840101da003200fc009002e000c1b8801105821cd400f840d004e00e40048c2b03f61cf200fc0170022007c1208043011e00dc5558c75180d00e600487b509ca1eb2004c00700122502000c11b000100de53e8000806b0544000402f8d820002015c265000100a635b8000803f094c000401d84460002005c225000100260038011001600c401680010016) (ReplayFast.packedGroup 3 0x1c1af8001001209ea000c007001a00240008003039200142068023134e1c14352801915a10006004801f04de00340048001001e0204001801106e2007c14a8283039200142068023015627f2000c00d001203ec005800303920014206801f00322b44011821b0d4a1c142db8245072e182c008801d03660f1c0148021028600045558562801700240068023001e000c0e48005081a0e3c1de83710016005c305832502920064009807707421a9438285b7048a315416b83c70356005468c81628027052400580cd00ca00540b188c1050e004a00bc0090006048a007c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472475 : (runProg 6 (evenMask 217) (s2472475,get4 s2472475 0) p2472475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h17 h21 h52 h53 h58 h64 h100 h107 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472475 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1388,Z2329,Z3305⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z4155,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R (R Z1558 u23 23) u29 29),Z2436,Z3616⟩,⟨(R u70 Z673 70),(R (R (R Z1768 u3 3) u33 33) u43 43),(R u53 Z2758 53),Z3874⟩,⟨(R Z1003 u116 116),Z2028,(R u122 (R u121 Z2982 121) 122),Z3994⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4088 u29 29),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1411,Z2348,Z3337⟩,⟨(R u107 Z507 107),Z1578,Z2477,Z3707⟩,⟨(R u71 Z726 71),(R (R Z1874 u5 5) u33 33),(R u53 Z2807 53),Z3904⟩,⟨(R (R Z1186 u22 22) u23 23),(R Z2142 u58 58),(R u57 Z3106 57),Z4014⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4107 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2377,Z3415⟩,⟨Z569,Z1619,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3763⟩,⟨Z772,(R u70 Z1941 70),(R Z2855 u117 117),Z3942⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2235,(R u122 Z3201 122),Z4032⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4136,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1516,Z2411,Z3566⟩,⟨Z625,(R u65 Z1673 65),(R u52 Z2659 52),Z3833⟩,⟨Z942,(R u7 Z1978 7),Z2909,Z3978⟩,⟨(R (R Z1372 u89 89) u123 123),Z2262,(R Z3261 u125 125),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,Z2333,Z3309⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,Z1563,(R Z2460 u64 64),Z3633⟩,⟨Z686,(R u107 Z1789 107),Z2767,Z3878⟩,⟨(R u70 Z1100 70),Z2051,(R u57 Z3003 57),Z4000⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4093,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1416,Z2359,Z3372⟩,⟨(R u107 Z519 107),Z1585,Z2483,Z3715⟩,⟨(R u71 Z732 71),(R (R Z1901 u69 69) u117 117),(R u53 Z2818 53),(R Z3912 u29 29)⟩,⟨Z1196,(R Z2165 u105 105),(R u57 Z3117 57),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4112 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1494,Z2381,Z3433⟩,⟨Z577,Z1624,(R (R Z2646 u113 113) u123 123),Z3782⟩,⟨Z784,(R u70 Z1949 70),(R u52 Z2860 52),Z3950⟩,⟨(R u122 Z1308 122),Z2239,Z3231,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4140,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1522,(R u107 Z2415 107),Z3572⟩,⟨(R u6 Z638 6),Z1704,(R u52 Z2663 52),Z3840⟩,⟨(R Z950 u81 81),(R u71 Z1994 71),(R u57 Z2921 57),Z3982⟩,⟨Z1376,Z2277,Z3292,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4078 u29 29) u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1402,Z2337,Z3314⟩,⟨⟨Z473,Z4167,Z473,Z473⟩,Z1567,Z2464,Z3661⟩,⟨(R u7 Z703 7),(R u52 Z1807 52),Z2792,Z3882⟩,⟨(R u71 Z1144 71),(R (R (R Z2086 u9 9) u33 33) u43 43),Z3052,Z4004⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4098,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1421,Z2363,Z3378⟩,⟨Z540,Z1593,Z2487,Z3737⟩,⟨Z751,(R u6 Z1918 6),Z2838,Z3922⟩,⟨Z1204,(R u107 Z2214 107),(R (R Z3179 u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4117,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1506 u22 22) u29 29),Z2386,Z3469⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1629,(R u52 Z2651 52),Z3795⟩,⟨Z882,Z1958,Z2887,Z3958⟩,⟨(R Z1345 u25 25),Z2243,Z3237,Z4041⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4145,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1532,(R u107 Z2420 107),Z3598⟩,⟨(R u6 Z648 6),(R (R Z1715 u2 2) u33 33),(R u52 Z2667 52),Z3860⟩,⟨Z980,(R u71 Z2003 71),(R u122 (R u121 Z2974 121) 122),Z3986⟩,⟨Z1380,Z2299,Z3296,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1407,Z2342,Z3328⟩,⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z1572,Z2473,Z3690⟩,⟨(R u71 Z717 71),Z1821,Z2797,Z3886⟩,⟨(R u71 Z1156 71),Z2130,(R u122 Z3091 122),Z4010⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4102 u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1475 u85 85) u89 89),Z2368,Z3385⟩,⟨Z553,(R Z1613 u64 64),(R (R Z2590 u113 113) u116 116),Z3758⟩,⟨Z761,(R u6 Z1925 6),Z2849,Z3932⟩,⟨Z1269,(R (R u107 Z2221 107) u123 123),(R (R Z3184 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4122,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1511,Z2398,Z3546⟩,⟨Z616,Z1637,(R u52 Z2655 52),Z3823⟩,⟨(R Z896 u81 81),(R u7 Z1971 7),Z2900,Z3968⟩,⟨Z1356,(R u107 Z2253 107),Z3257,Z4046⟩⟩,⟨⟨⟨Z433,Z4150,Z433,Z433⟩,Z1541,(R u107 Z2425 107),Z3611⟩,⟨(R u70 Z664 70),(R Z1742 u100 100),(R u53 (R Z2721 u49 49) 53),Z3864⟩,⟨(R Z999 u116 116),Z2016,(R u122 (R u121 Z2978 121) 122),Z3990⟩,⟨Z1384,(R Z2324 u105 105),Z3300,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1389,Z2330,Z3306⟩,⟨⟨Z448,Z4156,Z448,Z448⟩,(R (R Z1560 u23 23) u29 29),(R Z2456 u64 64),Z3619⟩,⟨(R u70 Z674 70),(R u107 Z1783 107),(R u53 Z2759 53),Z3875⟩,⟨(R u70 Z1095 70),Z2034,(R u122 Z2998 122),Z3997⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4089 u29 29),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1412,Z2356,Z3339⟩,⟨(R u107 Z510 107),Z1579,Z2479,Z3708⟩,⟨(R u71 Z727 71),Z1880,(R u53 Z2808 53),Z3906⟩,⟨Z1191,(R Z2143 u58 58),(R u57 (R u53 Z3110 53) 57),Z4015⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4109 u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2378,Z3425⟩,⟨Z574,Z1620,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3775⟩,⟨Z775,(R u70 Z1944 70),(R Z2856 u117 117),Z3944⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z2236,(R u122 Z3202 122),Z4033⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4137,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1517,Z2412,Z3568⟩,⟨(R Z627 u69 69),(R u65 Z1679 65),(R u52 Z2660 52),Z3835⟩,⟨(R Z945 u81 81),(R u71 Z1988 71),(R Z2910 u116 116),Z3979⟩,⟨(R Z1373 u123 123),Z2268,(R Z3262 u123 123),(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4075,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1393,Z2334,Z3310⟩,⟨⟨Z463,Z4164,Z463,Z463⟩,Z1564,(R Z2461 u64 64),Z3645⟩,⟨(R u7 Z694 7),(R Z1795 u100 100),Z2770,Z3879⟩,⟨(R u70 Z1102 70),(R Z2059 u100 100),(R u57 Z3010 57),Z4001⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4094,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1418,Z2360,Z3373⟩,⟨Z521,Z1586,Z2484,Z3725⟩,⟨Z735,(R (R Z1904 u69 69) u117 117),(R u53 Z2820 53),Z3914⟩,⟨Z1198,(R u107 Z2201 107),(R u57 (R u53 Z3122 53) 57),Z4019⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4114,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1497,Z2382,Z3437⟩,⟨Z578,Z1625,(R u52 Z2648 52),Z3786⟩,⟨Z786,(R u70 Z1950 70),Z2869,(R Z3952 u29 29)⟩,⟨(R Z1316 u89 89),Z2240,(R Z3232 u64 64),Z4037⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4141,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1523,Z2416,Z3574⟩,⟨(R u6 Z641 6),Z1705,(R u52 Z2664 52),Z3854⟩,⟨Z951,(R u71 Z1997 71),(R u57 Z2924 57),Z3983⟩,⟨Z1377,Z2278,Z3293,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4079 u29 29),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1403,Z2339,Z3316⟩,⟨Z474,Z1569,Z2465,Z3663⟩,⟨(R u7 Z704 7),(R u52 Z1811 52),Z2793,Z3883⟩,⟨(R u71 Z1146 71),Z2117,(R u52 Z3072 52),Z4007⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4099,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1425,Z2365,Z3380⟩,⟨Z550,(R Z1609 u64 64),Z2541,Z3750⟩,⟨Z755,(R u6 Z1920 6),Z2839,Z3924⟩,⟨Z1207,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3180 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4119,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1508,Z2390,Z3470⟩,⟨Z610,Z1634,(R u52 Z2652 52),Z3801⟩,⟨Z884,(R u7 Z1962 7),Z2888,Z3962⟩,⟨(R (R Z1346 u19 19) u25 25),(R Z2245 u43 43),Z3245,Z4042⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4146,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1533,(R u107 Z2421 107),Z3602⟩,⟨(R u6 Z650 6),(R (R Z1716 u2 2) u33 33),(R u52 Z2673 52),Z3861⟩,⟨Z983,(R u71 Z2004 71),(R u122 (R u121 Z2975 121) 122),(R Z3987 u29 29)⟩,⟨Z1381,Z2300,Z3297,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1408,Z2343,Z3331⟩,⟨Z503,Z1573,Z2474,Z3697⟩,⟨(R u71 Z720 71),Z1852,(R Z2803 u117 117),Z3898⟩,⟨(R Z1158 u85 85),(R Z2138 u58 58),(R u122 Z3094 122),Z4011⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4104 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2369,Z3386⟩,⟨Z559,Z1615,Z2594,Z3759⟩,⟨Z763,(R u70 Z1935 70),Z2850,Z3934⟩,⟨(R (R Z1290 u18 18) u25 25),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 Z3196 122),Z4029⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4132,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1512,(R Z2404 u43 43),Z3550⟩,⟨Z618,Z1638,(R u52 Z2656 52),Z3827⟩,⟨Z929,(R u7 Z1973 7),(R Z2906 u116 116),Z3972⟩,⟨Z1365,(R u107 Z2255 107),(R (R Z3258 u123 123) u125 125),Z4047⟩⟩,⟨⟨⟨Z434,Z4151,Z434,Z434⟩,Z1544,(R u107 Z2427 107),Z3613⟩,⟨(R u70 Z667 70),Z1744,Z2753,Z3866⟩,⟨(R Z1000 u116 116),Z2019,(R u122 (R u121 Z2979 121) 122),(R Z3991 u100 100)⟩,⟨Z1385,(R (R Z2325 u105 105) u125 125),Z3302,(R Z4065 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1390,Z2331,Z3307⟩,⟨⟨Z450,Z4157,Z450,Z450⟩,Z1561,(R Z2458 u64 64),Z3620⟩,⟨(R u70 Z676 70),Z1784,(R u53 Z2761 53),Z3876⟩,⟨(R u70 Z1097 70),Z2039,(R u57 Z3000 57),Z3998⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4090 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1413,Z2357,Z3341⟩,⟨(R u107 Z513 107),Z1581,Z2480,Z3710⟩,⟨(R u71 Z729 71),Z1883,Z2814,Z3908⟩,⟨Z1193,(R u122 Z2155 122),(R u57 Z3111 57),Z4016⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4110 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1481,Z2379,Z3427⟩,⟨Z575,Z1621,(R (R Z2643 u113 113) u116 116),Z3778⟩,⟨Z777,(R u70 Z1946 70),(R Z2858 u117 117),Z3946⟩,⟨(R (R Z1295 u18 18) u58 58),Z2237,(R Z3208 u125 125),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4138,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1518,(R u107 Z2413 107),Z3569⟩,⟨(R Z628 u69 69),(R (R Z1687 u105 105) u113 113),(R u52 Z2661 52),Z3837⟩,⟨(R Z947 u81 81),(R u71 Z1991 71),(R Z2911 u116 116),Z3980⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2275 u100 100),(R (R Z3263 u123 123) u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4076,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1394,Z2335,Z3311⟩,⟨⟨Z468,Z4165,Z468,Z468⟩,Z1565,Z2462,Z3651⟩,⟨(R u7 Z695 7),(R u52 Z1802 52),Z2790,Z3880⟩,⟨(R u70 Z1103 70),(R Z2060 u100 100),(R u57 Z3012 57),Z4002⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4095,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1419,Z2361,Z3375⟩,⟨Z527,Z1587,Z2485,Z3733⟩,⟨Z739,Z1905,Z2823,(R Z3916 u100 100)⟩,⟨Z1200,(R u107 Z2203 107),Z3158,(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4115,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1500,Z2384,Z3439⟩,⟨Z579,Z1626,(R u52 Z2649 52),Z3787⟩,⟨Z787,(R u70 Z1951 70),(R u52 Z2872 52),Z3954⟩,⟨Z1322,Z2241,(R Z3233 u64 64),Z4039⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4143,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1528,Z2418,Z3575⟩,⟨(R u6 Z644 6),Z1707,(R u52 Z2665 52),Z3858⟩,⟨Z978,(R u71 Z2000 71),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z3984⟩,⟨Z1378,Z2287,Z3294,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4081 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1404,Z2340,Z3318⟩,⟨Z480,Z1570,Z2470,Z3670⟩,⟨(R u7 Z706 7),(R u52 Z1813 52),Z2794,Z3884⟩,⟨(R u71 Z1153 71),Z2121,(R (R Z3075 u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4100,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1427,Z2366,Z3382⟩,⟨Z551,(R Z1610 u64 64),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3756⟩,⟨Z758,(R u6 Z1921 6),Z2840,Z3926⟩,⟨Z1210,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3181 u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4120,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1509,Z2392,Z3472⟩,⟨Z612,Z1635,(R u52 Z2653 52),Z3803⟩,⟨Z886,(R u7 Z1967 7),Z2889,Z3964⟩,⟨(R Z1347 u19 19),(R u107 Z2250 107),Z3246,Z4044⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4147,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1534,Z2422,Z3606⟩,⟨(R u6 Z653 6),Z1725,(R u53 Z2703 53),Z3862⟩,⟨Z988,Z2005,(R u122 (R u121 Z2976 121) 122),(R Z3988 u29 29)⟩,⟨Z1382,Z2306,Z3298,Z4062⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4086 u29 29),Z161,Z161⟩,Z1409,Z2345,Z3333⟩,⟨(R u107 Z504 107),Z1575,Z2475,Z3703⟩,⟨(R u71 Z721 71),(R u53 Z1860 53),(R Z2804 u117 117),Z3901⟩,⟨Z1163,(R Z2140 u58 58),Z3097,Z4012⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4105 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1477 u89 89) u125 125),Z2371,Z3388⟩,⟨Z563,Z1617,(R (R Z2620 u19 19) u49 49),Z3760⟩,⟨Z769,(R u70 Z1938 70),(R Z2853 u117 117),Z3936⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2223,(R u122 Z3197 122),Z4030⟩⟩,⟨⟨⟨Z315,Z4133,Z315,Z315⟩,Z1513,(R u107 Z2409 107),Z3563⟩,⟨Z619,Z1639,(R u52 Z2657 52),Z3829⟩,⟨Z931,(R u7 Z1974 7),(R Z2907 u116 116),Z3974⟩,⟨(R (R Z1370 u89 89) u123 123),(R u107 Z2256 107),(R (R Z3259 u123 123) u125 125),Z4048⟩⟩,⟨⟨⟨Z437,Z4152,Z437,Z437⟩,Z1553,Z2432,Z3614⟩,⟨(R u70 Z668 70),(R Z1745 u100 100),(R u53 Z2754 53),Z3868⟩,⟨(R Z1001 u116 116),Z2022,(R u122 (R u121 Z2980 121) 122),(R Z3992 u100 100)⟩,⟨Z1386,(R (R Z2327 u105 105) u125 125),Z3303,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1391,Z2332,Z3308⟩,⟨⟨Z451,Z4162,Z451,Z451⟩,Z1562,(R Z2459 u64 64),Z3632⟩,⟨(R u70 Z679 70),(R u107 Z1786 107),Z2764,Z3877⟩,⟨(R u70 Z1099 70),Z2045,(R u57 Z3001 57),Z3999⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4091,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1415,Z2358,Z3353⟩,⟨(R u107 Z516 107),Z1584,Z2482,Z3713⟩,⟨(R u71 Z730 71),Z1889,(R u53 Z2817 53),Z3910⟩,⟨Z1194,Z2156,(R u57 (R u53 Z3116 53) 57),Z4017⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R Z4111 u100 100),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1493,Z2380,Z3432⟩,⟨Z576,Z1622,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3780⟩,⟨Z781,(R u70 Z1947 70),Z2859,Z3948⟩,⟨Z1306,Z2238,Z3211,Z4035⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4139,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1519,(R u107 Z2414 107),Z3570⟩,⟨Z633,Z1693,(R u52 Z2662 52),Z3839⟩,⟨(R Z948 u81 81),(R u71 Z1993 71),(R u57 Z2919 57),Z3981⟩,⟨Z1375,Z2276,Z3291,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4077 u29 29),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1395,Z2336,Z3313⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,Z1566,Z2463,Z3656⟩,⟨(R u7 Z700 7),(R u52 Z1805 52),Z2791,Z3881⟩,⟨(R u71 Z1142 71),(R u57 Z2070 57),(R u57 Z3014 57),Z4003⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4096,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1420,Z2362,Z3376⟩,⟨Z528,Z1588,Z2486,Z3735⟩,⟨Z749,(R u6 Z1912 6),Z2837,Z3918⟩,⟨Z1202,(R u107 Z2205 107),Z3178,Z4021⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4116,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1502 u22 22) u29 29),Z2385,Z3443⟩,⟨Z580,Z1628,(R u52 Z2650 52),Z3789⟩,⟨Z789,Z1952,(R Z2883 u64 64),(R Z3956 u100 100)⟩,⟨(R (R Z1344 u19 19) u25 25),Z2242,(R Z3234 u64 64),Z4040⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4144,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1531,(R u107 Z2419 107),Z3579⟩,⟨(R u6 Z647 6),Z1710,(R u52 Z2666 52),Z3859⟩,⟨Z979,(R u71 Z2002 71),(R u122 (R u121 Z2973 121) 122),Z3985⟩,⟨Z1379,Z2297,Z3295,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4082 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1406,Z2341,Z3320⟩,⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1571,Z2472,Z3689⟩,⟨(R u71 Z714 71),(R u52 Z1815 52),Z2796,Z3885⟩,⟨(R u71 Z1155 71),Z2124,(R u122 Z3090 122),Z4009⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4101,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1457,Z2367,Z3384⟩,⟨Z552,(R Z1612 u64 64),(R u122 Z2585 122),Z3757⟩,⟨Z760,(R u6 Z1924 6),Z2841,Z3928⟩,⟨Z1213,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z3183 u58 58),Z4026⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4121,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1510,Z2396,Z3545⟩,⟨Z613,Z1636,(R u52 Z2654 52),Z3806⟩,⟨(R Z892 u81 81),(R u7 Z1968 7),Z2895,Z3966⟩,⟨Z1353,(R u107 Z2252 107),Z3247,Z4045⟩⟩,⟨⟨⟨Z421,Z4149,Z421,Z421⟩,Z1540,Z2424,Z3610⟩,⟨(R u70 Z661 70),(R Z1741 u100 100),(R u53 (R u21 Z2704 21) 53),Z3863⟩,⟨Z998,Z2011,(R u122 (R u121 Z2977 121) 122),Z3989⟩,⟨Z1383,(R (R Z2323 u105 105) u125 125),Z3299,(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4087 u29 29),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1410,Z2346,Z3335⟩,⟨Z506,Z1576,Z2476,Z3706⟩,⟨(R u71 Z723 71),(R u53 Z1866 53),Z2806,Z3902⟩,⟨(R (R Z1184 u22 22) u23 23),(R Z2141 u58 58),(R (R Z3103 u116 116) u123 123),Z4013⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4106 u100 100),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1478 u85 85) u125 125),Z2376,Z3390⟩,⟨Z568,Z1618,Z2639,Z3762⟩,⟨Z771,(R u70 Z1940 70),(R Z2854 u117 117),Z3938⟩,⟨(R (R Z1292 u25 25) u58 58),Z2234,Z3200,Z4031⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4134,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1514,Z2410,Z3564⟩,⟨Z622,(R u65 Z1670 65),(R u52 Z2658 52),Z3830⟩,⟨Z933,(R u7 Z1976 7),(R Z2908 u116 116),Z3976⟩,⟨(R (R Z1371 u89 89) u123 123),(R u107 Z2259 107),(R (R Z3260 u123 123) u125 125),(R Z4049 u29 29)⟩⟩,⟨⟨⟨Z440,Z4154,Z440,Z440⟩,(R (R Z1555 u23 23) u29 29),Z2435,Z3615⟩,⟨(R u70 Z670 70),Z1746,(R u53 Z2755 53),Z3873⟩,⟨(R Z1002 u116 116),Z2025,(R u122 (R u121 Z2981 121) 122),Z3993⟩,⟨Z1387,(R (R Z2328 u105 105) u125 125),Z3304,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472475 ok2472475)
