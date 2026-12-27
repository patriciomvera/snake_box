import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 141300197728441) (lf 1612349146718330918) (lf 3277119)) (node (lf 1253401) (lf 14027432133) (lf 69826572574767) (lf 3383707)) (node (lf 123705863954589) (lf 188022797156374) (lf 206716307046456) (lf 17046683665)) (node (lf 66524279119897) (lf 139103322218701) (lf 141304358904033) (lf 13423345736))) (node (node (lf 9887797121271134814212) (lf 13758963909) (lf 66527500754985) (lf 3195211)) (node (lf 7969714099905612644488) (lf 13893198023) (lf 140203773485263) (lf 17046683653)) (node (lf 57727112241161) (lf 1008925627771322520) (lf 9445854496202495295672) (lf 12482723880)) (node (lf 12617998490) (lf 8523604059) (lf 3162371) (lf 136352864600136))) (node (node (lf 1187857) (lf 44535120453701) (lf 1117024664621465800) (lf 3375457)) (node (lf 10537361557) (lf 123709085573321) (lf 141303419363561) (lf 16912449543)) (node (lf 1450033) (lf 120410684874907) (lf 141304224653501) (lf 14227767348)) (node (lf 1564735) (lf 53332690051153) (lf 3260685) (lf 138553095848026))) (node (node (lf 46732801155093) (lf 12175328513094859710530) (lf 139104396091627) (lf 3482023)) (node (lf 6375858207) (lf 119311307530437) (lf 16980582645) (lf 14227767313)) (node (lf 1396146674501730326) (lf 68725987057741) (lf 140204310388959) (lf 128655075131446)) (node (lf 140200551866551) (lf 9445746397716005191888) (lf 3277089) (lf 139653681234026)))) (node (node (node (lf 73735) (lf 9445602264933595545776) (lf 135805726957799) (lf 3178821)) (node (lf 10330428896601853558792) (lf 15906480325) (lf 132507192090855) (lf 10200743941)) (node (lf 123705863938201) (lf 188022797156374) (lf 141303956299961) (lf 100065759117336)) (node (lf 136901614297241) (lf 8265136760400524181660) (lf 141304224751841) (lf 15436611686))) (node (node (lf 13691486352) (lf 1630279) (lf 62129453998121) (lf 3424597)) (node (lf 7969822190145161560200) (lf 16040714439) (lf 8855513644349823500462) (lf 425991)) (node (lf 4094042157) (lf 1794139) (lf 1024059) (lf 14630469672)) (node (lf 33539064504349) (lf 140202833862875) (lf 3227907) (lf 123159530176596))) (node (node (lf 663569) (lf 12101532530700077006856) (lf 15973843179) (lf 3514795)) (node (lf 12684894365) (lf 8265082710607389065360) (lf 141303419314353) (lf 327697)) (node (lf 132504104607919) (lf 990912328639266970) (lf 1153060609204256956) (lf 15704342580)) (node (lf 11732696719070832476190) (lf 12986944728738600452128) (lf 3211535) (lf 131956428636256))) (node (node (lf 14228324501) (lf 119860593524939) (lf 139104127639757) (lf 3408249)) (node (lf 14966595743) (lf 117112149942421) (lf 16980549845) (lf 15033171985)) (node (lf 1107989974287310998) (lf 123709890978005) (lf 1153061708850118878) (lf 139650191573046)) (node (lf 140200551833759) (lf 9445746397715736690848) (lf 3522857) (lf 138555109113976)))) (node (node (node (lf 1122313) (lf 9445602263833815416992) (lf 130857454854342) (lf 3211591)) (node (lf 101715094462601) (lf 5436465223) (lf 140203907735783) (lf 12482723845)) (node (lf 8265006124671624773776) (lf 136903762026697) (lf 141303956185305) (lf 119856968712216)) (node (lf 136351858475160) (lf 1826911) (lf 141304224555201) (lf 16913006716))) (node (node (lf 9961593105864873607174) (lf 6912794691) (lf 15638257865) (lf 3408215)) (node (lf 120409073901723) (lf 53331750412361) (lf 1974385) (lf 13422362631)) (node (lf 7449485359) (lf 122610379350219) (lf 876635) (lf 16107044904)) (node (lf 106115557187741) (lf 140202699612367) (lf 3482023) (lf 136353669906516))) (node (node (lf 1712273) (lf 128107132035269) (lf 1941613) (lf 3506535)) (node (lf 14832607389) (lf 14698586323) (lf 8892402629997261095088) (lf 12214255633)) (node (lf 169328817668149) (lf 53332555817037) (lf 2089087) (lf 17046683700)) (node (lf 140200686117051) (lf 123710025212113) (lf 3326223) (lf 128658296356966))) (node (node (lf 2080579607) (lf 5436448837) (lf 16980484301) (lf 3506553)) (node (lf 12819095703) (lf 9003002018649834406084) (lf 16712130743) (lf 15704342545)) (node (lf 31339772813353) (lf 121510733455565) (lf 1148553160883421374) (lf 119859250413626)) (node (lf 9371810785588483047582) (lf 2007273) (lf 3473717) (lf 9371810785588483047582)))) (node (node (node (lf 13422952585) (lf 46734412128323) (lf 66528037642343) (lf 3424585)) (node (lf 119307817394325) (lf 14027448523) (lf 140203907735727) (lf 15435874309)) (node (lf 56628540153895) (lf 123709622395033) (lf 9445854497302812360888) (lf 138548666662936)) (node (lf 104466222637210) (lf 6510338127) (lf 141303419248833) (lf 123158724870216))) (node (node (lf 1433759) (lf 13826064583) (lf 16712081641) (lf 3539287)) (node (lf 2214830101) (lf 62128917192781) (lf 13577312605488242360368) (lf 15435874311)) (node (lf 12819243183) (lf 121510733373595) (lf 8389501021) (lf 12214255668)) (node (lf 105565801365660) (lf 1144037465621479582) (lf 3178761) (lf 126458467762266))) (node (node (lf 29138736029715) (lf 8560226109437932765320) (lf 68727060930637) (lf 3342703)) (node (lf 4228128799) (lf 186923151433748) (lf 2023669) (lf 1572881)) (node (lf 1499191) (lf 51133398294557) (lf 141304358953151) (lf 116560447045686)) (node (lf 140200686117039) (lf 123709890961617) (lf 3490073) (lf 139653412798566))) (node (node (lf 84022336846697872777953286) (lf 14027432139) (lf 69826572574827) (lf 3391869)) (node (lf 1318945) (lf 9003002017000365523092) (lf 2039929) (lf 16643981329)) (node (lf 66524279136297) (lf 139103053766813) (lf 141304359002305) (lf 131953878499386)) (node (lf 141300197744825) (lf 134156258181316) (lf 3408183) (lf 141300197744825))))) (node (node (node (node (lf 73733) (lf 141300197728417) (lf 1612345848116068390) (lf 3309887)) (node (lf 18143619768341) (lf 14832771277) (lf 69826438324327) (lf 3441023)) (node (lf 106113677910169) (lf 22952001558) (lf 206716307046456) (lf 17046839422)) (node (lf 66524279021593) (lf 139103322218653) (lf 141304358904001) (lf 14228652116))) (node (node (lf 1286289) (lf 14295834821) (lf 57731273269289) (lf 3178833)) (node (lf 7969822190145161576596) (lf 14966972619) (lf 140203773485231) (lf 1187847)) (node (lf 10920940896786378440712) (lf 1117015867454554264) (lf 1040509) (lf 1572904)) (node (lf 12752216218) (lf 6376087583) (lf 3187075) (lf 138551887888456))) (node (node (lf 139273) (lf 12101532530700077023300) (lf 1925227) (lf 3440993)) (node (lf 12684861595) (lf 132506252353743) (lf 141303419347177) (lf 17046683655)) (node (lf 62125695688745) (lf 999920078253867210) (lf 141304224522429) (lf 14630469684)) (node (lf 34638576148527) (lf 1585320401457348688) (lf 3293453) (lf 139652607492186))) (node (node (lf 46732801187861) (lf 120410416455883) (lf 132507057873101) (lf 3506545)) (node (lf 10805829787) (lf 119311307530389) (lf 2040053) (lf 14228267092)) (node (lf 11437260579666835849238) (lf 68725987057693) (lf 140204310388927) (lf 131953610063926)) (node (lf 140200551866543) (lf 8302034753247350751392) (lf 3227943) (lf 136355548954736)))) (node (node (node (lf 188423) (lf 9445602264933595545760) (lf 135805726941383) (lf 3195205)) (node (lf 10330428900450345598984) (lf 15906611405) (lf 140203907735787) (lf 327685)) (node (lf 123708011454621) (lf 123709622493385) (lf 136905775456473) (lf 102264782405656)) (node (lf 136902151184537) (lf 9298167940976811278492) (lf 141304224751809) (lf 15705047146))) (node (node (lf 253969) (lf 4899528771) (lf 66527500509225) (lf 3490133)) (node (lf 102815008792731) (lf 16040845519) (lf 9372026984762365821102) (lf 12214255623)) (node (lf 7315267629) (lf 6376104027) (lf 1040491) (lf 15033172008)) (node (lf 68723570860085) (lf 123710025195679) (lf 3350935) (lf 126458065109076))) (node (node (lf 1187977) (lf 114912455614661) (lf 130857723322570) (lf 3359079)) (node (lf 14832378013) (lf 8855378520966094717072) (lf 132506789224625) (lf 1187880)) (node (lf 105564995960976) (lf 999919527894007962) (lf 1153060609204125884) (lf 16107044916)) (node (lf 106115691405495) (lf 1585320401457250336) (lf 3244303) (lf 136354475212896))) (node (node (lf 14228357269) (lf 128656686547147) (lf 16980517101) (lf 3424633)) (node (lf 10671579287) (lf 134705007239381) (lf 2007253) (lf 15033573472)) (node (lf 135252279746710) (lf 123709890977997) (lf 1153061708850118846) (lf 12886425658)) (node (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3309873) (lf 139654620758136)))) (node (node (node (lf 40134926082057) (lf 4765294659) (lf 135255501365446) (lf 3227975)) (node (lf 119309428007063) (lf 6376005711) (lf 132507192058063) (lf 1572869)) (node (lf 8265006124671624741008) (lf 119311307448473) (lf 141303956185273) (lf 123155503644696)) (node (lf 136352328261784) (lf 6510338139) (lf 141303956250849) (lf 17047224446))) (node (node (lf 1302673) (lf 6912860231) (lf 136905372803303) (lf 3424599)) (node (lf 102265185861787) (lf 62127843434569) (lf 62129856716849) (lf 14227767303)) (node (lf 4228243495) (lf 122610379350171) (lf 876603) (lf 16643981352)) (node (lf 139101174472891) (lf 140202699612319) (lf 3514795) (lf 138552693194836))) (node (node (lf 1543675923) (lf 128107668971721) (lf 68727060930667) (lf 3539303)) (node (lf 8117414157133615939732) (lf 14631469267) (lf 9445818464107209818288) (lf 12215001142)) (node (lf 1387141674337476628) (lf 68725987057755) (lf 1720444884026638398) (lf 102266795671606)) (node (lf 106115691372719) (lf 141302345490653) (lf 3277079) (lf 131956831289446))) (node (node (lf 3691192343) (lf 6241787981) (lf 1135039063399416012) (lf 3187075)) (node (lf 14966579351) (lf 8117540287063797563540) (lf 17114783975) (lf 15704662122)) (node (lf 31339772813337) (lf 139103053766869) (lf 141304359002361) (lf 123157785346106)) (node (lf 9371806279240076607646) (lf 1908933) (lf 3506485) (lf 9371806279240076607646)))) (node (node (node (lf 237585) (lf 46734412161093) (lf 62129454243913) (lf 3457353)) (node (lf 101715094446217) (lf 14027448519) (lf 140203773485287) (lf 15704342533)) (node (lf 56628540203047) (lf 136904298930329) (lf 9445854497302812229816) (lf 139648178307096)) (node (lf 12752224443) (lf 8523620447) (lf 9482770506746634698944) (lf 126457259802696))) (node (node (lf 1695903) (lf 15436677319) (lf 16175145161) (lf 3391835)) (node (lf 4093911069) (lf 62128917192777) (lf 13577312604388730732592) (lf 15704342535)) (node (lf 16040468655) (lf 122610245066955) (lf 68726792364093) (lf 12482723892)) (node (lf 138551351550138) (lf 1144037465621381278) (lf 3178765) (lf 128657491050586))) (node (node (lf 46730922074131) (lf 8560262138234951729288) (lf 68727060930605) (lf 3375473)) (node (lf 6375612447) (lf 186922681532436) (lf 2007251) (lf 1573009)) (node (lf 34638307581975) (lf 53332555767885) (lf 141304358887647) (lf 119858981978166)) (node (lf 140200686117023) (lf 141302345474265) (lf 3522841) (lf 131957099724906))) (node (node (lf 100615985504407) (lf 13758980293) (lf 69826572574823) (lf 3416479)) (node (lf 53328528793625) (lf 9003002018649834291348) (lf 25233924200) (lf 16644186232)) (node (lf 66524279136281) (lf 123709890928845) (lf 141304358969585) (lf 136351925076026)) (node (lf 106115691323553) (lf 1892455) (lf 3473719) (lf 106115691323553))))) (node (node (node (node (lf 172037) (lf 106115288670369) (lf 13208364209916567142438) (lf 3350935)) (node (lf 18143619768329) (lf 15906513101) (lf 61030076833839) (lf 3473791)) (node (lf 123705863954585) (lf 22951804950) (lf 141303956300009) (lf 10200875032)) (node (lf 106115288719513) (lf 139103053717709) (lf 141304358772929) (lf 14631305306))) (node (node (lf 1679505) (lf 14295867589) (lf 66528037642313) (lf 3375445)) (node (lf 7969822186296669536392) (lf 16040714443) (lf 140203773452495) (lf 10200743943)) (node (lf 89464347826477860678582280) (lf 1117012018828214424) (lf 1024107) (lf 13422362664)) (node (lf 1548349) (lf 8523604047) (lf 3195139) (lf 139651399532616))) (node (node (lf 270353) (lf 12101532526851584983048) (lf 131407546245323) (lf 3473761)) (node (lf 14832345243) (lf 123709085556937) (lf 132507057660081) (lf 10200743953)) (node (lf 62125695672361) (lf 999920078253867162) (lf 139104127525053) (lf 15033172020)) (node (lf 69823216705591) (lf 12986944728738600452128) (lf 3326221) (lf 126458870415456))) (node (node (lf 117108525703317) (lf 129207314784459) (lf 16980484331) (lf 3252619)) (node (lf 10805829783) (lf 121510330785989) (lf 16712114389) (lf 14630469649)) (node (lf 104465954168982) (lf 68725718556749) (lf 140204310257855) (lf 136351656640566)) (node (lf 140200551866527) (lf 9445746397716005191840) (lf 3424553) (lf 138554572243056)))) (node (node (node (lf 319495) (lf 9445602264933595480224) (lf 1108016365787996358) (lf 3342661)) (node (lf 10330428900450345582600) (lf 8707854109071898132676) (lf 132507192090831) (lf 425989)) (node (lf 123708011454617) (lf 136904298930389) (lf 136905775456441) (lf 12886147096)) (node (lf 105565532897432) (lf 9298154428528259072156) (lf 141304224686305) (lf 16107700336))) (node (node (lf 385041) (lf 5302198343) (lf 16175145191) (lf 3539285)) (node (lf 120407194837147) (lf 8781650092566125297862) (lf 9372026984762097385646) (lf 12482723847)) (node (lf 1433647) (lf 12765570287955624935450) (lf 1040475) (lf 15435874344)) (node (lf 68723570810925) (lf 140202833862863) (lf 3416479) (lf 128657088397396))) (node (node (lf 1319057) (lf 119311039013063) (lf 15839617226) (lf 3408231)) (node (lf 12684861589) (lf 8855446076609906966672) (lf 9445818464107210014928) (lf 426001)) (node (lf 131953275027600) (lf 1810525) (lf 1153060608667254972) (lf 16643981364)) (node (lf 106115691405487) (lf 1585320401323032608) (lf 3260687) (lf 138553498501216))) (node (node (lf 1237015) (lf 1679437) (lf 16175177933) (lf 3449251)) (node (lf 12819095707) (lf 121510599237781) (lf 17114800375) (lf 15435874321)) (node (lf 135252682399894) (lf 139103322218715) (lf 1153061708849987774) (lf 109963645616186)) (node (lf 9371810785588751548590) (lf 15906709701) (lf 3375413) (lf 139654889193596)))) (node (node (node (lf 79790579942186610048679940) (lf 1613893) (lf 135255904018630) (lf 3342663)) (node (lf 88520954912905) (lf 6375989319) (lf 132507192058031) (lf 14630469637)) (node (lf 30239724216359) (lf 136903762026649) (lf 136904835801273) (lf 128653061865496)) (node (lf 1531963) (lf 53332690034767) (lf 141303956250817) (lf 116561655005256))) (node (node (lf 1433745) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3473751)) (node (lf 119857371906203) (lf 62128917192783) (lf 13577312605488510992464) (lf 14630469639)) (node (lf 7449468967) (lf 121510733439179) (lf 745531) (lf 16912449576)) (node (lf 139100906021021) (lf 1144037465621479630) (lf 3547567) (lf 139652204838996))) (node (node (lf 1812127763) (lf 8560262142083443769540) (lf 62129722712141) (lf 3309933)) (node (lf 1302559) (lf 1744981) (lf 9445818464106941382832) (lf 12482723857)) (node (lf 169328549208084) (lf 53332555816989) (lf 141304358953199) (lf 12886392886)) (node (lf 106115691372703) (lf 123710025179345) (lf 3326231) (lf 136354877866086))) (node (node (lf 3691175955) (lf 6241755205) (lf 1957999) (lf 3219847)) (node (lf 14966841503) (lf 9003002018649834406036) (lf 17114783927) (lf 16107044881)) (node (lf 66524279136309) (lf 121510733455517) (lf 141304359002353) (lf 126456320278586)) (node (lf 106115691421881) (lf 1941701) (lf 3522869) (lf 106115691421881)))) (node (node (node (lf 368657) (lf 11953832472922519257092) (lf 62129454243881) (lf 3490121)) (node (lf 119309428007061) (lf 14966989007) (lf 131407411994831) (lf 16643981317)) (node (lf 10847144907794660253702) (lf 136903761928345) (lf 9187586568371679461560) (lf 426024)) (node (lf 104466222637210) (lf 6510338079) (lf 9482770504547611443392) (lf 128656283091016))) (node (node (lf 1695919) (lf 15436726471) (lf 16712016073) (lf 3342685)) (node (lf 6241394717) (lf 101553901283135817486237712) (lf 141303419363565) (lf 16107044871)) (node (lf 16040583343) (lf 122610245066907) (lf 1711436585126035516) (lf 1572916)) (node (lf 138551150198940) (lf 1144036915530023070) (lf 3195149) (lf 131956025983066))) (node (node (lf 46732801122323) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 3441009)) (node (lf 4228112407) (lf 1531274456545656852) (lf 2023635) (lf 13422362641)) (node (lf 1396149973103861798) (lf 68725987057749) (lf 141304358887615) (lf 123157516910646)) (node (lf 105015911309487) (lf 123709890896033) (lf 3178785) (lf 136355146301546))) (node (node (lf 10604445847) (lf 14832738507) (lf 62129856897103) (lf 3539325)) (node (lf 53328528777241) (lf 6375923735) (lf 206716307046456) (lf 16912449553)) (node (lf 31339638497305) (lf 139103322218709) (lf 141304358969569) (lf 138550948364346)) (node (lf 141300197744817) (lf 61029808136231) (lf 3506487) (lf 141300197744817))))) (node (node (node (node (lf 565253) (lf 7121298999747529801888) (lf 1612349146650951718) (lf 3547567)) (node (lf 31338296188937) (lf 14832738501) (lf 110621361574202983892762670) (lf 1187845)) (node (lf 106113677893785) (lf 188022797156374) (lf 141303956299993) (lf 10200973336)) (node (lf 136902151184567) (lf 139103053717661) (lf 141304224751857) (lf 15033958496))) (node (node (lf 1679517) (lf 116561924391109) (lf 66528037642281) (lf 3391829)) (node (lf 7969822190145161576584) (lf 14966972615) (lf 140203773452463) (lf 327687)) (node (lf 10920940896786848227336) (lf 1117015867454455960) (lf 1024091) (lf 14227767336)) (node (lf 33539064504365) (lf 123710025195727) (lf 3219847) (lf 119860995244116))) (node (node (lf 401425) (lf 12101532530700077023240) (lf 130857723322570) (lf 3490145)) (node (lf 10805813397) (lf 132506252353741) (lf 141303419314385) (lf 10201735192)) (node (lf 11215841098488869093392) (lf 999920078253801626) (lf 1153060609204256988) (lf 15435874356)) (node (lf 69823216672815) (lf 1585320401457348640) (lf 3162383) (lf 128657893703776))) (node (node (lf 10470228117) (lf 129207314800843) (lf 15906726093) (lf 3375481)) (node (lf 12819112095) (lf 121510330785941) (lf 2072821) (lf 14630920282)) (node (lf 135252682408119) (lf 105181121531399715726917660) (lf 140203773386943) (lf 138550679928886)) (node (lf 140200551833775) (lf 9445746397716005126304) (lf 3457321) (lf 139654083887216)))) (node (node (node (lf 581639) (lf 9445602264933327044768) (lf 135255904026855) (lf 3162439)) (node (lf 101715094462613) (lf 1695823) (lf 132507192090799) (lf 12214255621)) (node (lf 7084274890716363292816) (lf 123709622493337) (lf 136905775325369) (lf 116558433779736)) (node (lf 136352328261814) (lf 9298167940976408625308) (lf 141304224686273) (lf 16644571256))) (node (node (lf 647185) (lf 6912811079) (lf 16712016103) (lf 3359063)) (node (lf 120409073885339) (lf 1712209) (lf 9372022478413690945710) (lf 1572871)) (node (lf 4228259887) (lf 122610379350227) (lf 1040443) (lf 15704342568)) (node (lf 68723570810909) (lf 140202833862815) (lf 3449251) (lf 131955623329876))) (node (node (lf 1450129) (lf 128107668906183) (lf 15973834954) (lf 3457383)) (node (lf 14832345237) (lf 8855446076609772716176) (lf 9445818464107210014896) (lf 1187892)) (node (lf 1387141674337476628) (lf 53332555817045) (lf 1139544861982818492) (lf 16912449588)) (node (lf 106115691405471) (lf 123710025212121) (lf 3293455) (lf 139653010145376))) (node (node (lf 1677910035) (lf 5436448843) (lf 139104396091597) (lf 3473785)) (node (lf 14966579355) (lf 121510330671253) (lf 16712130791) (lf 15436226662)) (node (lf 1515577) (lf 123709890977949) (lf 1153061708313116862) (lf 116560715481146)) (node (lf 9371810785588751548574) (lf 1941737) (lf 3391797) (lf 9371810785588751548574)))) (node (node (node (lf 10201727113) (lf 46734143692867) (lf 1908841) (lf 3375433)) (node (lf 101715631349909) (lf 7449862223) (lf 140203907735759) (lf 15033171973)) (node (lf 56628003282983) (lf 136904298930377) (lf 9445854497302812360920) (lf 136349643374616)) (node (lf 105016045559963) (lf 53332690034719) (lf 141303956119745) (lf 119860189937736))) (node (node (lf 1695889) (lf 127007486189767) (lf 136904835915977) (lf 3490135)) (node (lf 119859250970779) (lf 53331750395977) (lf 13577312605488510992432) (lf 15033171975)) (node (lf 7449600047) (lf 121510733439131) (lf 2072701) (lf 17046683688)) (node (lf 139101174472861) (lf 1008928926708908190) (lf 3383707) (lf 123159932829786))) (node (node (lf 1220629) (lf 7969930299079227113608) (lf 62129722712109) (lf 3285391)) (node (lf 2214846487) (lf 186923151433796) (lf 9445818463007429755056) (lf 12483436602)) (node (lf 1387141674337476628) (lf 68725718605909) (lf 141304358953183) (lf 109963377180726)) (node (lf 140200686117047) (lf 141302345490649) (lf 3375385) (lf 138553901154406))) (node (node (lf 3691241495) (lf 7315497029) (lf 62129856929895) (lf 3375485)) (node (lf 8191210140627843104918) (lf 9002984002601856041108) (lf 16577781943) (lf 16107315312)) (node (lf 31339772715033) (lf 139103053766861) (lf 141304359002337) (lf 128655343566906)) (node (lf 106115691389089) (lf 2007237) (lf 3359031) (lf 106115691389089)))) (node (node (node (lf 630801) (lf 117111747322053) (lf 66527500755017) (lf 3539273)) (node (lf 6789122479188201341064) (lf 16040730831) (lf 131407411994799) (lf 16912449541)) (node (lf 26940786663433) (lf 1117015867454554312) (lf 9445854497302006923448) (lf 12214255656)) (node (lf 104466222637210) (lf 6376087631) (lf 9482761497348356702400) (lf 131954818023496))) (node (node (lf 113261375897744) (lf 1646665) (lf 136905372803273) (lf 3318163)) (node (lf 10805813403) (lf 132505178595533) (lf 132507192107217) (lf 16643981319)) (node (lf 130854635831471) (lf 122610245001371) (lf 141304224653533) (lf 13422362676)) (node (lf 138551351550108) (lf 1843297) (lf 3244301) (lf 136354072559706))) (node (node (lf 29139004497941) (lf 8560262142083443753096) (lf 16175177963) (lf 3457393)) (node (lf 6375596055) (lf 121510599237843) (lf 16510779602) (lf 13422960712)) (node (lf 1396149973103861782) (lf 53332555767837) (lf 141304358756543) (lf 126456051843126)) (node (lf 105015911309471) (lf 141302345441441) (lf 3211553) (lf 138554169589866))) (node (node (lf 12215107735) (lf 15906480331) (lf 62129856897071) (lf 3359103)) (node (lf 10625473221738958618640) (lf 22952001606) (lf 25233924152) (lf 16912621692)) (node (lf 66524279119913) (lf 123709890928797) (lf 141304358969537) (lf 139650460008506)) (node (lf 106115557171361) (lf 1612349146718330950) (lf 3522871) (lf 106115557171361))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105c12f891492cb00cc03e804d0096008c4b2818912cf01ac0544965806601fa4b1c68d0ccd258603086ce92bf01cc181495d84ba1b7a4adc03300f92566312807312af16dc317830292a7254c0a9432f865e0b4a4aac3a907cd254e34685ec92a31b6c0c386d2929f233c37742ed804a008c176494d86da152a176c2ed0711252e2ba8548929315d42a34947809e013401a80330a32083c27884ed03e5251603986c692870aec25a4941857612ea49fc20d03661b5a49ec119080524ee04589398bee1a042eb45bd8b7a00c249bc073060924d603981609267013c026817512221b6a498c06105b52126028804f0aea2122497c4e7121d16ee2dd8020925b248c27f492b83a2066a494c88909fd249e0e8820c924b10b4377492382fe1b2a490c31d123f1b1c48ec06105b1246e38189198b0a1b6a48bc18109fd245648586de9023168c4084913845e0bfa488c9070da516ce27d80610b6619c2487c6f3121b149437f45b38b660b62485c42b0d95242629286f2920f075c107490583ae1b6a481c06102a5240612c86de91ef137c47b83350a8d222e168834488df13a42c7890111c611bc445490189d2152c2a483871179230616388c091ff0a1414083f891fb125420748fb805221061c0884091f30e0c01448f7907e09a247ac287044d23ce24a84d491c323843988725007e106c252872c91c323cc214842311c21f4a479c79f007e1074252879a91e3124437748ed91d211c447648ef91d211bc476c839005223ae0db854a91d320e42a3408d82fa004c04648e783ae15b2472c2370819238e0db802891c3129401f48bf89d222fa21ac435081d237e330861a91bb11441fc48db814e0294063806a91b308a420a48d790ee19a246ac5b70c5e0bfa469c5ad0bde211a34ec66d0c651a3e40a82fe8d1b1a04317468b8d1e1a74345868f0d3a001434646018b9a195c30048d18832233e11783fe911f0b4426f45d1800e001444745ab806216ac2e848cd85760f2a432c64b0d02185a347c0730d1e13c443248cb851600a2464c62d0bea055a2f4c46d005116d62da85e8918f117c26845e58cda1792462c5ed02a9230e11183f8918311b426b48bf88d6152245ec46f005122ee248840e9173139418888b7887a147245ac1cb02d122ce0f0819c916312942b4468b83061a2a457c5af0c8521960368864915b10e428b48ab8866145a454c43d0a2d229e33d85ee914b0dec1bf80288bb319242ec48a3887e145a450c5af0cd521d62748874913f088c178489d89ea05a4100819c8d1b1a340aa889b90fe17ba44cc007000a0b6a44bc66f105e10022f3c5f1024616c62d885e6912b13d40b648938366067a448c385070e00a2447c35d05b92236248856a91170e142a348898cd219e633d8678910f165c28b4885830e075c0b44883901617b2436c1230bce16c4436488188ea103a43ec2d110f921fe2d6866909fd21f61b483448beb16d42fa487b88d6135a315c67b0bde05522d9c5b30c5521e60aa85f38c5619242f948778cf6189a43ac22306fa0bc2439c6810cfd21c6422866690df19ac336865c90db19bc281486b8c36198433745e38cca178a434c4e10b16219e0c3851890cb1a4c0c3816a90c713d40eb816c90c315e42a3485f830e146a42ec22304bd216e217851690b316cc30e485788ca152242ac3110a2d214e11982ff052e0ffa309c6650c2521461cf823305fd213e17f884d8452104a425c4310825212624884d4829f053c2808833906617ba423c1ab02a12116340864a907f09f441f48098552202241dc4a7055200fa40ec4ef09bd202609e803e900b13b42bd85688b9317243e385310f6e20ec40e8845100a17243e385310f6e211405785250f9a20ec40e84db1012153a422c1a1103b17243e385251039210e2ab84de908311c42a3483f84fe151a41ec8190fe920ee2e487c70a4a1f3429887b70dd620e61bb8379005120de27384de906b125c2ba8568906719ec334483180ee01d441645fb8bf620be330864e905b046c2d2c5a5000120ae02b8154905301cc0af482782320572411c30305b2205640a862e903f0ecc1d8803e902b16dc31245c9903e068437588150f9e208c2e4844f0892207c41087cd0a4e1edc133803f03c6068a411c8150f9e207c0f281a2904306d42344815903e1bac29187cd1042068429187cd036a2052410c44d08d206d40d0481f8dd62084061881f016220042e487cf0a4620543e68469089920062248801089d207e40f88218dd6209c05880af03362084224844f08d2099c3e6803f0a46208a413c7b70a4e1f340cd8821104b1194224482383c61f3a410c0ed0dd604f401f84a1054a1f3c22685230a5a1f343db80af08d1207e3db8527103b1f340d98786903713f440cc669102f16b42f78150902b1bac29687b704ca00a22e4c4a3094200fa2dec5c90b4f00842d385bc902711dc20048118b420002407c0010042168433985ba901b0574333880b8d0217da404c6eb100f11c401448058a561f3c05780b10dd6201401f83b10686098c01446238c46171a402c52b0f9e200e0f1819a8c4719cc311480184fe00a23ffc0af005111a623480288ffb099c1d883428ff713a42a747f9883213ea2d2c0310b4a19d42e447f78b9200c23fac41909f91fce3a384190e951fc63d584190f5d1fbe3aa81750e79) (q (ReplayFast.packedGroup 6 0x1b7c36586cf02fe140433786610c9e253a0adc42d09ad016e373894505d6016c37d831b0d8e0c3437183db065e0d34276856d03821b6c2d786d30d9e04560b9807300c20b640af880b0c49016e37382eb07b60cbc0118025069a16b41d0870313221b8c1c6889d0dce0e8438183a3073e0bb427f86690cde199c33d86610d02189c32785f70c5e0b6416b805b0dde13cc2b681c102be1a8c020868700e6014c36383190dbe085c08a815c80b70bb44c4899d038215bc23a805b05fa056c202405b8d4601043438305045e08c436f83190d8e016c4168160933b057c35180410d0e0bf403986c706321b7c10b8831080526264c484190ded266e0af883102b9045600085a90d96199408a85cb8b9600c24ccc44107f1264637382eb06fa2642478c41711e1253e23a8491129d265e11783048b5b1b9c2d6894492bb10b41fc487b92461b3a2d6c2eb0b5a21ea488c9110db521ee17583db065e0134025834d09fe19a433786670cf6198434086270cbe18bc17f830300da26541be86e305b20b5c02b895d0632027c36f8849045e090437784e709e615a42b6847510f61bdc25a84510a9207d436d495d92ba1b8a4cac6e71323149c37f48f189aa107c4784987884e1b2a2d6c3db05db05bc49986ce85d71b9c197804d0096008c012834d0dd60e241c582ed0b5a0bac04f8313062a05bc36f86fb072614b438188490a0219ac333866d0d02190c31785a105fe1bdc117857510f61bbc30dc4f30ad10cc62c786da85d71bac175832f0d8e261c37d8393128a0c4436f857309da15a42b6887b0dee0aec4c88331132a1bbc11782ff0c6a198430d824700261b2a4cac4ed0ae6264e21785188663070436d85af0da6257c31b85fd0661264618886df08521b2a43dc47500a2013c24886ef045e0bfc31a86610c9e21ec1ff498d88d6252a4c4c051009e21ee20b887a930f14b438186c70dd60cbc4ba86670d0218bc1c9895f113b1b4c27a889c925b24b428149838856140a4bec0310b9a195c2f080fe8b5b16b44a2c52d0e0516b62d685350dad24b64c186d3113b19f436d4849882e107c21286ef10921bda444c4f509bd19f62bc88e68b5b0bac19780330cfa16b42b684f500fd191e32486468cfb074436d467784ae1b7a2f7c88f071d16b62d6819a8b6f222429e45ad8a86009401186cf037e160c2bf85850dee1bec1c7838b05a2137c0d284f509e61b4c377817510790cbe36d898713121bfc4c6832e866305bc0c5894502bd0cbe4c385ad0df615fc027804d041e08340b781a50d9e19f44c381a5065e16b437d84e513121bfc1a6853d0a4a149c22886f306621b9a2d7c57f009e01340eb8187041d16b62d689890dfe0cbc1b485270dcd16b636d8987069a2624367892d0cd216b44c8866b0b5e190c2f786670b6e18bc33b86f7072200dc01986eb076e25841e383330dbe2274369832f07220144026804b06060bfc4af806d04521b1c189897d0141227637f86cf0a521b5c44e81850d8e22cc0d283030106054a44ec1d7009e0134011820f113a081a4c8c6cf125a199c2db862f0db626244c38391009e013401b8033004605bc0ba89330da60f4c2af83b7040e0ccc44ec1bd113a01b4181433185a20cc426f8561088d19de4c386770b061b6a33bc989130e0d3433b86da931f1a3432046778dfe19dc4c6c1d1125314a436b4677931a1b4c37f804f009a083c106816f034a263c33b89290b6e1bec2fb84ed031615ac36586c7092201cc377811902c1263e028804f0a7a149422886f30916134a494c16f1251263637f84f503ae15ac4c5c48b12112626197803700660dcc1be83b6930f0cbc01b803307760da41de467d8cfa17d40a849858d02196a4c1c1750d9d26062ca86da92ff14740c3859a92fb0bbc12b4907809e01342bc890692f711dc1ff4979842a095a49fc04f009a154c0e0852f127d25c62a9852f038225c24bbc43309a925c60ce86d692cb11942264961884a168445784fa90ff01840aa45a3823210022d0c2bb07850f3e16c887f0c4d0cbe01b8033065e0f3c1dd432f804a008c197838f07520e32197c6e3079e1bac4b284e7065e13b427a832301021bec3698391069a1b3c0ba84ff0da61b3c35186870082199c334866b0b6e16b42d7862f0c4e190c18182ff05ae0b6402980770426018c00085a10b46177407f83c6865f0cbc26f48238c6e17f632485fc879f0f3c411495d92c21b1a48ac0a70d8d208e37189150df6208c1c8834d12ba1b1c4b8897589fe25ce0c086ce92cb259437189150df6208c1c8834d006e00cc1dd86db12ba1b1c48884ff12e319a44b7c5ad12db189c4a84911809e01340b7817b12212576028804d0096029c050816f00ae1b2c16c86250c4e16dc2d6862f0cd20bfc2808229082e10ac4ae4965806e00cc012802307a60eec1c785790db522be457866a922b00dc0198025004624541e983bb0ae60e3a48ac6e30096208c0268915014e1b1c012802312ca146c27086ff071e0e344b5c3a912d3148c381496587220d3427886d312be18bc2db862512a3258416c468f8d1e0b6248ac82307220d3436786e3009a012c01189150d8e01ac050491580c20b6431285b70c5e0c0c0398950904701b43718391069a0144026804b0d9e259437d8303104618bc02b80610b6e1b1c312866701520b5c0b782150a02) (ReplayFast.packedGroup 6 0x862e280208b7f16fc01045a98b820082000c5a90001180623d86009063002c418482d801a20b2477c58f11dd234623b88d083df10c40f7484f830a213a11ac16f126503fe02280fe828f011c0a34079801601e208ec00d023908760078234800f001c10e40158006005215ec049057927662c589d88d03014434048c7885a231a33ec4f50cf90b3e02882ce8593014416442cd80a20b32165c05105950536027814c8297013c0a5410f809a043a089c04d02250446026811093c709ec13549e181a206fa4efc3e707c2043419249dd84ce111a4edc4cf053e135a4ecc4e11391275e13382ac93ab13cc2b549d388ce111c13d83f893a303bc0ce446388c600a22e3c5c7006104de1fe815c826b04dc09a815c80bf017c0d781528b87008431f85c2939f0e8417f466186a61e9a32fc4cf050a1352322c65f0cc21912336c07302e6058441183068c3319b430c8246939b042c10649cb89ce23b247dc4e711f5182e33a860a939306cc2a449c7818201aa4e2c95709f5261616283e28c0311f423f80310c020722311c623006125c60d2815090e321c427d496d896a192e4c2864a8c9f198423a864f0809255e4ab8666900308841fc46738346066c06188008c1f19cc307493f85a20dcc2a5888b125b0d0c061883f005107be11b841283db07bc01c81ec9243107c11784fb12c60c1a47cc4f708250e061c088f8921b009c0dc490189da15ec28b48f7857611dc20d84530969213e0ea880580f605a2340c285059119fe24c81e30ad518ce23589488c5f079c01f462984d60d1a2e3c6730b8d17de06688bc8ba715c42b481d10b3d173601880790b9a195c2e945ef8af20bb21edc06d06090ce64d282fe822b0454496805b100a0db437585ef0dde01440258037069a213c36f822f06721c0c486839b07b50ce608a892d100a138c2f7832f006a00dc43c84a90bee23da08ac92d0dee016c40283730dc617bc377832f069a0ce42b984ed0ada24040e086db0b5e1b3c36981150d8e0c7436f822f08361b2c08c8171080a17ec0ae451183c206e219cc34d065e17bc402805b06da1bac1b986e3125a25b437b8035006e009438184ad073624842a1853f0a220ce4341867f0c5e19b43408215044e18a4319864105ba0c7418183c701061b1a19cc5ef0dde24b437b847b00b620141b686eb073625c419c8446924317bc377892d0dee1c0c23d805b100a0db4375839b069a0dcc37186db127e1b3c341867f0cda1a0431486411242243436f496d806a00dc37984a9136a21e62b98878925b0cc4402c92d0dee0cbc37f89690dfe262c402492d80b624b427185ef0dde25b423d8703137713b4447496d925a016c1b486eb05a2138c1a689c70dbe25b432586810c8216841cd89ba92db17bc37789c70dbe08bc4b689c507fd271e42e892c938b1bbc20b841b13461b7a33bc051009608a41178676938713c426f49bb89be13b4381496d8bde1bbc49683110dbe106c117805b06d21bac15d83150d8e0cbc1a6896d13860ffc23d89bb0e05270e20d822f12020ffa4b6c64b0c9e1a0433086410c2e18d41238305010a0f32496c6ff0bde1bbc1978051009a008c012834d0dc60e3c49683e906360c5c36386df045e25b433d8631060a148c3818073136f1b4c2d786da920311d423d870310f313b42b4484f887a2682317c05100961a0c33f866d0d0218cc32082ff0b4208a448045ef90f210bc27189b70dd6016c277834d0bde1bfc1b984650dc60fe410a82d70c4a1a04317840f09361c0c1cd884e8bdf138c4db805b09de008c01285370bdd231e028804f0912231a42ec31110b926de197887900b626dc38189c186da26fe29186fe937b19b431449b789de15f424d8568921b1bdc381839b0b4121e621784ef0de621e44db890c937715fc36d49b789c226dc28b490f88e60fe243cc879121d26e618b823890f31bcc43c89b78ae626d6295870290f30d34277805b06da0dcc371842f125e14640b786cf136a1b1c190806110f224824dac4ef006e0c7430ec239082517f62fe861c936715fc28d49b18cda18620adc051009e11440ad49af89d6137a2ffc6070bfd26b623a844893570ce40ce49a988ee1bca30dc5750922186a4d3c2ff07fe26964178634934701440258037134308f412e48ab89de22aa4cfc0a10d8d2656217840e925b165c36d405b80b6265242ec43d071919ae43d84fc871b0144025885c80b7016c37388250a621bca175c6610cbd021e11782bb0485016e02d82eb010e1bec2fb838d0cd523de01b857309da23dc226466b89ce00d401b84ab095213cc2b9885a8bef139c01a80370a7e119425584a909e6216a043c2eb0dee11d402d832f00a201340258035004600dc01285f708a214fc23283e9095612a4375838909e6021c33586df0862097a335c849057612d432e866d0cd624b2043c04d00960d3410a822305de1b7c42482bb096a197432f866d0cc2186433586450492140c1e6808702de251605486c68bef1b9c2fb8944933b164436d4991884a253e27d889d91ae0b5a313c431118517de27386db0af215240d282ed0d9e16b640c84fe87b7263c17f438d806e0094134844c85d71b9c175848b12890cc62358051009e161c21c84d685d711ac028804f05d610b419884d685d711ac028804f006a00dc257857509ae105c21c843b0df6))) (q (ReplayFast.packedGroup 6 0xc0a57ac80b02c12bce05881a2958301845604af1823205e444b863a95df04ec0a64aed8aee15a2139c27104e60b5a575c3a90ad92ba61c985a095cf16442a549d181ea2742572c3ad10692b8e117897a92a701844a9895e82230394088498f931e244a570c25b14ee097a56fc1d10afe15b256ec95f102a247256dc2a306912b6607681ea95af060c27f4ad588ce00a2569c305134a100a432c865048d0a6e14d823c95a308c411985a4959f15242a38a2781a200a22fec1b5112200a414485468a1f143c10a84f10ed213bc3ec816f144e1c6c039818d0bfa1cdc3d28119044605843da85f900c221dc16d4acd88be11222fec4ef0fb208bc287821509e21da40b7818b0e361cdc03981190846004c0b085fd0489143e513850e8bdb03140d0450f89b21374287871b159a13c43b4807309de1f640b78acf0bda202c0b081190e6d2b3e0b78154959b015c03082f70f692b2e25a886f09f9094627282fa83ff0df427285470a960944014828507c20fac0ff80e9021d094606480cd04a12b260f0819a958f172429a8772958b14a42e487729587136c1a2834b01a209f40144ac183560d5c5254abf82be04cc0b04a1380b2054a290c5951425147e28f84d90a412af611682fe957703340334ab98912103a002c30d00092576112895c956f0db402d8380956b018448b883302a52ace21284fa956301840444aaf89e2223a556c597140d2aae2cb885e84a313842c4837d05f60bd41f583e509ba0a74140851704a20b2a554c2d106d20bd242dc4ef10b52a9e1c1854a91d7165c18b8a9f09c218841c188ea90bf13c442f4aa585d612d2046c06101192a8e024804709712a7e54f804d00a20cbc1f54aa18702280a54fc04d00a20fa254ec00f00160c1254dc4f708292a66218840e952f13bc2074a7b830e059a15bc2bb0b420adc1e5836314f52a561fc821505ad29f62778a7c952713ac1fc4a91882e103a547c39b12c129ce2978750949329240ca8932949314bc52487ed14e62a262c5879294ff29fc1214a738a5e1fb45248a890a5e1fb43818a490b3a29cc41c8a04951b0ae413b84b494e71fb43818533140a1f842328a7295170f3406d80fe9513163c3c9422b84560bfa543ca6306892a1627482d106e60bd2481c17d120522de18e88b695070b444fa4a81860e29fe3468616916f138c45b4a7d886e103a31bc4ef0c6d29e62728311087a29e253dc0fb0b7929e6111825f07f2096c1428a7785360b32535ca6b068529d622f83f894e729844718a7184ca1132537c35f14db018c16c49fd878e0f0c06b80ff057227f205ec2bb0b4202f41e54a6b81de0d22534c4f709bd299e2308448941b003c0048a0d0d61299617c8a638182019a315c66900ae18aa530c4e708ca153a52fc11f0809005600a824694bb20bc2024a49832a24cc52448c389d6230a52dc6cf007d2966516840094af020c1e3466186ba1982508c4e51421226e06e80d901150d8644d8152856f0d8415b4a1389c610e443342b18bbe1fdc07f82b1079500160c384e51425000e00280030d16022252ac0530605227e275889e80ab01541814a5380ba0b624f3c4e906e6152c16889e7125929461a681a50a95293e1cd830294932924526c52f0fd908662e387f70b9600042dd8a31043129265248a049483290423488e8949314bc3c9852f149122a618e88a89497232416c4a498e06272a093c043008e049a523c05d079d086610c82d6948b11ec3c44a438a561e2a520c37911d528fe41c854a947b004c1244a3b88ca28e629586f293cf06dc471883f13ce0d22496c54b125a0d1249fc4e106e6152c2a382d1127e11942388029018603341a482f9146f0a8c4f14a3592e2215a519c4890819215e273885694630d7c1ad85a68be717cc16e438789d20e1a517c6ed0d7216f2516c1170b490d461a882b7856e0f0a515c8ff05911826307860891ab23543334a2989ee103a513c18b0f2528960688388931f263c2d04a2380c20d3c16c4a2189d611944488546943f08bc4d34a1d83161482433c4f110cd286e0e2815e94330aa411c4a17885e13bc2064a1582fe13fa509c4f10a35283e2788a0e941713bc5054a1189e20c54507c1890a3505a60368168940f139418a8a06941b0aec1234a0b886e145a504c049008a0f2a1c3ca03070e0e1423488e30a911b9e373803e940f062c28d4a058a5e14d43e14a038a8e152c0db84689403001c408860893ff03fc4fec5a90bc127ee391817f0e7927e64fc817902fe1ce24fcc71d02ea1c7a4fbc52f0a5a1dc24fac9f507360e843db49f58f9e0e4c3e149f3853a0a9c12e49f193e21c7c0c1870893e305ec0bc870493df1f3c1a987c288c7118c22449ed8a5214943bb49eb854e08f24f4c5270a4a1eea4f3c0ef0165279615d8013048d0ee615584ad00720eea1dac3b900760ed2499c52911f7148c3bf482381e601f233dc3031046058233ac21f04ad006602580188ccb1bec01446578e2201cc3ad464985ee033c178437586e20dd2322c5270c7f14a43b8463b884e13f21bac375005118de2728311086e14721e4c3c90c8a12ea310c59111f5181e27b816c8c0b072c44940158086002400a40218c0a00822eac6050ba900c631f80308b53195c2d440018cca00022edc6750c41173e33d863a8b8b181c2ed45c18c9218da018c5cf0061) (q (ReplayFast.packedGroup 6 0xa4c4cd491182ae1bfc01a8033006e13cc24d85690752149c373464d92222494488864d123524560ab86ff00a201341a6891507cd246e027805107de134a326c325153e0c6436f822f1222105c18d86fb00a201340258475134e0ffc1c8864d0ca220bc1f388770b8219bc1a6830509fa0b64036816f00ae027a488c1570dfe0144027898b09a9239e27a88e6920b117c257433180a2013c2488976864b0c9438182970d8e0cc448286fb122213fa482c3250e060a5c36381570dfe0144026811507ce0e4448a896f0c62257c4db48dd89ea24142b643318cd221dc14b86c700a2013419883e7069a2542198c877064a1c0c36381570dfe24544a8432582ae26fa14bc157052e1bfa176c21511b90a5e291891a85270a4c14b84b482af26740ab870314762d4a0abc9c116920cc44e083250df6014402683e707222a7c0ab830f06161b1c36f897310921b6c28086670d1a257c18186d300da075c303415796a611ac37b83250df62704028804d07ce2a7c0ab83190dbe0bb442481a5006a00cc01b85010cd2229c0a88a5a86632d4c4e083250df6014402683e707222a7c377898908d6119437b86f308ee287c36f830b0632055e37181570d9d0c964e08a9f061a0cc419284ed05a620da198ca9f062e2d4c028804d13820f9c1c887030dbe00d401b833108ca1bdc25586f308f22d545ab8a970ddd2d5e20d8a1e96ab105c2178a1f0ddd2d4e4e08b1d89ce151a547c239082927061b6805a9347202c41449458aee152a468c37300b521c643888d0924f0b5c3714915806a00cc01b835d06ae1bac1d486e68903013c0268926871b083c0e881bc8457071c0b7804d009600cc1ae83cf00ae01fc05041c7809a012c019890a8267268c377838d0dbe27040368a59082e10b436586f7038e140c334867110ee1704099822b128a245458e413393821a8c343848100a6000452c8417138201b436581c70a06199c2408133122b2704036804b009a015c05086c714b2105c4d186ef0d96071c281866910ee10b437b838d0dbe25141a68a8f12a21b8a240ca59082e270403689a30dde1b2c0e385030cce19a443b842d0dee0e3436f8b5314b2105c4e0806d0d96071c2818669114e1a8c026804b006a00cc0118687006e14ac379813314b6000403781530d8e14b429181a501421b9c37f806b06e62982099c9c100da1b2c09981c7809a012c48a4133871a1b7c4d186ef14b210b437b83a510e6071c365841713821a8c02085030cde16c45aa80710026172c24081430aa604cc0924b558da601b4026804b0d8e029c0c286da838f268c3778a59085a1bdc365841713820e3436f86a300821a1c03b807502f2140c33388730d1a2d5411583a5038e16925aaca59082e268c37786cb02f2140c3348877138201b4025804d00e61b1c0508057085a1bdc1c686df16a7251458ec34d151e0b6437141c7838e12042a943a58d1a0e9252cc9bf1476139c4e0806d14b213fc33488a710ee00d4019803707f2085452d899f0dc620ac01a8033006e2a1429686e6933f013402582db00ae01844cf4a59809a012c52c49c1871a1b7c3358035006600dc4e0490b80fe029a335c90b0cd52706333868d06062c7452789450dce27043754a8f869a016c1b48a8f0dd524560b7818312292516028804d07220e6c1f186ea871b268c3778051009a012c218838d04ba097c3718229042a2d4c31885c110ee19c416d84ff00ae05bc4b9894496a70144026804b05fe0c141c8839b00da1bac1f1834d05ae21dc33484ff14b305bc05389730d8d268e3518051009601043438b5516a62d5c334866f0cce21dc41788730d1a2d6436f89a30dc60c0c17f8229046208cc33b825d042a10ec16d86cb0dee295423d855301ba29625acc68d1225268e1fd89a30876088c37b867708f62d425abc4fb16ab0fec028804b006e105c20f89a10dbd2d4e1cd86eb006600d401b83a10dce01341c8805113820f8a594c4f3165119662d5865896a321141ff4a278516289a5a7c381169b152c2a381b511792d2e0ed856c968f15e425381d90ad52b6e1688adb11150ae615c835b1669261e26e895582ce05ac078807c8537097c14d825a8a23008c0eb8510864b15dc192466584260bfa192c051009a25520abc2d5004a008c3328b47065e08d4028804b064a1b1c030815704b2085416d88770cd2261a0abc061046a105c2808669114e055c0d28b4989ce152a5a3c391046a08a417f85c10ce2261e4c38500833f0344062819e954b2a943374b458626019a5a1c31301412d0613d8268967f030c0594b3d8b1a151a59dc0c704192ce60ba881a966f13cc20a4b3587360f0a599c5770a8d2cc6182829506052a862c88aa0965f0c5c28b4b2d862e282a46bc8d705b500162cb80049657127c2244b29893615aa593c5750ad52c96075807c964712fc1f34b2189d2137a58fc39305fd2c761d083028a7314e44a74b1b8aea15b258cc39306052c5e1ae82d6962b13842c5851896270d0c1558446962312841d88570961f05b40c2807c961b160c0eb856a9617122c2cf4abd827a07c21d2c3a515792c261c8856891930184464891c960f063428d4959923a0e844ac4939811224e40b04b05845e19b2581c595087e147a580c4ff15ff258c1824afd85a20be2441c88302a52bee2ff816095f313742b44af780ee) (ReplayFast.packedGroup 6 0x8fc028804f09ce138c27586ff0df60c7c0918a5908a21c0c06f84250dee124426840df89ce1bfc00a86eb09d61b8c1ae84e30df600dc01a803314b6008c2d986c701be14a411581850dae0784158c1bf0335014e11f8035006600dc52d82b109c61bec20f805309f50ac609980150dd60fe4228890910f61bdc37982778576106c23b896d15c504ce09986fb082e10e437b842f0dde08bc1f78277108a2b8c379844908ea0ffa13bc0150dd6138c21786ef045e105c21c86f70d9609dc38184ed006e00d401983ef0576013402580230c2e091c00986c7056219442e082ff060a0e4c03686e709be0b44035809f0a2a0282158c0150dd608bc15d8617048e196c57186f3089211d452f84b884ef08bc00a86eb05761a8c0208687073611ec5a886410cb6185c05e83cb097212d412382430286051413b8013023e169c20282b1105e036434285528267005420b823f09f2140421686f711020fbc46e86f312321c0c099831f0892102419249198936112246ec6cb1102005437582bb047e00d4019803714b605fc50a86690cde08e445382eb0a561c0c279841508ea12d436d84530dfe15e44b885489103005437584f9047e00d4019803709b2139c27584fb0dfe1b8c18f8a5b0ce2048c229835d0266191c37985a10b661c0c24d83910d8e15a42b880df03f21b6a280c4f9047e1404220487b88a21194440451189ea2372280c6ef045e105c28886d30d9605e4280866f105e24f2288c9090dde105c11f8035006600dc43d89190e0613d452d85010cd2229c029891f0dfe15d44a4894b065e14442b6491f908e1b5c564891b834a16b2029c66910ee13e400a86eb09ce13ac37f86e3063e0d7448e80530d8d246600a86eb0736140c48acb590ccd2426228846b1101179e00985e710fd220609186fe857300dc01a803314b619a443b8a530cce1a3409186ff123a0b5c36389090dee0ae444087028573190c00a86eb0d461a1c59a82b907360aec3328a009103048c37f8037006a00cc52d88810db5244623a83f908621bbc22489a8921319a443b801505ae085416a84f909ce11ac1fc842d08761bbc18f8052910319a44538579071a1b5c2998a350de50e362bc81b30901048e09186db110205bc29b85230e0615fc1c649058dae22d4481c06d149d220601b80350066296c49186fa8247220437d85290dae241401b80350066296c09186e30a6e18b42fa85230db61c0c2bf86cb09020e340d2818b12061b1a482c8810df600dc01a803314b6048c37180150dd60d7429b86db0a461c0c2bf838d0316247a46ec1e102cd231e16984de910324a400a86eb02461b8c1ae852309fe1c0c33486790a7a1b6c0d2892a909b01840b98152856f008c035804d009600cc03f809e82471b2c09182b70dde213437d84270dee231c484484d8d96048c15b86ef082e13bc42e8331806e187215bc42108461bec42e86de82471b2c09186fb056e1bbc19886d302f213f4337882f127a0cc4369817909fa199c40581190cef08a4028804b045e1b7c1118257062624d43634331852e13d44b4429789d600d40198037052d0ade2758035006600dc291870309e60a5e293829682471b2c09182b70dde10bc277884d0661141e24d870286631b2c09182b70dde141c37b833112d118662178a968a0f1b2c09182b70dde13bc21780150dd6217436f88dd0d8e004c15d82471362197444084b4856f0054375885d0dbe23743638013045e141c37b82bb0c320ada283c85d0dbe08bc1fd88dd0d8e13ac028804f0872141c36d85950a42146426a86d302de11d408c8073080a144e57d86528a0f10e4028804f006a00dc27685071209048e36584eb0246143437785130dee10e44c0851e8a270054375885d0dbe2374363801305760adc4d88a3d048e085433b42b7802a1bac15d86430cba250425a86db0286051415b450d885e13bc28e42b788ea005437586a300821a1c23d847d0e060adc276857f1611048e36588dd0d8e217436f80150dd61a8c020868702de244421c842f0a26143437b86ef05761b6c0c386d30246190c32e8941096a050c0a2847508f611f415b8b090e05048e08c80130bca048a488c6db09d625a4276857f0a2d241626b890509a9071e0e3851c91e3165450e48dd8db625a432cc4ed0afe281a326c4e10a8d16e618982f4871b013c0268023071a0842243c23d04ad0cc62bd8330886b1964243436589e6124421a4325806a00cc01b852d052f137c16886e682af142c178405b88c2151a00ac29700b6055c37f8051009a0f9c4b580150dc62a7c028804d00b60f9c01b8033077a0c3c3638391061a1bec4ba86670d1a257c36984f505fe08a418586df12261bbc181806d082a159c0b6405b802a1b8c1b4805a8567014402788f0802b055c37f801512d1086e1b2821b05ad071e27881c681bf0134025802312cd005648c801480a7199c346866910ee0134025867705b20c1402b806d01410056192808102ae1bfc351804d009601043438a9f06360c6437d86df122a193437b84250a4a264427d86f3042a085c334866f0cce21dc17588df105e202c34682d900ae2444377822f12260c141c8806d01be014c46e809f0da6246c23a8405023220b440882b30b72005248dc16f0df61bdc1c888dd0da61bbc36f84250d460104343856f0ad2070426c899908a2)))) (q (q (ReplayFast.packedGroup 6 0x2ca192c6610f520d5c3db42e1853209e416642b9850e0e3a15bc0010ce50ace0f38294852f12842b44295894615aa11ac13d095108464418828841b03c440441f5800207a431741c783022ad20d7c17310510146275805082a700040608028826728244fe412f88422bc2091c00f15a104560068a2c81bf107c43840dd82e6254a02fc04512f9014e34c8a2e80a311b44ae404f88362b8a026c4e31151012e24d8b36808313ac313403f89c6216a01bc4ed0a1d00d64728033800200fa011c5c50c5900562788189116d000601b80350066296c02986df0db6000437d84e3087a008c02086c702e61b4c43380150b161bfa00ac6db00021bec01b80350066296c01180410d8e05cc36985af0e0613c402986df02de10f427180150dd604cc312868d0a522412020c02302de014c36f80010df610f4271831d038d008e01b80350066296c02986df00021bec42e86e3087a138c36d80150dd6008c0c586c700c2010437f812306ba11441fc82150be621fa020c037006a00cc52d80010df61b6c01181870da6062c36380530dbe217437184e3022a162c01286d7008206940fa805f09da15b41c889528083000437d86db0b16138c08a854a804b06cc2a5402380a61b7c00086fb087a138c36d804f009a008c01286ff0b16251c0d98210804b00dc01a803314b6014c36f885d0dc610f427181330c5a17d443f82b70d8d008e36d80010df6014c36f85af09e21c0c29788b70dae256c45a40018d96000401186ff004a048c22880530dbe0144025803707ee09644978449047a148c2834025804a19a443b8132804b00dc01a8033142a296a011c001006e00d40198a5b02fe1b6c27380410dee109c01186d700be15e401288d10a96140c0d28818804b00dc01a803314b605fc02086f700be00942288579084e139c37185030cd2229c06e89710a950376450834d0571009627383f9004a218202fc01514910106028804f1212163c26b40238db60e3438181b3000200dc01a803314b605fc21384fd0cd221dc0118a3909ce014c36f887b14c20fe4313834d042a249a011c4b10e0600d401b8022800300dc01a80530dbe10ec21880010e06008e256852b0de621ec22440018046014c36f843b0dee00dc01a803314b605fc21886ef0c76199c40584170db6013c02680010da604640ae81c100821bfc2bc812f0419010602986df08761bdc01b80350066296c0bf84310dde18ec333880b0db6008c00086d3023205840ae80dd082e1a8c02085290c022bc2000c0530dbe10ec37b8037006a00cc52d817f0c7619a445380410d0e075c27a81850d8e037c37f812308b6017c29484590dae16fc00082010335000602986df08761bdc01b80350066296c0bf84310dde18ec337882f0cd2229c20b86a30d0e12042b581a508ea284c000814784620ffa06fc4f503ae014c36f8431087600d401b867d0af20cbc58e856b10f612a2011c0530dbe10ec37b8037006a00cc52d817f08621bbc31d86670d1a202c337882f082e1b6c01181af0dc601f411a81530da6037c37981470a561bfc483870281bf014c36f8431087600d401b887b02d613d406f423580a61b7c11184eb08621bbc21d86f708ee1bcc43d8910835f014c36f843b0dee00dc01a803314b605fc218863b0cd221dc16a8015006e00d40198a5b09f2014c36f8051009608f4191807d12f2267a011c033002a1bac026804b004606bc035809f00da01fc527870303ae08ae27a8166835f014c36f8051009600dc1118313090d054e08c86770809009602986df0446085400a8023004a054c1c741338246114402986df07f204cc11186e282b7105c1fc4133802a1bac091835d08a22a52097c1a51671014e36d8053025e21ec4da86f2825f04bc028804f026610e42ca84d68267014c38181331471051e22981228267014c01b803501be08fc09784ef085e0cc2029c053004a08fc113812f0afe13b427181330a2e0b8426f4133825e16bc3698053004a08fc11386cb0cb21b1c0bb80150dd6085420b8439085e1bdc37782bb023228f430b880b126904be36786fb02661bfc0a3870302b606bc37b812f156506be37f801500a2013c01a80370b1e134c26b842d149212bc36b81b310ad04be37f81470e06056c51c89ad002a1bac2128053042a19bc46f82bb049219c4323866710e60bac37f81470e061a8c02084b907360e944ab8553079602f4042812f01ba25f20adc0150dd61144484887b0dee1bcc15d8425156611e4552414789ce00543758053042a21242f7815310c224241f681470dee11d415d85030cde237c121822910f61bcc23b86ef09e610320a9c34d11a213fc44e86e2828f0054375845112121bdc15d8aca82671bec028804f024611444b481330dee160c159823509a6056c28184750dde19bc41788ce8267048c22884530de626b421280150dd60aec091866b0cde0bac33488a708b61164020868702a6258429d83630b8612e42f58133028e05fc0a841538246109422d8459002a1bac15d8053042a19ac334866f0ce2229c17588df0c8e12e411581af06c614e41e686e30172054c0ba86d309ea0a5a115c425002a1bac15d8053042a090c14a86a300821a1c2dd8133073a171a099c1430d95037e256844880a704cc06f83f910f61bcc02986ef047e26d4279833081bf014c37780150266) (q (ReplayFast.packedGroup 6 0x17f25cac2a7055610525c9c35d0f592e4619e81a2971f02c41d58346933f0ea44cf4b7196e21d925c6cb7500f92e2e1688b5512fa278c5c4c03b13952e1e251803295d713b42be8aea970b1f5c3f287cd010e1e8a5c1c5290e421dd43bc812f0ea52e06297876a96ff132c1074b7d82ce023c0b6486b90d628f24dfc7e70fd61f843ec8737137e1da25bdc52f0ef12de6297877696ef1df43b9835d0edd2dd607980eb068d2c4e1338b1296e70e6c3b94a45948a1e323ccc267074e0d0a25ac7c5119e1e62095c4b9025612d25b8c7570ec61d7c06f876096df0ea42c08b6316db122c2b74b6b8cde20bc2e34b69831e027a5b3c4dd02d92cee0668b3a96cb28243744b6393c62d6c1d8856e96c301d40914b5f82ea060438449318f661d3c498871896bb00e4256497389e625ca5adc2a513c52d66056802896ab0d0c5a8834896a71f5c48987a296a303bc4e541c58efa07143b34b4f8292134a5a6cb4d08f611e43e84b4d8fa6120c3ed4b4987361f1a56ac0f515a9275e1d884a113ad2cd60788032964f156426f4b058ee61d4c390877f0e761db43ba870b02320e6c5824b238a521dea587c1790dcd1bfe2c586fe96130dbc0144aff8ede14bc3da41f3807607ca39fc0730e1507e639f874a809f1f7c3d187d7009e1f920fbc1f703f20fa257dc5790dfd12062c2848095e327ec3c74953827a254a0f9c03d03e52b5601d80ed13c60d2a568c58b10bd2b3e53081b5005209ec2264acb8ef62b0e29487e8956b1f843d287e701be1f62553c77b154b14bc3f5422784f6089a550ca4d0ef91a263f087a50fce1f641178477134d000e0018688953f1f8422987e6952b1e043c4804f0f1929fe524877e94bf00f40f54a598a521de2529c68d0a56293e3ce89130fa1290608c8812947f1fbc3c74a2f945e28ee2978a398a561dda517c77f0a661f82516c9ed0efa14cc3ef4a2793221fa2510c7a30fbe1f5c06f87e4943b078c0f2803293fb266c4fe4a19926614bc3be4a13827a1122501c7370fd61d440bf87370fb21fac373876893fb26a43f649e781ea03b41a349cb818202ca325c04f0c9623da39fc7470e92013c39f48d791ae13ea4e0c7e90fca1f7c39a87670fae26fe23b812e936f13d40eb893e936b1bec2a749b387620d1a4d4c5230a561f7a4cfc58107c126763f6839b0f99266e29185250fc1264629287dc9317153c2a381b30b3922c627988b0931302bc06681a0930320b40ae48a581e22292310c0eb00fd12162c88aa70c41045e08b8485080125f61688adb13c60d221b0c2f900ae0d824bcc37305a213ac4248b1d08ca201c06180cd15b60d244f182f892ef1234247803292eb0c2c2f94973893615c2176c2eb11be12d4176824292df02e402f496d961e14422f9c4eb086217ca03dc16700f6064a4b5c3ad00651cae39584270f9125a60588032906b2c6c41a88e583d200ca430c8e510c1259e24c8b2687a70f5c1e982f092bb0eb4576495b83ba077c01941d5829204fa0e9c1d503a600ca4abc0cd0371254e09c84d2892b0aac07a813d0065124e2498495006525460a584d4929712842b84947805208941784945804e031c16583e290db060c009886c928312942538032927f167c2b443df8032029404f83df063d24be0f085708b770eac2dd492d89d617ca494c28b033e00a2493caff09f50e361c68344924b0b44445838d871a0d0a491c2650051247e1be84e91289246629985310ee12446188843f120124262138aca920f162c1c348ad8b2622b2482c42f07f123be2078a19082523b624b803291d30df459948e58a9606de0db880691c71054470c40f086208e246ec4a70ad523461d78032836306c40144035886200d2465c1b5005122f62a58547036a201a454c575110522462c68890914b03ac0d140018002289a448c001169d220e0008b4c9103000455045fd800217f243dc0011585201e000880690e3000456a438780020e1a42ec001159d07fe00081fe90b700044964849800228fa41dc001127d20e60008a409053000447448218002279a40fc001140520660008a2088c70004231480d800222422f4c0010bd1202600089ca8bef00042fb47ff800222f2381c00111c111be000846e8dff000447646218002188237dc00111c51bde00088ee8de7000441d46ef80022022014c001005111a600084688dd7000441046e78842046440684fc8dc71f0429687ec86eb00041ba46df8726244a36dc001103d1b5e000889108e51b4e42285c68d9f13742f946cb87ca0fa414182ca8d8f00040da8197005220e413283468d4712f4591420d800213dc0b58413041a103a34cc1e702d91a1e213872c8d0b1d7c3b287f90ec519de53f83048ce70004452466b86e20d22330c6410cb71fb4324c5270f851906291852d0f8118be3f285230fcd189e000846b10022b3a2f9c0010446227c1fc8649119517be32885c10736244a2f5c4ed1365171e08c8423080516fe15082688b770004132802906de02b41a245af894e15c22d3c0f501da0d12287c0af0341141e00088388a0327ec27f44d7856a12d2268c9fb09f9121e2928748890304341f4440d892e15a2204c1db03b2296a1c0c001099a0b1c1c088e30a99005e000801687ef0b2c1f043a589b2103a1c6c00104ca1ffa1b1c27d04d50cc61c983c2865f136c1a58343018a) (ReplayFast.packedGroup 6 0x216c15284d9046a15b252fc03b14bd13460808465022a139c2268afb13f6105c5a5833514c213440d28669114e2f160a8873c96970404232844d04ca2d2c5c1ca61068a030c0144b4b8a0e0402576c4db088a2cca4eec36d0aee2bb457c84d910b5272e2dd87908203040451646e7807600e425445bb8b0a239a1f8c7750ef21db406f8776849f0da44e5410187e204020cbc5851695040608a8bdb0946065c0a58441049e040426e85a385c200ca080c11517b6128c0cb814b0882093c01984df0202094e438844506de0a0a080c417089a2c24132834100520404129858513f613440dd866901a6229c02b8bce849f12841338b09049d158e25089dc85c32c242dd8342850702b41a34197945a2f7408a841705061f5c27d87350cde20bc0cb85550ac62f143c8419797ba11d414187d717b21cd420b85a309f619bc41786671016045425084a3006603543be86fd0d3e0fcc0a581970ece05e408c86e702c210140e18b6085072f7408a847502962f842d18bd917ba045425184a108ea0fcc0a580331706065e0f4856d0b3e213c11e8323002e095c17082cd0506065a2d1cbdd022a11d420b82d109d62f8c3eb873509be13d43b381790a0619bc41785a297c704545ee847502962f7c5f0c4f517052f7e275888e97bb28b45edc3ef0891222e133844e857f227c15f888a97b3052c2204bd786ea2f224dbc4f5136e15c25eac4f50ada04f44724bd3846220c245fc1d9055b076c019424f858200ec15689b3117e093c05f83e297a3139c57d878e8bef15d42fb4bcd893207642b7414b822a252408a8bcd17960fbc0a54bcd822a2f344a4c4e708d62522071c34507ce038c05f80b2979f055439e4bcd822a2f2c5164ba5858e0b0c1354363868a0d8c1a549358f562e9449a4bcb89162b324e5c88b15fa03b44e54bc99116272c57e4ba38aea122c2308ba30ad12e3627a8b8c978f10340194b0d89ea2c325e2c8e70ade1d9c23a85a28ddb1bb44dfc9bf0db92e4e5c987de925f13d44974bc383ce15aa5e0c3a906de042c1f34bbf83c60ada159c4f505652ed6294876a974713644a4c50712912e3620681f4969f076c1d9856e826704cc181450f88d21bac287482d8e76060438545b985a216e231ec06515510d9e5808231105a0582010c0210c7a0d9a5a4c17502bd2c9e1b582c507c122fe059834682c717fc0b145f786e613a445f805b0a8e1ffc2fb80c312fa2bf2501c2d11405294e02480450799280e27482f0937f0124021822f048d24960e588ed8362066a436c5290ee5206e226819b04ca06c2404c1cd1769179e1ba89248abf003c00684028993038c246c0bf021d0afe57e831314c5045615f81150abe20242c8848d08ca1322246c2bf022a157c404859114fe0afc08a84e70abe1bdc2468807015e18144df455f857e1e4a264c48d14fd0afe08a84c9057e2e042738465089a099428389b489a7141c2a744c9857e28ea263c03b075618a21efc46b06da163458e4115857e04543f6877f0ea206ac3f587370ea205fc20b881a822b0afc50c405980b20452199c17f03061c1a15fc3ef091907562918790832f05b40b381851719052e1f883330876123420b82bf0296160c0df80af1312068c2af81e103ca1e44445818f00fe0f7c2f3852510d9052e0ea81e303a2065c50e814b1366125c14c84d283ab068c05780b1037e075401983b10991075624c81d4857f0fcc15f819b0342131c2ac80af09be00a41a0828c86670fc4199440d87621032199c48d11da0cca436c86d0fa123b62c189e10342066c19b8b268993125c2b74333891a0afc06889e10052074414181a3169e0ccc05888ed0add0afe0d0819b015e078c0e88a1d0052052c24b82bf09a5123624684c90a0e29840da896994e200a2264c969091a139c2648a0306da2c742c887929407141c4c54969891a139c2648507163a262c2c88a428993123427383f3082e280c3a887eb0a0e2c742a784c7098213240d281b5167200a43b4828d04c6256c4b44a03891a139c37b878f091a139c44886f70876105c268866714a614ac5a44969834604fc4b4448d891a27f4226826504ce112401484ad015e284c0d1487b82de059a129cb0904a5080e1f0820307c5123e43d819c84a70f9c12983e4891b27f45d1848d091e00cc05881a30382077c5014ba3974627f4247848d089a0cfc0198bbd81ea068a5d1c9fd0876105c5d1848d091e00cc058844d04ca00a45de81a31312249445281df039e039c5b485e6977b00a406881a0974727f421d841717452eee5848344974713ec224847517452ee65798032974719bc41785231745123e2478448976f284c0cd4bb5839e00ca5d9c9690e2d1236133848d088d2ec6224844d054a123c2dd8032922b298c0d147b1922a13ea38bc3751115179e3ea87b10e661e843a687650e2e05c408c85e6975f00cc5d6c263005121b63978761023221b25d5ca430f252c261b58b0897532ce43af450b8a1614143654b6980322da25d3c7a905761e525d2c72702321d625d1c7a3119e1f5a3cec79d0f8e263c3e846ff89c21bfa54aca950f152e4e5c987c6974329243be486d8f3a1cbc436871491bb13cc46e49358eb224d438748a9973622a25cfc4ed0ad92e76276857b0cfd2e6e26c8966969f12642c18b4e97330d0c1a2827b172f02bc01445fd89d2))) (q (ReplayFast.packedGroup 6 0x1f9439a841d143e1e8c21e88b710ce1c64600876700e6046433d4c2789a61bfc61189fc937b26f448e4c25815e21c2611c4f90812308c26948b7831622da611cc1703622e5c0d04c1788ce29c21c7c34b015e0e3a53dc4f1039629ea5fac3af183120062368800959b009c23947958f561ebc3ca87b2948b09dc3c04545887a2fd2269c78909f210242698a4509da2e6c2a2878d08ee1e2a522c4750f26120c5228acd0f152d5e0f082b689a713e420484d30f22148c3c984ed17da15162a28a1d162312844454545875e2c445dc44d38f0e151460b878d0f2614ac1cd878b09a62d5c3c044d388ca134a610c95b0345134e21e84e307f2088446584d293cb08bc4f24c1f89c610e453a4c1d815e068a60dc1e50ad9306650e8bb8982f15cc60ac849173b2f8c4654b9b89da2e742bd840d143a00cc1d98b9e96c303f41e34aa581620d144f081a094e70c5c21e851e94b701dc5b0490b8636242a3a6c021075229ca204caa50e9a2a945cd873b14e6008439d84ed07620ecc2bf840914b615ac25185330e912fd618e851e97371cf4552c0dd0ef62a945fa46f797361bda607c4a310492fd606e878e949b138c18b843d17fd24c623287e081bb24c406e83a9149a1dfc3b586ff1431293649880dd0752293437f8bf497ff2ffc28b4c0d8a2e147c278818c9817106c4674a4d926203741d4852914992ffe01b851e97f71ddc14a80328d03135434084ce81bb03743c487750a521bfc3eb40dd926203745fd8bff181a302650c877e97ff2fec524429583b20a525fdc3b307621bfc2bf84ed006622fc2b584a314592c0e0c5831d16052fc648e871a979b1c6c4af876894a315ec24c856a81bb1dac5248931179a2ed41c880dd09da1e443c3878d0ae601343c08703045e263c4d3834d08ee1934232878a81bb24c45da84e307660ec43c183910f2215cc386803301ba1d541598bdc81bb03745288adc97d711dc3d64bcd976a15143c84bc1887e0c744804b8b850a0b32498c0210ef624c4552c5290fd22bec5524acf883e233a4ecc465159d07fe2c481fe925324a44ec46278876189a520c41d148121062588bcc890b139c2c8848510821bea50bc49b09da15f42b483a9075a15ac07a8a170066113c509827f0b7d26060af807700ea2602583c4e3160d07fe18681fe96ff2dfc4d9494589d229a242ec0cf1289189e27386268b33139c42e42538756094a177c2ef17150cc61a78330870316641c0463d861e18f25dfc58517810ebe2518bbe832f0ebc0cb4bcd87f62fc25e3c4f702cd22a60f188a8890b139c24246d785161b5a335c2d10cd516be27985ae8d9f13643674ba18b062f324eec3a913b9280e1b98a02971b13945f54afb89ce2bea488c4e512211436271850c968f13cc5a3484989ce212250cc55114312a2e48e8a8b078526965468006926300843c742358aea13d45c68b1a804304040108931134a08d460484e10b120db44a6864d10b6243423484dd0186032428b834707ce0c5c13382ca943711946074235846a00844d28c091815269611a8a2e926300842a2c4e10b0e24c211ac0210ae613844d2884917c608d42a2885c934b0084270857312632f8c235885c8e071c0c211841b0e611c0e3cf841d0e4917e627184de838b09fc1fc41a9850e0fe20d3c4ed0afe1462010cc1109c6040401088670afe165c5d08c110202138c01088670afe24ca010cc1102020ca45fd83bf13661c0c3be869f0dfa1ecc3a787670e3205cc0398bff0fda071450d82110bf2069c0d48877123a24c413a80208e0724cc5e381011366165c27184ed15d6065c2b4851703b20c5c38184750a5226943ba4bc7978e24ca108c06102e608425e3c59709da065c5e68bc697f730445fd8bff17412fbe3c487550e1a1e045f78722891b0f9c24683469827117c6074bbb89ba2eea608cbb50f21303e1fc822708992ff6026818c97b713c428e49b38b2e0c6c0c5851e865f2c241f0429989b60cbc5ed802704fa02cc1a2410197fa040414c8439181e08d62b98be309c221245cf88790c9a11944038bdb046a030c4d94c0f8a0e2ff214cc10117fa1384607858906da25345f1864d08ca201c06180c90c520d1c14c83e6981f2ff40808c0d8dfe302e524876a981313842c58838937713944dd4c078a521f5a602c52f0ee9300e1ba82f0934b26943b64c0182e205f43844bfd82022fe45fe879117ff2f9c5164bfd82022fee5fc8a2d17ce2ed25fcc93315412fde3b58bf58a5e1e4a5f9c7e508f61fb25aec03b16b92fc65a684770fc12fae1688369061a0bc23cac7ad17d61e525f7c22f0232058a5f6c5250f152fae32587a890cb21941ff49a58e421d4c385822f023224dc4d2840497cf13b42bf8b9f17ce15a20b1c93700e605dc0b18638941f0c6c5074b7f8b2610fc00c818b021a0c6c05383e9121603c45bf4be9821a0c6c053890b01e2082a5f3c4a309420ab25f2c2d106e613a442d4be388e20ddc58e424f8ad215bc26c824e969f1b9c5a74bd182e21d32080c101022a2f440808aca92470d141a184d1815a248a080c115020213442738afb17c31dac5eec5330f152f6e152826a97b3139c40381b90a9d2b8e3ba87790eda2b8c3bb4bcf86e62f225a5c57706da27743738b4b09b613744a6856d167e2f3c11a4b4b93ba0db42bb8b4a979f0a941a34b4b8686) (q (ReplayFast.packedGroup 6 0xcbc26d81050b2e10bc2778211882607de4dc8516820b008421781f7004213bc082840f07aa066a082c32f09b6008427781f7082608e40e28317042204141fc81bf04962c2406483e283ef00842178021038a0dbc54b802109de07dc1ec80e709b618741298317089a0fe419a83e30496104a1b7c38d038908462708828838b00841b7843309de08140e2836f04220084277843307b2073c058848d034227843148027037d12361b78021086613bc55c43d189de08121b7c02109de0f441b743dd8a0e0d1a1b7c021085e07141b7802109de0f640e78aa5004213bc1ec81cf12b6166c01084db09de14645fe861c87b3104c377840e86df008421781c509c200841b78a9707ab04f4255436f8d8e141c2a781a1015e11a20e2c1c5004210cc2778205004210cc27788fd177108462708882838b00841ea836f0042071433d82111846138c21783f9050e23b2108c021038a084423388ec86df0dbc01083d589de0f46217820486df0dbc0e2821b13f90dbe01081f795e607da197c02109c6207210dc4e10b160092108caf3165600ca0fbc2b7093e00ca0e2c021085e13bc10284e3004210bc27781f70b3614640e2804d031a138c579821083ef008421784ef03ee081620782a9082507de010842f09c60714102842f09c6141c08580af100e0fe40fb854e840b143c23282050a8626ac226420588ca29841fc81f78442232a0e2c021085e13bc30e410b868e18a413d81c48043134c08583a900422bac0f284ed15be15f42b481f706362874152829f091907de1d48aeb09da15f42b48a1d053e0cba085c4e300d5037605880f1091d01ae26984f901ba134c085806b040a07340e78597062e29cc48581cd039e07dc1608032840b134c085806b062e10f44d98017040a0e9c4d082c511d9081618b8597164e23b2085c4d302161e44291879282170db46104105959a06fa035c4d309f20374082806b0436073c0e684d30b2610e401982c3074e089c152820513b617a4584810b0d45089e16183a709aa07ec58483e6843701ac082821b0292134c2c98439118223b210dc06b020a086c26985930872304c25782c3074e0a9410288c113b606c44e685e8840b164c58483e7068608143ca421b80d604142698593087226cc10d82c711d9086e266846d0bd22c240d8810b015e01a4069419d843616f201bc0370ea10416269806b0e9a04141d383ab044e00cc1d584390b2630341ea819d157a04e426a422789a604141d583a70e9a01ac21c85930636145c60984dd0066067455e813909aa230426783d10bd207c6057826b06910676448885c820b1d3403584d30b260414113803d058607c41b78b0907ce132408780c90339089e269806b020a1d341b784391122164c0c68033181a146426e8bbb015e17a41fc81bf044e066c1a183d912a50dbe00c84391122164c18d851709ba2eec0578621138e17a405083f9037e089c0cd8343157a07c409c83dd09a9041621c84d30b2600ec01c80b11776145c47a8105095e0dbc1ec85e9099923d660f8af3044e23d44f3474d80d6134c2c984f1141e1d341d383ab0066077426f882316cd1d36269806b0b26283c21c8c290e9a00f41618951054a1236584848c8e9b134c0358c290b26283c4ad821189e2137c03e8b6680d7134c27c806b01bb03743a6873a80d7134c58484d30422165c012806b13f9242e1d38032867f062c086890a80d708440358989182e06c426e8935067e06824c4c4d30422305c0d8806b14f600644c48a430676137a521cc17036224d42268069067a21c408580d29313165c0c58be88423134c58484d3184208444fe45098fce106c3444211948613c426e84d3184201ac1d583a7182e24d4165833f034607040f88a13034221c40d28989019207543da87690ea21424108871a8a1313c418d83eb0a1201fc0514a4380d60e445c7870314861a22610c589173a152a5c7c4d300d60eac5c784df067a0cec2278abd03452e3e269806b074e270c19e8c2096eb0fe413f802880d7134c035882913f901ae269806b16122dd41338c17101223b25bac44d184a0d1a1c6cb09071901ae269882900d627f242ec1a3056302bc158406b89a62c241c6806b015e0d04438844c80d7134c60b806b068e099c1658c21034607040f88a13034221c406483e306362fba035cc2900d62bcc0e08bee820b02c45c784c7044e0712035c03b09a60c6c0828c2b00322dd407880a110ba01aa5bac4d30636041405880f716122dd41f18279098d30ae01d8c1705962c241f14c298162077c0d148298b120db44a68829004a06d44658285107e0f9c1f08b8f0636043a613c1d10ad91a6e34d86bb0de216f2611c28b08e52e6e0b9887e8cf713842c5867a9107161c41488830fff0de43ff472d8bd20fe2140c25d04b60a0416647038e061f4c39684290f35287e2a7828d1195143e2878828926b113461283488f2b137428c467b92520092269c4f90812134c5cd8c268ca7062c19044d389a61bfc27c84091846309c2768a1f0cf61d643d587410f5e1eb4393879502e2290445b86530bfe24d233dc4d318461bfc33d879d8fa214943eb467b89f210242e484d30dfe308c61384ed0afe13e420481d10ada0e442b584750cf60d74292879c943f061c288479d89c61d243ed879d087a22dc433871515ba1d8233dc4e30e9e) (ReplayFast.packedGroup 6 0x26427589bb010e091c565408781322f2c04c8085010e0b44170809905a2021c1b487fd170e021c168808506d20d0c059867b01321ff413282cb03e20b2c2248871177e2ed20f3c4f503cd07c62248871177e1e42043c08717960262043c0b303e2194c0428101010e11d411d82ef09f619bc12782b105de13ec337882f08ea233a127c7cd0f461f94275822f05760bb211dc653016607c4168826309d62222043c0b3047626ec12781f10ca602140438099136e098c01981db0ae2136416382b10a520bbc27d866f11be1dcc3bc822f057609dc12142c784c60bbc27d866f11be2e1413bc21506ea0b441a1834515fa09940a9423b8132194c16887fd06e208ec16789d684c71e6c3e987470eea09dc3af84251671093e0598c1103e3021404c82d106e613a41a2834309a2091a059c0850bce0262043c099075e021405982c9010e0ac43d14087810a026425180b303b215c426c89bb059226dc32981f105de13ec33788df075e093c04387790e96098c3b14087810a026425181d90ae213641ba8099075e00e40428bc9042a021c436424f80722e1410a8bd6816726ec0428099075e128c01c80b31822091e1688373179e08945c141f19376194c0428099075e128c3cd87d30e8e1dd421281f1059226dc13b8ba883e3194c3c440b389b213a449f40859376021404c86db075e1dec05981f91585021605989bb0752194c1d983b1010a052c0f841f98af20e1a042c24f05de0ecc1d88033013204b405983a9049e07e43638391010a091c158c5290ed9091e1c887b1049d021627d86710c8e19bc41788df0d821f343d187e5119e08bc49080bd057611f412383cb01ae021402f424f8166194c1d983b1013200cc1d786c7044f301c3ba40b393761e3c32987890f020e4405941f987622fd209dca8514c2038e06680288167107c3d8409d8aae13a444740998132027433d89bb144e0274059858505a202641b4834310fa194c4dd813b029607e41138b5b01c61a8c1638b58844f161416883690686093c2b7822713c507e62c281d1015e2dbc158413b813a026405985bb0cf6194c4dd813b16e20fc45108c0703f20bbe20c841f0f3d07e61f884fb0cde20bc0fc826383562ce209dc58505a20da41a181d10ade2d8c2b682a509b212a417882f902760c3c26940b38132027433d89bb144e0b4404c809d06d20d0c059865303d71e043c4841f0e9a13ea059cba50b0221f41b4899f07ce0c3c264409d937607ac04c8653099a02740598acb0b062e840e8856f092e2eca059c375137607ac13184cd0ca602740a5809905a20d0c1a285bd13c600ec05989bb0ca607ac266826305a202641a284eb013a052c2de82ef05ea0c9c05f88890c422da2131c37503d626ec32984cd013a052c04c82630b7913360f5809913760b243c741eb86ea07aa220c019013d07ae26681eb0bee28b2158c56d09b22dd2131c2d1173107ae15882d101320d141a181eb0592110451641eb85620b4404c83431376098c2cf84cd0ab22d6c5b18ad5136e07aa2acc6530132133408089bb0ddd133615882d101320d0c1a28441815e02c45d7426393760b4404c83450686194c274826302021bbc1778a8509be0c9c13d84f50c4200a405f8b6884c702645f282b105a20d141a180b104c6156459042638336232c1318032856302641688343007a278c01c82b109d62f22158c2d101320d0c01e89e313760ac45d083450ca602bc275844116e90b262bc8be485630b242fb82d101320d1460881e305610b264dd82c90b3e0b4404c8343007a278c01c865309d62f240f1856d09ea1e52164c03d05a202641a189e3068a194c4dd84e90c3a0304403899881330dd404c41f18ac200ca04cc0990ca626ec0a581f107520b4427586ef044a0ecc1d8803307520ec416483f50932210c26646ef89d60b4457e82f116aa0c9c0328b748b7b13ac1688afd05e20c9c032872c8ac312642c181490d0107c604c86531376052c5ef85610aae136404c83a907620b4451584cd08da17a41d881f081330dd404c44538b7a1e4204cc0990dde28b213bc74703561f5a04cc3a90ca626ec377809d013208945cb897c813b1f743f187e908a609da04cc9bb0ca60ea41688bdf09ea15942ab84eb15fa0bc4193809d01321e5410581a516e21c0c27d866f105e2ce40fc47958fde13fc3a6c66f105e2a52377c4eb05a2210c4bc46c78af2208213bc7a10fba1f2c3f182770fa9130e26184488d470a645e4467b8aee2f9211cc3b30471194e2798bde8c3b0b441b984e905f1079e0f385708b7b1e343c584530f1a1e2c3c48a450f0d16be1d888b08a87076446e451389ca10f442a44d39676019a257c41d13c9123e2768884891b08bc08c817700e6144c2e343d18afe0ecc0ed8b9e871b127c227433584220cd41b7c1e515e50cd6010842f066908e60198239094e105219ac211066a0ec401084ef06c700cc253840e866b0844010833d085e0cd219ec1e30b5d0cd601084ef040a00ca197c59510cd094e3298518849723f4019421184220414010832f067a2ef4277803303460f6409e8437151d0846082802109de2e520fbc7510ed206bc38d4105804210bc01083d1020907165f887b4820b071401084ef020a10cc2c981f711fa00cc058836309b608420fbc593086613bc519838d09b607da082c1c50042))))) (q (q (q (ReplayFast.packedGroup 6 0x296409684190ff219bc333882f0d1a2a74562852910a61b543a982cf0062180c3a9812d0aa207241d2cb0f0e410e3e09687e50dfa1a7c36087cd0ece10643fc866f0cce0bac417880b01660e641ce838f028e233c163439d82f21cd21c7c76706c60bf449e873486c7249c1fe816085db0ac41278a2c85c31f7c3f286fd0d3e1b043e680df08321fe433782ed05d620bc1cc8147058d09b63fc83a4849f026404282b1007a017c1d781e3049e12640a5857109b21374136827507f2278c143838e84eb30742f4426d807a068c1a180af13c62dd2127c09905c20ac404c83af03c60e74096879d0b9209d43ed878b075e1f7c0428b9309f619a443b86f10cce1a3454e88990cde20bc175867900be078c096885304da11d40a388cf058e093a136c3af025a079c3b082cf100606940d8853d04da1d2422d8a6f0d3509d63ce836309f6199c346866f105e214c23b80df12f6051c27d86670d1a2a743348877113219bc41782eb15460b1c13a8302873b0ac41d78085057d0b3e1ce8af685630ac457d8c0f17c10ac602f8099037a0ac409683af03c60b3c3c487870db21abc349878f0f1a1e2c3fc841908ee037c337866705d620bc346885312f6051c11c8277858e0c0a0dec499029615d40de856915f209da1d2c2ef09f50b86170837188320bba170c6870fa50b1e1ce85ab0fee18344d2894f078204ac51842b1810a2bec3c142778272136426787ff10b506f624c85750add026625384f3082a00f4470405f87620ecc02f803281071fe420c89610cd2199c338894f10ee1a343238665043e0b6452a8a0080bf017c0418085004213b42518994810706f402f82c709ea056413b83af010a0ac420481d9025a0e441708099010621ec27f41498ef21fe43ba408386ba19a4333867110ee1a34323852905b20bfc1818a9d16ca0f1c3ba8a550466035c04185cc81330e4402f8085037a026415883af08120b1c2518b0d0fca05243eb42e189462c343e287c9029305243fc42c784ee017c1d78085056210240de809907220b1c5e5812d01660d7429482e086bf13ec27f868502ea1fca170c6ad0ef21dd43a987f90cd2199c33888770d1a191c16c82ff0606257c1e3823300ee25ba059c7e50dfa1f5c34f876701661fe2163c05f075e02141588409025a0e443e286970dd21d7405987f917961f22059c6670d1a02cc17f42b180be06f404c82c70fd20ebc591427780be06f40428099075e08263d985290edd02662bc8099107106f602f83af1822303c02f41498cce1a34181806d013902ce52d830280bf0214059805f004215fc2a1405f8166021413b805f08120b3c513405f84ee021405981d9025a0e4415886f70932160c0a4814b161a197c26a82af057e06f40b784ff0ce2017c32387c717260f0a0dec209041e06c406481bc80bf199c338868d0c8e0c0c54e82ff0a4a1f5c3e6876704660f0c1e5895f00ee0d7c02f42b184ee021405981d9025a0e4415882e1049e1f6c1b1c5250fc90bbe2108730849f093c35d87c70fa22e4c3fc86690cce19c443b868d0c8e0b6418182ff078e020c11980d712dd093e12782ed89f619a433786670ce220bc346864706060bfc5b2827580da21dc44c8525112a1f5c13a876685c32bec05942cf83b20b260d9819a856302143d68afb05610b1e25384f307220b1c54884fa84ef02cc5a38a2709e60ecc1d8827709f6105c1b14277894e13cc1c886670d1a09da163c6670d1a0bfc11484a7166d0afe3d682b18a4a1eca059c3b1010a02cc24c82b1004213b4528857b086604e41d288ab08221a0412688f285630b1c1588a2c857b13d45e142b18f1e14040428391016612c43c182b1047e04b433486670ce221dc346864705fe0c0c54e8b650f0e0afc1ae8b1707860f1c10f8291057a035c31142bf81660afc3c842b1856228b4163c94901650ac63c7850101660afc1c882b10cce1a3452783910a4a2d4a15fc50711510ac605984f3085a23f2059c0b3010a008425384ed132909de46c82fe84eb214c5e98812816702cc3c741eb883a1cca059c78d016607ac138c4190f1107ae0f580b3010a1e0c1c884fb0cd219bc333867110ee20bc346864711320bfc5b2878b07221a34181806d0f12204c11982310a6620c404e875283d702cc0f5824f88321a1a0f5c78b01660e440f584fb0ce2191c5b286670d1a19bc417866910ee078c44c82ff060608e60368789102608cc1188831112a1d520f5c0850f0502ce05984f307660ec4218836281670214059823903d6102211dcba70f5d08e61d884f3047102ce0f180b30ab6129c2298b9d033502ce05984d909e6155c2298507117902ce0f1856b172220dc2cf409d89ea1a6204cc4d905290216042822306ea021404c84eb049d02661ba84eb0476027404289bb111e155c27a856515fa0b44178831301322aec06381910416304204ec0b306e6187404e81f917b20334530409d89d20274287426385820a841f1809504ad02ce0428223016602142758375049f0b4415f42478e9e2ce43b3423b86ea08ec36d40b386ea13ac168808504462bf444f831314c60d241d88085016609aa11dc4eb010a088c0f182d105e22bf41898914843f09d413883c283e313cc59040b3804e087c04cc2d105e22d1457e408783b2128c2b74085810a0264168808706ea248a043c0850166) (q (ReplayFast.packedGroup 6 0x2c241a180df06890406080803107521e440e88b4f0ada15bc01984dd054a05265848342820300c41d484f30b5e15b445f8790816700c41d480b3182a0f7c5a540b3820200c41b689dd075216bc0598299129a2cfc1a3883f0c51040601883a900be15b41b685a701da279c26d883f098d02ce01883a90b5e017c50e856c80f700c42bb85850f21018e01883a913ba017c09e856c80bb018c4f680631322017401883a903c615b40cd81a509ba018c042807b03620dac1a182790406277c18c85250f5a1d240e3871480f7018c0f181a30336030c29b81be80c7018c03d8a2c813313cc253856880f700c41d489dd0132129c5a5406380ba00c41d481e3067a15b42b784f50932270402fc4dd09b200c41d4836d10b501760188577145a078c01885770b0a217201ac499057900c60428031004200d4276849b132900d60188085066a28b404280310042017c2b98879173e22c424d803501da1384217884917c6042c0008598806b0214018802100be15cc458814a8063021401a805d00c6102424d888b006a017402f808500c6102424d84f30ad200c411980910b3e01ec207409189362092031c03516220214031805d006a00c402f809109ea06f405981d70126040411381c310da0d742948033029219a443b81e70e1607ae48e873a83cf061440241c380661f943fc8669114e1d3c4278719030221fa080c7b30ede00cc3f884fb0cd2229c3a0884f0e1e060442340b380be00d404884f500c607d40f54091806208641568085006a017403182190166017c01882330412089c5628529012608cc35686d50ea600cc3bc814901aa19bc41780910c020e92048c35d08321ab4348814701221cea059c05f006208cc08080850412089c3b38033117e024c0e184d9073a02cc23a89d3046902ce3e687e50ff2199c34681e7101619bc41784190ece1a7c37e81470166260211ac2270fca1fe4333880b08321d9c1b1806d00e61c640818b5901ed070e02f82270ece15c423a80b3161e1cd2059c7e50ff219bc4178419028e1f34333868d03ce0bac3b3877d0d821a7c37e81c3159e0b1c0594233855a25ca10cc06300ba30420f5c571161615b2049c58316d901ee24d84c280c700d403184650ac5018e01a805f17460174042803100c619f40de81010126139c2328a1b07f208842cc855d0f120dc4042867d037a139c080878308ca286c1fc8221042a13d44a7834d14c200a401980ad019201ec07b409380be13d404941bd91ca25ca031c03500be017404280630936040457d84e708ca0fe43f7821509fe19a443b88a70f060b5c1a68a61034a2f120c7c1190249052e0188032812305d411a405d80ba00d2031c82500690176018805d0942306202ec03106de222c019403580ba00d4513405d837a00d402f818f00ba239c2c180630f3a09b4337882f13da021402f88e70b060afc0eb84f50ae211d43ef87e505c2106408b873480c706f402e818f00be239c2c181d709ea15c437381d709ea25b202ec233010a017c01a81bd031e0afc0e8809100ba018c0a585830ada15bc26c84dd092e07ac13a83f883d702144f1834b068602bc15c40638a4a1f6a02ec085006a06f40c782bf012217241ae84b106be19a433786670ce221dc33c882f10161a3432385250ba20b643ce8487153a079c529876100c6017420c808302ea0b3c1b382fd07fe11fc10c845b035a14f2048c1d10062017c36087cd0fbe1f5c04887e50b0607ac2b74091883202420c7c035037a063c516423589fe19a443b8a6f0ce2191c52382d7102217745458273057628020c7c05f046a13cc01881d1031e174a11ac4f30922160c2b44233806a28b20f5c497177106f601a8bed0f21037e0578bac8123149413b8766806b2bec01a805f037a02443ea82350fc607ac0488085006206f427a80350812017c497823503c2306414f82a50fc61f543e584e709be0f740578337100e287c2a78215119608843d0816d045e0aec0368676812306f4018805f012213d441a878c812302445f0409383ea15c2048c085006206f40f080350962017c49784a9051e11d43c484190ff219bc33382eb105e1a34551814701221e0c35786930f16037c4bd823906060b1c08b872281231e243fc866f105e1064258803100be24bc254829f055211d40f084f5096a14440b681930122024c12e83f304ad06f63c781bd12921e320dec1bd0f15079e119824e837b00d404282ed0f0609c40de81e70f121d5413bc4fb0cde0bac23b8aa30cce1a344178853028e204c06f866910ee226413b42ed806a1fbc27f86690cde199c43b82eb105e1a341768899153a17243c486d90eaa106406f8477028e204c4298277823620c413b42ed810a1eac3ac8a410e4d00d6018805f09e600d42bc82b18ada22c4156403597ba00d20a2c457028a12da01ac0350ed5093e1cc82fe83cf14cc3b941bd801e002c493403580be00c401a892f03c2063e2528bb8806b13cc0188085037a07040f28c150aba00d43c785010cce202c0c741c9884a109c392418f831e006418f87550e7a06bc5a4870d00da236a0dec4f300be15c42528bb9006300f404280310042129c27688e28133186c0de4031810a0ac404c803108120ebc51340318562017c127803117421e442948ba10ed500c6042805f056202641278209044e0bb425181e7071e) (ReplayFast.packedGroup 6 0x109c39b44c3815e130a2adc1a3092a113a2acc10510e202bc2ac454588ca21c423385448ab30dd456d855787d2068a2a2c0af034206c43c8410590e202bc0d0803108ca1c5c08284670362069457887910a461fac2a1c5ad0ea10fae44e84fe875b072c164433f85fe0b5c1e383c30cca03fc14885dd0c1e0872170c06d05c10a362388225070a0a3213ac4e3076e084211ac3e507d60eb4165410d8316043419f823504e914ce3f285270c5e00c43de450f8546113a285c4ef085e01344774509863a10dc28f450789de138c4c944c78316143210dc0f507b10846263803113fa28bc108821b1755134e3a4852b0ea1131e26384a993d212a43ef44c7898e138c21d84cf0f1610ec26384e3099e13462988784899f15cc01281d11251133640688bc899307842b586e71592068c0da80b4898f04443f085310f85130e0d281a0821f043c25ac0e70d95043e36580cb021d12a629887c0893f12845c344998ee21dbc3858a230e75115e279888c854f0a9c54d41ff850e138418681ff0a3500d65728457006a239222bc96701162c6a03dc75300f61dba220c56b01ea15a221dc9190eee14d43dd43f788820c82143c46b0872161c270828681971b2c01380cb07ed107e21d8800845708ac38e81810e0a27ec4fc8457093200c45248721083e0b2439a441f845627e44fd871d03021c1424c8031083d126639484570a4e1cd42438a4905921c82243c57909ea19f4427847f87ba15aa115c71d030227ec4fc816f045616442c2841f0e6908ae382810d08ae082c22b847f04561cda23fc52f0e4206cc291873488af075c0e584538e6e14bc390441f8a461cda20ac4f511ce065c4b543c1821a0c641f5410b8a96042c2a443b7876e0f02206c4ef081310bc47743fd83162c521f8c393131d0fa607a811487c71934512854881f72adc599408b875a234202cc17d0116022407d805887bf2e7c2b586e707bb0aac08a43d189da15f428b43cb827205321e0c46510ae19340688028877710bc50d43b7907e25921d9c2a701e600ca1d8c4e5061a164c5ff413b8efe110c09d89310a521fb209dc4e507f2089449987ed075e0dcc09d43af87f20e945a0844c84a713a444841c5838a12143e741c5838a1bfc0d98a050efd071637f87c307260efc16a858b09ce215c3f081c50f4a0ebc39b82530fb21b7c11784230c6a1a2441785210b8e1da2129c42f04a600fa1d7c7a510ae139c27785490fb211ac28441c58dfe1f0c1c9834f05aa162c273843d038a219c39b84ef0ed2189c3ec87e7148219442e08bcd031615120e2c43d116e219c0e28750875323e451482a909550e9622482a508990e8e224844f04fe09a21c7c2ff060a0e4c32b41dd83ba068a1c1c7b5062a13944d988f103161f3c3f3850d0a3a0ae43da831509ca1e9426e838f07060d341ccc2f500ca251a1c7c4dd062a13943ec822f08360aec4d8869d04862c7c10a8c030f850e0e3da87d90f4a197447b87e10c860efc57485a10f860e442f38a7e8133008404c834f0f8508ee11d87a886e314c43ed40e5964a01f407280d2827f00cc24f813e86df19cc4a3423b84760f0a0e2c1c5102a2f32179c2f309b60bea1b5c5230fd50d9e2bf886686c716142a143618a5e14d43c980310f090d7e005800d02c21aaa1aac4ed032e15f414a829780660eb414b41bd837a201c1c181b50a950d2e2cb851e86731194143cb1d07f20a1c2cc433797d61eba089ca5f0ad60aac2b640b7816e044c069428985120bc2108c37304210a064f98280864b087c16b431f823219bc417842108010bf6234854e80eb214420c8913045e265c1d1807485db0ce420242e183ae0592163c4ef086628ca15fc4e50622071a02dc37d00b50ae606b88b8855b0b1433a429f89d20df417a4299861621d203ac0751062101423f85a4851f0dec4c242798f6a0d743f64277802e097a13ac4f1136604345bf833f0076142a139c3e107d2032c08742718b6e13ea136c0310eb61e143de87bb09162c3212ec6e500621c0212bc5270ed200c43ad424f840612ba11cc3f3171908d607980a684670c34554422793de1fb20b1c70b02c61c8210cc4750ae10446295852d0f7502a60398b18814b0c5405480a504a2032c0884209956e152a101c6170d1a1b7a0f3c5970f25071e2ca88a283870d545b041bf864a1f043e6834f0f6506f655b854682bf03cc08ac3b700620eea085c28b07110406018811481b3151c14283ea81af10f418886ce81330efc4fa898e810f00c43b840858ab6157407b406389d2247c59980cd100d017e06c80d702bd01760d283608063018c02e84ed00620ea42be8569010a00842d78bd500bd018e02e8031075215f404280210b5e02641e8803280bf00c402e8aeb075215f4042802101320cd456c85af142e10bc2718b090215017602e8b1100ba040402f806309ba00c41d48bf51822021c2d1406380622fd402f8c11052a02ca02fc0310752017c031856d006600c41b689dd0b4e2bb44f3410180ba2c4402e80310b0a15dc5fa8c1081bf0464210889709f901ee385884d0e75017603d805d13d902ce0cb803280bb04041b7805d00620ea405980330f1607442b684dd00620ea406f414b89ea07842b64101816600c42c2878a8167149403dc07b016628b402e807b016600c41d4810106de00cc20684dd01bf))) (q (ReplayFast.packedGroup 6 0x5763b584650b2205743bf89f706da153453886fa82bb220426c85910886065c0ae409f89ea05a2008c52f0aa228bc4fb8a1905a213a41b980110ee622040d8854f0a8e027c1128b8312ae0f5c14f409f86e613a4168861d14060f4c1878a86802327dc50c852f0aa2004404f41d586e613a40ea409f86e613a451781b10a9e1cec416891a80230efc4fb8a1906e613a416887790aa228bc27c820b05f216e410a876d084a2acc15d866f0cce19c41cd88df0d1a191c4668249060603e4008806d013e06c42a7854704021672105c37309d20b440328b5508d209940eac9b50b3a151a0ccc68d059d00d627a803482f700c451741698aee0a5c159808b0ad905765fd84a112b905062c283c0825b19940034125853e01941b7410994c60662078c24105ad03963e682bb0fc903762af880e819f07543f640a780621322051c35d04e1018e1be806280d700c4035409d81e60372041c7f505de13f203ac0a308ca00543f480750e3206c43e0845f0fca1f5c04186670a5a1fb4346809d0ece05ec4af83910f22161405384750ade07044d140a7863e1cd204ec46503621f0429687ed09ea028c04e83030722272a04ec4650362027437181d70f21027623280150fd2117c3f287d70ff2119403a871900de01c403680150fd206c43e087d710a2028c22f87e508321bf4360869f0cde20bc29687ed013a051c2d2812d0116272a04ec219013a022a051c4650f2211940d880cb0f9a117c00a80750e321f043f287d70106199c34686611632257c03688630ecd020e3fc87e880eb119422f87e5002a1fa43eb81b10f8221c403a87cd0196029c067810701061fe43eb86fd0d3e199c3468b1f10a22c645a9823100da20c405140838f9a1b0434f87b3037e020a051c6710c8e19bc2d8841900ca0c4c1118b4301460bcc39a801102de0d3418f812509660f0a067c4650f21029e232876708ca1e4423280150fd201d422f81b1030a1f343f287d708321f0427d86670d1a19841708b1880ef075c0b4407588ca06c43e087d7002a1fa422f887108a21e440728077061e0c6403a87670a5a1fb42c280f080eb1ecc3f287d7083213ec3eb87a30dfa1b0434f86690cde199c43b882f0d1a01d45a9821706560b5a03bc06d02121f9420c86fd0d82029c39a80cf014605bc0c284fd0ece199c03b8119063e202c0ae85350c01033e39a87e508321d3c0bf84fd0cde0bac067852d0fda16141e082af058212ec45f81411675029e08487e508321e8c11787350032029c0b7818509fa2dac3b340e588ca117c3f287e90832039418c87a3045e249a078c2b308290396438810908ca117c3f287e9083206c43e080e501e213ec333868d0a5a0c0c3f683910b0a12041f282c1000222fc10541bb80ca0dfc09dc22305e503c60b7818509fa1d9c39a866702322bd2072c7e90f46265c2e086710ff21f92065c7c107261f3205fc5230f8502de2978770802b11940d880150cc10296297813b0e761d4c3b8835712b101fe60d8032802b00540d884ed09c6231a00ac07f019606c4438846508be00540528315016e02fc0728515130d039627181b108ce11941b380f0817f095405f40b789da17e2052c4ed09c6137c22f80cb08ca138c03f8295002a13b40d88871014a0fb417282e90a3a062405f825516ae06ec072816d03d202da052c4e300fe0a5400a8019019621c411e80650312029211ec07f002a0fbc11e42958afe217a12ac4a3094207d40198645015702ac0d1423d88be032c27684e30362119c23283670a2e02fc07884a309421574019816d114a1912078c44f04d20a8c49784c2817f1f943eb87c10e6a1f343d1824f0e31005600a843d0622088c00b829a80ff032c27684e3036221c4233845f052a15fc03f843d05720c44111818d00ca0bec00080c503420a7412a85bf047a0aa4227407f88ca21c40d882950afe0eac00c80bf0142130c310807f01e2068a05fc46510e206c414a857f019202fc0d084c38c8a1e421d5c7810f121c34391848d0ea90a5606584ed0362119422f85130e060a545cf856b072211d41ee80ef0756068c32240a180ca0c5405043ab8fae1d9c39a87a3045e0464176429589da130c14a81db075600ca261c1b108ca1e4432284ed143a0eae250850f0ad1032e276857d06820a5c06543a7821208d214bc2b303d20a5a065c36b06820d542be84ed036221c4233845f02260e9c18d804d0196159c134844e874f0d040e083550afa13b4583838d862e2fba1b5c4ed0afa0d040f281e3052d0d062be84ed173e15ac251808a853b0b3414e8a5f129509e613c87ce86770d7448e4205942a1c820eac47b03aa1f320eec7ed0f9a1f5c5f981d58f4617bc60541b1806211940828bf882a7228421384fa827714bc38540ad91aa13fa034c06909c621c42338153015a08cc01084ef085e137c1a08205027501a6584806909ba0b4401081b1068e11144ca41b187560e9c19d813b871a00ca034c4e3161221c41a484450c32008431e8233020a00c42328069061a08e450c813a820b21c40578105066a138c2ac863d04662aec0d04105820a21c4057803108be0dac1d583a7006606840ee81a503621f9c3f587510ed2158459c41b190e202bc23381a1036211940ea436b806215141b585590a8a00c4232845f10e2114426185230fce1f3c13c82710ac3) (q (ReplayFast.packedGroup 6 0x1e4a013c793007e0b543f38211120e1fb40be80270132062c3d2831509ca1f3c28687d9054a137a04cc5050705009e10880270ed200fc3a8873702e21e943f38429062a13945ff8a0709ba13bc3ec8015023208bc1f982f700ae0554224864f0be100fe0be87cf0f4a062401f87e7042202640f587cf0f4a1f9c04c859b0a1500fe01f82a883131ed40e281890fd9026604c87b4804f1e940be87cf03d21ed401385210fce0264278840883130d2c499402783d21ed43d2817d0f9e009c3f38189013302643ec418982fa07a4013821103120bec0f587ec85f714dc2cd8506804f13c401382a9850e1fb4010864883d31e4c2788197085e28442ca87e7062a0aa40be87cf0f4a1f640f482a585a22a0c113898e83d313944e141e780c21d420bec0190fce05f43a88439076105f60be80190fce164c3a884e308722ffa0bec7b500320bec3d2873706361c6c0f387d90042108c08687c30ea21f9c14387ed045e05f43c941e785f600643f3803f89de009e21988ee8033079c1088019061a0dfc2718a0f09e2145c11c803f002a09a41868027044a0dec0f440198f260bec3d287b500321c6c39b8211054a1fb4271837f10ce10bc3ec8021045e1f0c3a8817d86ae061c278817d1582247403b8625116a1a341ed437f85f61e9400c871b0e6e10a4086840d0fb104363b48073045e0464569401989c60bec00c831b141e1e4c0c5810d0a350a962718589076d09a6224844d054a09a201bc4e3165a00dc12a8020806f0c5c27185170a3e00ec01b852d0f090dae41d802086c7256c0cd4355807a00e41de434b866a19821a0c52f00ed0bee3a887930b2e293206bc0d704aa0bec45b859a86571f9c4a187ce80e301c403785a486070854482416783a6059a17dc01714f1065e0c4819685df062c0cb42e98b160632170c8410fb10b6e2948076857b139418682390a390aa62708ad0853f292403b42978856060c27e420989ce0822139c39314ae2c62128c4e7112101fe045807e847b0cd403b410f8bf6209a01dc03b09c615f408784ed0552146c0c5803109a100ee271857d021e0aa401d84ed0a36062c3c5403b89c615f40878a0f09da0aa428d818b07a210f401f829f06d60d0400a8113142600ea0f4c06704a1043e08783550421043e15484e307a210f42be803f09da0a7c0f4836b06820a5c00a8a5f1426022c08741e9857a0aa427183d1087a105c2be803f09da0a7c3c68781152a1e2c386872308ee08bc3288013134e17044328391126e0abc3aa827300721b9c0f4823c857b15f4154803f0f1100ee0458033007612d209ec13d1669078e2b5856903c6022a159c95d08820af401942a985660aa2165c8ff05950aa6154857d052e0842154c21105520c6c1aa81c107190ace18b857d0566141a0bbcc010e0e05dc39c42b38a2a13b447742a98682084214ac593061a147a138c5810cfe022c2b4423d811615ba059c583092207444ea405b8b1a016a052c20d02cd021e2c28363016501de271816900ee162c3b54077814a021c3a98077086e219c3b54219886e13bc4bf8a0a814b01dc21780a483ff061c1a5408780ee10bc043416385460fa2043c1630ede07fc38580870e76247431685f5173507fe03b84ef03fe1df41fe876a83ff14dc0b4416382c61daa0dbc58903fd058e0db807709de10bc10b8163002e23bc21783110446096c12f82370539085e272830d110d06de03b842f09de0afc477416380ee0c54263876a810f058c04385970ed5021e03b80870ede058c186803e82c706dc0b1877e836f1dcc043876f09ca0d34018877106a61df42b9864d0a9606dc3b5420b89ca0c4450541638ed6021c3b781630efa162c272834d103e28e20b1c0870ede1dcc1a9877105a2139440e8076810f0b5404383bf069e2ddc0b1877083d713841dd41638dfe1daa011c2db00460222043c077085e1dcc04380a580ee13bc477408780ee0c5c3b58597007d01de3b5816300ee10f404380210ede138c0f5831711d60f44555877d014a1dfa0f5c163010e00843ba877303d605bc0c3875309321c84312880b047907ae0438077087a00843b884e3034e09c20b1c077087a1dac4d982170ee501de3b5876d010e1dbc01087710eea01dc3bc8287087214843be875306ae058c4d9873f0e1608bc182863110ee07aa0b1c0870ee6085c1908773042e01dc3bc85210872138c4808b0480ef021c27180770ee6085c1058321052a058a03bc4e30b2e01dc0b1818b0636086428d41638ea6058c3ba40778eea1db4117808700421dc427881870552273c18280770efd0aa62cb87750eda106c258808700421dc431a882f15c60a5c138c52d0efd058e3b6870b0e42004c117841b0daa1ab408c81770da624dc0b185d70c6a226c3008a5c810f1dd439082710ed600140c385210ee60ae43bc82170e16021c3b6429789e20a5c1a0429f89c622b214ecb8b1185021e105824f010d09c6138820b0ed509c6138857302d109c613886590ed509c612a876d0e421d4c3ba848d0e15095606b851284830c54478423d82321cfc0b042198032043210bc217050e05a210bc7750ef2085c3b780210ee20d3c4fb877f09da22dc1f8876c842f1964105c77f11f61df429686ff0ee1065e27283150a3902ce04584f3116202ca0aec16902ba05ee0bd843a82d31df45fc80310c89) (ReplayFast.packedGroup 6 0x107401f89b1137d00fe29b80ad007e0c4418e831702921b8401086c5037e26f4321403f81721bd421e84e3005600b400e802f0036007c0568053083a011c02480430bca197425d84b908a2084423d8701006200fa021c043024e1b440b78bda8173138c36c802b005a0074017801b003e02b402986cd01721b7421186ed005600b400e802f0036007c05680530db21b3405c86dd0846187c2da80430a421b42021c02b005a0074017801b003e02b40298047008605c40c740b9805600b400e802f0036007c05680530086011421f8b03065e1b1460086d100e6046405c41498dd214dc0228049039a0c441e68031037d02b60a486f9015a10320a4c0ad0dba10ac0e140ad803a00bc00f802d003600ac0bb869b0292212c00e802f003e00b400d802b02ee1a6c0238049046e02b437a82110df2109c0a9865d09f612e433784790b621c04279812702de05e436881670db10526279852b0e0102b611b822903ce05dc20f826b0306137427784f309ee1be438086d102f202b41c883a107361b940a486e8830705dc0c182110df101061058a7d097a01020c1c1e903060d943804183844e0c2c18986e90d8a0e6c5048183115e13fa113c5f305a214b437241e982ee08dc0f3841f04d610c437081e90dfa11ac1fc82150d9a05fc01482370452092c1b28701015a0fac1c883a1069a0a0c37241e986ca148c38041e782ee139c37e801d005e007c016801b0056149434d41cd8dd21c041cd8b64830329f424d809882ef05dc37a845f048105de36681cd0dfa06040bb86f909de103c24d8523004d05de0bf842702ee18ea0e6c18109ce0ce436c858b0b1e1be437a842703871b340bf819d82ee13f20c0c4310dba10bc37c84170d9a05fc37c898302ef19bc2d8812682e714b435a413183620d2a094c86b052d040e469810182fe08aa07bc56b091e12840af40dd82ee1c7c0b9870481b71e14290875a817716441c34007800e182410e40b99276058204ec2b5072a0f0a037c1c300de0372009c09d002602e422888c30552198205cc7ed013a2a7c3f3879301761fb422d87cf0fd61ed43a882790d42036c05c82f70cce19c434686470265036e0308181079d02ee3f6845103d202ec33080f7039a206a05dc1cf15e627d205cc0a30cd20bda051c87714dd004e3f587cf0f4a1f9c559866f11be0aec212809d0fda2a7c0518215049219c4323845b08b21c0435080b90a7625841e680db017616a42f0801301fd02e63f3809d0fda2a7c05182150fd61e9421280b90a721ed205cc7ed013a2a7c3f387eb0f4a028c21282250f261fac3a88a7f167224943b440a38fd61e9421287ed08b6116422880a30a76089c13c84eb05a20fe40808a690ed22ce43a840a38f9e1fac3d28ab30ce2191c33488770576258405183cc8027004c39b40a387221fb449986610146179c3da40a381b61c0435082d9017216a42f081e701fd02763f687930fd61f9c3e787010d421b0c12182d506ae1ed404e87a5084a0aec4b08ab301460c0c334866f0ce204a443b82eb0c8e0cac14983cd0262036c05d819c813b1fb43f582f70cd221dc33c85270a7a0b1c3e18933133606940d88751176e247438d809d01ef00cc133844c813b027408180b1039e274407b43578fda192416a8357036227f21abc4eb04861fb43f587e70f9e1c04361834b0f4a109415d852512c213ec18183f90cde19c408082eb0c8e0fec39b832b05260f340a180db08690d2e15488c285ab090c113827909d60b543d282a9152606c4487827909d6090c1a6822705a20bc416a87a506262bf413f8a630cd50c6e535811506850c0e27d886f09750b5611387eb0fce109427d866f05d60cac23a82fb13f9090e3f587e70f9e085416a822704f20fcc11187a5084a0aec27d866f05d6237c1958243045211d417d841105c10bee0d8844885ab08543f587e705f60b543da42fb8fda1f9c3f5899b0f9e149c3e1893304461e944b083910bcd0bde2b084fa85ab15844a742c78a4e1f0c4cd82a903620fe2154c431020108f6406823c854b00042f6423d8a8e1bac2a541eb89ce22f20f4c5290efd0716330833517f10626162822104bd04360c484e309de043419a88c68313084421e84e3002a008401f417d88ca0eba086c0770a5e009a01bc43d0b1223ac01b403f87f208841344027804e10f42718211007e2a2419c403f804e10f4271803f042204341fc822102fa02643f6852900ee0cd4134410d842211940d88660813310f406b8465118500fe3a882870fda138c013817d0e6e1e4c01f852116060c443b48c010e361ed413c806115ba292c4fa81ab047900fe21f859517fd009e01381890f25009e10880270fda241c3c9402789ca1cdc013871b0f4a05f43e781c508a200fc30b868d01321f9c214840d0fb21b7c0868aaf0f8500fe27280270e3605f43e787a50e6e00fc3f38429057612bc0f48a3c807f1cdc3d280270e36004c01f82a4838b14dc27287370f4a009c38d801302fa071442c81eb007e117c152cc1f042a091421187d90483122422441eb8f9e1f9c21482bb0cb612bc51e81b103d30c0c3ec41c58a6e1e940be87cf0e6e198c04c87e70852196c4a181b1135902662728737004e1c6c3d2845f183e0894224826909120b443ec89c30846043201fc229045e0b1c3ec4027807e009c27284390482)))) (q (q (ReplayFast.packedGroup 6 0x1d6c06d817702e105ce06e87b9009a1e5c087803b0f6e2f9c3dd81190eb6036c33e81718f7a192c3e0411981ba00b6016874281bb0134206402d809a1e5c08787290f720464211802d002a2f9c1c8822f135a0bb2016c4a9009a043c27c840d00590136087801909c60954026843d0e220d9c3a1875b01ba09d43d3803b00321f040df88c915ba06ac1c88c2700ed043e27c8027021e04de05f87c0821f05cc05b402d8f7200b439487bf050e138401d83b70f7605dc3ad8171021e070409b417780760a1c0eb813682e71efc27084cf004e05cc29587ba82e713841db41698a6e1984322852703c21d6c0e0801909e61efc3dc8167961e1ca201ec03d007204520abc7bf0a621f720a9c6fb14c1052638883930e2504de00c83de824f00640db4047808e195422e410f821e2902060c223057210f414d80c105e504962bc81d711ce121c41186068247203417940d789ee23ba060c09b002d02e600c8181042e1e42059c06705f102b65af85ac811327e43998bd10ec9006627680190112198204cc0d70219022600c84ed004e14b410884d90f0a162c1db406f80de1cd203fc4dd09b219cc144802880df1e8c24687188037006c0374071803627fa002c005003601c202cc01b00b101ae00d8005086901a600d898080a7006c0914049800a006c2e540478036170a021c0050036180200cc4ef09b201ac0238b8d0032010c4be830d0466030426e84d906dd010e023804309b213bc00c84dd0f3201ac5c6823309da009c034822501c611242568bb70681010e27784d900d62e3403482250085011e02384ef09b201ac276802706ea014c024897d044a00a4057834080a70fd402384ef09b201ac1ba84dd15fa0bc418a8a6306922b6c13f826a8093137426c815707f1011e27784d900d613740d8837516260c6c132802909da0a7c2f380af0aad010e26e8bb104d100fe117868e806f0aac1de401986d201aa007c34d12c1003601b81688017148c12b4005801600fc00284ff0d7d002e00280430d7d00262128942800b011c00c86b9000a1ac421b84ef0012002c2eb86af001a0c5c10b89b30d4e1aa40ff86b30d4a3004558400d8d5e189400c86b9000a1ac435b800d006215fc35a86a904161acc51186a503161422006c6a90d6e1b0c1cd86af00321ae400286b1086e13bc007800d05fe18e42ff81c5162a21a40b7835e801b1adc361839b00321ae400286b1086e13bc006800f09ca082c15f831105de162c10c86a50cda1aaa002c0490d8601fc11f800b001e1a9c21480050d6e0e6c5408a0c800b014c00c86b9000a1a942778aad0d5d001602486c300a6139400c86b909de0024005800f000a0e841cd86b50d6e2e34119821500ae0264122861f0b8a02240b782bc8133026403f40058d52003c029800d0cda1aac05686b7000a1aba056c00f00160c1c31a88df00fe08fc056404980fe08fc005800f006200ec35a86b700920c0431a88df015b283404cc4290d4d01fe00c86b90d7a0a1c360807f0d861abc05985290d5901fe35e82870a461b02029c0530d4a1abc0c580190d7210bc27184ef162a069c0e24053847e006435c808100a605bc28685070642165c35740538d661aa4004800b00c202242eb80478d1a2a72021c6a702fe1aa200cc0190d6a002c007804300920c24318887700a61b0c01d86b7008e138c353841d08461af43588bc112221a943598a230d51014e00c817280930e841c9802700761ada023c00d0016003c569404589d223a200cc01900871afc005800f124e1084353401980621b0c00c83fb001a0024007802105a2010c1868b8d06d2085402286bd08f6011c202865110b2227c12286b0808f106c44f86b0808b01144d986ae808b008418684e50b26145c27886ab052a05bc1198057001a002400589390d49010e1fd802109ca00c436180190d6e0e6c0218635105e011435e80470d4a0124355832f0d5d0126006800f0cda1aa2023c4e5062a23c43574045801a003c23d8406808700c436186b70736002c00783068033010c35f8417001a003c21c843d0d7a006435b8a0d0c2e2114201401980861afc21c86bd082e0034007803b003211ec20286510b822a72021c6a9082e010c0bf86a6808713f401fc963153900de32285350f8100be230858f163a215c37d827d12c900b63de82870f7d006e00d86c8805704dc2a9401f861e13ac092401d8b0209c433f849700fd006e36680370df205fc015802d003a00bc00d801f015a014c210819c806f00fc37e80370dd21624056836b0dca00ec2968700806f00fc37e80370dca1bfc36c4037806e1b74015802d003a00bc00d801f015a014c01f86fd050e1bd420e82030dd900de01f86fd00861c042b9803104ba00dc374802b005a0074017801b003e02b402982870dea10742708047008a012404c8475042221e41c880b90dc20d3c1e4845107c620fc22540b9807e1bf402187010ae6095204cc03f0dfa010c380857304ba00dc374802b005a0074017801b003e02b402982870dea107455186630c8e012412a83310dc1010e01b803f0dfa0a1c2a8810d0132084201bc03f006e1bf201fc6cd01721bd4015802d003a00bc00d801f015a014c20e8047009200fc36e80430c86197425c847b0e02097401d86e906a62ba2021c0b90dea00ac016801d005e006c00f80ad00a6) (q (ReplayFast.packedGroup 6 0x52c49784a5006614440b680eb116608043c24037806e1e1200ec01d112100de01d8041092a00e401d8041006e03bc06c88930cc100e6020803b077e154404584a30f76149401c404180ca00ec02487c3005a1efc02087bd00c61ee43fa84850f8214a43b884750b0a052c3ad831f0e51018e02480870f8501262428640807700ec3de8041890a01043e0403b807627a4031802d0f7e1d0c02482b70cd2040c3b8404980ca0122037c4f50565018e01687bf0e86018c03784850cc1012601680490f7d01be03781d103b607643b88033090a161401687bf0e861f04081866900e601f426a841709f901f601687bf00921ef2039c02d0f7e0b0c16087bd0f2e109427e406f80de0f2c09c82c3099613140198381039e18fc3e0406f879604e4037808b00e6072c06c407380de04e404580f5077a07cc128866080df07ec0fe83e7156e1f0405f81d10c7d019601687bf0e86018e0bf872880a315dc27a809f03c6029c2b684a70115012631d8728808301043224039807200c43db8785007712143e040398f9e1e4c24287ec8047002c11f87b50ed21c6c039875100c2009c3f589f107f62314405868d03ee058455f8bcd16620c1407080490bc6184c10e8213023a008c09088d6801710c4005892d062625d42758223118600e402885e908be0d9401d8063054a0be2031ca6301c6068201cc00b007207c4218800b125a230c01c822309d6203417c846508e20c4c4ba80e314c6068401dca3b14fd00e6218800b125a0c4c00b84eb0446230c01c86d7159a02ca01cc431001624b418889750446230c27581310072104411b83a28073127426f8b8b08160962005c2230862230c26e82d1153200ec031800b02460bcc33986d705160e2c24d8064801710c416888c3062201bc232815706220c2c21884dd082600e4044831304520b44042875d00161a341c7406f85a21374037807c810b0b4427f86670d1a0bfc1828073029101f6168866080c713742188a9905a2018c46140658ce600040628a490342302201cc4dd08622a6416888c30072018e2358489095100e6052803b09ba10c40f782d11186018c00b806506220c2c0c981d302da01f44528039001a119409283a880cb13ac111843102460bcc33980da80c700ec26e822308622a640f788c3032e0c4c09182f30ce61b5c000849b06c62a842918012807713742188a9903de230c1718063007602140328b7d10e207d41ea40858862230c26e84eb04462a641718063007602941738413045207bc00b806714c6097c06681a1053a02140938ae703250216566849b010a0b6c00a408582de064c55381d302da01b45804063844617a425f806504ed00ee17184dd044610c4461803b007e11c405c801714c62b84044808503461214031873d00ae2a9c0aa88330a0100ee171843109d6088c16888c30076036c060801680770b8c21888c3015600ec04c82b9012a063404d8097011e028443840ab89ba10c454c8aef03de0b44461808501ba02542338871027e038c03280c70156064455082071769025617184dd09d6088c2188a9903de0b4446184ab159a243c1aa80670312025414740dd886201be03784a8810b0b8c17384eb044610c454c81ef05a2230c10d83d9010a097c00b803f0183019443884a8810b039c076813d08ea022422882af11fe12fc16680e307ca068404281ed15ce2a845538a591212114a052c43109ee0292005c00b0eca199c06e80c10ead0376333800b0eca0c4c3848ad70e3d033e29887608197237404540c18e3e10ac27d400b8182002c3b340c18eaa162c13a40b98c6e0ba4105404f89ea11fc473404d89d2203431940418a6e19844f485810916037200ec4d9003900fe4038065024500862968026802b1e4400a8661007e1f5c0108019009a013c02088ee807f008400c804d009e0bbc02080150172148401f40b9819e1f92027c041002a10e421781dd0fc9013600c8239042d0086020801908120082020c015021a013421e804101720842026c015003201343c8818711720712026c019009a22dc3c8404d8ece10f427180150e321e44026899d01320c4401087b30182013a04cc4e3087a013400c81c70131013600c8597165d00560268767026e0052060c34d037e0c44060404d89c601341b3879080df126c20740158062013400a803b0032138c28b8311063a032c0df87b30e32013e56e874e809b10f400ac0150872005400c8791117600542bd80190fae138c28c832f031600fe0378766802b05043c8857f0316005428387d6802b00c43c886590f661e8c01d87cd037e062c2bf80e500320fec27185eb01962d4c31a869d007e20bc3218057009e0f145f3801501f20134155815f07ed050601d87cd0f461c6439a87e5006200b4206824f0fad04de2bf8790823311b40d4410f803226ba023c12b008d036650289f70efd02ee0fc80bb120e13a423283f9044a0754134407f8a8213a41be80cd00520364142807f00ce0f8407480cd0052050404a81b9055a078c37989ea81ef048c02b82e70ff606940a740dd8cc212a40f18169056d00b601687850b1615fc09b40db87f2097c06d88ff08e5036e1fc825f04b6119c53b402d805a1e12026c56b02c6111a016c10f01ba05cc02680db005a1d6a06dc0190076075c07b404d81ba1ee40268797021e00ec3db87bb0232) (ReplayFast.packedGroup 6 0x50c002405980b214ac3ec40598202016424180e080b3020c33885d9000619bc41782eb0a561f3c39b87e70e360094210807d028e12dc08b8005023e016206dc0db004d038617087e681bf136c59e40dd914a05b2068c0d1085a046401440b7816e20da052c1eb0a92029446540db8a5600ca065c0b1019501ce039895481b3026c2758a6305f20bd411180308197029401440c7816a2d4400740c5946e278c5c480b281870724398842b0f3d01e62bb84f3019615b202ac291043a184430a85db0baa01e402a832d0a6209bc13040c18e7a00342bc84e7017e01743a440bf8a62006203fc4850019011603f8044812f0a8c04b401d83c2007205cc329071102de19482d2801f0d2400740b58686003a059c345001d02c61bc800e815f02bc00740ab8162003a053c373001d02961bb800e81470db400740a184ce003a04fc265001d026e168800e80ff01fc48f409982f2037a04bc31904c5025655a8026812713a41cc404f83ae013a028c42b025100163458004803b0074028408f862606ea045c4e709990226273898c810f139c319405b89d2016a037c57700dd00d62ba8034810b139c0de40538e56014a036c22b00d901f620c8400802b00540444013802a004a03bc015154d01d600a898a80e700540c9406d802a1cca029c0150f95012e00a878e807300542ce4037802a0c8a019c0150fb900c600a8326801b0034254803113f900360198661006e003424f81e50072068a01dc40107fe046c0294039802a00cc006800f0a4e198401b849f03ca1fa4075819b034a012c27a8767007200ea025c0150066198401b800d001e149c24d849f03ca066c0d287d70fd2122c299841902da091a01cc015073a1fa201bc033001e149c330844f07460a84224804b00e900ce019803117f202bc082896880670bec0188bf9006e099c22281a30342284c40481a50066077c00a8a3f006200e43f4803b8b5a1d3a01cc015147e148c2a18026806f00c45fc8037068e113400081a0806f00c42ad8bf8804305341074015802a01dc27c85350a5e003c0188026803300c400740158422006400a8021066a149c007402d8f060d3c3c3401980420cd427080188043043c168803b006e00b40104037821e0b4401d8527002900b627285730479006600c88c6804f009c3f5402b89d208f2012c41908fa135a007c785001e1f044f4802b0f72009400787c10a521dc433081d112e5009600787c1004a03bc07a852903461dc2012c03700561ee41da811509e600ac5ca87b8801f003c01b83b500561ee42798579004a07042b583dd01aa115c3de802d0f7e1d0c3db80390eb605d427f86710c8e199c346866910ee01b4020803d0f4e0d344af8a6f00e5009601b802b0f72003c1da84f3004a076c5ca8114804b1ca401687bf0e8600dc3db802b0f72003c1da80390eb605d427f8667101606bc33886470d1a19bc175866910ee13cc2bc806d0d2a115c2b58b290f7a11d43dd8427028a010401e87a7069a29bc099400f80561ee400780630f860eb405b400f80561ee403187c30eb614bc3b8800f004a073c2498a670221003e01587b900c61f0c297877103661ef429587bb00fa01b401587b9005a1efc01b87b700162984007879680fb01b401687bf0e8600ac3dc817509fe199c03187c30a561eec3388647006e1edc0cc868d0cd221dc297877103661e9c4af8a6f14c20d34039c961067d009601587b900c61f0c01b852f0ee211bc012406d80561ee401b839113ea018e2bc8b4709e60ac2015c02d0f7e018c01581c10396059c3ad402589ce163c0d9810b033e0092015c02b0f820b24031c06300561f040bd80658af2139c02ec46510ae1bec41f844c8083203401ec4e70af22182015c63f007a00ac3d3403d807a1ef4016803700ca14dc3df87430f6e1a5427f835d0cd2199c3388877114e028c3468647008219842548525067609b40e880930722054416783c7035a01c2020c02d0f7e019401b87b709fe19c4323866910ee0d7401e87bd0a6e198425482d703a2024c1c8821e807b1d0c01e81a50a4624ac3e1403d805a1efc032883c805700ac4f4403b805612a401587bb007614ac3e1403b8f0a00ec17382df05ca048a01dc57909b62182015c02b00821f04015806d0a521dc40e887848057198403187c300da070401d87b9006e00b4274823d00e6199c439880b0d1a01f43ad803d00ba2a0c01582fe80bb00b401b806d00c613a411e807d0eb600f4274802d0f7e119440687fb0e86276402e407d8396077c2ce8977104901ce274802d0f7e13ec20b817c80db01cc03e806d0ee101f6039803b0f7200b43df82b70336127c24581a5114a1ef420c8743167222543ad407389d600ec3e180730ee20adc0cd81a3018602d4438826916ba089453a84c1099a148c3e04073806e2922036c52900821f02031c9f70f8501060fc8784807700ec24d8041089e00ec24d82a107450106025803b8cc200b43df80370f6e1f0c01d81c1008213fc33388730736154c024c4751049010601687bf006e05bc01e875b09ee25140b5820d150601b420b89c4807b00b43df81790e5100ee3e185230f8200b401b80b709d20adc11e84890592167201cc039006e13cc01e803b02da03cc1d98941153500ee01c81f50ace0a9a01cc0390ee21e1433e85290f8100e6279833d03c2))) (q (ReplayFast.packedGroup 6 0x1f62002c0030ed21d4400787cf0e36245c3348667114e1a345cd87b501520012004c2cf07261a843d280e505761b7c05e88cd06a2019c09580708007007c004801f001e000c34188a1005a2924102873a8007007400f852d0006003c000802d14921cec39081010c76199c3468b730a5600945bc8c0508ca004a012c47b030a154c0e0890302c9004e0c2801303a62f1a00ec01f001e00b400e401f8a5a000c0078015003e13fc33488a716f6032c3a5801509ce00040d98075100e041c057882b01a5007e00f8a3b0a5a032c00081b3001e007c00a852d0006139c03a88070a56041c05787490e5e034c315863a803f14b400d8b7b0a5a006c00a800f14921c8439d863b0cd2229c4b880cb14c1006e27380cb003500762978772800b029c0008a610df6027c4b24003800a000c004c02d16f500160018005005a28ea002c00f000a000c232802d003a292457f84ff0e761dcc385872100c219a43378671084e21dc17585d90012007c530834d0b65007e2738001034a1bec11080a080131c84213873b00c21a442218537104a1db423a808d0576002401280fd008d004638987450b661ea2002c003001e14b400880a7000203643024003800627c427f8669114e001400f402980aa1d6200fc52b00521eb2002c003001e29244f884ff0cd2229c29680cb09ce298400d81a500f5000e0008005003e000c269401f800a003c27380310a5a026c053801f05e90016007800108ca00ac22483b90a5a026c05380048057000405d800f086200c4296802b014e03140a9402d875a0002015c4e9014e006a014c0150a561c5443f8748803700040d9801b05f90076199806c801f1214000c04b003a00640008bcb005500060008755003a13d400c800f016d0006007801d018227ec01483bf09fe00643c1802d0ce2191c3c6809d148e00043c486671016017c02284ff0032065434986670d1a202c337882f08322c7c1188069008600ea014c01d00321e1c2bb808501590006273801d000200a4044400180020fec00e89fb003213fc33486670ce221dc3468647009a1e1c003878c80bf0e5c02f83c68003139c00e857704120004014c0d1010d000600e80790aee021410481a509e600a408980c113f6139c07d88070002032440b866909fa105c10d83e507ce0b2c1268412800f0d3c04e82d707262c7c574866500b6001a033c13500d501563d587270f5e0cdc0974039869e0b5c16c8393163e2c6419882730cca03c402a402980de01e425281f4803b1e4c296801d149200e45d5876b08c200a403e88cb0341016e1ad832480b314c43f0404d801e1e0a01cc0390ed600745244039803a00e43c984e7009a14b4052404d803a00e40f5880701ce02c201fc4e703d602940588806806b0d64536401d8f262e045d5852d08ca139c00e844d013e232a00ec0a30a9d003e02589fb001e0074005804d0f121e343fa803508ca2064391844908ea155424f855d007e1d5406e804586c21daa01fc00b063e1e2200ec01d0f0e003c00c89fb0f0213fc333868d007e1b7c3c4403f801e024401ac00f003200ae298878a801f1e4c5c087930a5a007404d8bab014e13a4015803908c2153c465809f001e00a602c80ab12ed007e0188a63018e0bc200ec37d003e00fc01a891f003a15dc4868029019a0324022830b0446048a022c90d09ea08d41878072807f016c00f837d007e0c2c02284dd04460bcc033808f17b200a4162828d16fa025c4ad406780ce011614c803f809600fc0088792807f01fc1878045003e0df44fd80c301de1d4401f80d7012a1194530844d01ee09ec465403f807e0fcc07b403f87da00fa03fc04500cf007c26e8072808b1e4c008837d01da13a400f8a6906fa019c03f846514c2232c112804505f101fe296809480cf022c1be84e9016a29843fd807f016501161be87fb036a019a00fc37d003e021c00f837d01260c2c022813a8127024c02540ad8a6a0572049c01f0aee13a41be8b3301260c3c4038471074d024e00f80c1123e0694056401f8096007c071830f002a13a414c8223011e201c075401f803e038c187837d08d6037c049401f8096038c187801506fa13a45d5844314c2069400f87510f4a1f9c212814f00ae038417a401f81c6007c077c52d013503b6187809281d7056c07b873c80b7016c129817a81c7038c073c52d0f25038e1be8bab14c202d45fb40b3813602cc06383d2816b026c1be84e9119602d441f85fd14ca003a062c38509d2026c06280e305e9039628186670d1a14b43d2822d073e0bfa062c4e90136031417a40c7801e28dc05940c589d2026c06380c505e1038e04f80c681c31f8426d88810f2502d604d80b514c6003c059827b07a502d604d82f505f20f5c13d80b481430fe420b814e8107029c04d84e9101200c417a8a6301660a8c007407f815e201a03ec09f089901660578462804b0d6c54682dc80271274009401b815e0682009c0a1088d001653080b5013e1bea001c00b09d6036c080800508a201fc27f866f0cce19c4175882f0d1a17643238003004a006c4d48012803711442958a7f0f9e1cdc3f387d90e36038403a8421028a11540a380a716320e4c00d40258fc22de4296800d014e01d2002c0db001601fc08084ff0cde0bac41780590fc21f6c3e887150f8e1cbc5a684190736051c01284b7138a) (q (ReplayFast.packedGroup 4 0x15e40eb84f5009e15ac03286e6800f000c0608001090a001408084ff0ce2191c333868d101619a44538877008200f41a685790032001c0058029006a288c06783930011002e00180c1020200042bc8a3480130b5c4b0805b078e017c07f85df0c1604b2003c8a7146a14c43e340058006000401e834d090a0104060857900322d1c031800502b2075c02780d501d200840c28007006e005c08083fb09fe19a4333867110ee173c346864700720e4411d82ff086208a4140400780a60042002c003012200641b8801509fe000c00c8001008212140488ac70ce2191c333868d0cd221dc1fd80070a621eb2001c0050006003c0168a7e800b139c0018751001e1f9c00080150012001439b8a7f0c7606cc33488a702aa015c00580cb0a9d002e01f80010366201c29f8107015e034a002c003000a0162004c003000a1f843b48751001e1f3c3f3871b122e19a433788a7105e002439b8a7f14821f6401187a50576014410a800b17361ed2005c0010366139c053809b0106042417c4009801e000c3e787510e36245c333868d01521da2002c4e70006003c000846514fe006c03a800512ca09f41d280b91012067a002c0030fce003c00a87370c7619c432386670d1a202c33782eb14fe006c21380050102110c3b487cf104a002423a800b0132) (ReplayFast.packedGroup 2 0xd00060004002800700ca00ca003c0bf000b000c0008027000e00bc2968004800f036c001c0030002163c273846b000e05ec27380010b1e0172003c9c900010016001801b00ed000e0018019000a002400387310fa61d8c298809900921f6a004c001090a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h58 h61 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1626,(R (R Z2616 u49 49) u59 59),Z3610⟩,⟨Z527,(R u70 Z1944 70),Z2815,Z3881⟩,⟨Z769,(R (R u43 (R Z2192 u41 41) 43) u44 44),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4013⟩,⟨Z1391,Z2369,Z3298,(R Z4090 u32 32)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u114 Z1731 114),Z2656,Z3663⟩,⟨Z575,(R u71 Z1997 71),Z2846,Z3937⟩,⟨Z961,(R Z2271 u107 107),Z3104,(R Z4034 u84 84)⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),(R u43 Z2394 43),Z3317,Z4110⟩⟩,⟨⟨Z315,Z1800,(R Z2698 u84 84),Z3758⟩,⟨(R u70 Z664 70),Z2042,Z2890,Z3975⟩,⟨Z1163,Z2320,Z3199,(R Z4052 u90 90)⟩,⟨Z1534,Z2437,Z3376,Z4138⟩⟩,⟨⟨Z437,(R Z1875 u5 5),Z2781,Z3830⟩,⟨(R u7 Z706 7),Z2145,(R u121 Z2973 121),Z3993⟩,⟨(R (R Z1346 u25 25) u59 59),Z2343,Z3254,Z4072⟩,⟨Z1573,Z2482,Z3472,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1635,Z2625,Z3632⟩,⟨(R Z551 u44 44),(R u70 Z1950 70),Z2833,Z3903⟩,⟨Z778,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3085,Z4017⟩,⟨Z1411,Z2377,Z3302,(R Z4096 u32 32)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z1746,Z2666,Z3710⟩,⟨Z579,(R u71 Z2003 71),Z2855,(R Z3947 u90 90)⟩,⟨(R u6 Z1071 6),Z2276,(R u61 (R u57 Z3112 57) 61),(R Z4039 u84 84)⟩,⟨Z1487,Z2411,Z3321,Z4115⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1825 u44 44),(R (R (R Z2748 u85 85) u113 113) u125 125),Z3763⟩,⟨(R u70 Z673 70),Z2059,Z2903,(R Z3981 u84 84)⟩,⟨Z1198,(R Z2327 u125 125),(R Z3206 u125 125),(R Z4058 u90 90)⟩,⟨(R Z1558 u32 32),(R Z2459 u64 64),Z3384,Z4143⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),(R (R Z1900 u69 69) u97 97),Z2787,Z3859⟩,⟨(R u71 Z721 71),Z2152,(R u121 Z2978 121),Z3999⟩,⟨(R Z1371 u89 89),Z2356,(R Z3258 u125 125),Z4076⟩,⟨Z1579,Z2486,Z3515,Z4165⟩⟩⟩,⟨⟨⟨Z141,Z1639,(R (R Z2643 u83 83) u113 113),Z3644⟩,⟨Z561,(R u7 Z1965 7),Z2837,Z3911⟩,⟨Z789,Z2263,Z3095,Z4023⟩,⟨(R (R Z1425 u84 84) u90 90),Z2382,Z3306,(R Z4100 u32 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u43 Z1760 43),(R u114 Z2676 114),Z3718⟩,⟨Z622,Z2016,Z2859,Z3955⟩,⟨(R u7 Z1120 7),Z2304,(R u61 (R u57 Z3122 57) 61),(R Z4044 u84 84)⟩,⟨Z1510,Z2422,Z3335,Z4120⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1837,Z2753,Z3791⟩,⟨(R u70 Z679 70),(R u121 Z2096 121),Z2908,Z3985⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2331,Z3211,(R Z4062 u90 90)⟩,⟨Z1564,Z2463,Z3390,Z4153⟩⟩,⟨⟨(R u43 Z481 43),(R u6 Z1918 6),(R u114 Z2796 114),Z3863⟩,⟨(R u71 Z729 71),Z2164,(R u121 Z3029 121),Z4005⟩,⟨Z1377,Z2360,(R Z3263 u125 125),Z4081⟩,⟨Z1585,(R u114 (R u82 Z2582 82) 114),Z3568,Z1585⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z1698,Z2652,Z3654⟩,⟨Z566,(R u71 Z1988 71),Z2841,Z3927⟩,⟨Z907,Z2267,Z3100,Z4030⟩,⟨(R (R Z1475 u85 85) u89 89),(R u43 Z2387 43),Z3310,Z4105⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1794 u67 67) u97 97) u107 107),(R u114 Z2684 114),Z3724⟩,⟨(R u6 Z644 6),Z2025,(R Z2884 u64 64),Z3967⟩,⟨(R u71 Z1144 71),Z2311,(R u61 Z3166 61),(R Z4048 u90 90)⟩,⟨(R (R Z1528 u86 86) u90 90),(R Z2431 u107 107),Z3351,Z4134⟩⟩,⟨⟨Z424,Z1848,Z2767,Z3825⟩,⟨(R u7 Z694 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2930 121),(R Z3989 u32 32)⟩,⟨Z1322,Z2336,Z3244,Z4066⟩,⟨Z1569,Z2472,Z3437,Z4157⟩⟩,⟨⟨Z495,(R u70 Z1935 70),Z2808,Z3874⟩,⟨Z739,Z2168,Z3052,Z4009⟩,⟨Z1384,Z2365,Z3294,Z4086⟩,⟨Z1620,(R u114 (R Z2588 u113 113) 114),Z3574,Z1620⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1629,(R (R Z2618 u49 49) u59 59),Z3611⟩,⟨Z528,(R u70 Z1946 70),Z2817,Z3883⟩,⟨Z771,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4014⟩,⟨Z1395,Z2371,Z3299,(R Z4091 u32 32)⟩⟩,⟨⟨(R u70 Z271 70),(R u114 Z1733 114),Z2657,Z3689⟩,⟨Z576,(R u71 Z1999 71),Z2847,Z3940⟩,⟨(R Z975 u18 18),(R Z2272 u107 107),(R u61 (R u57 Z3106 57) 61),(R (R Z4035 u32 32) u84 84)⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),(R u43 Z2395 43),Z3318,Z4111⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1820 u44 44),Z2700,Z3760⟩,⟨(R u70 Z667 70),Z2045,Z2896,Z3977⟩,⟨Z1170,(R Z2323 u125 125),Z3200,(R Z4054 u90 90)⟩,⟨Z1545,(R (R Z2456 u44 44) u64 64),Z3378,Z4139⟩⟩,⟨⟨Z440,Z1880,Z2782,Z3831⟩,⟨(R u71 Z714 71),Z2147,(R u121 (R u114 Z2974 114) 121),Z3994⟩,⟨(R Z1347 u59 59),Z2345,Z3255,Z4073⟩,⟨Z1575,Z2483,Z3501,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1636,Z2637,Z3633⟩,⟨(R Z552 u44 44),(R u70 Z1951 70),Z2834,(R Z3905 u84 84)⟩,⟨Z781,Z2260,Z3086,Z4018⟩,⟨Z1420,Z2379,Z3303,(R Z4097 u32 32)⟩⟩,⟨⟨(R u7 Z285 7),(R u43 Z1748 43),Z2667,Z3713⟩,⟨Z609,(R u71 Z2004 71),Z2856,Z3949⟩,⟨(R u6 Z1073 6),(R u61 Z2279 61),(R u61 (R u57 Z3116 57) 61),(R Z4040 u84 84)⟩,⟨Z1488,Z2412,Z3328,Z4117⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1826,(R (R Z2749 u85 85) u113 113),Z3784⟩,⟨(R u70 Z674 70),Z2060,Z2904,(R Z3982 u84 84)⟩,⟨(R (R Z1210 u84 84) u86 86),(R Z2328 u125 125),(R Z3207 u125 125),(R Z4059 u90 90)⟩,⟨Z1561,(R (R Z2460 u44 44) u64 64),Z3385,Z4144⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R (R Z1901 u69 69) u97 97),(R u114 Z2790 114),Z3860⟩,⟨(R u71 Z723 71),Z2155,(R u121 (R u114 Z2980 114) 121),Z4000⟩,⟨(R (R Z1372 u83 83) u89 89),Z2357,(R Z3259 u125 125),(R Z4077 u32 32)⟩,⟨Z1581,Z2487,Z3550,Z4166⟩⟩⟩,⟨⟨⟨Z161,(R u1 Z1644 1),(R (R Z2644 u83 83) u113 113),Z3645⟩,⟨Z563,(R u7 Z1967 7),Z2838,(R Z3913 u32 32)⟩,⟨Z790,Z2264,Z3096,Z4024⟩,⟨(R (R Z1427 u84 84) u90 90),(R u43 Z2383 43),Z3307,(R Z4101 u32 32)⟩⟩,⟨⟨(R u71 Z301 71),(R u43 Z1763 43),Z2678,Z3719⟩,⟨(R (R Z627 u69 69) u73 73),Z2017,Z2869,Z3957⟩,⟨(R u7 Z1127 7),Z2306,(R u61 (R u57 Z3123 57) 61),(R Z4045 u84 84)⟩,⟨Z1511,Z2424,Z3337,Z4121⟩⟩,⟨⟨(R u1 Z370 1),Z1842,Z2755,Z3792⟩,⟨Z682,(R (R (R Z2112 u73 73) u97 97) u107 107),Z2909,Z3986⟩,⟨(R (R Z1292 u25 25) u58 58),Z2332,(R (R Z3236 u59 59) u64 64),Z4063⟩,⟨Z1565,Z2464,Z3427,Z4154⟩⟩,⟨⟨(R u43 Z484 43),(R u6 Z1920 6),(R Z2803 u86 86),Z3866⟩,⟨(R u71 Z730 71),Z2165,(R u121 Z3036 121),Z4006⟩,⟨Z1378,Z2361,Z3291,Z4082⟩,⟨Z1586,(R u114 (R u82 Z2583 82) 114),Z3569,Z1586⟩⟩⟩,⟨⟨⟨(R u6 Z255 6),Z1704,Z2653,Z3656⟩,⟨Z567,(R u71 Z1991 71),Z2843,Z3929⟩,⟨Z916,Z2268,Z3101,Z4031⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),(R u43 Z2388 43),Z3314,Z4107⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1796 u67 67) u97 97) u107 107),(R u114 Z2685 114),Z3735⟩,⟨(R u6 Z647 6),Z2028,(R Z2885 u64 64),Z3969⟩,⟨(R u71 Z1146 71),Z2313,Z3178,(R Z4049 u90 90)⟩,⟨(R (R Z1529 u86 86) u90 90),(R Z2433 u107 107),Z3372,Z4135⟩⟩,⟨⟨Z425,Z1849,Z2768,Z3826⟩,⟨(R u7 Z695 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2933 121),(R Z3990 u32 32)⟩,⟨Z1339,Z2340,Z3245,Z4068⟩,⟨Z1570,Z2473,Z3439,Z4158⟩⟩,⟨⟨Z506,(R u70 Z1938 70),Z2811,Z3875⟩,⟨Z746,Z2169,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4010⟩,⟨Z1385,Z2366,Z3295,Z4087⟩,⟨Z1621,Z2594,Z3577,Z1621⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1630,(R Z2619 u59 59),Z3613⟩,⟨Z532,(R u70 Z1947 70),Z2819,Z3884⟩,⟨Z772,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3083,(R Z4015 u84 84)⟩,⟨Z1407,Z2372,Z3300,(R Z4093 u32 32)⟩⟩,⟨⟨(R u70 Z273 70),(R u114 Z1736 114),Z2664,Z3707⟩,⟨Z577,(R u71 Z2000 71),Z2849,Z3943⟩,⟨Z976,(R Z2273 u107 107),(R u61 (R u57 Z3110 57) 61),(R Z4036 u84 84)⟩,⟨Z1481,(R u43 Z2399 43),Z3319,Z4112⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1823 u44 44),Z2729,Z3761⟩,⟨(R u70 Z668 70),Z2048,Z2901,Z3979⟩,⟨Z1176,(R Z2325 u125 125),Z3204,(R Z4055 u90 90)⟩,⟨Z1547,(R Z2457 u44 44),Z3380,Z4141⟩⟩,⟨⟨Z460,Z1886,(R u114 Z2784 114),Z3854⟩,⟨(R u71 Z717 71),Z2148,(R u121 Z2975 121),Z3997⟩,⟨(R (R Z1369 u83 83) u89 89),Z2346,Z3256,Z4074⟩,⟨Z1576,Z2484,Z3510,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1637,(R Z2641 u113 113),Z3641⟩,⟨(R Z553 u44 44),Z1952,Z2835,(R Z3907 u90 90)⟩,⟨Z784,Z2261,Z3087,(R Z4019 u32 32)⟩,⟨(R (R Z1422 u84 84) u90 90),Z2380,Z3304,(R Z4098 u32 32)⟩⟩,⟨⟨(R u7 Z286 7),(R u43 Z1751 43),(R u114 Z2674 114),Z3715⟩,⟨Z610,Z2005,Z2857,Z3951⟩,⟨Z1110,(R Z2298 u41 41),(R u61 (R u57 Z3117 57) 61),(R Z4042 u84 84)⟩,⟨Z1499,Z2416,Z3331,Z4118⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1830,(R (R (R Z2751 u85 85) u113 113) u125 125),Z3786⟩,⟨(R u70 Z676 70),Z2061,Z2906,(R Z3983 u90 90)⟩,⟨(R (R Z1212 u84 84) u86 86),Z2329,(R Z3208 u125 125),(R Z4060 u90 90)⟩,⟨Z1562,(R (R Z2461 u44 44) u64 64),Z3386,Z4145⟩⟩,⟨⟨Z474,Z1905,(R u114 Z2791 114),Z3861⟩,⟨(R u71 Z726 71),Z2156,(R u121 Z3026 121),Z4003⟩,⟨(R (R Z1374 u83 83) u89 89),Z2358,(R Z3260 u125 125),Z4078⟩,⟨Z1582,(R u114 Z2579 114),Z3563,Z4167⟩⟩⟩,⟨⟨⟨Z162,Z1693,(R (R Z2646 u83 83) u113 113),Z3651⟩,⟨Z564,(R u7 Z1976 7),Z2839,Z3921⟩,⟨Z903,Z2265,Z3098,Z4027⟩,⟨Z1428,Z2384,Z3308,Z4102⟩⟩,⟨⟨(R u71 Z302 71),Z1769,Z2679,Z3721⟩,⟨(R (R Z628 u69 69) u73 73),Z2019,(R Z2880 u64 64),Z3961⟩,⟨(R u7 Z1129 7),Z2307,(R u61 (R u57 Z3124 57) 61),(R Z4046 u84 84)⟩,⟨Z1517,(R Z2429 u107 107),Z3339,Z4122⟩⟩,⟨⟨(R u1 Z379 1),Z1846,Z2756,Z3816⟩,⟨Z686,Z2117,Z2910,Z3987⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2333,Z3242,(R Z4064 u32 32)⟩,⟨Z1566,Z2466,Z3430,Z4155⟩⟩,⟨⟨(R u43 Z490 43),(R u6 Z1923 6),Z2806,Z3868⟩,⟨(R u71 Z732 71),Z2166,(R u121 Z3038 121),Z4007⟩,⟨Z1379,Z2362,Z3292,Z4084⟩,⟨Z1614,(R u114 (R u82 Z2586 82) 114),Z3570,Z1614⟩⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z1716 u50 50),Z2654,Z3658⟩,⟨Z569,(R u71 Z1993 71),Z2844,Z3933⟩,⟨(R Z921 u17 17),Z2269,Z3102,(R (R Z4032 u84 84) u90 90)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u43 Z2389 43),Z3315,Z4108⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1798 u67 67) u97 97) u107 107),(R u114 Z2687 114),Z3749⟩,⟨(R u6 Z648 6),Z2034,Z2887,Z3971⟩,⟨(R u71 Z1156 71),Z2315,(R (R Z3184 u58 58) u64 64),(R (R Z4050 u32 32) u90 90)⟩,⟨(R (R Z1532 u86 86) u90 90),(R Z2434 u107 107),Z3373,Z4136⟩⟩,⟨⟨Z431,Z1850,(R Z2778 u50 50),Z3828⟩,⟨(R u7 Z703 7),(R (R Z2143 u44 44) u58 58),(R u121 Z2937 121),Z3991⟩,⟨(R (R Z1344 u25 25) u59 59),Z2341,Z3246,Z4069⟩,⟨Z1571,Z2476,Z3469,Z4159⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),(R u70 Z1940 70),Z2812,Z3879⟩,⟨Z752,(R u43 Z2188 43),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4011⟩,⟨Z1389,Z2367,Z3296,Z4088⟩,⟨Z1622,Z2613,Z3578,Z1622⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1634,(R (R Z2620 u49 49) u59 59),Z3620⟩,⟨Z544,(R u70 Z1949 70),Z2832,Z3900⟩,⟨Z777,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3084,(R Z4016 u90 90)⟩,⟨Z1408,Z2374,Z3301,(R Z4094 u32 32)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1741 u66 66) u97 97),Z2665,Z3708⟩,⟨Z578,(R u71 Z2002 71),Z2850,(R Z3945 u84 84)⟩,⟨(R Z977 u18 18),(R Z2274 u107 107),(R u61 (R u57 Z3111 57) 61),(R Z4037 u84 84)⟩,⟨Z1486,Z2410,Z3320,Z4114⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1824 u44 44),(R (R Z2747 u113 113) u125 125),Z3762⟩,⟨(R u70 Z670 70),Z2051,Z2902,Z3980⟩,⟨(R Z1184 u32 32),(R Z2326 u125 125),(R Z3205 u125 125),(R Z4057 u90 90)⟩,⟨Z1552,(R (R Z2458 u44 44) u64 64),Z3382,Z4142⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1892,(R u114 Z2785 114),Z3858⟩,⟨(R u71 Z720 71),Z2150,(R u121 (R u114 Z2977 114) 121),Z3998⟩,⟨(R (R Z1370 u83 83) u89 89),Z2353,Z3257,Z4075⟩,⟨Z1578,Z2485,Z3512,Z4164⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1638,(R (R Z2642 u83 83) u113 113),Z3642⟩,⟨Z556,Z1958,Z2836,Z3909⟩,⟨Z786,Z2262,Z3088,Z4021⟩,⟨(R (R Z1423 u84 84) u90 90),Z2381,Z3305,(R Z4099 u32 32)⟩⟩,⟨⟨(R u7 Z287 7),(R u43 Z1754 43),(R u114 Z2675 114),Z3716⟩,⟨Z616,Z2011,Z2858,(R Z3953 u32 32)⟩,⟨(R u7 Z1118 7),Z2303,(R u61 (R u57 Z3118 57) 61),(R Z4043 u84 84)⟩,⟨Z1500,Z2418,Z3333,Z4119⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1833,(R (R (R Z2752 u85 85) u113 113) u125 125),Z3789⟩,⟨(R u70 Z677 70),Z2063,Z2907,(R Z3984 u90 90)⟩,⟨(R (R Z1290 u18 18) u25 25),Z2330,(R Z3209 u125 125),(R Z4061 u90 90)⟩,⟨Z1563,Z2462,Z3388,Z4146⟩⟩,⟨⟨(R u43 Z478 43),(R u6 Z1909 6),Z2793,Z3862⟩,⟨(R u71 Z727 71),Z2161,(R u121 Z3027 121),Z4004⟩,⟨Z1375,Z2359,(R Z3261 u125 125),Z4079⟩,⟨Z1583,(R u114 (R u82 Z2580 82) 114),Z3564,Z1583⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z1695,Z2647,Z3652⟩,⟨Z565,(R u7 Z1978 7),Z2840,Z3923⟩,⟨Z905,Z2266,Z3099,Z4029⟩,⟨Z1457,Z2386,Z3309,Z4104⟩⟩,⟨⟨(R u71 Z303 71),Z1778,Z2681,Z3722⟩,⟨(R (R Z632 u69 69) u73 73),Z2022,(R Z2881 u64 64),Z3963⟩,⟨(R u7 Z1130 7),Z2309,Z3158,(R Z4047 u84 84)⟩,⟨Z1523,(R Z2430 u107 107),Z3341,Z4132⟩⟩,⟨⟨Z421,Z1847,Z2757,Z3823⟩,⟨(R u7 Z691 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2911,Z3988⟩,⟨(R (R Z1295 u18 18) u58 58),Z2335,Z3243,Z4065⟩,⟨Z1567,Z2467,Z3432,Z4156⟩⟩,⟨⟨(R u43 Z493 43),(R u6 Z1924 6),Z2807,Z3873⟩,⟨Z735,Z2167,(R u121 Z3040 121),Z4008⟩,⟨Z1383,Z2363,Z3293,Z4085⟩,⟨Z1619,(R u114 (R u82 Z2587 82) 114),Z3572,Z1619⟩⟩⟩,⟨⟨⟨(R u6 Z257 6),Z1730,Z2655,Z3660⟩,⟨Z574,(R u71 Z1994 71),Z2845,Z3935⟩,⟨Z957,(R Z2270 u107 107),Z3103,(R Z4033 u84 84)⟩,⟨(R (R Z1478 u85 85) u125 125),(R u43 Z2393 43),Z3316,Z4109⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z1799,Z2690,Z3756⟩,⟨(R u70 Z661 70),Z2040,Z2888,Z3973⟩,⟨(R (R Z1158 u83 83) u85 85),Z2317,Z3198,(R Z4051 u90 90)⟩,⟨(R (R Z1533 u86 86) u90 90),Z2435,Z3375,Z4137⟩⟩,⟨⟨Z433,Z1851,(R u114 Z2780 114),Z3829⟩,⟨(R u7 Z704 7),Z2144,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125),Z3992⟩,⟨(R (R Z1345 u25 25) u59 59),Z2342,Z3247,Z4071⟩,⟨Z1572,Z2480,Z3470,Z4160⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),(R u70 Z1941 70),Z2813,Z3880⟩,⟨(R Z760 u32 32),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4012⟩,⟨Z1390,Z2368,Z3297,Z4089⟩,⟨Z1625,(R (R Z2615 u49 49) u59 59),Z3579,Z1625⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
