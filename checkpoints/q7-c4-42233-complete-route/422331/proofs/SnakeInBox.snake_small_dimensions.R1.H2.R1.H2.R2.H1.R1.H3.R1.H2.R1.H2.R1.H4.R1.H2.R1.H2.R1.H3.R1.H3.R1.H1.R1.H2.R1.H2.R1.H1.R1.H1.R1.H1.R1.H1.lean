import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (lf 93091568025196665124454420) (lf 16711885015) (lf 69826572574827)) (node (node (lf 84628054252200188107210760) (lf 3342701) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139650796044462) (lf 140202833862875) (lf 958515)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 128107132035271) (lf 128108474425541) (lf 8255266907)) (node (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 16040714439) (lf 1117024664621449416) (lf 3162371))) (node (node (node (lf 13691617436) (lf 3424585) (lf 13691617436) (lf 13691617436)) (lf 466997) (lf 136904298930329) (lf 110621361578709332567638062)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 15235342531) (lf 9371954918370892693662) (lf 8389566517)) (node (node (lf 2885984291) (lf 1785946) (lf 2885984291) (lf 2885984291)) (lf 12175256455500821782594) (lf 128108608643271) (lf 70927023726655)) (node (lf 7315234853) (lf 132506252353741) (lf 131407411765419) (lf 3195149))) (node (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 33539064487979) (lf 14899962010) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (lf 47833655337027) (lf 1153045214564909216) (lf 17114783975)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 7315497035) (lf 57731273498697) (lf 1153061708850118878)) (node (lf 7449600047) (lf 1605780) (lf 68727060930661) (lf 3490073))) (node (node (node (lf 2080579607) (lf 3514795) (lf 2080579607) (lf 2080579607)) (lf 68723570810925) (lf 69825498701915) (lf 132507192074417)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (lf 127008023044291) (lf 15772459235) (lf 141303956185305)) (node (node (lf 2617548809) (lf 131956025983066) (lf 2617548809) (lf 2617548809)) (lf 7449747535) (lf 7584161865) (lf 141304359002361)) (node (lf 132503030849709) (lf 1108004270018969750) (lf 139104127639725) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (lf 12349513876) (lf 123709622509721) (lf 62129856897103)) (node (node (lf 101715094462613) (lf 3342703) (lf 101715094462613) (lf 101715094462613)) (lf 1597507) (lf 123710025162911) (lf 1007699)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 128107668906181) (lf 129757943210210) (lf 70926889492541)) (node (node (lf 837765199746654370) (lf 138553901154406) (lf 837765199746654370) (lf 837765199746654370)) (lf 53331750412361) (lf 59930565173323) (lf 3227907))) (node (node (node (lf 148439304618014) (lf 3293515) (lf 148439304618014) (lf 148439304618014)) (lf 991289) (lf 52233044189267) (lf 132507192090831)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55530236715075) (lf 106390194929471084095537232) (lf 8121147495)) (node (node (lf 87650737709102135901454371) (lf 1917034) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 120410282221763) (lf 135805324288167) (lf 115457138711704186634616894)) (node (lf 15906250925) (lf 1080987069898670284) (lf 1071986469458493610) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 3440987) (lf 29138736029715) (lf 29138736029715)) (lf 94905178115550791936065562) (lf 53332555817037) (lf 9372026984762097385646)) (node (node (lf 1946378261) (lf 3441023) (lf 1946378261) (lf 1946378261)) (lf 56630687899719) (lf 1859683) (lf 2039929)) (node (node (lf 6912532515) (lf 123159664394326) (lf 6912532515) (lf 6912532515)) (lf 7315497029) (lf 7584161895) (lf 1148553160883421374)) (node (lf 16040468655) (lf 52232641372183) (lf 68727060930605) (lf 3277083))) (node (node (node (lf 5838725143) (lf 3424613) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 53332690001951) (lf 141303419347121)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 1035945575865450695) (lf 15504007363) (lf 1153058410315186392)) (node (node (lf 10920940896786848186376) (lf 125359358771296) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 6375989319) (lf 128108608659657) (lf 141304358969569)) (node (lf 3959857203) (lf 53332287348809) (lf 139104396091597) (lf 3309873)))) (node (node (node (node (lf 4899151881) (lf 3547567) (lf 4899151881) (lf 4899151881)) (lf 3825524759) (lf 15101272265) (lf 69826438324327)) (node (node (lf 101715631349909) (lf 3457393) (lf 101715631349909) (lf 101715631349909)) (lf 6644342851) (lf 140202699612375) (lf 679987)) (node (node (lf 1297089471455674396) (lf 126456320278586) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 8560226109437932765320) (lf 1892455) (lf 114852675792889672658288700)) (node (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62127843418185) (lf 109412288176133265261609034) (lf 3449251))) (node (node (node (lf 13825851550) (lf 3342673) (lf 13825851550) (lf 13825851550)) (lf 66524279119897) (lf 51133398278171) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (lf 13490495683) (lf 106390194929469984315408416) (lf 8523800663)) (node (node (lf 124256223805603) (lf 2080894) (lf 124256223805603) (lf 124256223805603)) (lf 129206509461699) (lf 9076870068535266394278) (lf 141304358953151)) (node (lf 3288719399) (lf 6107586627) (lf 62129722712165) (lf 3260687))) (node (node (node (lf 10537312403) (lf 3162463) (lf 10537312403) (lf 10537312403)) (lf 12752216218) (lf 68725718605853) (lf 111225898279995991999184976)) (node (node (lf 4093878293) (lf 98966247473176) (lf 4093878293) (lf 4093878293)) (lf 12027736546106405347394) (lf 6778806307) (lf 113643491687329514818043960)) (node (node (lf 56628003266595) (lf 131955757547606) (lf 56628003266595) (lf 56628003266595)) (lf 15906480331) (lf 66528037642341) (lf 70927023841377)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 132507057873125) (lf 3391779))) (node (node (node (lf 118208171532435) (lf 3408231) (lf 118208171532435) (lf 118208171532435)) (lf 69823216705583) (lf 52232909938719) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 109963242962996) (lf 6375858207) (lf 6375858207)) (lf 99135754527527676485877828) (lf 8634112179769926238370) (lf 1153058409375531192)) (node (node (lf 10994520702001000833058) (lf 136354475212896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027448523) (lf 136905372803301) (lf 141304224686305)) (node (lf 417827) (lf 48934106505241) (lf 9298240007368016167116) (lf 3473717)))) (node (node (node (node (lf 147339658756124) (lf 3227975) (lf 147339658756124) (lf 147339658756124)) (lf 11437512781245633052694) (lf 14564270233) (lf 69826438324271)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 13356277955) (lf 140202699579599) (lf 8389599349)) (node (node (lf 88521290514584) (lf 138550948364346) (lf 88521290514584) (lf 88521290514584)) (lf 1663051) (lf 108203214755541699262988326) (lf 2097405)) (node (node (lf 7315234859) (lf 139654083887216) (lf 7315234859) (lf 7315234859)) (lf 12396716465226540220488) (lf 130307900334251) (lf 3383707))) (node (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (lf 16644513972) (lf 104576584825608357357895706) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (lf 15369576645) (lf 141302345490593) (lf 974935)) (node (node (lf 55528894275619) (lf 125357748158536) (lf 55528894275619) (lf 55528894275619)) (lf 1053955576194228418) (lf 9076870067985174806694) (lf 140204310388959)) (node (lf 4228243499) (lf 1769668) (lf 59930565189709) (lf 3195157))) (node (node (node (lf 12147990677) (lf 3375457) (lf 12147990677) (lf 12147990677)) (lf 33539064504349) (lf 12839492372788972978204) (lf 141303419363565)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 127007083520195) (lf 7181459523) (lf 141303956299993)) (node (node (lf 11678310562) (lf 123159932829786) (lf 11678310562) (lf 11678310562)) (lf 1062963875027697860) (lf 8121032805) (lf 70926889590897)) (node (lf 1450033) (lf 122609976533143) (lf 139104127639781) (lf 3424553))) (node (node (node (lf 117658348609682) (lf 3539303) (lf 117658348609682) (lf 117658348609682)) (lf 11732696719070832476190) (lf 69825364418591) (lf 974965)) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (lf 114912455614661) (lf 107598678076773038304280612) (lf 8389615675)) (node (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 13893198023) (lf 1117024664621465828) (lf 1157564759124410592)) (node (lf 93089501971846011145191444) (lf 66526963769369) (lf 9298226494919463764140) (lf 3424567))))) (node (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (lf 93091568025198314593222676) (lf 14564384921) (lf 62129856929871)) (node (node (lf 84628054252200188107194376) (lf 3162479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139650796044446) (lf 123710025195679) (lf 1007735)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 128107668906183) (lf 130307497681093) (lf 8255266875)) (node (node (lf 129204361715875) (lf 128658296356966) (lf 129204361715875) (lf 129204361715875)) (lf 16040845519) (lf 1925227) (lf 3187075))) (node (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (lf 3825639449) (lf 136903761928345) (lf 110621361574202983892762670)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (lf 15235375299) (lf 1843297) (lf 7852564533)) (node (node (lf 6644080675) (lf 1835104) (lf 6644080675) (lf 6644080675)) (lf 12175328513094859710530) (lf 128108608643239) (lf 69826438225983)) (node (lf 7315365933) (lf 132506252353737) (lf 129207851638955) (lf 3244301))) (node (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (lf 33539064487963) (lf 122060489179290) (lf 140203773452463)) (node (node (lf 981886983818403986) (lf 3359103) (lf 981886983818403986) (lf 981886983818403986)) (lf 56629748359235) (lf 1153045214564843680) (lf 17114783959)) (node (node (lf 10773348927599370608674) (lf 138551887888456) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5436448837) (lf 7047274597) (lf 1153061708850118846)) (node (lf 11879702699) (lf 1761367) (lf 62129722662989) (lf 3162395))) (node (node (node (lf 47830836387863) (lf 3342691) (lf 47830836387863) (lf 47830836387863)) (lf 68723570810909) (lf 53332690034719) (lf 141303419347177)) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (lf 127008023109831) (lf 15369789635) (lf 141303956185273)) (node (node (lf 10920940896786848202788) (lf 136354072559706) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 5302214727) (lf 8121032777) (lf 141304359002353)) (node (lf 11879694508) (lf 9076798002144061472918) (lf 139104396091621) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (lf 12349513876) (lf 136903762043081) (lf 62129856897071)) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (lf 4765294659) (lf 140202833862863) (lf 1007667)) (node (node (lf 53328528793625) (lf 119859250413626) (lf 53328528793625) (lf 53328528793625)) (lf 128106595131529) (lf 127558718603460) (lf 68726792364093)) (node (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 62127843434569) (lf 59930565173291) (lf 3326211))) (node (node (node (lf 1433759) (lf 3457359) (lf 1433759) (lf 1433759)) (lf 8120639513) (lf 52233044189259) (lf 132507192090799)) (node (node (lf 10404368998033204142098) (lf 3473785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55530505183301) (lf 106390194929471084095537184) (lf 8121147479)) (node (node (lf 11476983971) (lf 1966192) (lf 11476983971) (lf 11476983971)) (lf 129206375243971) (lf 128108608413863) (lf 115457101795695841518534718)) (node (lf 129754184655018) (lf 6107619411) (lf 1062978719843958954) (lf 3162383))) (node (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (lf 94905178124557991190806554) (lf 68725987057755) (lf 9372022478413690945710)) (node (node (lf 6241361947) (lf 3473791) (lf 6241361947) (lf 6241361947)) (lf 56630687883331) (lf 6913040483) (lf 113643749955258445950943320)) (node (node (lf 385063) (lf 125358687682646) (lf 385063) (lf 385063)) (lf 7315628109) (lf 66527500755017) (lf 2105473)) (node (lf 11745452199) (lf 103367511432038939215151174) (lf 68726792429645) (lf 3178785))) (node (node (node (lf 10256777031044749778962) (lf 3457381) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4228341807) (lf 69825498701903) (lf 141303419314385)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 1035945575865442498) (lf 15504007331) (lf 1153058410315186360)) (node (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 7449731143) (lf 136905372803303) (lf 141304358904033)) (node (lf 3557187619) (lf 66526963769431) (lf 139104396091565) (lf 3375413)))) (node (node (node (node (lf 145140366901257) (lf 3178821) (lf 145140366901257) (lf 145140366901257)) (lf 4228177943) (lf 16711950553) (lf 61030076833871)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (lf 5033746499) (lf 122610245099679) (lf 111830139851395718072385586)) (node (node (lf 123705863954589) (lf 128655343566906) (lf 123705863954589) (lf 123705863954589)) (lf 8560262138234951729288) (lf 61029808365607) (lf 114852565098911132447113276)) (node (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 62128917192781) (lf 109412288176133265261609002) (lf 3482023))) (node (node (node (lf 1543675923) (lf 3162451) (lf 1543675923) (lf 1543675923)) (lf 8120639513) (lf 50033349713947) (lf 140203907735759)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (lf 13758931139) (lf 123710025179345) (lf 1040503)) (node (node (lf 3020202019) (lf 117661166649416) (lf 3020202019) (lf 3020202019)) (lf 129207314800843) (lf 8781695141208057757862) (lf 141304358887647)) (node (lf 4228259887) (lf 6107586579) (lf 68727060930667) (lf 3293455))) (node (node (node (lf 12147925139) (lf 3211615) (lf 12147925139) (lf 12147925139)) (lf 12550750362) (lf 68725987057741) (lf 111225898279995991999184944)) (node (node (lf 6241361941) (lf 102264782405656) (lf 6241361941) (lf 6241361941)) (lf 12027736550504854511682) (lf 7181492323) (lf 113643749955258445145505848)) (node (node (lf 6912532515) (lf 136353804124246) (lf 6912532515) (lf 6912532515)) (lf 14027432133) (lf 62129454227529) (lf 70927023808625)) (node (lf 16040452263) (lf 103367511432038389123694614) (lf 139104396091627) (lf 3522851))) (node (node (node (lf 86871620378770) (lf 3424615) (lf 86871620378770) (lf 86871620378770)) (lf 69823216705567) (lf 69825364451407) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 117659824472116) (lf 10805829787) (lf 10805829787)) (lf 99135754527523827993837576) (lf 1876069) (lf 8523849851)) (node (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027448519) (lf 132506789388489) (lf 141303956250849)) (node (lf 417811) (lf 66526426882073) (lf 9298240007368016167084) (lf 3522869)))) (node (node (node (node (lf 1417373) (lf 3342663) (lf 1417373) (lf 1417373)) (lf 11437512784544570589206) (lf 16711884953) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 3473779) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13624713411) (lf 140202699579551) (lf 8121131109)) (node (node (lf 123156108132508) (lf 139650460008506) (lf 123156108132508) (lf 123156108132508)) (lf 50033081278531) (lf 108203214782563847118569510) (lf 17181941996)) (node (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 123709085573321) (lf 130307900137643) (lf 3178761))) (node (node (node (lf 3422740499) (lf 3408215) (lf 3422740499) (lf 3422740499)) (lf 16644513944) (lf 104576584825607806998102042) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (lf 15369609413) (lf 141302345441441) (lf 17114800375)) (node (node (lf 3557138469) (lf 126457259802696) (lf 3557138469) (lf 3557138469)) (lf 1679437) (lf 1908841) (lf 140204310388927)) (node (lf 7449468971) (lf 14497120404) (lf 59930565189677) (lf 3227925))) (node (node (node (lf 810733705035423890) (lf 3408225) (lf 810733705035423890) (lf 810733705035423890)) (lf 68723570860085) (lf 12839492374438441746460) (lf 132507192107217)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 118211393167559) (lf 7181459491) (lf 136905775456473)) (node (node (lf 15436406946) (lf 125358956118106) (lf 15436406946) (lf 15436406946)) (lf 1695823) (lf 7047258185) (lf 70926889590881)) (node (lf 7583703087) (lf 1108007568621101254) (lf 130307900350669) (lf 3457321))) (node (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 105785658228184424664121374) (lf 1007733)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (lf 119310502125765) (lf 107598382910851810972958756) (lf 8523833451)) (node (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 14966972619) (lf 1080992019110461640) (lf 1157564759124345056)) (node (lf 93091568025198314593337380) (lf 66526426767385) (lf 9298240007367613317292) (lf 3473719))))) (node (node (node (node (node (lf 548899) (lf 3440955) (lf 548899) (lf 548899)) (lf 12349513876) (lf 123709622509769) (lf 62129856929839)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 1144019321196232862) (lf 123710025162959) (lf 974947)) (node (node (lf 14966841503) (lf 1523770) (lf 14966841503) (lf 14966841503)) (lf 119311039013061) (lf 130307766132933) (lf 8255135803)) (node (node (lf 129205167055019) (lf 131956831289446) (lf 129205167055019) (lf 129205167055019)) (lf 8781650092566125297862) (lf 67627415085163) (lf 3195139))) (node (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (lf 8120639541) (lf 9150593986187843141784) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 1017924579749298371) (lf 53332690051153) (lf 2023543)) (node (node (lf 2886000675) (lf 1867876) (lf 2886000675) (lf 2886000675)) (lf 120410416455883) (lf 135805726957799) (lf 115457138711704186634747998)) (node (lf 11879686315) (lf 1008921229322191048) (lf 1071986469458690250) (lf 3260685))) (node (node (node (lf 84672462880915) (lf 3359067) (lf 84672462880915) (lf 84672462880915)) (lf 94905178124558541550665770) (lf 14698496154) (lf 8855513644349823500462)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 47834058006599) (lf 9445746397715736690848) (lf 16577781975)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 6241787981) (lf 66528037642343) (lf 1153061708849987774)) (node (lf 11879702695) (lf 48934106488855) (lf 62129722662957) (lf 3195163))) (node (node (node (lf 5838675991) (lf 3375461) (lf 5838675991) (lf 5838675991)) (lf 11658617006051033448476) (lf 53332690001999) (lf 132507057856721)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (lf 963883583378350274) (lf 15369789603) (lf 141303956054201)) (node (node (lf 10920940896786177097736) (lf 138553095848026) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 6375989323) (lf 132506789404901) (lf 141304359002337)) (node (lf 16107577518) (lf 1108007568553853078) (lf 132507057823949) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 1482900) (lf 119311441666201) (lf 69826572574799)) (node (node (lf 119307817394327) (lf 3408241) (lf 119307817394327) (lf 119307817394327)) (lf 5033730115) (lf 140202833862815) (lf 811091)) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 128107668971721) (lf 129757741859012) (lf 114852675792889672658419804)) (node (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 62128917192783) (lf 61030076801099) (lf 3350935))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 3825639449) (lf 52233044189211) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (lf 1459208065542299714) (lf 106390194929471084095471648) (lf 991351)) (node (node (lf 15235080355) (lf 2031736) (lf 15235080355) (lf 15235080355)) (lf 129207314784459) (lf 131407143297191) (lf 141304358953199)) (node (lf 1433647) (lf 5839151171) (lf 1071985919098699946) (lf 3211535))) (node (node (node (lf 1243008891927830546) (lf 3277149) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 105015911211163) (lf 53332555816989) (lf 1974385)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 56630687948871) (lf 7181475939) (lf 113643749955258445950943288)) (node (node (lf 6912598055) (lf 126458199326806) (lf 6912598055) (lf 6912598055)) (lf 14027432139) (lf 8121032807) (lf 70927023841401)) (node (lf 12819226795) (lf 103367511432038939215151126) (lf 68726792429613) (lf 3277089))) (node (node (node (lf 118207768879251) (lf 3539301) (lf 118207768879251) (lf 118207768879251)) (lf 4228341791) (lf 69825498701855) (lf 141303419314353)) (node (node (lf 4228112407) (lf 102266661453876) (lf 4228112407) (lf 4228112407)) (lf 1646665) (lf 15772442819) (lf 1153058410315055288)) (node (node (lf 58827831894059) (lf 128657893703776) (lf 58827831894059) (lf 58827831894059)) (lf 7449862223) (lf 132506789404873) (lf 141304224751857)) (node (lf 3557187603) (lf 53332287348761) (lf 139104127590605) (lf 3391797)))) (node (node (node (node (lf 1245321) (lf 3227973) (lf 1245321) (lf 1245321)) (lf 11437512784544570687526) (lf 15101272217) (lf 61030076833839)) (node (node (lf 101715094446217) (lf 3359091) (lf 101715094446217) (lf 101715094446217)) (lf 6644359235) (lf 140202699612367) (lf 2023651)) (node (node (lf 123705863954585) (lf 131953878499386) (lf 123705863954585) (lf 123705863954585)) (lf 8560262142083443769480) (lf 108203214782563847118798918) (lf 17181941996)) (node (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 62128917192777) (lf 109412288167125515646877738) (lf 3514795))) (node (node (node (lf 1812111379) (lf 3195219) (lf 1812111379) (lf 1812111379)) (lf 136901614280857) (lf 104576584825608357357961290) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 3375485) (lf 120409073885339) (lf 120409073885339)) (lf 15369543875) (lf 141302345490649) (lf 7986798679)) (node (node (lf 3557072931) (lf 119860189937736) (lf 3557072931) (lf 3557072931)) (lf 129207314768067) (lf 9076843046387410583718) (lf 141304358887615)) (node (lf 7449485359) (lf 12470404365078690807826) (lf 62129722712141) (lf 3326223))) (node (node (node (lf 10537345173) (lf 3318163) (lf 10537345173) (lf 10537345173)) (lf 104466155389082) (lf 68725987057693) (lf 111225898279995991730552880)) (node (node (lf 6241624093) (lf 1245208) (lf 6241624093) (lf 6241624093)) (lf 113812943986883) (lf 6913024067) (lf 113643749955257345633878072)) (node (node (lf 6912598055) (lf 138552827412566) (lf 6912598055) (lf 6912598055)) (lf 15906513101) (lf 7584161893) (lf 70927023808609)) (node (lf 16040583343) (lf 122610110881991) (lf 132507057873101) (lf 3178789))) (node (node (node (lf 117657945956498) (lf 3457383) (lf 117657945956498) (lf 117657945956498)) (lf 8523341871) (lf 69825364451359) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 123157382692916) (lf 10805829783) (lf 10805829783)) (lf 99135754527527676485877768) (lf 59930162274341) (lf 8389615723)) (node (node (lf 10994736881380318609451) (lf 139653010145376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14966989007) (lf 136904835899593) (lf 9482770506747171700960)) (node (lf 1482805) (lf 66526963769417) (lf 8855504637150434525356) (lf 3359031)))) (node (node (node (node (lf 1679517) (lf 3375433) (lf 1679517) (lf 1679517)) (lf 11437512784544167936022) (lf 136904298930377) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 3506547) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 15235326147) (lf 8265145767599913156766) (lf 8121131061)) (node (node (lf 123156108132504) (lf 1638472) (lf 123156108132504) (lf 123156108132504)) (lf 58829979639883) (lf 108203214782563297027211302) (lf 2072812)) (node (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 132506252353743) (lf 131407411962059) (lf 3227913))) (node (node (node (lf 5570224147) (lf 3424599) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 122610245001371) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 3473789) (lf 120409073868947) (lf 120409073868947)) (lf 1026932878649893058) (lf 1153045214564909264) (lf 16712130791)) (node (node (lf 6778363941) (lf 128656283091016) (lf 6778363941) (lf 6778363941)) (lf 5167996997) (lf 62129454243941) (lf 140204310257855)) (node (lf 4228243495) (lf 1769620) (lf 68726792478797) (lf 3277077))) (node (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 1826911) (lf 141303419363561)) (node (node (lf 87971467575444) (lf 123155503644696) (lf 87971467575444) (lf 87971467575444)) (lf 127007486189767) (lf 106993846205060452603936802) (lf 136905775456441)) (node (node (lf 15436464295) (lf 126458467762266) (lf 15436464295) (lf 15436464295)) (lf 5436465223) (lf 66528037642313) (lf 70926889525345)) (node (lf 7583703085) (lf 999917878962077846) (lf 130307900350637) (lf 3522857))) (node (node (node (lf 13745439023113) (lf 3441003) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866527) (lf 123710025195735) (lf 958563)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (lf 128106595147973) (lf 107598678058756990325784612) (lf 8523833435)) (node (node (lf 129204227498147) (lf 136354743648356) (lf 129204227498147) (lf 129204227498147)) (lf 16040714443) (lf 1117020816129425608) (lf 1157564758855909600)) (node (lf 93091568025198314593337364) (lf 15101272279) (lf 1957999) (lf 3506487))))) (node (node (node (node (node (lf 141841429446674) (lf 3522875) (lf 141841429446674) (lf 141841429446674)) (lf 1507509) (lf 136904298930391) (lf 69826572574823)) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (lf 139650795946142) (lf 140202833862871) (lf 1007715)) (node (node (lf 8191210140627843104918) (lf 109963645616186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107132035269) (lf 1062977070778040516) (lf 2072701)) (node (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (lf 1712209) (lf 61030211084331) (lf 3219847))) (node (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (lf 466969) (lf 1794139) (lf 140203907735787)) (node (node (lf 50031738707987) (lf 3424633) (lf 50031738707987) (lf 50031738707987)) (lf 1613893) (lf 53332555735073) (lf 8523817079)) (node (node (lf 6644129827) (lf 1884262) (lf 6644129827) (lf 6644129827)) (lf 129206509478091) (lf 131407277777063) (lf 115457138711704186634747966)) (node (lf 15906218155) (lf 1080978823360118984) (lf 1071986469458690218) (lf 3293453))) (node (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 122060489179290) (lf 9372026984762365821102)) (node (node (lf 2214830107) (lf 3408255) (lf 2214830107) (lf 2214830107)) (lf 56630151028807) (lf 1153045214162190496) (lf 1144050661371723990)) (node (node (lf 319523) (lf 119861129461846) (lf 319523) (lf 319523)) (lf 6241755205) (lf 62129454243913) (lf 1153061708313116862)) (node (lf 12819243183) (lf 47834326425623) (lf 68727060930637) (lf 3244315))) (node (node (node (lf 5838659603) (lf 3391845) (lf 5838659603) (lf 5838659603)) (lf 11658900734477227884572) (lf 69825498701911) (lf 141303419347153)) (node (node (lf 2080595991) (lf 136349643374616) (lf 2080595991) (lf 2080595991)) (lf 1035941177416278210) (lf 15772475619) (lf 136904835801273)) (node (node (lf 10920940896786848202760) (lf 139652607492186) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 7449731147) (lf 136904835916005) (lf 141304358969585)) (node (lf 434227) (lf 1777753) (lf 132507057823917) (lf 3211569)))) (node (node (node (node (lf 13020446866) (lf 3350935) (lf 13020446866) (lf 13020446866)) (lf 4228325399) (lf 136903762043033) (lf 69826572574767)) (node (node (lf 88520954912905) (lf 3441009) (lf 88520954912905) (lf 88520954912905)) (lf 5570601027) (lf 122610245099727) (lf 811059)) (node (node (lf 1297054836638056472) (lf 125356808634426) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 7969930299079227113608) (lf 129757943210180) (lf 114852675792889672658419772)) (node (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 53331750395977) (lf 61030076801067) (lf 3416479))) (node (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 8120639541) (lf 51133398278219) (lf 132507192058063)) (node (node (lf 120407194837147) (lf 3539321) (lf 120407194837147) (lf 120407194837147)) (lf 1459221259950268482) (lf 106390194929471083827036192) (lf 8523800679)) (node (node (lf 15235113123) (lf 2064508) (lf 15235113123) (lf 15235113123)) (lf 120410416439491) (lf 9076870068535266394310) (lf 141304358953183)) (node (lf 3288719403) (lf 5839151123) (lf 1941613) (lf 3244303))) (node (node (node (lf 10268876947) (lf 3342685) (lf 10268876947) (lf 10268876947)) (lf 12752216234) (lf 68725718605901) (lf 62129856946257)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 12027664488512367419458) (lf 6778806339) (lf 113643749955258445950812216)) (node (node (lf 843815) (lf 128657222615126) (lf 843815) (lf 843815)) (lf 13758980293) (lf 7047274569) (lf 70927023841393)) (node (lf 16040452267) (lf 103367511405016791359471638) (lf 110016382146554406048989228) (lf 3359011))) (node (node (node (lf 118208171548823) (lf 3359079) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 69825364451415) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 1474612) (lf 6375596055) (lf 6375596055)) (lf 44535120453701) (lf 15772442787) (lf 1121531562716496056)) (node (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 100949364644900102929465414) (lf 136904835915977) (lf 141304224751841)) (node (lf 483379) (lf 66526426882121) (lf 139104127590573) (lf 3424565)))) (node (node (node (node (lf 1638537) (lf 3342661) (lf 1638537) (lf 1638537)) (lf 11437512784544570687510) (lf 16711885001) (lf 69826438324303)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6644392003) (lf 140202699612319) (lf 2015458)) (node (node (lf 123705863938201) (lf 136351925076026) (lf 123705863938201) (lf 123705863938201)) (lf 8560262142083443753096) (lf 108203214782563847118798886) (lf 17181941996)) (node (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 12396644407632502292552) (lf 131407546245323) (lf 3547567))) (node (node (node (lf 5570207763) (lf 3227987) (lf 5570207763) (lf 5570207763)) (lf 12416614552) (lf 104576584825608357357961242) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 13758963909) (lf 141302345490641) (lf 974951)) (node (node (lf 6778298403) (lf 123158724870216) (lf 6778298403) (lf 6778298403)) (lf 981897982156300482) (lf 9076870068535266164902) (lf 141304358756543)) (node (lf 3154468903) (lf 14564237461) (lf 68726792478821) (lf 3178773))) (node (node (node (lf 12147957909) (lf 3342687) (lf 12147957909) (lf 12147957909)) (lf 33539064504365) (lf 12839366271999406604316) (lf 132507192107241)) (node (node (lf 10805813403) (lf 109961363914776) (lf 10805813403) (lf 10805813403)) (lf 118210990497987) (lf 6913024035) (lf 141303956300009)) (node (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 15906480325) (lf 66527500738633) (lf 70927023743073)) (node (lf 8781505959783715651750) (lf 135804653084887) (lf 132507057873069) (lf 3408169))) (node (node (node (lf 117658348617879) (lf 3506535) (lf 117658348617879) (lf 117658348617879)) (lf 8523341855) (lf 69825364418639) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (lf 99135754527527676485861384) (lf 107598678076773038304280644) (lf 8389615707)) (node (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 16040730831) (lf 136905372803273) (lf 1157564759124410608)) (node (lf 33538661834789) (lf 53332287234073) (lf 9298240007368015970476) (lf 3408183)))) (node (node (node (node (lf 1679533) (lf 3408201) (lf 1679533) (lf 1679533)) (lf 1515577) (lf 123709622395033) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161576584) (lf 3539315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13624729795) (lf 9371954918371161129118) (lf 8389566565)) (node (node (lf 1335331) (lf 1753174) (lf 1335331) (lf 1335331)) (lf 58829979607107) (lf 131407277777123) (lf 2089087)) (node (node (lf 4094009381) (lf 139654889193596) (lf 4094009381) (lf 4094009381)) (lf 132505178579145) (lf 131407411962027) (lf 3178765))) (node (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (lf 34638710399019) (lf 14899962058) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 3506557) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630279) (lf 1013431976446263456) (lf 16712130775)) (node (node (lf 6778429477) (lf 131954818023496) (lf 6778429477) (lf 6778429477)) (lf 6241755211) (lf 66527500755045) (lf 140203773386943)) (node (lf 7449468967) (lf 14497120404) (lf 68726792478765) (lf 3227927))) (node (node (node (lf 1677910035) (lf 3490145) (lf 1677910035) (lf 1677910035)) (lf 68723570860061) (lf 53332690034775) (lf 132507192074449)) (node (node (lf 1302559) (lf 125354526933016) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 15504023779) (lf 136905775325369)) (node (node (lf 3288653861) (lf 128657491050586) (lf 3288653861) (lf 3288653861)) (lf 6376005711) (lf 8121098345) (lf 70926621089889)) (node (lf 1369155862660497452) (lf 1108007568621101206) (lf 139104127639757) (lf 3162411))) (node (node (node (lf 84628054252196339615170568) (lf 3309933) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015844126878) (lf 123710025195727) (lf 958547)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (lf 119311039013063) (lf 107598678076773038304034852) (lf 8523833403)) (node (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 14966972615) (lf 1117024664621465800) (lf 1157563659344281824)) (node (lf 93091568007182266614972436) (lf 14564384969) (lf 62129856929895) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e2f18afc96ab1b0c3a04b538b622d42520c607059229043924b51899a13e2109c2130a351ebe3d780288f071e0c3654b4f89c214325a6c5650a0d2d2e2fe867494f708c453d485f90c2217a5a4c6f50b661c322cfc24f0b3e1a5a5a3c05d042d2d1636183de968721642554b418b5e142259fc6f904b61c424ecc7390b49216641c88588f97001c4ec87ca94d71afc5354b3d8d3226c42e08782967728c445a48c38ca2230c59cc8c511152cde32485a4966b2af43924b338bfe2cc62698514965b1d7c1fa855d165a1e443654b2f89de1a5a596c75f072a0fd42544b2b84d21d0a592c04716492ca611d820a964f08e402b823a964b0a9c1df4b2396121a5a55cc6a3027e28ba3facab90fe92c862078ac096071bec5814b1f82be194a58ec5af09ed2c6e1678a3f947e00a258cc2df0ade102c18a4b17829e145a58ac39509511e3e0a786930a2e1e3c44b4b13842a2c4646487f991521fe2587c8c910e722a44394b0d89ce1692585c84110c21ff2584c009001613c2453c83b1172225a3c8c791114d2c1635c8b04960f20e44514b0580ca0f32581c6010e492c0608584ae959f2b3c27c4aff940613e2525c6c314952bf63b1871495f7184428a4af988ce1c924dbc9b710d12bde1ca865095eb1a6c354853f0d952bce308851695e30aac27b4aef875a1e02576c5af0e392bae2db870e95d3053c28c4ae78e0607bc3494ae58d3613342d8855109ed1e16459878493bf277c0144ae383ce085a570c04b03f926e635486d08f3f1e7c00c47839372229a3c0c7830f012b7e16483ca95bb00a430f87b310aa221a413c8b1104d2b6e1aa83530a0d2b660ab853495af18c456ac1570a612b2e1718aca95a32b442b0855512712b4e318867695a32b444bd4083845a00440414ad18ab624fa3f9c5430ab624ea3cbc7f30f2e1b32567ca030d952b364648a830d95208e4498822959718bc2974ac989be142a25cc4b9013d2b1e15f8538958b015c1064ac384de2a6a560c2350dd92afe10f86ec957b294445a4abb8c4e284255cc8c510c9290652083ca907b22a441e4839918a20e255bc41b0ddd2ad65188864901b1ec4442880c95671aac269854515630b2428a4a8f89c21a5a428c35f151d1e5e3cb88ae8f6b22c4428478d80521e343da4aaf84b6091a556c395095d2aae43788c510392aa614c82e6954f1abc30d8724954b17940104165915e05943eec7970fb91f6645487d8954729444324aa1953e1c422f5c2b90a0d17a62f485ea953f26dc3f74a9d8c0e132c28a44ff8996146227dc4fb0cfa13fa54dc4670d621ca254cc499152f19043a04a9585be14ba549c1d100611e463c8885c952315ac3744a8f86c21c92404c80904cd1fb645c87ec90cf22e443345eb8bd60082546c8ad0f8321843e04a8b8aee1ba2544c2b90a152a1e308851c950b0adc1dc4a838f22229a3e1c8b10f852a06394836d0e4d289e35f8a2694ff1a643674a7d805202ac3d687c591661f1253dc69d0d9d29e6529872894ef0f2c1b5872494eb183439247998f32230c39447db915621d428b47938f261f6a3b2c7650e3117be2f7802094c31b0c5304a738c5a1d0a538c711114a29be45c88b694db10043774a6b88021bb23c7c78f10e129a63aa84610e51299e22e83de94cb121c1ef4a6389260f92530c48707fa0f7a52dc69d14b5297e0ff8a5d8f2e1fca52dc8a511721fb40ff4a5990d61fc252bc7530c0e1b4c52ac72714a7228c528c8c51185293e51888a2949b229c454888e949712441f24a4988961c42340c2c70a29080e4118893115507e60fc86810405291e12288018f322002522c5670dd1209645586d08f2b22b417987951049290e20b86e8948320f445488c8947f1ebc40cc8a1103128f636282df07fe0f82500ca010fd928ee3b986e894731a743684a3783d2096c0fd4a358e9a1b32519c1e70442053c0ff85190fd628c6462886e945f132c27c4a2d80ae08d41044a2b8d761da421086ec9453014c1de4a2788020f7a512c1af02e1288e285850906ae179c0104a218702284a50fc1870b59287626685b10b25286e35e869694331d3450bc6a70e4d285626685b70b21284e0ea803094231aec3b38740941f0d440d38020941b27b4505c27b04a1282605d8030940f09f413d8030940b139434b4a0390ce280645c88a493ff01a403389fa93fb1fec43ac89310e927ee0a98155137b26f400349f98f0601a43d5802893ef1b0c13e849b0e9127d61288105088121ae3c9886a93e7019410b49f1829e08524f7c73d0d2d27b624b89eb892a00c24f4c6c113cf139c34b49e583a204c24f1c63f13c318f401849df8f5a1e1e00c87870f4127762ff85168f031e0400349db800e00643c088b10f3d2766458878093af08544eac8a313a723143fa49d1834e093a4e7c71d139b17842ef802093970ccc4e4c495087d271e34e81fa938b151436549c38d6609bc39349c185be0f6a4dfc6b50a2926f6014878511661eb24ddc7ad005126e638689b78f2222ea36ac29d05361692369c6d50cf21b4a4dac5450d521b324d9c053041926c634d85510d9926be02b83be935b015c10549ab87ce0ee415c89a9935225241fa893293530fac1f78936934f089447749a5934a25f44c3853d132926964d289770a8a25ea4d2c53f0aa226124d1c94b07d625a24d0c0d90041) (ReplayFast.packedGroup 6 0x93a1c6c393071a277a626c305061219ca625c06507a13126119801102d1311e2f9802105761432622c1cf03a604c2621c1570a7131060c38bf30b4d30fe5f985a4987b00bc1bd85ad112a062261dc56d0a5d30e637c86f5122530de35686ca986b0dfc1bd82a49867040c03b4c3186fe0baa617c6f70dea257a579c4d30d5e2bca616c96d0896257a615cc19120930866108c29932616dc4c04c27932626644c58c258bfe1642611c0ff017d30864c98c1b1301307e5738c1d8b6e13da60dc4cd09ed2e765ce898d0b6e25ea60cc6b304de1ca2574c9811316132c35b8ae8982f0e0c324802b0941305632e86630b49304e37c86f3123530462768696981b3034607cc0f07ea0fec46e4c0f926e0fe446b4c0d92e2239c1fb894098170ac41874a57953a295a604c10300f1301e274852e976b15542af897c973b16cc2e0897892b725a4225895a953b2a744a483f311b92e3637b86f912152bae0d285a6953b0fac1fc88d8950f0a6c15988b094af25c44a983ed11cd28d647a88f307d623fa462c25b0df217044508a9f0e1d22e626588b3829e210428c83c7878e0862458c5a5112a17ea454c55f0d561b32450c13f1449227e19a832d057a0ee244ec417113715bc3774899866a0a9244bc4170aea1bba44ac5a5034e16b209ec13d145d224e3a78a9c910b1aa45da48638a862e72430c54514ad21563a88b8c90971bd457548478d5e2a1a407c699146900664078018800f203c003402990aa00a2414c85510511e9644287a48f1722143c547b391421eca3c4c8a10f111efe45087be8f7722843dd479d91421e721dac8b307692116459884a8fc322cc3f047b991661ee23e7c8b10f9d1f7e45887de905722a441548419172225a094c8b9025120de45c8846900722e440147d3918a1f4a3d4c8c50f51204646288448f6320443d848079022201a41ac86110810dbe449836e8d27227c3494833913a1a4a415c8990d251f4e44a86928fa3226c34944dd90c613721dac83507691f3e41983b48f6720dc1da436f90560dba094c7d102511ec63e981288f531f3c09440298f6600a23d2c7b1005100663d480188f471e8c00c478b8f4a0062003c78b000d1e263c48006943f13bc50f4a9d8a7a2a72519c6b7146509e63038278976b0fbc5da4bc18d6a2f025bdc5c116f52e763518b9c956b132c55a4a578d4e295a59ec75916792f8e3508be297cb1acc5f24bb18d662ec25fbc6a117d92ea63ae8ba8977713845fb4baf8d722eba5c6c6b117192bae34f8aea95871bfc5614ab38bfe2aca543c4d3150d28d63538a34967f14f45dd4a738d8229ca56cc6a1167d2ae62a18ab895af13ac56b4a3789d62b62512c6a1146d270e37f89c294331bcc50c4a158dea28520cac19514492e6e1a78b9a980b0fcc5824c03866610fa600c2e30a712ffe19985a497fb0bbc3284bfb8666139c31c85a4916f22dc3674acb8d8a2b2a54ac6c515292fa62cd84448fdf22a43f7487b8d8a1a5a3d6c8b910f51e863798bed0c2e00a43d688b30f422fa42df85bd00312fe60bb81d697ef176c2d2834f0a0d22de45b88a497eb03fc1284bf38baa175c0104bf181a61c423d5c7ab00512fbe36184870e892cc61648b30855f0bd417b828b055d2fb622a8beb84c61c425f4c70f0e1a098c130845300312f9e0e081bf04292f9613b846d0e512f8e025826303f92f8606981fc8f4f006442a87a697bf11bc5eec3ab07952f6e37a8bd98b661c3a5ebc1e70d720194111821916160f425dfcbbf0ca12f56379870e8f0b1e140034bd380320ab43d18815914220525e8c04703f92f3e095824e979b1bdc225870c916f22e445b870e97971adc406c15309ae145a13cc6090c1600a44068278979318443924bc78d7e1bba5e2c4910e912f0e52786ca97832f0428a4b398ca221be59c886e97831a341e74bbf8e1e2a96537888c8be7179c55245f18be2007c2f94bbd89f213ec26782ac9777132c35786070a2d2ee635986b912ad2ede4c586b112990a0e00e801b0be90a06141802b05012ed62a582c90d962c1c1e84bb39176217422a8711019a12aa5d8c27708f21ca25d7c06507e20f3a341c6830d161b3c5d6ca01138d0d761ae83ca97571aec3b386e897530e542ff85470b6619425d3c3550749225e44b8692974b18d45d1c27b0e852a2e35f840b15152e8620083bc973b04fc5ce8ab8973f04041f24ae7899613344c148a78d722b9c4538b048f5722c43d54b9d94b207ea5cdc29b06712ad628a8ab509ed2e6634988a707952e5e3bf8740910722c44414b9583d207ea5b7c6b516dd2e4e3b086bb0e812e460f389f2971f1bd42db870c971b1bcc57c4b8b8de61c325c4c53d09ed2e1e2d7850c970b061c1294b838c6e1d025b2c6f316c92e061e482f496f71a7c3ae85530e1a26dc27c4869915221a259dcb7b11952a7637985c1153a2cec3864821915220825bac3ff16e92dfe26f869696fb014c10447ff90221ffa5bdc8750a292de637d872696ef168c12a4b6591722d925bac6c513812dce09f81fe96e31d8c31686c10e812dbe1e58515107f21d441f4b6d94a61c925a3cb4707bd2a4635e8a90962b0fa458a4b6b961e1c925b4c6c513cd2d9e2b3853096cb22dc3864b63857e0f2a448c89311212d8626f850896bf0b241ca82f096bb159c2844b5b8d860f6a5acc6c30d2d)) (q (ReplayFast.packedGroup 6 0x2104125858f0c3d332e6658461124208bc65988a50fda2f8445189d31156208c40188671a42117422080a3094a119c235846d0dfe07a41378727049606ec38e89bb0f5e1ee43f0878710320d1c2dc8d490c0205cc0008135009a07fa6a4cd4918ba31b42b182f1029e000c1694be183d22f82665c4611242119c22e81e9199623a44aa822f1966100c45189d304de317410b814f00ba262436283de9997117422080a3045e32cc45288ad10be228c4e9880310ce3484233846b08da117437f81e904de1c9c123824b04b206ec38e89bb0f4a1e1c3e6810f199612c41c78d490b73178c2e98925125204fc2ac85b89a93254449f8c5d16ea053c4c24d478bb21c725f0c25917c135163f081729a8704d40ff4d418bb21432570c1e904b22b82690c22f1a41332e1c68cca9a7f09743878199048931fe3078c7e9a7b173409e4c8f83de323a523ca4711dd34ee02880dc98c30d341d24a479262248c5238c771242112c2308ad9116a29446304d398896118456c8abd0e51291e52389309a67132c2a184fc948f34cc491484d83d2096c56c870f0696291c22b80cb01a6091c0fe87ef1009115e22b878b109934ce63b826f047a304c1108d329a6f00d40264d3382c234ca43fc87f02c307a412d81609a67109c0f4825b1a6622ec45a87ef100229440fe82470e5200d423680ab0f8e1eec53e804c9a6b0fe453d4d33884e21fe0f4825b15b2114c43f87291192231c3f787f91006091c3e480e7042d05865fb88bb116a1fbc40081609a632fdc54f8be294fb11ac23681e904b621fc45d88b50fde200452881fd048e0914393804914f921fe235846d03d2096c56c870f08a6291c3c387a7137621fc69887271192231c3f788030f92091a698c1e904b618640dd860f048a173c40287ef1141291e0f48a4698eb31d40264cb988a632e2697c033075e0f32634c787137611ac686885108a631a42574d2d865a0e92607c3e7181e34ae15c83b89a532e5412b813513b5349e15a83b88f9307a412b81fd0f1600d43e480aa9a4b1fb4691cbd1077934866558d1f94021b3a523c2570332291c3f54a7788ee29da68ec36b079534362358d0c9a371af429c4d1991fa181c47c4d178ada2a5268ac4e10a11344e095818894cf1fdc46382170e5201745334d118fae058a687c7d310ca13e2206c40d05be0f820dfc0a3088106d60da81bf02c50a46148884098db085c5f38c6d00d5343642884a89a1717a44e68d06990b24946528571190934264bd860112f1341e4948d058c0224aa12bc25702762e52681c42318dd33fe63484aa99cf15c4375408789de05f42d3407d9336339c233846b08da11741178087114a1fb465588a313a622ac411880303d233fc391807d04b205860fe80c9048d01f62fe89550fda266c117816103fe085c10a8be7006605140a789bb13121ee43c384df0d8a2dd429c804d12860afc1fc807d1a050ed61da884082c317f44cd822f042e08545f3805d028a053c0b089bb13121e1c26f86c516ea14e41ef8943057e0f9c681c38f05e93406008816699ff266c1178cd5010d339e233895508d611b44cd822f010e22943f68cab10ce25fc09f85590f2e096466a85b919ce26445b4898899a7137c2e88cd299fb13842ee850c99f7004417b4cf989be334a043c6cd0d9e14ec2ac854d0ac60f9c1f583f912fe26244a18955010e23a21c9c5c307261942673c13f09962ae430e8ce68b73133430c85b899ef043c2564cf5845e24b2679c5d917351e5e09f85590f2e2e52427c13f09f5116600c884f08b129f60dd8a7c99e300d46484cef86f62e6a655c22f03d232aa676c60713853296652892499d70e541fb84a899d30ecc3c44ce789fa26ec1a4878699cb11844904ce387ee00443d782f505ee2064670c28b05a5337e1ca86010ca1337620086bf0dd1336e0ef816899b315642b18938964b219c3f684fd164a07fa66bc601138533564518a511385334e2b2850899a318444e14ccf89b233361d888409997043c2584cc98216331e3d58812998b100c1dc4cb789be32da5b6cb6d0d99330e3088cc18e4a23245418cba810f0ae451e82df077e021c1894cbf889232e265ec53b1977269c3664cb9871e12a265bc5e30a1132d65ba8a3d152a0e0c081849e996708bc3674cb195b60e92657c22f0d9932b6365892c9957095c09d89c6995321d446589c2994f053c5794ca58ace249a651c98d072a24f2650c8270f3d327e643872490b3216458a4c9b983209bc110814f1935327627085d90a11326e5888c5c99330b245b74c978ae2142264ac26f13e1324e0a78926992302ac02687bb0f8d323e1378216991b134c30888411917231c3924c8987020b92643c927190b181c4954c8389be159c35e852e99030ad41524c7f83b619522dcc4f9137616e43c34c7d84e609c44ef4c7b8ad61baa637c6bd18dd31e605389da98ef1c644974c758f761e8a639c22d009931c6137893098c308f46304c6f8ade1ba23e2c7c5015131b63df87ae98d721044634c69821e1e2c3e64c6786c60b44003881a98cb132c42047c58f8a26ea631c3ab0799318661586ff0dfa242a62fcc5f18c22564237894898c31184233894698bf25d44ab845f12cd31760f7821498b705e42d44c5992e2112c4b14c578932315624d803098a70dd41bf831498a315544954c4f830e) (ReplayFast.packedGroup 6 0x1bfc0f48d311146274c528826f0e4e235430389270102247c20486c5168d020622e823d08de248420a858e806724ac67a892d0dfe128c2af8d31114a22ac45188ad0fda22444118a510f82095c570811115021c9c303860f123a249c1fd8033123e1b1404041118abe1bfc48e801107f604446a54081802211741fe83db07be0afc02e82f501020e4407289c0822321441b482f480672b8400882570dfe11e423b8d4b0e4e183c3d289bb0f9a00cc0888391170202026a5c72318fa0e44328834919f5352654f8d390eee33d4495826f0dfe35246a5872711922a0c6a64d4b8bfa18043038d4b1a9b34c44964d4b9146274c4948927123e139c36282df0a72051462e4d4988de117411e89210822163a6a2c4111a5534e637f826f0e522324541892d045e24ac698c55f0d9934861f482c91a17145434683ca83770fdc0dd4cf799c233cc3cf84530b8e1c32679c45504be1c42678c8150f45339642e8bb319721e7a670c25d0b9317243874b1f967e170458f8a2e99970684387486184de218265bc14f18b932ce1dc8c9b85362dce1a782bc953f2a7c4774b6380fa0f0259dc2c905e12b1e1da82f0953f00144984a7d8582108a523c3ff0771270601989ba913b100c1de489b8366059a002c005124521fe4dd86011a89058654f81fc800b001412d86ff03d2226c230846d04de2274110816110fe22ec45a87ef100207f46788246913b1bfc0f4822d1a62118453e489b8dfe09bc69c8729118e29bc110887e88b3186c1638b3b154d112615c83be88470eb41e541dd83ba172432943b5907220721c6c56f15290a5e211889a84b30a54168415f88162702002c3b5000a24ba084c6bd113900ce1168ae104ae1e1a002c005148e0e3422c876d11921fbc49588cd10be232c44887f90dfe07a449088d508c2106c1378221042e085464d825700ba05140a389270d7a0a5c00b891d072a1584019813f02be32945638654806701740f481ff172a011c01982590132013408487bd095a11243c54ac78bfa180429884e712510a5e35e8461118e20dc464883d0dfe15bc51e891f075620ac16984c9052e2d8c29a44598dfe08f4490846118550e3652380050eda07a403d822d08b223243f787f9124224ac00a8ac70c1a183c30086071252249c137823709ce1af410b889d00c224741c689ba958f2484230892b045a23243f7825715c207a4563891d07ee15845b94ac7918e08b40f48417158e14ec2b78575196e249a563c92b11962244464886919662bb45634cb7924a04fc2658b24958f19441c38317054e0ae45634cb3925615242aa8927124a0ae426f83170a0e0c4c1aa8c8586e60ea222cc26f0dfe3394394438d8ac200441fb8607124e17f4230822d15c2095c3c3838d197e21744108cfb05ea0aac15f8c850a5d0ed6497826f000a1bfc0f48a470eda0ed439388c9119623343f787f91122217c4958cb308b2235420d83bd008e088410a81ff02be2bb43294ac7909e249222cccb3084e07a411e822d15c2095c5638401082e247c48e8467072a2c5422c8650958f08b403d83bd0772163c023807d03fe111409f837b124a33cc38e43b5800a0ed446a841b077a0154685871c876b17f452380050eda1bfc0f4807b045a24ac65986010c0e08dc49489270d7a2274273891d07ee00441ca83b511921fe44108215158e0bd21dac729153611741da891e996715842aa891d192b2494636c4171a550ed65d0807d08810dbe1da843e800b291c00287070ef10c6e2e88506800b00144648a83063625cc4b8822f0d9a14ec2ac854d0abe25a44b58cb712dd0c6e64a892c85a7113463642978756233442f88c7106e23243fc88cb0dfe09bc10a821702960f140338069071a0c6c224843505a60a5c3e5431b8f0e1e7c4dd87810c1a0c6c1b74b73845a233442f88c910421fbc0088395197e33ec3d182a7102a0f04157804716e5325600288c9150608bc65986cd07d60fd42a6891f124e08bc3fc81e904de085c02e8a3d1239033e1f48395162a033c257445986961162002c005124516d61c885b50ca131b60528436983310dc19f843a958f0514563477580220bca2dcc07d08890ed607f844485a70e3467b424b821e1e943e640058dfe001460c407d81b2010402d40398dfe3062002c92d08ce117437f800512aa00e44c48b7500fa250a01cc6ff007101f62b1807c8073153403e4005807208c41fc86cf114a22ac411879308c21bfc690826f0e4e001449041bb80220bd467082f6800b08c43f68ae11006117437f81e9047a163c22080a304961c740dd845d087e1104433846708d611b400289bb0b721f844a88601129e05cc19a89cd023e049e059800e800b06ec233846b08da11841ff82d30c0226ec3f081730002001409383b485a72474008856307f208c4233846b08da26ec3d780290f0e20643f4838f03be0bd417b81670516053c169403988ce117401c83f50eea25544a1822f16ea2624137854d029e1b344ea8c5c8eeb0fd41f3846108ba08bc3ba86cd0a9a31b462f893516ea2572636c23d0b1d1dd622e81e9047a228c4e9858f18be24d45ba8c9512b9163e1dc83bd088210fc06c8041017e0a6c1a7802d139e0ce201cc46708d611b437f81e9148e332c3ba822f1966193445288a31006274c13789c317ce31b410b8215005200f401c814f110e))) (q (q (ReplayFast.packedGroup 6 0x20e468583cb07a2186c34683ad075e358a685ca311072342a6f3c235002937962498de3817211026f0c401077133a61d88ce894031b1416f8a3d1a2e301c0368a009bbf1a7c3ae88c48f8b10ec21a80e901961f126eec3a3082212f269ec69f1a7912a665c84a909560e2406689de9bb724bc440c74d1261173e00c88810b9d36ee4d88a0315c9357e6af84409b0b079c35c86a31b09223e33e888e996f32dc35c8215042e053c03288e0996f253448486b7196d108e0a0869b1b750a2e145842284f3088413c4bd394de21043868bf7051e114c5e94dd986ae0af26ebc6fd08de1c926eac41900b5374e1a783369ba317045174dcf908222943684bad844a1ab40f38bad0d99233e1af88ce9b9b139c36085389b9701641064dc98d8a14e26e3c3cf06d20f324edca2f027a276a6e2c14d036a145a4edc13713b5370e09c81eb03fd37062bb841d0dd136fe20e8c6e9ae3139c31d8d709b7b18dc3a14dbb872e09843414db988de2c0a6dac0111b6936de1d58db6899f0e1c0ec867285530aa426784fc9b6f11bc1e64db585860bca6d9c4130ed21bb26d8c6fd08de1ca26d7c3ab08be0f326d6c43f1b570e0c2d24da98c7a12543a440e581c603943944da78e9219743a24da58df21c3a6bac69d1ae935062708d409b4717445a74da18ece2a426cfc6f5022136763b98a909b3709ec1274d9986d214526cbc1d5050d36560c2827b04a90b1623b82c50795364e3008b789b2303d403c4d8f8b5e16525bdc13f16f536361648bd69b171a840b0870e9b13185c3d54d8786ce10ea077c6b304ee085c07787289017172c42783470e19172613085c884cf099c3c5880a9b0b132c5cc4d8386ce0c8614683209b031ffc10c4d7f8d761d0a6bec069079909963c5880b04c935ee24b843e8f4b15543d247db8d6e053c11487db1a6135e62ff84d30f1d2c5622f8b149aef12043a24d7584b622da6b9c27517ce285a6b8c1850b4d35be3128d169adb04342584d6b8d3a156409f8aff95fe1b325a5c1d9070e2d2a268c4cf09a21e026b4c4c30dc212fa6b3c835175d26fe16484d3137d359635c89f2990b0c4c64283169ac7146403189fa9ac31f4c45a4d5f86f6111256fc6b515bd26fe2ff89be9abb0ff41de4b5182822d426adc5dd0bb600826acc14f09aa086403387888bf3007400d85f89aaf1ad41e7883f0a31355635a82c90a9e004428c8aab05e9354e2bb83169aa30b241f88011175e0ed417a4d4f85960b344de46938ffe1a4a6a6c0b50889352e2e885089a930e8c18a4d3985320baa232c3ed08ca312a5fec1a704a509e60f3853d09962ae40a788651462274c28b8219042a03b413c4b3f8ca2293436641b781e612fa092c1b7024a05c258fc4c90b0e13da3e8c86711191e9635184cd0f4a1f42449c8690fde13e4447c68f03f5222e1de807d113e1112437c0f90231214619e82ac90371e9427b43978d3e09842e6870e868713440f58840859f1d3c37985c10d3e132c29e86af0c0e2c7c393872501e221bc1678515156a224c4388873068e219c537888f145e1c3c32880d5033e1e7c42887aa859f1d3c30386af0de62c7c393886f0e4a14f426585c10d3e0b3c447888d10d229bc51784f70e1a1c3c1a380d5033e2772167c6f30e9e181c3578b1f0e4a0da4445872710de03c429e84cb0b821a7c32887ab0f1a20b440d82cf09ee21ac45e870d068a12941cb42cf86d20a2c1a182cf08ce0e5a58fc6070a7a1d3c34f88c9119621a44398891163d222e30386af0a7a132c3a786f30b821a7c44587251192232c434889117fa13da445cb3f0c0e1abc29e84cb0e9e1bcc2e0869f111e2234445886914de294451784f70e1a1c3c393819f0556035443789dd8f0e277259fc6070d5e14f4265874f0de6170434f86510ca60e4417784f710ca21ac52888bd0e4e1c34387886f13ba03540ce878690df181c29e874f0b8206f40d98b3f10de194a5a6c0fb00e52af62748a0189d6003a4eec369119f03c44dd487f842e06f410c42c1875a0b041e7484d89a62772417c5590d99201e2398aa68f2f08bc3cb48058ac6203a3ecc3e106fe2aa232ac3fb07e2254a2c3c2a70771095e15d8b4c832f00fc02d41358ee21c62075ca0103f900ce090819702e5009e0198a9f004e24ac137822104b61bfc0f484a30b0e195445d88b50fde20045288a2504ae091412382710e4e04d4075887e8f9300a43f146558dfe201c42645878dfe11cc5408abd1099029e37f88051192161a013c25b0dfe07a4495826f0e52232446388cb14de200c4488ad90e1e338412282470b5e171c2e085b304421fbc0f4825b03fa289409a80cb0fb21bfc251878b0f4e1e1c3de87e3105e05cc01180270c1e076c0db87c90862029c41584c9119e14ec32a816700220e5a467c5091249201e23a847304b61bfc0f48ad919c210b42278451048e1e1c40389bb119e09c22c3c2450b0e1c9a63bc8b5102210d2460c8071181029e05380a500992e0617e829905792d4e2aa87d0948b1af4522403380662a7c5a3c9c1125d2b8614f837905c927063b787188fa304fc5a947cd8e4a2c0c30389828f4b21ac3e842718dfe09c43cdc60f0e4d17be2f685ee806700cc63b458f911a194226ec79b002504462698840800f001c26e4081857215a45644033953e35243bb8cf51a7224ac019892d08ba) (ReplayFast.packedGroup 6 0x1ab43664aff8d362bfa76ec0c1004203f476dc17b049d3b6634f86a111ed3b5e1c180309dab18a4769c62b006129262138b8d14913b460278e3c9d9f15642a6897684cb068c13246a98d5215340a789d793ae1b32766c24f04a205fc765c0b500413b2629f869d028228bc0d189c69d8f132c29f84f69d8b0eac22f8ade9d87100c1df4e0d899a3832760c76b17dd3afe274800e9d7b138c272800e9d771a8402481fc9d731adc51889d31d3a1a3c10c4eb7829e25aa735c69515110f8e3508df48603121c5f78b5503aa09fc73580f707c60c042624eb5890e2fbc5aa827d14422d6a759c77315153ac61f38699138a249a757caa50ca13ab61be843e938b1aa44e24eab9d561d643ad896e9d5725c43ae89949b8b1d644954cc987be2fd601f8072871304145fa42af855e332425742c7858e0e2417a48098442053c35b854309961a8c09f84fd10ca21b451889d30fba29747178519042a08646e2816303f607fc1b580ed033a03443d58808879f2b1c1e74a65880e2992754c3bd0782104415e4ea787d22b7a4b3cea7133e1bdc4b34ea78de61bf44b24aff8aa22bfa750c5a51d4216a2752c6950e761692751c627187e16a43a18ea189de07340c44ddb9bb6266a344c875119621dc41a86070d620fa43ab84670d122b7a74fc46714813a760a7854f0a3120fe16483f10d6a26fc41f83d09d370de414f83369d330034198818a9d2f0cb474ac021015e1102749c6430e913a4626084c3080a0e9a733c0fb1ccd199e2608667097d3a3e06d81189d1b159429842db85b60f6a745c02d005e0a1a744c61111f53a1e1c882ab05e1049609287df0f3d3a1631987409d0701c40074e8186e2318273fc3a709792cd63798b8b0d662cd273ec2cf11f939ee0d281e29cf3101c1ed4e778dea2cd45c74e758f3e1f7c0b84deb866a02f46f5800e86cf294440887290e4a10d40e0836715b939ce0ab8130983b133460e4e71859216dc55a4e6f83de23b26b0cd610e1909e648a890f04f22442736c13f121d39ae080827e9cd324542e0890e9ccf010c05f4e558e8a39543a04b8989962e22732c181049d398e1b8834d075139860c2824e9cbf126472ec63d0e81396e0ea86449cab04045104e4d83a600c26fbc5b70b82253c313895098d31d4463448b98a8622e213cc5c104f135e62a48d7899ef1be467b47838d3e1e0a6fac71f1bed00160fa8004991b1abc6464c1f8b06307a679c7571be92e461118b9096a714f46794b518b762d4257dc6a316a514de3578afa8a6714dc2994c698de631a245cc6b711712c963518b2490171a844054d798d6e35e267bc75d19ed009e38f80269c831a8c72047838eb21e0a567c69b159d35d637c8d748fb715343ed48b78d3222da690c6b51a4137de0fa80269a7f1be469f40058e3e0012646c6fb191932662a58c989a171ad46854a778d6229da559c54b1565224e35188928f2f1a6c3cb4d5587e235526b5c22f1ad52a1e14e8a86983f1a7c60f48c58d462312341c69d0d0537d63588e548d4f1a9c6fa4dd1899a37da5c8c6b917210b1635882c48b931a842e44bad8d3a2eb2679c69f1ba1179637c8cf284af179412b44658d721192670c6f919c12d463518b5086871a8c1a142d38e0a0b4a09ec5430279319e1498c66999f1c046674c3d870630f2624c5631891312e35c8c4a95f7134c57d4df18df2393269ec5431a792a663618a98971f1a7c5c749bf8a8e26fa6f7c6111be136c63588db09b6f1ac46db4dc38d46370a403c6fd100d1036362840c852f1af414b4c4389d6310a6e6c4ef1bdd36ce35d8db290a318dc6e6428d851a2142715c6bb126132062718c809a27072c6894dff86f238aa281c5031bfd2d360218b4c9cb307bc6cf4e5784de317272ac4671605394e004805a9ca31a9c235860d1be9337e2b08cde919f1e1c4674e4f8ea22e2a6c5c6f904b6362a726c6a104b61c3a725c6c10d2d39261e38b049c8f0a9c2854e459b0221e2721c5670d7a1bba720c221027e213c52c8b949c7f0fac6d74e3d88320ef271dc1870b4d38e60f382189c6f04ac0ac4e358aa21a6c26685b1159d38ce353861d143206f471743498692099a718c00b00b538be2658516905f1a6c4174e2d8d7e1a5a715c29f05cd38a62e987149c4f1acc23383ed13e62c2c6254e25875611bc56f4a87856a2a1a5e0c2c91781388e3948e2181da0f3270fc5670dd538761648d6310393476307827514310db61b68d1c94ef20e45288a769c3702f42204e198c3a28623c1c5c10aa21e0a70bc35f06da194270ac287049d384e19a843e9c231a9c3a9855d0d950a8615082e685d70a841754bc38d361b2c50184fc95671aa41f78bc31565383e05e82529c1b16dc27c4bf184b607f20fcc7ed14de1a6413181f90d062fc2705c04f084932661f78c9890ab21d446588549c13151c57b4e07817a1112702ca6f169109e635b82789c0708844314e0190ce20ea6ffc29d1bb131ae1d58c6b1b61350e34e81eb1a851a2634487248a6f1a5429b4dfd80ae0ef26fdc0a1013e013c03c4df9862a34e418b4dbd8d8236f26fbc5b10b2137d63a98724878f1ae434883c696e71b545b94df39236329c4894df18d5e2de26f7c1870b551aae35584670eaa1c941e5836b05a137b62a88c369bd713bc4f2c9e5049d37a638687110b8e097c3cf4d639462)) (q (ReplayFast.packedGroup 6 0x3d9c49887291f4e23244348f829f9f1acc35b898a9f973d740068fc91f9a3f2c2bd4fcd8aee19d41a982bc9f931b8c10347999f761c7408d8b9b087e11747e0803104f609a4153853b1bb63f243cc8f789f970adc53cc1ab00411e663568ddb1e921e644bf899f0d3629e23ccc2290d5a1a647d48f9b11461e646104fc99f76046c7e0803109d63eca53cca791f513eee08d8fc1006207345498fbb09ca04c241fc943132226244aa8997107e23a2781c74d1e0520fe032883e9f8b3f1434c86a111fd3f1e1ea82e49f8b266c34e89009f87266c4a189911312255455989969f8304147dec0fd08813eee7da802b1f760c247de4fbf87f223aa7dec0091e3e3e5c1de4fbb8056003400482bd003a02fc78f4fb98b6637c27d5cb9d1f5625fa7dbc70f121e096c47b4e0d8d3e38327dac4ef1f413ece0e88fb1830204c27d7c27d00613eb63a7892a9f5726442d889969f5308a43664fa792ee25e46f78f7b961e329a7a4cf491ef53e9654f8cbb122d3e8e60986ff12313d7e39487271ebe181c7b04fa183aa07342d34f9f804e23fa7cec99d120608bc4c586a913393dee7bd899e9ef33de44ce4f9b90ca21ac52888ab0e521b344ce4f999db22a7c48d890f12220b3c48a4f9781b202fa7cac9a91282254c1f489709f0f3dc44ce8f87133d3e4e76c8c211f061d444b44f91933e26445b589888237046c7c7c02f005a09fa572c97f15ca265a7c6c1e9155d2b9657289909c83263448a897b132e16dc12d8e409f1723e447988fb137e23c27c4c4d30a2d079635681e512a53e1e3ad897483cb1ab435a8986823700bc0f28d5f049a046c27285651ea9046e0f2800d023615dc15e834f13923a2a7c2c86910e63d347c1cf531db213f27a6c979129625dc49c82c90a6d13f627e8c1f027e23ea700cbb7128a267c4ab898b12ea0b2476c8c2107d238041e84bb79e9a2edc4ab4f818d963dfe34c869b12fd3df64c7897d183a266a7bdc6f30df626427b8cf7b1ee2266a7bdc74d0eaa25ca08dc1e502363a2a6edc8811bb53de64c7897d130e266c6f78aa3183d0c2e4bc861112ed046e6af80b5005a003424a89c9064a0de41b882bd06120c2c5ad811b1eef1dac25e411b82360ef45938dfb040e01f27bac9a70da53dce4a1895519322642657ccaf133d3dc63a889709edf078c7b6c7790ce932be4ba899d130230a448186ad0eb635aa0f2c02f195e357c1268f5d03ca13947aa41e5995e3d746af80b5049a15ec15b81e49eb7053c5b54f4f92863d6c4cb47cd9ea62e747a48f6b1e9e1f445db87cd119221a44398ed909ee25e44a58977137e24e23e8c9810d3e25d44a28993131630843e88ba89ed72e744cc8985131a25ec4a88f59176e18447b4c69f15693d9e4bf8989120220260f388089ecb267c4aa846712e53d8e7b082cf1e8b3d144a54f6192d6119c4a64f5f93322544233896e9ebb13ac50d4f5b933e25544c8897313121a244df4f59930a0b2449f4f57849a3d560ae8130976f1abc5db4f5395ce25e426989769ea33d3c4cc875112dd3d3e3a7875d12e93d2637986f5132532be657802d1e9213946af824d1e633cc40984f4d8d6a2eda0f2c1e500413d2e4a9846712e1079601781e49e93357c05a824d005e160415b81e50041268e4d1897c83cb07940d54acd959a1ca27a3caa309ed3d1623389689def254c4a5895115ca253a657c71d195e1aec50284950e3a32bc35d80091abe093405a843f064a0df477b87409e871d744914f418d721adc4a64caf995e139415c8e4b0afd3cfe0f386a8995f12546578a970af13aae755899713361d7c4b94f3d8d5a1ae44a94a978d822a5a657c4950a7610fc398877f0e961254016800d054e0c941998371057a10441de8697097e3a3c02b892d1e7a24bc34e8b9d195e21ac58f8924995f1ab44558cae9e7b1ab447e88fb11ee269c6dd4f3b8d8a0f8279cc19d08ad3cde74784be9e6b0a1c1284f3380420cb461f4f3183a20a1a03cc0fb008601e2797c6ad0a7e38bc52786cc8bd715cc2f54f2d84d609b44dd4f2b8b661bd435685ff09a6151428a85930f5a21c2794c6ad0462152c3684f2789be0f841ef837f05413c96244848500613c8e35687590b822b3a790c69b1371392641d87f71c913c7e6af8b9b0889347e34e86ad07820ee402383e71a3e07f278ec675038639ea78dc695187e2fcc5b94881910224b278cc515149e1b4278bc3ab08be0fac1e54f158c6e1d22789c4031bf93c4602b8ec298f314e429984df0b0102960528c789e1f07440ac4f0d98ae2dd2500c56d14013c2e03680449183096c6f888c1048d3c263e180a885b70ffc16d4f07896a0ee2782c3350b493c0e3ac89989e0318ec31c80309dff18bc3188030835319dc33781a903c53bf601082bb07712a3600e80db074e12fa03fc23300221b4c546807e82cb08cc00881650da53bee20a83bc9d2f120c74b4d898c32362277cc7550009326630884d319313bde017802d004203041998ef503ca17c40d54ef58cda198c0d54ef3888210fc05a832d00413bc635f840107b521be263886f0979242e381870112153bbe20b857717553bb657d8a5911412dae3088b6b15e53bae2ed8567190614c474d812b0b5932262988c890a69060e0c180309dd3190c3a14ee78bde1c72772c66b09813b8e3b187189dc3081c593820c9dbf) (q (ReplayFast.packedGroup 6 0x39ba567c56d09ce36f464d8c14904b3c7c1de881b81fe3e5a0c7c71d031e0a9c29d852308ba2b3c23e88250ada376c40d80a19f66028240dcf531f6627bc7dd8981123626744ab899f184230a44c581ef10ca053c114881b1462274c1e38518904b063c2918acf054e2092551c8d907de235a412c47d1f66117429d88251bb6028605089ef122e25f44c7899b0b6e00e45518c1a814308a44f78f7d0d9a24bc4528867014120967d989ef128a26744ab8c2107de21ac1148824959f148c22e89ef031e3eec153853b1f0e2b3c184856d1ea63ed46c88caf1ef230747d286cd135b087c4d64acf99360af400e84451846010429d9005041a2b3a657cdfd195d36467c38d91133a25d47df905e9b233ed44f78fbb1ef23ea460ec8a51146219c528905b01421ca2567cf8713de2b3c54f8917120e0fd448640a184de307204ec0a116fa364404e50639302264c4cf8c21136e2e3a830c919128626244cd895511d207bc1378ab1045627f46b249d59232266c4aa88e903de09bc1148d6513aa1b4282fd00513de267461088eb10d608ac412505d86120c1c25e505b923226246688990983b243c60e8912832302fc00481911de9416664d843ea0af0ef4593cb27040d3de648b826f1ef1415609f8900831f063c18490529eef12047bb50538a46125c78f8f970779148e21f8fd5005a2e6a096c4f1025e00c409686350e8619b40eb418f823615f42b686c10c5a326c15e87430e92007400f84450cda125c24a80bf001200c40c781d70a461a5a828c84b1249413e4928b8f1251413682686070c02260a826c9850c222632825c5710aee0af27f7c8a314a23fba76bc1051dad412636283da93d709ec4f55047844a23da822c2870e77041439d50439e7e260a820c61913bd3e7648181e71f3940fe5a683dca07b13bc7075037a06e24ba81dc95512022e4447450398c4e169a81bc92d206b1d6c491503389222d6a818c1010061403e7da899d131e261c80789949b1b243448d88ed120e244448488d3029e119c1f48d8c9ffb3ff44ab502f8d8e1a5a816c2290d511d5e49889230eae24aa815c7531255009e78180269e531aec34b4ba9857215fa552ceab131e266c4b88941130e26547948aa517513e2e7c588fca05326444a18955131226fc4cb502783aa1d0259dc937167625aa812c131001d408e4978dc59b8a24b2810c1ef1af13e6654f8f991231407e2928b2ea03b2cbc007501984b623ba707c045001d2e76497875112452b3e4f78f87153e244c4878919122e39b42db84cd159d2dce0e681c7035527be7bf897d0d3e266a39dc02d01fa2e6c223428593de3bcc0bf85a70e762a3a08dc2851f82046c14342859f8240644f5811b850a2e7408d81cd1c1e2dca80dce1b001d406608d8b9d050a405e70d8e13001d2dce0ea86d5001d0a165b98fc1173a14047d082851f822e745b9850113de3e8480acc0300612dce7e08b7304fd3f5621f844119363e5c750c30907792dce08d8b9d03aa3a8436a8b73065a003c1848fd507793ffe34e869b11ed3f560e381cd1ffd3a860ea8c5b1d412e7608d8b9d1faa0ad4809cf1f202302f4007500f909a2c3c6f7500d9c363fb421f4fb980620dec7034f29922e263c4cd89951f7223fa3cac99d128a240c4c5895711d60b2479480110f293fee49e8983129e3fec471500b9bde24440f4825b014e37c2804c991194e2622460c1e91181401e8028cbb1f3d35564c78941130e254c47384d31aa937ce6f98910a00b1ab4359899c9f3f245c7cf899ca007400c48c4f039e06267c4cd8753132d400e6fa8900804f24644cf899b12021ab40134fd59faa0a02800c91711fe07a41234fff80a229e27fec90907c623ca7fdc2c90ee93fe64ce898f1282254c4c38def05923fde58785369feb264c2d989989fab2e7428089ef1fa93fce494891f123a249c4df892a9fe3267c35789889fdf24a46f78926973b2e7408d8f1f017a3fb405a824d1f823fbc14381c7001e0acc53c4d55829e35527f7c27b139200c27f6c29b001d2e7638e8b9c8fa3267c3e889989fc72a7c76cced91fc539b673688ec9d133a2447c4feb844a240a7f4c981133e255c4a28c2913163f9e1648ab49fcb260448d88eb045a22827f1c97f0d4624025cecb9d05013f86029800e9fbf0bf47204fdd92523f6e30889269e8712cc25a86749c830a641724cad915632b25cec11b1e3e03f47ea84950e7e1cdc240873d15263f5c01880fd1f2e09a40e38675173a0a7434b4c799e8624aa5cec0a3054e14ec0078c79077a1b9c1058b9d125e23bc7a18e40973b30e447781e7125e2e744824c798d2e0ef45918521061231e25cecb9d11813f66489890f122e36ec48a4fd7860e0d4c1d24fd59e3e03f421f8b9b005e09fa7e8c66d035521360a7884c9f37269c4964f7d9e923e6c610872911922a0c3668f7c9f971b5c34b4fbb9f761bfc37d89129f77246c38189929f671ab47d9899c9f6b1ab44c386af13393c0e781899d0e9e26527cbc0411f2d3ece3588952987330e448c870313213d467a8899f132e1d5c4b94c219842267a3ccc3530ce9046e08d8fc100623eec7d98fb50f313ece2728fb28f333eec08d8fc1006209ec78f871d173610fc22e80b5047a071c0e681d5001a09a415387991eba3f2c7e8874b1f9a3f4e4978fad12613f4629d8fcf1e92) (ReplayFast.packedGroup 6 0x37cc8048cd1130623e4692c26f2015334666885a2995326e47da8655045230dc45588a3104621d44e98ffb1be632a44a688e100ca323a654cc371146294466849b99f6a26744c9898b128a255c84984d304520fbc16489b89933245c4c789870c2232a465345a38b46244a4dcd08713712a8e33f869912e626244aa89431322119c64c47959f8a3ed43ca874d131225544a189011322184426983ef045e0b2478c47959f8a3ed448d899f128a255c481822f07de096c0f486d10f2a229420a8d248cab2a8c32a83f31265424620a8dfc868b19840c883448407080c67d507d9aba3e5c78f4345a00a3c0c29d842712623b847e2834509464262803cdf111f10d168028f031872401c013907b1e7222944558a6f11220d12102c21f0409403e48b826f201d3ce648a8df511f90d162d98bd916921804329865101aa0d1479c507b922637d447d40438086003a7e8cf6120f1293e4d386cd149e37ca7a5c661005a2e6c1b74ed39e9626725fdc91704de3fe253cd07b0e491ece3d987ae8cc319840ad85011b5a06445fd907d1fae3b4a330c15b0a0236b415d819117f642447eb856521220dbc3bc909b0cc229e47e884409da73b4c3bc909aa0fb36b47698dad0b3a169c018800f20fa070c0bc83bd1e86311c0598440a1373c742d35093933a1a644cf5091890611040c780f30cba41be32f84c297f706440ad853b212615a45fd82bb074e40147818ee11f8a401c01388a314a24264837845d2121426654f890494f3063c05785a114f1424e849857ea12f01541de509580aa3bea837c77720de105425e50938572056a6d6c3331b59168e0f782290b4540960c190249b570ccc6d54f159e2a3e5a837c7770882130c06b906ea123304c6158930a11f42342418f1508814236199847f087d40962d38e4d2049064638e8190a0cf092412280e901552b1e1ca82c9158e3a9a7d9c94d160a23826bdc94f160a238a0b9c249048e06e40b94c298df230a20c8c11b0322125c0ad8fb30a4a00ac2808d7b08820d3c05c818f001e16847aa4fb3892e00b4454cb9b087d06460ad8501023614ec15d82b9032212042208f97077a35741f388a913963ecc7e1c031016639b401048a9890210fc8338f9720e6419435286c10e9608347e288a91f85422e80c8904915322a4844c699125922a6844898f1282261c4a98995115226fa844c6cb210b22ac43a8ff2a0cf12043b590650c4e1d1a0c8c15b0572064484290889f673ecc0184f7d9a16228a0c8c19113963f5c0ad85010c4e169c84490671efa1102833c6270b3a049c8338c46a1133fb40ad419182b60ae40c88fed210b1b042bf4fed8a021a5a0c8c15b0572005c78f8f97077a140408d8191092212542128fd70d2e1cbc39c80790cea3fb48425087915621d474e5085988e07840184fed81ae083411c80968323159478f8501087e2e6c832802f02ba3fb40c88c46a1070b2474e49bd848e0924135826d02de26f2840c1270042419e736803093b3276421f4fed973600bc00d80b3031a04c47f650659736419c24a874689f700c40dbcc43001d03ae34e80eb0d99056e38e84fb02b6120c82c844106120c1c0db415b82b641942bc507da0d20cb42ce85a702f2417a834c5a5039e16aa832d06909f6419423f815b0b020c2415b803109ce18ec2ce85a702f2417c1de506582b613ec83e906520b141fe4e1890ea0fb120482c844106120c1c25f80f31fa941ee83c86070072245283cc0391221316e31f8c5aa03f23dc11281fc9f6718fc7bcc59d001d3c560158649031d3c0621f8333077a3f547bc802b0c9139b631f81790b4d39a605c800e995b17046f848a990ea32b2292c6c11e2913ee834815b0b0215e418482fd1e020adc08d82a70a76407c45484fb09ce0ef434b805300b214947df44fb9f663aac4f784fb004d22a62738bfb1b7a125c39988510b4e072c01844fb953e3e7c4878e6d11da242448a8e6909f608bc50188a8a03f41a4220815b0b0215e418482b7077a3de4020901f001d3c062738bfb0d8a412424980311e02169c29c81791a2541de27b8fb7936e37c2572cfab18723e04452886714de2b9427b8fb6a0eb1dfc3a150738e92419c21f507188fa0f6a837c777098603cc08c506d859e24aa835cdf111e941a60ad85810612148e4128522a0cf0df45cd50658eee4172817c6ad16d9056e38e815a9b233e1c54f4c2984b60922567c3e1007f00fc00745a384de1aa22cec4ef0306169a0c7c0af01723efa0adcacf031e36442b682fd0612056c2d1836f0b3a0ef46148fd1892640ba614c44101b2399c1ee902e8b47056c0c78d910ada0c2456782b71fa20ef20adc18f1daa063c6c8856d0612046c15b83bd1f4a0ccc83284ef0b4630a4018815b004207840eb4af99262247c4918fa315f13f467da8ddb13de0a9c29d8f7909063f4454f8917121e39b448889a70d9a280c69950658b4e060c82f81790061417e61080209fa301640298fbf9cde00827d2c43f103611126c8cc9b0afa18945864acf959e0c1c184818f0c4e364434a85a50b4e0cb41de8f791efb1cbc78e4f79888226840208e6f810e003a6c8c11b031e369c24b86270e862b3c184869709de30a415b83bd00423e5c7e885a3088932be7cb820c98530ef4610c051001d2b3e08d818f159e15f260ec95513122b7c4a14c1583ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2483b8fcf1db20c2c7e78ed91326418c7b18e0112ae3fa422a826100d218544ef430b9ea63e1446487250616184409f893d129e0b2451950779f9e25b44ba8eb716d541867dc800ea08315dc64d8f6e97533c0c2408eaa96ef373421e8cfa8a0310f45bb41b7836e14042be8ba901f2046c127825102fe02d483e4ffda03a0622280c5011ffa2ea407c811b2082061c5e781309f73125c05e8d951f713ff607c8ba91de605fc08d824e9ec726044c98f63133d2ea65d480f920ee33bc22280b5036e418408d8ffd0af941f615b8020a0ef03e4830811b1d953b6e4c48f8312ed311e8268724975314048308ba901f2046c7658cef088a3b6c05a8c469d973b6c7654ba9836e2ea2765c43f08820d3c7655061a02603e282dccef1edd415e01880bb04a906de0db852981f2046c62780f9023614a4820cf6f203b10f41284f6f9c0e003a294d01b01f106de38e852901f240742b6905919360dbc70381b7001e0af400f8f0108fe18bc01783531edd3f7e4c7897911f604fc5d641b78ada326c70386c1139218b42488fdf036e27b280ec52901f2046c78f80bd203a003a812c37f070614e280ecf1f016a16047fec2b71ed514a607c85011e3e0aec05e80b500421a5c294800f1ff705ec0984aab83362aac8144f99932e18044cf4cfb830e0952540cf9919f63e641de805315023f367ae800e95030ef40298dfd01f23e64540811b1ffa326c82c84451ff63f340074ffb8d7e123c1738b4d07c13f367cc80f91502407408d83bd1ffa416464d90410af60af400f836f094200bc1c190251f99387649e898311c638747fd4fcd9f96078c7e65041877a014c35d8697001e4096097824e9ffb014c02c8ffca03b3e6420983bd00a6016408d80f915023ff464d905906de11fc805c00f1cca00c27fec2b700423b6c0074f6f9ede16027e8c9251f6316dc4944f99a0ae0edc1064f6b9db60082780c4eb0062055c7804f63983e26dc4254f4b838a19d2780cfb10061202643a8ca68daf24ec1f7894c8a3f189c79941898b4a41a432440f98e3a03e20adc90f1012244207cc0f90a3e056c36b81890ade15ac64d8f011952100476c8f5117724262780c56f19363c0266fccdf12f11f4634f892483131b5c0ad80f90a3e1f442bb904b1936007400f8ca908021b6c0c44acf959e24c20c4c43f088a0dbc61184a100122c8c017862903113c0667d8ca99f4a0ef2567cb9d176e305c57c8929185618447b047d181f22b3c2bd47cd8fa23d3c7b58f630f9906260c485a8959f056c184851f0dae3d4407c877b159e3b647cc89310d4a3fc435786ed122226144bb8ca911f12b3e18483bd159e3cda60bc2c7119221a44398df31252307c7d34acf856e056c18483bd00b2008402982fd0dae03e428f8f01182e1afc5978ace982f003c60b80868daf056c07c8413077a1b5c2b78f128daf056c20983bd01f21b5c2bb8f1399363e9236bc0f90af6147c36b8f4b0a3e03e40ad86d712623f4c15b84131e0211f45db892f1e262fea36bc15b08260ef402980591bfa0c1c43786d7203a3cda7cccf511f313d2e29d8fd31e953e9e1378fa681f31c7407c4e9f9ea23f3c78a892f1f9e3ff474f8907121a244448a82c90d12053c303851a9d3f3ff41f18e9f11e20fa447a4f718dba082a78acd77133d3a7e54f867f0cf63ff41f188f111fa23e474f88f49aef246c78a890281f335dc15d815b0aea159c2b885010a3e14ec7e980f91e973d2c163899e9e973f3c4988f1312093cde7d28f1f17363c660168f969b1b00b41b88f3681f338b47e98fcf01f2106c2098d8d11de24bc78ac6a1153d3c4e1f188ee81f336b41de8f1508823f4c7e783a7002e3f2c34b86dd1e2623bc25080f90206027c6c6892f07c624c2789cdad211e131c06d8119009e40940074b37a0d236b459b4d7782b62a062808a8099f70edc373820a95031a5c4eac6dd040d147e0ad811b0d7633ec4ea85670ade326c7d28697077a147c5404cfb82b633463b0871897f709e44764a818dc21d0a4eac92f02b6046c4ea8bfb15020d141538905124e24ac76c86610a7623bc49284cb0b8241da654c21f11892fee35d87671b4e2a8e3a18497092a18d40184a818af60c2435d8523149f0ef45978fe093ab056c35d8fec8f2b18fc018466198f224ba1a2c6bb0ed235da17bd08b0e21066e4c48955132e25cc5af8942832324a42d9892a82b71c740ad416593f614620adc19102b60a9c29d86611e960d142b985650f2a41f47c3816519320a9c3ca907d1f0e0594163869903350b1e8048b0f20b5066e153879520fa05947c38fb518720b1c789819b181a08a44888989130624ec4b588e1186e09bc0f788a51156228c5378803104629444e985e51a7e33ec4e180ef15020e3c82042c7953e293a0cdc2a70f2a41f40b28f870b4618447898c0d186e22ac451887514a2270c6f941659f0e3ed448d899d133e262c4a2909312ea3644789822907ea053c0f78c3711d61aa445288ab00220594136826b14de1e4c41182c702ce0bdc4dd85e503360e3c3c3479593721e547b88f9517f62a8c61b88ab114621d45288df319a23f423cac9b90f2a376c5fd479593723ed43ca867d1f8a1a64848898913221844830479593723ed465487950e9a424432a89d4995326e47da8ca9212232ec45288ab11462a0c537887514a2) (ReplayFast.packedGroup 6 0x1fc0c48dab067e3e84324c10500610cfe6d58ffc831301fc0ee84e10142062470d84e1067e003a0c4c335054a16941c08188867f37340c381310666169c0e9864883bb305c49841259326262c4cc85ff09a63fd445288ab14de1eb4448887516922f64613859303ba145c06a833f0249305e60b87b31bab13942718cc39366003a194c441087e02d4194802099730c6421f4c1780fe14ec1eb8b6f8f662db67f48ebc87af3f147818fb507ae24b251cc3c11baa0ee23d9c0a10a190c36261830d09810f5e1348f6880ff01fc157c0a1169d07666ff83e481070ccc31485a480ff376c03f8573128a264c7eb80a10a7626e44c584d32126267c4ce845d1f6a13cc21383c308fa123c249897500620fd40d686cb114a22ac45188ad0f26208c43a89d310be32e4114814f1d3a3e241b582c30bfa1ecc78888eb00220abc0b3838703b23db203fcfd708ba3d242b98fb5014214ec0418a3900fe261c4a0898f12a6184459888751196376c392407f9bb611747a48fb50f820f5c49d894d2016424403f83c087af0f5c33f86991ee528e60418fd708ba3d242b98fb5014214ec7e28a39130e25044cd898f11fe254c30884d305922cc443888750fda1eb446587251f0e0ee41e083e7082a011c5b7807d11ce1a44222822d03fa0c643848590947314ec7da845d01421f045b6874d131226444a1890112aa184411782c91efa28e25b6c0a10a763ed47a4845d0f823f141eb892680ff011c470806500fd1f061f383b887af1b2c45588a310ea294441c87250e522a9c308893d129e29f416488851fde2b7a041cfd708ba3d242b98fb5014214ec23e848f09263e1c04183b907820f5c0298f92894f1b2c3698699046623a2041c083130e3d6c4c740839f8a020c4c4893b130623e44b58031045e0fd40d68a3916da22944518a6f14a21e8439480ed07720f04201804700fe2382041cfc509e6020c6618c1681071b2c45288ab114622b45418a6f104629443e0885f0e4a1ca455381c11d1218444c8893d12da2ecc65c83b90782100c02388e300fe004404180ed055e26ec25387871f3b098438847b39316053c4ce82291f6a240c7ce81e71c72367c076803d0f65402e1dc83c100ae10927f7c0ed0d1a0ebc0b24fe9817a09427edc7ab0fca077a7ebc0a11c363af42864f939d7a1a5a197c32f001d3e4619780309ed33fbc65d418b84a2094c0e6818a9e9700c405d84469dd318d43a34ee581ea130273cc94d129e053c7c44e2d8d5a1adc4c34dc98d7e39e26d6c177049d337e2658ab0982f24f41fa896c95e740441284acf9272337c4b44aa3892a125c185803081f31d7c49540a181f2028414d843e8567104c318411b9ea62a8a050c0f90142046c1594aa390d221cc27b8f4c95032edc6234345909e306c47d42b3853a0ad41588a1b0af5046e0508a81068a028408d82b30e961e6435d8aa28567046c07c829b01420a740978345056615ac2b882a70a762bcc20086e10db62a8c61c8ace95e7028407c829b053a04bc159856b0ae21174153853b20a624c461c8c1718552a063b687148f332e7449842b381f20a6c22280b50566008414e80a106de2a041a2811b1c5a1e62540c4950a5200c23ccc4a11f962bca1a2c0a10ee61c5407c829b053a120c23f803120d2046c050847d068a15ac2b88bb70aee0a9c29d8931125e2494494891f124e24742db861105923da2050c0f90536028421f46319dca12fa050c71d0f320282185c6c11dd1028605080f9053a0ad41588e4b0af9028607c82b51b5a03e415882a701f20c2c14d836f053a04bc222800b18460ad400d82990a7615f449880a10ef22a0401786311fae12847a58dc88143117423e80a086171c741854f85925a3d8e81589308eab24b4498875512453b6e37d8fdb16d91e666ed8481206d0c2e07c82b51b5a03e414d829d06160dbc24a80310532046c31a87990d8214e40e58a730536111405a82b31d973bd40104e7180ca38e2185c0f906160ad46d6c2b10b012f3e4948b0312550c2e07c829b06de1114185866d016a0acc01081ab02ee00c423f877896ef0fbc48f4a818062078c540430b81f20a6c222836f016a046c18582b300410c2e5bb81e1061606aa5bbc03115e72a040d2824e95030dd41c186748f330ad4158857c861705dc0e78799004106de4398ab0825f0dbc6d69069006103e608d81b7025e1d2c38a80f9087e0c2c3e6c6bb0e890c2e1a7904b1fa503e607c812f0e961c5408d87cd19de381c1b7830b025e1d2c38a8fd301f206dc1538a81025e1d2c38a87cd19de381c0078f5d06de046c29d85710aee093c11e81810062123c23f8f671f2621945188af3131625144ab82c915d12bce3a8896d1d6e2bcc4b547cd823603e45bb9061023603e45bb812f036e3f4c2b890408a531aec3b38ba486b73d247c8433b920623e45b588fa825f14a40db80f91502046c38e812f1d964032097ccef1c0e0dbc097830b892a402a097ccef088a02d41b782a70a760c2c82d8bcf049e05ec0c0812f004200c41bf8383091e11fc68d833b056e1f3219dc2bb00410c2e677836f08ba08f4153853b0ae215dc2b5904b1db20cec7b7824f030204bc018869706b6123c23f8f670db60ef4023830b11f225dc76d813f1c0321b40f3822114bd0c2e7e78ed9061623dc48188f111f623cc7448e708617)) (q (ReplayFast.packedGroup 6 0x305e0e682508027004c3a587191bb6004a5e4c6fb17912c6e4998467126d0d8e49e86110e4a0d8c7fb461d989e18740078bf3066a35320dacb1b036926de5a889b7072d2f660278f0a9637173412e8bd496030e5c3cf483189de020c418489b801e20c6018862b0b3920b6276833511291876627800f09da3c12256c0e50959004e009892c873300643c3883113760e64580428b85160ab2009c06b124a226c00983d78ba61c72009c06b0afa226c1cf864d105a0f5c331866517e61874493869b1f6a01ac2be879d0a76132c0098cbb140626ba435cd6b11d91e7615780591d41187620884c701b60ef21ebc927113621ac050882d00d615f41cf864d1f6a14ec009c3d70d360bb45ec8cbb134e330445288ab114622b430d861d10ce29bc3c98a5110be248c477892f027e2fdc405839716361e9c3d183f90fd21e740098cda97b30f5c34d82c717b21b2c49183f911a92f6634d88a51146219c5378a51154e1ca4134892f1d9a2c7469e8923036a2412435c0a100d626e42be482d80d615f444d839f105a249a1cfc5d5065a0e7c15b8358905b226c22e869b1f6a14ec41685d7088226845ec886b11561b2c1f383bc97b3132c4d783c0905b0f5c34d8fb50a763ea429d8fb5115621d45e0869b114a219c456885f14de0284035857d113611745ec82ed0c9a24bc4918d3d163a11ac23689bb0f561e1c4168bf708aa0e644778711058e033446a83f909612f6620884411bba18c48468e130cc6197406b80f3014204642ce8bd387762866027800e836b179463e41b3836a28640d981bd02c5226627688989783053430e8e2e970f0d2c27b4b1d94de219c2e58ec7068e2e2a58dc0190f0e20c44dd8399095f039425749b988220ee24d7c53b054e2c74050489b935e226c49449af80d63dfc38c86630e39226e44d892686430d94190489b935e226a1b1c6fb0e4a231c3d68a6f119221a473b8e0d183e212c50a8347033e03541b18ca1064126be1148611029e3cba44dc06b1249218607980d702311f961e0841900f91f6e2db886714de2d4427e8e0d171e212c1a380d503ee2f4c22b47d5827e38323d4c7ad19722852354cdf11f150f26308892880ff014c1e0406b926201ac03f87550d523e1203fc06b1956350403f40a7931a25b4651865080ff1ea403f853b201e029c0358cab06771c7415785ee814f1ea403f80a683bb270c48a40a7a09a3eec7da853b0afe269c0ee8cbb0792228c52880a683bb1a7469588ed11fa23e41f3886080ff01ac655807f0bde0abc035807f0bde02d43d485d90a7624b47da81dd0cf61a7422088f908ba0cea0eed04d197622ac451887514a2077434386fb162e260a0eec1dd0f7f09a412847a980d6178e2f1871c8d53178c2d1c7710e2901ae498806b12590b1e20c89ae824b0f9c4d78a5680d701ac78181251f6a14ec163867d0d32262448c89970c0e270c4648873162d0b1e163812500d63c0c6558fb50a76168c5a782af1ab5168e82683c91f52413466a43c99222245448984d30fb50b1e0928fa300d63c0c7da853b1f8a0b1c17683c9004d0c0e1f2830307bd0f2679c8c15134e32ec45588a310ea29444e983c91bea34644e143c99222181c3ed814f1a3a03bc39284d50432146c1e4836916350b1e035857e858729bc5c38df084270fbc164821317810abe02c83c080d701ac2e882ae8287096c0f482448267053444d40a784de285a035cddb024a15cc326853b014e246c4c5899309a62514849899f133a3ed44dc83c303de08a40a786a90d9a09b413588a51156228c6cf879310ea274c7c48e9d0432184c161803d1e5a00a43d787850fd21efc0b787a9026601ac0ef8d00814f049429d82c7182e04942b9864d09e614ec7da8c99014e08a440740a78d3207d461c88a51156228c5418a6f100621d452889d31be6168c49d898303de08a413780ef1386085469f8d89028e1f540a187e5014e2f523f2c983114629444e181ef0452274c0778d890fca186434c88a5100629bc1378d3f11561e4c12f81df184e1e7c6248bd911c2114c8488eb68b471a6465385a2995714140504c27930616f40f780ef138636243cf4c17824a15cc29d8ddb1f8a3ed42138c17133a246c78a899f1206128c11786cd114a29bc3f68ad91be232ac5f0834b08ad305e1638fc518723ed460b8987131e23fc48b826f1b22096c7fc8def08fa231c22088030146400260bcfc51f6a32ec45288ab11462a0c537887514a237cc60b88fb194e23e260bcfb5182e34944c14c179f6a34942d1412580fe04945f4cd5b13a302d45f482528bef327c1ebc6f3125d0496770812483bb413450b412583ba01fc282853b0afe04942fb801d06a2381c51c4125847a04941eb89d0824b3f147a48f031f6a26744cf8feb024a1b320eec07f0ba207742f94bd9914a22ac53788750e1a40220eec53b16da372c22e8ddb1f6a24b40ee893096db02d42204b4989ca138c34a84c90ae614ec5b68269140e12547168fc5001e0cfc05e874b0ed6111c6ff8c171f2a24b44d386d1169222ac47c88f310ea2f643544c179c5a292c819805d07ce3e6c49686d11692228c47c89d30437053c10d4bd983ce420c478432f865e27225a4cf3f124d0cfe24a8e8480ff1c7403f41dd83ba19ec34e88f90677053c19d41dd934e3b6c4944189a08623ea03fc1dd09c2) (ReplayFast.packedGroup 6 0x1b0c16d46cb888210447cb83ba8caf1be4460412d925a04b432b86cb002612042488497092a15cc655889b13521ecc2f983b90782015421249a980261a545d280309137004c331873716dd1b2e09686cb0cad1f6e13e8af28d97004c77187db0d961eca3edcb6d0be51b2e00984e309ca330c5a4465780263b8c0098657025a15cc655853b0d95020e27086270ba234b4041909a8d9724bc6d18c390902124480586ad13521a6436588a514de1a644d382f713b230543858d1f11dd195e0968cab00261f6c6d3869511361d1c32b850c935b03cc01848b988820f0426188b381e63e5a44dc12d1956004c3ed8da70d2a198c28641438df2050a3edc12d19561e7622083c101fa3e5a38dc89b088118764f6863504f63ee430e465d90ce29bc3d6879c8ba70ccc66d4585864a3b2a280c5d315f913f60f7825b1c050a2e3618bc4825b04b4496423b845e2282096c12d002608ec2408ddd0af908ee009812d0e320a2c75185011ea615f427e823b124913f65628a9c847727bc356853b0d96229443389af04750e662f4871a8517004c1cc848100260e6422e853b0d5a3ffc2be8cbb114620e44e988ab10ea2294176812d1d461c642808427051613f44bf428b8a761404009812d0afa3a8c176839908ba24a421389250d5a3ffc65d88a310722294537828b171d0e6629d86ad1ffe15f465d88ab10ea004c0968ea30e320e6411e85011ea626b42fe8929164e2c5c4bb412d8732140432e812d0b0916ee2dd813c8f3b1bd45c78c1f109616dc706834701aa067c127879f02d6209c2c98d830b2904b6009872f0e6e124424b84950cc60284335876b0d2e04b4151803120160d643ce81771de91616009865d092211743b189ef0cc602843b585011ea61ab429d84271d42229445588a310ea274c41c857d05da269c49488b309fb3d4c4f789291172269c3568585051729bc4338f530d5a1bd427e884b068e035414587db14690a2e537884b10ce38340cf84fd0dea1f6c3d188f3102a0a2a32ec57d0cba198c050823b858e08ea32ec57d00260e6432e87630a0214ec4d6c9290d5a27bc65d88a313a622ac43a88a5134e08f47a989ad164e22ce4bb897f129623dc37a81e711652c9e7a988b90d5a32ec45189d3115621d445289a70b0a10fc18c86ad197622943d68a6f10ce3d4c27e89270dea212c2db8e0d0f520d1c06a8595033e185464c48b98d5a32ec45189d3115621d445289a7124a29bc3568b8f0b0b2624480895503ce2c5c6b58585117126b63618bc505b6281a1cccb270e320e62366c02d005e18cc13f87468733004c1cc8481164e11046ee843f19360f047cb80fd01e641bc3a34399873224ba27ac3af0f090e660098b271d4627bc356853b07323e0436689ad19750e6675282ed16e611740098b271d46140461c89ef1ea6193421388a5115a219c53787ad10be413c27a8ca3153a249429d89af07320f0418c8fa49d4b004c5938ea30a0227bc7a986ad0a76109c7ca8f81114a219c53784f5201626bc4924b7380262c9c751850113de1ab429d8ea51f021b345b989ad935a2a72752cf53114a219c3d68925087e0c6422089af07823e5c07e87470bfa28544944ea389221b0c73b833f1b4e18d401881d98922040407e81d9088d3a864f786ad0a763e0454e8f95058e32ea1ccc905125216dc60f8e0d109628542ca8347033e097c493892311aa05b4309839889eb30e44f78f530d5a14ec75082ed1976269c45289250fda219c27e8ea30a3e40642db84f5172a23ea751c8ed0fb6244a750c9ef0d5a3e547c08fd113b12c9e750866301422c9c1e0423b8476081a65ec8a514de32f2750c0130ec627bc33180a10a022dcc4528a6f0fda24bc82783c1008e1cf460a8e758e160c0e7d8901e83b31b0c18181d8997b413c4974b738d5a32f2280c50117e62dcc05a80130bae3bcc4e58445092e3ee419a80311b4b09ec627800e96e714042e985af1dc23ffc356853b19762294537886b90d6147c497486b8d5a243c48884cb10d527664528a6f0e7b241428fd0191b49140628080131cea1cf424b8481092a02842be8031106204bc00789d91d46147a4ecc62713b22dcc3a1473d802639d469686270e821d1c34a8fa11d4a169c19a873c9ceb15f4009876b014239d424a8497106204bc018839f001e3a840108ea3816601441dd80dd08320472750c1791de939d61cf85010142004c3138e130882063c44dcf970781140600985011de63ee409789cb092e226a041c083092a0e92696c01d003e147a041c6270e821d1c34a8ea5010634b2097c4ed066a04ba4ecc627003e1a544ec80830b4e39b419a873d1cea00c2280c0130c4e05fc2d385a90666281c34a85011b4d1e763ce80209cef12445aa451f8a3e39dc0104e75892e1d1a39ec73d1cea1102742c06d001d39de34a832d1d4539d60c7824d04fd37ce02a8e3c836321d4448860b1c5e06c43294dab9f4a0f024e8c9d1139934961de8d250771353603e83bc9a4b01f478f4d1991ea0fe44684d0191da08c4469406b88320ee2009c06b002615e266dc8951de52f6605e8bd895c708945714cd58b8e114c72746a794a61a9a660c951059e255265cc0370099318633a8c610b5127fe30989fe994710646fe4ca18c2a39d264cc1211ce931f65f988308027004c4984c498176094a613c1c30ce9))) (q (q (ReplayFast.packedGroup 6 0x1c7c5404ea18d6a3f9a73ccf411cf12c9e5938fc29d3f3ffc80f4e9d9dba030a74cc4f31f0531ae3588c6a967f1ab459f41b18a7a06c258ec69b1639129e35684a69d271ab47d44cbb8d5a32ea412c825077103ae35680ea9b233f146c840279f8a009a743c4eb1c9539a63568ef895ff1ab457f4b6b8d5e2daa6f5c59b1bd538d60a78eb89c6714fc7194bc38d5a2f0a6f6c69b1bd935d63568d749b6b153c6da48b78d5a22da6a8c54f1aa126de37a89b69c4f1d8c3664b318d6a2cc266fc6b519bd387635b8b169783150c5e0484d8d6e2132701c6ad1f01374e34d8f2e95631ad45584a698dfa29a26ddc5511e45362e2a98e869b071adc74e4d778eb23ac26b5c1ed1d75358e0f48d8a9a871ab471a4d3d8d5a36ea3c1c6ad0f051e5e35687969a6b1ab46b54d318d5a34c2596c6ad16592cf63568b3c95c71ab45714bc98d5e2f22614c1e9185134b61fe907099b71be47c649eb820a27aa64cc6ad1e2d323e34a8f26988314fc7904c2587d23b125ffc6c11d25299635f8a64970f1a6c7634b4b8d66323a5a4c22f1a8520be356882e96371ab469a4a7f89de310253dc6ad14f526c63568a7e8da31ab436846cf8d5a1b3a19ec6ad13610c8619e83208cab1b2432a4b0f86fe3f1a57cc02f1d31095e26f825695df1c7c7d14ae98536374a0a8c7870f3e26ec3c0860b02a2145a30ac61502aa3e2255ac03502e5284e38e83510be92756482851f11761fe435b821692eb153c2a4893e91370ebc5774833884208d437844fd862a0c5c69c83811f1e1d220eecb49067106fe07a8118813b150c70640138026027438c86e1077a11041dc80d90142273479b41b591ee16c447d409d924e24bc0ee801309fa32ac04e8575106606fc61c81b5120906fe00984fd106606de35d8a8e836b23bc00981b50d7606fc13481b70e8906fe0df88711fe520ce00984fd0aea110c00984fd0aea32ac0ee809d0a760c3474f44fd925e249404e81dd002613f44198ed9125617045fd866111de147c45d8869157120ce4dc83071ad21104079889a89fb02742bd41b580261aec0da4459844223121a6c5c109f9077600981dd1956081c37383b883bb004c04e857b03ba1aec1a68fc90f9a1d047c78e5a869b1aec597834d0562330a1a6c6bb165e105c1df805306990776009809d0a7611642f880a1061a3d440ee4665a0fe26020eec931124a413449782cf03b9116604e857b0026116415889b3001e27545974459813a004c2bd841713aa0efc1e8c05306e32cbc1a6cc11001d0c3620983b883bb26347bd81dc856712f4155c37103b30d341d341b596e61b843e6830d16aa076472f8a1282d33abc386409d802615dc2b88017036a2aec0b4891112ee262c4c4869f0566110c4b58f61176e1d44155809d20f209bc0f788e11192089c3fc8cb68557262c4b58751153d05a60da8013157615dc00b85710a760aac4a2891b133e260426582b3088625d45db895705920fa422c89031aee07a409f874b02d2106c574822107a105a64c0813f1236096c0f482c911d63f94008822d0fe2218c3c9882310ea16bc0b482f51696337a22cc957176e027457481ef029e23ac43c822700ca3602155c1b500262aec2bb85710566110c49287991f4615c42bb84cb08b22424483890d0592119c35782ab185511663cc86af002e3f8c04e891f123a0b2413788d503de089c7138922813b015c11a841b0139110e35f840116e50f46592887086c720d441942ab961e3a720dac1b50cc6028400981b78dc20ee20dac927125e110c498853b002615dc2b884430cca2e1c7a98c39084e1abc55a8363036e244c4a7896d08ce1d4422c8fe3145a1d444a7846707d20b24357869f11c638746b182ab10ca22d469e81b50bca2a6c3cf88c9107a21cc1e88bc100c61eaa0dbc4270a76004c2bb8c390cca15c42218b871ea62ad41b186af0c221e6457c88c9036e247a1b1c6af126e2c6c3a88362956b3bc415f89290d5e1a7c2db8611156a2f161538de0970f260448789690ea23e9a332c013082612f41dc8665014122ce45d8bd48567110420982b311660ef25b9c3db1bfe10fa5b6c9570c22253a45cce891205110e00985710aee14ec3b386bb0f9a3a8c19f87410bfa18d401880fd1e82111c18c89270886255445c8e78888724bc7a98443117321c43d6857d92522854492444395622472009c4430e961c6400940f981f2248a186c6c316aa2db43a2401388861d2c186801308862dcc3a588b90af92dce8118442861b0c3481b48b999562a7432f88b9206d2db67568e5a8d97384c73484408aff0df419c4443888604b436584410afe2dcc38e8b6d0bdd2dce2208cab0fc92dbe00e833896db03641064b4989c61a5a557c2830e391f963f283b8868f0d1c5c341bf83d2200c0df8aae958b0e041be82a5001d1916016802b0c892ace4888915120e242455989128887110c365812d15892c9e31e8bfe95fb3a5c21f4ac59a8a15fa221cac5025a110c593864500562bf43654b278d9600b457eccab0e35110e3658cab09c22b1438d850d1ab6165c057844295e716748404ac5802604b43658cab0efe2a763ce8746946b134c61246cb825a15e2186c44120ba0c3407986ca935f1b0c3a281d503b23ab401849a9924a1c342e0892a918319143a4489b9faa1c6a3d9c7ad125216442ff892a85b7) (ReplayFast.packedGroup 6 0x249c1a689248537032435d829b08023dea14dc4fd05351e866a6844089fb105c064801301061d9c3b486bb002a13f4731843e8537020c3b3876912562414491891d03de0e5448e891f11aa249c815868d1aa1032604187670ec21d2c24a84970e66032420d8a2d125e24ac48288ef053608844628c9485370ee41de8ca90536013c02a8f371936003c6ad859c81931aec041874b0ed21d843b3845d092203245478f41124e24ac48288d51246247c49789250b82132c37c869f07da3aec1d781ef0b8a01940a78227107e086438685e50fee114c43387a0907f22ec537883d1c92312a064c0830ece124406442799252039e2ff892681933d04493892b120a2354494891f03de0194113884d029e3912041c6bb107e020c79080c913d61d02064c63d140d020e35d80830826120400986e8810720fc35d8da90d7626bc041871911de24bc3508c150cc220fc2138269169e105c52186ed04f224ac10f8237124e01ec49285c10cae358c4ea80c9006a039c6484b4f969e106c374857b19560ee25a7c71911de24bc33082370dd615ec65583c1169e011c2d7890511aa276e1138d62935f26bc41f86bb13b636a24d7ccdd092226bc5aa4da98e8a1d0c6d484970f29276e41f86bb165e1c6404189db082e1ba4009873f07720ef45438fe093b73e3c41f86bb05d22a3c41f89db18c341643ce49db8d762cbc24b873f04fe073419f88a9993628bc2d4433f913201fc00740839e2e20fc55d84811dde020c35d86270e86276c19f88a9039a071c6308bf3145e0abc1dc841b182a249c762902a945f326c28185ac907f1aec41f84951d5a1d024edcea319b920fe41f8031092e3ef43e648a98d7628443a1849704fd20fe45486bb107e3bbc5d2863513b6071c5178571203e106c202501f915220fc77786bb174a18d473b89db038e407c517502b924e235448f8ff71239407e2b88f53123a247c49388d5120a07bc7fb4b6f87823e9402d82a316dd3cfe28180a091530c3424088a8907f1aec81587410e8639dc13d883f08360ef479b83b8907f1aec34b845d04f620fc38c86bb1d7a407c20b84050dd12c264958f3f125120fe38c86bb0d2e2c24521883ea0571aec815871908360ef402a804f15821ba434b8ebd0be215ec0508a38a0571aec34b81d520561c6435d874509220bac00a8ebd0be2407c20b8f7301420ee2815c6bb0d2e1aec5848a430e321d14248901f88ba20fe330883f203324ac49485b31e7f249c4918f3f123d403e24a8a96948715d452141618d420582800c5f101413ff615780209ff33fdc164868d175d3fde16486b5029e089c0328e451b053fd61728e4c82bf1af40af4ff18ede1ba27f7cf8d053e39327f5c6eb096a1bba31dc63b0b59310e006803105ca190c6214297846a0a5a095c4eb0062281c321812a9fd309ec1854fe78c86003c16c8c069fcb09ec5ff4ad795ae00c27ebc37f070614ba7eac5c112493f260e481c50a613f1e25984b70dd13f0e47b8fb992962e4446f4fb192ae240c5c888ea9f5305fc2eb85a69a1334244c04fa782f6094a510ce4d152628842984fa3887e110405d8e4d053e003a323c1e711ed074e29a852f03a6191a095c53102ae04ac82b4e4d8a6a39342974f8d86fa0de42974f8b8a620e0429a4a2b846a28aa7c3c0f709893e0e26985928fe71fcc7c189389f0b252c49c8f2712ed3e0e2a789769b5b36b401043299c3606040bb8328998333044a64ecb9d96249a7c0d04d0e4d1f6e01689f704fa1f6c3224e7d91f2240c4808e7d11ed0d6e4c4814f1fe20d6a7becb111855305e60b82529ef73da41ef4f73862a0c4c1a983a89edb00e4482497592ea26142b0893a9ed32d342204f61924e2dac49441b5836a23f27afc9271eb72f244944f4b924e24a40a78b6a93a3274438b4b1396261c9a0b0c1610e210ca6194800e9e7f2ce448e4f2f8036288a0c5c021016a062a793c2c91b053c8e28680a10a113c5e35d8f169e4333ec6d487db00613c5e2948767067e3c460188f0b892e3c1613e8744821b04342554b398bfe0e544df854716713be60188ef584fa1f6a6d2ca070fb636560188cfb9b4a02f46ca47db817633ec01584970fb60cd47a54da58c7e06146d284ed066a16b2775c72904d2313a660ccc112953b762bb8773083a0e8c3788de71bf13b6e37c86ff133d3b2e83689248637138418d4ec790e2360a762c4cb12493aee0f7836316093ae611b86f0974f151c5584a678d1a1a1c4cf89971482250a517c677174e19c24edc7670c6a1d0a4dec355075117161d682cb173105062e28141145d1e862a189da8c3318643d047038e0626f226bc4d714cd0c0636183009bd333846f442138a96084a757c71f1d5d3a9635e8ea49d4315047504b2781722c9a74ec0091d3931ae37e8c6a963b1d3458e4e69894639a25b5c6fb16d5337e2a08cde97831abc5e0484d8a92213275bc4ed207929a63568a689cbf1b0c72f4eb18c6e39dc2738dbd15321b0c3a0849b006207342d68fa106a22a4c74d85389ab318dc35d87690e821204273848b0e8604145498d1b006207342d68fa106a23a6a1b3c6fd06cd1e863a887a0937b07bc4de46ab87d61aaa533c6b91ab1148e3598a66880b148c1dc4301880a0c026f4c6f91bd1084e35c82129d5f2edc7af428589c20a12752c4eb1dd529063588a409503)) (q (ReplayFast.packedGroup 6 0x27dc4e4803080f327a43608b7f00f1071626f8f8d012f2e6c285407980f20d643608083012e11043b2843f0632326c3ce874517fe1d243a5876b0bfa19040e289ad114a1bac1f381d9097d1bae5688e03125919b611486ce8cd7157449c458f914a1b3a202c6c10b1d025e0418f9500f20d64360843f0632326c80584050f3a1d242fe862d15a2025a2c2c55312f915f64cb855112fd101621f8c9b0d822dc438d8a13005a007c39a833885372b44105829b1eea24b214dc8a51156219c448829a85af336c48241c598721eb42be8997132237444bf409793de3eac61c8eab012e30dc4a08971132a266c48b88ff072a096c5df4097914a22ac3d68891014e1644266897b12722bdc4b44079880a01e42b282d680f3101424b84950c5a1614018808309021b04621835900f20b9429981c50dd60af46ec83530ce501e600b800b09d23fbc6038fa5088a0a641dd80bf00f2402c11c842501ae025a2c2c66b0b0a37640504585810612042028ee3206e14ec7ca8359201624b470188a514de14ec2c2466b810612042028ee3206e125c1ac800b0bf219ac49645f981423c7c2fc80be8cd714ec04184811f2a10147718e03114a29bc1ac900b0a76020c771858593de24bc827873d0e1641447ef4405880a161416bc6c109be2b2415a82d68b0b101404184810d82125424b858509d20b944f686430cd614cc549907488b325f44cd891708b223fa335c08309020d644128425092a161427486c1092e310c007804f0782376438e4585880a125c24a83590d820b5c7268fef053236aa221d06b121910163608495092e310c24083590106392c27484df1e7e10140078e0b07810d661ac84e70c6e33ec4f685d31f5e14921acc6c108862a8c31683591fca369c3a0827d0b09198e7ca89ef197a30da2c2c43f088202d4126858500610d663608497092a310c1ac89ed0a57003c05e8c1686b32a8c221862d0d8213a44f589ed14e619b4331866b06b210f414f8255039614e21acc0a109d20a9422283590a5602d45fc802095471b045bf84430b03020c2c049d59c160ee2221c6c108862dfc82c84430d82125424b8cef0256390472684e91edd272621f8e1b107f1b0441f444388863f943608441087e386c05d8031107f3e34275832e8dd70f041dc8425009e2752373c98f12fa16dc4cd44438772020c24084250d82125424b812b0782013c36089d4876f082c4968925125223bc09f8d42841726544bd898d11fa133469a4083810627a410583b7082e110c79b83bc8887105c1dc43b78416105c0418f5d076e386c1dc82b1001d0ede1db80831eba1aec10584170ade125424b80311fce02f478f83b88417020c1058491144e3bc417182e1088627a421f83390882007473344438106124477882e11eba406a105c20b076f27a4041420b81061aec5bf820a85af125424b8ff48417020c35d82d70dce0edc82c820b076e1f6c16b8c9b01061aec24a849719521b94018864308850b5e04182d71b420edc82c820b076e1f6c0418f5d1936125424b8e411c0e1baa3edc6e3107d1bae35d8ebf1c990b5e0418f5d076e082c35d86e5201e3c2c16b900c8dcf1d9c2b5862d08862eaa2dccf5d1d7d0ede1dc83b70416020c35d86e50dce403c22186430062125c3ce87cc8887403c3a08743092e09fc0e887db14410ede1db83b901063f9410586bb0dca110a1dbc20b0772125c24a80830d761b9416bc2d70c8627b216bcba30061082e04186bb16fe0b5c0418b1f0d76326c551841b076e16e421f84951c82082c375883f8e324002105cb1f08ba0f9c3a587610dc21ccc7d58533028a082c76c883e8b730b5c64d8083163e2a8c7ae900d139239042dc4aa38d761bb43778761200116e60418f5d19361aec70389ed0c8609ec0078aa30dc2301a16bc08305ae137c2b3850a8b1f3ef43a442d781062c7c56882d70b7236cc35d879d0e8a1d243a587610bfa3eac495892f1246249448e8929072a1ea42c74b1f8d761d9c63d42d78772020c16b8495092e1aec62185b91b662c7c1578b7d184627b4007808309d2190c35d8b4f0dc20c2c0e88d1b053e11125a7c4e91fde111258fc6bb0106125424b8c4308ba2754005803105ca2c7c38c8fab0cc224bc1e08047120a23544ed88ee963f020c32183e70e961d843708ed91f5614cc587c145107f241448f892f11aa23bc28f8223107d2756007873589d21a5a2dcc2d70e6a0ee40418f5d0b72286c5be8ebe8b73125c24a85b9017a26be60b80308b73020c7ae84970d7627b413d830b001e1b842748fef0b720f023edc53309d22c3a39ac0831eba386c75f8f288887403c78842d788360ee214dcad1014e23bc064cafb1249020e0418761125e032404187670d760a6c24884011de21f6c2218f7b05b60b5c5ec84fd8062003c13d8e6488870a6c24884010d762dca14dc44318da0a6a221c0c901061d9c35d829b1256110c5978f21069a281a221c925124e24a42e0869f0a7a105c34b884d088621c2223c86916a5110e4338b1e8537032404187670ed21d2c35d9019165e3c8439b87350536281a1a6c4950c7a0a6e19985d3088e13b480840c981061d9c3b086bb0192004c14d841b145a1bbc477892f09fa289c22180891d860ae41a644fd85361aec04187690ece1d8451688ef125e1d2c1a68c6d151e40621a6cbfb1256) (q (ReplayFast.packedGroup 6 0xa8c54e85fd0c6a196c4d684c107ce105428389ef1aaa3d4c11489270afe1b4445288ab0f5a21d417b828b142a27224dfc083023e0f963a58719206d047e1028079023e10fc6ff83e50d8634b239dc5450a9624fa1f2c083125a081408f843f06321d9403c8083137e004c1f290910caa1cec3b5866307420e745cd8339055e2a7415180210bfa3cbc7a989ef0cda229445587ad10ea0a2c4e48a1505ee260a4e4c9771272252c2a58ab087cb26fc102811f087e11041f2876b0cc60e745cd8a9d0c6a26b4260841516c526fe03c8205023e1d9439a83e521221cee49786990caa42143364735888202ec21f876b0cc60e841ce83391f2209ec77446638ed611047bb85818986105443043e5923a020c08f87651f8a01e44d389270a96421476f411f823e0e96041892c865f062400743259252197449242f7929e24f466f8978851726244aa8943132215fc598411f840a01e421f84411bfe0bdc08f8205088210fc1458b9b005a32bc041811f0516081421f8c9b17360e947718f9500f204b47e283251f1e41ca192c695134e1b3c452892f14de24145a0851e8517020c1d28ee320163f1403c812d023e0c0c7ca83c1008e24bc4d38c150d9e229453787ed209e39d439e411f80f2020c1d2812d040a110421f80b5023e326c80685f303131394284411f840a110405a807901060e9409689eb01060e94771900b040a10fc1458441017602d470d823d00f20c641f2826900620c941978021023e064c0c4457f8a7e152c49c41899f8a3e544d386cf115621d445287ad14de219c7a987f31f0a24bc3318347124e062437a884b0b6e28542ca80d519410f96102843f088202ec05a8e1b00620c947b5832e874b01e4102843f1bfe110417b828b040a10fc04183a50efe0f942bf90650e7609fa2bfc079074a020c2bf43e580f20e94041877f0516081421f84411c3602ec7c8800f00620df45cb87470d2a3d5a1d2c0790e3a16bc5844329941e1c7217bc6c316e60f942018b4c851700bc102843f173600ac38d83291b3508161458ee30902020c81b8083125a0a2c03c8083025a1604771849109023e5422e82f706063cdc78f82bb074a19fc7e28699183a26244a188350a9622b410286d2874b125c24a8031090212541d287350b5e083439cc92f13b2269c36747358c6a19bc339872f03c200840598f9286070f041dc8425009e3af428542f78b020a2c77180830922120422e807913de3e540f282f7054e0c0c49289290b6e249c57a86eb94062e1a181c98912fe2bd445588a310ea20e44df42f7925e402c4f78f5318723e540f28c15134e1b3c45289d914de1fb442082f706961c2c181804701a600dc1dd842500f601343de878b0b9a16fc4bc458185163b8c2408083206e020c496828b00f2020c0968ee3090212442c08f7f1f8a1cd4805869719de381c75e4581851601e4041812d0dd6160439ac7390e5e1a541458481092a32c433789c90be51bae3758cef1c0e160415a87348b030a2c03c80831dc612442408f9503ca117421389ed04f61fcc70188ab114620e443a88a51ea63e142c089be93ff249c4fbcb8712491bae1458079010604b424084910dd60f041dc842500aa27ae2f9850e939302d450649bf9ea626244aa8943132225fc164854b110a2ac453e89ff09fd1bae24084910106402c14580791dc61254213892f1f2a269c36788ab10ea22947a98a070fe63e142c0c65d1306253c793893c85372a0c367428b81061244240807905362ea414582a71f2a25d480c8aaa880b23e412d89888517020c03c849109020a6c5d4857f05150a6e041849109020a6c2028825084a160415a87190e5e1bac39aca05001d1bae041849109020a6c2028825084a160478f80b31dcd1aa661b89c50aba24ea2c0c3b70781101614d8481092e12542488079010610145d4828b0b0233bc15a84fd9c0e13f20c0c0310302281c127428b931e26544cd85b3051516060418405175201e424884810aff402c7e28f95134e421436744058536120424880830e321cbc502840519de0ad47b7440587820ee421283b780aa3b9a14dc29b0902124403c8083076e0a9c78f84050a5a1cbc38c4405934a3d4c7ca84048a5b2c8c5578c22876f0a6c0418079134a12442408f9520160edc7d58ba9154a27bc61b8ab3114a22ac53788750d5240a21dbc481092201e404183b709e31d2c38c43b7a01626947ca857f1ffe421461b429b810601e4248848105361cbc1db44059f562ea420243b7934a3e5438c852c853701e44f5869713da0a6c14e8e6509e10a6e03c808313d6269424084911f2a14b48058f95076e1d0c38a85fd0b5e0a6c07cc0f912590ede3a583b68aff263c4ca897d0b620a2a1dbd00b1f2a1c742d783b68a5b3eac5d489ef051630dc4558875203240a2202c9ef0516380c45288ab10ce21d477b84f712ee25ec49c89bf12f10a2e4a08953131e25c44ca8b39130d01e64f4807882571b045bf40798d822dfc095840500f218b4145849118c1101609580790c5a12443608fe513ee00c417183e507b6100c7b4435992fe34d4480412b86b2190c320812b00f21244360843f088200c46f280fb157a298c170800f0a5a15fc00f818d02610d660958079092210140ecd0590e3504ae03c8581092207643208e1b157a1b042208fa3017604aa0ecc4911fca) (ReplayFast.packedGroup 6 0x2e407d833909f903ee15b83510fca111205cc00b056228e201ec083007a24b203ccd5b1cd900f60b2811f00f200f43a580b90c4e1d0434a80fb00262a746a59058817300f43a587190106408a01ec165023e01e4041803d0172189c3b5812d04221d0434a80fb1a96076207dcfa91de502e608f8165007a384c220807901f606c412e8013017209740b28caf0881097608f8165087e0cb47798ecd0bba0a120d8c0fb023e059401e8e13088201e40d8801304ba02e657e80b90bba0cba12ec07902ca06c4009811f01f6138421f825d0b2e142212ec03d02ca10fc0d884411f2e0ef41f380fb00f2004c04187651f8a047c4e5832d1c2624bc202873b186e229453784e115e616bc39e40fb823e00f40b28e13088201e407d802b15fa02e4007817d82fa13bc7aa422b930a23e44888cad12ed03ee0b281b103b100f608f803d0c4e01e4041812d0336059407d82119c2610fc220832d015e2fcc0c740fb807a03ec0b281d8833713846a540fb823e05943138ef3069a3ea434a8a070e9100f60b2811f00f206c401e866301f500f6115807902ca00f434c81b1002619fc33e811f01063e5431e8f7f09c2391c4a1899712e60e544c4895505921cec356819b079e20744118a311156146410886d2845700f40d880830ba63f120d8c11f035b33ec1a68ef8807b059408f8079035a171401e80fb836200b407d41b1823e059403c80130d862cbc0d8808300621dfc72f41b18d9615fa01ec07912ea09fc041811f02ca171403c8013035a1cd41b0803101be1c7c181803d1239032e3568065045621fc3d582cd08c900f67ca8583084e06c42708e4709e630dc4558823114a29bc35680cb12a225bc48a8f59007a179437c82f1094a0e3c388870d04ba173a065cc371156208c1c380cb072a0bc4164891e819707bc61b88a514de338437c88ab1046200c3568949167600f41af839108f6214c42b87b50f0e1e346f4825f019609ac1234387921a2d7c48441b19f2a30dc45588750d5a06c44a88f59113225ea0d8cf95186e22ac4118891114a29bc356889f0f060e5467b83871296170432881b10c121eaa1c3c3951f2a0b241c3478399c21be44a48969059217043c18d8b0e1e097c22b489f9f2a30dc45588750d5a242448782c91133053c27f43618106047c0b2827f0b8a01e4009863d1f2a26244cb873b138a22ac4118361033518f664e905920150d3631e8333143e0d3207dce1308820b9c07d8a4a8f2f2d8c22047959be216bc2d28e1308820cb40c747359396047a202c98511f224444c484050df2089445b85af0b8234544bb427f8b8a174c0b2811f00f2020c3bf827f0c7a1cd43ca86c30e8a384c08082e714c51e5648e80831f2a01e40b285c5023e09fc493873b186e22ac43a88a514de1cd42fe80130f2a241428f85af1c26110405c800f0312249466f8df68f2b17142e9892e8e6b06b408f89e104ff17142e980830efe06b40b287471f7a09fa2e9c07902ca004c08f84410afe02bc4e745c5823e059477983b5035a020c3bf811f0b8a18f477c45c5823e059477983b501062e5c3a3869504fa174c01843b58bc21c720d6c083023e18fc0b2802b19f601e400986630b8a15fc7ca81ad0efe249c48e87410e8e1cec34a8fa10b5e1cd41da892b186e22ac44888a514de385c4828923123e33dc23487aa876b3e5439d8c37114620e445588751046229453783b51246247c4958d21110a33dc30489f88e6b01e408f802b02ca33ec009857f125d198e03c8165023e33ec009863f0056020c73b857f0efd177e3d58cf68b8b020c7ca807906061cec61b88a514de059408f8cfb002618fc015857f0efe1d043a386951f4216bc39e892e8aff1c6c64e90588a0f13542e243b58e763e544868909122a0b241ca838785e20d86153900a851705ac83341658902047c04181650e9640dc71480f882cb020c496828b1dc60594174c699125d059648e8481010612447ca845d06060ba4153807903ca0592181c079124d0ba608f849509020a2c03c80831dc6124424b900b1b2a3e54096830306c215fc7e28c3705d2226449789d90b5e20c400789d507810d8647c8911080a1e5c4bb428b810624b403c8083092212047ca828b06c2249c48e854b08ba402c15383870cfe1a6460e83b503350e1e240849101060d841c3900a86c30d84041828b1f8a124424083879f2a01e40f28927123a1174153816486c3020c2488481123a0d8421283b886c3047c03c8491092a0ba444c8497010612047ca828b1f8a0bdc493854b186e36ac1968795078224bc027805513b200842d78e6e85ef125c24a8d9485171c64240808309223e5403c81e508ba047c145900b054e0bdc4d2892706c219fc34d897b127225a4563894a86c3059448e42f799563272145c11f040a1ccc240849108ba01e4041828b05ee10946a3889e85ef047c041807908ba12442408733040a0a2c196833505ee351c64d42f78782013c02a89cd1f7d0a2e7ca81e505163ffc27085d90b490a2e48e8fa507820a9c4938165923e00f62a58c37114620e4455887510460b244428a7d15be0bc4685803d00d21a341b08164840b1cdc76685df0e39047e03c8083040a047c3a5871905161b0c81b83fd16e50a2e10289bf087e0c64220811f0e961c6403c80832046198c39a838707420e7400983391736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82e2e0892e82fb00f4768808682cb002c043849100f200f40418ed113d20bf2043c00b054a300c041803d00f20ae4152831105620a9c005834d06be3bd400784ef019605945ac808682cb002c01e807905620d7c007834d1dea0a94188808302c9032e4ca897d13361704181408794ae0adc74a8e2d01be0ae44f789a5054e30dc45288ab1146219c537887513a620e40d880870bfa053c60a8e2f0416032c4bd41659c5a0ae44f789a5056e0a9c6f9802102fa32ec452886714de06c404385fd02ca011c71e4165997622943f68c1506f2059447b4379997622ac43a84cb162d021e27780870b5e2e1c47b890f0f2a25fa1afc2a5007a0d7c1bc86c307fe01cc1ef437986be0d34041803d00f20ae41528311134a0ac4153800b14ae369400784ef0062060c31f85a70b5e0cbc181435f869a0a94005808306be1b0c1b0c0310c7e2e5a1afc03d00f20adc6f9802101060ae41a689ef054a0c444d282b1054e002c6d2800f09de00c40be8e6d1976269c2d788a510ce29bc0d88b8711ee243c4bf89a31ae90d361528079062200f415b82b9054e002c04183151be61e8419dc71d0b5e0ffc4d28a57125a0cbe7ff8c37114a219c4ff4325970e249a18ac3b500410c4601e82b705620ae400586c10a4a139c31b89cb1f8228845c084fa854b0c4415242f78b820bea152c083001601e4153803d05720ac413f82a505ee27bc4d28497092a124452b89ed0c7e003c2ce85af060630dc452886714de06c45c388f7121e25fc8238d748623020c0058079054e00f415c82b104fe0a9417b89ef134a125c24a82b71be638f40108047001e13bc018817d1cda32ec4d385af114a219c53781b1170e23dc4878d6312fd0c0e4f7899511fe245c4be899b130e3edc5c442a58106124401e800b00f20ac413f82a505fb0a9c15c89a514ae2494493871d0b5e24b417dcfff0dd630da152c03d00160ac424b84951be6273438a87331ef109fe24b84950d8218dc27d89ed001e0bf405c420b92aa23a448082311ce105f622c899482cb243c4bf825b1d3d01e603c800b1396384c21f8441065a0594157807f004202fc504879d001e14940be40bf805633ec05f4165807a01e413f40cb92d2243c46f894b019633da03cc20b0922002c01e82a500f2328c15783c11f4a0cb4731822b004233f40b2803c84db09b4065408f803a006c45885fb066a3de203cc9ed04160f047d2800b065a0cd40478497092a020c31f83030d2a0bec188805100f20082188c00f0b3a16bc49683b907ce269c49788ef1aea2412181c00b151e0bee24882a504160f047d2822b1cc600f41dc841902cb020c0b242cd93b6239a165cc15134e23bc4828bf1125d0a964f4800a84170bdc005408f8922002c01e808307720f0420c808f1f4a27a46a3820a840b24b44938fff186e228c41c89d3114a1fb44d38925120a23bc6e1891f11aa312c1668b91180a0b2c27a8f2c811f08144e8400b8106002c3a587192045002e01e800b090210442208d450eca10fc2f882a517360284016839b06f212fc18a80d70232023c1de42a5801626e401e400b83ba020c496803d00160ae415380831f3624944958d3d1251002e0058285807a09fe035879683bb020c77041c582ee366a005c083001624b2022cc330089002e01e800b057212441e089ab03ba01fc13f82a51f4a3af40e2831918720ae4285853b124e08a4495892f0da624a426985b305090a9600581dd025612444d5827f007a34ac20c82b900fe125c24a845d006209ec80e892f0d3224a433688a3107224bc495827b0302093c007816b19020afc795894d1896238213fc03d05720cea0eec00b007a0ae41e08d2b083201f4222831903ba071413f82a485e316cc6b142a5987224bc493892b125216cc6bb84d3050b1ecc452427f801627b401e82b9078234ac20c807d14150716360856903890776005803d05720f04695841900fa111424a87190e5e07742f6871c84bf1a740ff420b9cc6097a005c00b0749073e0e7873f049d02e63608abd15a9002e24b84950062002c4d980b90016082c135cf370419082e1058fab0106124401e800b1946295c05c83c11f4a0c6408f89a51c0622943d68c391256249c51a8928841702e401e8719104a1cbc10582b11e3e0c2417d800f146e14b2105c083007a002c38c872f017212441e08fa51946398c105825f82ca08ae14f8c3084172af434b41b1845626220c5c2d90549002e7ff80b90d5a124401e808303163b4452b800b054e06c412e820b15c909762648e4b1ea5082e7d586ad0afa07641128d751fb106c60418fff0cda2294433892515da06c42648e4b15cd06c67ff84f70aa2082a005c083092200f47688a57001612541e08fa506720d4438e8fab0361076647e855111ed06c67ff873883173ffc05c86ad092200f4041818b054e0ac479b8f1f001e38f46118a5705063a1c38e8f53134a2b920c5c495007a03ec1d480b901060ee41e084191f4a2dbc19c829f1c9605962bc8015062103ee00e82b7147102e624b84950062125c24a827b01f602e40c0824f02ee062a05cc083092200f465180b904f6109c15b807f023e27bc52b89a5186e22947a98325125d047e55e8e4a809f013c20c83ba81f709ec01e80fb04a202d46d640fb803a0adc12880bd147102e638e808305063b8424b8495007a) (ReplayFast.packedGroup 6 0x85a0d8c29b119101fe03f81d7125d01fe496807f125624bc00581b1134a117410882a7040a1a6c49242119e0e1c6203fc92f00fe075e00587190efa12d478388251e3e02d4773407f80fe24bc00588250e3212d43be407f9256075c4978719090611fc22e800b1e0e0a9c6778e07042201fc10289250d3624b2108c2b11e02003a102c931200a24a449281dd899a16c47a38b0283b7341c49841d7925e06c6005877d0e3106b62eb8aeb0ce1063e3608b82830316f42df87a282fb076c3d5417987de30da0b2ce1706ba19420aac6c10c861d02096c6951e4504962668924823b1ae44a840fb853e0b9207cc4df0aca14ba065c60b019502e63d1879f0f1202e4033887e8197055471740b98f561e040338dc6811f21044528c36810f01fc4ca897b0aae24fa03fc07f0b0a2502041c4df1d1901fe2a8866a80e33964494406b88d235f2027cc51124900f64b6896915f623d2005c03d0016013c240876b1bb9013e005804f1dc6020c81b404f809e272c038806b0016189c108803080e301ac0278cfb005611047cb820d009e33ec015806b08823e5c01e83a500e20ffc1de4071807a01c4041800b1dc601ac220804f1c26189c043808f19f60ae41538fc500563e5c1cf80b9077a295c336807f114a02cc433800f124a20c42d78324811f00ac01786c10a4a139c5104071809e33ec015871b00d727b4027806b010600f40058087073e189c651807101f201645944071892e01ac01e8ca3023a020c027800b010e0e7c313872f165e01c4158800f00a60ef407d807f97e600840f08c4c80e32cbc67d8491007a0f0403f833f1f4a3f9c115406b93da002c01e8083010e013c1cf862700e203e46f9800b009e189c01e839f0106021c03880f91dc6032c03582b10572125c2488a57023a03ec13f800f106216bc492892709963f14047892c81f32fcc01081e10ce102fe33481c30b4d01c61d28497007a002c027806b056202e408e8ee3019601c415c8491010603e407d827f001e13bc05f40f9807a002c027839f024902e67688df318fa003a038c39f0cd207844188021001e37cc08e80fa80d727b405c800b0196124422e8083007a021c027862700d603e40e881c70cee19c42e88070823f358c482407188ba0f041dc804705fe214403840f99b7a0c6c08f83c0817327b40058497007a013c1cf80f9017204965f9802102f206aa08fc04700e102fe52b8fc5017e229453787ed0596011c06e843d20d216bc43540fb816634ea05cc04f00d6032c248845d010600f400580870c4e0c6c1e080471f4a014419a800f017201c6038892c80d701ac01e40f98cd20784418812f004203ce00780510781032e005861d009f002c7718083206e013a04dcecf1dbd01e600a8316809f020c77080f3010600f40278079087e2e6c16d8a5701960ae4153800b1dc63f147c790730d82026a079c03d00f2032c79b8e3c8197013c11e803d00f20ae4153808300163b8c043843f1c362e6c41f8fc51ece24b44d38ecf1dbe22944338e99124902fe49380bf15ea23da05fcaf514f6237a03cc285009f01e44d9804e810f15b4096404f8016125424b8079006200f402782b71e3e02cc01081e1010e020c77182b913de33bc31a849108ba3b446548a57060a0c2462686770b5e069c39b8b0f03ad023e33689d906b1013e03c804f001600f42b983c100a227aa027c49500f2125c01880870106124401e8079009e295c0058ee3011e0f02043c0bd141501e601e8087056201e424b8495001e06041354087892e12540188079055e002c01e80871d7a17cc2f5408780f20f0401e82c70922020c092800b1dc6109c043808f9f4a0c644f78f3d124a24b461c866d045222944518a6f0f5a274c494892f120a16dc266884b0b2a247c46a8241047e27ca043c27b04ba047c4f7892d0cda22944928929125e156432e407993da01e401e82b1001e002c31a82b9054e020c7718fc5092e12440438a57011e17e405c809b925a24bc33688a510ce249c492853f183e24a2043c0791e3e00f4158800f010612440478f371846035c20c8c09010d023e24b8495030101e64f6800b007a01e42b98ebd1511021e11c809a80f3002c24a849108ba3b8c01e8083077228e407d83c10832011c06c844506720a8c60b8e4b00e223fc48b899b0dce0b32038c92707720f9c102853f1249002e04180710eca408c0388481007a1104208800b00820ef2005c00b00e2120421f832d010600f46a2876513de110470989cb082226e41538079001e3f040798b2f0a4a130439689a5031e16bc493892d1d26229443389f680f300c4015863f017e003c277808e80e3020c07c81dd02ca021c005803d01060c0c03c86c305b60ffc1ef807106c101e603c8165001640540b28de3010d01e60418079054e00f415c830302ca0bf40058087035a032c4f789a5056e18fc5cb8695182a05f452b8c37114a228c53789d3107206c417b83110b5e0bec1364311964e110217ec03d056e0ae400586c10a4a139c31b89cb1f820bf2181c165010e00f403c82b9054e002c04184411da201044f4833b07790bf65498a21170214e20b2c079054e00f415c800b092a125c0188cfb02ca020c248817d14ae27a44d282fd019509b64bd896911ee237c4bf894b1f7209b467b42f7922a246417b890e85fb24ac19782a5924a)) (q (ReplayFast.packedGroup 6 0x9b431e41dd92521c643b78923092e24ac005893111ce247c67988c910d2119c05e8bb900a623bc3a582a71e3e02d477389250d4616c40ee8b890aa6249c1c3891c91cf24a424b892b00a623bc2008ba11a4a011c02a8ee7124a1a8c09f8e0115f5236e557805a913f227c00584a192521bec49840bd801602f470d8d5f13ea1282459c41718dd05563e68a9702aa3eba42ccc2f10b2264244fc9290e0224820e8c8ef03ce227a0aec1d102b922c62b88baa913f35e44944899890e2d52406cecb125d0dde40683770979224e406887f81ee1302116c8d5045a23ba406c4c1101a0462435c4990c662d5242cc70112c905a637b816890af25a44b685b112dd0e26056838904a204041ee48558ec21cb2429cdbd031e212e082853904d5212646983f7121920fe4a68b6b129d20ce348868d075624d446d8ff712b920c67a98365108120a61d58920904b09bc6b2464b805a00ac325481d8e8604143a0466b806209ac31a8a10870704143a143659216244c382895e82bf102c2b782df02be0e0c335432186ca05c43f18829005211d4190480d803a39fa3c8ce110f22136a3fac14f16251f960328227160a2c2c5a547d9880e1e7228bc517124d1e5624587948f6b154c32847b38ec21f343a18645070609aa3cec6bb0ed21ba23cbc4e10ba2325a3cac48d00611e36383877a8f071bbc37685770ef51db67c585351c82142a293c5270a111cfe63b870c8e7b1af463d47398442079c55c87f513e11a4e0f7869318b918765298ede86e322ec5418ede867f18e4600425386e20cfc129437186e20832281c5a70b5a0d4419b4371982e1afc020837084a7081c35f8253030e083434b84ed001e00fc02082510e7200c408285030c391ce635f802d0e720a1a129c6bf049e094c39780fd169a00c439cc4991cbe1b941ef46498e821d0c5d286488e6b1afc1718fd71de11cce42c8c2481971adc065472f84a6093c07e82868e5b2a645038a990f9a0c2c62a471b8ea2118459a471588263bf41de8d271841177e23685de811f1ab404746eb889631dc5e646e78072243226ac4d519991b2e47283f312a11a9e2758157188a14c2341c4e905c219de82484850cd73cec1ec90488cab19544a988e707e22502334c0f5097d199602c83bc8cc700c40ac90248cbb3f5c726463d8a5e2b140e9461d820a2e7a305c2691f6102be05784448bf70b7461d41b1836200e22fccf2f004112a62308be50b0a12a22f6c31f0f89179609c86a30002370c0fd80d118e9174e37f87050b8b24c42dcc00b124116562ab859187ea30da2c4c5890869161639281c10e5115fe1f584aa82d30e543ae844b02d115e6018848b1cb9015e41980571ee10e7e6dc839e8ad3101c7f845399f1e1d0c1c187448a070f7c20582a080a71c74029835f9b9617ba029c0530e3108261dc83bd06ae2682029ca2d0eda014c490871d009e081c3728dcb14521d84498876f124611843a5853880a71dbc491876112621db438e85af0e96013c281891f08ce014c3728209082e2df44e6835f1611014e38e876112621d2c1de805300b214e61af89cd1e95140e00a871d0ec224c43b6876f0e961afc20086971bc22e8428180590a5a27347bd845d1e9514b620082df0ade2dd46298f728a331d7434f85c1179913f649c85b1127913ee2ac87d489bb16fc1308bd484cf097c4e380d10346099a1a4c6870d161a0c27c8bc304be03440d1834886d32a9c30d83690a35044638081108267228c4e986ad029e08a445588750a9a145c3478219042a03b426a851b101a20e43c9821300ca019c6a7878109ba04ca27acd0d049612aa26dc75f1559136645286d0893b04fc59244978eda1c621b1c1e706c512560a7822103ce01947fc8b0b1c71123e20e848e89230eac3d2448f8aee352204cc055022e0262240c3ad09b2210223dc3db07c2124c2478b4d135d01be037806d15ae003a1ecc6c507b2040c72644698d7e2c82232c6070d4e271222ccdf918a612f218ec31d0c26164221eca711dbd0c1620086bf1bc20ef4172830517ea124c1ed43cf8de6181c3ae854707d20f3c233868d14811016655830c879f215455843a98d42224c45943a588260ef21cfc9e7125105b60b68244872325244aa844b128d0e3e2258920870f0ac47e6437980a63f321b0c9b306bf16e450d434d899a24a219fc4e714350cee2b586bd0ee6104c3744125824a24a2197c269049e0ca66388904864b137c2b58f2f04ae372c010431b98e23172188cfc915a50c2624384bc860b0b94554802d17e90c0e42486f308960eac21b80a30d6630ac3df872885ff1acc5e742cb87c20f6c08182ca85fb0b345fa42fb982e3cd217bc9c312090b9620086bf0fb2289a166c02d02062aa477842cb97ea0ef2151c0650d720fb46d7429b88263fc2086c44d02190a1626d884084ff3424332426d853e3e3419c426b893a002c25042419982255a115c23103da012412f421790ce383409c8b5114de13345c7884b068e07dc13188410f4633a422b420980b21c643728208842315d4735420589be21ea03fc92f00fe1c64220843f00161df4108892b19360ee41f38319040a24a2108c00b082226e41de8b9b1e6e0364016802f06523852102c205114a1eb40eb86fb0c02374449242059bda24920ebc00b126101fe496800b1ec601fa071c0e301c2) (ReplayFast.packedGroup 6 0x1d1a17cc3b905f239024e3c3fd05c60f6a30dcaa70c3636624e2c22503ce03ba4e1c6ad1ae526fe20a83ba83ef132c4338a6f10822d4c0fb870e937b08dc72149b988ba2dd24d9ce13149d1e462098de10cca21bc1a98790935f108456049ad88ee29d24d5c2bf0a35268e2b88a3a8a1f0ae44de850e92330844521491588022f1a486c4e31fc123b617283be91a3117c5a18c2486cb23441b248e58dfe2412469cb1d1c66277a468c00b1f75212627484eb007d0a8629082a0904b356c284481388fa10fa0b6c1ef0f121e143d78f2d02d91fd61de80551a4e17bc0c48a188f6710541de87a19a4e28623c8c3a706e612141ed473b8ec235fa39cc973072a265a05cc6b901710d263518348842f1a8c10b439f8d620e7a181c4670605186635086188e2b1a8c40944d78d1e135a232c3c308c91b8635086e08dcb125c3d946a98d662c4a344c00b166d18561fa8790887b1a6421e45078d6a141a2efc1ef1049177635b8738863b134c18e45db8d6e27c226ec6b11b71136e35084dc892b1adc24a41c987ea136a035c6b900d502fe0e480be8a7b02dc12841418a7a05022ecc33b1db9165634d85948b371ac46eb40cb8a7a032a2cbc6b70c29030e34e8e68816318dc586400f8162003a05bc0b7001d0106020800e8013002406140c180120302039c00900e501d600480748af3015422441b7889624ba06bc0d71709047e0db89310bb206dc2d785d1004e047c2bc892f11de1a84194892b04d2249c49086070e36248c2ee8c4f0e2915e67e98fcf12ce24c4643892711de079c11087f48a6f24bc48f86f708be1cfa252caf7123911967a08fb3079a2b7c03288d68887089c46a427d8d761da4138827d04f615e2138c7690d761f343a1863f0f2902ce237891e80a312fc37284c2804f047c013404589c221ea013c00b0bb217445f48051008a009a028c4e1143609c2022cbe9001617642e880451ea23f148028051153e2432028c5d917d2002c2e880451ab616bc028909707ce40147e28f51015e02cc7cf405180162fa480285d91f8a17440228f51015e356c06285af1e2a01447cf8d911e720fe411488ed1a6222dc45288a304c229bc528870d17ca394468e845313bd0c163bd8d0284e317642e8804517d2356c2d783050d923f140058f51015e110c13886c90016009a138c00b04e2246c48888ed121a181c2a2846511a6340458d8b3f205e22942528b6488cb002c02a90971c7a100c2cd4271801614dc48188f511f209c41f390971a3109c635689c508ca2294451846b14de294413885de8a6f37c445d8a830a6e165c60789c48b2f25ac58d88e08a6f015484b8e3d07ce1aa2221c6c91f8a002c7a8899712de261448a88fd1be222ec5418b1b11ca015484b8e3d07ce1cec61b4305801617642e880451ea22fa418289970a6e266448a88fd0d420012182c5d9008a356c182800b00aa425c71e841b080625044cd899d130e25c41e78952860b002c2ec85d1008a3d445f480af0b5e165c1f387a11a561174606830512622edc53c88c714de176c4978443200d176e42489068b2f002c2ec85d1008a3d445f485af0b2e31b4182800b1ea22edc2ed89111312262c1f188f88bb7002c7a88f1518da002c7a885db0886166a2edc6071ea225cc7b289551286299c3448ba68b37246c483890d079e2422221c60718da270c46388cb14de22446f884431c1223c22cbcfc51f6a3e7a022c4e1008a1a5a08fcdcb1ab502be76d8c131231011605780590016011436340b3934e422c45b40af80b2002c6ad85db0bb2174423e908d0882035c3bb8e9080a323441f188d2808b01146ad84e1211a01440578597006101462ee908d008a138474b859b1ce600c2022cbe91ab6425408f800f016601442208d5d0089047e19a82b51b5501666ad89a3023e01641d249a38bba176c4d083a48b2f060c31d411f9ab61114220859708ba11f484a83a51ab6036c023908d17d2002c2ed85d90ba216bc636830d08260e9c72084c719061d2c49888ef15de2edc53c8329045a232408f87f9207526560058c17170a41124a3cb070da1245e11486ad1156228c099887513a620e471a8d8300d21a3434784d706da242e5f387ae819b033406a857e91ef017471c48e985920eac473c6b709a6044476348db9936236a38dc44b0e35236e5438dd90b491f5e0f384cb0442150c24e43698a86053c3eb87f710e2231c0b180ef17820da47ed40238046009430f485395121db2409c1e7027e343a3dac6bd09ce18dc6de8d59031e214c40e827b0cc609ac1bd8a1e8f07106c522440d8d7a387a036c56f081a057c0368abc8dc32a840fd463d957a14840368f3a8aa7041451045378d662662169c813102e1f7c3d587810032065423183b305a50e1e1dc83bd1e3e0adc4d0426d882e1e0a0eecbc90a6e117415f8ef082bf057c54a40bd85c2301a02dc05b0e321dbc3a58497001624ac49489311246341c05e8f37077a2e8420b86d9123e247467983951192232c43988911fe62dfc49285b10f6902f602d8719092e002c4988d070ede248c494892b113e0ee46f083c10dc2105c48f8fa519e60c6446488c710e61eb47f98dd11592249202dc4970016014c38c876f125624a4498892311ce02f448f8cf3119221cc0ee83b90782106c37084170db201f402d88db1fe6111400e8a0509be))) (q (q (ReplayFast.packedGroup 6 0x23bc350830f057e0bcc40f8a6f0a1614243cb8a230b5e147c5e68905124202d478f430f8d7a159c26f80f90a6a196429343078d3240d45388c36860307bc0a786a8854b0d7c38e42a189ca243213ec44b1f3909c63ca8f05006107464fe85da80e701cc01689bd155106fe6f081d10532357404881bf057a0074729803f05ca289c35f82371fd6148443d41d18122357420386bf1b920f842448bf4837f024435f8791080e024435f81bf1b920f842448bf51ab906fe3b780f7037e073e4068930837f101c0df868306f235720dfc407012206fc78383bf080e1afc664802d039d06fe0488b8106a606fc24281cf85423f2a0dfc4070cca289c0df8d688123101c6fe8091011615ec203863d10f5055607b893081231afc2b4892f01ee101c04586bf0ad21bbc4958925043e24c4568891d11de1acc37982a51fa6079c4068b69027e341c49483a91c1a26dc131886510ce29444468523179e19442da8275119d022e49584070122055426f867705c627ac35f84070dde137c341867705c62e840458a1909121a9c018408b880e1afc1ef808b00a1055635f84070ad203dc0aa847d16e505564ba892f1fa6259c47786a1151e24c44938921125221347a581d110e210a470240918d7e101c00b80910ede1b8c0e7805d01ee24c407b853b0ace23bc7e784f3190e32940a7822103ce08640aa87fb08ba21d44d58dc8839f12e41ef40918ace1afc20386ed039e0f7c1f08c8f090a2aa413884c701223b0a138c3a706aa14320e7c6bf080e1bb404581cf08ba13020e7c8ef01ee1afc203856700ba1bb44e0821f03ce24c40aacfd31f9e17dc46487f91926086207bc6bb0ed2104c376815501ee2994045830081ef073c48f80f70ed2055435d89af08261e742ba84f300162704652891d124224bc47786a103ce23a20e7c92901ee1da435d8413148a09f4138811f09c214e47d081ce8603121c260420b8f5a10bc51a415581ee104c3ce85750ed2291435d89a302aa09f4138811f09c23e3c7d087951125055607b84130f3a15d43b48a450d76268c0aa848704161f4c32283768417104c3b48eb482ab1da420980f7148a249c07b84130f3a15d43b48a450d76268c005891d1242247c7f988d505920eac6b3887681ef0554209876901ee190c32089e7039f1e5443f803081ef055420987690f3a073c3e681d501ee18cc32f8f87006103de209879d01ee15ea0e7c4130f3a03dc0aa87950c6a15ea07bc1cf0ed21aec20986ed043e055418087950c8618d407b892504162d1a0e7c1550602073c3ca430193da104c3b4830f060e0c0450343078ed21aec20986ed043e31bc6e080f7060e2492187c7690f990c1e105892e84f7075481840f788261da424380f704f60c061cd84bc84f703dc24387d90ed21f34503830081ef1da42098155090e03dc321864114ca3b9401840f78ed2104c0aa87d90af6121c31a86330cbe00c426280f717dd05563b486bb02aa121c3a04155860e05543b486bb082628ac13d8905124a002c18789271ab20cec3e9845d123a248446a891f12520fc41d584cd114e1a7c5a3430f920a07bc28884cb20550c1e3b486bb08261bb410f879d04f624946e0856f0d26082c183873b125d0c1e3b486bb04f6104c0aa879d0dda37042b78693124a087c105830713822622183c6bb0ed209ec209879d0dda087c6e0856f0d26082c18389c1132d0c1e35d876904f624140f784130f3a14ec3768dc10ade28ac3498f41043e082c4738795039a3e3c1348de7001625940a78cb70ff621d427f82bf060e0c3c6058ae90b5a08342778fe0860f0c1c1dc4965920a07bc65b87fb10ea21344e0899091cf2e4c49746938d761da413d83008417002c5c6869f120a082c1348927125609c4490891f12520eac810420b9e822e3434f8921124e247c0a783ab09961a4a0aac155124e082c47747d38e8e3e3c449420b924a1a8c10587690d76104c376821f0f3a25940aa827b001615ec11b892113e21f4c2438b5b15760afc48e88e7125127c600586bb0ed209ec49084130dda0eac48f848714ca2d6c366808915520efa3e9c4cb0af6125c4978b8d1e821a8c48287d30fd62282105c7690e32104c3ce85770ed21aec376821f12ca0554492892b11de1aec3b4827b120a082c497825b10c6249a4b2c6bb0ed2305413dc7430e8209ec3ca415582aa247c3b4889882ab05541a6c22111dd055647787690e321ae40aa89051ab2227c492841300161e746ce853b1f5625941d5834d0e2925964b289611dda257a4f6c7690e3127ae56d83a693cf1da418587950f9905563b481551fd21e52437c71f11de1f9e5dc8df48b1b112c1d586eb0b1a35823f0c7e10fcd15fe7d787cc879b1a7c43383a1978a13da031c3ab08e2018c1e64243803a0e8443741a381420c32066c6af03ce04fc3eb83688077117c2258699114a228c4568a6f1072217c38881a3106e1ab41f583ab079a03342bf8841086e038401d879f04863c224f0c45117d5276e35683ab07de373a3f8c54303ce04fc0fd87f10fd621d44e98e1d0e42176a39ec41b1521192611b873c86eb1d9c35e815506ea19224ecc76b174a1e543a049c78d8a271a267c6b117bd0bd62b183fb0022059c26782f493ab045404f49d19dfe0b865498532850b07c4142406f85c20b8c362806e939711e471149c98f2a) (ReplayFast.packedGroup 6 0x106c4a488dd126e001c24a896a800f0eac35086f903d21ae442087ed0446289409184c904b635ac0328521082e10041f384f3100614442b38ac9056a32240a28e390ffa20d46e38063058205b4003453394de2b64002852112621aec0fa841b0e960bd4298c23719cd14863f6825b0d4207a429085310dde087c6914531800a29bc37c825b0d421c1c2b882f51262075c38880f7036e248a293c7a70f161f8c3de80008a4338ac002c521000a104c3f68a6f0d420bd44958df10b822494293821f1c86249c3578df48a4f0bd412d86a103d207d40fe8047174221ba290c00508261fb412d86a103d21dcc29089250ae21bc410f81fd008e0e92290c7ed04422282002c9230d421d44359800488b3087c5e842f3857210441df42918ac60bca147c28f05210dc61b8870c888f0ac471883be885f35c4018441d86de09ac21f440f8aba1642013c4e1004d101e2708f22871b1c941c0c0b312410c064938c87060107ce2ba876f03e50df61be851882bf15bc0af437d888e22ea013c0271e450d7e1de8055139d0bc63cc84970ead0b860a78221027e1f5c688408981120b9214bc7d710e109e650c83bc8467169c2d5837d066d07ce0ed841d1b7e1ba4715891903e3270440641db83b610742bb87730de20e8c0f883bf012a354a0f8c7730aee337419d81db083a1bc41d181f1091e025477d41f19a7200bc1c081a883b70e8c3b98577083a005419d8cdd08b1064658885da82b31dec48c41558aea0ae448a80951d8501ce683815500e5039e683807301ee09e435e80e70536267a039c051123e05640c889231a0e075c495815900e609e444f892112521d7438382ed0a2217f41d5844b116602043c68297124a235434f83ed03e106ee017802b04d63f920acc0e704f201cc35e892f03b6105c28f407380a2247c0ac85fd01ce24ac13c805103b601cc330800b037507c622f86b9179a163437588bb03e607c441e8c67079506ee49489211246247449781b7061e0fa458a86b910ba216c41e8a6f07962e3c15f8c831249056602881db02af002c05ec829123d01ce35e8b930e760414135802f06fe3f5c29984eb02b1014613c86bd01ce29b4170805101ee198410f82790d7a039c2fe80bd19ba01cc2758ba1008e010401f8fe1144e1cdc128890505e224ba039c05104f2039c2fe838d19ba0b8407b86610016103c49589290c06181411b88d5125e248c48e80730ac206ea039c91d0ac208ca028c2e1081e09e435e80e70bfa02f421784070a4206fc26f8c830a621cd44f58157144e0144039820d06bd01ce1df820d00e501465fa80f500a1055e7928d5d02ae3f8411b4521952a28f44248d5c885f1dec66e42e184f2341c07385fd12621af428f876117261cec40e8a9907aa0b82207c2790d7a039c683840f085e147c498442f9a0e24c413c806d046a24a4495889f001603dc4918205085d147e3b086e88a1f08dc53644fd802a14b2073cd0701cd12e61f887e481cf039c668893088f72bec494438f927e24d449e8939126613f447883ab071d11de4ac896d12d223d41d585b1071f133435c871481cf039c0eb8d0501ce002c683899281cf039c07b81da81cf24a413c856701ce227c495838f124610be21781b7836e2482217c925125e247447784cd16f50e3e13c856701ce14ec30186051246198449781bb871e14444928921123a14641ca88bb117e28b4410885f11aa2c5467581bb08c628fa13cc2791255039e49589290ade039a1fbc3c9182e1104222837b00610f2605d89f4878f1bec3008dd087530984665888e86f31d645ed437785ea408a178c92912560bc4477435f88020d7c693803f07790d7e2008de1057226f4172431b8d321a6c34e892f124a0a94477430f88be119c2e242f58e0e3f4c07b8c7885bb0eac0474001809a000455a42c7857215d420b831706260dcc28742538dfa1834239902e8437105c493800b12621abc16388c90ff221cc10d891f0d7e28b4221814f0636241423d82bf108e094c49442c780a6249c00589310d5e24bc37982f5061e1d2c5ce8a8b1bba11fc2ec421b801624c449387f9107a086c186892308ce0b7416388d507da312c5828443029e0f1a16ec927123a0d5410eca2d11a9086e439883d0ff2249c00589310d5e28b446a821b00ca1174233847708f2248c4e082dd123a0b241f882c1175e1a3434883af13f60874391851c85bb002c4988c6d101a1dcc6ee421b907a21cc3fc800b126223541aa891d082e0ac41de8fe10436241416e820686ab0b241f88c4a8437002c4988355043602d44ca825086ab0d5c1a783551b9a0f2210dc9310d5e0084516817b11aa110c197806504350d5615b82bb123a0d4e66f8924865b0b2448e430f9ebe30ac3948eeb04d23b3419685d5088a04bc80842f59262327c0298fd285bb087c11a85df11a90a5e4928c51125e24ac00589210a3222d440888bb10d21bdc2b786bd0d3e01b448f83ab08be14dc21b831901460bd4298852f05ba0a5c4928c51125e23bc3ea8929112a16b46898a0704a10bd626484f9052e04fc47742338e96248c1fb807b125e0c3c496877f0ef21a6411984a70aca002c360862d114a22ac490808301f229bc3c988230dee112c0a282bf0e1a16bc17a430f89be24bc491856706a6391c187435382561dea187c56709be1d2c1fb8011064a)) (q (ReplayFast.packedGroup 6 0x220401b40498862115a01bc7ed03d2096c3508201172a02944018a6f0df237c4388834b01a60124279803701561e2c2e787bd01d21ab411888410b1634dc12440e9814a29bc35086f904b61c446f8834b0fda07a4100804909e6034c05585cf006e00040038803133a1acc07440f394de37c440186f90d4207a4074c84104de162c0a140ab8fda096c3508b9503ea269c0f486a1100629bc69f8001000e09bc4ce40378fda07a412d86a1040229bc37c871101a637c45ca8803006e03cc0cc8d3f049203a421880ab0f8e1eec63940f3806e034c1a5878b0f7a31ca024c7ed03d2096c350820114de1be438880d3172a03cc024803718e629bc35086f904b61c446f8834b0002200c0f487b70f7a1f0c3c58397033234fc4c0824904e610c405540f38002001c80240498fda07a412d86a1040229bc37c871101a637c41a58b95000e21040798231009225f42688b0081e71a840f48a6f1be23f442c187ed04b608045ca800703ea03cc823897c81e729bc35086f904b61c440698df10696200c0f483970a4d02960038001200a1a8400380010e0e193478180339bea24c2000c11312561a8453786f904b6044c383800720461c443f680f30242088c5f081e91be20d2c51281a10f4e1f8c3c587bd03fa011c40183790b82000401980a507f605aa019c6f904b607a41238c29037200ca052c6f914de044c3838007204637c43f680f30242088c51281a10d42096c3888be103d20d2c25184570d5a10c44208123014a096c3f68a6f01e6044c38380072046048411186f91be228940d086a10e222f8440181e906961e2c3de87a70fc607f41bc80011ad6055c2af89b11156208c2e080470d5a0a3c3ba816b924a0bcc48e415794de044c3838007204637c43f6812104461a8437c825b0e222f841a582951a510486003892c822703cc0058157022602f43b5816b07fa196c18441138d421be40f4815702421ab44208113124e134c26589290ba22492089c6a10df207a40ab81210d5a210426480f30fda044c24581d701e61dac53941d78d82154c2b2823b1249044e079823d03d21a84003815702261b043b58740824308f40f486a1000e03cc37c81130ed6002c0b581d702421b04119848d0e8104864c3812103ca263c42085d1099625f2119c0f30ed608cc2458a9684671b04079876b006208cc1888a210a5e1d1c25982f88467001c3f6856512fa33d445041d789923cf4420416b8ed62262089c76b0016189c31686330c6a196c3ca8031098612f408985f310620ff40f2415781e6002c00386a103d205ac0eb862d02ae04843198a6104f63b020abc1d70c6618b40b580f300161a840f486ad02ae09ec4938d9f14c202f20abc0f304663b040ab42338d5a075c316816b0d4207a46cf892684070eac48f412183ca258c090895283af05ac079876b000e1be435081e9047a226479e800b1242247c1d58d9f1082249c26686c114e624943a08539020a2a4c041416b81e6001c12d86a103d224a4496876b0c4e226437c880303ae002c3568921123e0eac42084c90b4e05ac12282690e8e272424581c315d23d0c1dc417389c240e20b6c299070903ce0038707206e03ca090c9870756367a079c0f30016001c3f68a6f0df2096c35081e91be21c442d7834b12b63164356812112b22fdc0b685b3030216fc4b087bb0f3e088c0fe8cf912ba367c02389591a3e00dc15382b9077a013449a83e700f62c6c21288ab0786208c6da87ce82db29bc37c800b024225645fb80070d42096c3888c5901e6256c0fa895f02da269c2708a6f0d421be412d87111be20d2c2d788030fda07a451281fd0586068401b82bb056a1e7c11987c3051505b6079800b14de1a8437c825b0e22256c090895f09c225645fb800718b21ab46f8834b10061fb40f48841044607f416183a9054e0ae43d387a30b9e24d43f187bb1a6215841ca83f504060002090c00b000e29bc35086f904b61c4462c80f312b607d44d3825b0d4208f45378a490df21c4422886ad1be20d2c2d788030fda07a451281fd03421e9c3d187e30f76048442084c902460b0c28482a7057214ec49b8edf1156208c0b6800102e60fec0088291014905b64018ccf0b1605b2090c43119d204846144291852a0a42111c1f5134d03ce0038707206e03ca0ebc5a90b4a05ac34a8b2b048905b6052824881e7002c00387ed14de1be412d86a10e2208ec62c4007800e249424a82f50df203cc5378223000e096c35087131fa216bc24a874b0d7603dc401862703ae100475887d7124d03ce24a82f503d21a8412d87ed04461aec24a874b08b20b04383822301ee05b40f486a104b61fb435d84950e9611641c880f3185a18b4290445988022e8422c86ec8a4305b435081e91242249c1d586b51b3d0b0611180f7092a1d2c35d823d1422212c3a140f3892a1d2c11186bb01ee001c40182c105ea3bbc55d862717e61d0c1348105028605ac5178de104d60dec2d684ed09de03ca160c4950446001c40182c105e912561118007100629bc6f885af1fa20b047ea892a83af075c3a042c18d7603dc3b38eef1576189c3a18269020a050c0b585a911520dec6f0866a8447001449841d78e8609a4082814304d605ac1bd85a882db00140eb4007800a075c003892080c73f5c2a94007800a148449886bb01ee14cc2258401082e) (q (ReplayFast.packedGroup 6 0x2484032807b01fe00dc35d879912ce1afc62f89310d4a106c0bb88ef03ce1a8408f80bd123a19341088925027e08842a182e10fae0da40ce86e082ef28b4032c09f125e235407f80370d76027c3cc802712621a94032892112460fb46d7883d11920c0a0aec44b1245048e3eb87f6823f1d4422586a107d2047c41d883d14de2174464871104fa12a208fc1e70d42112c1f4811f0ea20eac53e82c51b5e01ac09188c7119a29bc42f8bf704fa32fc67f412380ce1d4435081e7153616140ae820f0f5e1fbc3dd87890246223c0ff8263009905763a8885d03ad047e3a883ab18d6210441582771076216c46382a303ad027e04f80530237079c477409f8d76009c498809f0dfa248204fc4970d4a1aec35f8027006e317c49886bd05e2327c04f8923119220f401386bf123e2484151821c813f00dc491811b01fe125c35286bb0d7e009c01b8c5f12621af41788c9f119220f4490892711de3094351809e8237125c35f891f017b1a9435d86bf004e00dc62f89310d7a0bc464f88c9017a20ac41e89271246132c753809f924a084448e40598a9e016202bc97b092e25fa01bc695006e015c2b8809f000e142204fc09f006e015c2b8877308263ae204fc057006e104c34a866503d1015e35e8057124d0166164814f00ca0fc41138baf1aae210c3478d8080af249435e803703b61dcc02c8057004e03fc04f891c81ff1afc48f409f899620cc1648d8310ee20d45d788d480b300dc20986bf0d7a076c492891f123a249c47782c909961f5c76340378d7624c435e81f113821afc48f82110d7a25d435d8fd3004e259c49886bf0d4a249c4958607071a2324439814f065a146a013c6bb004e1d2c02c8719013e00dc7e9409f804e1aec178405980b6227c013874b0d7e1af435d89310d4a01643cc8fd3123e0e941868413008e3cdc1538f1f03b602ec64d87f3087e117423f8031013e424412189a102ee07840d5832f0b5e3f7439588c910e6046c804869f1e99027e3f98ed9123a249449382c9023d016601386bb05e2016c01386bb074a0c3420984051e3e03fc06c85f31fa5009e35f86bd0d761a5401383a5061a104c02c8f1f1e6e02ec04f85af0412069c127815d1a4e3cc4020415d861a0a9c4e0893102ba3fec808900d056211743f98f5f06b624940c688c8813f1afc35e8027061a016478f82a708260e944e086bb1262068c07f809f03b6326c3f9843f124a11747af835b11923f440c6c69f023503fe69381890081027e02c80730d7e1af4013830d054e270435d893104823eac49789250d3e249c1678ea101fe24fa02cc059004e00dc4e081ce80b3016401340378f2e104c1868037212e076c04f8f1a806f1afc35e830d211a34e42098695002a123c4458c9b0cca0dbc76a8c3e804f1af435f8027006e04c6093821a806f1afc35e8027082e2a1409882110d7624c40c6880d006e241419486ff1d5e23bc35e88c7124e1f5c4924037806e0c520c6c0270262084435d86a5092e3f8c482824707923b52098c0ff004d04b60938f5e81ff105c1c383b9077a3c7c1588f37008205ec07f412792460c3c48f40278d7e1af435d81a5004e016c093812d0bce3d3c35f86bd203104b609681a4824f069434a8f23034a009c10086bf00b616bc1118f1f05760ad410480210836049c05a813117361072098c6bb126224141378c150146227c35e8695005e0634098892f045a051432b88b90d51088e0d2869507721b6c2854201825a08042228f1f06a23ff2100c2090dbe081a013c027034b1afc1198245034a18a420e8233048a069476a85a1189209140d285a119360cd4119862b04621aec352890504020efc7f186bd0d2a088a100c6bb0d4a1b7c1038fe2834b091411986bf0d2a091c0d2841d087e16946d582011879069634a82450466069479986bb048e241411886a519360abc7f141a58d2a175c44a85a71d02069433a8fcb0ce5091e34a8fa9006e3cca122c247048a248a123c2310d7e1af435d894d129e252c4aa893316da1504123845d0f5221c473c42478d7a1afc4a6894b1266150435d8931029e20fa122c6bd0fe61aec35e893108ce3d2a119c231039f1af435d81ce84631af434a849700b61c6436c83b919361a2422285e10411088e7aa8fe0840300346ec409f8d7a027c76a41e98ae2288a07fc6bb0d2a2794397405980b2101a04fc421002e1dcc35f849701ee17f43258115013e1b7407f84c0823f132c477813f146503fe36389310d4a1174241810501fe259c12883290e562324439891f123a07a408f8d1483d30d4c493409f822a1dcc210809f0de2197c08184c483c7078c1dc41e587de0b2411489170da1078e12182bc813b249c492809d1251075e2c28bb309e906b62ae8af6834301b411b41998ebe103a0becb2f0d2e13b4661416b89ca138c5e940b78ada2b4c0e38a72815b061c0bf80b7015a0cac010416580561cba090c6c10241055e2a285ff167d050e20a87f482431dac4ec8ba50c6609c2007c00f0041044e35687530c0e29544da40f385620ee2074c4df16b9030e02e8a3c8157169c33881ad0386078a052c65302ca05f2024c8a51dbd00de05a83f6800f42542f94001800224c409080c3000e29bc3a68df103421a8437c825b0e220d2c35680a510061fb411d826f045e336c5f085cf009203ca003c001000e) (ReplayFast.packedGroup 6 0x24c437987070f322474493809d0802247c1648f41024e106c46a83e70d420d5446a892703ea210c41e87ff11922a9c392822d03ce03bc5eb85070a2627ec1d78b9882b30274200820b024e106c48e8051124607d4013800b0ece248437b81dd0a62249204ec91d00a2249c1058923004e05640058767116224843768925043e04fc15e809d10ca21b441c8a5d184a228448f82fd12090af601387670dda087c4588925124e189c3a1826902450776493800b1242247c1d582c907d236120acc927123a153c04340cd90e2231c0ee408784161c1c3cc892712621bcc028864d019a056449282bd04c2021a0acc027151d0336493814f044224c4357820b0e0e1e6401389291e96329c22e812710f20f7c3ff88f6810f088406640518416248c0438931001624840288925027e0be2028c20b124e1c1c1bb892b010e24c40058921124606dc0288923082e100448e81270e66247a028c7070416248c0438931001606dc490892b06ee249c0288127123e1ccc695891c80a3021c498820b12461a841dc800b124224ac49382b9123a151c14a892900a20bca043c92b0e0e249c10589230d421c7c406877b02b224741e7891f080233740f383b90e0e20340138cab010d082e07b8931124e104c3798221041619340f081db124a1fcc15e8261019a1c242ee8721052d082e49381e701ee24c435784130d42009c3838fad101a37d448280bd010f24845478929190e24ac7d68927041611bc043891e841716cc35786f3188e323459a820b118d021e26986af0de6117423a8473010e0f6c439882b057e14741d883b313f502f62098027061a02f46938a05202103ee7c680fa8623169c73d8674861324143f3893086071d9c0138539070619aa17ec767004e2e944358c570afd07c648e81f105e624a217cc92b124a0df449342f38b6605a2175ce311bb10b9619482e1925224ac49381ef03a10b7e265878e85b734bc268414b8c1e052c35442d3804e14b45ba8b190ade3f1a14bc4cb052e3872091c1e70246176a0e5c1cb1c6d0a063b380f709f909fe3b3856b0c5a2a4413f8a1110d6126c1ea89d084ff1d9c539420984122e8427684ef143108266f088db0412278a0c1c02716fd041e27080270ace18dc2928b671e1e3a945b040878b661bdc43e88bb146a10ac386407f96ea1b1416f84930cb900ce0a186c909e21c74019865500aa273c2f480871dbe2294433807f054e1f0203fc6c91dee0fbc49e89391a7a24fa03ac981132634f44cc403387ce0ee416787190ee216bc0a184f10eca0f9c15382b10066273433280551842036406d81770d9613bc5c28551067a2294451886714a2274c27b868706520a0403a8fb118560bdc22e85fd097e1104083839b0306140a019c2b106ae0a9c16787190ee216bc0a184f10eca1ab4364828305a617d4848807f1fb200cc76f88a51146219c528827e80ff286438386c91f4e01fc74e40338066076213fc34504fd0b4e0bb86cb1a7a253c1f988e282870b3c1f386c91a8a0ee432a81430a0a1c720b5c2b902d617aa167c91f07d6248a117c22f027e296c41742cd84320f1427f42c78e0217fc51a8f830726194c169828c816f15b431680b703510b0e73089c8848709a412142c18d6624c215ec6af099604fc34f81e7044207ec43187f10fda17341b442af8c1a26ea152c2650e2109c66f0827117410a6e13a879a852b13845ac4291804e1a5a147c83710750a2e11385df1622335a13dcd1716ea28f42b6862f07b1091e123846507d2235a139c67d0cf221d428b427185fa0b92135c2b906260c5c1b982eb1511082616682e4812b02541048027125e1a7c350892511de375434b425b923e092615188d4848f0fb423242438bfa181c39d893083a3074442640958412014c04a41ff88c2248a0f4c84d1251025610e867b0412090c49887190e96125c12381ff03d2270462f8d471502232443981ff041201cc04a867d0cf22c5c49342478412378410481ff054a091c0aa8027056a0b945028e84848f100401383b903e73fb42874155892e07cc16381550029091629c81d68487334410441d7804e03dc3728761092e075c72d881c8483126416d421b84363292119cfd301ee1982118c7d1125d088e47786a1125d084626f8852805700bc0158ff4841f1a8447741ff842208740ff820f0d2d0876492821b8d4623ba108c4df03fe1a5a107c4eb09d2330a0ffc0270411025618d8095125907a60138a8f00b5075e013826b0062409c3e6409583ae14ec013829b092e07fc04a8015058e07c204ac1d70a76009c14d849703fe24ac55b81e90836125c15c82c7012a0efa0aac155058d07fe0eb81ff04130c6c496418b89d2062a100c5550a8626120ffc497009d075e49787d103ae422449741e1804e104c4d1419787be2a340cb41d783ae105c49781f1082e1a8448e88ef0a9e0c9449341d7925e075c0f081f1925607a62b0891c83c324bc35088ef1baa372c0f441d78d4214ec47782b9077e0a8454441cf8572291a0d5c55d11e1069615c8d4083470adc523419d887e363419c413b827609845d6418d91c20fcc4a6417791be0fcc4a5411f81aa115a07fcfd10e1902f65478f1e813f16fc2de879e80cb25c44a98ed308be002c4b140378d1e228c4e982290266135c4854027813e24bc01b8923004e027c0db86bd124e))))) (q (q (q (ReplayFast.packedGroup 6 0x14e01f802b01fa02844958929124e23bc4918053125e16cc5848131109a022c49040a191de014c119408b869621c2020c7c902e100fe01f8925011603f401f8041092e24bc7e882fd126200ac7a980a1019a24a2050c02b124d022e050874b007e337429d808b1249028602082fd126200ac07e8fdc8117010424b892f0d3e0bf4498874b01fa00fc7e8864d00563d4c44f823d14d62a2c10f8929124e021c48e88ef194e053c234887110f2235443387ad0fba004427c85bb0b26059c09b81af03be1f840ca4041807e00ac07e80730802010411982f500a6249c02b88ef052e2492020c40101fa01cc01f802b008224bc02b80530116249c14b88ee811700fc4924041808200fc491892501fa00ac01f8f5304023f4434f808b001624845e688bb10d20e82045c03f00560dba020c02b007e03dc1b78b46807f00fc2718290807f009c5028041007e0834020803f08020efc742802703e5010e10588ee80830104200802b004e289c1f08e0f06fe286417982e680831004015808b0082010c19588ec8117009c502402b805616bc074802b0b5e0d8407e889f1fa224bc5a3849700b61c5c03981b512421d2c3b08923126211843598725119221a4064892a8057060c015808b03520bc404581a912621acc0508921011604742748a1a823b0f2401381a91eba04742958030823b00bc34b84e920223cd2053c73d0c91028605380fd113e0d8404584971db224bc050870d117615ac01583611db203f444f8027046e23bc4928a6d03ce248c1b1891e814f03f444f83610116125c76c892f01421c3445d88690ad600ac20d8bab12621acc4948925124623bc230871b0faa079c2fe858d0ab6247c500891c814300ac045849702ba24ba045c0a719a203f4053805b0142022c039802b06c2227c4988bb918be074c39240a780560d8407e80a7082e15bc08e800b070e0c147ae801f0036005464284472025047649080a1005624bc1b08ed9011603f444f891f068a1ae41d588bb11de079c092882a814f0d8476c892f014203f4039802b113e2b44053800b124204741c740a7814200ac497812701fa0d840458073113e24c45dc87251192232c4348891014d02860508921001600ac07e805b0ef629ac66e87db1bc1028604580fd00e600ac1b080a110aa1cb44978ed9068a22ec45e88691122029c036c06d0501029e4918ad1094a029c47e87d512f502861b080a112621acc04580fd00e600ac1b0889f15a2248c2308725067e24aa045c02b01fa1d2c0b4808b0e5a1d5a0b4c00b00b63d42045c74b11662b4407e8361113e022a08ec11d02d209e208ec11d11f9022e49088ef011604764c68951023a0dd2045c1e71252249448f86b9092100ae01584df06c2022c0afc33b037e02860d08108811700ac26f80a0805703dc19d802708260d840af80810ace390c11b808b0eda072c28582b500561cba0afc15f01430dcc29d80a086eb25ec1d584cd0e29028605080f712621acc07e833b00e627045a384a306c2227c119838d11de24a44928217118d0dce05080f712621acc07e833b00e6104c1b0889f004e1ba43a5838d03a724ac464886911de0326064892881430cec01389c101ee03f418680bd1eba403480985f108fe13a414c80a103a50da6230834b19150d8e41e83ab054620ac26688e284f311dc4a442558f0608dc20641a98ad618b43b3852906ea06a2126c56709ce009c5b38bbb03963a6c2d641018b5e0c6439f40fd820203f4013859e82ff1b541dc410181fa094401380fd189e1a5c2738c11008204045d08f41151e08342cc84c902fe248413c83bd0e3a0f9c2098417125e3b6409386f7123e23bc1d5836308c905fe0c2817f07923bcc018837b18223dba080c0fd189e009c0808c1100820952080c027077a0f0420b8a8f115103f60138101049a03f4608836900822a3c1a883bd0782105c454436f9d9624c21b4c027165d04065c280271822009c34b84e706a604041aeccd106b9040601386971d160da460b803102023adc61089ce86d3009c34b84e706a60d76497835b810e23ba1a9c02702f90d464f18d9684f3106c13c4057925e125c10080570a9225da1a5ca6f069503362a180cc869702545e64345979a248a066c3cd0199057e19d815f037d0cfe4658891119221a4252803c865f1a74367432d8ba213842d385eb0b4a3a0478e431b89de38ea0f6cd4f03da0c6a195c3ff08910c9e0f68788804711b4011872485c71b1427386ad0c720b8c19f852f028a14ec4eb40b984ea3862035c06b0d320dc445b8455033e02e20d8c3f503610c964d888a50fda29bc211813f0f3e08ac2688dba856f10541af40f381e60ada05bc3a30ed602da18fc671096e19ca18dc3af10810c5e0ea8ed6815b079c4e1400f830a05fc0568031064e2be400741798a9605e218ac0671a9d018603087aa8627228c41c88ab11221ab41b68e1706ba2cfa15bc3b9077a0adc82f430b86da18144dd42f986161e5201dc8a5106e29bc380844b179a162401d40838d82020a179c027112e105c11b869705421122163c3b707790af651a831d063e0b1a0b5c41902d508b6361886b174a00c462b8f0483eb2ba428641dd8c7e315a03cc573057210441d18078813b131c08b8398810f027420b8051124e34ac4928eef0a86021a0acc4530b7a393a04ec1590416) (ReplayFast.packedGroup 6 0x159c12a874b0ec224bc2258b610b5e0d2c42d891d162a247a028c0450056241400589210e0a00e4002803f1256305402988ef123e249435c83ab0442377c3d2892f12521d843da4045924e0014288835c807f00fc493803912560014477804500562414013822100a2002c4908057125e08cc35088c50116249465284e7020e18dc24d824d0cb9015e028800511de088401f8927007224ac200802b182a009c3b0851f148a3ac410d8ca5019204fc5d0886d008e297a028c00511de00fc0158905080200e4009802712620bc435983e31bea24bc10e821b058e143a01fc045123a00e449580050786004c01589050a221adc2a3803f12620bc46438ced11962a7c0a78272808b0114028806d1165014600288ef044200e4495840b124e01442a4892f02aa24940918243052d011600280130056241449882f10d662a7c02285750439011601589050026001449886b305e22a7c01c8cdd0ef6055410e4043923e00ac482893100260bc400286b1043a2a7a01cc03900861d9c00280a68087125c497802b120a001400982f10582083c54f4039892e24bc1ad8005945a0d84493801300a60d841a98043007224bc0228005005624147a080570016049c01f8833048e20ec04a807080af00e44978361008601140028086808b00e41a98361002600ac48280450ef6015c535821f05c9015e01c804506c2021c497404586c2249c01c8361008624bc029800b1242112c119803f061e2474399892a8073010c1a98361008a01641e18038808b00ac482844306a60d8424b82e480870bcc1b0892700860114490404386a6227c009802b120a009c005805b12620bc4136821f065207bc0214045812a053c35b802b120a07bc1a9889f06c20114194892512523bbc1008073125638bc05e85b110e20ec41d988030f5a374450e831d086608fc3814045888600ac48281ef084e0d4c1b085db0ff621d402b80890142011417040579ea61c1c24b80e700ae387205ec6b705be2492044c0530056241449786f9010e002c4908eef089608cc48f8089117602544d440898112014a043c013024e00ac48286f905e2021a050c02b065202bc00982f1126224140f7844300a624842308927032230aa043c93100560ca42218f7d010d024649285b11251022e495805300e607c2044c83d0491014e0098922808b3bbc13f80048087053c49486110d51001649383c3002600fc0024039807e249a009c02b120a009c5a3870700261d2c119833b03c2076c209820b124e249437688ef099608d40f782712055004e015890501ee24c40138413008a0cec3b986e90dda087c02182350652014c04387f9119200e422e80130701021e015890503de32da021c045168e0cec02140458112021c0158905168e1be407b8931123a0114490808b0d4223bc51688d50122247c1948443040a0c02048c67f0056241423784b8808b24ac0448087082603dc4988b47005624141de8405008a247c5dc83e311de28b433282a111aa20941458928808b009c209830d0576349c1de809108fa34b4409819d008a37fa045c087123a02240158905168e1be407b8931004e022c48f80910652110c5bf8300811700ac48283c308de0eac4378a2d09722352044c08701ee24c45a3802b120a06fc48f891d124a1a7c4378a2d11aa0fc4044846f07561f92044c413005624841de8f130619021e5a3870701ee24c40438089043e042440640898112081c0448413005624145a386f901ee24c40138235065224ac045891f11aa0c0414585df12521fe4464839f0072248422e89b2811702246f38087168e1c1c07b893105a62032044c087168e1c1c07b802b1db20224477815f061102265a3870701ee082c73e4087882634aa029c77314d63acc19d8086800b125c35b802b120a009c1788005043e110c5368a2d0ae23f8a002c2f10802125c497802b120a24c413786ff03de009c291800500a609c2043c401077a3784044827080b300ac0138761048900fe01f891f052a100402c80270af6147c536820917420f4411b405981ee00ac0138abb0ece189c181832d0e86100462b81cd11520ee201fc0f70056009c01f892f00b21b947c781d680b3125c0398929092e1d8466e857b004e100455f8975029e1adc015890503de3e2443c87ff043201746478696807f247c01f808711aa014e51688ee807f01ec138402b80b2014c0f3803f005603f4013891f1252249c0438923125e088424b892b109a074443a826911961b94679893080b3014c015820b168d014e4778a2d11aa014c0158927007e247c04580f712623d0407e814f014224841d5846f00b23d8448e8543192902860298b4708261c1c07b89310056009c18680bd0d2e0a74406877303b6078a045c05301ee24c45a3874f0e9600ac01f8f4101fa009c495891f1252249c4778dc109a626bc48e88d520561a4402c4053805600fc7a080530116247c49388ef05e2002c7778a2d1066247402c88d4811700fc093802b01fa247c49388ef0116002c0988931145a24747ad88d5119220f41aa408b924623bc015892701fa24a401f891f00a6125c4978127113e08f449081b70756022c48e8c2507d2234441d8a6f106e0d2c21b85bd018e0254152408b892e24bc491802b124e03f4494803f1e82227c0138eef0aee105c498826d0c220da46f3826b1fa1)) (q (ReplayFast.packedGroup 6 0x331a0e3cf2505ce0e9c018866907b906fe0ae815e82cf071c0ea831e802300441138166837709d43d54041837201020b7c4cd02de04e40a987b0836f05a440d816c836b33bc5cd8f1902bd06be27584e9143106b620c8a84835333a43d14091812224aa0d0c55f0ac624fa0cec6c105f21d120cdc1cb10a1065626f8b5883231ab471f416b8d860ffc59783b501e5035e1fa8395039210a4258407980f2035c2f9816a831f019c3c2418d8616029201bc069006d00ee3ad83ab114a00ec2de834a830f1ab4566418583d6179208ec0770239060e107834481f71a8407d417d890a271a0bbc427093d002621380088183109c0604173884e0cda0b6c445124105a621f892082bf1104490415da022248205ac0b5124102ee05d892082ab120c490414b88fe24820a0c47d124104de199892082630cd4490412f8d421c1c0068bec824b1c1c0068b3c82471bd410b40378d0a00da08ec2c10bed02b611280ac823309d40a541138d5e186a084c6b11395041e1119002820b1acc64f400f843a003a080c069062901fe03f8cb481fb1a641b840fb8dee09f202cc35900b101160228fb281ef1ac44d640e98ebe06b2073c08104d5035e20c85788133105404c40cd8d460502041c62d010500e60bb8038808b0634022405383b2014a064c57d00b1031e36b8044817b1a74356840f165a185445288a3115a11542298a6f14a2217c2e4858501ca31a2002c00507c902be0028654815300145da40a7800a408a050c0050ea9024e0028d90811b00146e2408b800a40da044c0051f3d021e0028f9480ef00146ed4073800a3032038c00514ad01b6002877680cb00143be405f800a08e202dc0050ef10166002899a80af00142124053800a23fa028c0050d8d01160028986807300144be401d800a2692007c0051f36026a005c0050a0224b4002801d001e002c2c1864d001a27bc0298925125e40dc0db80450072249c002853f09961ab400589210e3e33d40f3843d06e23b7c13182610b96229445588a30f3e1e8c420887513a6220c6748153179613fc1b58be70c4100e60028045003a40dc01c800f13de014422e81270a4a33d41348a0703ce0b8a028c00509ce01140058053036e007481b892f001e249401c823d13de0034356892100a21a441d583b3123e35bc48e83f50aae165418388a5114622b4541826304c220dc1a589d310be33942d784ab19ea1f0c05880e301520c6421c4051800a189c01c84e70016014c0db801d206e24bc007892513de0034490805700a224742ca88a5106e0d2c21a85af063202c2028c6c104f617ec61d81bb140e00c416c853c808b0014029801d001e249401c89ef00a2011202bca1f02020c6a028c00500162484006823d125e40dc0db80510d8605f447740518a7e0b3c093830715ea2294541834b17660142029c01d124501462e582648073003c00e8039008b27a44934039801600140069037124a14fc49181b7125e08a421e802b2115007e16782dd123d0076002800f0c4e002c490876b11323cf401c800d13de007400f8a73124e24b44828925123e07bc265853f075621043fb8871114a08a4620814f059900e63b58718803b007401c8121124d00e600e876b0c4e3e3c493800b09ce063c082879515260734428863b053e140a00ec005125a007450389050c4e1dac44c891f0c4e003c3b582690e3222640058921075600144f7800d1e7a07bc49284cb10821fdc11485da805b0014496401d8c4e1dac44c800f005a122c1ce86cd097a130c022803902323a3c00e83c11d52326c0b640398c4e1dac24587410d2a1b3408b808d012629fc5f98c3f00720cc47074045805a107c03b811910c23a3c06b8e0f06620b541c2400f801e1dac27086270ba21694028800b1e3a0e745748da2801f2a3c02886270ba2011418d84e10b4a003c196873104a1011627086270ba2169400580510a1a2ba40cd85731d02159429d804500b2015c14a82cf12423c74713874b094e228c41c891d1246249c612891e808b011427085d10a1214ec31384e10ba2169414a80531d02015c18c80511e3a1d2c3b1812705d20034167800b124230dc45288a3106e20e402d82030869016e005892107220eac60e844b12d62b7c49b405989c2189c2e885a500160dec0fa4057852a138431385d10b4a015c2f58e8080af138431385d10b4a01642f58005128225c418c800b1242254c03283ab00a6261c753828f00ad016602885d10c4e1d8c78e4057800a002c490895307560194006899b18b210d2029c6c101f2159407d40518ba205ca022c5d102d5010e7e88344807f3d4c04d88a50f5a164c4bc8d3511f50036006885900163d2201cc5a7001e169200fc76b0585003600689210dee24ba006c00b015e00e405d800d2022061c277801f0b5a093c18d8deb050d007e00580af007202ec006901106a2313a006c00b015e003480b803f003e20b418b8ecc807f002c0578ef3001602bc01c80b5017613b419a8021025e0d5c61a8031030a16b418b824e8073002c1fb80ae805700147704027800a24c4493892b012a24b449786f30452044a009c05f0f09001601f8045008600ac482804512621bfc01f8bb90652004c1788039000a014c01388ef123e2b0c11088c906021fe42b38e57028a0842022c03f00720014029800b124224ac02280510102) (q (ReplayFast.packedGroup 6 0x7fc010c93100120104010802c80831c641eb806480431284004802107ce01cc019c0330779008600480210782326c0e681b68043002400a802b11de00cc023802b0036117410e89a70d9e22943f6807d02da0c644928dc312522474356802b134e1b3c4518a510e4a185c2668729114a1eb4433823d0aae2d4413b871d0082363a00dc01b02be05a4201807d03c100564988021001200ac00a802d043a021c4d386cf1146294437e80b31855005600a8055126100561eb801480ab00b40048021036a015c1b28015010e00ac10e89a70d9e228c52880550782326c0b4845d1855015602a85e90e39008600a83d7004100e60ed80bb1da90086016802107820a9c004802b043a021c4d386cf114a219c4948925123a155c5768c1a80430024010803380aa06da010c009005600844d38070804300240db80b504120f041dc805500ad005600480650e3100263b2800880271b0c1fe8487041900260098415002a00243b883a30139002600a8013058200ac019889d0346291c0e780550562087450c82b7004202240098033113a005452382b1143201540d18415004206d40048038804300840bd80c1049e0504745833902d100ce0168931002a004c6a282b700261054015834d043a00cc0da821111922a0c0278ede806700ac10e8015002610541a68efb035a0ee402a81e305621c7401981a714321b3c0b2872f0182228c0178a511e022e6c0cc8f5e802b00540098415077a01541054015805a004c00a889d00aa273c0098015198a0a9c44e841500560d34163821d15a23b7c452886700a63d4c0f74053835e21ea00ac015056e004a00dccb302d100560098415058e00ac1a6821d15a23b7c4518a511262004c20a82110772326c0b4845d05fd004e09a802d0026104401580151aba073c0c9807d0072006c1948053119201d44984053843a1fe45418e9300a600740618ae280eb0bdc7b6845d16ea321a01cc02b039e291c15381a305820d3403a86fd00720ca405188c9150624ac19e892481470bfc4dc8f808073078c5fe871c802b004c6a289310056087401c88a30146294400a80130822036419480f681b30ef400dc07d139e2e1400d80f28147294400a8013082200ac1de807d02da057c09b845d02aa00c460b8f6d1261005600984110056028c06c82b90776005403e80e70a76050c7ba88a314a2274c10082110c16094206cc21d0072228c52882111206260447589991326255c2a884cd0e02079c1f982dc807319b474980390aa21b2a051c3b9012b0ef403e8208802704d401680d9012a004c6ae83fd1a8e00ac10e8ad11d26228c528802b043a0ee415382c10e0e273c38e8dd905320b2c36288ef12621bf40828df508ba056c1ee838917e9004e04a8d4715a200ac1a680af0356228c41c89d314a2229441b87ed012a036438389cf0e3224c407b8329018a128c009892b077a12ec06e80a3123e1bf41d5859b08de042421b81d71832211422d40f79b62247a009c04700fa2e1461082890f7e1bf410e82c1069a3f0c1108db1043e061c39388f308ea075c6e1801315c5025606c80f7044a00ac6ae807d038e0ca41b2802b01b208946ae82c1034202541138930812b232454180951d25089e1fe8f8105fe05f4362845d032d071e1fe83b90576349c1288e8b040a305c0e3422580560d3405781ab11462944108893081ef036401580f71aba0ff41dc871d05060baa07bcad1043a3a4c4518a51069a08444818981128a264c4ab84cd0e02079c4ed40d981ee351c07b802b069a064c05781ab1146294438c89cf044a24c44728c2b08ba057c06c8168844b073405a8c9b1e0e057a0d5c32f0da606ac47e420186520b0452889311256364c49440f781ee00ac0c980af05820d3438c871d0bde080405a8329034223bc369869d11462944498892b1b2641ea100c15f04123c1a07bcad10056064c38c871d01ee0ca411241939aba050403e815e81ef08042fa81930b5e08f4568821d1d26228c4e98a51114a1eb41a688ef124a24c448f891d125612844948d07099a2bfc09c89c501ee08940208a1c844b24a410e8e931146274c52882c11f62364c495422191b236c4475421f933236c44a8407180e2025449186cf160e096a0dac1b50779086e2cd872508c22522104c16d19de057a0dbc71904121c72060c17b1f4e059406041b5836e06d41dc4217812a2474494892b0122249c2ff80e883e307c456886ad12da24dc4b4896f12d61a6c59982ef02ad0846494891f09ba24aa107ca691b622522106cb451caa2d6a0e2c241038a281c62b8f0d1181082e2f485a2841317a403242078996182434040f181e23882100c20100fa05b40af834f1e0d08061de83c1096a0d3c0b441f58dfa118481741f383ce097a0f8c96d12d234f44b741ef812a249404884f683c717d438e41dd8936315c12083ff18b607742ce80f283170ac40c540d9939e351c06c81e199360f020edc0b503b229fc0ae41d9826213b42d241d78c1e0aba0eac4e70c7207520ccc45d02d103de1c5860d118603da074c199149a03a20eac1370b49074e26f8aca83a304dc0a58168839b02d40b641cb87561bf41f586ad0b36161408486ab06da28fa0dcc8a314a222ac44888a50f5a219c17686ad0c021bec5bc8b0308ba03c45ba8f450d3613342d884f7078e287470b828d0372) (ReplayFast.packedGroup 6 0x2944056808e81230024497408f801a173476f88a514de27842e587a70fd2077c3d187870b6e228c4e98a5111561e4c356813f02c62eb44e281470e1626ec674847306cd022652880871b12166a043c00d107229441f783ab1b62166c08482c503822b7203fc3a30ada19ba03ec22f064600d423a843a80cb00340324039801a03144f08bf3028200e40af4075801a14fc3a68c37115621d44518a5102261ab41648033075a0ebc27f89fb001a11e40c380ed110900761d683af003901c60068263087a034c075401d80321e7c40b8781055a0072019c00d0a7e1d340194067816a2fcc01c40658996044c469405782820f7a006c009001901564b5811112d9014e15a8b62809705a40af8dff207d011647e898503ce3192020c6c502fa0ff45ba819680532024455401f817605540af400f82aa00c2004c4f1005a003c00481a50056269c007801f00122d5c49588ef0d3a020449389b5115621d40f440098012248c015801f11de16e44d3800f123a0fd419788a3107200a44938c25123e1b0c0208a8f1251010601489270056007c4778009134e248c48e869d1dc624ac1ca8aed02ad00a600f812b001d008627086370b4e02c4570819a803f002400787190bc6019200dc1eb064d003e0168925004200ac00489a70d5a006c00788ef0b72087460a89051246249c2e9853f09963b7c00f88a51156228c45686c310ce1fb426a884110ea274c42f8ec90096002c608892b008a032c48e80d70052081c07180410f5e0614674404b8042249c0158009134e003c477801b182a087429f8edf114a219c3f68ec9115621d444889050ba616e43d68837115e248c494816f0b2e3b8c4948927099614fc4958217012207bc17682bc808b16e40d183ff048201140b980f30bc2077462d8b451d0600c2022c6c3165d008601089e9001d0086015804500422492022cee3001d008647789a7043a24ac2a880208067079c047401b805a003c00d803302d6068c3618ee3038a078a019c02b0012269c00d800f1dc608745688edf115621d40198925009601cc02b82170089012e0078ee315a200ac10e8009134e3b7c4528867006622b442f88ab10ea1ab400d88ef0b722474491892b124e085c1ca84cb040e033402b802911aa032c02587871376118c08581c8809711346b6404590ae07c2020c3b309961ebc0a88ce90096370a019c925001e00ac10e89a71dc62b4447789e9004324ac76f88a510ce11ea00dc02d0036247a00ec1391785006e004802b043a003c00d89a712460b3c36788a3107216e40208701003a25e4151805511bd00760078ee300ce00740158009059e08744d386cf114a1fb4020868b0d0e008435688a3107216e41d58033079623bc00d8923032222ac43a8867047a1c1c02283490272032c08040458756014c0224067801e16e402087010d161a1c0108009059e00ac10e89a70d9e228c41c803311de006c45289e912f215444bc85b9075635ec029c41909390106492800f00820024167802b043a269c36788a5003600cc45188390d5a014c2dc83ab02362104265804500ab10641af4053801e16e41d586ad005623bc10e89a70d9e22947a9804d83ce2102020c02100120b3c015821d001e23bc4f489250b720eac2a881e704ba023a010c00f1dc624aa00dc02d0012021c0078ee315a208f401588ef0b72087438386ad134e3b7c45288a3115a219c3f6883910be00844918033124a247c48e892b0692064453e81c9019e04e400d40338012049a014c5c315e10086015821d0012269c0078ee315a23b7c456885f114620e445286ad010e23bc2dc8925123e2474491812712560eac0c88a7d0392033c1a1801b81c2247c038807b00ce1f2c087400f805a003c015821d00121ab484c40158262062a007c931005a0054015821d0012269c014801b11922a0c76f853b004200ac007402180fe28f45ba84e909d6040c7428b4d05f5006e00d802108c2005401483ff0dfa1ab4004802b14d21c9413485fd008200cc06c40419ebe0bfc51e8a01169a0942014c01b001200a4491400380060a4c3e24029801200ac10e89a7059e1b3c4518a51041e1ab437e821b03821c8c41c88a5106e08f400a82ed11de249448f83ab099e03c41a18a770052221c02685830e32019432680410c3d01367ad89290dfa0eac0e580030bd9010626581ec80370054004802b008200cc00d83ff012a291a00dc0090082006c026805280671064019404d89420024167802b043a269c36788a31072294445287ed0d5a005417685850e4a3d6c4948925099a185c48f81e71762210424089bb0f5e0ebc3dc88190f0a0b446e181391896013406881fa80a700ac47740218012248a00dc45d02be02d40db4015926200b400a80210056002410e89a703fe1bf40298c2a802b00b4015834d0012005400d845d0042087402a8075127206c44874075923a0024015821d0042005400d845d069a015419483f50aae23940c340558dce015430e4021804224c202bc40306bd01564b48557126d00860048041005a00ac10e89a70042014e4648a8319b23b7a010c055002a00847af80531139008602a802b0012008402b8922805f00bc0bb4057934e01cc10e86cf115a1ab437e88a314a21c94394858510be2294433892911de249448e86170aae32fc5a888d5021a09dc4ef40558012)))) (q (q (ReplayFast.packedGroup 6 0x2c29f88ef0b72005435682311dbe22944978045801229bc1188fd1179a048c4b6402f8006249c0048015046224c447780090f3224bc017853f1dbe2294537812f124500be006853f1dbe229453784cb10ce00e445189d314a222ac43a802e808700342e5845301f9005600480030462128c47789270a7e00540538091007a24aa01fc00d0d5a01143ac85c103ed0056001801511de249c265853f0ed60244006800b1fa216e4356892909f621b452e823b120a08b448f83ab0e2900f600684cb1dbe2294537839710ce1ab42e0812503ee2d4c3878347027203540d4811e807300342e6870f033e13e2019c3ef1c4900763f68d9f17c606a200ac00900ee24c404888ef0006005476580090462000c04d88a51d9e228c4e98a51115621d4493801d001a29bc1cb8001120a00e4017c9c500c900760068b1d14de0e5c09f802f07ce07e448f84cb00ea0074019402f90ce04fc2c38d32802b00240488003002a01dc7e88f531a690056004800d1fa2000c76786ad0462240c47c88fb1d121d344078dd3205e00fc45288a3029a05244338a6f0f5a29445c3813d17aa28545bc823f0641000e4928009002a000c03b80090016029a00ac0090006022c0018091002a23bc0468121125224144508a5909f50056004807700072494004800d000623bc2dc8231002a154419e88a514de02442e080ad0b9214644f089230f3e0cf445287ed10ce154409f8d35109e1a3c26882a7045e08ac02389bf11a9003e006800e802b156400480150122000c1188edf114a29bc49580090b7208c40058042802b000c00a804f016e336200ac0090946024400188ef0d5a08c476f88a50002048c495800b0242244a007c04d1149000e4988009001a0244001800f0c9a23bc3568231015237d476f88a51156228c4568a6f1122294442f85c9005e00f40358969121e04bc728801512720e5463f807d1c9e114c02c407d8b5e171c03f4015801200341188edf11462944356801500fa1ca4775826902ba094203fc9df01be023a03ec45d16ea3d12035c009001a23bc0078091046202a476f88a514de172443380030b820494035870f023e098c3d18787102a02541fa80e9064a075c23680bc807b0024006802f11de003c048823101523b7c4528a6f0b9222ac44888670c9a3eac01e80ff025e114c3d1881500fa25e40dc8ace80fb003476f88a314a239444528a6f025e1724456885f11561e4c43386ad027e06cc5de805993be0e541fa846d095d00be0488003001e23bc4928009094608c405485c100fd000e00788ef00b2000c004800d0d5a08c40548edf04a602b44528a6f13c2172401785c10a3201f404e402f801200341188edf115a217c4518a51114a02b435689690f0e112c23081f50696075c32784ac8007002402c800f0c9a23bc118897f019225cc19e81f504a6229445588a31f32183c4118a5110722644004800d09ce20dc4b984610c9a14443568093020e3bac0018943165a1ce430a844d01ca092c0518ce2800700244b9851105da000c4aa86c516ea28f4081802f0cc5000e0068a6908c20eac0018c9880b30024048800f0c9a016456888ef046202ac004800d001e193402c8ad1012202b447782311dbe229453785c913c2228c4e98a5104a61e7c323811901de1eaa056c00d0b8e113c07e40ab801a3b7c4528a6f0b92278412984a30d5a1704092809d089e01f6091879f001a209c76f88a510ce228c52888ab0f2620dc09f8d3503660aa4346868f09a201f43d540a38d5a11bc1f78a7d001a1ab41d583ef0b3636c41a180f11b6e063c0eb409d8aa2027202cc00905da003c477823101520164492809d801a3b7c4528a6f0b92278443385c1024a113c3d1881501290166004897f0462003c0548edf114a219c47790550fda19343568df50822027402c884f0d1e0a9c1178047077502762e181e704cd003e0078930811f075421740358d9e008e45280011209006e5bb891c801f24944958009001a00d447785110d5a08c4007805b0122028c00d808f19b23b7c03f809d01fa229445588a3115a22dc229845510ce1fb43c98a5110be09843cf813f0faa06cc69a888309a2008c1158c68811f09ec2648d3480370b3c36788a514de023c5c5891f1246114c00d40a38b5e3f4427386250b4e1694055856d1d02309c1884085810a18c2007c009094623bc1188091001e156403fc00d1dbe03f4452886714de0e5c387880b023d003e00684a30b5e3f442e685cb001e422c60a807f19b210f4038845680ff139c31285a70ada0e8c03f8673017e39ea007c62503aa07646b8831b001e06fa04ec009001a08c476f80fd114a219c53783970e1e01ac13184570f4604fc1fa88151779025609f8bbc80d70034405401b801a155c36788a514de1c3c5c580d5072e228c41c89d30fda219c356811f0f3e1e8c2338a7d003601ac27c82db04bd01ae0068139113601aa047c559001a0b3c36788a514de1c3c5c580d5072e219c09f880b19e22ef2043c91d010e247a001c003039500d601a8924811320e452886ad07de0eac04480f11b6100d649888ef011e02442ac80090462003407e84511dbe22942278a6f072e1e7c3c388a313a629444558793106e1fb409f8d3503661a3426889c503e626ec01a84731b0e40ba047c00911de08c404885590a22003476f88a313a6) (ReplayFast.packedGroup 6 0x26c04689271256321c2a28093002611746a282b302d100560168091000a24c44d388ef013602344958d31114a228c5378a5100fe0254491812f08da347400a40078d8a0ff400e8a05000d004e0f386ad1dbe01c445288a314de29444e9807f001a02a4009401d828200140208d5c802f01fc0978015811626ec66a87868027094c05689de8023053c35688a5114604cc03e89d30c1200dc10c400f87561ab4012847100d2318c1e983ef04b1002e00f81d10061001e3d0889c800b0d3400286ad0059001601680050016001c3b5862d00da137c2b286c1033a018c3a0400b800a01b403c800b011a249c48f891d0a9a0792005c005000e1dac0094005800e23bc036800b0c5a1b0404180f9028a0afc007808d000a0b3c36788a31072274c2dc81e7042a09a43a4845d17ba247a007c00b00da0654003400b800a001c477800b00da1934046801d059e1b3c00885b9005e013401f83ab09a6003a008c08d000a0b3c36788a514de16e427980170306009c2df801503ce008c1d98055022200444a6402383ce333c3c08203015500760488029000a001c477800b0b7201b404681cf125201cc36788a51156228c43a89d3124e29bc0f3800503060234013809f0b7a16fc2a680230b2e00740a98bcb0432184c0304029812201ec00388ef001616e4494892700470014046854d1976229453787ed0306009c0f381811b3e1eec6748cb91691005e167896d129e112c3ad845f07561b3c4528a8314de20dc1a5807501f6013c1a085ce8023117c01d40078582008c03680110aca137c2888007008a1934040805f002e00a40628a22805300cc49840178102005c0144033805a01dc057808d0cda22944518a6f11de024448e808709b60054044891e805300cc08a80288067159426f84151bf6045c51140298102005c20a856509be288c01481030131008e0368011008a1b141fe802309120f7c07a80298cce33e2011c56507fa1a0c0e986c515ae33e42f98c211ab900460168007011a004401a8931124e247c024891c802324c44778927008a008c1fe803500ee001c326854d0122017c40788a314a2201c2a6880f1146274c52888ab0f26005c06f891d0276053c05c8fdb1c72004402e89d511a9008e4988927006a008c022806d012200a41fe85d11daa00cc18d8d5d1dfa05fc6104029923a24a42a58029100900ce2708ed51f51008e0168007011a00d402380231206010c47c88f111e61d3401940238046262c033803c8047008c01f802f007201262a583ef128e3892011c74d0092006c011404992222424483803380662c1c0bc404791de01dc01a808d008e262c01e891b128a00042a58048808f02448458077000e01140468d5d008e305419481fd01461fac52888011eda10b416b4035808a01e403640238e9a012a003c02d00da008c0228007003e3bfc2b284df00a200c46698053006a015e05a8c1680a7025c0b440518aca137c0a5815f04ae02d42fc40358aca17cc18f81670386093a003c8ef01220144022802300ee01b4046800700a602bc01a4053810201b2003c00719f101460488045004601b426f856500a205043628077011a00d41f38057169a057a028c6c5081219dc0378056809700042c74023805a24c403b804500da01e404680230096016c4518a5100d601dc0288f5f140a11743d9815f00a606fa035c04b09c2014434b404b80f20ff46ae8141009601ac0b480a11bfe062404283dc80970ff40a0804a804701dc022806d00f20234058805b11de008c04840b180ee01140368079011a0ff46ae8141008e3054194806b014202c481688f8816302448458c1501d614ec0c440a18be6036c333406b87fa05043d9804a80cf25144ab891b0a960fbc00084d880b73b7c367854d018d0116160802d124624c4048806d008a334c050808d00d60b3c36788a5114629bc52888ef1252016c033406b80da08140224015813e1e7c2278014808b01140164067825e05640584045926202340508a9f00da241403582cf0d9e228c4918a51014204b402280a100cd01ae49180a1011a2a7c482806d00d61b3c05983f90572331446a406b808a02844518a5100ce073c04888a314a2229453780a1011a3d7c494891d00d602dc47c406b811a2294537815911462944455887509a618446f7854b0a2a23bc7c4812f09b606f44ee4067865a17f4032806b08c209a40338250816f04bc4c184db02b2016c3cf40b39dbe1b3c1fa854d127502c626d879e80db000c016405b80da1864032805b08d606ea006c00d0535009e00689e08013002401340ab801a0a12054c00d1389029e00689da814700340b0409d801a3e0a04dc009014d0256004811c81270034817408d8012088a045c00d1ca101de004807680ff00342e4407d801a210203ac00d176501b60068be480d7003450b4065801a1c9202dc00d0e4d0166004806c809f003421a404d80122642022c00900b5010e0048900807f00244c4403d8012267a01cc009128500be0048954802b00343864003924a000c4938009125e002429f80030462005402686611dbe229401788ef0b721ab40228039007a25ba01cc00d0b0623bc2dc853f1dbe229453789e10996219c01c80011146274c45588750d5a010c3d187a70fc600fc3488ce90272054c5e58215025207040ba404d801200540458009005e)) (q (ReplayFast.packedGroup 3 0x24144958a6f1146274c52886ad0b720164498800d0152005c4918007003e247c00a8d07011e002c02b8d5a801300b40488927000a24ac2a2834d013602344da88a50f5a00244778001115621d4537807f03ce01c42dc80ad0f3e1f7c00e892900060a54008401d8bfe16cc04e8597179605c2008c00911de001404d892b069a023449389b503ce16e448f83ab00210026004802c802b001404d80650b3611746a2816902be0aac2c084bc801324c40128023069a0054002809b011a249c48f8c87001200744da84111156228c48e88751072084a012c01507fa0072011c005125500761a6809111de000c00a800500b2) (q (ReplayFast.packedGroup 2 0x22440f3807100061ab400485110102247400080ad0f4600643cf8787103222240098931000e247c00d83ab014e003c00589290b660632005c00300120204046800501363b7c451883913a622ac44886ad0a22160c01085af014a0c4c5f38622800f06540044001934e000c004808d000a026c76f88a50002) (ReplayFast.packedGroup 1 0x15802d11de0244002892b0abe269c046800501363b7c452892b14de01fc45188391156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h82 h84 h89 h91 h94 h96 h105 h106 h110 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1294,(R u106 Z2252 106),Z2808⟩,⟨⟨Z552,Z3817,Z552,Z552⟩,(R (R Z1582 u91 91) u96 96),Z2411,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z729 71),Z4061,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1831,Z2570,(R u57 Z3122 57)⟩,⟨⟨Z1041,Z4152,Z1041,Z1041⟩,(R u71 Z2003 71),(R Z2699 u84 84),Z3317⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3654,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u27 (R u20 Z1377 20) 27),Z2268,Z2830⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,(R u65 Z1682 65),Z2433,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z798 1),(R (R Z4093 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1874 u5 5),Z2623,Z3220⟩,⟨(R u6 Z1076 6),Z2051,Z2742,Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1433,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2849⟩,⟨⟨(R Z628 u69 69),Z3879,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1748,(R Z2484 u110 110),(R u121 Z3036 121)⟩,⟨⟨Z863,Z4110,Z863,Z863⟩,(R u6 Z1915 6),Z2650,(R Z3258 u125 125)⟩,⟨(R u7 Z1130 7),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z2764,Z3437⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3763,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1499,Z2385,Z2892⟩,⟨⟨(R u7 Z691 7),Z4026,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1786,(R u121 Z2519 121),Z3095⟩,⟨⟨(R u20 Z954 20),Z4136,(R u20 Z954 20),(R u20 Z954 20)⟩,(R u7 Z1968 7),(R u20 Z2666 20),Z3291⟩,⟨Z1193,(R Z2220 u105 105),Z2788,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2256,Z2812⟩,⟨⟨Z556,Z3825,Z556,Z556⟩,Z1640,Z2415,(R u57 Z2924 57)⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,Z1839,(R (R Z2589 u82 82) u122 122),Z3173⟩,⟨⟨(R Z1051 u69 69),Z4156,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z2016,Z2706,Z3321⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3668,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u27 (R u20 Z1384 20) 27),Z2277,Z2835⟩,⟨⟨(R Z601 u5 5),Z3861,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1696,Z2456,(R u57 Z3001 57)⟩,⟨⟨Z814,(R (R Z4097 u32 32) u96 96),Z814,Z814⟩,Z1883,Z2629,Z3234⟩,⟨(R u70 Z1099 70),(R Z2061 u72 72),(R Z2750 u125 125),Z3380⟩⟩,⟨⟨⟨Z424,Z3737,Z424,Z424⟩,Z1453,Z2331,Z2857⟩,⟨⟨(R u6 Z638 6),Z3883,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1754,Z2488,Z3052⟩,⟨⟨(R u20 Z902 20),Z4124,(R u20 Z902 20),(R u20 Z902 20)⟩,(R u6 Z1924 6),(R u20 Z2654 20),(R Z3263 u125 125)⟩,⟨(R u71 Z1146 71),Z2188,Z2768,Z3446⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3778,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1534,Z2389,Z2900⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1797 u67 67),(R u121 Z2528 121),(R Z3099 u122 122)⟩,⟨⟨(R u20 Z977 20),Z4140,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u7 Z1976 7),Z2676,Z3296⟩,⟨(R u57 Z1223 57),Z2228,Z2793,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3620,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u27 Z1330 27),(R u106 Z2260 106),Z2817⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,(R u1 Z1650 1),Z2420,(R u57 Z2928 57)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4084,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1848,Z2594,Z3181⟩,⟨⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z2023,Z2721,Z3333⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3696,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1391,Z2283,Z2839⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R u106 Z1721 106),Z2461,(R u57 Z3011 57)⟩,⟨⟨(R (R Z840 u82 82) u89 89),(R (R Z4101 u32 32) u96 96),(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,Z1890,Z2642,Z3244⟩,⟨(R u7 Z1116 7),(R u57 Z2081 57),Z2754,Z3386⟩⟩,⟨⟨⟨(R u106 Z454 106),Z3750,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2339,Z2880⟩,⟨⟨(R u6 Z650 6),Z4016,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1769 u3 3),(R u57 Z2497 57),Z3076⟩,⟨⟨Z911,Z4128,Z911,Z911⟩,(R u70 Z1941 70),Z2658,Z3267⟩,⟨(R u71 Z1153 71),Z2195,Z2780,Z3479⟩⟩,⟨⟨⟨Z513,Z3786,Z513,Z513⟩,Z1549,Z2395,Z2907⟩,⟨⟨(R u7 Z706 7),Z4051,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1820,Z2537,(R Z3104 u122 122)⟩,⟨⟨(R Z1025 u5 5),Z4144,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u71 Z1988 71),Z2684,Z3304⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2232,Z2800,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3645,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u27 Z1346 27),(R u106 Z2264 106),Z2821⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,(R u65 Z1670 65),Z2425,(R u57 Z2947 57)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4088,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1852,Z2618,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u6 Z1067 6),Z4164,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z2034 u8 8),Z2733,Z3341⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3716,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2300,Z2844⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,(R u106 Z1733 106),Z2471,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z854,Z4106,Z854,Z854⟩,(R Z1901 u69 69),Z2646,Z3254⟩,⟨(R u7 Z1124 7),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z2759,Z3413⟩⟩,⟨⟨⟨(R u106 Z466 106),Z3758,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1487,(R Z2354 u42 42),Z2887⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1775,(R u57 Z2505 57),Z3084⟩,⟨⟨(R (R (R Z945 u67 67) u84 84) u91 91),Z4132,(R (R (R Z945 u67 67) u84 84) u91 91),(R (R (R Z945 u67 67) u84 84) u91 91)⟩,(R Z1952 u110 110),(R u20 Z2662 20),Z3275⟩,⟨Z1163,Z2214,Z2784,Z3510⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z3792,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1558 u32 32),Z2401,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z721 71),Z4057,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1826,Z2563,(R u57 Z3112 57)⟩,⟨⟨Z1034,Z4148,Z1034,Z1034⟩,(R u71 Z1997 71),(R Z2695 u84 84),(R Z3313 u96 96)⟩,⟨Z1290,Z2242,Z2804,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1295,(R u106 Z2253 106),Z2809⟩,⟨⟨Z553,Z3818,Z553,Z553⟩,(R (R Z1583 u91 91) u96 96),Z2412,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z730 71),Z4062,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1833,Z2573,(R u57 Z3123 57)⟩,⟨⟨Z1043,Z4153,Z1043,Z1043⟩,(R u71 Z2004 71),Z2700,Z3318⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u27 Z1378 27),Z2269,Z2832⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,(R u65 Z1685 65),Z2435,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z802 1),(R (R Z4094 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1875 u5 5),Z2624,Z3231⟩,⟨(R u6 Z1077 6),Z2054,Z2745,Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3724,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1434,(R (R Z2326 u110 110) u125 125),Z2850⟩,⟨⟨(R Z631 u69 69),Z3880,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1749,(R Z2485 u110 110),(R u121 Z3037 121)⟩,⟨⟨(R Z870 u2 2),Z4111,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u6 Z1918 6),(R u20 Z2651 20),(R Z3259 u125 125)⟩,⟨(R u71 Z1139 71),Z2170,Z2765,Z3441⟩⟩,⟨⟨⟨Z481,Z3774,Z481,Z481⟩,Z1500,Z2386,Z2896⟩,⟨⟨(R u7 Z694 7),Z4027,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1789,(R u121 Z2522 121),Z3096⟩,⟨⟨(R u20 Z973 20),Z4137,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u7 Z1971 7),(R u20 Z2667 20),Z3292⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2221,Z2790,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),Z2257,Z2813⟩,⟨⟨Z559,Z3826,Z559,Z559⟩,(R u1 Z1644 1),Z2416,(R u57 Z2925 57)⟩,⟨⟨Z746,Z4081,Z746,Z746⟩,Z1841,(R (R Z2591 u82 82) u122 122),Z3178⟩,⟨⟨(R Z1053 u69 69),Z4157,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z2017,Z2707,Z3327⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3684,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u27 Z1385 27),Z2278,Z2836⟩,⟨⟨(R Z602 u5 5),Z3862,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1705,Z2458,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z830 65),(R (R Z4098 u32 32) u96 96),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1884,Z2630,Z3237⟩,⟨(R (R Z1105 u82 82) u94 94),(R u57 Z2076 57),(R Z2751 u125 125),Z3382⟩⟩,⟨⟨⟨Z433,Z3743,Z433,Z433⟩,Z1454,Z2332,Z2858⟩,⟨⟨(R u6 Z642 6),Z3884,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1760,(R u57 Z2490 57),Z3073⟩,⟨⟨(R u27 (R u20 Z903 20) 27),Z4125,(R u27 (R u20 Z903 20) 27),(R u27 (R u20 Z903 20) 27)⟩,(R u6 Z1925 6),Z2655,Z3264⟩,⟨(R u71 Z1148 71),Z2191,Z2770,Z3469⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3780,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u27 Z1545 27),Z2390,Z2902⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1798 u67 67),(R u121 Z2529 121),(R Z3100 u122 122)⟩,⟨⟨Z1004,Z4141,Z1004,Z1004⟩,(R u7 Z1977 7),Z2678,Z3298⟩,⟨(R u57 Z1225 57),Z2229,Z2794,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3632,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u27 Z1339 27),(R u106 Z2261 106),Z2818⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,(R u1 Z1653 1),Z2421,(R u57 Z2929 57)⟩,⟨⟨Z769,Z4085,Z769,Z769⟩,Z1849,Z2607,Z3183⟩,⟨⟨Z1057,Z4161,Z1057,Z1057⟩,Z2025,Z2722,Z3335⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3697,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u20 Z1395 20),Z2294,Z2840⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,(R u106 Z1724 106),Z2466,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u20 Z846 20),Z4103,(R u20 Z846 20),(R u20 Z846 20)⟩,Z1892,Z2643,Z3245⟩,⟨(R u7 Z1118 7),(R u57 Z2083 57),Z2755,Z3388⟩⟩,⟨⟨⟨(R u106 Z457 106),Z3752,(R u106 Z457 106),(R u106 Z457 106)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2343,Z2881⟩,⟨⟨(R u6 Z651 6),Z4018,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1772 u3 3),(R u57 Z2499 57),Z3077⟩,⟨⟨(R u27 Z913 27),Z4129,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u70 Z1944 70),Z2659,Z3269⟩,⟨(R u71 Z1155 71),Z2196,Z2781,Z3486⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3787,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1550,Z2396,Z2908⟩,⟨⟨(R u71 Z714 71),Z4053,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1823,Z2541,(R u57 Z3106 57)⟩,⟨⟨(R Z1027 u5 5),Z4145,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u71 Z1991 71),Z2685,Z3307⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2233,Z2801,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3651,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1347 27),(R u106 Z2265 106),Z2823⟩,⟨⟨Z576,Z3839,Z576,Z576⟩,(R u65 Z1673 65),Z2427,(R u57 Z2948 57)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4089,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1863,Z2619,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z2042,Z2736,Z3351⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3718,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2302,Z2845⟩,⟨⟨Z622,Z3876,Z622,Z622⟩,(R u106 Z1736 106),Z2480,(R u121 Z3026 121)⟩,⟨⟨(R u20 Z856 20),Z4107,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1905,Z2647,Z3255⟩,⟨(R u7 Z1126 7),(R (R u106 (R Z2165 u105 105) 106) u110 110),Z2760,Z3415⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3759,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1488,(R Z2355 u42 42),Z2888⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1777,(R u57 Z2506 57),Z3086⟩,⟨⟨(R (R (R Z948 u67 67) u84 84) u91 91),Z4133,(R (R (R Z948 u67 67) u84 84) u91 91),(R (R (R Z948 u67 67) u84 84) u91 91)⟩,Z1958,(R u20 Z2663 20),Z3276⟩,⟨(R u20 Z1170 20),(R Z2217 u105 105),Z2785,Z3512⟩⟩,⟨⟨⟨Z527,Z3803,Z527,Z527⟩,Z1575,Z2406,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z723 71),Z4058,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1827,Z2564,(R u57 Z3116 57)⟩,⟨⟨Z1035,Z4149,Z1035,Z1035⟩,(R u71 Z1999 71),(R Z2696 u84 84),(R Z3314 u96 96)⟩,⟨Z1291,Z2243,Z2805,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),Z2254,Z2810⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,(R Z1584 u96 96),Z2413,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z732 71),(R (R Z4077 u32 32) u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1836,Z2579,(R u57 Z3124 57)⟩,⟨⟨Z1045,Z4154,Z1045,Z1045⟩,Z2005,Z2702,Z3319⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u27 Z1379 27),Z2274,Z2833⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,(R Z1687 u105 105),Z2437,Z2999⟩,⟨⟨(R u1 Z804 1),(R (R Z4095 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1880,Z2625,Z3232⟩,⟨(R u70 Z1086 70),(R Z2059 u72 72),(R Z2747 u125 125),Z3376⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3733,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1450,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2855⟩,⟨⟨Z633,Z3881,Z633,Z633⟩,Z1751,Z2486,(R u121 Z3039 121)⟩,⟨⟨Z898,Z4112,Z898,Z898⟩,(R u6 Z1920 6),Z2652,(R Z3260 u125 125)⟩,⟨(R u71 Z1142 71),Z2179,Z2766,Z3443⟩⟩,⟨⟨⟨(R u27 Z484 27),Z3775,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1502 u32 32),Z2387,Z2897⟩,⟨⟨(R u7 Z695 7),Z4028,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1794 u67 67),(R u121 Z2523 121),Z3097⟩,⟨⟨(R u20 Z975 20),Z4138,(R u20 Z975 20),(R u20 Z975 20)⟩,(R u7 Z1973 7),Z2674,Z3293⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R Z2222 u105 105),Z2791,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2258,Z2814⟩,⟨⟨Z560,Z3827,Z560,Z560⟩,(R u1 Z1647 1),Z2418,(R u57 Z2926 57)⟩,⟨⟨Z752,Z4082,Z752,Z752⟩,Z1842,(R (R Z2592 u82 82) u122 122),Z3179⟩,⟨⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z2019,Z2712,Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u20 Z1389 20),Z2280,Z2837⟩,⟨⟨Z609,Z3863,Z609,Z609⟩,(R (R Z1715 u2 2) u42 42),Z2459,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z834 65),(R (R Z4099 u32 32) u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1886,Z2639,Z3242⟩,⟨Z1110,(R u57 Z2078 57),(R Z2752 u125 125),Z3384⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3746,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1468,Z2333,Z2859⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1763,(R u57 Z2493 57),Z3074⟩,⟨⟨(R u20 Z905 20),Z4126,(R u20 Z905 20),(R u20 Z905 20)⟩,(R u70 Z1935 70),(R u20 Z2656 20),Z3265⟩,⟨(R u71 Z1150 71),Z2193,Z2771,Z3472⟩⟩,⟨⟨⟨Z504,Z3783,Z504,Z504⟩,(R u27 Z1546 27),Z2392,Z2903⟩,⟨⟨(R u7 Z703 7),Z4049,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1799,(R u121 Z2531 121),(R Z3101 u122 122)⟩,⟨⟨Z1019,Z4142,Z1019,Z1019⟩,(R u7 Z1978 7),Z2679,Z3301⟩,⟨(R u57 Z1226 57),Z2230,Z2796,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3635,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u27 Z1344 27),(R u106 Z2262 106),Z2819⟩,⟨⟨Z567,Z3833,Z567,Z567⟩,(R u1 Z1656 1),Z2422,(R u121 Z2936 121)⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,Z1850,Z2615,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2028,Z2725,Z3337⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3699,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1417,Z2297,Z2841⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,(R u106 Z1727 106),Z2467,(R u57 Z3013 57)⟩,⟨⟨(R u20 Z847 20),Z4104,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1895,Z2644,Z3246⟩,⟨(R u7 Z1120 7),(R Z2086 u42 42),Z2756,Z3390⟩⟩,⟨⟨⟨(R u106 Z460 106),Z3756,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z2884⟩,⟨⟨(R u6 Z653 6),(R (R Z4019 u32 32) u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1773,(R u57 Z2502 57),Z3078⟩,⟨⟨(R u27 Z916 27),Z4130,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u70 Z1947 70),(R u20 Z2660 20),Z3270⟩,⟨(R u71 Z1156 71),Z2201,Z2782,Z3488⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z3789,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u27 Z1552 27),Z2398,Z2909⟩,⟨⟨(R u71 Z717 71),Z4055,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1824,Z2560,(R u57 Z3110 57)⟩,⟨⟨(R Z1028 u5 5),Z4146,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u71 Z1993 71),Z2687,Z3311⟩,⟨Z1269,Z2240,Z2802,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3652,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1348 27),Z2266,Z2824⟩,⟨⟨Z577,Z3840,Z577,Z577⟩,(R u65 Z1676 65),Z2430,(R u57 Z2950 57)⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4090 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1866,Z2620,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2045,Z2738,Z3353⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3719,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1428,Z2317,Z2846⟩,⟨⟨Z625,Z3877,Z625,Z625⟩,(R Z1742 u66 66),(R Z2482 u110 110),(R u121 Z3027 121)⟩,⟨⟨(R u20 Z858 20),Z4108,(R u20 Z858 20),(R u20 Z858 20)⟩,(R u6 Z1912 6),Z2648,Z3256⟩,⟨(R u7 Z1127 7),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z2761,Z3417⟩⟩,⟨⟨⟨Z474,Z3760,Z474,Z474⟩,Z1490,Z2382,Z2890⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z4024,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1778,Z2511,Z3087⟩,⟨⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z4134,(R (R (R Z949 u67 67) u84 84) u91 91),(R (R (R Z949 u67 67) u84 84) u91 91)⟩,(R u7 Z1965 7),Z2664,Z3278⟩,⟨(R u20 Z1176 20),(R Z2218 u105 105),Z2786,Z3515⟩⟩,⟨⟨⟨Z529,Z3805,Z529,Z529⟩,Z1576,Z2409,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z726 71),Z4059,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1828,Z2565,(R u57 Z3117 57)⟩,⟨⟨Z1037,Z4150,Z1037,Z1037⟩,(R u71 Z2000 71),(R Z2697 u84 84),(R Z3315 u96 96)⟩,⟨Z1292,(R u106 Z2250 106),Z2806,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3596,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2255,Z2811⟩,⟨⟨Z555,Z3824,Z555,Z555⟩,(R (R Z1585 u91 91) u96 96),Z2414,(R u57 Z2923 57)⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,Z1837,(R Z2588 u122 122),Z3158⟩,⟨⟨Z1048,Z4155,Z1048,Z1048⟩,Z2011,Z2704,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u27 (R u20 Z1383 20) 27),Z2276,Z2834⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,Z1693,Z2450,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z811 1),(R (R Z4096 u32 32) u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1881,Z2627,Z3233⟩,⟨(R u70 Z1093 70),(R Z2060 u72 72),(R Z2748 u125 125),Z3378⟩⟩,⟨⟨⟨Z421,Z3735,Z421,Z421⟩,Z1451,(R (R Z2328 u105 105) u125 125),Z2856⟩,⟨⟨(R u6 Z635 6),Z3882,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1752,(R Z2487 u110 110),(R Z3050 u91 91)⟩,⟨⟨(R u27 (R u20 Z900 20) 27),Z4123,(R u27 (R u20 Z900 20) 27),(R u27 (R u20 Z900 20) 27)⟩,(R u6 Z1923 6),Z2653,(R Z3261 u125 125)⟩,⟨(R u71 Z1144 71),Z2185,Z2767,Z3445⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3776,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1505 u32 32),Z2388,Z2899⟩,⟨⟨(R u7 Z697 7),Z4029,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1795 u67 67),(R u121 Z2525 121),Z3098⟩,⟨⟨(R u20 Z976 20),Z4139,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u7 Z1974 7),Z2675,Z3295⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2223,Z2792,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3613,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u27 Z1328 27),Z2259,Z2815⟩,⟨⟨Z564,Z3828,Z564,Z564⟩,(R u1 Z1649 1),Z2419,(R u57 Z2927 57)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4083,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1847,(R (R Z2593 u82 82) u122 122),Z3180⟩,⟨⟨(R Z1055 u69 69),Z4159,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z2022,Z2713,Z3331⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u20 Z1390 20),Z2281,Z2838⟩,⟨⟨Z610,Z3864,Z610,Z610⟩,(R (R Z1718 u2 2) u42 42),Z2460,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z837 65),(R (R Z4100 u32 32) u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1889,Z2641,Z3243⟩,⟨(R u7 Z1113 7),(R u57 Z2080 57),Z2753,Z3385⟩⟩,⟨⟨⟨(R u106 Z451 106),Z3749,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2337,Z2862⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1768 u3 3),(R u57 Z2496 57),Z3075⟩,⟨⟨(R u27 (R u20 Z907 20) 27),Z4127,(R u27 (R u20 Z907 20) 27),(R u27 (R u20 Z907 20) 27)⟩,(R u70 Z1938 70),(R u20 Z2657 20),Z3266⟩,⟨(R u71 Z1152 71),Z2194,Z2776,Z3477⟩⟩,⟨⟨⟨Z507,Z3784,Z507,Z507⟩,(R u27 Z1547 27),Z2394,Z2906⟩,⟨⟨(R u7 Z704 7),(R (R Z4050 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1800,(R u121 Z2532 121),(R Z3102 u122 122)⟩,⟨⟨Z1022,Z4143,Z1022,Z1022⟩,Z1979,Z2681,Z3302⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2231,Z2797,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3641,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u27 Z1345 27),(R u106 Z2263 106),Z2820⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,(R u1 Z1659 1),Z2424,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1851,Z2616,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z2033 u8 8),Z2729,Z3339⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3701,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2299,Z2843⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u106 Z1730 106),Z2469,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u20 Z849 20),Z4105,(R u20 Z849 20),(R u20 Z849 20)⟩,(R Z1900 u69 69),Z2645,Z3247⟩,⟨(R u7 Z1122 7),(R u106 Z2158 106),Z2758,Z3412⟩⟩,⟨⟨⟨(R u106 Z463 106),Z3757,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1486,(R Z2351 u42 42),Z2886⟩,⟨⟨(R u70 Z661 70),Z4020,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1774,(R u57 Z2503 57),Z3083⟩,⟨⟨Z937,Z4131,Z937,Z937⟩,(R u70 Z1950 70),Z2661,Z3272⟩,⟨Z1158,Z2202,Z2783,Z3509⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z3791,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u27 Z1553 27),Z2399,Z2910⟩,⟨⟨(R u71 Z720 71),Z4056,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1825,Z2562,(R u57 Z3111 57)⟩,⟨⟨Z1032,Z4147,Z1032,Z1032⟩,(R u71 Z1994 71),Z2690,(R Z3312 u96 96)⟩,⟨Z1274,Z2241,Z2803,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3653,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1375,Z2267,Z2829⟩,⟨⟨Z578,Z3841,Z578,Z578⟩,(R u65 Z1679 65),Z2432,(R u57 Z2951 57)⟩,⟨⟨Z792,(R (R Z4092 u32 32) u96 96),Z792,Z792⟩,Z1869,Z2621,Z3211⟩,⟨⟨(R u6 Z1074 6),Z4167,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z2049,Z2739,Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1430,(R (R (R Z2323 u105 105) u110 110) u125 125),Z2847⟩,⟨⟨(R Z627 u69 69),Z3878,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1746,(R Z2483 u110 110),(R u121 Z3028 121)⟩,⟨⟨(R u20 Z860 20),Z4109,(R u20 Z860 20),(R u20 Z860 20)⟩,(R u6 Z1914 6),Z2649,Z3257⟩,⟨(R u7 Z1129 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2762,Z3425⟩⟩,⟨⟨⟨(R u27 Z477 27),Z3762,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1491,Z2383,Z2891⟩,⟨⟨Z686,Z4025,Z686,Z686⟩,Z1780,(R u121 Z2516 121),Z3088⟩,⟨⟨(R u20 Z952 20),Z4135,(R u20 Z952 20),(R u20 Z952 20)⟩,(R u7 Z1967 7),(R u20 Z2665 20),Z3281⟩,⟨(R (R Z1187 u8 8) u32 32),(R Z2219 u105 105),Z2787,Z3517⟩⟩,⟨⟨⟨Z551,Z3816,Z551,Z551⟩,(R (R Z1581 u91 91) u96 96),Z2410,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z727 71),Z4060,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1830,Z2567,(R u57 Z3118 57)⟩,⟨⟨Z1039,Z4151,Z1039,Z1039⟩,(R u71 Z2002 71),(R Z2698 u84 84),(R Z3316 u96 96)⟩,⟨Z1293,(R u106 Z2251 106),Z2807,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
