import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 286739) (lf 4094074909) (lf 53332690051161) (lf 3162383)) (node (lf 101715631349911) (lf 12027664488512367419458) (lf 136905372803301) (lf 3342663)) (node (lf 2885984291) (lf 132505178595529) (lf 69826438324303) (lf 3506553)) (node (lf 16040452263) (lf 52233044189267) (lf 136904768684216) (lf 131953878499386))) (node (node (lf 385055) (lf 4228341791) (lf 141302345474209) (lf 3195163)) (node (lf 837756402579759250) (lf 8560262142083443753096) (lf 13355938164155175485482) (lf 3440987)) (node (lf 11678310562) (lf 14832672917) (lf 1974385) (lf 3506559)) (node (lf 417811) (lf 53332555816989) (lf 1711436585663037500) (lf 125358687682646))) (node (node (lf 29138736029715) (lf 1441184869865881632) (lf 1876069) (lf 3309867)) (node (lf 14832345237) (lf 100344827939109294114947140) (lf 68726792429613) (lf 3424613)) (node (lf 1053944579064430763) (lf 122060220711062) (lf 132506789224625) (lf 1474612)) (node (lf 1396149972701069334) (lf 1826911) (lf 1153061708313116862) (lf 126458870415456))) (node (node (lf 5838725143) (lf 1459208065542299714) (lf 1612349146651181094) (lf 3391803)) (node (lf 12819095703) (lf 14027448523) (lf 139104127590605) (lf 3408241)) (node (lf 3288719399) (lf 123709622509769) (lf 8389566517) (lf 119858847760436)) (node (lf 1531963) (lf 123710025195735) (lf 3195139) (lf 131957099724906)))) (node (node (node (lf 1597587) (lf 68723570810925) (lf 53332555800609) (lf 3293455)) (node (lf 7969714099905612644488) (lf 963883583378350274) (lf 1117024664621465828) (lf 3457357)) (node (lf 6644129827) (lf 1008921229322191048) (lf 110620845065368920025317422) (lf 3375485)) (node (lf 7583703087) (lf 51133398278171) (lf 2072795) (lf 117661166649416))) (node (node (lf 1695919) (lf 8523341871) (lf 9445746397716005126304) (lf 3178785)) (node (lf 1946378261) (lf 58829979639883) (lf 68727060930667) (lf 3342685)) (node (lf 58827831894059) (lf 14765555860) (lf 1657386792662171696) (lf 102264782405656)) (node (lf 93091568025198314593337364) (lf 68725987057693) (lf 14020088509751603462204) (lf 136353804124246))) (node (node (lf 10537312403) (lf 5570617411) (lf 13134568224772871192612) (lf 3375413)) (node (lf 6375612447) (lf 14832771277) (lf 132507057873101) (lf 3424615)) (node (lf 3020251173) (lf 53332287348761) (lf 9445818464106941382832) (lf 1785946)) (node (lf 8120639541) (lf 53332690001999) (lf 141304358969569) (lf 138553498501216))) (node (node (lf 118208171532435) (lf 13758963909) (lf 130857454854342) (lf 3277117)) (node (lf 2214846489) (lf 13893198023) (lf 1957999) (lf 3359091)) (node (lf 4228243499) (lf 136903762043033) (lf 206716307144792) (lf 128654940913716)) (node (lf 11584825526706189451290) (lf 140202833862871) (lf 3326211) (lf 136355548954736)))) (node (node (node (lf 1638537) (lf 516155) (lf 12986944728738332016672) (lf 3277077)) (node (lf 1269787) (lf 12101460473106039095364) (lf 61030211084363) (lf 3359063)) (node (lf 55528894341157) (lf 6107619411) (lf 132507192058031) (lf 3473789)) (node (lf 16107577518) (lf 12765570287955625001034) (lf 2089147) (lf 126457259802696))) (node (node (lf 3422724115) (lf 139650796044446) (lf 7181475939) (lf 3309861)) (node (lf 6241394717) (lf 981897982156300482) (lf 59930565189677) (lf 3408225)) (node (lf 102816082665643) (lf 12617996333166656897046) (lf 141303419363565) (lf 123155503644696)) (node (lf 12349513876) (lf 16980353243) (lf 2089087) (lf 125358956118106))) (node (node (lf 12147990677) (lf 13356277955) (lf 129757943210180) (lf 3522869)) (node (lf 6375858207) (lf 15906611405) (lf 130307900350637) (lf 3391851)) (node (lf 7315267629) (lf 66526963769417) (lf 811091) (lf 1917034)) (node (lf 3825639449) (lf 69825498701855) (lf 141304224686305) (lf 131956697071716))) (node (node (lf 18143619768341) (lf 1630279) (lf 1071984270166769830) (lf 3440961)) (node (lf 6509830169) (lf 16040714439) (lf 69826572574823) (lf 3506547)) (node (lf 7449600047) (lf 16711885001) (lf 206716306915384) (lf 139650057355316)) (node (lf 4094124085) (lf 122610245099727) (lf 3547567) (lf 139654620758136)))) (node (node (node (lf 1417373) (lf 1040447) (lf 123710025179345) (lf 3375385)) (node (lf 50031738707987) (lf 128107132035269) (lf 61030076801099) (lf 3490135)) (node (lf 6912532515) (lf 6107586579) (lf 140203773452495) (lf 3383707)) (node (lf 3557187619) (lf 14967070923) (lf 1144052859522465978) (lf 138551887888456))) (node (node (lf 10134659219) (lf 4094042145) (lf 6913024067) (lf 3162411)) (node (lf 10537361557) (lf 5436448837) (lf 62129722662989) (lf 3514795)) (node (lf 129204361715875) (lf 122060287959238) (lf 132507057856721) (lf 131951596797976)) (node (lf 1396149973103820838) (lf 15101304989) (lf 1720444884026638398) (lf 136354072559706))) (node (node (lf 2080579607) (lf 1613893) (lf 129757943210180) (lf 3473719)) (node (lf 12819112095) (lf 6375989323) (lf 132507057823949) (lf 3342701)) (node (lf 15906218155) (lf 15101272279) (lf 8389599349) (lf 2080894)) (node (lf 136901614280857) (lf 69825364451359) (lf 1157564759124345056) (lf 128658296356966))) (node (node (lf 84628054252200188107210772) (lf 56630687899719) (lf 128108608659657) (lf 3178821)) (node (lf 88521290514584) (lf 62127843418185) (lf 69826572574767) (lf 3408249)) (node (lf 11745452199) (lf 136904298930329) (lf 136904835801273) (lf 123157785346106)) (node (lf 33539064504349) (lf 9371954918371161129118) (lf 3244301) (lf 33539064504349))))) (node (node (node (node (lf 548899) (lf 8389107765) (lf 53332690051153) (lf 3211535)) (node (lf 101715631349909) (lf 127008023060679) (lf 132506789388489) (lf 3457353)) (node (lf 6644080675) (lf 132505178579145) (lf 69826438324271) (lf 3539321)) (node (lf 16040583343) (lf 52233044189259) (lf 1153058409375531192) (lf 136351925076026))) (node (node (lf 148439304618014) (lf 8523341883) (lf 9445746397716005191888) (lf 3244315)) (node (lf 981871590655615122) (lf 1663051) (lf 1071986469458493610) (lf 3490139)) (node (lf 15436464295) (lf 14765719748) (lf 62129856946225) (lf 3539327)) (node (lf 3959840787) (lf 68725718605901) (lf 1711436585662906428) (lf 126458199326806))) (node (node (lf 29139004497941) (lf 4765294659) (lf 59930162520101) (lf 3178801)) (node (lf 2214846491) (lf 14027432139) (lf 110016382146554406048989228) (lf 3457381)) (node (lf 1053944579064422562) (lf 1777753) (lf 9445818464107210014928) (lf 1523770)) (node (lf 1515577) (lf 53332690034775) (lf 141304359002361) (lf 128657893703776))) (node (node (lf 10256777031044749778962) (lf 13490495683) (lf 1612345298024710182) (lf 3440955)) (node (lf 14966579351) (lf 14027448519) (lf 139104127590573) (lf 3441009)) (node (lf 4228259887) (lf 136904298930391) (lf 7852564533) (lf 123157382692916)) (node (lf 11584834534455804051498) (lf 123710025195727) (lf 3219847) (lf 136355146301546)))) (node (node (node (lf 1597603) (lf 68723570810909) (lf 12986944728738600517712) (lf 3326223)) (node (lf 7969822186296669536392) (lf 1035941177416278210) (lf 1080992019110461640) (lf 3178833)) (node (lf 11476983971) (lf 1080978823360118984) (lf 132507192090855) (lf 3391869)) (node (lf 7583703085) (lf 51133398212635) (lf 2072763) (lf 119860189937736))) (node (node (lf 13825851550) (lf 8523341855) (lf 9445746397715736690848) (lf 3293473)) (node (lf 6241361947) (lf 58829979607107) (lf 62129722712141) (lf 3318163)) (node (lf 58827831861283) (lf 120960776175764) (lf 13577312605488510795824) (lf 109961363914776)) (node (lf 93091568007182266614972436) (lf 12839366271999406604316) (lf 17249050861) (lf 138552827412566))) (node (node (lf 12147925139) (lf 6644359235) (lf 13134604253569890156580) (lf 3391797)) (node (lf 2080595991) (lf 15906513101) (lf 132507057873069) (lf 3457383)) (node (lf 7315234859) (lf 66526426882121) (lf 958563) (lf 1835104)) (node (lf 466969) (lf 69825498701911) (lf 141304358904033) (lf 139653010145376))) (node (node (lf 86871620378770) (lf 15369576645) (lf 130857454854310) (lf 3350935)) (node (lf 6509830175) (lf 14966972619) (lf 62129856929895) (lf 3391859)) (node (lf 7449468971) (lf 15101272265) (lf 206716307144760) (lf 131953475846196)) (node (lf 11584834533905444192282) (lf 123710025162911) (lf 3350935) (lf 138554572243056)))) (node (node (node (lf 368669) (lf 4228341791) (lf 12986944727638820388896) (lf 3293461)) (node (lf 50029859676187) (lf 128106595147973) (lf 61030211084331) (lf 3408215)) (node (lf 1315079681447600162) (lf 5839151171) (lf 140203907735759) (lf 3506557)) (node (lf 16107577516) (lf 12765570287955625000986) (lf 1925339) (lf 128656283091016))) (node (node (lf 5570207763) (lf 139650795946142) (lf 6778806339) (lf 3162407)) (node (lf 6241361941) (lf 1053955576194228418) (lf 68726792478797) (lf 3440993)) (node (lf 102815948431523) (lf 12617969311018801217558) (lf 132507192074449) (lf 125354526933016)) (node (lf 12349513876) (lf 14832853149) (lf 210015244632158) (lf 126458467762266))) (node (node (lf 810733705035423890) (lf 13624713411) (lf 15839592677) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 1695823) (lf 139104127639757) (lf 3457387)) (node (lf 4094009381) (lf 53332287234073) (lf 811059) (lf 1966192)) (node (lf 8120639541) (lf 52232909938767) (lf 141303956250849) (lf 136354743648356))) (node (node (lf 31337759301653) (lf 56629748359235) (lf 130857387475110) (lf 3522881)) (node (lf 10625756950164884652056) (lf 16040845519) (lf 62129856897103) (lf 3539315)) (node (lf 11879702695) (lf 14564270233) (lf 141303956185305) (lf 109963645616186)) (node (lf 4094124077) (lf 122610245099679) (lf 3383707) (lf 139654889193596)))) (node (node (node (lf 1679517) (lf 8523341871) (lf 141302345490649) (lf 3424537)) (node (lf 10404224882845128286226) (lf 128107668906181) (lf 61030076604459) (lf 3539287)) (node (lf 6912598055) (lf 12470404365078690807826) (lf 140203773452463) (lf 3408255)) (node (lf 3557187603) (lf 999920078253801626) (lf 2072701) (lf 139651399532616))) (node (node (lf 10403094675) (lf 1441185969646010416) (lf 6913024035) (lf 3195179)) (node (lf 14832345243) (lf 6241787981) (lf 68727060930637) (lf 3539297)) (node (lf 129205167022243) (lf 122060287959190) (lf 141303419347153) (lf 136349643374616)) (node (lf 1396149973103820822) (lf 16980353229) (lf 17249067247) (lf 138553095848026))) (node (node (lf 47830836387863) (lf 42336097181763) (lf 1892455) (lf 3506487)) (node (lf 14966595743) (lf 7449731147) (lf 132507057823917) (lf 3285391)) (node (lf 15906250925) (lf 14564384969) (lf 8121131109) (lf 102266661453876)) (node (lf 12416614552) (lf 69825364418639) (lf 1157564758855909600) (lf 131956831289446))) (node (node (lf 88520954929301) (lf 47834057990211) (lf 136905372803303) (lf 3342661)) (node (lf 123156108132508) (lf 62128917192781) (lf 69826438324327) (lf 3424633)) (node (lf 12819226795) (lf 136903761928345) (lf 140754200363224) (lf 125356808634426)) (node (lf 68723570860085) (lf 9371954918370892693662) (lf 3260685) (lf 68723570860085))))) (node (node (node (node (lf 141841429446674) (lf 8389107757) (lf 53332690051105) (lf 3244303)) (node (lf 101715094446217) (lf 127008023044291) (lf 136904835899593) (lf 3162443)) (node (lf 2886000675) (lf 132506252353741) (lf 69826438291535) (lf 3187075)) (node (lf 8781505959783715651750) (lf 52233044189211) (lf 2089213) (lf 138550948364346))) (node (node (lf 1433759) (lf 69823216705583) (lf 8302034753247350751392) (lf 3277083)) (node (lf 1286173) (lf 50033081294923) (lf 1941613) (lf 3195229)) (node (lf 1400875) (lf 14765719700) (lf 62129722499121) (lf 1245208)) (node (lf 1482805) (lf 68725718605853) (lf 1711436585126035516) (lf 128657222615126))) (node (node (lf 1243008891927830546) (lf 5033730115) (lf 13134604257418382426180) (lf 3211569)) (node (lf 2214846487) (lf 13758980293) (lf 132507057873125) (lf 3359079)) (node (lf 1417261) (lf 53332287348809) (lf 9445818464107210014896) (lf 1638472)) (node (lf 466997) (lf 69825498701915) (lf 141304359002353) (lf 131956428636256))) (node (node (lf 118207768879251) (lf 13758931139) (lf 131407277777063) (lf 3506491)) (node (lf 14966841503) (lf 14966989007) (lf 9298240007368016167116) (lf 3457393)) (node (lf 7449485359) (lf 123709622509721) (lf 2039929) (lf 125356405981236)) (node (lf 11584834534455804051482) (lf 123710025195679) (lf 3227907) (lf 138554169589866)))) (node (node (node (lf 13020446866) (lf 95509714816837451367415836) (lf 12986944728738600517664) (lf 3178773)) (node (lf 7969822190145161576584) (lf 1646665) (lf 1117024664621449416) (lf 3211601)) (node (lf 11409866915) (lf 1080987069898670284) (lf 140203907735783) (lf 3416479)) (node (lf 1369155862660497452) (lf 52232909905947) (lf 2089195) (lf 123158724870216))) (node (node (lf 1543675923) (lf 105015844126878) (lf 9445746396616225063072) (lf 3178789)) (node (lf 2214830101) (lf 12175256455500821782594) (lf 62129722712109) (lf 3342687)) (node (lf 10994520702001000833058) (lf 1761367) (lf 1657386792661942320) (lf 117657945423896)) (node (lf 93091568025196665124454420) (lf 12839492374438441746460) (lf 17249050845) (lf 139652339056726))) (node (node (lf 10537345173) (lf 6644392003) (lf 13134604257418382180388) (lf 3424565)) (node (lf 4228112411) (lf 14832738501) (lf 139104127639781) (lf 3506535)) (node (lf 3288703013) (lf 48934106505241) (lf 958547) (lf 1867876)) (node (lf 991289) (lf 53332690001951) (lf 141304224751857) (lf 126459138850916))) (node (node (lf 117658348609682) (lf 15369609413) (lf 1071984270166769830) (lf 3375425)) (node (lf 2214830105) (lf 16040714443) (lf 69826572574827) (lf 3424627)) (node (lf 4228243495) (lf 16711950553) (lf 1693419988130136120) (lf 136351522422836)) (node (lf 12819325099) (lf 140202833862863) (lf 3449251) (lf 139654083887216)))) (node (node (node (lf 630829) (lf 8523341883) (lf 123710025212121) (lf 3162391)) (node (lf 50031738724379) (lf 119311039013063) (lf 59930565173291) (lf 3424599)) (node (lf 1315106069726666786) (lf 5839151123) (lf 140203907735727) (lf 3539325)) (node (lf 434227) (lf 12765570287405265141786) (lf 1925307) (lf 131954818023496))) (node (node (lf 1812127763) (lf 4228358193) (lf 6778806307) (lf 3211559)) (node (lf 6241624093) (lf 5436448843) (lf 68726792478765) (lf 3473761)) (node (lf 129204227498147) (lf 12617996333166656798742) (lf 141303419363537) (lf 126454038577176)) (node (lf 1482900) (lf 15101305037) (lf 210015244632126) (lf 128657491050586))) (node (node (lf 1237015) (lf 13624729795) (lf 15571132612) (lf 3408183)) (node (lf 10805829787) (lf 5436465223) (lf 139104127639725) (lf 3195245)) (node (lf 7315234853) (lf 66526963769369) (lf 679987) (lf 2031736)) (node (lf 66524279119897) (lf 69825364451415) (lf 1157564759124410608) (lf 138553766936676))) (node (node (lf 48930482233365) (lf 47834058006599) (lf 132506789404901) (lf 3547567)) (node (lf 123705863954585) (lf 1712209) (lf 62129856897071) (lf 3252619)) (node (lf 12819243183) (lf 16711884953) (lf 141303956185273) (lf 117660227125306)) (node (lf 4094124061) (lf 140202699579599) (lf 3178765) (lf 4094124061)))) (node (node (node (lf 1679533) (lf 8523341855) (lf 141302345490641) (lf 3522841)) (node (lf 10404368998033204142098) (lf 8560262138234951729288) (lf 13355938164705535475786) (lf 3359067)) (node (lf 1324114368627269666) (lf 14832836805) (lf 8855513644349823500462) (lf 3441023)) (node (lf 483379) (lf 1810525) (lf 68726792364093) (lf 119861129461846))) (node (node (lf 10403111059) (lf 1441185969646010400) (lf 7181459523) (lf 3244331)) (node (lf 10805813397) (lf 6241755205) (lf 68727060930605) (lf 3375461)) (node (lf 837765199746654370) (lf 118761685827734) (lf 141303419314385) (lf 138548666662936)) (node (lf 1396146674166186006) (lf 16980353181) (lf 17249067231) (lf 139652607492186))) (node (node (lf 5838675991) (lf 55530236715075) (lf 61029808365607) (lf 3522871)) (node (lf 10671579287) (lf 6375989319) (lf 139104396091597) (lf 3309935)) (node (lf 129754184655018) (lf 16711885015) (lf 8121131061) (lf 109963242962996)) (node (lf 16644513972) (lf 69825364418591) (lf 3162371) (lf 136354877866086))) (node (node (lf 84122774184073) (lf 56630687883331) (lf 132506789404873) (lf 3162439)) (node (lf 1335331) (lf 62128917192777) (lf 61030076833871) (lf 3449251)) (node (lf 16040452267) (lf 9150593986187843141784) (lf 140754200363192) (lf 126456320278586)) (node (lf 68723570860077) (lf 9371950412022486253726) (lf 3293453) (lf 68723570860077))))) (node (node (node (node (lf 1335443) (lf 8389107741) (lf 53332690018337) (lf 3260687)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 136905372803273) (lf 3195211)) (node (lf 3422871587) (lf 132506252353737) (lf 69826438291503) (lf 3219847)) (node (lf 1450033) (lf 51133398278219) (lf 2072811) (lf 139650460008506))) (node (node (lf 1695903) (lf 69823216705567) (lf 9445746397716005191840) (lf 3490079)) (node (lf 2214830107) (lf 58829979623499) (lf 62129722712165) (lf 3277149)) (node (lf 58827831877675) (lf 14497120404) (lf 1657386792662171728) (lf 98966247473176)) (node (lf 93091568025198314593337380) (lf 68725987057741) (lf 14020088509751603462204) (lf 131955757547606))) (node (node (lf 10268876947) (lf 5033746499) (lf 13134604257418382426148) (lf 3309873)) (node (lf 4228128799) (lf 14027432133) (lf 139104396091627) (lf 3408231)) (node (lf 3288703019) (lf 66526963769431) (lf 8892402629997261095088) (lf 1753174)) (node (lf 3825639449) (lf 53332690034719) (lf 141304358969585) (lf 136354475212896))) (node (node (lf 118208171548823) (lf 15369543875) (lf 128108608413863) (lf 3522875)) (node (lf 1318945) (lf 16040730831) (lf 9298240007368016167084) (lf 3482023)) (node (lf 3154468903) (lf 136903762043081) (lf 66528305946681) (lf 126455917625396)) (node (lf 11584834534455803985946) (lf 123710025162959) (lf 3260675) (lf 139653681234026)))) (node (node (node (lf 1245321) (lf 1564735) (lf 12986944728738600452128) (lf 3227925)) (node (lf 7969822190145161560200) (lf 44535120453701) (lf 1925227) (lf 3162451)) (node (lf 55528894275619) (lf 1080987069898653896) (lf 132507192058063) (lf 3441021)) (node (lf 11879694508) (lf 52232909840411) (lf 2089179) (lf 125357748158536))) (node (node (lf 1812111379) (lf 139650796044462) (lf 6913040483) (lf 3227941)) (node (lf 4093911069) (lf 12175328513094859710530) (lf 68726792478821) (lf 3375457)) (node (lf 10994736874783114616866) (lf 12617996333166656897094) (lf 1657386792527724592) (lf 119856968712216)) (node (lf 1507509) (lf 15101305051) (lf 140754468831452) (lf 123159932829786))) (node (node (lf 12147957909) (lf 97322144410151951708749891) (lf 130307766132933) (lf 3473717)) (node (lf 6375596059) (lf 15906480325) (lf 130307900350669) (lf 3539303)) (node (lf 4094042157) (lf 66526426882073) (lf 958515) (lf 1884262)) (node (lf 8120639513) (lf 69825498701903) (lf 141304224751841) (lf 128658162139236))) (node (node (lf 1253401) (lf 1026932878649893058) (lf 127558852591782) (lf 3408193)) (node (lf 6509830173) (lf 14966972615) (lf 62129856929871) (lf 3473779)) (node (lf 7449468967) (lf 15101272217) (lf 1693419988130136120) (lf 138550545711156)) (node (lf 104466155389082) (lf 140202833862815) (lf 3482023) (lf 138555109113976)))) (node (node (node (lf 147339658756124) (lf 516127) (lf 141302345490653) (lf 3227927)) (node (lf 50031738740763) (lf 128107132035271) (lf 59930564976683) (lf 3473751)) (node (lf 1368103) (lf 6107586627) (lf 131407411994799) (lf 3359103)) (node (lf 3959857203) (lf 14967087323) (lf 1794235) (lf 136352864600136))) (node (node (lf 5570256915) (lf 4094107681) (lf 7181492323) (lf 3309863)) (node (lf 10805813403) (lf 5167996997) (lf 68727060930661) (lf 3490145)) (node (lf 102816082649251) (lf 122609976533143) (lf 141303419347177) (lf 128653061865496)) (node (lf 11437260579666500304918) (lf 16980386013) (lf 210015244501054) (lf 131956025983066))) (node (node (lf 1677910035) (lf 111063963566275) (lf 15839568068) (lf 3424567)) (node (lf 10805829783) (lf 5302214727) (lf 139104396091621) (lf 3309933)) (node (lf 7315365933) (lf 66526426767385) (lf 1666395640378834994) (lf 2064508)) (node (lf 8120639513) (lf 69825364451407) (lf 1157564759124410592) (lf 139653278580836))) (node (node (lf 48932092846101) (lf 56630151028807) (lf 136904835916005) (lf 3457347)) (node (lf 123705863938201) (lf 53331750412361) (lf 69826572574799) (lf 3375481)) (node (lf 16040468655) (lf 136904298930377) (lf 141303956054201) (lf 119859250413626)) (node (lf 8389107771) (lf 140202699579551) (lf 3195149) (lf 8389107771)))) (node (node (node (lf 13691617436) (lf 4228341807) (lf 141302345474257) (lf 3162395)) (node (lf 120407194837147) (lf 8560262142083443769480) (lf 13355938164705535475754) (lf 3391835)) (node (lf 127005338427555) (lf 14564237461) (lf 9372026984762365821102) (lf 3473791)) (node (lf 417827) (lf 68725987057755) (lf 1711436585663037532) (lf 123159664394326))) (node (node (lf 1220629) (lf 1441185969377509408) (lf 7181459491) (lf 3260715)) (node (lf 14832378013) (lf 7315628109) (lf 68726792429645) (lf 3391845)) (node (lf 1053937981860438178) (lf 999917878962077846) (lf 141303419314353) (lf 139648178307096)) (node (lf 1396149973103722518) (lf 9298167940976811278492) (lf 17114718431) (lf 125359358771296))) (node (node (lf 5838659603) (lf 55530505183301) (lf 1612349146651181126) (lf 3359035)) (node (lf 14966579355) (lf 7449862223) (lf 139104396091565) (lf 3375473)) (node (lf 3288719403) (lf 14564384921) (lf 8389566565) (lf 117659824472116)) (node (lf 16644513944) (lf 105784551419033653416149022) (lf 3187075) (lf 138553901154406))) (node (node (lf 101715094462613) (lf 56630687948871) (lf 136904835915977) (lf 3211591)) (node (lf 2617548835) (lf 12396644407632502292552) (lf 61030076833839) (lf 3473785)) (node (lf 12819226791) (lf 1794139) (lf 140754200232120) (lf 128655343566906)) (node (lf 4094074925) (lf 1843297) (lf 3326221) (lf 4094074925))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132e26484cb003d18063008022930f0ea4105c20b0b4526162d0859f041608241d38016930705c40b781b8930308ac1e885b68087010c10581a892ff02cc0d445fd802e1aac2fe497d86220cba4bdc4a90b41245e17e891711b525e643186928bc31784002497782c605840dc49758aaa23a24b9c39f0b3d1c2e386870b0b4125c608c843b08c124fe27d85b292270f1449f46c592261b1244ac8630dc1139e26d889489cb139400e84e68cfb1c1433e496f885e13c4230496d833a088c0f249298a9e153402e892912d508c607080e5105108be1188025045d02be38786b30752168c057840c87bb0f742db496b80ba0d3419946cb8d9616d24b4c71d0b69259e03c80f10e9520561de881492cb0bf427584a90a4d258e2c785970f0d25863de85910eed257e0fb877e92bb0b2c184495b842206e2375c6eb0aad207621b881c90f70d9c43d495986ba0c924abc42f08621f62300c7050c01255612982b29063117c418844491db155c476832e92a7065c0d34951832a205a4a7c5c70af52536257859e8d831bf4360461b8dfa186a365c6cb0e3d252e0ed85809293065449a81c51289251e1ad8804928b1c3c4a1c6570375250602581b08cbb19d432e493f8ad224f642485b292770d4c20648f9868a23e249cc70d0e1624d249bc3570ae124d610185610b4524ce4758570926313b448b88e68dcb1b9c372492f88ee114a496c48309bd227e2788279113e16ca495c05d039623a410c892991de06ea302c6050045249e13c8332924b11d422846fb8e3a1bf437d85708d2f09e419786970d971b9c365845e910b2214206483583aa20d22f6c5ed0ae11ade35c86b6924712a42cf488f911e069a490c0f111d2247e48d840c923b07ec2d1491b8d221aba38bc1cd0ad517ce2f98717114124661cb83f8922f149c48ac71712271c6436f4911914e168a487c59f121b229c2d945df8bbe15aa485c40d0b46242643186b0920f13ac21b845e920b0bf41a8840a920706540d341df83be06ca480c1dd009e077a47fc369115523f6141847f06ce0a7a47dc0f1081923e617e840a91ef086445088f5837223ce38e86578dfa195a478c71d0d931bf436448ef8d321ae432d48ed8d261c3437545ed8bda1bea475c6910ded23a602e833091cf13b42d948e58df215a2471c431088d238610a885a8ce71c8c11e85f18be219ca46fc4fb08bd237627688db879616ca46cc19d03751ff63fe86c091af0bf4293452f85fa14ba46ac4fb08c1234e12f844491a30c4c2ee48cf842206ea329c4af0b41186632987190c3123362ad8431094e11122f0c7070bc1204e4098022919709c419944d584f20bf429386df0e321352464c1950375231e27d88ae918b07c411e47ff83a6065c0f8880c8beb17d400b45df8ffe1bea2eec5df0bb91b7613c832e8a13008c28486090d561b72461c12702560e4c1c8809501320aac15388108d0b1c1434248c185960b1c22848bf8a22047c235450f850e143a45ec00b050a22ee234846f0a22048245cc5110a9122de2868468916b15740e9856c8d071b9c341450f8a1e11a2459c11708e522c602781b4865709ac19548af843216d2456c3750afd22ae0ec857e9153167c453c8470e1122962f987171111228e1e588a1843216da44fc83b065d1a5637e86948d231c64348483190621af244ec4370d5b09e422f460b8d5a17ae01185eb0c15226e0fd81e491330bf4208489784a20a2a282c5050b65225626c801e91271c5c2f986f70ad5224642386bc911f22342d144df84d6114226ec4dd09bd22363fe864c911713c4226c42f08bd1126224854b089922261e585b6910f0a0c2344885908e1aba441c17f005517b62f686b2910311ec2bd464b8e1a192a43fc3e1067521f642385b48d7f1c3435f44df89be007a43dc4870af521e6135845490ef194c38c866c90eb17b437d461f8e0a187a439c6fb0dfa19c2438c0e5046521be2db82df0b6921b62ac856c90d7008c04e86030c431c1c310486983ee168a433c4e3003d21962d186f910c71c34385486186ba160242fc35d0afd21761b3857a90b70f142db485987820cea42bc3e906750d061f9834090ab13a4235485387d20d6419d485183e2078a328c5f10ca1213e138833c909b09ac1db8322909716d4424c6f7108f1c6438b484590621bda421c6fb0dfa1b8a420c39f0b45197e2f9865e907f11dc2bd483d86e215ea41dc6950dfa1c7241cc28306b60cf240fc81f0c9520de2e9857a906b15742b7463f8db618fa419c19703f6069a418c7190d8920be2178446905b013c0ec81b0905717241bc857e90530d7419d4071832a1c5c38e85f30bda19243368657035208f403881ba825b057c096482788aa114c16784db003d060e1788182904b10c4253849e904710c4257849c8307060c01548078ac2201a410c6bf103f1c3437c481d8372118440dc65910331b9c36548038232046c361c803000917be2f786c2902f01740dd48158776007a409c6030bc7005c2f185f68bbb17740024811800a005c2ee87050be9203e38c865289ab1b1422f44d389aa134c00f480d8aba069a405c2230b69202625b880784061682402c2830671200e01185e10e0e180a400c60300451ffe2cf87fd8bda1c3a3fdc55b0ad51fe602783268fef1fdc3cf83510f111fde1a3834b0f191fd63d083470f7d) (ReplayFast.packedGroup 6 0x27c60f880eb047927be02e872493db06a405481e48973134422b42fb89720bec293407d80fa16243ab40a78e4617c438d86610e3a180c0cb821503e2029a4f5c16b10d527a6285846893cf13b440549e58cce1c8a498c4f1101501f603e874a8c7f0f0402a882880fb01f43a045838632179203ec931032e1d6403e85830e9a1d241e2821503e216dc38e871b0e46180c32b88750cc217c40f281e3131a025404c872506be18fc4bbc7170ea918fe0f881970afe070c11d8953035205344bb810f008a04bc31f861092631d6403e85830e9a1d241e289e50eaa0d742bf89e70e9e270444087450ea6129c17e893093cf070c1ae8431032e13ec2d9871d0cae1b2422f8271067a01544eb49e5878a07342b588490e09278e1ae857a80fb1d2c03e875913c30f143a449df88ea114a46ac47511a9273621e893d862e1a6203ec07d0eb1138e271845692270d7c191407d80fa1d2a124c93d0ad501f612485830eae277c3b687610b0e1da403e876709f616cc38e88750e2d01f648987050e3a21d44e6834306a20d543ae872704d620e4141832700fa0a72489c91308f20d443ae49df842a16dc38e88750eaa274e0e9856a91ab135c22942498b061d5c1ae857b08ee120412483c1067209c43ac89d3078a1f143e0858709e223543e149d38f6e1ecc27885870f6a235621b845f05a7206438f880a84931d043ac819706ba15fc0e1857b0e0a1c7438d87230c061b2433085f10b0e277c3a884fb13a610dc46a845f04e20ce419e80e307f20b4c10a81f10352254c0f181e5047603fc0af823d0066092406186c293bf11dc3a746858d0a17d24eec44f0b5d276e33186a11186078a4e1c91b11f11b5641d85b28b07270c36a87590e82160c3a549d989ae275624084528b0727543a38343068a0d242c1878b090a15ea2c1c197062208540f888890e3a1c6c39186030c1219842f881e303ca042404a809913b2276c2c181c3047606a40af8147008a184431f8437025d276e242874493b315ec23b84850f2127564d9874713aa1d22053c1a903ca263411e80a7005e030c04e80450c1e188a4ebc223037527560cb8311042a07c4444871d0e361c8c30186950c1219842f8832f03c607944c6824b0212025404c85dd0c1a01140e281a893a710dc27d869913a31c6c2d948b585e20a22452c47708d11b5645a87710ec61db436a875f039a0854452856c9227244c27684fb0ed611d43b348b58eb21d1c4d9874b0eaa1c1438e88751169095e1338256939b07342b649c38e9a270c4e68746939f089c1128812939b1d2c3ac8755039a15ac10a88a5914a1bda4e1c9b30e8e270c3a445e7808a179c30849cb88f615f24e4c9cb0e09270e3a5831113861dc43b789c9044622244e5c71d033a18224e4c431138f161c3b449c5813220424e1c311032e1d644e186990e361c124e1c197086610d410a81f111121c7438d87230c0619842f881e5131a025404c87250bba0dd4306857f008a070c0d449c188fe15ea4dfc7bf0f420f0c3d849b5936a026a4dec2db1001185e30b860493771a6438d49b9885e1a624dbc76107861d7a4dac621100126ce4d989b50f5e0f543cf49b5878a0f2c3ce49b38f961eb41e187bc936306740dc49af864e094419e49ad8f8e0e7c3dc49ab85ca0bbc14f49a9842207dc11d49a78e960d1c3a349a580ba0cd24d1c1cf0e4926863a583510e89267e0be81810219267608f847293370bbc175825693331ce439a89650e55235621b88d4932f1f0c1cf87b4932326444cac7e7095e1f5a4c9c4eb093926463f387070fad1c664ab870d895e1112383c43108891bce37987e1095e1f42382c2230b6d1b9e37386fd8dfa0d441ab87308dfb1e341aa872a8dcf1f1c39d83530f2d1b6e37386da8deb072c39246f3895212dc3e746f186921032377c7bf06aa1cca376c7bf073e1ec2375c05d0e5d1b9e373879f069e1cc2374c32701820c8a373c34706aa1cb236dc7c70f520d2439d46d58ec61d7c1a3876c8d730dc4355c47f0b011a961b886a3890a1602335c5590ad5005e3358016800b19ac00240238d56008a315c6ab0c55184e35586128bf71b6c2fd45e98db617a22f3c6db0bcd179637a85e48c5f1bd431746178dea185a307c6f50c1d1a7e38386d48d3b1c1c35246878e0e1a1a31dc7070c750c6e382831a8c731c1431c46338e0a18ca30ac7050c29182637e86088d331c34375468f8e1a1a7a330c70d0cc1181e38c86068ceb1c6434e46678cea199a30ec6750c39034e35c80d28d131ae435146778d721a62160c6e70581093e373824e8aaf1bcc2ab46278de2155a304c6ed0aad181e37485568bff1bbc2ab431b8d1e0c6a160c6890581093e33b824e81a7189c06940238c12008a2fdc6070045005e2ff80168bf317e400b45e98bf6005a002c5e90009179e2f380048bcb17940024071838e01c2418c42f106120262af88088087158402149878ac2261a329c55f0ca52586275889c923b158448e48b5868e22d24aac1cd10d920ce2b08832825b051c09648cb858a25522aac96312c111c60df81bb022e15544658470931f0d3c474498d81e2074411e498b851e149a369c6e70da526264c4856c930b21d42b646d1822e09c4237464d834e180e37e864c8bef1c343684501930e140401186030e0e17dc4c284b50966005a4c4c70b0df1)) (q (ReplayFast.packedGroup 6 0x290c22242358abe082426085a081a312dc2af842f09e225bc2da80d108be1b1c36488630dc6168411a852881a313c44b785b50d8a16cc21784b70abe034437186e10d82218c41784450b3e168415e80b502a60be2068c4f112de16cc16e828f0b6a1b14068842f096e157c29386010bd61a2c34082b9088a17bc388859f0576100c17f42b985ba090c15c828107960bfa4b7c42f096e157c38e871b0d821b24431882f088a25bc2cf85a102a603fc15e80b50bfa18c44038112851f13c421784b70abe0a3c2d9871d0e3e1b04372898b0889295e1ae8338851f0a3c278842f096e157c37186e10dbe1b044318847105e11142cf85a10b6a054c12f80b50d8a0be62f18a56851f13c421784b70abe149c29482f9051e111435e85ef108e1c442da859f0b421b1452b80b5029e178a362c4f1096e05b40b1896f0d8a14a252dc0dd00d5295e16e80d1100129560dd816d0379293e1eb85049427142c2354925867a0bbc44b486786ae0d343d4481f84b20c8a406c26d124917ee1ea87a080eb00e40294073946a01d43a9822300e50cd612581e28213207c0d4407383f6065c1ff880d0eaa01cc52b871b10ce16d443784ed0ea2042438787090c06197c0f181e5019e17ec01186110c82092c41981ad005e02a40e88044849704040a4812e8213295403bc5930e9101ce0fd81970b6e1c7438d86030d2a218c330891d0b4207f40f181e5073a02ac25d84b7052217a42fe85f90712026430886310c12042408a85e5106606b4125803f149e25640398077066a1d1a406c3ff101a16dc52b86f9142520360fd81970e3a1c6c30188630cc224742d081fd03c6079425d84b7015617a42fe82910c2218c41c486090212045440681ad03aa293a52cc103022921f643e870894af07ec0cb88630cc224742d081fd14aa079425d80ab0521124e331871d0925187630e869a94ab0f641eb81fb032e24740fe838507460e940f285e30cce200439188668927078c24985b494a71c2433a839094a3199c38a4a4f813202540224075946a01d43ab8a4f06da0f042c4874907aa29443a34a4f86da07140f88215032e16dc38e8603149d29462e783b7147e20a4528807b084d29462e783b7147e20a42138039017a014a527c1a9149b00fc51f4a4b85262926128826e8c170ebc19243df8c160f7a523c427085a0b941854075946a0ffc3ab87550ea6073410a80750b6a13b4315c5870ea101d60f881970e3a1c6c391860310ea19842f887ff03521fec2b681e303ca08f408081490152030c03a811501e618ac3184a45919a22444734a438bde17fa433c22509f216d2270c4e110cd290605e842c947f0edc1924a3d886e1a62402c26b08f211521b0c361100928d651a8740947711ec2c041fd83fa28e625e85a0946f05542d042c584a60b141374a3580421d62519c4810bb12426484841294630e741924879890a21e24f5c5f10d751a8e1ad832280c700b4031464786be0c92010c0210e950dee30181a8814f0dec35140218c8e07ec0108197044627ac05385b711120f043a3882900aa07140dd8949101e1014336823c945f218c32a4a2d85fa1d12446c88d035128961358326943f11dc2c046478eae287c10a85b70e3a1c6c39186030be2191c5168749032e07c410a866103ca026404a81e3038a23dc4a981a902ce04140a48a24945b0dfc053c1c5014d28ae23f88868cff19fc14046ab86f61aaa514c36710092896022860d0c7217744e6812e94470044047415f86e22822010c02102be166c2eb415f8e96057c3aa4a218c7204ba41ac3a11445191e10a85db83e226320afca210e3a21d4512883500421d242ed87230be21c6c330871d0c06065c0e6821503e21ffc0f281e3047606a40a680950132057c0c680450c26191a512ca21144a1d52513c34505fa23e40588410944b0dfc0e680a6944328843a544ab85f212ac2934a23812a0e4a510c7050eae287e1e2897e943b07c40f245db8a42176a4bfc5890e9107e60cb81f912fd286e15f85e2804300843a04a1983fa16840a581e293af06744eb41e7842a27da0d1c1e303ce068c04e4a1790c621a250ac3731411284e0e6866a93ef07dc078823c93db067442c402180421d6203ec3470f590086010807d0e961d2411189eb873e0f1448e88a70b6d00863ac80210e951a0e301866285230eac2f486a680430dfc03e82150042070c0e68755115a07443924021832e07ec4f682910b6e1c7438d860310c619844a981a9123a07940f18149020200bc1d385f90bfa17a431786410c4a045404e8653004204ba148c9ed032e07ec1e883cf05221c3c38486030cbe211c0d481e503c616d401789ea85230f2c3a383cf07a20f044f6819703f624742d0839d074e100420189f70ada1d541ae895913c60c8c19c803f04b209c414981a90e8a193c341829093ef065c37c86f70c961984423895303c616d40aa89f6942300bc0224a0f8cc207924f6c19703f627b241ac355106927b64c3870f0e12180c32f89ec941b13ec3ee42f785ee1042505c35d06ea1cb2504c26b0645281e1338322940b207c2b64a03903217fa500c76909da1daa4ffc47d110d27f621a84330bc127ee27d87c293f31f1427687c2827b042c09e48598caa1c6c0dd85b700aa21624fbc16b1025185e0dd89830c2e018a4fac367138127ce3e884ed0f9d) (q (ReplayFast.packedGroup 6 0x1e9c46687a496771db43b587690eca07345494b39829e0a4259bc3af06d60c1c30588b795fa1092110c47b116d087e10f822110012cd61f583e700552aa616382cd0859281621b8aa8865315741948323007e0d0c50281a8868f0c441e18347065d2cce1af8aa496630ce419d828700ce00aa4e2c04f14d5210e1a888430a5d0fde04a89c487eb0fdc1fa802a965f07ec5688b2d94a20792594c1fb12f5058e07882031012058a029c3270dd2014a20dc41b16512cae1ce83229653105c1914b27850a00322a1c2030479056e2a4854302b6063a592c62f0bf1299e0fb89f70cde218c4204a1b803e09b41914811803602f418584248c670dbc58083248293096455140ff81fe059c0a486328d2f13ec21b86968a7f14fc29b815c834f080c5398561034e07fc319c11d0c66045222ec21908ba10e44084151840619c4387871d14ce08f4403893502a22a640588a1a856f10b415b842296470dc4243894e9023080c2b081c5032a16d438e871b0e46180c32b88630be206e40dd8935100e07fc0d4810701660afc40848b588d622d423741fd842207f2590c02b110605ec0864139827200aa58fc125021914f629e8426963b0a9c4094ab5835e24040da415782ae2ad20a6c15302992c6e2af85610ec92c6618883c30db92c5e0eb834f0ae1274e2ae89d2924f0d2c4934b158b0a16243de4ab388622aca589c2190fd92c462a78b0f843206ea365c54b09e21b2a586c56100e507f60e681fc8593109c21582c9061507f62ac81fd0ad5241e483881b037521ee2e9887a961729d455c4b09842207f2583c8950a4d2c1619d8b03807201aa42bc36310ad2c061da83b9003d0ac640c871f09e2236a12ac2e904aa0ac256cc0dd15b114ee213853b08492bfe03d8afd817a03e257dc47508d52be6013802904652bde27d876895eb07343b646338c6618b2579c75d06961d7a510c205031608ea0fec7030be21bdc40786f90cc2218c0fb819d10d22ae40fe89b103ca078c15f80ab095217d45398105144101a6034800c95e31c6c40541c1844606740e04aef8616108a576c59f15d7229c4504ae99016229c55c4ae786c60ce2572c6990e3616e2571c90d12992b8613c84fb1061142655c82db914e1c120b8c8470cea16dc2d9839102e20b6c284470d88621c3256fc19d0eb5233e0e288ce95bb1a042cf4adb8f0212dc3bd4ad9807a028255bc1cb042227da554ca03120d25460c0802a9167067445940738b6201ca010c1a500411c660e58ab689a3123c38c41c7838e2542258c4b109a12a8e2af8aa8931315644c44073834a01ca010c5b10041100e0e284028e33157c38c49eb88622a8a17bc34505ed20362b089ea8b5315842d444d989b22032268c56309a1237e21b88de929b157c4a64ad789f616d2130c359147d09161228260827b05e409e4ac185d22b0252dc03d14b52b562b08203120707144814843908615c2569c00700a52b462b081fb0b41215610c8a8e8cd3045c42a420d8cd2083246cc21111b10d561aa856882c708f4120816303192b3e0ca81bc8217042c0904acd8012014a565c9110b692b260a8815704812b1e2178460958b0e7c4548ac3878a2282560c25505152afe058823c957b1584101819503512aee18883d50db92a360c48a8c897b12f40c585288afb11dc2be4ab983ee168255bc219102d14962928410956b054411d444b8ab615a4410844a956712bc2234ab1872212442d94aa9896e2aa4222469786961a5a557c8190e3e236a556ca7504792aae0788884955317bc388859e954f1a6432a881693770c444dd8a78954b013c192408d811e0234023806c9547129c24e4aa183b2003a54fc35d0645160e18b8582953b0e6c2cb80d5016e02824dac3950722033405589b495370c1c1b5842291a7157c25f88d290db251c41c80e300d5101e2ac84070b461014200823d10e621b2203c70f0e2a21d42f8856d080e08f254cc5b510de03240b2880092b7256c3c24a97802e1b642614a9588860ae2549c7fb10422332459c223101606e427488b29523012c02880a2931706542b1898a951f06540e281b88573152c15c4a8d8316204a545c2cf04dd2a261ea85b2950f1a64542c6f90add2a0e02881b48b53080c2d442dd86660b74198407980ba01e2540c48714ff0ddc2bd4a7d86ee2702282c3d511cd0f6e1ed850494f70c441ea833094f30f542db4a7786220f0c19840c9818e03242db4a7590c619ba539c16d14e5041e08380ff034d29ce0b0823a902300b440845258a4a0902238c6570d2a11c2538c39d084529be2e9888094db0dd404441ff83fe069c0a6c14d047529ae1af832694d318bc08a494380aa250a533c203047501860ca81c5042e01840dd4a658ada21cc11e4a6387b609d419748c5838a08444624a6189da16d252fc0d700d929762db886f07bd0bde1e482f69487076c2bf4a3989da20924f8c12108e527ae1048a38845708ac02c81ba8cd317a4334498b885e23b2156c2450559196e33b865a92df01841984945842627c247cc3c311f1238e11489830b6920be10c81b8903f10cc21a85dc8d8b10a42b984248cef19dc4b546818c0e1c222f5c9eb0479154e1ac832489a3044447144cf89a2133c00f427f84fa09fc36144c1903e1112201c219032a251440342b98aa6069a15bc0db01f1098615b8260851f) (ReplayFast.packedGroup 6 0x18ca36dc7f7039a15c437b88470a4a1f245df87f28a4b2284244c78703fa1fb2232c1e3019a027214dc7c10d5a1e32149c7a311d21cd213fc7a511d21cda097c1e903ca05a4097408783ba021a089cb250225077e08d805f04fd04262ae81090ad505f6078852482f716242c9817b0b1e05f40ef83af091a096436d83c108962dca0efc17d091a0a4c14d848904b229145b183f307e20e5c015832516fa267c4ce417d891a0a6414d848903be0ebc305804b0ff611944488b3707c6147c0be810d0019224617688ca8ff70a64149829b16f60e6436dc5d516b5077e24682930536122412c81df072e0c94552804b10da1b6c03e41df891a0a4c14d848904b22d8c03e87fb073a2e9403e8ba7039a077c2b588cd168d1fee12c8aa50db71b6c5d387fb16862242522cba700fa28d45224b7b801a26745bd83e507c600aa5dcc7d70ab61fc20bdc59302f52ede0fd81e896fb0cf45aac03900192b7e05081b494bf065456f49918f4a1f0c410888882f716242c7817b04b22642478c7990fbe1eac56c86ad11e216e24e7c72d06961caa4c8c3c10eb2112e2258891974e1e0c3e987e30fde12bc38288910e0d112e0e681df974e2d542b58ad90df21afc0ef40af8fee2e9c5708b4516b21be437b88750d7e211c2db85b316a2112c2228155170213443bf87a50fb21f0c1ed80af139d077e11181de92832e9c3cd87f113221f2c2f78351176d022e047894114be022a40dc7d70fce1fcc4c887fd1299073e3c287990fbe1fbc3d5873d033a088c35681cf1036205a5adc29b0532108a459c4fb1015077e0ef877a8ff715a44d186f90dee1afc423880f16b61fec459878496b722cc3bd47fb9166077e386877e82f7163c0bd83af174e09644b18bb905360a6423e84250eae1fec0ef8b7d039a085441087f516b61d6a5dcc3af058a09bc1cd82c701222cdc4b6c343174e25b437c85690ea925b63a187570cc207dc4b64b378736109406a8b8e8feb08543bd41df864a012c5528a9d17722cda0bdc58f174e09644b181df177a0a6c23e87fb0eae05ec5e287f515492f165b78bc38dee211c5e0c743114208545a4874711122b5c3e14bbd8b1e09bc1668bbc977f228c3d54bbd970a2ef418f81b4977b2e145ddc325120324040d74ad9842a1e12410c2150efd077e2c78b63058a09bc00d82cd07362b6419d831f06be077a3fdc783044620820efc1df17091fd61ce8ba717561c3c36088750ff61f4c3fa85688ff713443f181cd0ff52ee601388ca96b72d6c25785ef0dfe1c442b58ad10f052ede37f8b5897572eac2d1894d12bd1f6e3ed84f109da1f623edc7db09f61f825dac481090e09ba5d2c7d30fc610c45d24bb383921d9259ec7a507961f0a466cb3d0df20f2c35f88cc97631eac3b781c70e79294646d8774923b07dc528891c975f03040da4bad8eea01743944b6596ca1daa528ca5103c52eae434877a97530c7419c417b974e2e0a0bac17b02ea05725d3cb570fa6157c3f74ba58fa61fbc55187e897470dec38e4ba18aba156c3b24b7f8fa61fc43f78b7f0fb92e7e4788ad6834f041c0d34b7192b20d7401c833c96a71e0c3f187ef0fd22dc43b6449395ae1df40cb81fb09262b42597c197165d226e5ba8b9b0e2e1be437b8661108e1d642da8af7032a1d0c44d8b5296532dd43ab8b9f165215a437c866114022d9c2aa877f09da1e02500ca010ee12e7e3c187e30fd21db40cb84a9165d2e7656c839a96532ca42b487830fe22c343b64b298df21bdc43188470b6a1e1c3f387ed16521dc25cdc7f10fc61e5c3d487dd15ae09e45ccc8f111bd2e5e3f384a90fd928760cb8a1c972b13ec2dc4b93954a0c94581804b164e0cf25c8ca35171b2c6c5c64a458efe1dec3ba87830ef21e041e58a44971f2e3c1cd4af795ee1d9a570c7d30fc61fbc3cb87a90fba12bc5704b8f81420c925c6c7d50ac61dba5c5c07d0b6e1c74360887516b21f4c3f187ef0abe1c325c4c293170f09441444b8596ea2e0e51a874297031f9427d87de96db1dfc3bd878315261e025aacb6d132216dc38e88750ad62d525b9c7f116e61dc2050c03b0141258e2c4858f12c61fcc4ca89910ffa2ae25bfc0d10fd126464c887f296fb20840e687590ad61be437b86bf108e16d45a88b5b0ead2dee54e842496f3080c3b24b778aea06ba5bacb750ab215843b64b758fde15743b74b738fae1f9c3f681c915252dc62548ad08de71bcc5b887d49567157c5594137826e04325b8c7e5094e1faa5b7c9a30ad5208641087f096db1af42f788470dfe16dc2b587f096d700843a140a1817202823fbc7f70f2e1ea41a287c696d300a4013822c96cf065c44d4b658ece1d7c3b489610eb9118621b846096c70a6c149833896c31fc44b1855914692d7e3e787a10f9a1e3c5aec27911bd2d6e268875096b315a45abc5590ab61f525aac7e30fa61c343f74b538fca2b5c3ef48218fc61f4c3ee87ef15ae2244268407d8fe21fcc03e85590ad220844c84a0d941a1f8a5a8c7cf09f61f325a7c1cd0ae10ac63cc82b10fd52d363f98b4b8f560f2c3e44b3f967e1e825a4c7c107961e8a5a3c7ed0f4e0f2c3e242b18fe61eac3f287c90fbe0ac44b04b4592ae1f3c21b87cc96871ea41e587c680fb1f2c03e87f096832244222491789da245a59fc3cb0f7d2cf63df87c315261f1a466c7a90f42)))) (q (q (ReplayFast.packedGroup 6 0x1fac2af87d0813f1ff404f85930b12050c1a082530b1e002c2cb8009153a0944133826304ca0fec24580a1004e009428f89f081430e6c0508b8f0af206c21fdc36d167210921a0c47b0902094c2c7859700122a74128825914ae0d041f1c96307310d061b6853c8287163c2cb83410ffa164c04f83e3004a00a41e0800b04b2099c131814307f60d74012848b17262e3437987650eb1050e1f1802904c609941858267004a09640a18575091606bc1e0889a82870db40a1842c87c70944005826704c60f8c225c2f30a3d06c60d88a4487c727c424543418b12027c2c9859708f612041e082590b1e2dec1f188a082870c942bf80bd010603e204fc7fd091a1ff4225809f04c6094c2c4858f0b26165c1cd825104b2099c4a081430baa0d04284c7f7174e14fc3c187ef0fc61f4c5a184af0a1114fe5d385690eae1be437b86bf108e26444b68b8b0e1a2cfa0a1cba715be2e0a04fc44b0ffa00241298a9d170a0e6c00585930b2e1504012809f0286099429f801e92db1fd43868ad88a7b14f42124541873602442c4858f0b2e0964050832512da0e6229fc15d0a7e1504214444b8b12163c3fe85970b26099c12c83990782112a5bdc7870fe607dc5bd46db8db616ca567c05d159d1236133826309192e1613387fc95c32e9c5704b7d8e9e13ec3a84b7b8fae1f9c17587f296e71f6c2d94b6385de0bcc2394b4b82660432448c7eb09da1fca422c20312f51ff62cb829887cb1fbc3f987df0f561f943cc8569086e2112175c4d10ffa194a09bc13700550a662c482eb0b1e035414c83e5148a11fc162826f00360b3423d825916962b0434b83c10b260e643ab874d0abe2242560c5930eb21d5c5608b618abe1d32560c89107e21d2a448c6f311221d3438e86c10e0e1d421f8c3cb0e8d0f9614c80d505d6163c1f283f1148b2e345c143f1890e2ed4166801b058a09645a5882d064a012c522869707e60fc4145806b067929162c9875912c70f8c5e043e585d6122c2c782990eb20bac12c85930fb60f8c29288a107822d8a1f1c7570e3a1b043a884d10e990a6606a82eb0b1e09641d7836d053211fc162826f058e2cdc56083c107c62e241f2889b971a11ec2c986f307321d96450889b0e3a1b043a1870700e61d921f2c36d0c162cdc1f183e50056012c5bd899f00190e662c987d70fe6157c4b1429981aa0db430583af05322ed42e9801b058e10b42bf8083056d0a66175848b0b1e232c06a836d0c160bac1d78aa50532163c12c87590b261bcc5a287db07322cdc1e085b30e3a1d5c360874d0abe1112175c58901aa163c1758321036a12041d789998e8229143a18b0d0ead0ac63ed880b0e3a195c4eb417b85621d643ed85250e3a1c6c38f865710c61b943a3874b0e8605ec3a882150a9e2662522ca450fe52b061f08b36948b1e1c522877085d70bac06a84810b1e232e3ab87590e8622de58687408733232c1cc82e1804e0b8445b4a458ac228d2175c0d50b1e0bac2c98b4b090a11dc1928aa500a2291434b83f307e22c0c145833c948b1204242826d16722a9423b8ac114892ce6185802705ca2e3a560c32500a22a945bb82b685d703542c7848108ee121456085931196009c17582e114ae2ce45a5c31f0af206ca59cc325154a014407c8425148b1764158857f03861d643ed85250e3a1c7c32b86e50e8e1d2c3a18751042a06744ccc81713311a5e5ce833a81ab03541d8858f01aa0c8434b875485b70b6c43446978d2e26760da8b748d2f0ebc34b495f84e2237a34bc39d036a28d438b87850df2218c0fe42bb90d2229c40541fd8b4607dc49a875a839f07dc101875a82f7168c2cf895f095221a43c040d58b12163c0bd859301aa07f424184750eaa1d5c2ac81cf05762e0c3a781cf05761d643a884fb16661b9c2b486f7108e202c3a141cf8eb2073c3fb8a450d2e2f0c2b441cf8eb229143ac899d0a962dd42ac89770fbe1f9427d81ce933b1d644ce89770e2e1be437b887510c6211c3a18757092722cc3ec87670446124a459c8b30ea126763ac8867134615a437b880f0ea21d0c4ce87a30e6a273e02e89d6933b15a437b884711651a5e2a685590f921f7c3d587990fca0f2c34b484589f621143564867939e219c1a7878892ef0dbc55246db8b6e208427d86da83fb164c2c781fc880f0bbc14542bb87c20d645c788cb05d20ce20fec37f0eaa07f455a8b7512ee1d5c15d86f707fe211c20342bb92ee1d5c44d899d0df21bfc43186e50575224638288910efd07f63c387ed03fa1fca594cafd084d26763c080730ed50aee254897b124613b42948527016a0aec59c489b8efe01cc3b4403d807a003206ac17b01aa11d42c78593004e232c2ea848305160d0444d839b07ca2ad45c2489b81222ad444d88cd919a08543a148cd84221e1a36dc2150ef91756071899c81ab05ec2c7859304d6009c465826d06160dfc2ea80d50db60fcc1cd809101ba0cec1a1831f036a1d5c5b0821916511b6e3fb86db168e2d6c46687fb0ab22d2a466c8cd0ad12d6e5a187f0919b1be437b8863108e23343c387f3172e2ae2528c8db0ef129163c182231735267606e839a919b2644276852481ab0f9406a839a9123239c3c047fb8fe215643f94525901629443bc4407839a28d43bc875b0f0e14941018219080d1b6e36d875481ab03542144633809a) (ReplayFast.packedGroup 6 0xea601f8a3081f703ec05e80bf06490bde17e86b10dc20bdc20884130a5e0f341d44b7b8f3e1de43df8731116607dc2af870b0ca92de62af87a096e71ce43e287a70f0221de43b8ab696bf1efc399877b0c321e8241ec4851079288e2b08a2296b3139403e4b5785120bb25a8c5cf0af51aae0ec86aa9687195c4644b3f917e00aa488c9110b652cf625289de96730bbc1798468966f168c25b8b7882ef05dc0b9846a8833106420e857a882b105420b857a838f1eb43b881c70e7d2cb61438ae693e727cc3eb4b19886213b4246418385da220c0c1846a891b127424685b491bb1e243c6879511ba1e4a0c0c46f08d2060428f49f993f21f2a4a8c21911e90bb6237895108d10ba617682e908d10bc623582f108dd20ae0ec882a95d30b8c215498b84f2262a571c437093d01ee03d8424914f16dc45385a08a8315043d14ae1819208f256fc7db115d2b6e0ca81c514452b1e47988a09583218c42c4abf89ce1142186c29f053a0b1c1864ab38a4e0bf43a548d183b2234254ec7db16e61c74364844d0e9d29d65cf88de94a307143a048c9838a2322522c911114123d647a85b4944722342d141a183421792501c019104d257622b807d08a514b617e844f951a14b213ec27d089d1b3e0ca81c512ba1b3a1d4c3a9074e2a32484c9090b51077e0e286570d2a018454781bb03be0cba367c1950432071436745418a821e8230cc0f1039622cc30c807893e31ccc477c8e911de22ca4aec45d105d240e2a4854592ba15122f3c1c5120606a408785e68a070b2c186421384262872280c5030a010e662c7839882c707440b1491d832e24721ccc589073120460608810814f029c511476586de1d924d0c197176d26661a28b1890cf159443344ff89e6200208dc4ff02361182097c02f025d1a0634081fc91a30da42c041e790d229d40f34315862a23424c8c1c503961c9a43bc877116706740e588b291e310ac21180bf1063035c07c46cf8c1205421bdc37b02a115e64eb8758816b162405a453983e201c20bdcb39166d02d63a7858f013e14e4057817b016a13444cc4573946a1d6a158ca030d59032e10880ca82f7163c04f8539015e05ec1918579035d05ee04f8539016a02bc2688593090a0e740d781c303b21d640bd882900aa0ac43a145398b1e02d43ac874d0eae14de068875289a30ebc1b68322816b164c05a408b809e07641ba808a816b1d3c3ab80b50a6e01f404f85d30ae6163c240848706460e743ac853909a2157c5d58709108e264427d852489a31e3c26882790f4114e652b827109a2157c5d5870f0d92237c3a844d18f9e2e644d040b58e9e14e42c7809f09022d1424380b50f0a1fcc3f28b8109a22d3447844d18fe60d744148a570afe015413881c311be1b3c32e89d6816b163c3ac875106fe027c243853909021d345a28831016a157c25784fb15d227c205ac4d1016927c63ba86ad10321c7c528483194ae09c43a8855f095e13ec46f88310d8e09644318a9f073a167a4d0c7cf0fea2b5a29cc09f075e0db421183230a7201f24c9c28b01c225e6004806a92ef1eb427d87a492db2bdc3b8496396a21f5a4aac19d03ee2ae41088b2c92831e9440b8736919f1f0c07887369167084440b451d804e009428e48a982b2050244dc4371325208e2cf85a303ee2b6a40dc4dd0b5d200e40187a4845b009c0148513045a1702401c7c30e6e03c403c409f8b1e027a16ac2d50f311ff63cf87ab13ee1dd23fcc06500191e0e434877882c3206437284f5158e058429446738ce62b5a3b2c04d0c151c360e488c88d0b1ca4434873c8a831e9c06887aa8a7f00cc022453d86e62a9204fc09f0eb114260f881d3047513463c483cb0f1902d63c984fb0b6602d45cc44938e0a1d6a1fdc2350be90b564348772813f1d542c9809e857b0b5422f42ad8e0617c437c8863040e2afc2d1409f813e0ab43a8409f813e16245ab42ad87f61d3a0a9c0ef082502d62d9871b0bee218c38e86c115c62acc268865310460af40a980b505ae1a1415643fb839a15ac37b8847118d0e5e2e885ae813f1d643aa809f072e02bc2cb85890b261d5c2ac83fa872f027c2c485970b26120c1cb43b18efa13ec3bf439787621d5a04fc58916ea165c2c9809f072e2b62065c19d143a233c065803510051236369871e889f10e422f43fb8e860fec2b4856b06861fe44d143fb8fb61bdc423880a87cb07ec0cb81e287c70ebc4bb43b18762255433589a30e8a26841a583af16661d1a1d8c6f7108e0ec43a140af889e02ba1d8c8b30e9d0e5e5ba87170df21bdc43a8863108e124c3a143418fb616d218ec2190fe10a664bc893484cb22a42da41438ad215643ab409f839a1c5c37b8875108e16d457b809f15ae05443ef409f82a21f9203ec259013e0b340a180af00fa11dc23d8a4b07620ebc52b858f0b2e2b0203ec58f013e0ec40a1809f04b2164c2cb829904a2099c5d483af04c6142403e425384061db20d8c0d70591021e0088086815f163c0578b850b2e0a64131848a815f02bc04f83af0762050c16682590902292c52b85930b2e0f8a057c58f015d03563c983510f8502be0578143013e0c741668b8514960ce2057c09f075e0ec41ce8259170a2e9c2c985971036035413187f715c20f945ac86f90dfe218c40c859f16be12fc2578b3d015d050e1cb809e8143)) (q (ReplayFast.packedGroup 6 0x1c4c35b82db93c62f8216ac1e7035e076423d873f0e5a171c4f142bb83ce06bc0ec800b08f60aec39f858f0b8e253c286872f06860c4416a870f0e261a5435b832f081609c417a846d02b605cc2a442d5835e07640f3873f14061ccc005894d0b1a1cda15dc34903ce002c501847b01e2103435888630d661a541a4859b134a18dc138859f13d226542c78be283cf06bc0ec800b14060aec16a81e705d20b6c3d080910e65079e0ec81c307820f141e589470f3a1cb40f385970ee90b6e2d881af05d20b540ec81c300162eb423d8aeb129a228438e87210c36195c35b83010a1611ac08b82db119a26c216dc1af03b2070c5d682da8603233c3d286f10e6d0b6e0da803f0b2a0b6a174c1af0b620aec55081d9175a23f44a38283107221b418080e312322dc216ac2bb06e22f7215dcbad0e96280c00581af0576165c0ec8bad0b2a0ba41ef872f05aa1cda1efc2e90e920f14561871b0e42218c35b894d119e24ec3c942e98e661e3c3d880f106a60f7a16dc7a50e6e0d2440142d5895e2b1215dc1af03b2070c0058bad14060b541bf82bb05d20b6c3a142e98016280c2c98baa85b716c446687090e2a218c42385f11112067416d872d1416216216dc5b1119a27da15dc7bf0f061de4398870f0576195c1e442d58b6206bc23d88cd0b3607640e1800b175a280c17482d505b61e0c3bc847190c627b216dc4710e5e1ca41e282da88e316741a98471078a079c3bb459d83ce1dca238caab11410b562d888cd0b3626cc450871d0e361c8c43185f117561a1416a87fd0a160d3402e847085d306bc2d881d900162eb4501847b06ba0ba2094c12903c514d60fa8bbc80f301e439e43f38a9a157c198805d0e650ba64d9834311421c7439086570d2a1adc5f083c90e921034188832f04e227a446689b301e21d5c174873287931cc44598778858b1e844a687aa853f1e7c3d5839f0f3901e63f98b4d00f22282005c39d175a11ec442800b0b1e2dcc2e38b2303b2278c3ab829f0e621ebc3c6879f06220f2434d865d05890f264b5827104410e6640782c5916616443bc429f8b1e09a61cf874880170e7444287570c3a2f7451d81d9175a0e7c162800b13661ef43ce872f012308642db834900f31c7432b869512cd002e1ce861d17ba0e7c162800b14762a840ec888108f62eb44428a03064a0c8c01f826304d2164c13d8597119a0a7c138839900f202441cd83c107920ba41a483f30c3215521f9c8a10e3a1a544d242e98e7e0ba439443c98f5a1dd4174c1f7130501e61cc855f119a0f2417483cb13060fcc03c81f70e510ba62af87a5095e0ba203cc8890e3a186c03c43f38abe10044c1859d03ee0ba41a4872887331ccc3d0834916bd0a7e2348535053d002e5ee8a3b03b211ec1f983250646002c02588bb0019002e51d81d90386280c23d800b117e22d408b832304b22a2c137801d058e063c2a384e90b2e23341cc88af0e3a195c4d843f38f7a1e74397834916f50b161ce861d17ba0e7c51d81d908f62eb44428a03117a256454f804b00a20964006886d117e2a2c162826f0a1e00741638b3f031e151c274850b07e61ec45f189970abe1c1c36087bd043225a21f9c59707e61a5a5eec47b17b918765d6839d110a280c5f4835d06ea0d0c0da803f0c392fa63ac835d06ea0d0c3a38b7b91460f2c38e89758cae1a54392896792ea1c6230ec7cb0e621e7c37a8b7b00ba1ebc53d861d12cd0f264ca83c89307157c45384af0ea122ee12888ba910b17342d78a8309b90f7e1e2888515850aee0ce81cb17ce0b6c15d870f05be195c115898307bd2f9e3c1894d0b2a1f0a5f2c8ef0ef12eb623d85d306da15ea4d8c9b1175a06fa4cac9950fe52f8e3d887bb095e1ed2501c47b14061364541801e97c31cb447d879e917305dc45c45a583ee16925efc3eb06c60cea5eec57b0ba61d2a5bdc7bf0f92164c2cb87c3095e2dea5edc925112e009c5814b43914208645a1871c97b319b442386710cae228431f8b0e94ef0cf419c80e314ed2f5e5e78b0297ab1d8c10c88c897a70e7454f4bd18ac606a2492c35d124a20a25e7c02701c62f3644b8a5694ef2c0c035832500120eec1374039864e014c01c8009080f20a4203833c8c6f01741a48a768c6b09c4452437b84060dea1e4c9550f0d0ba64aa877484f70ba415941ab83aa066c02081aa823b0b9c179842a8047047431a86370bc2008c18983c904f60cba5e5c1d104321c645e4c65702a12a6e2e88a9a978f13b445740c5818e03140dd4b1790ea2c5a5e2c3510ae12d0621884a71682239a5e1c4b3096a17e22b4c34b0ad106de10881c5036d295623a846885bb17e42fa85e505ba017c52a4bc1831612b429442dd8c02177402f82dc91cb1a644724bbf84221dfa4b7c0f10e550f361e6896e895712ac2964bbd83e6178a4c2c1d3130a24d25dbc8ef0e4923b60ce88ec96f72dec3e44bb5824a24725d4c00f05412e9e273892c974b1d5c25b8752959f1eac39e876f03aa2b3a57ac1c515e901e607881cb00f1263e2a685590f56263c39e41ab8aba06aa5cfc4cf08a52e7618a8698972f2e5c3b74985930a1c3a5cdc9a30ad92e660e68108972f28743c24b93840604225c5c0ef04792d662c48b58945b28b42934b738b8e272a56dcb730fd528c64b28750911b080c56d45a9840616a40ca81c51119) (q (ReplayFast.packedGroup 6 0x229c2ca88cc914f1d5c3a987590e82100e2b088070806080c3848055114e211c1e085b5105226524fdc2190fe527de3e480f10e791b763c6878b0e560e7c2a8c3490aa10cc60268a6c85270a4c19886dd00ba1caa481c6570d2a1d1c36e890293e3084453345778ef21cc4477879e885310942bb842893db1a5419949e1869a23ba4cac4f11329276654184ce8adf23ac2b749d5873e24d23e2c58f0b921edc1cf87c493872f2454749b7807e152241ac375107d19e62e1857a85e711fc17944718f0211c4411464d82a2080c326418381ca060a31cc6790cf618e430085dd002e04b41e38319106926d62c085890b1e15fc1108a3288df0dc423749518f8227ec3e5493f9702157c4b1491b96f21eaa46fc93f11be0f041388a5680f301e43e448ed84321dc2179c2f3110d060614481808c570a1423444ad86e227020bfc411123623a2091c17f02450ba6240894e85cf13c44a8411d81020b2207cc0f9023a0b9c17440d981f2036416440f98592239c07c43bb85522c72045c4ad090e004447683bb011618ac2c487470b0a26c63a483d50eb10eee1dd88ed91da12b423d874e91db12b424387450b0a162c46684ad08f627642c389b50b1226c447687470dea09e4494872491db2d143a487470e4a1d0c3ac8279069a0f5447649b1895a27642c385850b16121c1ae8983119a09c44d849b58b1226d41dd85cd93661d1a1ddc375095a27642e688ff0afe18ac1e08829067201fc19283270776292a4dac4ad090e11ec4ec858b0b1226cc3a385870b0a0d744c182710e9e23344d8c759133f29d43a8498386720cf453b80e316060c9a4afcb450d3118ae4ec874d095a11ec3a7862b0e82158c4c185850eb2161410c88c900aa26c41b1858b0e86161c3a8899f0e3a1b244af833c936328d44c5c58b0e8518ae32b871d0b0a1d6410c85b909f618aa4c1c4ad090e1d144ec874d0e8e12b423d874f13b216244d883750b1610bc52f87490e861d041888a5103e2158c4c58607068a19243a58a4d130526ce18887489363076c2e6857f13b20db42c5858506861ef44d5c743135228d2256c5890b0a17342bd835d06da26cc1ba83430b161d243a38311095a2f9439844ad862212b23dec7a10f7a0c443d849a98ac61d024d2c7510e8a2d743a3499f84462e524cac7a307aa1eca2fdc5fb0f611ff652f87fd0e9d260e52f874117a21d324b5c3d511dd0bce1b3847f050628a417982ec91cf0b2400d80bf15dd12be3a884af0e991b6e3a9874313ce1d422f5c8e70db50e5e1db8396839703c40e585ea92d31d7c4db83cb0b1e1dc248ac36310990c36186833891cf27843a544ad8e861d241e18bb687df0e741c941278a9612b4093849e87db0fb41f746eb922a239a332c4c513a917ae2f584a287df0fbc01543958a9e15340f283950d121992246c54b091911be2c0857f090e1762178c2f108de2e1c22a44f394a6167a15ec4f3057a149a199c32f06660f0c3754967850e2ce452b493d9386266228bc5cf14fd128e17e86ac8093012400642258a0e08942da4439873e294c4b942558b2609542514185887224f209cc02b023e04e428b818492b7047c4cf846a929b0a1449dc33907ce0bb2499c13303dd0bb619e82ed0671219e43387a90e760d343cb49279602286a490c02b12330fac19d80d70849151e02883b90649147e3eb87bf078a1ec2264c46b05e2147a161c4ed0fd104f6285801d0992151c1618595094604f450949038efa22cc39a40658a1e0ce419d806500ce2cfc59348cf8dee211c37c868f156122f628689fe9177172c1f485c080a70a2c44b800900a5227e52082b685d30ba42114885867610ac06b802a90db159455a4865809e0dbc51f483b94f220ec53d483d834a17241b18a428d4b0c44158441f890a1a94135883d15420a8420f815e909b17242bd48398a460902401c36316a11ff6304842f0e991ef63d089f10ef51e761a489208f071cdc3da834906222482394ca8309c11c1e16783228de30d74141847f128e0c364d5830c8dab157c25b89728d5b03c41a984128d371e3c25387928d2f12d410485a08d0b0dac504466d9266249a32ec10f0b061a62157c31107aa26d41978247055d18760e981508c3729ec1ea86d48c330c441ea889e8b3b06545e54091879602422a8c3c3124115262b08219038a06541bd4545809a03dc044451186d62132189c313087a1a6224ec327059a256203cc3ff0f561cf41a4807888db0dbc503440f89ba014413043df8ce219b443a8847173616dc5dc439992b606743c242d592060b540ad433780ce019459f800c82ef22e40bb85110a890bb619b80e305d90c2658589a88603108c21582e9817e03e216dc2a909fa1272162c8650ad50aee4ac832704da0efa14ac1cd1789079e278834503ce0f2c2a8889e84432e1426841e7955e1ab2005c1af03b2002c5d68a0308f6079c14a87bf0f961cc45f385c7129e0884384871306860f0435b839905b50a5615d83c1058a08865d6847b0b8e253c28685c1044216445b48183004a056c14a890305ab0c2400e818e858b079c3ac42bb83ce06bc550800b14060aec16a82c50fae1eb407882e90d62218c434894d0f0e16543f342e9881a103c1a982f511fa1e6a162c47b14062eb400581af03b20aec17485c70b1a166c4f182c50f490ba64a783430b8e) (ReplayFast.packedGroup 6 0x36423b82210e821d5c2b0810f0432100c2ca81b18eae06462548750821f1d0c3ac808980e61d02004c47706c600442bf810f10fe0cec5ef833d07ce225c145802b032200240418a6a801311dc06c8089085a030400483b71602232c0988457094a229c10781ee83230c2c1658456821f0d8c2bf8081021e0f04164842b05c62b9a087c74101b20d8c02a857f038606543ac80f991421c7432b8b0e81b317241b6810f09be21342bf848501b2064442b808101f1064608785c901b20db426f875306f22134242883f0e8e05bc2c8874f14be163c2c287570e8210dc27585610e8a1a943a4416f8b1a1d4207cc3e906722ba416440d98b1a043c1b6884d090a172441f84df02de0fa42c880d90a3a03e20b7c5c906da043c41f874f021e0db4426848509be163c3a987470e8a1d243a8872512c209e418886770d99044627a84fe821f0db42e4874d021e13a40b78111036220ac2bf82970b1a16445d6851b0a321d0c0c883ed0b0a1bcc272824f056210c43a842b191ce0c0400e82b1061629c2180c01f1602108c16383228563157c0ce82b103ee169a158c1c30e1e1c4432b86d302ba049424f8bbf12810a5e0d885c906da15fc0e1884d105604440b7874d0b1e164415884868363043c1b685c90b7e21340d885150a2614cc015842b01ea290a0d8c1b10b920db42bf810f0b7e0444286851b0a320b2401580f503b506c61b6884d091604460b7874d06da17242c7858d0b2216142bf8a8113821d0c0e181b1105604443ab41b18e8e0fbc0cb874082df0fa41b6833b0362245423f85c906da043c0b7857f07d212c457382970856020418044b18b1a14720d8c5c906da043c48a816f07d212c428d851910ae06c401544b18b920db40878915091605be1f485150a2614cc442410f86da17242c8810f105605bc25883e90b822b9c06c822d06762eb44c944b18962158c2c287aa8ac7043c41584b10ac617242c8874306da05bc3a6884d0afe163c0e182b1090e2eb406c83c10b0a1e644f0873c8ac7163c2c287ab06221eea258c5c906da1644087816f10561d34426857f0b1e070c1588487175a03641e0858d0e861d1c4d9855f0e4a08440ce8aa711de10c41a68792890f1d0c0ce858f09161ecc3d1873501160c4445987df0caa157c2c6895e85631d0c0ce845b085e122c04582110eae157c3a487250e8e097e1888aa682df043c3a685c90b220db4426857f150220ac0b781c30222093e2c2875682df17241b683e90b822b9c19d829701c20c02088c74304221d1c0888753023b157c25b8ab882231c3c32b88170e49043e08e874f021e1d0206cc5c116d20362087c74d090e17241b6857f0386213412f811d0b22163c24581db0222043c45d88570b1a083c02a856312be19540dd41118b1e17242c8874906da15fc188874707d2215c19c822d00fe225c193410f885e122c04587570ac61d0c3a386090bfe1a6430387450cc617bc40c86550c9209e415888d30e9220cc0b7810f022208440308a1d012a0fdc2f1825d137a093a243c5850b1a0db442684870b9215fc0e1825f023a12c43a787530ea21d1c1f4833b0b820154107833904e2241a258c36d109a121c3a6858f07df2d145c6874113661d4c303870910121d5a12fc59114bd04762c88a5f0e9a1d042c6836d0ea210c45378753094e163c3a485c914fa1d142c887430ac604743a383110c0e189c14786bd0d12096412e825f088e12c408783f70cce083c2e083c107de0c8a333c5570cce287208ec5c914fa0db4537857f10ae0fa4596811d1079205e0ce8816918323041854499873e0c4421c849915b9118e2af86bf10c611142cf825917a505be231816f08bd141e10e8ae08437141c10d4a77955a168a182c01b060a0b3415b407d80fa1342105c3a5041529b6188834b150d22061ba88809397076c4e5429986220e7c14c832e866f0a14143833681bb29b406e800694db00f406e800894cf0d64143833894a70d2c3ba4a4d84321872520c3d9043a16da51dc5cf14f928ce0ed8a1e94530f044a345518622154209ac4d11602166409a810c843f087c2cc49b786da29bc141491f86da2a7c2a382b7122f0b1c4e14837936e0c92334c4a9122d0de61bc88aa8a0704d40ae810d02e6064226fc481106d0a76150829d05c6140c26f441d873e10722eac925064d10761e1891f13310b96185802705ca2ca2186c2df02ca1802141c367001e27d447e847f05060c3420e8ae689f315642ae878510ca1d6a1eec21d07b90f4627c821b843616d2064c3d10192103210fc35910fe0f841d785d5171d070638787090cae211c4058669038104a60ce85e50bc2181410f8128943728fc4ffc04d09c2114a4ecc36f064a281c02346eb8dd6235a4e1c30b05c60f9c19c42f7868a0bda2f3c5630bcd19362b0864c86f715841bd4985838a270a280c5610a010a4e1968292911f1584447417f869205fa15ec42f05790b162ac82c48b5315842d4466d869619b244cc559130922362b0888c85b710dc16d46978ac21a5a422c351113106de0cb81b681470edc54d404b8ac22112006c04b0019011e023800c807700ec00640098012028a003c007014501ae003806a80db001c036432b809a0ee419549958f761f241e187aa88230f0c17e88f908220e7c4fb4619869a1862266c4cd0b2616344ec84c5094a))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc09e8b670ac2065c3a4874f071226e209ec47b0a16284c4f48255003a04f40b9818e882b218c40381d10a4215840cb8661042a286449a82bf16ce02ac2fe86d709860f9424a80170d52008643189350cc208545b380ab100e0afc2b0819700421a641ff8389075507464318807126a0afc330821516ce02ac2b08197143207ec32583e5082a17e430785fd0c6217d4017803f073a256402281d11066040408a8421096e2e743d344158ac206b408087530bfa202420a44218886296220dc26b06d60c9a190c1f7058906ce19081b2813f115423c809e882b18c408a42a5886602641fb89fd054a2002208caeb10450ff6242885c87e7121428b43ef953e256403fc07f12490ed650f8a0303b50cce0718b03093904e61ae8a57067a038c09c43018b2a1d0a17bc48504d6133422842c18ba62a020e5c029004a0ff20afc39d02bd022610c887d00950216242826b10c20214535408187de0204044874703960b041da875307de1d443ac874b0b1e1d241cf83c30952154439286ab0e8215840ca849883970c04160875703960dc433c42c181121d1c0e585850eae1d2c17b87530396163c16087930f1612a41e183f30932065419943f38ac20cce416875c858313a43a983b50396163c18082c10e920d141e1839f11f21acc34a832f04e211a217bc7530582072c2c780890b0a0bdc09ac7c90f32265439e89f702690bde0e5858f0e9213a43a983b503961614160858f0dba0bdc3a5834507860e7c208878312461acc34a83330c6a0fca17bc58f0e1e1c4c32b86b705ee10442c883c888230d1420842f790c61ebc3da872f095203c417b42c18112072c2c785cc83970fbc3ac40898602022443040958f261f0c2518736811302241da84e90b221d0c51582c101b2163c04a8753021f1c943ab87490e8a1d2c0fb839f0422072a044c2c1012a0ed418084e90c560fbc3f9830906c6278c443801b114a11ac4b388c1082a20a420d860b011206d40874089864e06d4044441b9606035c22a83210851105620b8b350aa6047c00681da861317644f142c187de100a04ac30107de0da404a86790eb1096e2d58452812b0fbc04a87588187176441f40958eae03643a587510ea612a42c781d909d20ed451584ef038616443a181cf082a1d243a28741073e0bf42b0804b123a2cbc53b83090e221c2424d812b0186026404a8a8d0cbe04a412d82c0882b08443a143ed83b62182180c75107da0c04201c5850eb10c0618082e307df1d441f6c4ed0ea50f5e1a6883a86031d4c18080d90ea213b43ac43018ea20ed423b86f306021d4c1eb874b171a1d5c3a487450e9a1d041cf897308622a8c38982590d6e128c47c87250e8e29ac01f888c87af0ed423b83010e961d5c3a487450e9a0e7c36a8713105a1adc2518724876b1d4c3a784eb0ea10c063a9875108fe13ac3a742e38b1e1d6215cc4ed13d508261048a3705710b2e5898150821f0d742cd82cb021e281c5aa832485970d74165826b14662492165c35d06760c8c37482cb082a0efc168845885970d7423b84850071043e08783270dd22b345aa410f873a252c3a0847704d6166c49a87110dca1d4c0878751059612a43a284eb15650b2e3e087350ece1f643c8835305fa03c42548908825f0c444724001808a0004097429d84d612141b8829c856313dc1eb8248846306d41de84e10642115a0d8c331104d064e2c2877082ff1c7409bc875169d04d617e817e811301ac0138a33112d006e0538363026a04dc00d8417076a0ee44148a5700ea2924193401b953e06c41288553014e04d4137801b15a62d5409b80d90eb220a41e085cf01122a7c12c85950325022604487428363029c2a9836315ce0cf41f58b0283272e343a6875316821d4209bc3630afe04d405381da826b029c1b180d9026e278c48f83b516020edc245819314960a142338327001a2d2c09a419386c62b9c19e83eb02732c0c4bc826f064d04de1b180a7026e2b9c19e83eb082e2c0c2a941378b9e0d8c05380d904e204dc2c081c3027206c41ce81930b2a03642e786f30e9a2d143ab8759045f2b7c0e0c4630e35064e3a188cd0eb21d5c0ce819310b2218c3a786cb10d106c654f8bdb0aa504e61b18137129a0a1c09c8a9f0aa609bc00682c712b6248209cc363129a173c2a380a701b20e741d78417076a2c04414826f00aa0374193800d160a08c449987430b32140c25281390eb1064e05084710fd504e60e085a50ead04de1b180a7026e106c193832309a20d8c2a3882901ba2c14118848b1602173c06c828508ce00344998134826f173c05380d91496094400e83b5058e0b3c2a9807d001a06c41f383eb0516119c0c98137045e04e42cc41b186c6151c41488310d89029e1b181b1115607644688aa5138a013c2108417076a029c5258a56832308643ed819104c906c61b181b10b9e15fc2e7836304c20edc041842d122e2a7a0d8c00901b206c414bc7430eb202265c68088836300243ab808106c629442ca86f300ce1d02040c0d90eb1019e0ca82191582201a004c75306c600242bd81b11276253414388c10102105c19d8067041e1fe2040c3630b02253449d828712b2020402383eb041f256c015408186c60cec04084288363200c06c88cb0b2e16543ac81b10432229a004c7530012173c087415982b207ba087c0d90eb2) (ReplayFast.packedGroup 6 0xfd444843e58aca163c3fd8559013e156c3ea84a516ea16d438e871f0d2a1b941f283f59506139a1f2c5650b1e15643e4855b0faa2dd43f588d70f3209ac29e86a3169a263a04fc5590ab61f542c987e5094a15942c787fb075e0ecc3e484e70fd62244530871f0dca235c3cc826b013d0f5e2ac855b12ba1f52170c5650b1e1fec2ac859715b10ace28f83590f4105ee1d7817b05c20aca0bdc3af02f50b0e04082c287531ccc1a787a0863f12bc2cf42c385861f8a09dc13b021907b625a84b30be903963e387a916b60f0c2c787b881c30a1c14281b5001a01440708b2108aa115c0128467099e04340f688a881c3003418f8b2101c2039419d43898ff20cea1bec05d0f1a08641eb432984961e22100c20117150c6e0e281510cae1b3a182c42f13750a7e3a387490e9e1d4c39286190e89098e3a780d10e9909563c887a30f661cd402e834d0c35092e048872a846b12044134227839a0c82103c31112d507a60f4832283f32c042a941e9860a09ba0eac847035b22843ac41a181be07ba0c7ca61168e16da0b9c19f034105a623e88b882c72cdc2cf414b87ea2cc2066c36f143502ce278884b0ad502ae2c38080813b098c1914041873e1542019c033074a0e8c2fe40338b46167c10384bf0bf9008627384db0c6500060b1875910c62b442b081fb0b460afc01981550002198410a83e516ce02ac2fe85e90dae1a9c01081550886125426140338c96065c0fd8561035a254c000866110c62b442d182bf016601042208033013a17a454b8611019a075434c8495142207a2066c00110c615840fd85a315a20afc3258197035a010422080b3013a2a5c0198163031e19843f88699044612541f2409d8c9607ec2b08953039a065c2b0866110c628640b1818f04461fc2019c64b032e07ec2b081ad10c6168c0598ad112a6063c330803302d2052c50c81e9019a0e2404e86230c1e05ca0b4c03301660afc2f4861102e50106325819703f615840d688630b4602cc4a9818f008200cc0b48173849601120b4c8630ac207ec2d18ad1057e058c33081970c1a184430f85e9046a052c50c87d703d2089c1c4809c8083192c0cb81fb0ac206b443185a301662b4415f8953031e1a640b481d500821f4c40f83fa82d315840cb886315a212bc247864b03f606b44a9818f034a05a45d987d282d3218c2b081fb0b4602cc56882bf0cc2065c11a81728003063c330864b10c607ec2b0819715a2168c4bd880d057e07e41d2816912a606b42f485fd0c221904000824b83aa1d520b4c1f90cc2218c2b081fb12f620342d18ad1057e0e942fe864102d20e243188197065107e612a81f910c62b4425b856103f6168c406897b0cc2092a12ac18f0ea9092e12580ab134205a40808a690c79092e4318ad1096e15840fd85a3057e20344bd8661032e17a42fe829f0c4a18c43208699022a05a401b810108c907e62b081fb0c9607344a941638c961584431800302c607340fd85a303f22b4415f883302aa005c36c85f907fe0a44125831b04aa130a125c56110c607ec2d1864b02c607340fc8ad1057e20cc0aa85fd0c8219844bd837d02d307ec0cb81e5134205a4125437d90c62b44325800302c6073441981550ac207ec2d181f9032e0afc2fe83ff052218c41c4832988421a620b1c86302c6166c0c781a503c216345a9431b90c607ec2b08ad10b460e945e182bf0cc207ec2b0819706520ea434c416390c62b44252858f031e0c6c2c684af0fc612d40c7866103f615840cb821107ca2d9c4ef812b02c50c6e18d88630ac207ec2d18ad1057e1484330864b032e074c34c81f904122a5454b84950422078a194c43f096a105218dc8630ac207ec2d1839d0006172c18d83e906b2214c21380d715fe154a18dc00307fe163c0c7831b10c615840fd85a315a20afc330864b03a61ffc0fc815505220ea42fc431b8f720c443d442db81c2214a0b1c5f70cc21ee43ee89cd012e02641fb812909660b6a001c1630b1e063c325886303f615840cb8ad10b46129415f839d0dda26b421187af130e10a42548bc3096a1edc307862f0bea073441981a913be1ecc51e803f065200cc1358325008a01bc1be832d0636000c08a44298b1e108c2c687b48847163c0c788630ac207ec2d189ad039a07ec2b088630b460e9456882bf0cc2192c0cb883302aa17e41d4829f0d31105633089cd092a10521d4c3890b0604044d041638b1e063c330864b10c607ec2b0819707521ee43d7898715a2168c11a8653057e178c2fe85f90c8a190430781d3035200042b5887302c510561fb81e88753218c0fd856110821d2a12ac64b03f615840cb81d30ffe2a5432e418f84aa063c4318ad105c71634257429f82aa2c942104255827a1d620c7c13d05c6218c49a8255027a063c3ac80d90f5e166c1ae8375053e21dc39741839672060a12ac13d0eb2036449c81d1873e1d2a0c7c64b10c607ec2b08197031e16040e185a3075206a20c7c13d10c607ec2b084810eb20b8c2d180d9031e1f144bd858d132d063e431856103f612042d18ad1057e19843258197034a15fc52181c30ea601bc0d481f912f620340b9c5fd0bd219043088000827b065c2b08863126a201c3308215082a2d9c05582bf143216c40d281e1027a0dfc14883ff135504f64318935100e1294330821507ca04940e884150882)) (q (ReplayFast.packedGroup 6 0x1c6c2fb871d0cae162416b821d050e0a141ae89d700aa0cec1fc802509920a74006810d024a05041378323073a1d4c04a88250e990e3e2a788f4843b0ccc02882d90b0e162c2c2821c853b0d744ac829d064d0cce41680510ea6029c12b85870b1616140408743119a1d642da871b0e3e19843728301919a153c3a0874b0ea21d1446b849710a10bfe416825680a3022c02882d885af0d7419e813906660ce2028c08b04ae08d40288baf12b10b4e3cc85610eb90b365e78924856b1ad435d86e50be2259455b83010ea10a761668a4b0271064e2a685610e4e1d7c4b481928503163c3a4424786920a4a10ec7430eb2020416987590e9e1d0c1ae80810a96117c1388339067a0f0402a87050e3a195c37a857881a70fe45e6409381160fcc14e8085001d016e12382d70dca13c429481610a4e062c15a82ff0d161a3433e86010bc60a0404980e9043a016c069438b801a0c920a0c01d0b0e05021c1c8b30cb21b9455942d996c21d5a159c7c90ac21d8a14ac029004a2d5a12bc757046f15843a041f393521d320f5c7310f3e01745ea4085810a0a720ebc28504ad06b613c8928832702443ce8771073e163c3b0417f86da137a03ac33b102201d2020c7390f4e01043db41678e6a01043d941378a9e06d4028800d173e007c1618167169504d62c7854f0e721edc3e285510f4e16443a185bd04222adc19d89430ce1033656188f3105d028e1968134813f19541c78a0e809f013c2b28b751202013c2b2899c809f157402780a3013e09ac05285110ec502963948456813f21b409b80a30aba1d8c06687270b0e16143b8809f072e162c500875b1016075c37d409f8aba013c2c387690b0a1dc40668727026e138426b80a50ed6280404f81d70ae21bfc37b86e5108e2f041e88a41077503362ae80a30ec604dc02785870b1613e42ae80cd0b0a07cc3b8817f1015059e08b88f4826f013c1a1855d026e1d740518763076e0c8c13683570e4e0c94026801f028a16143b88a07008e03f40668567013e161c2c5876903e613e415582a710160fdc38d86610a9e088c47a81eb02a7045c58f414380aa275a09bc3430aca08c45dd40a3809e15742b283ff01460d4409b87f70dfa1d741188b32826f0d0c13581431411028e027809f0aba04dc0b3875f014609ac106814389c62052051c1930aba04dc04f804f02ce1d7405182d907060f141e387710b8a1dac17e85870ed20a9c5a7870102861adc248841301de06b20a1c2fd0dfe1c0437286b702a612aa051c55d013e013c09b8167138e027c027813702ce028c2ae8771039a15c437b88470b16124a051c55d013e013c09b81670eba064c2e2876b039a0a9c1548571014621d41d08142835b15941e38a8d15ea210a0c9c55d026e027c02781670ebe161c0d684a509c2135c1de820d0eba08dc1e28192846f15742c2876b0ed21dc450086ea841b09ac35141ad813e013c09b81670aba161c3b485af073a162c2c281ad0ee107ce3b88a0108ea2bda0d6c3c50aba1d6c2a7854d0926085438e871b0e4221d4330868f0d6e230c20681e3046e15c20b3c74704622ccc2c2858b134615c437b88470eb223843a14137826e059a0a1c6b3108a03ac37181430a5a12444e34167813e1c741e1816682871b8c3598845028614ba0b3c5850359053e2498770814724141a885ec809f156c05183b7073a027c1bf85850fae147c450855b0f7e2e8439086b7036a013c39986ef11f5028e2c2855b029e0a545d081f316661ccc0eb80a3094a027c2a7854b0fae086445088f70e3a1c6c32b88750bee06ec1158057041a0d642a384d30f9e27cc15582a9093e059c08286c2841b1ccc0eb86ef0ae1053e2ad8295174207cc599873303ae028c04f855d0ab2159426e84c7081e161405287cf0f7e1bbc3eb82a701e20f5c10c81e107be08f411f814f04190a5604f83c10ab607cc5d08b33065a028c1bf85850b56147c15985530676109c06b8b0483e7027c1bf855b0aca07cc2fd829483e715940f982958b0a2ee20f9cba11162156c3d0854f0a9a1ccc1d4892a828703ac54640a39742027c1bf855b0b0a1f5c05185fb02861efc1f1853d0f1e228442482948287027c1bf855b0b0a1f5c05185fb0f422e842c5877b10ca1ccc3828b170e39028e2ad85850fae161c3e78ba10b162ccc39983e306b21fd419181d702860f0419c827104a207cc2e880a303d107ce3e88a6114ea1c743e6887506c224dc3c741438ab6075c2c287d707fe027c2c387cf054e0aa43bd85590a9a1c1438e871b0e3e21d434786e5028607cc0fa8535072e005c34687d113e61aa41d6893707260bfc04b844e8287156c3bd87050e361a3c33087f5013e153c2a6838b02850f8e2ad87330b0a1f5c2c587bf0dde0f5a1c5c1e30716230a1ebc09f0ab61dec0eb82e18df623820a1c77b0a9e0b8204fc09f0b12050a170c7f503ca279438241438286156c3d88457013e15743b081430ab61ec4118858b0eee09ac3c585870b5e2c543da81b5035e013c0e1872f126e1bdc42382e113ce1eda170c58b13be17442f54143813e15742ad85890ec21ca43d8409f8ab21eec2ac856516ea0f941f1873d0ab61f5417083d7013e1a143cc83570b1e1fec1fa85b50e3a21d40a143f58b261f942c783f487cb0b841eb85590ab61f542c987e50aca163c5ba83e507eb) (q (ReplayFast.packedGroup 6 0x1792120c70f0e12195c42385b7038d08c653c875e822318244ed40c58e0617c437b880f042e031411e40c78a46044411d80c7048108ae1158a5c843f073410c821f114210142008a64843f1c7439188750be215b4204823c843b120c135836b060e2ea2064c7010d6e1bdc42380c883eb10b407b881a834b0e9c259859e80fb1d3c11882c106da174c2bf80d90eb206940fa807d043a0e741f7421d926a218c0f2407d843e08c40d2836d03ea01f43a4821d01b21d642b0819504321d34182874680fb0db42e9857b00fa1d94265423181b21d6410e836d048620dc1d78230848703643ac836d038a065410c883710b20e7449c42318eb208642cd85410ac21d24188831a843f1d3c06c8759043a12bc4038709108e1c3c364821f058214dc3a6421f8ea2237c4d2421d82fe03643ac856100e61d0c2cb80d90eb21584101836d0e9208741ce8935148a218c1ea81e50e8d087641b8758841f08644c241bb805a06ea0fac5d3148507960ca8219038a21620ebc9f10e4906e617b8195126a1c3c30484370ea1047e2c6852106d2052c0dc851b0af611ac31585bd023e0e220dcc47701020c7c44a8477095e28b204dc02f0152026a057c081121a0c7a03cc3230eae15ec4ee87570b0a16bc3ac87570af6016c1678a4b13061d1c057874a80b71d5c04585cf00b601e41db836d06460c9444f82c705c9016e3ab85cf06ee2d44242805b06f21d040f980d90eb2022c039898a80b71d5c06c8a3b0b9e0ddc2bf81c316a212142c48749051a1d641ff808b0b16161c3a188cd010206e43a3805b07821d3c3a9880b0e3a1d3432b86c9111609c419f80550af1016e2dc871b0e3e1c842fb87530ea21d343a78a9d0572129c02d872483732d1418883d50b721c6c2fb87530ea21d3415c800d139106b62ec89f483271bc44a388fd08fe10620c7c9e3082e0f9c1f5820f009d05e636386e1089a25c415e85e10cfd05a621786990bfe2814313828f0d8e1b84369816104861a244b882bd1782020a085c1790215056e31d88008017280c5b0800a8073166c01c414195722554387838d0c1104de006848c826b0f2c1e1812b85021d62093c74b024e0fc43ac41278e96163c3a483c30e8d044e58385a4821f07c45d140a38fae1f9c54987ec813f1e943d389e70ee9020e275889b15c60bec29486390489017623e850d02d2056a027ca9f043a256200bc0f112150036027875500ba022c3a9800d10f201742c385890b1616143ac81f3034a1d0c0458081051a153c3a687490ea2129c15582a71016085438e871b0d8219842fb8127104a04ac1fb81e503ea044c00b84490cf6091202ec00d10f20b62006c05d0eb2161412b800d0e8e028c006805d0eb203642c8874306ea16142c783430eae0294041858d0a9e15340fb8211021e1ebc1e4809f0aed043e3a1821103ee0dd437a83430a9e153443b872f0e6e0e7c1e189db0cae1a5448181b9065e11dc36840a58e561e2443b878c814701743ac85910b0a03642c7800d0a9a20b404182e915b61d1c05186dd00ba1d642c2800d0b220364416858f0b1a020c1748adb01021d0c2a680a3014a1cc43e184a9070502962a6805d0eb203642c2882d0b1e00342c8858d01060ba456d80a30e8602943a78135146102961a2805d0eb21614006859101b220b42c7858d01060ba456d80810a9a11dc41f84530b76129423488d704e227b43714083821a246c0a083450eae157c4df87bc80bb0174052808b0b0e020441688af0e3e1b9438d8661014a022c2d880830b161d0c2c3808106021d4a07cc5ad13fe0c92052c2ff00b9020e02e82ff00f30dd404583b70b9e28fc19188ad01062aa4523405d801a1d1c03c872500ba16c42a786f5136203e203cc72500f216242c98597021e02943e4410f8e86043c457871d0cae1bd44e7410f86da16c4040817f14de24fa03cc10f07960ffc006854d00f21cac1a488e90d2a1c7409b808b0b0e237209bc079021e0ffc052879880f3043c1ff85b1001a04dc0528078826f0d141e5854d0116161c2c580810e86088c2dc871d0e3e1c8434a86e50d6e298c1e6827f0ea6289c255410f801a1d1a052c00d04ae157c05280af81221c92052c5b10a9e15343df87310f1a1e7c1be805d069a1ebc37a8219162224ac2c981ad0cae2d243e1871d1406063a028c24705260d14395403983260aca006c00d04ae003419983ed007211dc0f94039866600341ae8039124a0b3458189590b5a290a006c333001a01441188729014a256422984770439014602880af0eb2163c06c858d0b221d0c087874b0ea61d3c09a875714621d1209ac6e110c61d443ab84a904d21692087c33306ba02bc3ac86f50b221d0c02880d90b1e003441f874b021e04d43f540c386ba030a057c5b1001a0ccc028835d026e030c2d8874f0e8a1d4c3a582fd0e4a1d5c1ae85d913c60ad40578b2b0d5904de0288753001a0ccc1ae854f0a8e249c37a81af003a08644e18137050e1d3c2ba86cb053a213a09bc35d0a8e249c00e85b1009e0a8c0eb8477173e04dc10f40af86ba02bc49282cd160625645d782ba853b015407c83c111e10a1e22a81b5043b2f5c49241418f32157c3c741258e0a18fc4eb410d8f92157c3df400d835e00342c282d8801b0b6402883330036070c3ac85870102162c3a188cd115e0e3c08b87210d6e) (ReplayFast.packedGroup 6 0x640b387a280331b240bf85950e961a542d88007133225dc00c402b86521e32013c74d0432007c38d859510c6201c013868f0e3a1b2400480070056165c0bf874900722d940af82648073165c1b686c9000e00242ca882d083e269412a402b8432007c38d8863100e009c38e86c90e82006600480070b2a20b443c8747017602441258019113a1cd2013c5b1000e00242ca85650586258c0bf812712a20a4c061401f8b6200240038595068216d4450896302fe049a00cc82d0e6d001e003874d0b2a16443ac800916fa006404587570b2a001c25780090b221d645a28219038216d200cc0330b22165400384af00122d143ac822f0e99001e1ae800704ce281c193803f0032162c416839d00761d5a00cc35d000e281c1ce8267064e1ba42ca8acd0b16164411a87570b2e1d64040874900322a4458283c113360fe40158b010262228438d81ef02ea1a3c25280ae8033001c133835d0dd20c9c56684550b2e162c503801917be007a00cc0270b2e21e437482350b16035c0718019003f01041df401996ee0b22003c009007221e4003882d003201ac01380e30516295a00cc35d080d001e01c8019169604cc0038009024607ba00cc01906ba007c1368041854e115a01dc88d0e81006601c85970e92162c3ab80090b221d6443c835d0b2a00643748925059a01ac0268011064a07e41ce80bf011e070c01d84a508a612043a98257032100ee004875906ba1654033896d056a1d8a01cc00706ba00242ca803916aa01a413f8327064a00ec00c83b3077216440698029027e08cc0f7403b80722d540da803916aa00ec1ae80090b161d5c15d803d80fa1d0201dc0390ff22d541ae89b5036a076a01cc35d001220a419e82ef10f20a2a003c35d0012001c01d803d04fe1752003c0b90b2e037400380df1051002600484a5125e00242ca84af0067162c3ab40098b2a00242cb8749006602042c585910eae1d6415a874a806716440208805002211dc004803306ba259c1da82ed066e01941fc80db036100ce02084770066026c22a82670e92022c3ab8591100a004400482f1052a045c085812108a6209c29888a50512009c57c806d00720cc405b81ee8073049c01c8241050d010602080c2813722044e54041813a00cc020808b171a1d5c04d859f0e1e16443ac847b0012195c0198b8d0b2a076c3a0874d10c206540f582170e8d0276019804101162e343ab809b0b3e1c24423847b00120dd44a7875915861d2a04dc04101161d5c00481d08083162c2cb8749008200243ab812700662e340f0874b0e8e0a1c1cf829306221c3c384866f0872180c33a87410726065430482030b52026c56a404180821d242c780090b2a16240d68033171a1d5c04085d9013a278c3708b5910c61d4c54f839d02c501062c88040813b1d2c516875280830bcc3ac8595010200243a583c50b66068c3a9400981b21d642ca8bad01020db40198041100a11dc50f81db00120bc445781170e3a195c42a8740808308e42cb874901b21d642ca8bad0102016c01981bb0e8d00ce2ca858b0eae010401980c28083129449784ae80670dfc02080d90eb220b437a858b175a1654040836d0eae0ae4450871d0e36195c3478033015e0e7404e80e102b2039c23b8a07116a045c06c8759043227bc0df40e780822eb43a9804101b21d640f085950b161d5c5d680810572228438d871f0dca1a3c05782190e3a1b04019837f073a027439185f10bee20b437a80e70e9a05cc3a8409d813a01045d6836d01b220b42ca8a0708ee0e2c59c818f030102be147890e813b010406c8bad0036072c438859508960db404e80df15220c9204ec04106da07bc085832308d611cc5b18b88806716540208bad01b20dfc41689b708fe00cc0e5818316721324015810b034100ce0208bad0ea6162c3ab859500822eb406c87590572228438d8863105a1bd41b6841f16c216841028219015e0e7404e80fd0e4617c438f86e50bee02040f080e70e9a1d4451c80330c8204b2073c52b047e0bd4073829a8573010406c8759105a0f041ea8159136e1d1a0acc74701c301045d6836d105a20a452b801b0a8e296c23b892701c2056422942b5878a0a4c4e840418e960104061c5970e9101061bf858b0b221d5c00585d9095a1d644168595078a010445080c30e3612bc1494041873e1654040812700820ad425487830f490ad602082930dc228b2159c7250c6e1d1a09cc35d05460c9c137825102710936205840d05fa25ba10bc695042d0906387865713221d64120882f032a23b210bc3110c6e18242188736815320d40ed857c813702a40178103049a17942ee86230c1a026c022821713190a9e168870684cb09942a6800d0ac20e441ea875e85470d7424e429b86da109205dc7c30f821e7c21b829a817302e405d89588527218c347839f12e60a3e2a6800d07210a1e4b985a104061d8a11ccbad05e6006a0ddca890e36218c403874083471c7c3728a2d0e9505ce09b843116322094223838705560404572812d02e618f2018c0310375051e10a8a99047218842f18147034509fe1ad8a248337066c2f24269862a18b202ec3070b96017204ec09d0715069e1018985032a069a0b5c19511c5016602c8600819f07c40cb86710cde180c33081a903c628740b580cf005e02a4435424783a6157444942438876)))) (q (q (ReplayFast.packedGroup 6 0xce00387570e861bd400e87490e9a157c0eb402b8b0e1634015882d0b2600ea015c019024e20b4013c7590dea2b1c013400b801600ac04580aa805700ac005803308ee096c4f140338016022c3a9800b0b0e002c01985c30eb200ac045882d050600742c48749078a016c2f986de80b728b43a684a70ea100ce015800b0116001c416828306ba166c00e80190e8616242c3874900f216141ce8759078a202c38f87210dca1adc516824d012a129c34d83530e6500ae0158746801700ac3a3803308ee002c00387570032016c3ac85d911fe1bd4032806705b2208c1ce8477153e164c5ac4067800e1d0c38787090cae211c09240658eb2001c00e87490e9a0e7c1e2855f0821016e416858f00661d2423b80418eae2d8401c403391a2002c019858f00771d2437a8757003a0e7c003874300721534006803b007b2adc392403b800e1d0c338866f0cae1a3c46c863f072100e63ab801d0dea001c0eb874280670064184402b805600e4019832d0b2600642c78759003a001c3a185890de602043ab85d90a4a12b438d871f10c61b9451680a1157100e6019858f0eb2001c416832d003a00643a18a030b2620142c4875715b602943348750806f1a541594033905a007401983490e4900ce003801d026a1d243a18725062223ba015c08b0017002c3ab401d80321d2a00bc74f0e8e163c3a483c3002e00741a2827900561d4c393808b05321d5a015c58f0e9203c4015875701161d4a015c345083900761e180070e861e543ae872b011607c41a480f10eae0b4c1cf890a802f163c3a483c3000e1d0c2c2875703ee0e7c49e872b05a60d2400b401b8e9e00643a5801b01160d74174848110c2001c3a18019003a076400fc2571469007600387430036022c3ab835d05d21d6410a81f7090221840e180190e4a03c4339801f0ea1006e015885f0b8e1d640458019003620b41ae80070e861d5c37a88cd033a0072015c35d000e1d0c0458757065a00640e1819d00121d64466801d803e2164257874d168a118a00dc08b065a00640038b8d003600242b9401b8116006400387430036217c2e38b908037001c3a1808b0eae000438d8655065a070c09280090eb10066003874301b21d641b6801b175a174c2bd857f038600740ec8019004e195c38e8705078202d43a483d50e8d009e003874313ae27bc3a3401d8036016c5d6803c8037016c06c8759000e1d0c45b801d0036009c41680d90eb20cb4003874306da1c9401585810386273c32b871d0db6151c5cf402b81b21d6423b8221053d007600d8027006600743a4802b0e8d00ce1b680070e86016c06c87590e8e1d0409e81e4803b20b41bf800701b2009c02d859b0dea00cc3d3801d0b3100ce00d836d000e1d0c06c87590a8e249c0a2819d105a1bd402d81f7042a009c3a3872517b2007442c823d047602043a8886301d203b40c4897b09520eec246402b86da134413683af140e182c00380a707c2164c0bd401b800e1d0c06c805b0eb200ac3a9802700361d1c5868741105a00ca015c05b01b21d640038743116e20b437a402780b603643ac80270056070c35c82630ea500ae01581af0ea60364003802b03b2009c3a1805b0eb200dc0198746806f00ac550802700b603643ac819304c500ce392874d139e28bc08e402b804e016c2cd80d9000e0a5a013c36d00b6107c402803c803b006406c875906c6001c3a1801b014e009c2a38927003a270c5cf84b908ee24940ce804f053a15d40d94027800e1d0c06c8759116e016a00cc5d310be05fc43d8bad000e1d0c02d80d90eb20d8c0ce822310b20064431839d0b360b6400388690e85007e04580070e86007c0e186f510c220b42408b90803f0d740458757000e1d0c3ac8223033a216409e801f105a1d0200fc0070e8606741ae822310b2218c5ec804f073a1c940458757000e1d0c55b88690cca0432004c58d0e8e1d142c2800880330d741928a9f00fe013a004c01901b2163c3a4874b0eae0e7c3ab8081000e1d0c3a8875305fa002200cc35d000e1d0c2c7874901b2067404585c705d21d5c42f8b45095e070c3a8874b05b21d143a6821103ee27c40eb839f10d229dc0a082eb12aa20b4088870f01de097401b87410c06179a004c4a90225001e0038747000e009c04587570056049c2ca8019088212bc2af800912ae007c01987590e96228c3a28aed0e3a0dc41ce86c1098100ce5918744803f001c013808b0eae00ac09385950032007c019858f0e9200e434989990e9500e622084af05261d2a019c01f04f216543ac8219133d00ae013801f000e165406c82c10eb21d1410c874704f2267a013c595003e0064220802b004e162c379402b81b2016c29b8758804f1654040874b0ea6007c2ca80090032255c2208007024e1d1c3a884d50b161d5c16c80d102560c4436a829308720e7c0b487110e121b8415482ab1546067c36981610cea12f4041401f80121d3a00cc0190b221d6200cc0330432007c38e871b0e46180c32b88630be200643a081950ac224d40e28203151e2b540ff81a7073a01c408c86cf022a20dc1348a0a8033009c2ca84af10f2086400f871d004e1654257882d0d9200240038019010200e405d8747024e00ac1a289748033165401384af105a001c0bf802b0b2e086400f871d0012009c2ca84af02fe1d2c41680070e92) (q (ReplayFast.packedGroup 6 0x2944051803d0b16297c4668041021e022e4508a29068101d62c38057000e25fc28881f316de1bdc42380cb0ee21f5c39f87e70f5a10c40ca834f025d015e03a85870b16022c031805701aa25fa045c5d1076e022c26b85ae81170d641db83230ba207a4128898280af001c52f806300ae15342ae87710e4e1d7c49583d512fd015e466800714be29442b686f90dee192c423880f038e16dc437897f14f2034c1ec875f0f4a1dd4048870d10aa27340f8860500ae041c2f240758016161c1db897f01b60d64191800704c200fc528858b14be2334045891915fa10941e080e10dee211c03a80dd029d03865288b6f0aba1d7449b872681bf1dc406ec0d90f0d01d61ac8341114202741e0807481b7001c52880630ae21bdc42380cb0eb103660f8810881ab1d6400d8743040e007a069c72d14f21cfa068c5710dee1a44158879b0f5a09d41e9897c817302e43ac40cd8ef227e4405408b858e022a04fc09f07aa29e438288210a0a1e02065c0cb07aa2282065c7a5178e1e9a05fc4dd072d02ee1e282488173216c4bf40b780022bc205ac2290c0102be1a18a09007502ae2c185f8815315b437c80a78b22000a03ec21d00fa2e9a033c763003a0d4403340a5846e0a1a050c54b041102761f38a6681370dfc1df409587c21d22049c3af0e9102460e4816a805300a40bb40038ab2000a047c5590bbd022e4e1830e810f2b3c0134085846e07f2041c45d041d02060e98b9280ff071455e407d86e60caa03cc36f0a8901b62868afa80d7035401b406987361d22033c92d0eb900160028a0c80cb00140724063800a219a02dc005010d0156002831c80a30014129404f800a2dfa020c00516d900f60028b3a807700143734039800a1f1a01bc0050fc500d600281dc806700143f4402b800a175a013c0050fdd008e0028796803f00143d4401d800a1db200dc0050e75006600287dc801700143aa400390c6163c3a481cf10821de40018762801315ac00086f8800f2ad4002c0050e82002c00d85610eae16243a480070e8607c40028a510016006c006854d0eb200244668a5f003a0f1447080cd16860e5438e871b0e4600d43a380970d2a198434785f103c60e444628a73020a10240ef8022801700240058005003a00642c787490ea6007c013802b0882201423b80a90b861d5c093839f08a6129414986b10e8a23e401b875e805700143a0800b000a002400387430032163c3a9801d14a208443a48a5f03e200ac4a2823b0e8e049c0f9874d0316062418885850eae2e941cf868112aa13cc21a82a48057001c3a1866f0002093a013c74f003f002c0028009000e1d0c00c858f0ea61d2400e845b0b0a1d5c3a08747024e15841cf831110ee24f401581b90e89006e0028019000e2e0a004c0070e86007c00d832d08b600243ac801904220d740028a5f0016294451a874110b219843a9893105ce1d1438e86cb0cae09dc13980ca803f1d3c013801f08820d741968005107e11dc0198749006e1d5c07c83ec806f001c3a181c503e208440028a5f001600742b08001073e27c453b86550cde2234447891d0ea603ac510810101fe04540db862d0c2a018a019c00b0032163c2c485d8803f007c013c0050e81007e00d8005000e297c3a181f1038a007c3a781f30e9a00cc5e8803f004e04e2019c01d0036002c00387430c9e19243728847101e04943ac858d01021d442538a2c804f00741ae801b064a0a8c193839d04de0a144d78a5700aa0f045a187590b0a047c3ab401f80161d4a00dc005004e217c0ed806f07fa006c179801f0b1e1d24127802b803a001452880070e86084452f81cf073e21043a0894914ee2234387802d01de1d3430187fd062e179a013c00500360bcc5288007003e163c3a4836714be002c00e80190b861d5c01c8741039e0e7c5118753010a00fc3a7874d064e10bc0a4401f80360d9c00580050032007c430867903b602145c6401f8036001424285851719006e0028019000e1d0c51a801b090a07ca00dc0070e8600640028a350016278c2ec809303e5005e0f98a348017002c00b85c7000a026a00bc08b000e1d0c0028019003d002e00c800b01160014003801f0e85002e591800b06ba0dd400280170039002e0458757003a163c3a4839f1646001400381cf05d22c6c00d858d095e169c38787fd06221d1a002c82d003200740058005004e1d5c015801b000e1d0c019858f0e920e7c0938009136600dc02886a10d260e440068a168067002c002802b003600ea015c0270eae007400c80070e8600ac3ac85d90066217c0e1819d17b200f2019c03b0057002c3a78027001600143ab801d0b1e1d241cf8019000e1d0c004832d026a029449e8ada804f16142c48749000a002c045801d0eb21d4c1e2802703aa013c35787250e8a0e74251400590f2002c3a7802b000a1d22015c02b0032001c3a1858f0b121d641b8875708de12bc0e188cd00b6067442c875110c613ec09b8ab8800b001c3a1819d06fe002c0158b45051a007437a874d0e4a1d44108803301021d4c253881d02320104032825f02d20c5c18c800502f219ec35f85f7088a09144f54065894e00ac04080070e86084409b84028067022c019405b803a00640038757024e00ec2c7874916460e7c3a38311006e1a843878391001a208a01bc037003900ee00c8127004d) (ReplayFast.packedGroup 6 0x211c2f88031157100f606f803d019a00243c3403d8026037c01e80d1017a03840cb856b0df21bdc330884701ca010452782250e0a0e3404c804d0c0900f60e780130052037c2a9803f14be23340d48a230c921944423865f11420e141c08b670aae020c3be4021805201f405a40138186004a00ac01f0b3a006a009c015004e00743a180010caa1d64009801b005200844e7801e8043009c00e8743000219541ac814300cd004e00980b5004200a200ac0c30eb2004c01483ff016a037c00a80d90eb600f40e78215100a0084031856d13121be438182ad10c617c40428157057e0a4201ec0b508ea0ffc06f832d00be0244393803d0ada1bdc423880f0eb6297c11188e30455005629080df002a01a40148013016a073c01080770127018c59e898880ef201405a40218042277a034c02900d202f40f88197173200fc049855280d300a400980b508ea024404a80df119a027c1a1894d00ce13640498a5b00d201dc13d409186ca24ec19b80668063055c56b8a968027002c06f8013019a1dc42b586f90002030c3c34013818600a405a807d07fe110429080df012215ac37c86f70e06218c33088470be2004c06c875b0ebe1d740e780850b420f7410a834b14ca0afc15681470475004e00a8031091e1be4000877d00261dd2048c0290126154c01f874100e6073c52f810881171e6c3d687870696000454240318df21bfc00088190efa1dcc3ba83b1113a1dfa014c02900721d640188027073e007405a809b08b6110406f8091126900c601480390eb2007401880b8805300a43e580cf0ec6011604e866a805303ac04d80b5100a00a406687710f3600ae1cf8351113100a605a809b100a03ac06f802901960d442b680450ded00a605a809b100a03ac015847508b61484045850f00520b542748b3d0569022e1cf83c501be269c2b680c90df2218c149893501161d7a075c0df146a02e606187428137026c0054031804e000410a871b111200c204dc0df146a026c06687cb0ee2080c162839f0aa9026e04d874a813b21d404e409b81be28d405c856b0dee211c2ca809b01a2231c06d409b8dee211c37c886310ea037c45080eb01da026c3b340ed81be1be443181a50dee211c37f8819086e13ec56b845f11da11844c3869702da0be2075ca4d0ed102e606f80bd039e02e43bc409b930e1f6434b81a5013617d2074c35f0dd22afa05ac07b001500c64c08027032e000440582150e0a195433782df0bb60dec01886168137260428085b30b6a0f3c05a400d801a026a073c00d13f5021e006808681cb00345cb404f801a013a070c00d15b1037e006825681bb00341cc40db801a1f92015c00d0055009e006802681b300343b740d5801a1cf2069c00d0fd5034600687de819f00343e440cd801a1fca065c00d0f3102fe00687aa817b00343c2401390c624d440382bf00021a3c32586f70e0621d442386910be218741ed83dd0436200430086870d3a1a7c31484c300262b240aa83ab01e606ac1a782ae81771be433540b9843e0b1200bc00d15b22b5c00b40ab86962aea021c64b147a010c055407b801a01cc03d874105b215ac37c886305c6201a051c6f9032a1a6200bc00d0f0a2b6400b408f89760e8c047409f8ada21d430e409d8432054204bc00d13f62ec200ac00d0f0a2b640cb81f1048e202c382886f019e1424283823d02ca0c34321818d002600540ff8683028d024638787150c0617c410c81a681171bdc18883d5119e05c203dc759001a1d0416c807300eb15ac43a8a4c80e700343ab4067812a0cea02fc09506c1015e3e08a3d0f8501360c282430d31005e0cb81f1066a1ffa006c00b0b0a162c00b87590aba00345b54045878a17ca017c1990335005e00b802f09ae001c00681cd0ee21d8c033858b0eb60b844bf402f805e001c00681cd0eb2161c2c587db0e821574039804d0ef100be00b880511aa001c00681cd002e11043ac85870b16015c10a805f0aba065c0f8807501721c7438d87230c0621d433085f10ffe06a40ff8355143a078c1008101022a00bc3188613008901d644980cc80bf001c00681cd0eba1d8c1a886fb0171015e3bc875b0efe1e042ae84ed009b02ec4bf4041812e084a00bc585000e162c3a1800d002d00f63ae83570e4d00362c283b700ae0dbc006803d0ba20c1c0fa403d8b0e002c02b83b7007a191c006803f012100f60058759001a14442c3800714a207cc2c5897f1126027a006c00d00ae0dbc1db8325009a02fa006c00b0b0e015c1db805f0c8e00fc0038a510b16297c06f8057076e162c466800714be017c48982590c8e00fc528803d08da09b402380410e3a1c6c32b88750bee15ac2a5800d0aba1da4500882f02a61282020c36f11420d041e0809d061601ec19d403d94be294401e80d90081017e2c3805e80c323b4118405f800e294403a87710f361fb43f387ad0aba15a40ca834b0df21bdc330880f00c2162c466897f0f0e29b418988c901a207c421f805f025101d60038a5112fe032c38e88750ae215ac2ae8af280af0edc02b836b00ea174418382b7085a02f4192407580ae001c1db807500aa1d6400d8033003a028c00f8587000e08340f986a304b229442c5808b0a720102051c01d032a006c38c86570e3a29842c3803680eb015c1db807504c200fc2c38091800e08340f986a304b2))) (q (ReplayFast.packedGroup 5 0x2606880b301a50016528800b000a0a0405a800d001e0024286806d14aa045c138805d0026032c05f83110022035432d80868023003400780110011004e00280b500ba16440e78093002302d401a80108013003c002800d0e82163414080b501be002405f80db032a034421b8a6d00fa032a004c0050b22003405a800f0e82037c009807d0011004e2b686f900021d0a004c0090061003e0398005001a02d4007850d08ea01b428788bb05b6220a007c005001a172c2c883e9001e08b400283e9016a01f41ac80530671003e006800507d2172c2c8822d06ca02d403e8339051611b41ce82270e8500360028281016a037c006850d14aa09c400789a70ada1bdc3488013017e0d1c067401381be269c054400f816a0014006806d022e037c45e800f007615b437c86f7101e004c2c880dc8027029c002400f801a02d4002850d14aa11d419b862b117a0d7c0a58025117e03ec023805a801b00143a0858d0502037c00689a70ada1be4007819511320e7c3cf831100ad003e14080bf01b603441888437014500360398013000a1d042c68281016a037c007800d002a00ec2b686f90dfe1bdc4318819101e005c4ea87c0802f218c0ca80a501be082c0f684b3096a005c08d8043023225c40de84fd00b10036241835b04fe09ac10680c105420c0c006401380e601bc00287410b1a0a0405a8013002a005c3c8802b0f81005e06f87170df2218c32580a5041606545e18a3d0c1e14fc03f40158f860e7c00a40138906004a00ac06b1131004e13580e8800b005c05a8005002600a44028035002200543ac4011900a00440104015807a009c00a801c807b018c06f8b9b0dee21d4423880f00c2293404b4021807a03d4010403d88ea0dbc04680f7104d0086402801106de11d4413802101c601e2018ca530ee5005e05a800500520d6400b83eb0676035c010c47513be00c429d401788ea0d644a6850f167e277c27384db009207e2002c00b0eb2001400b80d90ece23b433586f7108e2b5c2ca8768802f01140394005802600a405a8017004e00743ac8743032e00040fd866f0e3608543828a41101629e41bd864d0a8608ec0a68005003e00fc0568187061a17d426281f902ba0e8c5da40178026037c01080cd01b2034405e856b0df21bdc3258661108e089452780171482056a010c021073a073c16240318772209a010c01301be008401880410ee21d9c3ae803d0ebd0106020808b0199010602080d1017e032c1a5856f157501060208001017501063be87750ee600f605588eb0ad100c600980b50882148406f803d0ee203643b3875b042a19ac19086f90dee1c0c15683a310c6) (q (ReplayFast.packedGroup 4 0x80c00280df0fda1e9c3ca8281032a0c441a5856d11321be437b80c507460e94431864b0d32203c348858d15aa028408187e1087a0b72001c0030b2200360048758800700140e680090912297c10180028013003406185b1039a001406f856b001221d4165400d8b6223340e680df0ad621d40a840098406073406f856b058a1be437b8703074a218c42385f1101a141c1e8800c8003002c03980010b220022000ca5101be004c000877d161215aa000c01314be00243a0820314a20004001c9d3058a020437c839d007e154c001400180121d0410181cd00f60a0406f89d3011e0b1437c86ff0e060e94431800100061c2c40c85f1101a1dd400885f9062209f40178081009a00fc016841b0cda1dca004c00501be003c0048027003a014401980190eb2013c2788055041e022405b85b51596045c01b874300e20e7400d813b13b1004e0028752802320e406380b10bc5003e00280df0eb20024013801d00a200cc00c804f09e2294402a85490b6a2b2c01f8071073a006c3238005006613c401c802700a2007406f801f00ca079c46d891100461c6c3908723073a003c43186b70be202bc00d817d100d00263ac81cd0022001406f80e7001100463ac81cd0022037c03a4011800a037c3b388ed01661daa007c39d14290036158808f1025) (ReplayFast.packedGroup 1 0x1c005874100e6003400081cd01be15ac37c8863009605ba000c0090006073403d8001100a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h20 h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u27 := (R (R (R Z4033 u20 20) u84 84) u91 91)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1493 32),Z2436,Z3382⟩,⟨Z559,(R Z1768 u3 3),Z2684,Z3651⟩,⟨(R u1 Z798 1),Z2043,Z2820,Z3863⟩,⟨(R u71 Z1155 71),Z2277,(R (R Z3102 u122 122) u123 123),Z4086⟩⟩,⟨⟨(R u7 Z295 7),(R u27 Z1546 27),Z2477,Z3443⟩,⟨(R Z627 u69 69),Z1851,(R Z2726 u61 61),Z3737⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R u106 Z2161 106),Z2859,Z3885⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2333,(R (R Z3180 u61 61) u64 64),Z4125⟩⟩,⟨⟨Z424,(R (R u32 Z1613 32) u64 64),Z2541,Z3524⟩,⟨(R u70 Z677 70),Z1926,Z2771,Z3778⟩,⟨(R Z1054 u69 69),(R (R Z2222 u105 105) u123 123),Z2904,(R (R Z4032 u20 20) u84 84)⟩,⟨(R (R u27 Z1348 27) u59 59),Z2382,(R Z3262 u123 123),Z4141⟩⟩,⟨⟨(R u27 Z493 27),(R (R Z1715 u2 2) u42 42),(R (R Z2616 u52 52) u59 59),Z3591⟩,⟨(R u71 Z729 71),(R u71 Z1988 71),Z2796,Z3827⟩,⟨(R u7 Z1116 7),Z2254,(R u57 Z2953 57),Z4054⟩,⟨Z1428,Z2409,Z3319,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1499,Z2448,Z3388⟩,⟨Z575,(R Z1794 u67 67),(R Z2695 u84 84),Z3675⟩,⟨(R u1 Z811 1),(R Z2059 u72 72),Z2829,Z3873⟩,⟨(R u32 Z1172 32),Z2283,(R u125 (R u121 Z3137 121) 125),Z4103⟩⟩,⟨⟨(R u71 Z313 71),(R u27 Z1552 27),Z2485,Z3469⟩,⟨(R u6 Z638 6),Z1866,Z2755,Z3749⟩,⟨Z1019,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z2881 u52 52) u64 64),Z4018⟩,⟨Z1292,Z2345,(R Z3184 u64 64),Z4129⟩⟩,⟨⟨(R u106 Z454 106),(R u1 Z1655 1),(R Z2564 u52 52),Z3563⟩,⟨(R u7 Z695 7),(R u70 Z1946 70),Z2782,Z3787⟩,⟨(R u6 Z1063 6),Z2230,Z2910,(R (R Z4039 u20 20) u84 84)⟩,⟨(R u27 Z1379 27),Z2387,Z3296,Z4145⟩⟩,⟨⟨Z513,(R u106 Z1730 106),(R (R Z2641 u113 113) u123 123),Z3602⟩,⟨(R u32 Z745 32),(R u71 Z1997 71),Z2806,Z3833⟩,⟨(R u7 Z1124 7),Z2259,(R (R (R Z3073 u52 52) u59 59) u64 64),Z4058⟩,⟨(R Z1453 u61 61),Z2414,Z3327,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u32 (R u27 Z1535 27) 32),(R Z2460 u64 64),Z3417⟩,⟨Z580,(R Z1820 u52 52),Z2703,Z3716⟩,⟨Z863,(R u57 Z2076 57),Z2839,Z3877⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R Z2297 u61 61),(R u125 (R u121 Z3144 121) 125),Z4107⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1583 u91 91) u96 96),(R u57 Z2493 57),Z3495⟩,⟨(R u6 Z648 6),(R Z1900 u69 69),Z2760,Z3759⟩,⟨Z1032,(R Z2193 u59 59),Z2887,Z4024⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R u106 Z2361 106),Z3211,Z4133⟩⟩,⟨⟨(R u106 Z466 106),(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122),Z3570⟩,⟨(R u7 Z706 7),(R u70 Z1951 70),Z2786,Z3803⟩,⟨(R u6 Z1073 6),Z2240,(R u57 Z2926 57),(R (R Z4043 u20 20) u84 84)⟩,⟨(R u32 Z1387 32),Z2392,Z3304,Z4149⟩⟩,⟨⟨Z528,Z1746,(R Z2645 u123 123),Z3616⟩,⟨(R u32 Z758 32),(R u71 Z2003 71),Z2811,Z3840⟩,⟨(R u7 Z1130 7),(R u106 Z2263 106),(R (R (R Z3077 u52 52) u59 59) u64 64),Z4062⟩,⟨(R u32 Z1482 32),Z2419,Z3339,Z4166⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u32 (R u27 Z1541 27) 32),Z2466,Z3432⟩,⟨Z599,Z1837,Z2712,Z3722⟩,⟨(R u27 Z913 27),(R u57 Z2083 57),Z2849,Z3881⟩,⟨(R u57 Z1225 57),(R u125 Z2316 125),(R u125 Z3155 125),Z4111⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1601 32),(R u57 Z2502 57),Z3517⟩,⟨(R u70 Z664 70),(R u6 Z1918 6),Z2765,Z3763⟩,⟨Z1043,(R (R Z2217 u105 105) u123 123),Z2897,Z4028⟩,⟨(R (R u27 Z1344 27) u59 59),(R u106 Z2368 106),(R (R Z3237 u59 59) u61 61),Z4137⟩⟩,⟨⟨(R u27 Z480 27),Z1693,(R (R Z2593 u82 82) u122 122),Z3577⟩,⟨(R u71 Z720 71),(R u7 Z1973 7),Z2791,Z3817⟩,⟨(R u70 Z1093 70),(R u106 Z2250 106),(R u57 Z2947 57),(R (R Z4047 u20 20) u84 84)⟩,⟨Z1417,Z2398,(R Z3314 u96 96),Z4153⟩⟩,⟨⟨Z550,Z1754,Z2676,Z3632⟩,⟨(R (R Z786 u72 72) u96 96),Z2023,Z2815,Z3859⟩,⟨(R u71 Z1148 71),Z2268,Z3098,Z4082⟩,⟨Z1487,Z2432,Z3375,Z1487⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 Z1494 32),Z2437,Z3384⟩,⟨Z565,Z1780,Z2685,Z3656⟩,⟨(R u1 Z802 1),Z2049,Z2821,Z3864⟩,⟨(R u71 Z1156 71),Z2278,(R Z3104 u122 122),Z4087⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u27 Z1547 27),Z2482,Z3445⟩,⟨(R Z628 u69 69),Z1852,(R Z2749 u113 113),Z3739⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2863,Z3886⟩,⟨(R u57 Z1235 57),Z2337,(R (R Z3181 u61 61) u64 64),Z4126⟩⟩,⟨⟨Z433,(R u1 Z1644 1),Z2548,Z3545⟩,⟨(R u7 Z688 7),(R u70 Z1935 70),Z2776,Z3780⟩,⟨(R Z1056 u69 69),Z2223,Z2906,(R (R Z4034 u20 20) u84 84)⟩,⟨Z1375,Z2383,Z3291,Z4142⟩⟩,⟨⟨(R Z496 u3 3),(R u106 Z1721 106),(R (R Z2618 u52 52) u59 59),Z3593⟩,⟨(R u71 Z730 71),(R u71 Z1991 71),Z2797,Z3828⟩,⟨(R u7 Z1118 7),Z2255,(R u57 Z2955 57),Z4055⟩,⟨(R Z1450 u61 61),Z2410,Z3320,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1500,(R Z2456 u64 64),Z3390⟩,⟨Z577,(R Z1795 u67 67),(R Z2696 u84 84),Z3689⟩,⟨(R u65 Z830 65),(R Z2060 u72 72),Z2833,Z3874⟩,⟨(R u32 Z1178 32),Z2285,(R u125 (R u121 Z3138 121) 125),Z4104⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u27 Z1553 27),Z2486,Z3473⟩,⟨(R u6 Z642 6),Z1869,Z2756,Z3756⟩,⟨Z1022,(R (R u106 Z2169 106) u122 122),(R Z2883 u64 64),Z4020⟩,⟨Z1293,(R Z2351 u42 42),(R u125 Z3186 125),Z4130⟩⟩,⟨⟨(R u106 Z457 106),(R u1 Z1656 1),(R Z2565 u52 52),Z3564⟩,⟨(R u7 Z697 7),(R u70 Z1947 70),Z2783,Z3789⟩,⟨(R u6 Z1067 6),Z2231,(R u57 Z2916 57),(R (R Z4040 u20 20) u84 84)⟩,⟨(R u32 (R u27 Z1381 27) 32),Z2388,Z3298,Z4146⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u106 Z1733 106),(R (R Z2642 u113 113) u123 123),Z3613⟩,⟨(R u32 Z749 32),(R u71 Z1999 71),Z2807,Z3835⟩,⟨(R u7 Z1126 7),(R u106 Z2260 106),(R (R (R Z3074 u52 52) u59 59) u64 64),Z4059⟩,⟨(R Z1454 u61 61),Z2415,Z3328,Z4163⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z1537 32),(R Z2461 u64 64),Z3418⟩,⟨Z584,Z1828,Z2704,Z3718⟩,⟨(R (R Z866 u2 2) u20 20),(R u57 Z2078 57),Z2840,Z3878⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),(R Z2299 u61 61),(R u125 (R u121 Z3148 121) 125),Z4108⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1585 u91 91) u96 96),(R u57 Z2496 57),Z3498⟩,⟨(R u6 Z651 6),(R Z1901 u69 69),Z2761,Z3760⟩,⟨Z1035,(R Z2194 u59 59),Z2891,Z4025⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2362 106),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4134⟩⟩,⟨⟨(R Z468 u66 66),(R u65 Z1673 65),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3572⟩,⟨Z709,Z1958,Z2787,Z3806⟩,⟨(R u6 Z1074 6),Z2241,(R u57 Z2927 57),(R (R Z4044 u20 20) u84 84)⟩,⟨(R u32 Z1388 32),Z2393,Z3307,Z4150⟩⟩,⟨⟨Z530,Z1749,(R (R Z2646 u113 113) u123 123),Z3619⟩,⟨(R Z761 u8 8),(R u71 Z2004 71),Z2812,Z3841⟩,⟨(R u71 Z1142 71),(R u106 Z2264 106),Z3095,Z4078⟩,⟨(R u32 Z1483 32),Z2421,Z3341,Z4167⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1543 32),Z2467,Z3434⟩,⟨(R Z601 u5 5),Z1839,Z2716,Z3724⟩,⟨(R u27 Z916 27),(R Z2086 u42 42),Z2850,Z3882⟩,⟨(R u57 Z1226 57),(R Z2324 u105 105),Z3158,Z4112⟩⟩,⟨⟨(R u65 Z399 65),(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57),Z3519⟩,⟨(R u70 Z668 70),(R u6 Z1920 6),Z2767,Z3764⟩,⟨Z1048,(R (R Z2219 u105 105) u123 123),Z2899,Z4029⟩,⟨(R (R u27 Z1345 27) u59 59),(R u106 Z2372 106),(R u125 Z3239 125),Z4138⟩⟩,⟨⟨Z481,Z1694,Z2594,Z3578⟩,⟨(R u71 Z721 71),(R u7 Z1974 7),Z2792,Z3823⟩,⟨(R u70 Z1099 70),(R u106 Z2251 106),(R u57 Z2948 57),Z4049⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2399,(R Z3315 u96 96),Z4154⟩⟩,⟨⟨Z554,Z1757,Z2678,Z3641⟩,⟨(R (R Z789 u72 72) u96 96),Z2025,Z2817,Z3860⟩,⟨(R u71 Z1150 71),Z2269,(R (R Z3099 u122 122) u123 123),Z4083⟩,⟨Z1488,Z2433,Z3376,Z1488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1496 32),Z2439,Z3385⟩,⟨Z567,Z1786,Z2687,Z3661⟩,⟨(R u1 Z804 1),Z2051,Z2823,Z3866⟩,⟨Z1158,Z2280,(R u125 (R u121 Z3132 121) 125),Z4088⟩⟩,⟨⟨(R u71 Z311 71),Z1549,Z2483,Z3446⟩,⟨Z633,Z1854,Z2753,Z3743⟩,⟨Z1004,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2875,(R (R Z4015 u20 20) u84 84)⟩,⟨Z1269,Z2339,(R (R Z3182 u61 61) u64 64),Z4127⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u1 Z1647 1),(R Z2562 u52 52),Z3546⟩,⟨(R u7 Z691 7),(R u70 Z1938 70),Z2780,Z3784⟩,⟨Z1057,Z2228,Z2907,(R (R Z4036 u20 20) u84 84)⟩,⟨(R u32 (R u27 Z1376 27) 32),Z2385,Z3292,Z4143⟩⟩,⟨⟨Z504,(R u106 Z1724 106),Z2627,Z3595⟩,⟨(R u71 Z732 71),(R u71 Z1993 71),Z2800,Z3829⟩,⟨(R u7 Z1120 7),Z2256,Z3052,Z4056⟩,⟨(R Z1451 u61 61),Z2412,Z3321,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1506,(R Z2458 u64 64),Z3412⟩,⟨Z578,Z1799,(R Z2699 u84 84),Z3690⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R Z2061 u72 72),Z2837,Z3875⟩,⟨(R (R Z1186 u8 8) u20 20),Z2289,(R u125 (R u121 Z3142 121) 125),Z4105⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1581 u91 91) u96 96),Z2487,Z3488⟩,⟨(R u6 Z644 6),(R Z1874 u5 5),Z2757,Z3757⟩,⟨(R Z1025 u5 5),Z2170,(R (R Z2884 u52 52) u64 64),Z4022⟩,⟨Z1294,(R Z2355 u42 42),(R u125 Z3187 125),Z4131⟩⟩,⟨⟨(R u106 Z460 106),(R u1 Z1659 1),(R Z2567 u52 52),Z3566⟩,⟨(R u7 Z700 7),(R u70 Z1949 70),Z2784,Z3791⟩,⟨(R u6 Z1069 6),Z2232,(R u57 Z2917 57),(R (R Z4041 u20 20) u84 84)⟩,⟨(R u32 (R u27 Z1382 27) 32),Z2389,Z3301,Z4147⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u106 Z1736 106),(R Z2643 u113 113),Z3614⟩,⟨(R u32 Z751 32),(R u71 Z2000 71),Z2808,Z3837⟩,⟨(R u7 Z1127 7),(R u106 Z2261 106),(R (R Z3075 u59 59) u64 64),Z4060⟩,⟨(R u125 Z1469 125),Z2416,Z3333,Z4164⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u32 Z1538 32),Z2462,Z3422⟩,⟨Z590,Z1830,Z2707,Z3719⟩,⟨(R (R Z868 u2 2) u20 20),(R u57 Z2080 57),Z2841,Z3879⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z2302 u61 61),(R u125 (R u121 Z3149 121) 125),Z4109⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1589 32),(R u57 Z2497 57),Z3500⟩,⟨(R u6 Z653 6),(R u6 Z1909 6),Z2762,Z3761⟩,⟨Z1037,(R Z2195 u59 59),Z2893,Z4026⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2366 106),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4135⟩⟩,⟨⟨Z474,(R u65 Z1679 65),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3574⟩,⟨(R u71 Z714 71),(R u7 Z1965 7),Z2788,Z3811⟩,⟨(R u6 Z1076 6),Z2242,(R u57 Z2928 57),(R (R Z4045 u20 20) u84 84)⟩,⟨Z1391,Z2394,(R Z3312 u96 96),Z4151⟩⟩,⟨⟨Z540,Z1751,Z2674,Z3620⟩,⟨Z772,Z2011,Z2813,Z3854⟩,⟨(R u71 Z1144 71),(R u106 Z2265 106),Z3096,Z4080⟩,⟨(R u32 Z1484 32),Z2425,Z3372,(R u32 Z1484 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u32 Z1544 32),Z2469,Z3439⟩,⟨(R Z602 u5 5),Z1849,(R Z2721 u61 61),Z3733⟩,⟨(R (R Z921 u3 3) u20 20),(R u106 Z2154 106),Z2855,Z3883⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2329,Z3178,Z4123⟩⟩,⟨⟨(R u65 Z405 65),(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57),Z3521⟩,⟨(R u70 Z670 70),(R u6 Z1923 6),Z2768,Z3775⟩,⟨(R Z1051 u69 69),(R (R Z2220 u105 105) u123 123),Z2902,Z4030⟩,⟨(R (R u27 Z1346 27) u59 59),(R u106 Z2374 106),(R u125 Z3240 125),Z4139⟩⟩,⟨⟨(R u27 Z484 27),Z1696,Z2607,Z3579⟩,⟨(R u71 Z723 71),(R u7 Z1976 7),Z2793,Z3824⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2252 106),(R u57 Z2950 57),Z4051⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2401,Z3317,Z4155⟩⟩,⟨⟨Z555,Z1760,Z2679,Z3642⟩,⟨Z792,Z2028,Z2818,Z3861⟩,⟨(R u71 Z1152 71),Z2274,(R (R Z3100 u122 122) u123 123),Z4084⟩,⟨Z1490,Z2434,Z3378,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1497 32),Z2442,Z3386⟩,⟨Z574,Z1789,Z2690,Z3663⟩,⟨(R u1 Z806 1),Z2054,Z2824,Z3868⟩,⟨Z1163,Z2281,(R u125 (R u121 Z3136 121) 125),Z4089⟩⟩,⟨⟨(R u71 Z312 71),Z1550,Z2484,Z3465⟩,⟨(R u6 Z635 6),Z1860,Z2754,Z3746⟩,⟨Z1013,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z2880 u52 52) u64 64),Z4016⟩,⟨Z1291,Z2343,(R Z3183 u61 61),Z4128⟩⟩,⟨⟨(R u106 Z451 106),(R u1 Z1653 1),(R Z2563 u52 52),Z3550⟩,⟨(R u7 Z694 7),(R u70 Z1944 70),Z2781,Z3786⟩,⟨(R u6 Z1060 6),Z2229,Z2908,(R (R Z4038 u20 20) u84 84)⟩,⟨(R u27 Z1378 27),Z2386,Z3295,Z4144⟩⟩,⟨⟨Z507,(R u106 Z1727 106),Z2630,Z3596⟩,⟨Z739,(R u71 Z1994 71),Z2801,Z3830⟩,⟨(R u7 Z1122 7),Z2257,Z3068,Z4057⟩,⟨(R Z1452 u61 61),Z2413,Z3323,Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1534,(R Z2459 u64 64),Z3415⟩,⟨Z579,Z1800,Z2700,Z3697⟩,⟨Z854,(R Z2063 u72 72),Z2838,Z3876⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2291,(R u125 (R u121 Z3143 121) 125),Z4106⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1582 u91 91) u96 96),(R u57 Z2490 57),Z3491⟩,⟨(R u6 Z647 6),(R Z1875 u5 5),Z2758,Z3758⟩,⟨(R Z1027 u5 5),(R Z2191 u59 59),(R (R Z2885 u52 52) u64 64),Z4023⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u106 Z2356 106),(R (R Z3210 u94 94) u122 122),Z4132⟩⟩,⟨⟨(R u106 Z463 106),Z1661,Z2579,Z3568⟩,⟨(R u7 Z701 7),(R u70 Z1950 70),Z2785,Z3792⟩,⟨(R u6 Z1071 6),Z2233,(R u57 Z2918 57),(R (R Z4042 u20 20) u84 84)⟩,⟨(R u27 Z1385 27),Z2390,Z3302,Z4148⟩⟩,⟨⟨Z527,(R Z1742 u66 66),(R (R Z2644 u113 113) u123 123),Z3615⟩,⟨(R u32 Z755 32),(R u71 Z2002 71),Z2809,Z3839⟩,⟨(R u7 Z1129 7),(R u106 Z2262 106),(R (R Z3076 u52 52) u59 59),Z4061⟩,⟨(R (R Z1475 u89 89) u94 94),Z2418,Z3335,Z4165⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 (R u27 Z1540 27) 32),Z2464,Z3425⟩,⟨Z596,Z1831,Z2710,Z3721⟩,⟨Z898,(R u57 Z2081 57),Z2845,Z3880⟩,⟨(R u57 Z1223 57),(R u125 Z2305 125),(R u125 (R u121 Z3150 121) 125),Z4110⟩⟩,⟨⟨(R u1 Z386 1),(R u32 Z1599 32),(R u57 Z2499 57),Z3505⟩,⟨(R u70 Z661 70),(R u6 Z1912 6),Z2764,Z3762⟩,⟨Z1041,Z2214,Z2896,Z4027⟩,⟨(R u27 Z1343 27),(R u106 Z2367 106),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4136⟩⟩,⟨⟨(R u27 Z477 27),(R (R Z1687 u105 105) u113 113),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3575⟩,⟨(R u71 Z717 71),(R u7 Z1971 7),Z2790,Z3816⟩,⟨(R u6 Z1077 6),Z2243,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R Z4046 u20 20) u84 84)⟩,⟨(R u32 Z1394 32),Z2396,(R Z3313 u96 96),Z4152⟩⟩,⟨⟨Z543,Z1752,Z2675,Z3627⟩,⟨Z778,Z2016,Z2814,Z3858⟩,⟨(R u71 Z1146 71),Z2266,Z3097,Z4081⟩,⟨(R u32 Z1485 32),Z2427,Z3373,(R u32 Z1485 32)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u27 Z1545 27),Z2475,Z3441⟩,⟨Z610,Z1850,(R Z2722 u61 61),Z3735⟩,⟨Z937,(R u106 Z2158 106),Z2856,Z3884⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2332,(R (R Z3179 u61 61) u64 64),Z4124⟩⟩,⟨⟨Z421,(R (R u32 Z1612 32) u64 64),(R u57 Z2506 57),Z3522⟩,⟨(R u70 Z674 70),(R u6 Z1925 6),Z2770,Z3776⟩,⟨(R Z1053 u69 69),(R Z2221 u123 123),Z2903,Z4031⟩,⟨(R (R u27 Z1347 27) u59 59),Z2379,(R u125 Z3251 125),Z4140⟩⟩,⟨⟨(R u27 Z490 27),Z1705,(R (R Z2615 u52 52) u59 59),Z3589⟩,⟨(R u71 Z727 71),(R u7 Z1978 7),Z2794,Z3826⟩,⟨(R u7 Z1113 7),(R u106 Z2253 106),(R u57 Z2951 57),Z4053⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2404,Z3318,Z4156⟩⟩,⟨⟨Z556,Z1763,Z2681,Z3644⟩,⟨(R u1 Z795 1),(R Z2033 u8 8),Z2819,Z3862⟩,⟨(R u71 Z1153 71),Z2276,(R (R Z3101 u122 122) u123 123),Z4085⟩,⟨(R u32 Z1492 32),Z2435,Z3380,(R u32 Z1492 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
