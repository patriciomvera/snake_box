import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2436973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9298226494919463764140) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 3440987) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472877) (lf 125358687682646) (lf 139101174472877) (lf 139101174472877)) (lf 123709622493337)) (node (node (lf 1433735) (lf 2007219) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 1089608) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 9298167940976811344028)) (node (node (lf 100615985504407) (lf 140754603065566) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 12482723857) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755205) (lf 6913040483)) (node (node (lf 6241624093) (lf 3227941) (lf 6241624093) (lf 6241624093)) (node (lf 3825655833) (lf 123157382692916) (lf 3825655833) (lf 3825655833)) (lf 51133264076883) (lf 6912811049))) (node (node (node (lf 172037) (lf 140203907735783) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341559) (lf 131956428636256) (lf 17114341559) (lf 17114341559)) (lf 122610379350227)) (node (node (lf 3422724115) (lf 8523800679) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 16912449541) (lf 3288703019) (lf 3288703019)) (lf 954875284410613892) (lf 123710025195735)) (node (node (lf 48930482233367) (lf 3187075) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 15435874321) (lf 12550824083) (lf 12550824083)) (lf 5436465223) (lf 15772442819)) (node (node (lf 2080595991) (lf 3506485) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 128655075131446) (lf 106115288703145) (lf 106115288703145)) (lf 121510330671253) (lf 59930565173291))) (node (node (node (lf 40134926082057) (lf 1974385) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 3375485) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (lf 53332555816989)) (node (node (lf 46730922074131) (lf 8255266875) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 12885426183) (lf 15906349229) (lf 15906349229)) (lf 1035945575395639430) (lf 9371954918371161194702)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 116558433779736) (lf 99517816152213) (lf 99517816152213)) (lf 1712209) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3440961) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107371) (lf 12885491776) (lf 12685107371) (lf 12685107371)) (lf 119311441649815) (lf 1941613))) (node (node (node (lf 1679493) (lf 9445818464107209818288) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 1106053) (lf 101716705222823) (lf 101716705222823)) (lf 17248559265) (lf 139103322218715)) (node (node (lf 117110136316053) (lf 1153060609204256988) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 123710025212113)) (node (node (lf 120409073901723) (lf 3211543) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437512780695877238806) (lf 117659019165736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6107619411) (lf 131407143526567)) (node (node (lf 8264866511433774596240) (lf 3178833) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311925) (lf 15435874376) (lf 68723839311925) (lf 68723839311925)) (lf 53332287348761) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 69826572574823) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (node (lf 7084401006900703232156) (lf 138552827412566) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123159866687640)) (node (node (lf 1695919) (lf 134155586912434) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 14630469637) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 1826911)) (node (node (lf 118208171532435) (lf 141304358904033) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 589841) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 7181492323)) (node (node (lf 14832345243) (lf 3309863) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 131953475846196) (lf 3825639465) (lf 3825639465)) (lf 12544200349672429731908) (lf 827465))) (node (node (node (lf 1220741) (lf 140203907735727) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3457393) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12550856863) (lf 128658162139236) (lf 12550856863) (lf 12550856863)) (lf 121510733439131)) (node (node (lf 82814444134824463330082835) (lf 7986798647) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 139271) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 123710025162959)) (node (node (lf 84628054252196339615170568) (lf 3260675) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638579221) (lf 16107044881) (lf 31339638579221) (lf 31339638579221)) (lf 7449862223) (lf 7315693667)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 864792845495992488) (lf 105565599039546) (lf 864792845495992488) (lf 864792845495992488)) (lf 9003002018649834406036) (lf 109412288176132714901618730))) (node (node (node (lf 237585) (lf 141303419363565) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3473789) (lf 127005875298467) (lf 127005875298467)) (lf 1441187618913452064) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 1711436586065690684) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 5436416071) (lf 9371954918370892693662)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 6936804533563976614036) (lf 125354526933016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 101553901283135817486237712) (lf 1099004218327990436)) (node (node (lf 87046201075363972919820304) (lf 3178821) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12550824091) (lf 123158187999296) (lf 12550824091) (lf 12550824091)) (lf 999917878962176198) (lf 59930565189709))) (node (node (node (lf 918828892453732484) (lf 974947) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168319113) (lf 10201636888) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 1139544861982818492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 16912449543) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 981886983952629915) (lf 3424537) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12282388647) (lf 126455112319016) (lf 12282388647) (lf 12282388647)) (lf 6107586579) (lf 127008761233574)) (node (node (lf 2617548835) (lf 3391829) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 17046683720) (lf 106115557187765) (lf 106115557187765)) (lf 53332287332425) (lf 139104127639725)))) (node (node (node (node (lf 1335431) (lf 69826438324271) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3440993) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298010295745849426076) (lf 126458467762266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52233044189211)) (node (node (lf 401425) (lf 16443547861) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 15301640197) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 7895918115861830975622) (lf 141304224686273) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282405043) (lf 14362001425) (lf 12282405043) (lf 12282405043)) (lf 14832771277) (lf 7181459491)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 105565330604086) (lf 4362543129) (lf 4362543129)) (lf 119311307530437) (lf 925737))) (node (node (node (lf 188423) (lf 140203773485263) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (node (lf 17114259631) (lf 128658296356966) (lf 17114259631) (lf 17114259631)) (lf 999920078253867210)) (node (node (lf 14161191059) (lf 8523849851) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 11274616839) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782356) (lf 17046683665) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 59930162520101)) (node (node (lf 1302683) (lf 3391803) (lf 1302683) (lf 1302683)) (node (lf 864792845361676440) (lf 119859250413626) (lf 864792845361676440) (lf 864792845361676440)) (lf 1761367) (lf 130307900137643))) (node (node (node (lf 630813) (lf 132507191877809) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 3383707) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953559217) (lf 53332555767837)) (node (node (lf 86321931657363) (lf 141304224719085) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 14630469639) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 53332690018337)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9002857884217955877012) (lf 138548666662936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008921229322190992) (lf 6913024071)) (node (node (lf 106113677910169) (lf 3162439) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 131954281152576) (lf 35738222026805) (lf 35738222026805)) (lf 999917328870719638) (lf 68727060930637))) (node (node (node (lf 253959) (lf 1007699) (lf 253959) (lf 253959)) (node (lf 828755251310133384) (lf 12080685108) (lf 828755251310133384) (lf 828755251310133384)) (lf 5033746499) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 1720444884832141422) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 10200743953) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 141302345441441)) (node (node (lf 1946378261) (lf 3195163) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 139649252048936) (lf 1515577) (lf 1515577)) (lf 14295916691) (lf 843877)) (node (node (lf 3422871587) (lf 3359063) (lf 3422871587) (lf 3422871587)) (node (lf 103916399665325) (lf 125358553464916) (lf 103916399665325) (lf 103916399665325)) (lf 5973385241) (lf 139104396091597)))) (node (node (node (node (lf 1597603) (lf 132507192090855) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3424615) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953542815) (lf 139652607492186) (lf 12953542815) (lf 12953542815)) (lf 104576584825608357357961290)) (node (node (lf 1450129) (lf 1040503) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 15704342533) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 1157564759124213952) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550856883) (lf 15033171985) (lf 12550856883) (lf 12550856883)) (lf 15906611405) (lf 15369789603)) (node (node (lf 1302559) (lf 3309873) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 119858981978166) (lf 101717107974297) (lf 101717107974297)) (lf 134705007239381) (lf 1925227))) (node (node (node (lf 1237127) (lf 8855513644349823500462) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3252619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019870952112286) (lf 131957099724906) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 999919527894007962)) (node (node (lf 12013756563) (lf 8523833451) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 12214255623) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3227913) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447603) (lf 100065759117336) (lf 103916265447603) (lf 103916265447603)) (lf 14966972615) (lf 130307497681093)) (node (node (lf 1826975) (lf 3277117) (lf 1826975) (lf 1826975)) (node (lf 11585104750433446281242) (lf 128655343566906) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 103367511405016791359471638) (lf 1071986469458690218))) (node (node (node (lf 1417361) (lf 141303419117745) (lf 1417361) (lf 1417361)) (node (lf 3288670245) (lf 3506559) (lf 3288670245) (lf 3288670245)) (lf 12953526433) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 141304224653501) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 12986944728738600452128)) (node (node (lf 120407060603027) (lf 3277077) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512781245968695334) (lf 102265856147496) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 5839167571) (lf 6912794663)) (node (node (lf 123705863938201) (lf 3424585) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860085) (lf 14362001480) (lf 68723570860085) (lf 68723570860085)) (lf 5973401685) (lf 132507057873125))) (node (node (node (lf 1302673) (lf 679987) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 14093884496544902529118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 12080021521) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3244321) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558569) (lf 12080185396) (lf 35737953558569) (lf 35737953558569)) (lf 14698569923) (lf 7584145481)) (node (node (lf 12013838499) (lf 3178841) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021021) (lf 138552693194836) (lf 139100906021021) (lf 139100906021021)) (lf 103971162662587912732344344) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 286739) (lf 9298240007367613317292) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3490139) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472861) (lf 126458199326806) (lf 139101174472861) (lf 139101174472861)) (lf 123159866687700)) (node (node (lf 1695879) (lf 1859795) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 14227767301) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 118208171548823) (lf 141304359002353) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 12483436602) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 7181475939)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 125356405981236) (lf 35737953542185) (lf 35737953542185)) (lf 48933972369429) (lf 925797))) (node (node (node (lf 303109) (lf 132507192058063) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341551) (lf 138553498501216) (lf 17114341551) (lf 17114341551)) (lf 122610379350219)) (node (node (lf 5570207763) (lf 8523800663) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 16912523388) (lf 3020251173) (lf 3020251173)) (lf 1026932878448541828) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3195139) (lf 31338296188949) (lf 31338296188949)) (node (lf 6863008549520194945170) (lf 15436226662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6376005711) (lf 15772442787)) (node (node (lf 6375596059) (lf 3522869) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 131953610063926) (lf 106115288703129) (lf 106115288703129)) (lf 134705007206549) (lf 61030076801067))) (node (node (node (lf 79790579942186610048679940) (lf 7584194641) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738222010401) (lf 139654889193596) (lf 35738222010401) (lf 35738222010401)) (lf 51133398294605)) (node (node (lf 46732801122323) (lf 8255135803) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 12886007872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865442438) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 1099008066820260036)) (node (node (lf 53330676293657) (lf 3506497) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107355) (lf 116561118134336) (lf 12685107355) (lf 12685107355)) (lf 122609976631447) (lf 62129722712165))) (node (node (node (lf 1417373) (lf 1153054011731607728) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 139269) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 117110136348821) (lf 1153060609204256956) (lf 117110136348821) (lf 117110136348821)) (node (lf 1958063) (lf 15704580202) (lf 1958063) (lf 1958063)) (lf 120410282221763) (lf 141302345490653)) (node (node (lf 120409073868947) (lf 3227927) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639155) (lf 119858042454056) (lf 12416639155) (lf 12416639155)) (lf 5839151171) (lf 131407143297191)) (node (node (lf 8265006124671624773776) (lf 3211601) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810925) (lf 15704342600) (lf 68723570810925) (lf 68723570810925)) (lf 5973401673) (lf 130307900350669)))) (node (node (node (node (lf 1335429) (lf 69826572574767) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 139652339056726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123159866671256)) (node (node (lf 927837191354318982) (lf 16980549861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 14630821978) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 141304358904001) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 1187912) (lf 3959873587) (lf 3959873587)) (lf 14832738507) (lf 6913024067)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 138550545711156) (lf 3825639449) (lf 3825639449)) (lf 12544200349672429731860) (lf 827433))) (node (node (node (lf 1351813) (lf 140203773485287) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114292407) (lf 131956697071716) (lf 17114292407) (lf 17114292407)) (lf 121510733373595)) (node (node (lf 10134659219) (lf 7986667575) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 1187975) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 140202833862871)) (node (node (lf 84628054252200188107210760) (lf 3293443) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661834773) (lf 16107315312) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 6778806341)) (node (node (lf 1319071) (lf 3506487) (lf 1319071) (lf 1319071)) (node (lf 864792845495992472) (lf 12482838586) (lf 864792845495992472) (lf 864792845495992472)) (lf 9002984002601856041108) (lf 131407546245323))) (node (node (node (lf 368657) (lf 132507192107217) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3506557) (lf 127005875364007) (lf 127005875364007)) (lf 1441187618644951072) (lf 68725718605853)) (node (node (lf 46732801187861) (lf 1711436586065559612) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 5436416069) (lf 9371950412022486253726)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 126454038577176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 132505178595533) (lf 9003074083391570215076)) (node (node (lf 88521357631641) (lf 3195205) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550758555) (lf 125357211287616) (lf 12550758555) (lf 12550758555)) (lf 999917878962176150) (lf 68726792478797))) (node (node (node (lf 253969) (lf 974931) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 11274616837) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 139103053766861)) (node (node (lf 1237015) (lf 9445872510601273245884) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 16912539772) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 141302345474265)) (node (node (lf 981886983818403986) (lf 3490073) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12282388631) (lf 128654135607336) (lf 12282388631) (lf 12282388631)) (lf 14430150867) (lf 130857387475110)) (node (node (lf 2885984291) (lf 3424597) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187757) (lf 117661971955796) (lf 106115557187757) (lf 106115557187757)) (lf 6510288981) (lf 139104396091621)))) (node (node (node (node (lf 1597575) (lf 69826438291535) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3490145) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 128657491050586) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 51133398278171)) (node (node (lf 663569) (lf 16443547829) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 15301910628) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 7896026205551489900678) (lf 141304224555201) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550840499) (lf 14362484822) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 15504023779)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (node (lf 3825541145) (lf 12214403126) (lf 3825541145) (lf 3825541145)) (lf 121510330785989) (lf 7583899689))) (node (node (node (lf 319495) (lf 140203773485231) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3473779) (lf 56628540153895) (lf 56628540153895)) (node (lf 17114259615) (lf 131956831289446) (lf 17114259615) (lf 17114259615)) (lf 999920078253867162)) (node (node (lf 10403111059) (lf 8389615723) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 11275395112) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363446580124630417428) (lf 17046839422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 7315693605)) (node (node (lf 14966579355) (lf 3440955) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (lf 52232775720983) (lf 131407411962059))) (node (node (node (lf 630829) (lf 141303419347153) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 3408255) (lf 1384489) (lf 1384489)) (lf 12953559201) (lf 68725987057741)) (node (node (lf 99516071190675) (lf 141304224719069) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 53332555800609)) (node (node (lf 87421711769747) (lf 3490067) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002857885867424645268) (lf 139648178307096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1080978823360118928) (lf 6913024039)) (node (node (lf 123705863954585) (lf 3227975) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (lf 1777753) (lf 68727060930605))) (node (node (node (lf 385055) (lf 1007667) (lf 385055) (lf 385055)) (node (lf 828759099802173576) (lf 12214255621) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 47832446984211) (lf 1720444884832141406) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 10201735192) (lf 132504104607919) (lf 132504104607919)) (lf 1053955576194228418) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 3244315) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (lf 14698602707) (lf 6913040457)) (node (node (lf 6644129827) (lf 3408215) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665309) (lf 126458065109076) (lf 103916399665309) (lf 103916399665309)) (lf 6510288969) (lf 139104396091565)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735787) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3228009) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341563) (lf 125359358771296) (lf 17114341563) (lf 17114341563)) (lf 104576584825608357357961242)) (node (node (lf 1712273) (lf 974951) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 15704563818) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 69825364451407)) (node (node (lf 31337759301653) (lf 1157564758318907584) (lf 31337759301653) (lf 31337759301653)) (node (lf 12282388643) (lf 15033573472) (lf 12282388643) (lf 12282388643)) (lf 8707854109071898132676) (lf 15772475619)) (node (node (lf 2214846491) (lf 3375413) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 123157516910646) (lf 106115288719529) (lf 106115288719529)) (lf 121510599237781) (lf 61030211084387))) (node (node (node (lf 1368199) (lf 9372026984762365821102) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 3449251) (lf 96218610196643) (lf 96218610196643)) (node (lf 1144019870952046750) (lf 138554169589866) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 1810525)) (node (node (lf 14161240211) (lf 8523833435) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 12214919222) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740197) (lf 102264782405656) (lf 101716973740197) (lf 101716973740197)) (lf 16040714439) (lf 130307497681061)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 11585104750433446215706) (lf 131953878499386) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 103367511432038939215052822) (lf 1071986469458493610))) (node (node (node (lf 1679505) (lf 1153054011731837136) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 3539327) (lf 97318121824421) (lf 97318121824421)) (lf 17248559289) (lf 105180088500219139439820828)) (node (node (lf 117110136283283) (lf 141304224522429) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433771) (lf 15301927012) (lf 1433771) (lf 1433771)) (lf 12175328513094859710530) (lf 12986944728738332016672)) (node (node (lf 120409073885339) (lf 3293461) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512781245968695318) (lf 105564391079976) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6107603027) (lf 61029808365607)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860077) (lf 14630469704) (lf 68723570860077) (lf 68723570860077)) (lf 48934106603545) (lf 139104396091627))) (node (node (node (lf 1433745) (lf 13651140118577370775602) (lf 1433745) (lf 1433745)) (node (lf 58827026554915) (lf 12885426181) (lf 58827026554915) (lf 58827026554915)) (lf 15235326147) (lf 139103053717661)) (node (node (lf 87421443301523) (lf 17249067247) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 12080783412) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 116560312827956) (lf 35737953558553) (lf 35737953558553)) (lf 14698569875) (lf 7584145449)) (node (node (lf 15235063971) (lf 3227993) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 139652204838996) (lf 106115557138605) (lf 106115557138605)) (lf 123709622509781) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 3277149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971885) (lf 128657222615126) (lf 139100905971885) (lf 139100905971885)) (lf 1008925627905638552)) (node (node (lf 1433759) (lf 1859763) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 14228168788) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 9298154428528259072156)) (node (node (lf 118209782161559) (lf 141304359002337) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 12885426193) (lf 3691421747) (lf 3691421747)) (lf 7315628109) (lf 6778806339)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 126455917625396) (lf 35737953542169) (lf 35737953542169)) (lf 51132995624981) (lf 7584129097))) (node (node (node (lf 565253) (lf 132507192058031) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341535) (lf 139653010145376) (lf 17114341535) (lf 17114341535)) (lf 122610379350171)) (node (node (lf 1812127763) (lf 8523800631) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 17046683653) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 48930482233365) (lf 3219847) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 8634112179769926238370)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 138550679928886) (lf 101716973658265) (lf 101716973658265)) (lf 9003002018649834406084) (lf 109412288176133265261609034))) (node (node (node (lf 684626317392527492) (lf 7584194609) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875314855) (lf 3416479) (lf 127005875314855) (lf 127005875314855)) (lf 35738221944865) (lf 68725718605909)) (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 589831) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 9371954918371161194654)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 134702859493557) (lf 119856968712216) (lf 134702859493557) (lf 134702859493557)) (lf 53331750395977) (lf 1099008066820260004)) (node (node (lf 87045020344130017658339344) (lf 3522881) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (lf 118211661586583) (lf 68727060930667))) (node (node (node (lf 1679517) (lf 1153054011597390000) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 1089553) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 6641530511650192507012) (lf 1153060609204125884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16107044871) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3277079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639143) (lf 123156577386536) (lf 12416639143) (lf 12416639143)) (lf 5839151123) (lf 130857387704518)) (node (node (lf 8265006124671624741008) (lf 3342673) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570810909) (lf 16107044936) (lf 68723570810909) (lf 68723570810909)) (lf 48934106505241) (lf 130307900350637)))) (node (node (node (node (lf 1597573) (lf 69826438324327) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 123159932829786) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1794139)) (node (node (lf 139273) (lf 16980549845) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 15033171973) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 69825498701915)) (node (node (lf 118209782210711) (lf 141304358772929) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 6913024035)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (node (lf 35737953443865) (lf 139650057355316) (lf 35737953443865) (lf 35737953443865)) (lf 12544182333624451366932) (lf 6778593321))) (node (node (node (lf 1613957) (lf 131407411994831) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3359091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114292399) (lf 138553766936676) (lf 17114292399) (lf 17114292399)) (lf 122610245066955)) (node (node (lf 10403094675) (lf 729145) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 10200743943) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 84628054252200188107194376) (lf 3326211) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538930286613) (lf 16912449553) (lf 33538930286613) (lf 33538930286613)) (lf 14027448519) (lf 6778806309)) (node (node (lf 14966595743) (lf 3522871) (lf 14966595743) (lf 14966595743)) (node (lf 833265998702641304) (lf 116560715481146) (lf 833265998702641304) (lf 833265998702641304)) (lf 9003002017000365523092) (lf 131407546245291))) (node (node (node (lf 630801) (lf 141303419363537) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3539325) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208974138999439392) (lf 53332555767885)) (node (node (lf 83417800140907063963435012) (lf 14020088513050138345532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 14362001415) (lf 7449468971) (lf 7449468971)) (lf 4899512329) (lf 1843297)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759956) (lf 128653061865496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 132506252353743) (lf 1099008066820014244)) (node (node (lf 106113677910173) (lf 3227973) (lf 106113677910173) (lf 106113677910173)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (lf 972895731106496662) (lf 68726792478765))) (node (node (node (lf 385041) (lf 974899) (lf 385041) (lf 385041)) (node (lf 828759099802173604) (lf 11275378728) (lf 828759099802173604) (lf 828759099802173604)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 30238247673875) (lf 2089087) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 17046683655) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 141302345474257)) (node (node (lf 1286173) (lf 3522841) (lf 1286173) (lf 1286173)) (node (lf 12282290327) (lf 131952670539816) (lf 12282290327) (lf 12282290327)) (lf 14698586323) (lf 1071983720075411622)) (node (node (lf 6644080675) (lf 3490133) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 119860995244116) (lf 106115557187741) (lf 106115557187741)) (lf 53332287332377) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 69826438291503) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 3514795) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953542839) (lf 131956025983066) (lf 12953542839) (lf 12953542839)) (lf 51133398212635)) (node (node (lf 1187977) (lf 16443416757) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 15435874309) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 69825498701903)) (node (node (lf 7896026205551422750854) (lf 141303419248833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 14630469649) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 15772459235)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 116560447045686) (lf 106115288719541) (lf 106115288719541)) (lf 121510330785941) (lf 598057))) (node (node (node (lf 581639) (lf 140203773452495) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 3506547) (lf 56628540137507) (lf 56628540137507)) (node (lf 864793395251757214) (lf 138553901154406) (lf 864793395251757214) (lf 864793395251757214)) (lf 999920078253801626)) (node (node (lf 12013723795) (lf 8389615707) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 12080021511) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464594523139899412) (lf 92369177608216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 6778560549)) (node (node (lf 1302679) (lf 3506491) (lf 1302679) (lf 1302679)) (node (lf 33539064487979) (lf 125356808634426) (lf 33539064487979) (lf 33539064487979)) (lf 103367511432038939215151174) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 141303419347121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 3441023) (lf 26940786663461) (lf 26940786663461)) (lf 17248559293) (lf 68725987057693)) (node (node (lf 117108257235091) (lf 141304224719037) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450159) (lf 15033171975) (lf 1450159) (lf 1450159)) (lf 58829979639883) (lf 12986944728738600517712)) (node (node (lf 120407194837147) (lf 3178773) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (lf 1080987069898653840) (lf 7449927751)) (node (node (lf 123708011454623) (lf 3342663) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 139650862661696) (lf 33539064504365) (lf 33539064504365)) (lf 53332287348821) (lf 68726792429613))) (node (node (node (lf 647199) (lf 811091) (lf 647199) (lf 647199)) (node (lf 828759099802157192) (lf 12214902838) (lf 828759099802157192) (lf 828759099802157192)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 47832447049751) (lf 1720444884832075870) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 11274616849) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398221003) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3277083) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 102266661453876) (lf 31339772813337) (lf 31339772813337)) (lf 14430134467) (lf 6913040425)) (node (node (lf 11208532131) (lf 3424599) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 128657088397396) (lf 139100906021045) (lf 139100906021045)) (lf 6510288921) (lf 139104127590605)))) (node (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3391851) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953510063) (lf 126458870415456) (lf 12953510063) (lf 12953510063)) (lf 104576584816600607743361050)) (node (node (lf 1543675923) (lf 974935) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 16107044869) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 69825364451359)) (node (node (lf 48929945346069) (lf 1157563658807279808) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388627) (lf 15301640209) (lf 12282388627) (lf 12282388627)) (lf 1695823) (lf 15504007363)) (node (node (lf 2214846487) (lf 3391797) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719513) (lf 125356540198966) (lf 106115288719513) (lf 106115288719513)) (lf 134704738771141) (lf 61030211084331))) (node (node (node (lf 1630343) (lf 9372026984762097385646) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 3187075) (lf 100616656707747) (lf 100616656707747)) (node (lf 1144019870683611294) (lf 139653681234026) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 8523833403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 12482723847) (lf 12684992677) (lf 12684992677)) (lf 963883583311200390) (lf 140202699579599)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 105563317338136) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 125909316706469)) (node (node (lf 53330676293663) (lf 3375425) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178115550791936065562) (lf 138550948364346) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610110881991) (lf 1062978719843958954))) (node (node (node (lf 1286277) (lf 1153054011731837104) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 57349) (lf 101716168335525) (lf 101716168335525)) (lf 12953460897) (lf 123709890978005)) (node (node (lf 99516339658901) (lf 139104664527069) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 12986944727638820388896)) (node (node (lf 102815008776339) (lf 3326229) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 11274879016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5704933443) (lf 108203214782563297027211302)) (node (node (lf 123708011454617) (lf 3260747) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 15033172040) (lf 35738221977645) (lf 35738221977645)) (lf 53332287348809) (lf 132507057873101))) (node (node (node (lf 1695889) (lf 2007267) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 12885991488) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 100615582834835) (lf 17249067231) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 12214255633) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241787981) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 4362543159) (lf 117659824472116) (lf 4362543159) (lf 4362543159)) (lf 8043744303020015894674) (lf 843849)) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138589) (lf 119861129461846) (lf 106115557138589) (lf 106115557138589)) (lf 119311441764505) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826572574827) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3277151) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 131955757547606) (lf 139100905971869) (lf 139100905971869)) (lf 119311374647448)) (node (node (lf 1695903) (lf 1728691) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 14362386518) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 9298167940976408625308)) (node (node (lf 100615985488019) (lf 141304359002305) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 12886089792) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 6778806307)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 4362543157) (lf 128654940913716) (lf 4362543157) (lf 4362543157)) (lf 51133264076821) (lf 7584129065))) (node (node (node (lf 1122437) (lf 140203907735759) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3309935) (lf 125906229502117) (lf 125906229502117)) (node (lf 12550856879) (lf 126459138850916) (lf 12550856879) (lf 12550856879)) (lf 121510733439179)) (node (node (lf 5570256915) (lf 7986798679) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 17046741118) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839556) (lf 123710025195679)) (node (node (lf 84628054252200188107210772) (lf 3227907) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538930286643) (lf 15704662122) (lf 33538930286643) (lf 33538930286643)) (lf 5302214727) (lf 1876069)) (node (node (lf 10805829787) (lf 3408183) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 139650191573046) (lf 106115288604825) (lf 106115288604825)) (lf 8117540287063797563540) (lf 109412288176133265261609002))) (node (node (node (lf 756683911430455428) (lf 13577312605488510795824) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338427555) (lf 3441021) (lf 127005338427555) (lf 127005338427555)) (lf 1441187618913452080) (lf 51133398294557)) (node (node (lf 46731190542357) (lf 1711436586065690716) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 1105992) (lf 3288719399) (lf 3288719399)) (lf 4899528773) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192777) (lf 1062975421309026468)) (node (node (lf 87046200935750735069642768) (lf 3547567) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12550824107) (lf 119859653066816) (lf 12550824107) (lf 12550824107)) (lf 122609976533143) (lf 68726792478821))) (node (node (node (lf 1679533) (lf 1007735) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 1187973) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695665) (lf 139103053766869)) (node (node (lf 7822122132367603810436) (lf 1153060608667254972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 16107233392) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3375385) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639127) (lf 125355600674856) (lf 12416639127) (lf 12416639127)) (lf 6107586627) (lf 130857387704486)) (node (node (lf 1335331) (lf 3375445) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 16912449608) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5973401625) (lf 139104127639757)))) (node (node (node (node (lf 1204359) (lf 69826438324303) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3408225) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 125358956118106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52233044189267)) (node (node (lf 270353) (lf 16980549813) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 15033475168) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 53332690034719)) (node (node (lf 6715326495144419672198) (lf 141304224686305) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840787) (lf 14228267092) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 7181459523)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 102266795671606) (lf 4362543145) (lf 4362543145)) (lf 121510599237843) (lf 925769))) (node (node (node (lf 73735) (lf 131407411994799) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3391859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114292383) (lf 139653278580836) (lf 17114292383) (lf 17114292383)) (lf 120410684874907)) (node (node (lf 12013707411) (lf 7919566904) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 10201653272) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 84122774184073) (lf 3350935) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608782372) (lf 16912621692) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 59930162520133)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (node (lf 864792845495894168) (lf 117660227125306) (lf 864792845495894168) (lf 864792845495894168)) (lf 9003002018649834291348) (lf 130307900334251))) (node (node (node (lf 368669) (lf 141303419363505) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3359103) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559225) (lf 68725987057749)) (node (node (lf 83418980732527781374738436) (lf 1711436585126035516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 14362402902) (lf 7449468967) (lf 7449468967)) (lf 99135164195684672269221896) (lf 53332690051161)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002839869819446395028) (lf 131951596797976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 132506252353741) (lf 1892455)) (node (node (lf 123705863954589) (lf 3342661) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 128655746220096) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 68727060930661))) (node (node (node (lf 647185) (lf 1007715) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 12080021509) (lf 792726454291169416) (lf 792726454291169416)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 30238650343447) (lf 14093884496544902529118) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 17046757502) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 141302345441489)) (node (node (lf 2214830107) (lf 3162395) (lf 2214830107) (lf 2214830107)) (node (lf 828762948696850582) (lf 138549740404776) (lf 828762948696850582) (lf 828762948696850582)) (lf 14295916739) (lf 7584145509)) (node (node (lf 2886000675) (lf 3539285) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 123159530176596) (lf 139101174472891) (lf 139101174472891)) (lf 5973385289) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 110620845065368920025317422) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953542831) (lf 138553095848026) (lf 12953542831) (lf 12953542831)) (lf 52232909905947)) (node (node (lf 1319057) (lf 1135041811574325428) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 15436128358) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 69825498701855)) (node (node (lf 1253401) (lf 1157564759124345024) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 14630920282) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 15369789635)) (node (node (lf 8117414157133615939732) (lf 3260721) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 117659958689846) (lf 101717107974313) (lf 101717107974313)) (lf 121510599237829) (lf 13282160192310947151912))) (node (node (node (lf 1122439) (lf 140203773452463) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 3539315) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019870952112302) (lf 139653412798566) (lf 1144019870952112302) (lf 1144019870952112302)) (lf 990912328639266970)) (node (node (lf 14161207443) (lf 8389615675) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 12080701492) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3383707) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 98966247473176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (node (lf 11585104750433446281258) (lf 126456320278586) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 103367511432038939215151126) (lf 1071986469458690250))) (node (node (node (lf 1286289) (lf 132507057660081) (lf 1286289) (lf 1286289)) (node (lf 3288670247) (lf 3473791) (lf 3288670247) (lf 3288670247)) (lf 12953526449) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 141304224653533) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 12986944728738600517664)) (node (node (lf 102814874558611) (lf 3227925) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772796951) (lf 100066832859176) (lf 31339772796951) (lf 31339772796951)) (lf 1728595) (lf 7449927719)) (node (node (lf 106113677893785) (lf 3375433) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 14227767368) (lf 33539064504349) (lf 33539064504349)) (lf 48934106603593) (lf 110016382146554406048989228))) (node (node (node (lf 9961593105864873607174) (lf 811059) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 12482723845) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 1720444884563640414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 11275477032) (lf 132503030833321) (lf 132503030833321)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3178785) (lf 2214830101) (lf 2214830101)) (node (lf 3825655861) (lf 105565196386356) (lf 3825655861) (lf 3825655861)) (lf 14430134419) (lf 925799)) (node (node (lf 11476967587) (lf 3490135) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 131955623329876) (lf 139100906021037) (lf 139100906021037)) (lf 5973286937) (lf 139104127590573)))) (node (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3441003) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953510047) (lf 128657893703776) (lf 12953510047) (lf 12953510047)) (lf 104576584825607806998102042)) (node (node (lf 1812111379) (lf 974903) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 16107217008) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 105784551419033653416149022)) (node (node (lf 31338296188951) (lf 3162371) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 15302008932) (lf 12550824099) (lf 12550824099)) (lf 5436465227) (lf 15504007331)) (node (node (lf 6375612447) (lf 3424565) (lf 6375612447) (lf 6375612447)) (node (lf 101717107875993) (lf 126456051843126) (lf 101717107875993) (lf 101717107875993)) (lf 119311307415701) (lf 59930565173323))) (node (node (node (lf 1122313) (lf 9372022478413690945710) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 3219847) (lf 127004935774371) (lf 127004935774371)) (node (lf 1144016572148727966) (lf 138554572243056) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 68725987057755)) (node (node (lf 1220629) (lf 8255266907) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 12483354682) (lf 15906218149) (lf 15906218149)) (lf 1035941177349128326) (lf 140202699579551)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 10201137176) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 134706081079461)) (node (node (lf 35736342732825) (lf 3408193) (lf 35736342732825) (lf 35736342732825)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 122610110881943) (lf 1071985919098699946))) (node (node (node (lf 1417349) (lf 1085498367919390896) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 1089543) (lf 92919941079177) (lf 92919941079177)) (lf 17248559281) (lf 123709890977997)) (node (node (lf 117108525703317) (lf 139104127525053) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433767) (lf 15436144742) (lf 1433767) (lf 1433767)) (lf 120410416455883) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3162391) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512781245968597014) (lf 116559507521576) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 5704933395) (lf 131407143526599)) (node (node (lf 7084274890716363292816) (lf 3342667) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 15301640264) (lf 35738221977629) (lf 35738221977629)) (lf 6510288983) (lf 132507057873069))) (node (node (node (lf 1302663) (lf 2007251) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 589829) (lf 58827831861283) (lf 58827831861283)) (lf 14161600707) (lf 8265136760400524181660)) (node (node (lf 118207768879251) (lf 17114718431) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 12215001142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 1859683)) (node (node (lf 6241361941) (lf 3195173) (lf 6241361941) (lf 6241361941)) (node (lf 3825655849) (lf 119858847760436) (lf 3825655849) (lf 3825655849)) (lf 1744981) (lf 843817)) (node (node (lf 12013854883) (lf 3391835) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472885) (lf 123159664394326) (lf 139101174472885) (lf 139101174472885)) (lf 123709622509721) (lf 9298240007368015970476))))))
set_option maxRecDepth 524288 in
private def p2436973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145c25046278a76189a668c8370a76022a65dc2950f7d3266411808a992720643df4c7b913223c2468c7030f8e1e92313c2e301150a1638f801a81eb234460f88b3184622e4612828501ea31ea142c8d1183e22e46128b1b117e303456b842d19a903d64688c1f1172309407a8ad7163622fc6068cd51052189c61040f581ea234460f88b9184a22cc61188bf181a2c6c56b88fb050a14dc318863510fe0f0c4724c858a1a23821e2c887078a18ca313c837190903d64688c1f1172309458d8ad701ea0a162178cd081eb03d41908ad7151e0c7c00d888711a2307c45f8c0d1172309435c84e9079218e207ac28511a2307c4598c23117e30343358b1b151e19b403483f71172309456b842f085a022c66a8627079a18a407a4c91911631e638c888898ef209c638c903120103d64598c23117e30343358b1b151e19b403488b9184a31c448088271842326463c88e281e703d40798c9098e3240c4698c771841189e14483cb197618e2142c8d1183e22cc61188bf181a19ac58d8a8f0cda01a41fb88b9184a2b5c31386230c560f34142842f011614dc64989011112240c6388c2099b302fc2c54cd7840e1d2a468c8d119b23092659c5711111234666b8c2311a232cc1498295051a2c6c56b8a8f1176303427784ed09ce32ec00d808b00d2058c66dc66d19a5336666b8c23196623443da829316362b5c217808b0a6a31ee63d890099af2344659829316362b5c45888b5184a3034276842f0115334e0dc8632998f058c3194cc381e20d6a65cc5b70b16329e66389f091a32a3c56b8cb3052a234465d8c0d116a308c4418ca7151e2b5c659829511a232ec65c4cbd8a321eda468ccb30796334c6598b1b15ae32f431c8c0d117622d46128c2311a2330c66b88d31201335e6618ad7163632cc6698cbd0c72303445d8c25116a308c4688cd711ae240266bccc319a632f431c8c0d1176309445a8c230f6e238c38d89031981330e65e86391973303445d8cc3184923461e3842f1972240446888e90f5e2222468c87d11a21eda65eccb3051a0a541498cbd181a22d46118cd31176309466b88ff194f329c3db4cd790fa1ebc47e88e2997b2c6c56b8a8f0c6e335461288b1184632f4336806899ab1aec35c808a99a70f046594ccf8e362222663c93713cd32f63358637197715ec2bc801a99672c6c5478cb31976220c44283cd197a331c61288b11176308c60683f907ee18dc664c66b00d1331e65e8cb3197622141e6888316362b5c547842f085a32e404587bb199a308c45a8c0d0d7218e265eccb3197622141e68b1b15ae2a3c65e8c25085e10b404584e109da331a65dccb316362b5c5478cbb184a333c65c87bf19a60f3418f83211992006a669cad7163632ec6128ccf19721efc3dc8a8f199a308c45a8c0d09da3346216808a999f32ec2178c24999b0fe46524cc7981a22d461183f907ee01a265dccb316362b5c54788b11176308c6068cbb09de32f41e68cc5863e0c8400d4cbd9162308c1fc8cbc99771ef465283f90cda0f34443863699672c6c56b8a8f198a061c659816102c632bc65f8cb9184a22c465e8c23194a32ea65fc7b90f7e0b042868068996733140c38b1b151e303465f88b51965331658d8a8f198e058c0ab8c0d117622d46628c25184632943dc887d18f6238a663cb1b15ae2a3c6578ccd02c2056c66287b90f7e32942768c23011622c46634ccd951e2b5c6578c0d116a308c66287b9194f1f6c3f08ca699970b7c1024cc996362b5c27784eb181a022c45d8cc7885a3092662c1b116362b5c54782e3011620c429b8c25197622c445d8c23181a056c6524cbf981a22d461188bb184a32ec58d8ad7151e061c1fb806909ca142c2708cbf02ba006c39187b91987206c4158cc1990a308265fcc0d116a308c45d8c2516362b5c04588330f7221f438a88e11836240c6544cbd96362a3c45888bb184630341fb84e700d132ee58d8ad7151e1ef43dd87210e46006c0b1815d181a22ec6128cb9906620c40454cb7929232d602a8925924a24f2659cca51845247e48f800699631c8427787bc995f1c84391801a995b001c02a891f147a24ea655ca51134932a63c18c2093b7276c51e89e098f31fdc63c4ca798f23082652c7e90fce01a2651c4ed0d7218c2650c88d11d1327e4428c7c993b22944784c9b87c2232264cc88b192f306c3c48bdc992b13a42434c9390fe22e445f8c25181a1ae46498537079618e2649c87f1202234c1e58632992308d411b8c8f800e01dc4918a3f129132364a48076991724c45234c8988f611dc3db4c87913e22bc3bb837d17a132163bb8c1c990708fc3b44c818bde2f7263fc1050b9931f6122876898f7240c63acc75184131e63c18c1a98ef31c44444c758f1e2f72639c0e10b5531c63bb8783183a1c4c60d4c6f988e22ba636cbcd0eee2f42635c37d115d31a61be8c678eee2e7a632c2250e91318e5c28c618eee2e22628cc51189d31661c38b9098a3314462c822518bf2e4462ec38f16ad316e5f9877717ed3166628837f06fa08945ad4c5798aa2ffc2f98bd898ab177c2f18bdc98a72e4c2f18b9698a30dc41a58c4f989a2e441c38b72989b0ddc1be8b769897312c61387771855312e3b887831865312660085df1835311e6238beb0bbe2fba623c5eb0bb22ffa622c029015a06140b2807900d1) (q (ReplayFast.packedGroup 6 0x227407885b69ca32c8c2568b0a9c9b01e455580b7022138fe5878b130ab21a2404b80951c7e2bcc44e85d91ca202fc7278e390686279c0a1893701d63932728c097012a01e4555813d028a0d9c05b81149c9f015c53380b101d139364f885b69c7f176c1e7889d1c962c1c21083ff15fe2bec1c080f1060a03242db8e3f0661392e44e85db1be5392600c80150c42016c02b867f0d5615f2723c09b0132206c3ed88609c8b12442c44e43900a217a720c5590b1138fe6c1899a9c7b201c4774e3b8af6059271cc5590b15380e04c809506e20e047014e3784921db271ac2490ed138ce33088e49c6313cc31c4e2f9206238a716c90311c1271652d8449126b24d44e24e2b8d2223ba714c30b06b538763c18e1c9c4f18ec2d64e258ac6247a711c31115fd388645987c71191387e02b8a6706960d4c18b80e6934b269452889669c3b385c5954e1b913e365270cc37106bd248e51f8922996f32dc03b4e178136026402d8059104233a4400885e89f30c141ad44d98f521e9c27c84d89c2b22e44068c7a9c270e1c1bb8def160d031606283309c231dc45914e0f870e0c1c1e8832e99d3026c04c890319d124ee49d80549bdb026c04c87831bd9383657f8e0b86ee3462704cd591665381e4488df68e7f37dc39f8b0a9c0b2bfc1bb8cf88e7f174c4498afb013202543c787950efa2cac57b8b230e7e2ccc44c88af06e20ddc701c273048a2bfa39fc87d0136026404a882110be1d9c39f824504ea2bfc1b88d189c0303242c54dff8f122c7a6fec8991bf71e3c5998909165537e61c388ae9bef2c7c6fac789161537ce1c888ae92430dc4457491f9242247a6f8c4ad0b6937be2108afe9bdb21945954deb87c2232a69ac0c90661289e3c78b0a929f15cc69a481780ee205c4a78a09144d129613c827f0c3618640a4814d09ae134c656440d88ee1424252440b881a018c2054de98ada18ca696c88d1222379c68687f11a59379e44688e511c619ec6b44de59162232c5208937149e32726b5c54f1ad5378e05a810e9bc30e6c6efc24504e534362018d0c9bbb144c28787429bb715cc2b586849bb320946ebc2470ecd374e6e98dd58cea1fd44704dd39a62238447186771a19374649884f09b9f240421286269b3b12ec6ce4dcd8a2a12826e5c5750972372c3b285d1104a208c086808a9b97006425c87650ed220941264dc99b7a1e4e3c98b5d0f0e2f7a3c9c7930f0a2d9a6e3c82510c536b66d68ab316da2d740458779106a2da26d6cdc70f261e045738dad1865371e5638be501161dec41a8be09b8b20845914dbd9b6e30aa6dccdb90fea1fdc6de478d805600b454087810f1a370e54b8a931b831c4c3a44dbf9b721fcc3f88dbd999201a46ddc40311c936e647088e3080233226dbcbe50f1a2db26dacdb517c21e345b44db58ee61dd45ae4db38ae618e431885d1016619b40b24cc98cda33226d8c5370a56218a6d7c3ff069936b641a808a9b570f3c442834c9a4f17f46934da98d521bca64cc8251931369e2f18cf89a9b063c28c8d4c9b4b0e1c67c4da385e2218a6d0c2f504e9367e11e836e9b3b208c3b24d9b8f821d0a6ccc8210ecd365e15e80689b2b174c4574d9384621d9a6c8c71b0ec9363e4638d8d99fe29026c5c6911b1322944794d879ac233bc2da4d85947627d26c1ca5113e1360611287449af3101c2028d789aff1c544444d7d871622ba6bdc893044a1c544afc7d90e8914964af8a3d12ed148e29185249a2f0e8468b4d798fe201a2505c31307d20d2a4a8c3811a3124be5058077125e25426bbc3d90771353e2b98d4e93d327a45228a0e9aeb11d425f48139142204c4774d738fda01a26b8c3ff11c935be3ec885e9adb322c4654d6b8fda21926b4c7f11a99359e1c88cf89917322c4cf4d65991627aa6b1c2450ecd358634888a311e5357e29d88629abb1af46adc835120134a601180211a51356644c88ae9aaf33fc5064d5585be022a4f6c9ed119624cc5254d538d36203c47c4d51933a26fa292c52511dd2676522899c9a9f1a842e54d4d8fe601a24b5ca1512d5352e4d28a51137935264c9896f947a25ba6a3c6891a7935160dc843c9a8723cc29488f09a8301dc0a8894912e328fc4b84d3f89de18da69ec937149e23ca69cc025004234e269dc49f00d134e62ac858c9a6f0f4c4654d358d6613b431c4d3389321692698c7f700d134be25c85d09a5b19e44704d2b948a290a675c025004233aa694c3070665349e2b585cc9a4b1a344794d238d12172a690c56b0bf61aac2e54d1f913622ba68ec6b70ba1346e11288930695346644f88ae9a2f0bec2344d15900a1d9a688c56d1a21344e27786389a23197431949a3926a268a687c2fb04e5343620080689a170c441cb836e9a1324cc4f64d07866634164f68a151341340e52289e89a030e84112826c99ff29445274cfd8d6a174267dc63f119533e644e88ae99ef0c7418d801a930f28e44c34cf5876e26be49b89ae99e7241c4704cf18fc2238a677c9f5147629524e9ca3913a533b61ca8ce699d7156c2c64ce99042218a673c3ff08d13396447890707fe238a4c7ca25131d338e18383d9065d338628a806899bf127c2cf835107fa32161fd80689263142c6424119860a293c52a89371262266c4de89a90662112408c835a99bb1d243a285170fde01a266ac7490e8a) (ReplayFast.packedGroup 6 0x285452c8eac9cdf025c73786d71656070c583891107fe345c72a4ead91321a3445d88ef100a39847534eab900a3982754c80510c13a9e3c78b2a9d4b0c444444ea39aae1b5a750cce91615380e1c98e0315ed33a63be878f164633a45954e9f8efa2c8a74eca151425399e7498e669d233a445914e9b91661f144634e67963610ac57f841b1ccd3a6600b81631c613a5e2f588ae9d2b12743a14e93921239c2748c713163d3a3e38a8c4a9ccf2c1c1be8e671a313a361e788ca9d1722dc1ec88ca9d13378459140bb817639c265cc37d0722394457f8af301fa038465c4e8786fa346269bc8b71a6d02ee05d88fd017639ce7398e8590423a0e5918e7b8efa2c2a73bccf907222bca739c09b0132218a312c5e316150a162f38cf881770a1405d807d00f21b2432e86ca850b0a1473b86251ce62cbc59986890c7639c4458809b013239ea142c6e3163602ec1428aff1c0e39dc72bce67115d381e04b809506e20ddc1c08afb15e617f4657c0e102890a163128b331ce62cbc4588e77017615ac344863b0136026403e807b1556299c5138b2b1c0e395c1b88e6b160e3a0c46588c7079e1f0442f841516060f6457d8311069a222406d8285195e20fa741cb2f11623a0669e8a409cff22c404c809708d20f3c4798e7d9b1a232a72bca27165618947398b2f166622c473b86890c76026c04c88af1cae39ee43288630f8220144638e799b1a23ba72bc5d30c4a39cc37189191636395c2fa8af29c0f381c05d4e778c4a39d644c8b329ce702ec03e80790cce19c436346258c4a39c65138b2a9cdf151c2f986d49cdb036c1a84e6b812e02541b8837d07222bfc57981050bfa050a312c05700b61aac35a868301360264481862510c939a60828d269ccf17cc5854e238be622ba708c5f51be5189602b805b0d561ad434187eb163e33a47084605875203841d740bb80b6015c05d86050d561ad433f46058c0a02ec587805b00ae2ccc3128b1b0cfe289c5958e2311321f6c04d8099012a398440c88651646244458385eb115e1dc43bf8371070e2c7c732caf715f6398e11282749c472ccc44c85731c45398604d809910c6235c42f4e238bd622bc6fb809b013201f403d888b0fd6219442f8911107e2c1c389838706fa22247118afa9c7b22e471e4e5f81920cca72ec3591c932954709ca3b1351286651d8a189267296468485888c4b2c3c59980bb12662bec36f8e49160e189457f83771c25396e3ed883e8c4b22646538e570c4939662f888ae9caf025c04a8e4d820a0e740a14ca7812e02541b8838b194d392644c8b0f070e33b26f6c71b0f6d24ce05d8b0f0dc61b7c3028b3312662bfc6f68e13913233b26f6c099012e0dc41be8ce7160d33b64578ccf8bde2c2a499c899012e02543108b07126627c4653caf3020a050a4f8c5f11be524ce1b883990c4b22bc2f88af28c43026404b8cec8c0b02ec02d80570d0e1a8434240bb961e01f403c8b130176188436440bb80b6015c05d86870d4a1a1205dc0bb1116234c46e84ad9bda2c7a05dc07912662c3c5898b1b0baa392455580bb0c0a12b41888317022a33e41888aff0132025c04a837106fa04ec583833f120e11a2256c5d5199d04d64fb8a15135502ee05d888900f201f449986c30c4a2c3c5898b1b0baa392404c80971556299c4f88907194e12b438b87190036181409a846907fe333e57d8e1319f104d609c8135017912b631d8689161e2c4c4998b1b0baa2c8c58f84ad16151c9600a80170e49329e4448ccf0e26329a70ec9f3148a28ba653ce1d163d12b64538559095a12442da8ca70b1127c65838b0f16262c6c2ea8099012a369467c8afb06e20e3c1be8af715fe09d41398225048a3932142caab14ce1c741424933961e2c4c310c6df0c4227c44998b069ca3025c04a83710722050c5794e4f90c6219441087eb1c9b393459149f1961e18844f88af31626176444e8099012a22bc1b8838b07262bec57b8e0304ea2c8c1128e4d8ee22c7a724cb0f16261764310807d00f21b244998b0713e22bcc67c8e3f870237ba4f8c097012a050c1d38e469267176444e8097012a37cc5798921028518860758b0f16261a2431d8097012a24cc57d889d0bb2188405f80c9126f2bcc4908144926724cc0758b130ab2025c04a8079155622742ec85b713e224dc4f385891c7e044c72881449c7f32e418b8e3f1616124458f8893069e089472a4e3f872e391a65cc097012a01e45558111022a0e640a2493381d62c4c05f85d90c43156444e8cb881772c3c58985590d1218ec04b809500fa01e4555805b00ae188434286cb0cfe392448286df017638fc49980eb016e04547268b0b0bae393c1cc8145113a02fc65c4e4f812e02547278145073e39563ca8af692672c3c2ec8b0f1caa025c04a893315e604f47278e51874a391e57b8795161524ce587887f110e395472b8e39017e032457d8351113a0dc443f88e3110e1a2403d805911fe39444fb89331356396457f80f106b6391c1858299079a2c0a723ce470fc22cac3c18b1e9cb30164533839715ee08ac3c887eb1655395e5878e5513ce24dc4f8868911fe2274728c883161e15642db85b501e212a457f83650eda394272ac099012e02542348143160e392c5794e3f8c42016c02b867f0dbe1a1403c807d0d9618ec71f40bb80f2015c05d81669ca7))) (q (q (ReplayFast.packedGroup 6 0x2322786c88b1b71248e4918006932b18ec318492580aa24944ca49cd94722732785c2c706b1374e4458dd29e1321e472949cb93c628fc4e54f0787de238a782c8b50c7e231a3a6c805100e36445fa47478e8e21f43a64f03901a23ba780c2251126282a77fc57311113bf62f18bd69df715845f64ef997e635ce3be8bd68ff71fbc6b947f98ff2019c3fd4ef7870e0ddc5e184151729274651e89d09deb0c2c1dc4ef39de622944558c0a9de72e5c4518ba69de3227444f8b969ddf30dc4518c029ddb019403187fc9dd715b433388e51bd210e631882c1030e24c403444378872021421b4e358e3e38d2774c4bd0a5a14ec42f4ee78852189a772c67b0cf201a2771c6750cee01a2770c06500ce102276fc1b908753b762ea8e409db70d3c1a5819101cd3b665dc83d3179d335666a8ed7805a1d2276ac5130aa13b4e1858358945f28bc43d4ed184321d126aac03b1aa93b3e178882910c53b36014802d0b553b2e5d68bab17662ec4722c5e90ab63912764c8e110ca0654763c2b908113b161838305171d3b0e0da85d0994f005c00c8ca6890718cc31a848309e53b0638087031861251e51e89469d7f11dc2794ebd805206446b44e1d90f638742da4d79952635e45c14ebb805200b42d64eb79202106c48e4e93860e0cba742ca471199398645987c7118d38ae4588e2a9caf22c44634e4f918e35942c449eb947627aa70dc82b1201381e18c8888942f28ec50b4969947625a26b7c4491a960d6a67bc3051bd60dcc52149d994762762310cb130132025402b805b0c4233dc6b78e070d0e39ac73d8b07164637847234e079c2e2ccc44c89370176026c04c8097012a19745878e070df617fc5858af30efa1e544f88b2315ee37845834e07926e19745878e17166622645138b2b0ae602ec37589150b962c1c0828e4e9adf33dc6b78e171c1135be49b85730176174c2e5810515e617d42f88b1b0cba2c3a67bcd6f19ee2bfc05d809b012e015c02d8e0707021a1c57985ff0df535be70b8b33113224dc6b78cf715fe02ec04d809700ae016c3438e1b0df533de57f8cf71cae2c3c58585ef1a31395e70b8b33113224dc6b7c65d1cae2c6a67bca271656015c02d8e0706fa1a1c48a8b0699cf35bc58f4a43948e384c1ad49ad9c0e3462310c9370cc22c6c3338b0f0bd62c4c70b8b33144e2cac04c80970c422bfc6ac837106fa0ddc5838afb1222339a39fc9c71359188649b8b13144e2cac2b980bb0c4217442e58a43097233dc730873f111139863af8e609487385c5138b2b148624dc2b980bb155601f446984bf090211f44448e930c71393e4f88af28c4324dc3338b0f1626385c5998899144e2cac0828af30c4224444f88b068c4324dc3308b1b0cce2c3c2f586209c2f289c5958e171206393a70bce17144e2cac05d89091d0a240270bc05700b61a1c5138b2b0136026473d8b231042217c70b87d91bed385e70b87131c2e224475b4eb995e6041457f4eb7926e15cc44480bb00f601e441089010ece242c733836908693ad645c88f09d6702e40b24cf794ce2aac67b4e9380f2015c18c831d02c939d63898e549cb7005c25c810f0ba139561888893111138664818cc590422402653c3231111290e04d809900f601f47308e5b10c924de49b8df693eb08fc3b3493793ea24dc02b805b0d061a1458b8b2f116a290c73a80bb0c763a0c2b58b2f0b962c2c6538e1915f5329e2b585c91616172c07584b90136025c37d8891198a291c51d89a9194e22bc2fb8af3020a13e457f4ca79c0e329c57f4cc594ce2aac6f58e8b160e2c0c48a8cc5165635fc74d8b269c3303ac3898b2f1122395404c8095044a1d1413a826f0f820e5c11888c715fe291c7098e189ceb39d405d809b012e3a4c37d4a439626227405d809b13ea025c02b805b126e1a0c37d8a431d262cca65cc7130ec9290e05d809b13ea025c02b805b126e1a0c37d8a43160e24547384a4396262c5c34c89f500ae016c49b8685165e22d431d8eb314a629145218deb15f632e431288ae9d672c5c59788b511e524de49b8a271cc22caa674c1f90e9528a65158a28926f24dc7384a4f862e222249bc93710323a0a49bc7eb100a222c4fa8b170136026404b809500ae016c31d8b27117e33a438988210e8621945998911121e2c1c58d867f11321a342d088ef1616293c2f98a51141a1b5c0e1893699d31fac04d809900f601f441f890310c9284e2b585c893eb015c02d8a1313ea2c4c2fd86850dd6174c58585ff15e633a43104eb18e263192310c6211c113aae078837b1cff394c09a835a9c7f005400c857c81e70d6c07983589297252c03b49f5962e27d434c8e3f166527d62e98cf91c7e2ccc509889d0ba62c5c31d8e7f0ce22c3c58588bb113a15844fa8a3b1d43295447949f5913a27ac4fa8589098e16d2310c39107020e2c5838aff0c422bea73fc37114261bac02b805b0c762cbc34286011cfe2bcc1c88b069c7f284c02b805b1d563a84342860115e60e4471f8b069d57174c67c4a13962e015c02d8b1b0cfe1a0c5098b0b1d563abe6748b329d5717f45898b0b1d4e22ec31d85d30ac21a2c757889d1d5623ba757c89d14aa293c51d8a5113ea28342da8ead89921b52737c7eb1c5d393e04d80991c9d284e5098ea11665284e5798b1b0ba618ec3468899161635f457d8e6f1426) (ReplayFast.packedGroup 6 0x83e1078ce29587188c3348ab700d12afe06d8abb869e0d3415e822a956f1edc15a87be95670ac4114494992222522557c89519bd2aae38e8dca9547244c6e94a8b8aea396a00dca9f003529865438aaa94a32a145284a4594fa291251fca75147d28f65518a3c94772a3c51d4a39954e28e251bca9b146d28d65408a34946729c45194a3194d228c2517ca97145d28b65498a2c944b29b45124a1b94f2286a504ca8b1411022e533808a9377299c4dd4037804e00da023c027008d01160138044803f0234017801e8117298404540138026022a008c0110115003e007808a80372b9c00d4aab959e006a528cacb00352916561801a947f2aec00d4a3d95d6006a51dcad7003528e6577801a946f2b8c00d4a35958e006a519cab7003528c6557801a945f2b7c00d4a2d95b6006a512cab30035286e55f801a94132b4c00d49bb9556006a040c081003501fe03f801a807b00f400d403b8076006a01bc0370035020e041801a807300e400d405593760152003c9bb000d25764dd895c92572824495495b9412256a03bca2500ed24b6512892c9253289449449dd944a27724cbca25132d249e51c8926942b28e450d49fb947227ea4c0ca391301258e51c896292af28e44ab4939947224e24bfca3f12fd262e51e898a930b28f44c2494d947625324ffca45145d27f652289fe936329144d8494594a225124e3ca5113f926de4e389b692db271c4b640a9942a02a2501ca15140527de50a89f690f728dc43d4953946a21ea4a6ca3110f52516516887a928328cc43d40a992a602a203bc94d00ed01564a28054927f24fc02a492d92820152003c92d000d24ae4958006925324a40034927924e001a7b3c7771ecb1df45f24cbb8e4632ea079c8a901e53d0e1c08f42894b23042524cdf805a337a08cc37502313aae4558eaa9e671c743a14dcb8026372a6a6c0971a993ba601e8ee89cb7004c72d4e998af63a626e7c03d1b9d36fe4888dbe9e3f229478f4ee78e2a3cca715c8a31c5535e63f58d789bb322f46b04d71911e35c26d2c03d1dcd334638f8dd8993b177c6d24c93807a334207cc03101f112ce38d8c9285d3024417441c5811e07120e4c08f0391071e04781c6819f00840674497917a3272109c023042503de01880f6847300cc11c4495806a12ca012c0250929010e0128496803f007c021454981261522066c02101993d8e4588c9a9ec322c463d48d191662342780c3a11e013b5604d8ed49d63224c7584d75807a35d26e6c02d1b99378e01c8de2897b00f425e44c1807a1302261c03d098512fe01e84be808f00dc0234555813615522a8c09b0aa1154e04d855281cb00a407240e78052039a074c02901d10bfe04c82fe85fb026417e41df812e077a0f2c09703c9011601b804483c3025c0f04627807a189a087c039021d044601c8110822700e4089424d8076093208ac0390229128601684a08603026418041e3812e078a128c03b04a1093e01d824e894700b425144a7805a129a117c02b045d08ae015822a845b00ac1164229805608a275fc5091d7d1036016840c9e87227c7a14f5f8bce394a7aec1c3070a11227adc1950d0e3d4e03384129e9b3d4c4574f358eee2fca64cc77117e125261f78d4d08d11d365658b0f082e1064045874d12923c4c17d8c9910c614b45eb87650e261e245f84f139e722fda77bc4bb0ed926a637c86f303ba181a4a4cc5b17e61d3420a8b9508362fec4528acb161e105c20c808b1e262fbc2a68ef71e6a0e9c22c83a1089e2d045bd8305129226a451d8a551e9a23c24d4c9a906b622bc07885d317d61aa437d494985f6252279acacb161e105c20c808b05f63cd45878a850ee23d3c3fd8bf09def10545ca8ef707022dec5a083e903ba345a79ac3ed03b611a2789c415172a106c5fd88a51e6a3c4a7acc7db11c53d5e27687b69e27316c17d8bf30e9a10545ca841b17f622945658b0f082e10640458a850ee22fc478988af1e9e17d43fd8b4107da3d560eb84689ea717cc5eb4f518a7a14bc4314f4f90ba14c44324f4d91622fe463d88f71d6a22ec3448bf517da13b433088e510fe18c23a6c74d1e6339245f8474d8e9a245477c8acb161e105c20c808b082a2e543898f131b3a3cc2724c78917ad1d3622d8ef908362fec5658b0f082e10640458415172a2fdc7a587131e023c4c5bd83050e9a3d34724474d8e9a3d3625d8bd71b4e2faa724c8a50eca1da4416823117ea0d647248eb49e972fdc3c18bf09e9313b438d882d0f6d28ae3b88bf28a7f13b429f4a21945628827a3cc57115d3d1611182749e87179c4574f1386e20ddc7894f41865e267e51d899e9e7f17d46be4a1d948a287279ec25b0ecd3ce63c78bd69e4317dc4574949900a2fcc62d880d0ee221745fa87d917e124f64588f25101e01dc4a48a3f127a3ce47904f3b86ee22ba79cc7cd0f96015279ac3711e693cde2fa88ae9e6b0e9c45785f516813cce3f187b70a121d0a798cbeb188e33e2797c56117d53cb62a786f89a9b238c6a688e49e571f743ef80689e53223c4714947928e01da793c2b505313c9632a8f2387ca232a790c8c9118e0f941f1865300a90b3e16783589e3f1a5c4794f1d82fe0cc24a1c0551412250a78dc6990ac216d278cc8b30f8a232278bc63f17d93c5642e851310c53c4e7808b7a9e2334ac4f94f0f9162)) (q (ReplayFast.packedGroup 6 0x149a238c4712006401e5b3878916b9400e2389002a00b2c8456e8cb6a0071e2c800c79517bd11c62388fea9fff1d147f68bc89ffb15ac2fe8ff9820a172a238c4711ff21a345b18b7f07123fee7118bda9ff32e345b883891fef388c5f44ff58e1e159c4ff447188e23fce5b88ff18f2a2fa27f7c5fd0b493fb61038e0e88e311c47f5cb6511d71e545ee447188e223ac7f4cb6f0f2a2f9a475c8eb0ea93f9e2f98b7891d723ac7f2c77f0efa2d722a2c5450da923ae7e588eb07a223cc52a8a5b133e24d41c38e0f115e111c12c8f9a98df0f445b483871c1e096422348eb98de3b2c2f98f9b16162f043c888eb17c93b2e2f98be098df3b2c3898c6e91d722443898ed70fd636743a18fc3093e219468682f91dca23aa637c0470ad622bc6be83711f6a0e245ae8b350f1e17f40828b6d0b96050c6ce8c6e9fa31d243a182bf04513f0e6ee85509f730b9c2234c6f835a1b1a106c3d5041a0cba3a8c8910fc21d4477288e08ea31fdc448871511c60af4159874b0f721ef424e85371ba111ce0108023066511c6238875108e514962ea855914aa29644f58d851f862532239cc4708e62dc47d98b8c88e7311c7e88c471f5a3f2c2398b7b16aa2e045bf85590c7a23cc52a8a5314b236144fe8e9d0b6e33e430d86d707260dfc1c7852488e73eb46238fb908e62d941c48c6e88e70c1c3938fcb1fca158452a8a5913d636144a68e9d0b6a00d467c838916be29ac2394fe59f9623ca7f1ce9d0da911ce31e8472894b26cc50084a5076d3f8631e858a9fbf24d452d4fdd86620ee47ae844902de027c0cd8151019e255c4b94fdb8e1220347ecc9ff1f9b294c4774f478a7612f262ace5317451d46238875118462e2c6048c5516dd1d463a887558eaa2d523bacfb7115d1d563ca8b788ea31d446128b7118aa302a3a8c75116c20e247a347519f5a3f2c3aa86ff10ea1dd45b285df11e629546c285b5193a33e42548b5b1f6a1d445b48e350eca3f347ebcb6d1fab1e3c5ae4fcf8ade12742434fcd91221fac41187450e8608a424f82f90aa221927d2c5df19f11d561838fcb0eea2d945b185df0ac238744ff84a914a623bc3aa880519722da262ac5df1f651dd61c48c55115d1b06296855088e33f3436083b308e21dd45c58fd716dd1dd67ea8fcf1f5a3f2c7d287751fae2d8a3bac7751fae2dc23bac3070ac227fc3ba4fa58e0622347eb8af714da2dac2938fb71f493f5e1c48fa49f83053465649c98126023c36d452793a219ec33c8ca51a1a238a238c4710a4e2ecc5d68b5916ea3f5c5d745278a4e311c7e08fb913921a2c7d98b608a4f149c4618bed181a2d8c5bf8bfd1faf17547d94b17962e004c00780111411149e623852716ce3ecc5c14fc39d3a16d4239c4730da9149e6238fc30a4e3f465b08fb316f9149e4e485271f9f1e2c5aa45278a4e3ee67d98b628a4f0c1c2ac863d0a4e25144a98a0d13ee280c36b8c9d1f4a35f42db861b06ee1492293cfb30a4e2402765cfb316d127265b28fb3170113160128007139d11ce23985210b16162406184c509f62722293c7010e062da44158b6a88e33eb47658fcb188e3e644798a5514a627ac6c28fcf1fa23f347ea85610b6a16dc2388fb916bd11c64fe8ceb0c7a162c30c8589013a11c424885269fab3ee45b04fcd9f722d9a293c5271f9a2d547e9c30713fd3f465b18fb99f723e927e7cb651f7231ba765cfad17662eb45df8bb517622ebc31e8fcf1a063b2a7e7c8a31f621dd652988f28a4f3f344ff830d0eea149a7e6c7010e0e149a7e5c8bd118630624e8c8e111ca100c65249c9804a27244e8891f0e1a12527e4c96312953f1e6c48fc593fe294a292c19d029205340e2852501ed149e01a8527092a001c4ea4fc396be3ecc5bd4fc197023efe5bf868b16f93ef65ac8fbb8f162ed27dcc3890f162e0a7dbcfb7071e0e1c5aa4fb796b60e245bb4fb59f6a0dfc1c48b729f6b2d541bb8b569f670e244574fb1917a22ec5d84faf917a23ca7d6cfad1f5e303434c8bfe9f5f1a343488bfc9f5b3094605868b18313eae35e86bf00253ea67c484810b993e9e1e984469f4b22bc624878b16ca177c5b04fa3948a3a1c51f4fa1912a038c1fe834c9f3f3e7c5ab839316713e7e1c0837f16693e765d087c717393e6e5b285f316b93e66617878b16e13e5e24f874a9f2b091c3b64f93852a3cac3dc4f919e561eda7c7c0890a6a3e363df8ab7052d3e2e45b88b317713e2601e80390b993e1e5a78b4b0ef22cfa7c2c1b702253e0e45a88b318253e0661e87c7185d3dfe6c48ba31c7a2e827bec1b302c9396e72d8c390f8e30aa76bc02b1dad3dee5db8b9f06160eda7bcc02b00520d3a7bbc7230d8b0c5444446c18d8a021c3604f75916e22c45df4f738ade1c844444f71836e04427b7cf6f0be617dc5a34f6f97ba17d459f4f6d836e04527b5c71d0ec907ee18a888903f60d2a7b4c34d06a60c541154047812a011a72dc7c50f9e30a26e9c00900160c8a6e5cc1b0bea2d2266fcc1b0c7e303a571cae317fe179c5a34cb38b56064c2d24aef862e32ca561c0bb0cca2b0a575c8b5116e2ec2573c2af0f712b8e2ef85f516852b7e51d85df14c12b6e504863f14752afe44a8015062e2afa56bc029005a169a569cb810bbe2df2567c02b00520d4a565c03d00761db2563c7b7156e200a559c1f71565) (ReplayFast.packedGroup 6 0x1dc4bd505f9efa0c6c31b88890e463afa82ec24b0ed9416e26887b6a0b3061405680e4a03b22446165011972224445d14c45978224445f24697a0221a5c2f98be70be6174c3468f9b0d1222f41c4879117b6223418383b30ada199c80e8ebb1bd218c42d285a91336051c2848185135e0ee462283cf00b232846b48be4a03b22342b686671d7616942d48de90c6202fc0c280ad02ca11dc2848331010e01e41e784f3194a328234bc69720210f5e18383d68d2f3ecc34b88aea023404480e4f1d91161f8447443d787ae3c7282bc5051969031618383d7018940d61839034a02308243bad01116de2d7c2f58b5d0f1e2db44888774a02b09dc3dc5011a02a4042828c3db11920a941db420984121d521ddc3b707760c3c0a84fe79fce2e02820c5070aa140a61e981c308913fde57d800f002600445194cf592f606740e24209841223ae5b8838919e90e0e2ef8c0a841308241d983831eea23ac5b28d4116c523ae1c488ea9e2f34ac7454e818c9e3c5a475d04f11d608241d983831eea35047fd4d798be62f6a6a0c63f0d1a3a04745420984122dc41c48d40814b068405281509a83082467acff7184928162f98be8841308247f5465b92e20542329c99f1365083632d892d140908266bc860d060e0e0c1ec83b31eea08245af8af514d60834001c69711e62954529899f1a5626c47458f2511920ee41db8653054a24fc4ab89810716000a4f1c0111449000e1528003019e0cd40f589e28007000c04f833513c71ccc10946979f6a0e2c8288b34841b29ac57a830707b201d410688f314aa294c4cf8d2b13623a4c1988e8b07720edc15181eb013e194c49f8943125a26044c889750426054471080730505083603a8ab115ea0c1c1ec86970d2a415c5238a41133e26bc67f833107720edc478809f1a8108261d98f750712010403ac30707b240a2020c60d060e0f640208a471482267c4d78cff06620ee4479809f0d2e05444b989571e7e033a020c60d060e0f6474588c90ca633d4820905711e629545298a5912d2267c4d88e9d08e63a4c19883b9076e32d449d892d0412027c10689e31316256403980750342066c06782830f8a17d436d812b0082152282bce8b20ab1b3c45750299e4a291c520899f135e40a267ac30719e93d361c48f4ca0a7292c74e86d68a8b194c2a250518d121a447fe8b60a09f3e6c45745438a861b6a824c7a10505411e0828140a08322bc81dc5f31611401e24e85a4841b0c1c1068331125a027c4ba81509af335e48238c249af30e0c1d98f751af23faa67ac20d054a33d44cd4d79860e0f643278e8b148226bc67f83b9076e23c44798d25859a1a5434b864f1d16291c4cf89eb0c1a0c1c1ec901515ea2ac44a38c8d0bd625f44b8855f02a2401c02780cb0e4e0cd40f582128abf157c061858a88e31a5481d438388e20e0c5aa8afb171634945bd8667111a2394470878b0f2235e45c450258e062e1a80dcb87100e2e22786c8e511c61fdc6644d2597162e045aa85eb0f162bec5388b831e1a1dd2491c7070e0a248a293c69120610e0e23883071a4a30946118a8f16362d9445e838317de15b4333888d11ca10e41e7868907124094293500b901a307a1c1cb6520162f241c1901aa0172c6c5478f0d201534966929041209141362448748a0971c543a241fd83fa0a5a824d01516dd348e4d38a5306b623cc0758d22a08334948208470a08f40545b8503587a240d2822c5591815410e18d831d1471410674b901515ee29b47db8f0d200d40fe12484bb205540f60a386328da3112436888ae9f930d6c1678fc901f140ee29186d4a07330ac4038c28a06f1c0c602455d8aba1c3c4a6503581923d746a88330a0671c8c14587b8a06315642db502f87a206f4224502d860e0f5c06583309a4b11c469288bd11822dc46218bfb187a199c44688e10fc21e2c6174d2588e234947f4502b8026003c01d5029866205c41dc5027813e05424afc71312bd408638a87e50e953bae38987449a4b0ecc6928aa716662dc45fd856d0cce223447288e108720b043c58c2f1e1a1f8481084089a4b34948088b5e9a4b34941c48d25111a199c47288e1058215b475d83b3204e149c3448eeb1bd218c402d807d188a1e2c2d68b1f0fc23afa293cd25111a199c470856d1d760ecc814878b0a4e3c343f087eb164e38f459545278ada22343338ebb163e149c6df8c291c7a30aa814c88d0cce239447082c10ada10240c88d950b51409e446866711ca0f3c2b68307204b409452a4d25911a199c47283cf11c215b475d830707662bdc21c902714aa40947db84031a1a24c428b86371a4a16b2813c88d0cce15b475d8af708721a244795025933e0cc445780bf0ba616a27eeca5b126a294c4d88a55133e0c1c1e88fdc9a830b346a0443991ca238421c8632a04732944715021830e064431b85ad203f14d475f4d25815a3df2238c75508e2349480ecbef16ca0e2480dcc81115d406640c8764a02f26dc52d501389121632692c4711a4a2dc480a8bfa99e3222c6784d2588e23f2c692420d860e0832692cd2507123a5c809501587123a5a809cd2520231e545eb4d078192341c700500f8aba157c48f4d2596be2d8c2ad863d0d1a34942f58a5514b227ac74e85890daa132c5ae500d820a04fa700c5ed1c01402e3c58c1aa01315a44935003911a)))) (q (q (ReplayFast.packedGroup 6 0x281c34f85d91c7205c48134923801a002c004831114ea227c6478aa7062629e445e8881159e0ffc51e83cf014a25bc5298d431b1231ec1818887110a299452f802d003a00ac87788cb148226bc77a83b7028e068c1668633191a28240a6855b128a248c3d18a93146e1f643a550ef991e2a9c006800b00120c4c4408acf07fe28f4052888700ba19145048633214f06c40b2496f801a002c00488bd110e220469589b111963bd431d81471d7618cc5428645141102961898a79117a00340058009062229d444f8881159e0f3c181888714ca00743448e2707fe28f46c48a5514a6361469589b120a2232c4648ef50c7605d42828ebb12762a144b7864f0c8a2a3c50480a50d42429c5434e27801a002c0048a75113e29e4013802b14fa0df47d78a5514b6384c49a8ed3088e08c4172826b04ae2892647c31114ea227c4408acf079e01740148027191e43ec34486bd0d561afc547808b084629f40d6837d1c4e29a409d85bf21dd389e006800b0012221c440802d005217d40e1844913863a744f886d71c4e294287dcc8f001a221c48088211052209c04590f9836a43de25f85d0991f00340058009062229d444f8881159e0f3c1898a790606221c5328a5f0052009c00e8061150e43dc48088211052209c40d8a2f01162a6c2798199084a06ac0da81b1118218e453e813b14120df4518856101e2179c1ad89a7135626c44fb83b7077216e413f827d029a323a87bca87062229d44408acf00ba00a401380091eda3d0c534814102761b9422981aca1eb20a4413808aa1e72214878c7650ed2209412650ef80ba00a401381450282040c0f147078e0a1c1c48f50ed80be009c015827104ea0b4c18050eb8d7e1af4211808aa08f00a40139046a1d322ac66150e7947e0c4453850e5928a2902871c82d1f19438629a8636a1bf06ac0ef41ad835a078a6f8c8a71be143761c98cf8a10f17ec84350db8fca1f8c03450d980ca018c4004c8f895e12c464750d7880a101c0344ce191c62384202840719c1365e47188e10e8a06546cb50d387ee0fe486950d58e7e21ea869cee500d2145c470428182b618da0f7c2cb03de0a02793c3cd05b63c9a6c0c8931b01290e1828a431ec521de43b832ea1a306b40ef50cf963600440078a3aa0331c6c80c50cd87c61f5446450cb8e0e0c244ff50c987b21914682c3311a0a162a863c3a3141543160d7810e9a7716a42d581951a7532167d08c849f1b22147c650c38022004c01c50c183ba0512409c69b102542fe40c8766a17b1e545e050bb805200b42d74da98a9a36a285cc77f17c142de37f8744a16b127c3a150b38a9e1bf2858c55b0c3542be05580e4a15b0be443050ab921e239280ec88d203942a61988587115d429e2ec9030850707ac1518282a14b17c46be41ed83da084a851c70b129942864489092a01b0774806509f936e293284ec14d0292033a806c39d2019426e6848952a1331c0c4a64d3583ba1bda1c2c3851a69425e2ac8b5ea12b0b0420450938ada19742d4492f925e1a7a848c47d0a6612f2842c67711c93f5e83d8fd693a3274433b9084a11f1ab4354902aa117025c04d86210df134c63fa8d30a107422c841508d805200b454286710b5d422e04b809b01761bf2844c88d0ce2421e2b585a89c9b07742ff8e4ca10b274481184011dc502a62ad8307018605340545083812e026c37d5081806a00c42dc507f8e1227fa321c05513c9187e30f8619029a05243218caca0fb190c2c4507b8f221e545f250799fbe23ca021c043139a24fa83bc7d3119123ae4758754a0eb0aac464438d871a070c22550738b4a41ae23b85090945419e82c85aca0a7414c74550658ab61622475c00311d512ae255856281f3027407c50618bfa16a282fc88d0ada199c2d45049a0c2071a0f9c1f32091413e4cf8330a06b34ac4d34c8b99163a2a7ffcc8b06613fee2b5856d1f59158e2b185b49fd334ac6914f4d9ffa2c42692c63f1d1531161c2903494d715642da4775863a0c6c52246978f6e235c31842098a6613ca03ad0650c6101063ec874280073fac10483d9117a0c1c020838900062d7c3278e8b148226bc67f8faf0d1a2d8c47883b91a4a0eda001c041041215fc1c48a6b15ea0f6445e8307000501064578f9b1d2e3d34104807514a634ac745863f008101d68278e971e9a08247d7868d00833fec45e80750afe22f4020420984121a5c52a899f0eea308c5b2878b0efe1e4460d8c1d1842222c38987eb12223ffa3bac209188a1dd27eec57b063a22227eac7130fd61d12320c64120d531be1e88f5c988b31145b78fb30be62f9a622c6971fba3cfc2bf8209188a2d8c7ea8a5b126a294c4d88a55133e22f41838b6d12222d6c7db83d11c1e0ee41db844706620a9c0a4814d058a0ba4067899992b62662622c69714aa296c49a899f04123ecc2f9877f0f223114619891118de2f32622c7910f16267c5f2888d17be1c4c3f58745040e383c6224fdd9fd21a5c10483b31e7e3f7459a906716c2417c7da904ea0bf199c2b6888d0bfa16a406a80df0b4a3aec7fe86b3020a173423a905f0079419e64e90669fbb18342bf88bd07123ecc7ee85f30f22311234bc6971fd541c618d906f8e462222836c5d31af941ae0a4861aa0d306cc05e4697917a1a5c479506796b624447eb5065836618da831c1c520c3) (q (ReplayFast.packedGroup 6 0x340058009151e0d145198d41141201842278e8b148233fc6b08a610ae63de487d444f801a002c004864f220215b45284061801200340058a8f114a22f46a08a0907b2231443f80611d1618ec3278a5115ae174c79d406190fe2a3c45e830b114a0174006800b00c200245208d2b19fe26bc6b08d890772298434481470c661a1c2cc83771a450d161b18aa714ea229403b80290056113c44a8a850bd6135c54f834506920dc474b434591262a4c1a2878b204e29b2227c8a500ee00a4006800b001200ac1a7837107463cdc518436394ea01dc02f8029001a002c004802b21ce44241b18a3d11fa106c2118425052e022c35e86af08b21294538834f089e0d42252c009001a002c35c8a090d7a2a1c2b088ab0d5e2b6c29a853914f222dc185868906ee0f642528a371f1e1eec37f87c1129a3a12252c30b14ca297c00e84a51c2625341ac86ff0e1208c43b68a9688b314bc005887d1f1e2a1c4558a8f0012002c006805f00c22b7c26b8a9f08b22a1427b8a711126200442d44f786ee3a5a22cc00d0016002444a845889af227c006800b001226e422ccf3b14650d8e53a83631ef200340058009111e0ddc519436394ea439c88490eb150e22ac3448a6514be0034005801d0012116443e888f111622345198a93150a106c2118425060a0d8c2ec8a790116147435c86af1f1e28245478a9b118618f4381894d13fe254c70e8a01094a269c68486410c320f541ac8e4109ae13dc49f87590f12274c24a445994ea44248758a87115600247b689070d12003400590ff14660c1488885570846109404586b90d5e15f456f8459146203c473f44598052009c88b88e50b1e050422c813ca22f00a40138453089e04ea888ca752212439c0058009001a43fc519889f060a1a2403b88890dfe106c211842514f2022c35e85390d721abc5438a0915be230c2b0887b1c3a1cfc1ac82310eb21dac54b5109a1ce29d48848900a21f156c88850fb801a002c004889f221e43ea884d10900160024006890b1b87370c00d510980160024006911714662404486890b151e006c44f83771d2e29444489108a22f01dc014802b1202115422d8348a1cf109487349b9912644221f3c92d13720f9a6e1c02d00561e0c3bb8dc2a22b370454b51138e922a4a888c0c92191443e44f8f791d2d441e3c78a34a1cf441c414883721cd443687e8a2ea21717c45184363801a002c004855b0ab20d8a884c7831525441e0458827106a439e006800b0012006c517800d0016002487350ff80ee00a401583ff06a13de603b837106ee3de453850fd8036439e3bc8a349b9f156c2c54685920e373a2dfc905120113f627d84fd1c810d8e53086b5141101de006800b001201dc00d8881110a1e0c2df4077801a002c004807706c61a1451e890f12222a3c53e90ff21ce22ba567c21107ba0cba342c0770d0a2a3c48a8a7d21ce0d8c56750e7801a002c004838706fa439a342c8c521fa0d8c03b86cd123243fc45783710d0944161678c7aa1ff00340058009110e220401680290ba617ac88250fd801a002c0048077121629f487f8a7506fa24245478363110e220487e51058b562942881c2930f714406006800b001218ec3278ebb14a143fe03b890b14fa0024005800d12122a3c1b1888711020c44519838721fb3a5c87dca511b2a3b321b1c36300ed43be125876686c70024006800b113a298444d8a97113e28fc44c8aa7110e23f4218843306d6174425d808a80ef0034005800900ee43bc44f8363147d43be03b8371159f2b3c4574ed78f1228d26e9c8bd11e12b3e4438881005a00a42e9872f8b561b7e5678a848d3f34ac4638d0313fe1cbc2c445bf9dae2a4a03bc00b001a002403b8a330b7e294434f8aa70dbe43ba6b7c8b11bd51b7e44c8881110e3b342e98df88d3f01dc34f8d6f00ee374c53e8881005a00a44438009001a002c2df8a510b5a3b34519882712021b7c35e8a8f193a2a1a877c6851489374e20d84211ba516fe34285bea08f1a1c3185027804e00ac052468591022214013802b1dae2a4c3c586848b7f0034005800900ee28cc53e83870b7e0f4450d831914ea227c713ca07115d35be045842d0862374a647c6af18ed248e014802703a606d409d469f885e10cc6e945bf801600240068077146629f44918aa7110a16fc51890a5113e226c51f8a9710420da43b345bf801600240068077146629f44918aa7159e0e1c02e8029004e1a7c67c8a610bfe16fc09d81ab03c516fe2df810321ea240234fca7d0d3e33e4543469f8606411c53a889f0d3d2b3e006800b0012281e2f78a34924700340058009070e22648528a69124628fc4b785d30bb2411c530496f913237e2491c8990606365434fc029004e248a03bc3031102017c02e8029004e0c4c1888acf14ea0f3c44f8c8f154e01dc53e840f1c4e0df434f8a851d0e174c2f88a69124705140a081bb01d635ba34fc887110200b4014800d001600242d686670ce228243468a8e80ef00340058009062229d444f8881110e009c015807714a23b342e988af06fe1a1653680a585f609d203bc00d001600241888a75113e323c553831314f222f44408acf07fe28f41e780a512de294c6a18d8918f60c0c5328a5f00ba01842bf89230c761a1434388cb0c1a1b345238a4113d626bc77a83b703460b34646807712e2) (ReplayFast.packedGroup 6 0x1e361fa8350834322cc83f401d803a018453e837d14e9007603b8029005600745388845069e018453e800d00160024457878d14da0e9451885e703412116006800b001222542bec8af140e2a120d0c9f114c2068452844598c8a22d446541ad8ab619142c5405d87ba0cbc1538446803b0074547805d150e018464e8a7c8263193c745405d82622a04534810300c2007402e8a85151e116453e405d80ba00a401385fd0ad604f40d685ca88b329d444f83731d2d04c653a8131113e007453a806114fa0dcc547800d0016002445785d30bd629442b5888d1d9904c6030801d00ba078c53a8a7d001a002c0048a3d0262113e2e98e868263018453e83e1003a2a3c5408a6914ea0c141b98029004e00340058009027a03ac44f835b134e384c695899d13820cbc2248e971d0e2944369856b1d9a233c44887331525007653a889f001200340058a9b14c2007455386ab00c229f40988a3d07c22a0453485ff14ea0c141b98a67089e22d450485731a9e1724075810306b6269c7098d2b133a2704198844708b2233c2be8627120115f6006800b00122424422801a88b3018453e8a7508b23a1a227ca75060a018453e83730012002c0068131147a0f845408a69153629842ff801d154e15f4075835b19ee269c31d899d089e42a4542457d87c217fc0148027001a002c004813d1a42353c0dd8a851412112432289bf1a5637aa00ec06114fa0024005800d026228f41f08a8114d22a6c53085ff14ea0c141b98a6514be00a401388a5116200741ad80eb027a06ec22489c1137a267c67f833111e2350c1b1809d1f91007645883e114ca297c00e89a71c2634ac4ce89c114aa3d8c6b7832f15b6112447988f11a860aac282817b0592067c65b413180c229f453a8131154e22945408a690afa0024006800b06e6389a4c3c9870471248e171843c82632a045348009001a002c54d8a610bfe1aac482890105c6248c711813102062a5c37d4e238bfe299c0148027027a173c0e9862692470b8c5408a69001200340058923011643d441a910c95b70f842234ad7900e3ad254dca9b150a176453a806114fa0dcc67c4a9b94ea22ac5408a69060a018453e8373001a002c004857f0c0215f451e83e1089e18ec32e8a09116a158454d8ecd11222a4c6f58a47133e2534396832e9537113c31d806114fa29d4455830506e621fc44183e1005a00ac6f58a47133e2534197872d2225113e0168029089d2a0653a800d0016002444f8a81151e2a6c31d90a514a22b5c54385e714ea227c6be4ad7805a00a42fd856b0b4d2a7e4798d43125d2a6e0308a7d14ea227c54d89f115092a6e5408a8f001a002c0048a75113e00b40148a9b141215b432e906d0b4d2a6e5408a8f14ea227c182806114fa0dcc54f8ad7154e2a6c3558a870bce03c42b08e7e95af15fc5408a8f001a002c0048a75113e018453e83731176362408c83e1115e28f42e9888d21192a7e5408a8f14ea00340058009113e0c140308a7d06e600a43448a9b154e22ec34c8a610bf615ac8448a3d1fd235ba54dca81151e29d4006800b0012227c08b832500c229f454d8a3d116a33dc07580f11a42298254dc05f00ba2234338890511ca240420490df0df210b42178a978a62022a540ca75113e3cfa1a2cfff11910186030807700520034005800900560d1453883e906a20d2444983a115261e2c5124a01849a1db21a2c00d001600241a28a250f2a28d24e9c80f128d1cd6016802b0efe44521b1c8a506b60694479434594ea0ddc1b18aa7114a2a041a28e23151d0d161b18aa714ea0ddc4528d9515020ddc452800d001600241a28f21146119061f1907681df2294077835a868b0e9c1a2458f8bde22ba199c95310f634244d1858d0e6a0cca26bc56d0b59129634682cf917623ca030ca7506c60034005800914f2018451e82cf11161292167c2cf14d22a9c006800b001228f426b8a3306ee163c3208a8f03ba00a401389b914c217fc0a283a70f1a28924dcc5d919f119064528e968b1f002c004800d09ae28cc1bb8aa706162294014802714a222342be8003074e163c1ad80eb1b2a05022c7caa7117a22947098a55115e36242e98ffb1d9915f6004800d00162944446860121190b3e006800b001228f4553830b114a0e042c7857d14a20b3c547908d0ce217ec75d8a870aae15b40788a0906b61a644d589f71ebd15f6004800b001a28f426b800d00160024519857d154d163e0058009001a135c519888d150a15f62f888a51af9135e44790fe859f2a9c452800d0016002444690ff1e7e28ca0d0c56b1d99018653c806114ea0d8c0d08a71154e0b3c7bc8893094b2a4c3c48a80859f22944578077005a00a4006800b001200ac252834f059e0e844418a250e921e2c54944a58ba600a4013889511262a1454985f10f1629a453681dd074e0512167c5d300ee00a4006800b001200ac1a78ecd0746442c54241a1954e22f418588a514ca297c00e83d906ee34640d083311336267c67f8cab135e291c7b08d891a860d6c16783b920a23a2c46481a5128e14140ba893a83430f6445e830b114a299452f84591d1637945238a411c2633fc4d7835b1b12350c1dc809d023a06842d98fc888b3174c0168029001a002c004863b0b0e2944227d0bb10fe169a1a2c029004e4302030c363154e29e445e8a75114a))) (q (q (ReplayFast.packedGroup 6 0x3734861c01701cd430614a87bca11b0d3c1a58191211942ee189834b21530fc41f98068a11f224c18a8719069e0d2c3a287490322145c846c2c100d141de44987150e8a1f64836cc3320ab1e3c5f04ccb8e460afc665503f87da056c0cb502b85c610fc043883aa04f15ec35b815f0c65408e2bd8579147d402628c819500d1159e2b39008a0070c4c7864fe99f2619dc6868cc91f530fdc4714f9391ca23841fc8cc89f232a1c20388e49f13090c3b34f7995fe00440078013147d3dc638b8719147d3cde48882fb10c91b46368905511951b4652689350da13cae4788d4300560b246464f2186b22e921a9c3170e360c5456583131f1a11f43b2434986a622041a44f0d81c222541a64ee580aa288c3eb4ee38e6221da76dc56d21c237a24eec4db13ba25d276bc0b71ee13386182837306b119460e086510dad158e2368562801300246704ecd8012434a642c00919093b2600490d69d7700248474e858012430a698c0091a6139fe00490da9c4f00248114e238012400a6cbc0091b2d34ee0048d3a8873002421c4df380123c326f3c009207d370e004902a8ea300243a84dbf80123e4a040c009010136e60048f9095870024561407f801201fa01cc0090071020e00480828077002401d4d6980123e2201ec00900792b2e0048aca9a9b00247d44d2d801235324a4c0091291347e0048ee48ff700243fd4d0d80123b8a67bc0091e5533760048eda999b00246f34cc9801235a265fc0091a5932960048db8954700245514c8b80123432635c0091b7d2a9e0048cc89537002466e4069801201a2547c009197d2a1e0048ca494e30024666433980120ce401d803d110a1da45434a3b8a2e128a19cc3390fd628ea536c8bb0d3223ba19cc3391477282c00d4a318a1213c21e2c2b906010ce6004888100fe00e401e8083137634b45478a4514e223a47168a39113229b419c83c50d92349c6f98a30878b221c31983c5067f061c0b24339801226ec6968a451476221c03f803b007200f401b80830d8e17445308c9d14660c4419f833d067209c48798a87950e28b2538ca710012020c33c89bb1dca435c1fb88db151e34b444085511d9129c60048a7114662a3c4dd8d2d148a22047178a39113229b46fc4a718012199c4dd8a8f147634b45228887110201fc01c803d01060c445388a3f14721b1c45285d114c2177c635433f8012220444287eb067e3b9433d822719b90cfe0048887110223a486b833f093e16b2547c881150b19c453ac90f11c129c60048e2f1c5a10147724a6d801229c2504c7910f0628941128a2c804f002401d8039004e2824188836e9413002454d890700fe020451f8a09087d28de158829694172214004803b007a1ddc5424a098012009c54d89071472244c51d8a8f0036223c1ff89bb0626282c1a68a3714aa27ac50488e914f23c9c0c28d311501282600480bf062601fc4dd863b032629b45048167079a0ac47728a510bd6373a536c009137633241138a74946f0c4c44c888f14da23a456b8a37154e358447888f314c220243468a2f14121c6c77f4aa7801222644dd88bb14123324333822114a228942f58aa694db29e45368807146d009e547802700352a6e0048a8f111e0ffc0408a9b19160e8417f82bb11c5322e0048a9b151e223c1ff8081137635c44718a790576146417f80690ffa064c112835295bf227c553c37f115d2a6e004888f07fe26ec54d8a8f0036238c6988a7495372a3c00d83ff152e11a4013c3a1004d2a5e44783ff031e2392547ca8f07422894447891107fe238c3f5878b14592a4e0c781e0951f223c4dd891107fe2a3c17d82f911c600244478d690fd63da40c988e4951f0024488888f07fe35342344a878ee228ba542c769145d2a0653a801a94fb1c6c3b64a798fc228b43ed8783003529d63c18a2c94e3174c56f88871f11274600489d094db3ad451b4a698d221b52533c90511c1274648989d094cb322c671401d8e3620bc881400d90961be2005c88d11110026006800b0012007476b8a9287bb0f74108833694bf158434c85b6940f153442d457d91761a6447945278ac21a2c2db419f9146149a045c5590b7101de318805f8a7a1eda015c19f11e500a61b685d0803b0034005800900ee006c014801d004f1e44512401d80be00b400e8027005643b41b2826e805b0b541804029805600b43a387c1001a002c0048029111628f403b801b112628cc00e8027084210545538a791eea0f647eb88c9073629041388cff048a31ec4048a2e80ef022c006800b001200a44498a33070e0e24522807714d9022e2be800d001600240458d1f145d1b7e08285ff1a9d15f601488910dbd022e0148891150a00340058009112628cc2be8a7d070e26e4530808b154e2264713408b803a21f4410876704963674219808a8afb00742be889908422a9a2bec00b001200340148893146601dc51283890012002c0068029112215f2467c2df049d211606481268e6b2324397cd2b137d00a6006800b001200a439a8a24889f22cc4654029801a002c0048029148a370c03bc01d0736409a014c00b0012003403b8a33089e28bc44d8387115e174c016802900561d24441872e80ef007403b802900560e5c1a741f183e207a419742c7858e111a227c02d00563702030c09d195900760308a7d14ea113c53a889f0039) (ReplayFast.packedGroup 6 0x333a581c07d00f601e47fb8099012a0e241bb838711362bdc57f8e89160d2bee03e807b00f23fdc05d8b0f00b22c6c3278df5163e3a442f58afb160622dc73988af148e21ac4f5899f0b12338c24482070e912bee05d8b0f00b22c6c2f58d19115e2bfc44c842b166503a64338e9680af02ec5878059163601ec03c807d0bd6339c7fb805716060c64706405780fa01ec03c8ce71fee2bec57980bb161e016458d85eb0606193c6fa8b1f1d2222dc1ec8e73148e27ac4cf8057115e0cbc4358207209a162202bc07d00f601e47fb8097012a015c1b8837715fe0c74074836b0275339e05d8b0f00b22c6c2f58df5163e026404a831115fe227c457837106fe398a57dc0bb161e016458d85eb1c062bec1888ce69c0702ec5878059163617ac181838b019226b458183191c0526b645b83d90689248624e85ac8c4b0384191c3a5069d02ee7418e471bea2c7c44880591d222c2c4908e9f135a005c24e856f1d62385c5898e050176222431285ab0c1239ec1918eb91cce2402312c59b0c493816589805916362c2c2f9807d00f601e46fa8b1f1d623fdc44885a50c1239ec7024e179bea2c7c44880571c2e16942d685fd01c926b64908b0b1d2201f44d684bd1d721d924d6ce4712423c441228aff1616016458d85f313593c465858e910ece3ae64108ea69d3f37d458f8099012a08648734e77897a320a739c3d91191248602c8b1b16662c2c7238df5163e026404a807b00f201f47398b130bba228c31286091cf62bfc4908275044a3cec7fb4e7396662c2c02c8b1b0be622644578dfd221539ae0ff824c9a2b08c468a412d92d604b2732c1f70455396644783f511d1394614a87b899fb15cc67e4e4b802a03a270fc0b30c6538264838d709c07346457f4dfb860a0d72673c95115fd333e5838b2b9bfa2c2a593ce7d11e124de3278e568d2b228c34885590c9e16d47888e5689ff141427f86dc8a871a542a1484583860e44422419f8baa067a492c47d097d18863ed88e080b3016458544ad924a0ba202ccccf1bf612b459788b10c42382449b8059161e026c04b807b00f201f444c8b27162617ec73586f50d1223bc52a899f115e1e542fb877d0f122bdc5798b23163e39ec4488aff210e02fc0708ff707c20c141984b279c12016458786250bc6180473b4621895a2cbc6738b27116620147048441199e24dc02c8b0f1d22026c04c809716561bd43128b130c4239ac5998917101a226459188af0f2a17dc57b8af310be1d943e085c71c052cae704805916562c3a673c8051d4e026c04c878919cd38266678b07122a3a9a667c059161e420c2e985fb16262c2c44e8ccf1bfa2c1a667c059161e420c595c5fb1626180457985d31acd24de02c8b0f0cba24da02ccccf00b22c1c5958b33161622646fec099012a01ec03c807d115e1df43c4879506e22c8c58f8af71bc209d457f822506ee3fda32cc6591195016658580591d3d195e32b848f0b11016602c8dfd1626176467c8e87071e2bfc73d8af69bfb2cac599889900b217fc7288cec9afb08c46704b2b9bfa35f44868b0712122cac02c87770f222c8c57b8e871cf62bfa6fec5d30bb2188604d80971626188435586f49afb2c2c7398ea680b315fc6be908300b216c43034df78af22222663c57b198d366e10f83509afb016444e8af30bb6026404a8d9b122a2cac3c18b1f19f243746be83711cc9366e57980591c962c1a513ca5514a627ac695858900b7231c2448d9a80b337dc5858af30afe016470f805b1bfa396202dc5f11c11016602d8621162612b4597809b0132025c03d807900fa0f3c02c86f921161a243508b3316162c5c44c88b108b2290467f878f11de390c595405980b62bcc2f89127095a3a4402c8057115e22645998909121a2cac2098791223d016e57985f1144e449489384ad1d22016402d88af113e226c44c8aff16462ccc4848b2b0ffe1e444158eb8a24f2bcc1c88455160d44962f88099012a422c5998899115e0dc41c583931cc9398e7318af6944f2bcc2f8857f1c3e289c704d08b1c11289e2bf8e1f15e617c45138b2b12123822738c8b707a6232270fcaf306e20e2c1c98afb15ee224c1128e1e895b12b44878e709bff13bc31844ad895a2c2c3c78b2b0fd637fa891c2970f7d447623c8888895b447425691219116238288fcd8115ed447633089369d73358c57b4e5186fa39441c88eb8a237041409d5119869e02ac66e4fe18ab63f8288bc481097d44564888d70a2270aa42235111920a2392885ce6b160d44260b183cc9d232c2c3be87891d21048e09186d69c9f1f14727510182c618da87fc47b094543ee23d8a3aa1172c4c355908aa1eb27fc876c9a7198526ee2b08fc50af9189631289ba9cf7026404a8245073e09ca701c097012a01ec03c807d028604f41d2839f017e3fdc57f830507c20d124ddcb0b1cf62c8c2d88099012e025403c89bb161e26e43ca83711c062bdc5798273028a050c12290eca1e705140a190ed815604524ddcb0b1cf62c8c44e85b10132025c04a8079115e1e541b88e0313762bdc1398af3002e091408a81429377026404b809500f601e403e83711c062bcc0a181450156045407089bb04923fdc139838915ed43ae44a80e10b51439e11f826ea1c31f8c24d87b70a76121a86fc2fb10b9436e2018a86a1af233c1b750d38326)) (q (ReplayFast.packedGroup 6 0x21fc31d864516fe29a47c7863094d306e4788428180ae2b4c5c68899115e21fc8998a690f82355c5c08d87170a1dc45c1889111161f643fd8b7b17162e1c2ac88b11c2a20343848a5514a625346958a1d1cae23243d287a70c76191426883b516fe0a045ba4d878b620dc45698b8d10fe21f47bf87670eca361c48a90c9171622c48938b731f6a0e0417d8b3710c6077429684bd08d2026c23e83cf036218e44648b7f148233fc2be4d87989a3cec7db4d5794d21f045698b8d113244cc43e86911aae2e143b284a920c62e2c44687db16f62e1c2ac88b91b0d418e2548ad3171a1a545bd88912189355e3e08ad3171a1dc45c1889111161f645bd8b8b170e193c4588d8f1c2929a65698b8d113222bc899887d1fea15048968b810d2229a45c28771170622444458b7b1716193c45886d51aae3582534c54110fa3dfc3b3876505be14b47fb8a69083e358c7db4a6983622b4c5c6869110fe2dcc7da8c4d21be10644888b7517162c8c52c8e9d14d22bcc31d9062a25b2de43be8795170a2d546b18b73189a446e48a90de9feb2b4c5c68899115e21f442d885f08be31347db8b731ac644aa569cad316e644bc47f912c95a744bc7fa86bd16fa22743578ad311fa23fc1aa911b115e3ed47bf8c6322730bec7a8511ba25e3fd435e8b7d0d5e2b4c887cc4d19f13fd689788ff037221f47fb82db1fea2e1c3dc911b1efe2e0c3ec8c629feb44bc47f8ff51716222c88d8b829feb443c5c4912f03723fdc2168b75118244dc5b9830b113e0b548858b7711fa23fc88d8f7f10ba2e0c5c287c111221c247388b7b148e3fd44a6510fa25e23fc3bb910e930b26144be5137886610c47fb513583ba1bea897d12f22672e24898c78f16f144be8978821225534666268d18a25f24044858b7712122e048968b7316f217cc743512da24e44ae5c291298efa2de2893c87d1ac61d52892c6af223f209c480511b8ee2443e7bf8b84a21710942118ff6a1f70be423450e78ee22e12870c7891705437635486ad1fed432644590c5970643063c48b78a117015c42e885b05f2153c6868c8b11cd4226084807ea10706d405e50638c662dfa828c52b20814136529849681f703ec03f4e799162395c4528e78a00b22c472b8d8d1b113fd62ac855b16fa1ad45bf4fdb9ba636347384fcf847e09c27cac88110fe04240af80bc9f1f14dc31981b11fed3dfe0dc887d0ece1d9429c809a9e77358c5b94ccb80ae13bc273815b02c601a466580809e231a8c7fb4ef59b1a3eba75cce571cc21f3c5c3881917113abe1858e889d4f2dd41858b729d3f142c2794e918ab23a2687288c69d0721fc73dc6390c6206240b24e7380c61a1a733c0b302c9398e02b8e0d12011cfe02b800f1d0912c67408bef0c8a3032206c40d0c7218c40c485150d0d12be08185ca81e715642ea8e1d10f612c4257873f01e5393e35e8e479062240270bc2e3107128f602b80110026003c51e4e0d836a189a701c2e1013137f608685ca8133015c04c461f9186187a6a6c55b1c05000e1928002998722846fe44dd8e4213721bdc37b1985163e44c858e9487229452146819122353233ec67d00ca1a0230fc55b0c3d38164598e4e9c070c1c8644e01916e41426a0c8b71a81000e47680029bfb22e47ed4df9917a3dfa26ec4dd21c137d644a88e49987228c6614def860e443a521c3731485371604790629b872a548024d55914a0d6227bc89f09ed35363f690b499db22fc7fa4ce78a7a3e3a66ec8831a99333e45b8e72966720947c44b2f8bb238e22bec8a30af9297e4518a5e902722ec4094b2b8e3e3e52591c8bd1b112bbe44a8aee963f22f477a4b1b8e46430253ec82b14f90a962fd908883e70a940f94b138e2e3f3a0fec2d903f924962998924961f1ce487d4a3783ee28da585c0b321892c1e02b8011001e004c5174af780ae00440078013148903a602b800f00260044565409b80ae355204cc0111b8501f61f788e480f7081c244874680af015c58540798c9e3b7202cc893002a087c66e405780f23a9c02b80e900b2026c04c807b1232219203dcea700ae026c04c877d1b8a217a03cceaf1bea2c7c753889900b22c6c0748b070be6015c748807b00f201f43ca8af71b0237e47fb4b03863e222257dcc9d1fed03a602c8b1b0be603a457d4aff8ad6222257dcb331132016458d85f31bf92bce346863f0da903a66fe889f1bdd0396188810507320dba05dc01501c9015e6fa8b1f0f821fac02b8b2e812f005c0b240579bea2c7c02c8b1b01762c3c327805711262c0c04b8a4701d2231a04bc059163637d458f85eb00fa01ec03c88931fee193c4f588af1a3221ac44d8aff1c022c8c5798e7b1c8d025644c8e9680af015c589889d00b22c6c05d8b0f0baa2cac6674057999e2bec02b80bb161e016458d864f0bd633b452389eb19ce025405f858b10d62caa04ac3711bea2c7c04b8095069e089457b839306fe2bcc88d8afe99db015c02c8b1b1d2201ec03c807d1e0a3bfc58b4ce780b22c6c2f58e971a32226457f84211665333e57d80bb161e016458d864f1bea2c7c6678ce7148e27ac2f58e9710d6226c2c48b2309123ac47234ce7999e016458d80bb161e193c463886719d9333e57d8371160e37d458f8099012a0e3c7314afb95f62c0e581807d00f601e47fb80bb161e016458d85eb070e) (ReplayFast.packedGroup 6 0x15bc530823f16c21e545ec4f478ece3d1c3b451658ad6458e3be8bd8a2c32d841c78bc4902f226463d8d43102d444e1569112a2bf06c40b3515d8796355a67dc60d15d633ea6dacdb516ce1dfc61350db985a1e2c5b7405780ae436a804c0572011423602b908ca177015c85d4fe980ae3fa27c9c0571f25423e02b908e8d0b015c34249d180ae2742004c05700113b3602b8ecc9d93015c7644ebb80ae3aea742c0571d0934c602b8d309cff015c73f4e2780ae389a711c0571c45365e02b8d969a77015c69d443980ae10e26f9c0571be5379e02b8de68ea3015c3a84dbf80ae36fa6dcc0571b71004602b8010801f015c007401380ae004a7d5c0571f55252602b89489a3f015c68f47fb80ae1fea6d2c0571b49343602b8d0c99ef015c67b4ebd80ae3af2555c0571555333602b8ccc9993015c6644dad80ae36b265fc057197d329602b8ca49547015c5514c8b80ae322a635c05718d52a9e02b8aa6955f015c5574c9380ae324a54dc0571535011602b80448c4f015c313406980ae01a2547c057151d2a1e02b8a8694e3015c53843e7855a0f9a8adc5ef17b1456602b8099001e004c008803d0ed5455e3ed87baa2ab015c334866500d1454e2b0868b1be145462b585fd0b55453e1cc8c8581c232128a6c2bd045d452e02b804504d5452615f8350a28f015c68f87fea28b220c43e91438a2e14642d6514180ae08944498d810e92145c8464f858b8e3e1289fc6f70df614442a950a980ae42a2642c0571e1a0d3c642913d857a44ee0ca840ea25f0b0415f83488e5f1cbc738512d91163b9a7b4c0dd07463da2893c64f1cc143760a980bca193015c54387b89093015c1fc83f7078601a455384e70c690036424800c93c7015c00989e29c1b015c1b787691c1a1d9a82ac77720a941a629b90638ae618e467e86311feb06243d44f91973e3e3e3bb8ba29e7702ac0874f1185c20932755c4a30b59399e02b866f0ce601a2569c5dd1be129a63328636943321cc43886911d5527a646f8c43116a306246fc8b11176305a3f4cc3f1162310212ec057142a399c3f088df150e1fa40c4819314320c4c4f483cd06a21ebc3d68295045609743ed87e10ece312a50ccad3142a286473387db14d21f843c2cbb50f0a2eaa75cc7bd0f6e0b7414b4e6780ae2b4c47183f5142a28647d88bbf080a3b2428581951b0e399c4158a691d371ddc5db4a1b80ae0044007801314352b4e02b8a1514320ecc7e588c315a61014764819511be142c7338a691b0e20ac3bb8c109b0f361c3db4e6780ae206c6dc8d878f761c8c6abc2db052d2b4e4618a1514320ecc47187db14d233c43c18c0e94d32eec4618c149433015c335866d1d92389a50ac0571f2223824f4c05707ea389c4728193069927364428883036e41a24c5c53308fa13c2421c87f0cc618ca3e9c05709ce01a433181550c651f4625e801702211ea60d78e668f2f1bdc42986f48ebb062c0ef45218c8a395a1dac15b07990a061408b368237046c2e9887d076a2de42f9878f0efa1e542f18b8117122e145aa8b7d16661482321c2d510bd148643f8ff721ba11ae0da85ca876b046c43e8b790f1e1df42f18b89170a36745be43578492020a140c5f716f107be4068b86823744cc0f782e302362df45698b8d113222bc43e82811fee3674895428186e2220443f81b9036a06c42e585d105022cdc5bc877d0f121e545c28b8316aa12e43b1836f16e6313417d827304da04dc10c835685030e441c08b77083e2dca0f7d12b00ae07bc5c0811b16fa2b4c5c68899115e220443f887d1efe1d9c3b28b79224e0b7c25d84b90f1e1e245b98fb51fee2e245c18381047e06d40d8889111162cdc5198b7b171602f405f80d10ff63fd42a085510a2218cc5bf8af313d206b20f7c11b16fa2b4c5c68899115e21fc43e9131171207bc8948b851b3a3dfc3b3912701362dcc0da83810b9617fc59b41efa2622e2489582e321ba0dc4440887f10463fdc0da85cb0ba217fc3b18b3706de067e1c08b7282372b4c5c68899115e2be4537888110fe0a0440282e303de2e140cf8b8121922e2c4588f6114aa294c4f58d2b02361e0c3c8878f17062d544488a6916f6231c71c8e4111963a6c3e087d10fa602fc244817d170e24fc3a3882d139a08647fb8025036a06c42358357817a28ca08dcad3171a20145c2819f170243245c58f6114a634ac52a8d8513d622c444c8af914de2e2440c8b8721822e0c4488a6916f6231c71c8e41119615643e687cb02fa24fc4ab89cd142a0d5c26385b9013a046c0664357804a1e5c00283930199067e4028ad3171a226443e869111ee29546c283b5171622344458b7b170615640cf87830f1616d45c48b55095220643b48b87048a22e43818b7306ae25321dacad3171a2264402869111ee296474e8a531a5629546c289eb05c62be4537887f11620ed45bd889117061e0c75c8b890c7618fc4118b7f1fee11b60dc81b10c650ed62ac864f0b6a231c2c585890daa232c28184c7108614842a482ad02fa190a0f7c281100a2b4c5c6889915f229bc3b887770efa2e0c448888b16f62e2c2ac88b11ec229545298d2b143a07bc3278a69170107be50c89eb118e162c2c488cb0a060ab40be893b127e01544c589cd144600943eb870f0aba11b423787a90eba0ed40f74a6991162e2c4488b7b05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x452a8f4c89901822274605889b186e38d45f484b91472042c8e991e78f2a2dc271ac8991136030461b889d1816479471a8a390e3a15d42e8836d0ed138d644c889b018238d461b51e5821615dc2e851e3883e026c1888395083a478639f836ea3b700446d651d78aee15d451c51d19046209439f51c190c6216c15d82fc818310cc0604e859d0a2da2656c981127d0e363ca8bda86af13bc75c40c1913622748e08357086210ac1c684210dca1aac06091d3018e32b46d6c4b90976003c01e4cada36e17444418577159620846d640c784921c7c00888351ded030669086ab11362d2c54a8add16422f345db8b0717e640a467e85d123a2304443f857703ce2f840608c35120a16fc29891db0436343437c88e5031a077a060c5f1072221b4435886707a6191422c8a47148229344f589af126a195c0d68589076e111c06380c109160a84656502991361aac3138be1120224248ea4357886210ac1c684210dca226c44e83571696300c5e68c1d176e2c1c1c886bd23ae30d481491dd137e3044695857319fa34dc2998994a3af1af463b906ca3a346dc2e88577145d0d5e218838d113a0d5c8e98b610f22301c8e88a618026003c0088a60a3a70c441cb91a486af10c41c691d311f623f48ac84bb236e1744441857706ae1db28e9c38d0862474c68591d71202189c41a8821236e003c4f1801123bf1e4400d51d7886223fc35e9158a3a7357404d51d18f1640f43898c00a387092c6f385d0a07b1e546ce8bd89d0b1e44619438d913647448e98c1d0dca2d2c8e1810b01d60c444368867085610c4210836706da2edc7428bcd0d7a0e448eb838d18ee30d41e9902923ba26fc6088d2b136215cc4b4cd37077218ec81e438d983a2f340e183910bea30cc48e91df111e0d341a580bf024e25a44e0838d16d2089462551d791362f340e183911d0a1af45db85f501d6475c73189010a6e418c60891dd186a223c8ef834d069623944718193057e146403451df98662f341c883cf078a11244e08969025600fc3c8827316d147761e991dd2051475e35e91d6a3bb26fc6958cfaa3a7470c08586ab23a624248ebd1d71201476e3ae86fb0df217ec8ecc19301cd475e41488271d0947563c78c32a3a7226c8e8906c860309cc13882b7060147468e1810b238a0db48e6876d097610c439f51cf80d2127c2d251cd8e3e1c7401c51c3913622748e0cc0317b20c443c4879518022d848d9c713072e45028d8c52d09791b968d886e52366470408091c508623a148e180830492472e38f8766a393180473385a8a38f224c10f834ea387470408086e5236246cc2188e85096e46cc8d891c10202470c8e2c835106e1cfa8e1cf6b236536be4478daea38346cc37291b107320c441b78249086600ec3e9809aa37f247448051bd808e180c0a051bb857a103a8dbcfab0aea17428d9c6e51136227460180e5236615d401d823d16d2226c8dac79517c146ce44d889d180646c42198431160e1af408280e50dca174425a8be1007608f48d7c79516d11b968d891af07320c4444d889d002a03f4069842106de10cc04d86e51806435c2bb86bd017a3fe42e885ff0a5a14ec8da825f04c60d241a78187111e240448e840f225e217a372c399062203f41b791b10866026c21880d3235e22741228835236646dc8b280472372050409d89010dca180a8dcc047028204ec3788602a36f0e6418880fd06de10cc04d824501a6005405e91b708661ae473a816900c6061c1158348a36f034c07e8311017a10841cc836f0866026c41a8245008e46d60a0813b0306078c3788900a36715dc6f386bd0ba146c644c889d181603948d6c899113646b461b51af9136226444e842b181630dc07291ad848a3fca3e9c4b7106a3daa3adc6a70fa50b2e0f482cb05461d6a8d5c559114638724e9c81113a546a606e834ca34f223c1fa8e59069a037466451a5848a0dba8d1c5df1162193c8d188cb13721a442218ea31ac1468e4588a4119fe35828d0c5ef17bd415e322861c87f70ff41fd8068858f0b1c31949858ada37a4163c63102b6139c034425587c20b1c223832f00ba09543adc239130a084a030c8b1114a1d6c385806085530f8445889c1148e295456d84491ec637ac1548f2b02f6415a8cfcab703f935462238d51065d4446338888d2221467644d889f173d466e1cb8311211946668cc8b3d06fa2ce28ccc39107022e428cbcb4d07222f3a868c6fd21a21bca8cac8c1117e2ec28c9cccd111a462c8c8c8e311c219e4764406187c20dcc18288f114aa294c52d899f1c2634ac49a835906b637ac64d805d066207c40bf850500c10e36173838ca31f085c1a5518d91ca23848c5c7f11d91460648591811052209c2128010a313301c8c3c777180546163bb8c06a3070a440085181920206e43578423002145fe3c18c06a2fb1e2c5b0517b8f122f6210dc88710fe086c2028350a2f31e445b0517796c21e446035175897a1db27cbd175080a101c7cb5175910e21fc1a891750b2a34c44745175910e21fc071835087d70fb41f58068a2e721fc441874b093e164c8b8c8e922df0fe41fb8068a2db239447083f91a6145ae3c78bd8a2d3134c65b4f9790fe220c0348d311f2d459e1fb8d1e9f27240c7c94605869618141a84fe9921e3fa28b2c56b0ade220c8b28c031e8e15ac8b28c030ae2) (q (ReplayFast.packedGroup 6 0x25b4480882112d5268600a91e5086210cc6d6496d886210cc47d80c71b5a4564041871d188a0db43b6496b9aba18542188433018e003c8ef8a2491370f64667886ba13e0ee2422c31b00fd13fe05f9086854704142ff85cf120210cc313412799e623942018d30818b226c01f80c1a36a2da201fc1e7113622740938c03007e1afc35e8431160d00fe060889b024e2e1444e8c03007e2fcc7fe8b4b0716094c0f3886d10ce10ac218842108662edc5838bcd07a22f842fb84ff0bf630740e18c6f138226fc4e1899f1a5626c474e832f018a0edc0f582a289ff049c44d889d180600fc5f98ffd22ca2f8402288450b96042c1b3836d145e1e248e2827085470a8c44d8b21152a219c3c787891866084c63b8983186a250c27f8c9a908b226c01f812717e6227460180c1170a079c4368845085610c42108bb71f5646dc5e683d11ffa284c1b3836d070e2d2c2fd8c1d008a31bc4e0899f065e081c13848459136049c0f3889d180612d430ac4310866004a093c89d007e079c09386150e261dd68bd8c008c3f1abc2df461583ce00fc093889d048a36642e2d16b180d049e1228433024e1c7c2e24127848a10cc2188dad0ed610c46d68a39106a379c47f80130ba215ac528403f83ce030444d889d0afe00fc5be8b850c3e079c060803f11362e141228b791b321e3c5c4403f83ce227401f8371070e0e2c093861508422f1230ac24508422cf4082836f193e12e43ba4127807e0e1c0f3889b08422f3201fc89b03ce185444e8c03154a04145a585f101d6043401f8127186a0324436886b08422f341f08331134234244b5858d025213345f0403f819221b443586ab0d7a1ad460e8b071822090431e858b1a0e27bc103896d108a04a45e6803f07360bbc1354127913622746018105169603242f8810d01d6079c436886b08422f348148bb707a20cc44d08d0912d6162c42281270c7630740dd85bf120a10c437c85310e7d40a621581e6954b227444d86151806079c5f08aa5002e10c481784bf20521af461a8c7723a940be8f286bf147140a644d861503ce22746018be10bde2a948148c1d0c9e005c436886b10ce12fc28e842b176e0f647458421148e29045268bcd13d6267c4d789350cae40b402e83b7205e111c1628dc2a05315dc00b86ab23ca172c25f89250bfe14ec5a585bf085630d45db8def182218c43758900954b079c219889b0c2a2f842f7889d1806079c436886b10ce2a9435591ad145e0c6c11e842106de2f34215839f176e2d2c1e8902901920cc42e8899b1342220c4d78d09076e163413b8491040a471610c8c26a35b227444d8615180646b40f34aa5913a226c60181e7183a2a9451791ad8862311600984b5236d2a9618d823d08420dbc5e6842b073e2edc6228b4a8c3f10cc21880c71b5a28e4442861e8c2b079c2198615113a2f6444e824503ce10c453088350ece1c4c3c48c008c2b1854552831d193e3fc625c803c9bcf04348e24aa5848a15fc0f38433086236b451c861f0ed128e68f286bd001d187e38e8883048a10cc2188dad239a35a41b785d1073e1aac3054615848a079c38f84330b8b031c41b8766895b17c42f78b3e83cf030444d8899113a21b4435886718162a9461b8b8d16622bb425688870ad615cc8eb8bfb1832079c12485c506de0dc48fe91db23fe2fa45ea8bbf0bde0f4451c8b71073e2d4c0648331133626844ce89af138e34244df83b70772162c2c684470542184430a848b0c3d28e644c8ff08b8b226444d8c37113a302c25691d7049217144418768895b226444d8c37113a302c25691ad021a042c8f3824b0492379c04c8a390b9214f47b551e7a35a226444d8c37113a302c08591cd06d60d9c70651ad895a226444d8c37113a302c2e58be9235a47bc8f351f787c211228f3c7890ece1c4c6175043873e011c09e44ad91322fa48f38899113630dc44e8c0b23fa2fa425c90430b82174c0608b8d23ee2f541c38b31154a21b4435886704a609148d2839f16a647fc5df83d12402111c6378449184a06fc2fd8bfb01920cc44cd89a1135e34241db858d05420b14247878f095948061e883871132226c61b886d10ce27044df899f1362383c19883b9076e081c05f8789028e09dc61780bd0e26081451c51ff89763694213842922b147f644c8be9113247f43c48c2ea3df47a48f751fd9132226c61b8c7d1fe547ee701876898fb1c4c63e51f79132226c61b91f7048a22647f951f7a3ee47ec44c889b186e107c8fe91ff083a47b28ffc899113630dc8fd88230ed547f638f876d1046209400851fb9132226c61b889d1816476e25d841f083a476a8fcd1f5188147de44c8c41113247d63c78be8a3e712e43b651f18f222dc28f5c39b234938d6122839b1c191b9616a88608183226c44c889d0182302c61b8e350dca171c8e98ff28dcb030444c889d181647ac8eb86e483c3062c0f046e591321b94060889d181638d40dc91f101361aa41b6889b186e09141b291eb23de17347b5876514721c4c55f860aa3e322640608e3523d647bc44d876b186d47be0dc853d05c647b60078013147147ae71a88991136030461b889d1816092438f91eb23a6171c8f4876ca3d722640608ff2a3d314f40dc82e3002138d644c889b018230dc44e8c0b0dca38d425d8be923d2479c124839723a6085c0da873f05aa) (ReplayFast.packedGroup 6 0x3a9a96acc051ac2307a969cc2f0ee230da968cedb20be4b3e0d99222a59b2d0c2f18b3ea5972eac2f98bb2a59317ec6a752c7a0d6128c28a8630a58b003c0b25293a526232c7308ed890134b14404880718614b16619880d18714b0e16d82d505854b065ce837717054afe6028691183d4a1e0dc9286a57b2224190831f1ad140de81b8c00a577385490052b99616173a95bc6b5243a189c480453f8d7220c429f521d8d6a4872941c31325054ad60da873ea5672e843e28ba2a5630d2c1a4831701cd4a262bc92889eef22247bb831700fd4a2600b84ef25114abe3318068a5532fd49548bfaa55b026c3b652ab86a20d2c1cc80e6a55338545f952a7832606541a8528f810e4a3a952c39724c54a8e0788b3aa5431ddc61f529f87f6421290cc31124314a762f885d9168532964838ca4a5370e649315299836a06c403f831d01794a5e1ec83d316ed4a5661a877f16dd4a4e5da8d371795429e28a84a720d6128c2b686690c72005c853529187f60d32372c2e30dc94a3e044843ea51b1454251528b86360c740415289a50a18e2943c08703623afc31c52858312429a941d0a906a14a060d8807f0af618ca93fcb9d07022d2293eccc724ca18c2880c57b220149ee0f88254a4f30fec736c3171cd9226e183889aa4ef20ec07452758bc617645eb501ba0362e32939c50908ee128290ac3fb06a13d7e90a8baf1ebe2cea938c30707a20ee2937cbf924db26e4604526b870e26e2694cd2914ed49a65e78e151799499e0448434a4cb3afc23b8082a4c70c441a741ef83de2e12930cba706ee2e3292fcbdf0be6306a92ec38b115f00fc457525b8efa2f3292cc4750979495e5da92558f062eea929c3a506994946287855095a715b48358630845b08b416140f599fe360c479887101ea22e45f18c3115a63012927cc370efa2fa262cc00f003531366268c58a49b2f0c1be8b94a4970c446d752498d7218c4923c5790af6020a922d245117a22e45dc5245977e230461e5223815a488a921cf8b177a230461d52418af215ec040523f9cb6232291ecbe30bde2fd291dc06500ce103a91cc5bd097948de3c18c408f87396c3e18c2c851f0a3c1025235885a10bc00847c398761f0c61f522da3de48b2919cf75117a2ef2918c2e305b61ee2917cb710efe30da916d211188548ae45088a5173d48a648a8860a35b46b45fd5227837206c431a5225886610c40085223830a05926bbc3071aed48863b681ff1111487e5fb8559180d46fe21091bea43b15cc2e4521b991623a290cc3fb242f0e541a55215975e15645d651dfa3be2fc2909c6b90c69484645888b91875483e44a834aa41b0e8c786520b92121bca904cfb71371481e64e8bd2a40b47f461f5203988630243488c22a3cf479c6005201983a1a4460151ff9882301c3488c20a3fb1ddc61a4eef91423bba760cec118521c2461351ef916222cc61e4383870630928f6c8e911c20fbc48d51e78d22306a8efc64f183545fe8bf8c008bdb17b48ef8b410bc22fba8efc5d50bb62d1a2f6cbff17d617b45a148a7914e22ac4548c02914f2e5c4538b9ea3ab193c5e451c582b606441e651b780d2139c6dc43b5a1520ed28dac1af01660452208c06500ce104289ac915226946b62f585d9184a1a846054dff8af237fa842c22507420d22551c913210a2a8a8d4c8830e2617342e58539222d3a5e01f8e96a33b00448f650b3922a42ca8c9c4050fe63ca23c6c88f06261e3276dc56d1db63afc31b4d95807e36542d2517b8cce15b44488df322421f84698818703223b6c31b8ebf0b5945e603483fb235143762b0868b0bbe16d281ec89311120c5418b803ca05321f4442834e913f2e8c062c78f172500fe44f803f018a2e4a7e0c7131f73086466a4fab89123ac27aec317062a3fc2778d1650bfa43aa6f3c88f0bfa33cc07085a90a2a347c7648d2584420d22062c89f007e03143c78ba29a1317242e584bb02061cfa683c783173933ce44a80e122a12a9607f85d094731c4c3b34a2f82923f0244cc38f1f71031644f803f11322e9c8ce80c51722242c4108901113e00fc7788899174e03145c886bf0d7a108c7bc49c385be0932098c6bf02610316062803f113e25ae5ce88ff8f122e4a44ec76d239a33f2436c903232504c635e8098818b227c01f919d1de222645d388210e261d9c3b284b9018a0dc41c3838f16e62d5c8a0823f062e28fa084c6ab1c31031601f8ef1233a226444f8ba710421c4c3b284b91b3a1d9c5c9879516ae2ccc11f8f79147e1afc2bb81090b9604c45b980c51736079e484890082631c4c4498eb1044a0c5c66a8a9b0b3e4372062c89f007e22645d3919d10423bc43898d9d16663de42178b8f0d7e38645d283d30eca12e43b3823f147e219c062899f148e232c69281310c762e645ca815f1bd1031644f803f11322e9c8ce88211de21c4c6ce8b331ef210bc5c786bf1c322e941e9876509721d9c11f8a3f0aee04242e5886d10ce0cbc1988207017e06c406280bd137e220469587450f82326a062c1090aee06c47ae80bd167222042fe8cd4807f031444e88ff007e2d840f387130f1630020f3c89d007e23fc5b080c503ce25ac2188433207a29824d0c31d06360ce24b6c47d097925ae44e88ff180e00fc8bc48ff818a00fc0f3896b0d7a1afc47f843122b123fe47f896b9342))) (q (q (ReplayFast.packedGroup 6 0x4e7644a80632739510e35a8900a88303fc01c543f979234dc5d9515d91fa457431c543da5ba135a4e2c9c51c2950ee2fa85f117dd50e65a085eb168d50de0b180829fa722f47e9543581be424aa19cbcd070e2e12958c3a107fe223c3338aa70cda08849585431911e23a492980dd150d50be1108068a85b2adc4c2542b8ee230d2a14c76f1841509e1bb84f8a84b0a541025423870e2cdaa10c18b031a0d32a0fc76f180d507675e88e0a837028c06754199222239c23481d719914d4618f9350a82f30bca0ac78917d1504e0f583b6a8230c7c1e6540f860e251271dc6311c7618d2a06c667111a333431088e119923af40c38edb09ad502e2ac8b94a19f004c86754098742088413553ff8ada4ffa781c8b91e05501e1e88387088d50165d7830716f9500e5ec869117b95006049808f0db94ffe44685a4a72322549c853fd912a0fc4110831306954fee5e085ef17854fe604184f2a7ef1c8c9c993f700210d5e00c872106ad4fde40f92dea7eb245468b53bda77617cc9de53f386ee2e029f8c21505160b0a9f7c3a703ba11a29f6c72109de2ada9f5cbb71a6e2f329f4c91503aa345a9d6c15b255e4eb40c686f8a7cf139c0c98068a1070c84841800ea7cb0ed427387bc876b0c4c1da8068a7c70a345534985a2aa26129f0c08f0122112a4f1c00f13c54f7e4478ec911d14f764dc8c0093c327842a453db851a01a232ccaa7058d0f961f286589ccb0ac473253d9921e239a0efc1a70306077a256c4ad168217dc5eb53d7975617bc5d6519ba33648ec98f53d5871e0e4459a53d3976e20345dc53d181b6135a9e7d3cf044e2a9c78e53cf857a1f8438a821f1d92139c75c53cd9ba62eb29e5c5a50bf6246a9e4c0870d4e120a9e3c7eb0cc2243c89053c58c72062473f53c381fa00e29e0c0dd069116062c081a0a5674acc1bf8b6d0f8a2daa9dfc1890c71335e4ce8d2b199e338c3e08cd6a0cf4eac8aa9066a77b2e041bb8b9aa7772de41bb8b92a7732dec1bb8b94a76f15cc72a539d8ada4e72527d023149e28fa9cec0e327394ed61ec8307076d4d8e2f19362a7670e241c98b36a76315b432e932ea75f2d641bf8b8ea75b0b1c31a88870f620f329d5d1551bd14e9e217842d001e4e9a9d4cbd70c9e2f729d3c42d085e4e9a9c7d38f24914e9e583877f13c54e967098ce0a7471ae488f53a1904e218295fc429084e004207accff01ea480470a92bea2130c84884539f9b1e23c29ced1550b594e2e18981632716331a9cdc5790c6618c40ad84e300d145e61d19178a7330044009800f14c2178c51a5103903e440a957c65f255d4e5e2ff9134a72b24942e850f780261cfc87b539389da20743db53918b4a16b40708608a71b47949c6538f89d2020a9b3c4e9002539ce0338e7299034d9c2f58c80a71b4e142e8538b8c72142c8549389879a0b6c14c5387857a104a9c2c7170e3200e29c1c5790026058431c53818b9217fc5455309808e4c222a3cbef0a8e2f5a9bfc221069d322640d8c88a6fb441c00d537b97c617cc60f5379807a00e42e7537785661ef29bac2dd05b21db2004c88f00114dce3c78baaa6e32f842f78bf2a6df1acc35b8012a6db1a8c3538012a6d70c4c44453699736193c5ca5345a68a307a2edc5d70bb62cfa96cc33f25b14d9e5eb85f317dd4d9644b8888a6c715646f84c5f98be4d861be837f16b54d7e2f18bc4a6bb14bc29e8860a6b715e403a807725f6004a9accb69101a2daa9abc6310c6614240ad80689d9b223476653558a7214f43b65353848e00429a8c28904094d3e00d8787144949de040808300fe49da4d4c91513514d3670a8be0a6970c4c1f4920ca6932f2c3e38bcea68f127c94153458c9e2fd29a1c1610d4e18d2147c28f00214d065f085e31805482e352920a907b1edc97d883ca67f0af41a6533d8ada4b7476d8ebf2677021c9115035a06a34da99cd2ff17e54cde61f864f18414bfe97f8c34a55710149554ef59dea34da99acd371b1a374a94bcf7511964a5c5df8b751ade2ea2999c8cb252e2dd46f58ba8a6234a5c9888b74a663232c4638ed90f8a2eec69b8bd0a5570c4472a857b255526864d08888a59b4b342fb85e717b14cbe30090eaa65b14e425f4e3d8ae61a843184df99bf238f45dc4d1d8ae63472995cbbd1766193c5d65329835e1742822d04517f538f671e8bbaa64f060c759532581be472203bc4ed00ed017e276805ea6472ecc3488baea6432e341c38bd4a63f0c441cb834aa63b47241d7531b883a003a98cc4ed0d4618c298bc045075609aa98acc031ca62d2a94ed29d17d6179c5a052e1916e4b82989c00f02b24bc4034531187c22ea2987cb930efa2e7a986caf71d0e3de2985c387115d4c261d4813aa60f2e4c6f88b9e9393272458c530597923a1c5cd53039c2626ca980c0e916562b2a7afcf5f171d02ae0558038a5ff193c60e52fd87420d3a97dc7b705ba1ef259cc37707162ce297ccbb5092e2e7297bcbb716462e7a97ac21504094bce042883ca5e320cc14387b882bf057c03f4845863a2112977c221241d4bb63508a12a5d7178c5f452e9973a1dbc5d152e78ede2f42972c5371d7d4b8e1598350a5c30f641de4d698b9a02ac6b452df8e46460c3dc52db82aa057c96d8068a5bb18c49678636a5b740cc03f52d9a4460d4296bcc09186a37c45f34ea79d8a) (ReplayFast.packedGroup 6 0x527638a87d92461250651089408197032c2c5493d902224f2955c88f255547761d991dc990b225464246d1807e1b428afc01522bd26ee45d89baa70315d49c052d18cce4b42a3fc6cd29393da61fe8f68a8bb2114a3f517b807e12926f3c3a51bcd415e2ad90568ea345ec3a853ad9056510c38d8d5d12021afc07482db0f7e48c4286809b13161db26eac88f121e464c686918c9547222c4898aa31baa322a079c8ab01e5348e4528d22a557018c9554333807e0cca841c56d28b93b5e0b1908281eb3b5c07a406180660182795c0911e55228645094cea663018c9d64f8b9f164cc2949cf8b2525181644a8604a0ef089483b49bb914626ea80bc8bd202d453e44a914ea70312e49c052d1a5a24c9a4d0c88d1341359e2ef8d66a4431c7c910549d807e000a8d3c313234d332e3d88cca9ed3018c7b44f2786263c9a6cbc88b1b2d525645194e8a79f224c9e7537f912a4dfaa39c6a728e551fe18c9494a8e3234ca3f54358e2a51c29dfc6b9277d4cf62d0933ca50306e4940428f863e0a3a7e0c0191f81410e821813e9bcf15ac6f35057916a415a831c6b520c5422e48a908a935b0c1c4d64a198bc2286269dc8911a75384601f8e10a84f1804a1a53d191264f42a04c03f284d1b1644986c4a71b0bd4a0452ed91064e3293cc89524f14b8618392e0a51317ec9765191a51237fa6bbc8b71aed437601f90dca14b00fc8524aa391162a8a71bc71f1c6d3bc62d88ef0a2a7223c8c8500d8bfe4032151c6ab0545451e28c91468bbb17748a94a698ada29a250ac88f14292a5e2308a969e7f00fc79f4fb3807e3eca6dfc7231b7d27c601f89f09fbf224c7ef53ff8e3252722dfc6a50b7d4c9e33393fe9cdb22547364c4d864a3132652c88b1949492e1ca924aa47314e491c51c7862a471a12ec88f04b9434e2d090d28d031c4c3404df3911637ca919c8ed24653bbe0d393269daf23b477745c38b863b5a518c477146140261609008a9d70c1c32788b721ca3a2a226c08f01221132825c7e120951a4e34981bd837a1b5a825c88b209553a63488f02a9cf31dc89b54e58fd644829c9c7d92725538e04f83b8a9c3439499954df8e2a1f843a194c9a9921d129e7c7150fc24f3c3a250179ba6405c9384c5598aa18c493987490e8e22143fa908c98ab220c2bc8cd48bdb17b490f8c07169e47fc62a5315a62a2e7aa6ec50d0ff9536e4328f4f0aa14de619888c113351dee2b985cb0e2a1f644448745016a07e49bc47798ef61e043bc8b6c8ef72f943bd8b5ca9b3423c112827504e20bbc12854d7897e33f2a6ac50d0e853896112931e8acb159471254d38e2a3952847c21f211d534628a8742a99f20340d08a531d69533615b8864a997087c66a54c9a4e6531e97d8a370f79531644481f90e89530e2198a609d0721fc00780131d065264032850b02ca18caa14cc1b28523072a60c94d0551413e82782a8a97f02b40c280e699b30c0c43c8cd9069952f618590e4a97714642888864a973005c2bd94990c713f7e6f994a71d9131be7ef8c6ea137426c2c454b7857e44bca5b834aa317462c47254b7815e039aa5ac2df04a14bce04392f2a967146440146c58e321b129e8c227205244bc3a5537fa7a20c5c06d937f22a94be697c8c2ea963004462c4059862a0162516c00f1459254e1858b928bcb27dc4a945d78bae17945a054af83ea00ea84bd09716c152b62b985cb0b9224947fa54ab97c620345f454a997ea20345fd4e3b810e019432f84df1c7510e62b68667111a10e2a50d4a11201529e3fa866b224152962198af6a947153c1fd54a1a0d2385aa3ace3d28ea3fd63188ff50c71527e4d983b89d23193c748486b861622dc1e9886b1ce1527644587f7043a1d2aa4dcb871c1e2f3aa4cc53709e5525e4458d3111d21d2c15e8408a92b3acc945806509e5524e11292a4a923199ca29548f920a19842df947d291e21fc2bd8e33067e524470b548f8b7e1984a4754918a6e18d2a47c6310a6e385aa46cbcf06fa2e82a45c9b917895226043801709d2059431c548787222cdaa42c18700d1520e4838900a9032eb44dc8baea8ff2a9c46d8221263d51f60438085107151ee2ff810ea8f32edca3bc77d175551ce73f87ab0cc651caa3ac6eb1a9d3d5e4188f56a8e7055431a50698a7641a29e2c4ef1bfe4f141ab502184464082989d2df26260202a38c8910cd2455473f902105621ee2a37c4ed156d51b60c18e3aa8d70b8c9ca546989da2b1aa33ca8f0566103aa32c3a1042e0d22948c3a1252132f62738cbca8c7108c2128a3c95a72b4ca29489b916e226aa30c0650a3238eaa2fc7ef0ff6056c9d553938e2a4e4a9f5cbf325fe4faaa2ec22722aa4e42a2dc50b0c71516640d87d928a14ed645b93b4a29f0c448a754579bd2135ca2ac1b12445514e6f4922309ad514638a92310f7228dc3a553bf89da512c9df8ca2a85b13b4a16544f85b61f6c8ab92310c4621f4310544d92065112a25ccf7272540561e988b71a5626c473883b70f824052a07c6090b552306460940e841f0e24107544997f217646044a2d8022004c5165447802e13ca962ccc71ce64e2a933c08724cd38c696280131c614e562198a3ca68b43dc35a81b503624e5431c5127a4864a4c99591df268a1f1c7388bc3224e2f226a4c1511a920ba2a22c81b12014d6e39084ef26b5)) (q (ReplayFast.packedGroup 6 0x12f4ac788372b1a1daaac7c6bb0d725642ac2c6bb0d725594a9e957d1926563aac1cc3f285b1e3c5f3539b8ada48e423a847d25ba560a09bc1370e3620ac2168c951f2750b421780e8992b1ae435d80e895031c7464a801294d322347c941378ada04dc09c906b1f461ae435d8a812ab24964410953d22b23dac87f808102c629a209cc8910e261274581813911113e8e21692c720d61f4c9c14a81826e1ae435d901f246a4964a9e871d0e2656148808a80826f15b47d1842d085604dc41089011212242c21791590fa64e6ca9bc631198e4d3a9cdd15918ae15b48aa930d0e3e0c7c444889502363134457530d8106058c31c852b0a661dac12682f710be0b04a9b41379f4610ac7428137085a15b432e8d110c62331c0b0934f2b213a162b688910e262c0c3a194a91112451c9cd8139864200ea09bcfa3085a15b4986866708724c9c31995830c62331c483860902c204e409b93671d0a4d3ea9d871f271d3a1691a8a2d1d0a4d3a986cc571f46106c98655a380264df2986ceb7106a10b4217930cab43154442f559f8ada4e44acecc572b37313c45755998f12565e3c58b5cab2b1a9435d86b911221c4ca5487492aca54f484182292afa324cac9c24314713e8e35d86b908363e8c1aa84312491564651a878914593e8e3528c571f45560e2b68667111a16b27d1c6b90d7648d4ac188372afa003c7d1558f8ece56361218dc8ab171e0c5e555898f1e2f8aac3cff509e63a7c03287a8aacb1ae435d9564ab0b199487f953c838307042245583885a4562ac0c1b11d3e18e423e8f6aaaff1c7425e422d853a08b2a2dce7b26ce516c9fc5067a0ce088c13a82bb0e8d419e2b6906698f30c6c63c557d8d721aec009557b8ada1ae441884ed285a18e43909436aaf3003c0098036aaef078c0c5818f0b5155d6007801300354a8e5d792a3171d55ce83587bb2ae341ac58787beaadf0d6c6a591f6aadb1f04372556b8eee2f32ab4c6b91ab53e264178f88aacf20b4a345565897a54f2ab1d53b08fa54f2ab0c7c10e861f0aaafc82f0f7d557631c863103125222595c019002212f441b8b2aaab7384c27c4f5b954e3d6aaacccd1002139f64588e7d11dd555e5cb940b0b69555629c853d0ec9487e603921f0b69554e16b82d30ecd0b6616c82dd0ecd554614687df0f7140e65f2880717c52b2e81c8c2e958f2b2c2778ac69d33058c74c8cc69ea701947a9554f89da20b465d545b8a6e14cc71b428985120f3274cd45b1d3155362bc857b0075552ea9e809b0c4e1d9a76bd5191dad5526171883a807700ec01e8768992b12dc64a554780260044a8d55458e3a1c7ca8d55438112021c2bc93670c6155065c1830517394c063b4876505c220ea8fdd1fb260154fe5f88c01185e479c535553d8ed2380c3b2553b8a6e14cc3b255398ece14ec3b452658e263f04a829247198e18cc318815b09da4994a9154d58c6a120c28494d4879318e40b183c92a622222a55d4ab17c154de15a9108aa6b5464884831f01013f161828fc4aa671c5c38c8080aa631c5c38c8082aa5f1534351886305f2117495786f8aa5b22c44798d8d1e1d2c9e4588b26aa570afc117552980323f42881c7d90e2a440aa93c715051a39fc3de5525808a09d2a91d4a90e861434034540ba8162e5a9cfc8b1273d38e671c8c028edf2d2c5a7876f16910b1e95782c692ab25545e65521901223c2a8fc02b089152a63a482bf0e854ba69748b9ea10302140439080a3c302648f04cb7a9522fca54cca9915c22c9465b551d95222b6458e8cb6aa3700f401c85d086eb0dd472f53eba7d630d2581c7191605546616d83ccaa2f219442d82d705f9294638b871914a154563e38b86aa270bc41395511860a0dcca87cd2b1a4541be18f906eaa1b15cc2e485cb124a5402a85c7fb0e85160e2c1833092fb25f41094e8581320c023bcc7791d093a7e31c8e9f0c6513e61b984f8aa1319b45538dcd1a62088c3a355078a6618e2a82c66d154e34c4a81c2230e8954065858638a9ff15cc2e489250c6153f616084129b3f04146cf54fb8a2e129aa7cc03900760dba72ece5d11e13ffe7ff88caa98313b49238636a967201486f54a780ca018c3ff541f80c6089c54d5363862642a485d834d044e037403443b58fc60ed2973d3a3147949262158f78a2bb1efc923915c9aab0c141b98d551d1937ce6f994a722dd1c963928fdca31710b42178af6a10313bc9c150318d7213b44188cbb248e492431c8e7329660f2c3dd4fc79ce652ca6fbc4ed103a37dc65d80829d1b22c41828373298137de3908df69c73507c6004d39916e22f46214955a5ce2f2a434c8bd06163f1a02dc64f1a0634ac02d80788ca3089484786508e032a9c319465184ea09c4169825089fb240c8c98aa7231638b2020c715008113162ea870d0e161c0443a886910de0f4c32788cb148e292c4f58d851d3a01e469c8e3926c6420481886d5013a13f426245639a0634ac4ff8e8d19b1070e2ea864f0ab222dc69b8a47149627ac6c2894d1d3a34e403c8e392102158c187830d0ca21b5c48f81c312aa0332a7bc30b0bca394a8eac8b71ce2475446354f5922a0bcc3ec881f10b935560308d54a9e71f8482594f1946e1ee2a77c423143553b64318ed59daa2172a74cd65118d533e0078013299d28d60078013002228d2a67c01114a1) (ReplayFast.packedGroup 6 0x33a424e8edb1efa4cf424f8c570d761ae405c4f7d9efa4434a538719298902e605c8159001e2224034873d0e724b0c2058c95069d33a6735856d06d2224426b92dd0d72429c00c871909e622242868ce8a14f0da444884d70d6a1a942b685a50c12035406f8e6b25ba04dc88687172a4539de35a86a506d239ac65292d10c1239dc76d849f093a15b485386c527be4df40ac8d30a14f1ad43528369194a04dc7c9d0551f2542563bb8c309f27301c6108eb397a23a1664e8b889cef22442b6939109ae4b7406f80d5292e34c438b871911d23b849fc4e6b86d21ae409b8e6b203e12748809235221939ae1b48137165615b44488b0309ae1ad435285a50c12035406f81370d72130c04095332a46121a595c6bb0d721342563ceed212928061c38d948ef7223476688e489a32c1c3be8a3486d304dc625422d9f6a22ba09bc1370d6a08b41b4919114022b1c44884d128b2165c3bd4ac7826e08b49d68a010e3615b49df89090d6a0da48c8882b258e541c33491550cca33dc2a887b9055e217a500c137045a1ad4268865d1655134638d856d194618cc0d8954a86d320ac38d86b5085a3e4a116c1370d6a15b4116871306d220846ce937f2a950da61168713112204dc35a856d06d2134450091550cce56c4a548ff50b2e172a500c7130ada224444486310c664b94ad980b928a63fc499444d18e2615b444888890d6a2c0c190951b093a3a121b4c22d0e2615b44488889026e0da435a944309a22b1c33486650cce2804ad4891d147208fc2128dad0ec92b1e389856d1122222435a86310c6656bc0d880b9269e4562268c36909a108b609b86b50ada08b4410937f026e1ad4563822d104239ac853866522aa510c48583690ada3e8c8ac809b0aa23acc21882d510fa1c74aa2885f1d3e561c05682bf0582172c8a88e6d262e39da7d1c6b5011212ec93391e528b53ace04d86690d6a15b43b684b91d3e561c75985cb0b322bfa735cac71cd539de2e995c4958f08b409b88210d6a15b4216842b085e456425d85d10b9217f45458b0b021e4eac00a930c845b04dc35a856d158e08b441a88371cee19a43328e31036206d4a5c8e9f1a3a00647f84e77958e39ae09b86b52b8108b6563813706d21ad42b6937f1cd612ec3e985c90eca4b1c2e9887d2a0e524411691549cd715b435a937f06d24564aa595a910fa199cad74ac7826e0da435a856d085a3e8c26888351d3255142178ac6992b0dc44574ac7906a2a0464991fa89a31ad4216856d085e3adc8ac86672a6d0da635a856d2592344494480b3097612e401e92352b0d04de2b68369026e19743528d11194637fc0d884bd013629f209bc36910561c6c268958d026e19a4a1a8b2b289649643b2413786d204dcac6919110561c6c2b68ca3192913461b4882b0e3604dc2b684d123222b1c9df8c95897a1d92563cac7165720ac480871b22aa199ca3795a9123a2b4e21280e8958f20ac38d856d194618cc56981b101d113461b4882b0e3604dc35d8c95158613442118b332b225592268c6b90d762cac1b4871b10562b0c09b856d2a7a12f4268801709de2b1c31b80651ef9134625e847527364c9a1b4c1370ada561426888910e2622241b48e6b0cba5654ad8863086d32084480937f0ece242c1b4940e9cd74a4c26887130ada22444449585026e56a4ad886310c7219a48aa80b91d6652a4043849d24b2211473b8e6b0ed156c6389953b1d7e1d0ca539522a52713443899585026e15b43338ca50c6256c4a9d8ebe89a3561409b856d09a21974adf5285a33222ba268d585026e570c85395c30cce04dc33286690c76315cac2856d250a201441a8837104238c4212856d036210cc31c84d12b564a4c4578a49291a288446895c7985656b63c78bdea50b570c333866522aa315cac281370ada2404116890b26fe4a14ae295ad281e10c4a2d9158a81f499ca07871d2a9556b600b95ad281d57167db88aea81f10d493382df097a1daa942c56d2b0a4dfc09b8abf25094dfe0439580957f2afc218824522b214cc3b55285ab0a04dc2b68ff50c724a140d8922301722afc6b191a510fa0e7ca074abf886a499cabf422d920215b43fc95a9123a46fc212845508b6117c540915926fe08b473d80830e3e54ea116c015157e08b29bfd37f2a76221497795bca6ff15b473d937f2b79570eac281372b8315b4adfc63120d6541e2b6863128ae541c43e953aab7b56ec4574e77ab6e39dc03f55bba77656e63c492c0ab6f1c7438f807eab6b3a0ca2955078ada18cca2b81b110fa552a500d5a90ada46fc5008e6b1c623acca83876aab6700640fc94990a1a1d2aad8c56d0c6622449c8945302aa525aad7c56d0c6202240428ebf28a556b644a914f01b6503a500c087036210cc74f863900321c7423e8a00ab5730fc3c18c2cab5320dcad3c90108462472acac90508712b4e042883715a62404211888d12395616ac6958510421a9435d86b922b256548aa95a585da23f4a76559fab3222bc5b3837f17395656ac286bb0d7220848ac84230d4a55fc09b9591097a1dac169824b2b3e128c51d850f10bd5646023856d002e1c74ab18f6b0ece4b7431b84750496169c0b291b527220ea430481830275563e481940cab0b5634ac2557f906e090c3b3957f0ed5563635c86bb16561c4caca849d2ac9561635c95850e3a)))) (q (q (ReplayFast.packedGroup 6 0x514c9728900875f02cc09b83af27624b347c38bc11a222cfa7c3d2cd0efa2f345a58d11872222ba1d7c0b3075e04dc22b85d31a222f047a2d30b16f134463be94330475115e2b680b90cba18c4688945508ad32163bb8c38875f02e40598c85075e4ec42158e31a59a4a12642cd1102c215b432e8631190a153c2a684f3085a4d9a642c9091a22197490586f90c02077a22bc65d0ada428483585a6875f10ac627813704760ebc21cc77717c90ebe2158137189e1df411dd341115d02ce05c81370ada02cc8aa8665047638c41d794ad0b2e10e422b8f931895115e44a82270d8a52a438b92792a3510e611d813701720ebca5680b30b36174c718889522aa199c3328439115e32141b88311267e498a21cc91d29410ebe20d823b1c6222541898aff01661994854866722aa02e409b8457085610e487f8cf32a1a166c941834d04420eba718c23b0166455405c81370ada38c47c394ad0ba617f40228f451f27108c48593a3084a43da7a2c8af0ef2312c1b882f51e893e1e20d8e31816608ec05c81371c6252b42e985990b2e17f402288af06e23edca199067192138c60598667047619948aa80b9026e115c21584392b3628066488be10be6307221cc56d1122517c58184392a361c5c24e94a888af15b448e8eb7085e10ac70b8627256e14dc2e885fd2a0108ee22b80b30cca280411d813701724554334856d1f0e108c48582f929b60afc93c8f93104e10947184f939216218ca7684250a5639ea7c3c3fb112a315c457877918960dc48428221263e194407080449403115c44a81370476315c05986670cca45543348a01115e0dc4642914f062201147be8db50ff6089c3a3933d069d3df617b822104e932164578371112a4a146428885283e3a666488e61979a390e7438b9e9b6315047214a0198ae31b4841930f115e453c1c88f8688af02cc09b8c570cca455433484570b3a242c17c842129b61fecade459d915e1176a19877d17820e1c5bc4457826e315c6319101261e22bc1c3842118d908ee20d823a8873058c74c94b90c7214ac42f82af0572442211dcc5701661994215959b2152315c457928506e2400a0d7cc311cc2309a059c0b9026e15b43188633124a08ec21c958f08ae53fc2e885fd016606bc39f8b0b271e10ac3d4845d20d6167463c445d8ada18cc0a39453273a224408d910d186a1dc480e4457887208ec2b680b90c6618c47be8a01121610848da8f93267a41ac75f88911b6216a422b82fb08ba1824903c04702753e4e485856d017218cc0d88901104e56d2500cf7d0ada02e43188a01267a41ac75f88910b5218247c992671caa1cf494d4f939efa28042b680b90c6241ac4488ebf0a56142423b92e50872315c319926728ba31e4444938f161e056442f806905ee5712500c4392b1e3df409b856d017218cc0a393911402515c08d8f93221b32446188c27176e1f1c44d4f939846481c6044f7d887215b405c86330c62056c7c9841b1ef93e4e2b6906b24fa4d5c44887fb1ddf1c6410e874499231dc49684a338856566a21cc23b026e15b405c8631124a18cc21c94ff0ba217f405981af0e7e2c2c9c793670a6e4a2c8df842b192222348359490887315b405c86330c6204dc519843908363e4c99e906b25ca142444891bf0b5246d4304910d07f64a7c90683a3008e3bbc09d510d98ae47927c9c137017228cc20d8c4b1122515a519c23b0ada02e43188a331f2644349729287237e10d2886c1371f2628046254f93826e28cc11d856d017218c43198cc702c24d9c88680110a6e3ada76dcc57115d28ce11d856d017218c409b8a331896280475f84770a12021c21a928b00162c3c9ef8f92965734c403488e9057a1d12519c88d017215b4319813702b60f0c4748d31189508ee211823a8873241c21c423b826e15b405c8631124a18cc11d94ff0ba217f42188b0a847715b405c863101123afc62b93910862566a05cc0b9026e1a9435c823b22aa2cac41495a4847702e409b86a50d761ae411d82eda586134211dc0b9026e4a4c35a86a518ae15b4993889114024cf476d849d093e1aec35c84d10d4a1ae42a882ed0ff61d040ac80810476061c18a8350847722bc1b88fb704760bc413642ed9052217c176806902b254cca628080940322442b6939109ae169496e860901be0354a9187170e3229145008a32a64f04dc98dd2c9262f309c968c77d17bd4b263b8878917c14b0e414890b05e653b2949c6bb0d7204dc21684d0a3f728b43b88b069efb15b49c88e7788565672261c2f704ea0afc42f4369986a1dc461640b98d6a1a9409b86b909861aec1b480b922aa19943118b131cee3df2841ce8718d93df6448856d1efa4cf484191fb0d8a0fec1138e6d221947ee62b8c63115e1de41b8837705ea088c987827518f24c6c01b508398ae31b474388af261e1de41c38223254a318a7bec89118ae15b47be91fb21061b1493c910ca3f7315c63188af06e20ddca54930f110a1c6498d94f89efb31b4457877906e252a411188850e8e42341c38c629cef1ae491a81370d6a1ae426183690172188c58986bb221a10b40074e6b874a4502674ce87179902e61b488910ada39ac6748edb093a04dc73b86bb0d723df400784230171479698791019eca1ddc853ce0b17093d967b28c32817315b409b86b50d4a0da44488e6b1cee) (q (ReplayFast.packedGroup 6 0x2e441858bc511563a421abc0b30e020d5c949949d225a4b8e0c185eb183a1dc460d4969861625a28ddcbad0bd62eca896c70106ae10c4211949d25263a627f6c0b3075d33a669589b112d10d5e05c870110660d5cad34701a8a6108c2188701274d25a61e989688e0302cc05c912d085a0d5ca1a870110520b5416f843108460224a298573010a1ae4ac38e9f19fa172c911860b14723344aa58ff110fa22140ac88af2b7a567c1b89253237609b2380c0b901120d5cad48e172b4d0d5e05c842d0e0233a47f6835718953fb605c8701252633a62188ce89f233fb45c24ce9817210b4a219453289e528448392e3017210b4a219453289e52844838f910eee33a2a29c0b31901513e41b82df1472512e96394478f0656b2a21d12d016650d6623842308624d3a99fcbc5188e4cfaa07c89326d54ec63a6879116bd44b62d8912d0166311c2118431274f39843be939b97823a1c5c95313a44618ca978cbcb1d0e2e720c5c18b18694b7e54d822300d144b62d88085085a20dc2118431281d31761be8c5c8e0320a46384357810a022441987150fc244b496f92f106ae4c4c9208700a71f32645cf537fa86626e297fcbcb0f062f4235cc0170e3a1ae43b651758d76441e6838ba28d770df474b46b98af211f473d46b58166311c1d744c58e2645d205cc6bb0d7202e4abe90cf0d6a298405994cf0d12441c58392ff147a4e3c7bc924914364dfc0e1c03f098a32740e1538f960e02cca6785d50022003c04c8e4315ee1ddc00d8771145a22bc3bf837713c63fdc17d8d00a6fb22bc3bf837713c63c047fb52ff81721ae435d9107160e0044abe800f219e1ad453092ff26fa006c27e8ff7193a4dfe2108af6a6fb02e435c86bb220e3e329b3cff71a16278a97fc0b30d721aeca6786b514c21754008957d001e3de43bb801b09fa382c7fb510781721ae435d80112afa003c747801b10424562747c00f0022441a721c5d51d0d32661be89b8804f004400780b3299e009c7fb8377137103ce74d8bba8173108c05986b5188e326474786890d721aec05c842d01e610c41d78e4317922e445e684f715f62dda721ce43115e2bec62743af97863a1c5ca40f3988e10c41d78c5b0eee2ca45728a9d1842301c5e88bbb174630fc262837d061622dc0794e8f81724bfc05c8c991d1e02e421686b50166326462388330d761ae462587e1279e222c96f92f106ae02047ee959aa5ff20cc481944e993302e438d86bb0d72552a460ce71175902e621180b8835f2ea44608b7683174bfc0d7418399322fca05cc1830d6a4c9c0598689030602e40c584fd085a3be4192803f263626e41b8908f24824d5c9b3877d17c62f045d58be70e12070a9b3c325179a30d45db81c306fa1bfc72a8b9ea6af30743be8bdca64f458c601418b8d6a060c0598c470b39060e35a80b9264e20a43898767049602cc35c86bb2a7a33449208b33188e49640c588931112370419d818325094d3e5e2933f9d0e2e5a994c9b917a60df45d253278d721ad4abf9001ab3240045b35209871e22ba27ec88f09f946f662395c49edb48245e2418b81661ad462386b92afe57120c1c0470d6a02cc30186bb0d7243cc0f18183031601940c791bd0c6e511c7b652d18f162d7a173c2e716dd02e635a92d10166311c05c843125c730cc6438ba281731ddc05c52d18d721ad49688be52afe4b6e3ca8b6ca5a31ae435a878f0f2255fc5ae52c797ca1e2461545478a8e2fda961cc47115d2b1e4728ac711c14a4e04280890e36552a944c85505a21ee2736ce6d0c7149f63b8920ba4ba2d228a7c2270e8d45262e992848c4b22543124db7915e31243c18db6a21b40248a450fd810e13b473d419f9672067c59b4f8d8eee2c1a7c3c8af17120e1c5e84ee7844609b2736c53308fa3a7a0b2c06509c601fc0b24ae395c64a12644c7131111140628084fb0da90bb65c487831705079e77088e8826f174c45740b385da02cc09b8f871036079a4c2d0fd160d04de17680b31f0e206c4c2920b112a39b409b87150fb24e4c020941f1dce1d143dc8c8927564c4c51b4e6d8ada021c93c866922aa199467b90330aa2217c15782b9056e32c4736807e826f482c44a8f87130a02cc40d82ed229e19a48aa8cf7026e40cc44a856d011213b4aae80830f763e3406d8a3725c504de7c389852416225409b910d23f549e66ff86310c66139c0aa8cf725b5482e0598f871036261499388910e2a1f649c98fc30e8a1ee442f8a3705e22aca886c0b310360bb4886514f8ada37fc9639452a21b15b48c882d5258e515c334866519ee5682841d4f10e89261609b80b305da206c4c2908300ce1f7c2a8885f05ee4e9a880c901084a247287bc7152951420e41884ed197655ea26bc56d0c66416426b50679ece41b222bc5f3115d0bb622b86a5026e1aec35c82ed1f0d400e4838e229f0f3d9c7c34f9384ee0eda7c3c13720d92bee648877d0efe1c543ec8d8116b921ae5e68c35176e21ac5cf4a35a19e298457d8af688af1a9435a8c57026e1aec35c83af0efa2f0451a8e8708622e4a1d7cb07017333a42188b9e816702e409b856d016619743188925251202cc1d7856d0172197431884570846106c7c3882725ca1094ada4f87921a240269ac6011a69115e05980b9075e1084486856d0cba18c409b84250836115c2e991e5112a) (ReplayFast.packedGroup 6 0x1e3c9dd4693972e0ddc5be44fd8836001a24acba306ee2e22246cc390f0630a2187c0270172001c0979582861b001c05980b9025e3c4a14dd3b9115d04be410890b1201001e0598027188e02e409784fd1ace001c5e28c0326162df44578771071e30045b084330619001e14d84fd0172359c635812f0166009c62383570ab222bc1b88fed010e3d1400387710efe0c3c4f88bcb061a2d6a187c77f0622021c05c8c911126423c9238ea52a620c3486b80fd16690c3644980b31eda0894739913b263d03de5a78b6d00b7034c79a40079e8a1474457855924860d5401f80b3152a2b7460e9339179a4fac5db805b13e20e3c5238a4113e6283c5b489eb0d262cbc72080bf1e6a3b0461389450f121234187830d000e24a44ea8965092a03dc2dc4f45915e156401f94330efa3d145e48bcf17522ddc38494ea9fdb311c457837124863eac7f68311211e408e2198615001e53e27f6c8af28663fb43278bc9070e2e027f6c03f266629047f68387226d3fb65e78709035d3eae7478771086628b2747c433160d016e0598d2b224e224c1888d0324860d5c05c8f8b165e390446588c7287e209c05f8489079e1f0402d8f351f560d34441953106ce39cc05e82fd02b2217c2a58686853713f46b38c6b025e02cc0138c4706ae30246118bd3186a481474788af0ee227c464e838f185a2d445c58b6f05363cd47efc0d32a610a6e44983111caa507c923829b043e423c1b282049f573dc444195310c6618c40ac84df0ff6453c0344f71912639543a4821f248d3db6188839722823cd444193129e6b224ca494e8f804e04bc1ab93949acf009c27e812f0166311c1ab80b91ace0d5c410843322b23a3c70f8a390492491c73a95c49d1f0d5c41080b9086645644578371157e56645e5838f16cd3a1643e871f15752afe3e9928b0866358c8d28883157e3fd26b3c91d1ab618542198e8f0f2531ae013812f0166311c5f58bc318d6359c5f94a5196be0c445284d67a6162dec18888af0ee20e441c78bf116822d7c528c893044a39ac94d80d314a131ae0598bc317de0d5c05c8701123a20846b38b4126162dec457838f16be31668e98d6301fa4732380cd5b1e6913f6215812f8166009c623812f09fa31ac99f8c47075e156401f8e991cc23154921870918b22f245c88ba90c9e1c0418587c12916426ca7093611c871224649c2250e8d31663848559007e3a1c9b48b8f1a6e4c2c5238b7313d625344579285165e0c0c1b88c5d1cd602fc112902898ab4ca45fc44fd8166311c9a7812f0166311c01380b91fda13f462a8b9126162dcc1898c59115e4a147358c5c98b302cc4418f710e324b1262ac0b3188e04bc7f684fd06ae02e44dc8371189e46649b0908f0ca20c4c4498e6b085e55e49b1888309be324a27ece6109fa32643b88b9c89fb1dc45e5412f89fa02cc6238357017204bc933933f18aa208421a88af2b02220caa68767047e317a62acbf718422f447218ba2825f02cc623934f025e208421780b3188e0d5c7f691590fa63a1462a8c589d0b3a14759cbcb0f122f02742c357104202e421791590fa63a1c5ce930b0f162dcc5ab92932046020c986938a9b7b1e245f34c558e2602cc449940f19aa087caa644fd8166311c27e87771cc113f601388410166311c097933f09fa1e4462a8c6b979e3a1c5d04c55a60a02cc1d7855918aa2f4c5c88b5b09ee193c5bb8fab1c0931561ab8435115e0dc4627837d18ba423c7589023250d13f63c192f0825f009c48e80b91ab60d5c217912c804f0d5c05c8027025e241c652841b189631ac480842518ee3a0a097c12f06ae02e46de8c5509fa301c63b94c298ab2f4463b94a489fb009c0978dbd1d6602cc05c84fd18ee3084742877f189631545b644fd81720d5c7b684fd0f253db621990ce9e6b10cca674eb3817230746198bcd09fb13f464e94e698ab3f7ca38888f072e31526dec02720a931561128c549927222464986389a0f0ac414c4c9382c654c20f3c225074a0d2a097c0b3267e04bc0598c471fda079c5d184fd18b3313c4dc41e79fda26e4627837d09fa2f42097c0270166461c79a8777271e2f32013c357017204bc48384211ab610945308f790026009a097c0b91c320d5c68381e71842301c75992ab025e36f23c9c433244a185462c412f886604ba0f3cd07237a02e405987931786562c9558f6d18fa387c29d81e719251e4e68387932556499488c8fb6a557341c44587131fba46f405c8e1906ae39d42bc92ab248e01fc89652ab86221c4c0598249043e0814955829aa23331f470f84331925387e1228a388f27341c1ab80b924ca0e1c2198e1905da1e4c097d1d3025e1cfa045c0350062022c566412f911e55a470c80b323a651c40979543042e020c9238e1e825f0c448e98245254a4c7c1cb9119025e0f141354d0781720d5c70c91bd24ce341c8969265189e513c62f512d801e44b2a27c713111654146c0944f29a9079e389888b2a0a53540aa8d3103ce2caaa27c1551a610b2e16583b69a0f02e470c80b31a0e2fdc6038bd1274f32645d14d07ab1649941be8d06a4cb02cc96151bd81720d5c059842f274e37cc38988fb01d249948de888b0166503c2bc94cb248d510e3c7879116b949964459264a86b10bc91a9574a74f02e470c944aa5271c7c11f9538a25b0044ad1470197a6))) (q (q (ReplayFast.packedGroup 6 0x15cc05c83c9160613a414c489d8d2e03a4003857306ae02e4059853b0a6612d42968eb70c6218e420d8e731b9a056c14c87fb0e8e217c10c82fc881b1a5c07480070166103441884ed129e40c465d815b02c60f2c0418cf71961103620680b31902106c74c440d8166001c2b9869701721034074808706ae12ec41a8a8108360a6438f876485330d5c05c80b30106331c739829927163d6c884469781d2001c2b980b9113a28d421590691202293c27687150d2d293e05c800701d222744458a35085615cc63c808706ae293c6d9902f09be13a49fc4a4f8172001c074889d146a10ac6528a4f0ae631dc0598533096a18c4a84877895a7526c5dc4a4f810e15cc25d8fa309be36ca51ac89d194a03a49338007017215cc074889d11162b4c2e485d319fa293c6528a3501fe54c4a07959a95a715cc29983c8949f12ec41a8cb8947b12ec6254a358166182ca86489d817203a463b8c4b01d2001c1ab84bb106a33f451a902f06da227251ac007017215cc07484bb0b92174cab48907250a15cc25d8cfd106a234e07f95450ec91966a1d9438889f02cc30594ac81d303a432c80b906ae001c2b980f3085e464422740e98cb202e41ab80070ae603cc074842f016620ac38d84fd232210940da81ab0362440467e85cb0c7218cc640860b09ce1a1c0c9959b1eee3e547f886b51902011c64a813a8d6b08fc6cc444f836a535a074c0b906ae001c32c80e901660c3435a844f0cb1214e1d2826c8d6b02e41ab80070cb203a42b980f30e364eb427e9191084a06d423685cb11a6174c7bb959a8cb302e41ab80070a7f15cc14dc1c301e508b6449959a838715cc0da81b11cda33f2079c00f2a8d03a62b98659051a0fdc884842f246a004ca8d400781e6001c05c829b01d220c448091910386108448e822d0ca2220c7ab8853098214fa328c4ed106202cc87e8ca30c7239cc0ac8cf71b0d08b6276871b096651bc35a41c38172001c07980e924ce20c41ab890108be116c27680b3188e070c38a946f0f7e28dc0fe8d5704da423c11641c3800e03cc07480b924ce070c41889011216312a0e1c0b9000e03cc14d80e924ce13b441880870e363d24097946f0f7e51840fe8a3928d103a6074842101720d5c00380e909fa02cc14d80f3232248942198a61147a286ca67800f219e2c1c57b88b707a6070c51a86d106220dc4a7c40e981660d5c6238007149e03a438a8ad315be36ac2128011219e3de4abc84f70efe442c4f183a10ca136ae60e8b9f09ee2e14457837f20ee2da256fc425299d2b4e4158ad2949f001c0748715016603cc62380b9075e2b7c7309191260a293c5c884f70efe2ddc5ad8d810fb2321a527c8af06e2313c1be908f1126293a6b3ce8717492b7e0598c47000e03cc14d80e90e2a0d5c05c882b12022474acd87d91126420a074c357000e03a427e8faa81d302cc1ab80e915be10948fd4adf988e3a62074c29b01e6001c1ab80b910561c6c0748901084a464448e84bd20310a6e003829b15be1c543f08f5695bf02e4003944d15be312a635d2d924252b7e003829b106203cc276871b28de21263df86b583fa1d9a14dc007017251341ab829b180e1ad427e91868d6b02cc14d8c47172e1ad46528e8717891ad614d8007017251348bf429b800e03cc059829b061b222ca6f429b800e0a6c05c8357061a13f6415871b086603a214dc00701e602cc623829b194a4f3cacd429b800e0a6c415844f81720c3214dc0f3000e0d5c14d844f0e2a53ca227c0b9000e0c36a268c4a853703cc00383570e3653cc003829b0172513488380b92906513464c92fe853702e4a4186b481e710ac079800701720a6c41884ed1d6e32ec92393bf0c7221f444281631bed0a6e217841b01660d5c6238f791d0e462a0c5ccbd0d0d03ce0c580f311f637ca0c5c0b9000e03cc38a87e110921ee49f18f1c81e702e4003944d06ae312c013c82b0e3610bc48080e909da553ca37915c800f001c210830d000e02cc1ab802717d62ffc5cb8c03230a13dc5be80f318d61dfc5b040f39922300a013c30d09fa009c92180070166311c1ab80f305361564187818b089e307c5d084f7170e31ac56f8b6a889f156401f88af1ace1c243bf877d089e2e6c5ab8b8f18d653ac5b9444f9ace1c241b88559007e4eec4498c6b275e2d94185864f128a3a4484d89e714821f042448b2f089e1d0c05f8daa9acf30745cf84f706fe2e146358b68831700fc6488ec124862e7c5db94bd03150c3e61a8ba513720dfc1bb877116de2e2c6358c2c85370d5c0598bf3172a1dc45f8829b061e31ae17d83a11a0227568478250853702cc14d40f3a48600fc6238c5b01e61564902905518662e8c625933718721c2418589d5115e3a2484d87c11c864aca4eacba31c162e22187cadf16bd0c360038421061e0c3405c8007025e00fc0598027188e13f492189d51ace2e8c6038c2117760c2c72088930e2622bc1bf838116da31ac5a74e4198721f0c61587031d21359e8b580b3188e009c05c8007025e0c3418789d51ace511c9618f1317421e447204f138e26224c05c80b306fe0e047208b6b169a31ae7588c6b1cd539062ac864f0f1e38142448eb116b9359e05c80b317361e0c60d88930e2622bc1b8837f16ca3ac48a08c6b9b0256c444394a70a2e411a4eac0b9025e22bc4b2c4951253) (ReplayFast.packedGroup 6 0xc3e0c580b3028e001c352830f0b8a10cca67801301321cfc0088a6101d2221c1b783711371171605985c517d62e5c8ad8e868d2f001c3528ce88b8b02cc22087c519324c3a22fcc91173d0c3e0b28147000e1a94480882108be298421981ab172e0c3c743445f828e05940c5845f000e1a9448088210bb217142198615244a22bc0748371110e408a2e2c5d91d0e2e8c457848d8f1e25a222fc0070d4a240441084410166533c38083af03560c3e2e9913e831705940a380070d4a10bc215818b0ae624040798627256e14dc67e85ff2a01062e22f814702ca0c3c0c593a308362f420c5c45f028e02cc0b2818b085e2c1c53094cf24922bdc2ec937d1921117e0a380b302ca0c3c215842f08be4e8c5fb93a7180d117e0598a61299e3264924440d8f961f3449f430f83160c3c20d956a861f02cc0c5842b1082316c634829b9372461a0c5c42f016655a453094cf2492004c0078011083617647438a4482cb05940a3830f0d2e15cc003890d12121a940c581b101e6499c36f829b0dd6011471e853319fa0d9c1b683010ef10a6e00386a52959062e2b98007121a1a940c5829a861f001c4868909061e120a1e4c78f17a10c3e0b280070d4a051c2b9869702c203cc0b1842b08be12d401e830f121202cc82a8bf717ca17bc625930b0d8a2e22187c4bb0856117a0b2c0071212059461c8c05212a001c48480b317ea24345e7848d0bb23a1c5d0830f071e44645b5430f816626e45fa4165800e24242e28007121a24241e48bd12ad6051c0e180b3061e0f242068371000e24345e185d90ab224245e886a502ca10cc57b88350f222afc5ad45bf96b60e4c59e416586e2001c484890d17a202cc5e18ba9118a490c01f86a5189e2e44185936102ca3ac444987132b62423c244954d132a3812206c0b3000e24344dc8bc28793001c4848147079210341c3839106fa0e3c5c48ba316da234c3c98c4b01ef0c445b68b4f01ee16fa469d119258d10360038909016626e45fb43c9861e001c48689090166051c51688d306e20e441c78a3507921034188877718962d2c5b48f351fbe450251aca2d000e2434352883524ce1e3c55f8b5c945b001c05988d306e228b4486890907921034219831123c128b63c7896911f610cc8ac496986fa2e4a469c0b324ea22ba2dfd5311cd50c3e2df80b3061e02cc93a45bf800e10ac4868909115e0f0e1e1848397a211b63c78bc087870df444f433fa4ea0c3e8ad8bea8387051c00386a511a60c3c2b98901038603cc3138537256e41a467e86390bfe10ac585430f828e234c19f80b307860c3c21992e724090c3e61a8c0917f2315418792a0878702cc6048bf9000e1a94ab4890128d6518c994433f88da051c00386a5067e0f0ca478c8f278e47ea1e1c33f08da051c6f991fb000e1a9433085bf0a6e18c4909887f078638ca19fc46d000e19842df81470d4a55a44b4800f1d0638cc19f86351262120a236c0070cc211b40d8922710fe24c49e44969800e1a9470c9569028e10bc6f994350f0628b2469c00712122414ac1489d843e1d120a3c0070d4a051c435c2e312011f1677e83ae8e4b02cc6b946b998aa302234bc573000e1a943198e6d0dd617220a3c431028d094625688ae828f09440038905121a242421692432b061a5c32881472129194601f8573000e2eec5e88ba306160df432889a706b63a1c07585d31a9d194669589b10ca1051e3e287770ae6001c3528e6110d6174c0a38e6d24391a5e2b980850112001c35293812b0e353c2e985ff2509194600386a517762f444b48ba288c31c4c81e445f8ae6001c3528cfd28f61722128c43104a1113e5fb8c0717a249ac5c4440d8eee2fcc9bf8c0284a309440598007121a24241e4d18918b617647308f8f0533176464342518166001c482890d1212021404486a5085a20dc21882df0d72131412882679e9617648bf4251807e0ebc9a7822d8ab2441c92195ab02ca0c2c92b416582ca48fc4578a47291a0df44a687031795059692b83d325fd04ce38d84fd086613b47a494612acd03a60078e9f1cf6003c0b284f28173058474f4007800e15cc05c80e90d2e08b48348133237e1084328818b04a2099c14c43578fde217a133c0b920d210842b9808706ae02cc29984b50a5a39ec31886391fea4a2c7398dcd02b21fec42f874705fa099c12d836e84a308b405c800701d241a409984210d2e15cc8df86510316094414cccfd020a113a128d069084215cc8df86510316021c0598533089e39ec31886391fea00543928e732276488c0ac889703c603941cc83490276097c467418b810e15cc25d8fa309be418a099c0b901d2001c11690690d2e15cc05982990266253c651871521fa05640c541338172001c074822d20d22404933890b0792094483184e909be15cc2e48cfd0532117c22d844f026603fc9fc8779043209d21e4c00701720944116829901d241a465c4251845a0a6405c800701d241a448092671216117c230845b0166021c2b983570a6612ec640844f1cf618e47fa80152446094409d80471a02479214cc0b9000e03a411690691202499c4858c4b01d2001c11680b920d22404933890b053215cc2e48cfd0166234c305429981d228f4003422d88561a5c07480b9081a08b441893931d6d08b620d8007017215cc206889d0b92174c34b80e9045a)) (q (ReplayFast.packedGroup 6 0x1cbe3978fa69bef3c443b449cf90f20e2c19841238bea156c31e88af0246162a383c3ff0fd62444794469f862245e22afd1650b51140e80481950e421d2c28a847726ee01a2248c56f112212742d690090e950cae44890068613001c5cc8421178d05f658a8007166100166958d03116a156c22c88c70b120ab40be8503127624b402a8959139e288c2488005019a0cac184870713fd001600280a10d3e0092248cd030ab6162428188b513fa124424587d706120334050809f13fe1e7c82b43099a061624281855f0612247a6e3c8b51b8d37ce348868b1b8f2e9c0038b989b673f8c52c4dab894614542d44d938aa2019c17e4d4fa03220644c587b699632d445e98cb1174934065ff8c090c7e2ff267ec8830af215ec01d823f1e8d33a69b48ba49963310c9018a191b120dee52a8e131b0a0dea652c71d19490dee784837a994b11d48784ca38d2235846778a6a992b1a645354c87a08a001c4174c55879a06c44914ae7897a46c40448c54905f2b9c4178bea990b3e745d24c6b9f02310a634cc0f182e1f1c6094c67835a1634630cbe7092230b262ac82323812b9e4178efa95bf2f4c3228bc2957f554c6e343e781120bf20e5c1010396037409d41e38d561bca0d3c18d034e078a0b9c17307cd2a066c4955b14a929860db85c8821f15ac2e685c9036e043a144c31f0511293e9778068821f3cec08785a9002e19e42514a45844e01a251ec1f51e8d12c62588c17184618f45fc43f791c623841fb8d0c8e0f1c1c38787d68613432c18487d70e2227fa51ac3e1209d28b656592f8932b3a846c2899493c71c4c6b18c7d083e189a4ead261115d265690f87832a7d26164428887090d1b0e36180070d9125a628c867e91a71af42e44839a71a01a2417c55b0ab22ff2139c24305de09ca3c9c3fb1a4a01a23bdc217047a09c23acc1b5087d1c961228e0c8a6314c429e86fa8e0319d476440f38b96040c07946eb86260d3485d80e3057e01a2352c8f31b1a4a5a34bce13055119465c78ccf16e517160ff8887110a54e43b3882f0f5601d400844fd858e22ba021c50100850b1e2f98be485333204457413397f63a5c61240f781d20df462940e9978a17645e140b398362f2c5ce86bb17e1009e3bd8d94800f03a400386a5004e391c074802701ee001c35280b3288a108c212846c816703a401380f70166001c35284310866240440d846c8167001c3528e1b026602cca22829885371f7c573885c85332fdc6038c3305322e8a07bc0e9004e03da0b2c2270e8903de05980070d4a210470d813301ee059414d8423084a3e320b2c4310e0104ce00386a50ae621ac9a240f78882001c3528e1b108202cc14d843108663e32013c0e9000e02cc484890d120a009c043808909da059421a84fd058e2fdc5e88c070bb204cc4dc89f1070e0e3c62580f7171104ce0b280070d4a022441881331c3e14fe9048b6c858f03a401384ed02ca0b1c27ec0070d4a15cca3a42c78eee03a401380071212243448284fd180602cc5f980e9004e0594003890d0112021c21a8909137250cc1638c4a89fb02240b28087000e1a9441884350266387ca2142c782ca001c352883123224a2c27680870e2a534c4498f5728de3dc42bd8741255e31aa0b2c4ed1062001c3528cbb248e0b1c31c93ed286d009e0038909004e10c40b2879288db004ca58416581d2009c3bb8164861f1cfc04c9366831705441dc416588623a3c21884fc804f02cc0038905121a2424074802702ca062c6338007121a55ac059800712122434482829b061e03ac2b9803f06fa47f423688b706160d6c34b89a688db001c48480271d350c3e00386a51a9e33f43758dff097d0a6e633956b18b60df414d416581d2001c484890d120a02cc013816503172eec61f8bf717462f4445b837d0ca226e4603416581d203140038909121a009c23680b302ca0c2c187416586fa062c38d882b007e0594059830fa7ae3a1a0c5c007120a50b20b2d015134e364c7694027800e1a942168027246a10bc009800f1309051e0cd816f209103a600386a502ca062c074814720d224020a3c14702ca03a4ab48c31274632120a3c16501d255a40a38c03274646120a3c00702ca03a429f8147104e54ba0e1c0f106ba1d642dc41478a7e10840b280e92ad2062c2e28f8f028e070c0b2818b01d214fc46292432ad2171439285590e12001c210803f13720dc41bb8c61061e18ec41c93af25663aba187c0070d4a0c3c4804839a55e312c17a89d51dcd171600386a5084238ec0598bf3173e30cc2ec90a7115e1e0c1b8837f0702309c5b48b4b211e4a7ca6c924701a60374a4480368a7f062c00386a502ca03a4ab481c3118a490c059803f12024e8c8368709061e18ec9578f8b148e27ac29f837118b615642ec85890b1625346258777091202fc19493d1171114fe4dc8c5a861f14c429b8087000e1a94909946d0df103a60a380070d4a14fc074932701d2051c0b2830f0166001c35289010b8a20e43e2842501320044583957913721dfc1b88d0f13c51f165e6822d8efa2f02074c147061e1c04074822c8e031084a52422d94c210945e240e98166001c0a385c50d4a05940e189011042062c11684250026004407488832a9508b62ec88c5007e2bdc5c8822d115e1c4c1b88c4f26c23ac4847954d250d1716a6784251785) (ReplayFast.packedGroup 6 0x17b65a98ba718162fec1c089b88a8f295452b89eb1b0a28a42c685ed0a8e211a46aceed296e1ff23fcc7f50de32444a254339932a0ce2041c885062a0c5c93b4081981e1e0c60a403b8076015c28b851901063ac41d08081047e085ca2580a585f609b2041c89501b615c42d64081810200ec02b85171d620e8403f856f19b603841a38045014a512a040c03b112a0e841a6920f01b6085c041807f80fe0202041c03b112a15bc02b85171d620e84786850d0e3a14642d2834d01b6483c10b84871fe2011413984b7001e020ca25433996a6353c5d34083a7d2182202bc3a11f420fec527403b8742221418a83170076015c0418339093a145c86c879301c20d046d043398106015c443889507423ac43fc82fb067214642d680e10682549219cc08300ae3ac43fc90d907421e4c03480e1008a3df2041c057062e0c54442803b074232fc0418eb11dda0ce43fe8793057e038437843398a1a146419c46f191aa1ff2041c3a1093a145c77687fd0f260afc0708da08103020c040800e86730c5c18a8887110a0ce46b8848712263fc49c8405780ae0d0418a80e301c2036c38d83a1007636843788d4a9e871eac3b24da18a2e352e03488d5808a3682378c71b1f12221c2868353090e1d8c022827080af1c6c44a88d51f12015c8a186f099b722541d0834d2522402428b85ac91ab225444385710ade4bf410b803a8de30e84897929f2522200c40c835280af0e84897871b112a1f8454380570fce347c6d7834928ca1bac4438317067228dc2d684752ae21da44168e03070707340d881968353169c2d6856b0c1100f67bb8819007a216c0d486f0807b06a46128f6d174e206438d8d4b12221f6c5ea87b90f6e0df42ed8765047e11f401e8cdb00ce142c0fe83211e86235444491d707053d0e1be8ca11d2e2fea66dcd4b0fb61c6c40c87b70bb61d9411f8b332a76003c66d81a900d20bdc820885e99b711f401e871b00ca054c4c5954d19b50e0e1c188ae9a9706a448c8f771a95353e7a18c0a9a9706a417d88559032217c378c71b09cb41443db426390321c6c3ee885f0a0e1eda0d4c81904c606a427287dd0a9e217a272c26303521c6c59985db047e3ddc27246e982aa18da272c8190e36217c37686e70a9a003c272954d24f1139638d8d4e839f4c0c1db41a99eda2e9c48a8bd506fa243c38d885910aa0bdc1788d4b0dd21bc40d48069039e07640078b531b3a0a1460541a985e2206438d85db0eca08fc3db84e52a76003c25e81a923ae172a6a5c2f105ee206438d8d4b00d23dc400784e10f6d3dc640c871b0ece021c17b88190e36352c03482f11eda2e9c5ea837d047e1edc28584e50eca22bc2e986f51d7612f26a5c2f71eda2e9c5ea837d1886206438d803f00ca3de46a587b90f6e0a547b84d4b85ca2f547b68ba7177e352c11885da9ef30bc47b68ba717aa0df438d800f1b3a1bee60592eb115d098e7b68ba710321c6c7bc82fb05ee0bc45ea837d0df601a4131800f1b3a153460582851f0207645a9426390321c6c13187669f0322bc4dc85d317f6399c37e46fb8fba153c42d42639eda3de417d82f105ee08fc1308263174e2f5474388190e361bec3db885b0a0e3dc67b890188df7174c67b8857039e1bec37e8ebb036e399c0c9813b2539352e7d38d4b1da53de640c885d1eef1f64a0b4f718e36262caa6875b13153db612285da9eb72094411800e8b5f17ec2e445a78b4e21fc2d74f598e36208c4858e1b083614d49aa919f0965176e38d90be8baf228c2da85d70bb62f5a7abc71b1b713d1609b85ca8beb17d44574f218fd63602789c1f504993c460708f098c02004a744c55b1d113a962be8cef14bd00264478009161e3a9277ec39727fa347c72c484597aa001c5e346279c3e091463e8627036a0dbc25c88449df742f45ad4ef38d7e1af40074ed5a2aa50f26fdc031006637ec55c4e478bbe1b5a1fcc00f0d5e391a1fbc3f71a6219dc1fc88e49d6f2e9c5cb8ef314d93ad638a87e11d5f44843a18ea18a2a365a74fc433001d3a6e47286771c4d3a463dd8a8f10c212142a684f08b2b299c3dc87bb0cea1c84278421b9a3e165410d4e8f8a2e169266ec089087923de88e874291eb23dc43388f4960f3d1c23f876895ef1a347d7486b8d5621aa01bc88d006d28fe2028f288a0314042c44a25920a299c38088e2941722fc83f4a098e261da2105c20b0ace27fa39fc03f070e0aa2268c8051d690abe157826e80372a1c474400f801e006a236c6710c410c3e1b983051469026606f81d9027900de88886710582299a009c88d0ce216a2007c4d1001e0264008873f002600f42e9939919ba1da200dc8af00360c3c57b401b86e2004c008800f006e026400d8b070eee1dfc2368d0f1449006e1b880130022003c01b873f01323a3c5128d0f04e2006c5048a0b1fee0ddc8d28a3e9d1f004c008800f1f660dfc7fb91e3147d0c3e0098011001e22bc743838f070e0c3c51f4e2d8fd638b2741c9111eb132c63668c0916a217846584e738c020caa730c311228131866309065182d390e7908bbd06162e926c9d4ed1b26470271ec821154a12ec25c8e3d1c83040c07f9559007138f62e588830aee1ad403f954a954b1d944418aa52a8938ee55f9553104a3b52719c5c7036e54f2702d5552a7a06dc2e64a6186220c546f18ff114c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc2549c46903562a4a87dc4b91ed543c60c882bd068e1022540c8a51501438e5c388b9171942ee7c190bb18753ea68b68d1f0fee3ea2867c6ab120135461828d50a17f06ac89f50bd8d7a447a85dc8bf182d20ce4188833001d429e91284bb1c6d3ee638c8fb8a13702fc79a4ff186220c5c7f88df6a13313548b450958cea322a846cd2d08d1043e2e485cd021e06dc79d85aaa1072d745b08df116d13a4615982b91d2141fe6668671283a004a834c087010a20fa831cc8f1d3d415e05e807e939b2734adb4da39eb6368c0075025a04a2e0a100c76b0eca080412641078372240201cc10700713a868ca8bb91186304a170cea122410b4e17082d310b9413e212800ea093077448a8468a08f146415f8cf70ff62002228c4511f6e3ed401f904716b2108447550479f6a10547db446390be118c42d4c9596d61f1c5b3445196aa3edc1b88fb50716114448a8fd688a33f5c59a81dd192a1144820d0411a19114659a81dd083a107c007854d192a18ec5aa803f16de11442348421082a0be45b88b5924664abc7458b63148233fc2be88f316c21a249cb445196de2cd420e841f001e153464a863b007e0f3c804842108a22dc4914903d900a2c9a64ac41d16aa40f464a9045883e003a64acb6f03ba153437e86f916ba174c2ff86010d461abc5b0909716be2d8c5b88645192a29542be4c95807e27ac6c28589098e325281ec1dd083a00fc20f800f0a9a1bf437c85ff0c021a8c357909716c62dc445d8689082a40f44798b590fd61f6c52a830716ce42645b55041880243ea81ec8e708a24d72818cbe515ae2f8a817c67127b137de6fb8764936b0e949e0461d877e26d430e50239226239a4b4c8e512d2238a6d0c4071b4136ce6d98faea02b393c74fc4311d3d3efe5be8fbf0d22001c5c650078e2a3982230c4b908c123de00c8719299503f607e938511ee01fa46cc713044a360469888d927813fde0dc86c29feb1c641144fed856e0bf27f1c7130e853f7e17e885e9f8b0c547d5c31700fd3e567ca8405080e34c47d14f95920a3e527cec0dd1f393e8e6868a669f3b0e641a64f959e5223947c7c7f71a193e3606b807e82cb1fdc0b24f8b9bba545a358c6af0d613e0629e86c2940729141a542ff88d20b5417f46b18d62003a4daca031369357ea9a951904060c86190807e898712f48d88d5e845f09148d281b51c1a47448e6871f0ed6042c07e91b1008a130c11782709ef3006438f8f469eef1c548378d7f1fa20c8424e807e903f54e43b48f4724b254a240ec81d103e003a7b8c75b00e93d0e4468fe89def33ac6444cdd810e3372761c313079939ee18590d51da539e63dc85370f7939164168ef69c67220c2ba85731bf31ee43df850d09e1372e7e28d8899d715dc2ba807e98c306e400748df81be06542d44657810e022421d45e9993e46920b9c55b0bd2237c5088a0f13d634ac4fe8c611c8a33ac32b8e5708b2186c58e81729b5f0f340d8843c93bb147c4ee4da19dda238a6b8c42f085a003a6b2c68d1cf1355e06c807e86eb0c141ba4cc79bfe331c03f4d4f8a4235940d64d4b8e2637043a285172119344e2bc8d1299b70a54a084a8b902a31ea543c42514f3108c00742af9212449210ac215055e4bd2530c71d0972295e2e486a9149f173471985c8945b399c8e749858a6a13d2091c4ad0ba6261409192cc945322543a28743044e127c0344995912a038c33985a882471c4c44a8c8915de048a4c2c56b25992356007824d26a9211eaaa953c82472984091483b8e3602244169122905f1c6c286898b1e85200e5ee868d17d117b66178c1b0d1a303a1c1c08304ba39fca2543399aae0b6c172c419001d0976032806307fa037484288028107020c12e83ff07420bec4888cc91a2e063ca0c425d87fe0974842944a84bb020c06e8d312895020e44783ff0742020c172825c85df1d9ca9c883a84bb00ec1c18083111e0ffc1d0882f225e0d24842834d28ca492c44283131ae201fc28c92b11a1a1e4c0c78d1708d23bb4177825b04ba17b43b4842509523eb401f929d067120be041803b23b235c21c1c3830106223c1ff803b074235c428c91d906920d34a328793110a3fc40c7876904b611a21c1c083111e0ffc1d082e5862e36bc1a580d7057e01a428c8d7083f72d4c1c08ba68247221c18a8ff10b99039e2bd857900fd020e4888907111e0ffc01d83a105ca0e0c07381fb02462214188831701063fc498080872aaa2a2a091c3ff0742223c0fd88d712262444483803b1b5e0d2c4448c89297e0afc38e8f2729ba02ac96e91eb094e1a244178a5514b227ac74e86f10f063d2c60a8b4f02463082378cdcb0de120be01f8a2d1bf248da253c60b0b95039e1d08883110e15dc8a08daf1dda039a1c1c8d7111e0ffc1d0871b150e0e0c06b84a70696222410b857514f1129e54388d70706035c38d87e10fce00ec443831514f23fc43b287ab094e121a3fcc1b91d850e0e38d8f89150e223c1ff83a1069a5194189831714f20e0c2f646f1a4fe22ba2f6c71b001e558c87142e585ca1f8437842e58ff2244c4888907111e0ffc01d83a10f82235494f80bf05ca151e389914085cb3ac4112888506260c4418b808305ca496498042e5910e221401f929d010e54ecaaa84b71cf61d944c28fad105e2014244804504ea0b942f685471bf1) (q (ReplayFast.packedGroup 6 0xe442e28e97170117161578c6281b3001c5bd8bc3070e316c63b82af01b115ee10c914a837b18f40de44f78bde2f9a26bc7e10fb24812262cc090bc62f9a1fccbf9116a2fb21dacc1718461a2c6044317914e4c5498385b71be203c459f42d983b21aba12ec43108660fe206ccbf917da2eb45a08bc323ba2fba06bcaef1ee601fa008c0d9112602f400387e30e2a00449db831101ae39d42bd857900fe087c1249219040a1eb432b84c482b34cac73891d51785004600880d781b21f647b390770ef100461da80d9002202f43f284f718ae001c3ec91f901b21f6405e80d7115e2e3c9d7838106fa2cec1c18ba881af03643f087d90fca39fc3f18715115e0dc444f838106fe0df412e80d9002202f43f2878f211e035c5208cff16461a240ac807f0af6135ca0141598af24f1206bc0d91126001c3f087d9002202f408987e51cfe1f0446488c7079e18ec2e2893701ae01fc16c8bd681af056418b80d72842065a2e2cbc9168e0e0c5b244f78ae6135e38a84d709de4f1425c936f26ea557a26bc8930e2a3bfc3628faa876b1f843ec958281b31c5426b88910ada1f9405e82d90c46004473f83b517362e041bb80d9115e174c89643b58e2a135c448856d0fca02f416c86230fb239fc06c912d0ba617f445786932776313c3c7914281b31f9426b91550ada22441da80d90b8a322206cc7e5017a135c16c91550ada22441da80111cfe1c5427b807f02b203649d585a90c1248e4813953c8c473f74838807e89ef13b441d44d78fb244cc0038011076a02f426b8bbf175a2ecc8dd930b012a3ecc5d4837716b2278c5c744d7802232041da803f000e004447584d7115e0e1c3c78bc113c64eea26bc0110fb230845fb84f70bd64c2c5d189e317a10ed63ec906685cf4abc7b8401180221f641738f6484bb0dc444983b516da39845d1837d07022f4412e8b4e876b0e3c1bf839317a22e8c34f8b4e85cf004482a428f82b201fa123d08f1f1a0d32089cd391eea2ef2008c715051e091c27687ab0226375c008429184323f5a089c2470f5613b4089828f00321f9473f871502aa1a9c3ad88430ae613140fa8cd4848f0a3c3f280bd0e2a091c424828f105a51cc00842478522557a089c28f0fca4abc73f87150ada4c6412386e902260042123c7e5255e15b498c88911cfe509c14780190eb61ec43d58011048e0b9c2d2939d09ae48e43b542e78e2a1d042e2820485b315b444884ef093a3b52147c7e5255e0a3c03f8dff26da1c5427782d92abd0a3e3f292af0af64c6473f81590c6e1eac3ec8159255e15ec31986a7001e1a8400b84bd0ed6090c7eb4113a306557a05ec6b9076a39fc0ad80070fca1f6438a86230d424abc35386a3001e0a4c364862d09de0c8421391c501360b9c6208c0b24c20a3c03f80bd022626e44ea8bfa851f0a3c10c91f085cf1ae431186a70d4639fc0ad87e5255e003c36484ef06420a4c38a809b0fc6357c1f583cf238a109c31686a1007e0ed43f087d90d12407461f8b8b174a2f4c6268ce9017a01fc147820704320b9c6a84ce99812044c4dc8bf913ab180485046c9a2ba490431b46239dae275400387e10fb20ed435c86891cfe1f0438a803f230a188ca9691ad115e498420a93208c4700fc003868902b61f041e78cdb0c461b2493088b111e6294c6958e57126e4fcc67446c9807e1a240ad80070f82105448b9321298222c4479863b1b1d188e0ad83cf19b6001c0dc862329821b2400785731a7e357a311c1b9079e188ca8c800f129e4b0a311c62306420f1c96187bf05c64dba8c2c7c1230a2fda8c3c387053146160038bfb16f600fca9683e127622f0a8aed1e9197540763e084ef0f620c841e683cf2a593b5e73f815b0fca224476b49d5876a1f8435c8e7f02b61f943938c2313aa2fe480e8ed78ada455431b84ef1a330c846bf49d59716056c27b8ba5082a245c5e9894f070e49b248bc42718c11ae61da8e7f02b6001c3f287e30fc21f049d58ed719b60f3c1f581950c6618d42b984ed257e245c4ea86b8922f39fc0ad8ed719b6065431a84ed000e1f843ec87e307d6245c2a9933093ab311c4ea803f2a5a34646f94ed79cfe056c68983210fca331c8ae807f2012064c2bd8ed6876b39fc0ad87e50fc642a41da8cdb0f62461431c8d130af601fa8c2ce7f02b61f8c8548cdb062654640dc9185001d0ed638a83b527c946164498313248e35fa8aeccc7248e13b431c818902c601a426e807e86430c7c1905159860645745c483ff111e0d2ca25822522b145fe112944aa2d70e4c457516990f217ac2c5515d860e0c145dd84151745449e2d886cd0d16449c8ff515b9c121464794515381fa435a8a1d14322b144be0708e090746454c8978d1ea2b34b6c5f251438d9a16c43018f6522862e8c8a7c9e32895060638980831b0105e60bc81811c8d450e7b285df115e512c1bb8713171244fe01d8d80a26f10845d146af8dee1bf43578552a25b037c33485a88fd330fc45a87e9224f001c60a512581c24a6a6b2c63f1ac91a5e34b8ce0a23b239433d8e2680f31a4488e8078a2471a4488ecd3d13cd03fe07f91cc9adb35b41974f4185520f847a04a4f8972293a884d54b2a7255541b691c2a20f06e4aa5500b983a402c61251018e3a18c403a923921fb3d6c3b54cb19962308a6f9cb9b1be62e5a7f8c885062a) (ReplayFast.packedGroup 6 0x13242a1837d258208fc5e587d5842e029232ac39f033917b675080ff1daa12e425d87c10b6217b445785ef0be63b5c60d86ad1eb6003caac8b3305e2035443e885d0dc6157a2f6cea11daa23142d885cb1c7a4594635858f1dad16d62f788ae81ff15942e685c9020603fc42345659106320c67545458a2215422a1cceb1cb63a8422184b906e206749608fc509b3034c0d890568993231464283711cb61f047ad800f2ab22ccc178887d110a21741be92c11796034c255c4550699110e25c84bb1c8109ee7508e5b04f6040c7ad90fb0ed608fca20427b918a321472d87c106fa09ec5e58c6b06c3242c41090de84f73a841b888c5190a396c3e0837d115a4b045e582fb04f6245482482ada946219213dc8ed04f61a242f6869f0ba109ee72d82fb114a30a445988f31d42349c8ef8c1f1dae2c745488ad91cb6210446287c114a629640028e9d18d21b5468e85411eb6217a0cec1050bd2469425c80da82f300fc4588f73008723cc00fcc1f023e193c76b88c50c7e31a42b6863b1eea3dc42d88e5b0f123244613801f070e0e441be8ebb1d42321444a831121d64e44122888920d6440200fcc1f14aa1e24548811f0caa178c7b98a591d3a2724614840d12721f344518d850956193c02188c51922309c56c8a53143a2764709863f0a0a3dd47b8825306e2396c3e08bcb05f605e408b801f04f606647ad885f0a821b6c267819d095216dc3b58879046209141b08c8484f71f34496897b00aa277c49d88a3095622c44e981c50db6150c26487d50b6a21d42b2827b09b105e60228ddf0de1047e7ba85e31ee6228c60f88b11f5629545298a591b0a34ac74e8789119627242a286d51c8e132454882ad088605e42dd892d023e33d27d5cf73114622c44794f9d85f6217a7cbc78918513dd62f18d58983f307c60d47d59eea30a43ea8a989eeb1f343e3951c9ee716c43488c1f23cd3dc686d8f57992a1e5476a4c1f8f8e307a77fcc050f8e300276bcbf50f8e2fc276acbe30f8e2f7a767c41d20893aeea8a8b829d432d343e38b489d230be40344e0b9216208442d852f025d367e4108eeb12160b4e51c82d31e2527462fd84bb0b911c9625c928c88db243c23641ad93a2382c5d58d9f0bde220443e81ad115e1df45ac83710e49382e5ba8bab1b3e17bc7058b8e93a32eac44989d09cff17fc63f4e5d8bc62eba6ffc377060a0d8a6cfcd9f175937c640c887d0bb60a6c0fe4dd785f6437c42f891520a1372e01f91049b3f2eac44889d09b171a744794ca3a6162dd20d6cfb303592bee440887d1c69286e29a8ff6822306d40884a199cc23cd484785e18e2e01fa1bdca191b161784348837a93a31e245da42e78b2a0b9c3c2cca31d4116565de8113000e2baa173c9d1177e241400382e71b961e14686867514362ed438a888b19e2165415982bd10621ef428184f0943727445df890505ce367c92a478593a22efc48282e71b3e2eec6e591210f0927464e8890f117927466e58fb10cc2448467442e79b962744489887d10fe2bec5df8fb10cc24c644738c8b0802139c17392fb14352bee2128afa9b971f845da87db24a916560038aeb177a367c2ca87e124ad165674d80071f460acc30f85949b3f001c3ed90631036367c33b8d0d0cea372c7488e9a9b97418c6cf8d0d10361f6c43e87b9020e0a1c21a4d9f90361f6c310887d2462041c21a48bd917a363a6b4c667111a35a26c7d373177535a690d891b11c114a629482c9128d35567e28350939733ac072886904823aea012c025139615226a8cd6b11161fac6458eeb11ce088c6864d3f912634e654d83fd136933f67cb821f02d533a65da87891755329605f90569017202c47847258e4a2eda0d6cb7511263eea002cd03000a06b2651c00724893116482825c95f753bc418861e931338644109267020e1aac358910701363b3c38e91b10ed508e64c4823881571c7438f80aa95df333c84f93b49517075437c4013802619c406f824f1a6229b65168eef01a9298601c89d582a6415a4c2c6010b52093c06a48a78aa614b43548a12913f17ec25c824f1626284c337898490d317fc7fc46a59eea1a92424c8a91aa91a5e1b9869682b323140ac4843914a372a41dc3052add1f8e45594f6862f16c418b45d58baa328a187c8a5061d1ec691588f28f5b229472e4779803232923adc8a510d11ba64528d408d9300647dc46c5861643a235cc8bd15151a7e2b98cfc85af0b5c94446958636367a316cafb1ecd17166758d688b87175434a457786223e722bac8191ead15c62ba8a608adf228c536432b800e46b218ec82b1bd9093e2b7832a82d715bc12740db863605aa03fc0db00fd055e0ab807e82a7054c03f415d82ba01fa085c10b00fd0346068807e81ab035403f40d381a601fa0b1c16300fd02be057807e816b02d403f40b1816201fa127c57100fd02b6056807e82d70c7403f40b7816e01fa00bc01702d5059e00b8166802b00540b34111802a044208ac0150229031e219809a80b712843a3405980b2041407284330862311409891c30d8a093c02d807e80b3221c02c857706de15d4a57856b10fe220c66a4059885633ac2b5810500b2031a06cc5f1115d031e08681050b8633ac2b584210862489406380d91696171415786238eee2d3a2e2cb37167a0e1c5a08e97168d036606c90a516ee))) (q (q (ReplayFast.packedGroup 6 0x41d64498371000e41c4854900907f644f48148744a0e3224c1b8834d06920c441129045974e0dfc5b85027910e366c675501d8e2e034a7eec88f19fa272c07085ac98a3038c698468f98a222ba0dec68f03793ee69908a05940a22ba7d5c24504d929c65389167223929c64708a7111c93e76445916c9f1f19740b086a71bd13dfe06a85aa92d336844b44f759b1a14827b9cc130c8a2fd24ead08913a93dc61908888843b08740344f5781c234ea791c54f1e453d164bc81c69e4719bc8684f1b951e336a29bc7b90f7a14dc2784d278852349a786c0d320ad3bfe7bf89009daf1c4c6c04ed5910633ac3b2876709764d4a119c8a9046531be6378af6826b04d48744ebb9a3e402415d8a929d432f1c31f8bd29cb720643dc4e418e4e3e643b8803d186d334e66995190c6618dc29a800e99a7058466943e387c641d443b4e3d9cd23ff429c8ece9c17387ca254dfd89923ff420e86a9001d34ee2488227112234ec2d5834d192b12747e2449191220d3c2488348908b1a2c3488844990b538c0674c6b911623947c788e298d30c846444491910a12447e24c1f983e272e68f84051395307e67e8895183e34c407184070b5a1d0424e8d54983f22546348c1f0bc21d2c1128efa8bc31c642f04c6999fa22542d68c1f893e4f7a4e5c8950cf6347c698822713960d444428fc5143b12743a549cb9a3e089c33d8d31112a16843a593ff0bc12726217800e92f71a544e548798c9624fa43ac087217d1f1e17192b48f0f10b43584763920210c435846f18c3e041c218800e8dd30754007469f915643d2321cbf31bde2d2a119c2331cf517b65c18b890f0e2d522dec0471c99150e06993c3028113263568dfc855b22547788cf315fe145487f427b87323c32002cc91000905e63258f22800b00144e441739cce34d208fc54d140d01d64848043885a007e3588900800b3b540029349118a0ab46428e870ba6396c3c485e30bee1e5477f8ea1192a03fc22185ec800b010c60f86431daa231472d8005104231ac00f82ad190a1e2445792c102f20dc47b883811dfe09ec2a187630fa9010e4628e5b003e0ab464287c1122a07547ab82fb10ca153c76a8043115e0dc41bb846907f63aea021c5d30bc617bc2fb8eff1dae3a843569165095d0016002897b183d001672d87c1118a0014635890b21be3dc2002c8c5000a31a4366801f010e231472d87c11ee20bec42f90510aa2144434f8074800b190c366801f010e00fc46282ad190a396c42087c10c7e22bc7b8838106ee0bec7508ebb10be15042a88ed515e6143c08f8789141e3bfc56c8a91163a33cc0028ed6803f396c3e088c51272307c0218c690c7e1324635801f1dfe047c76a401f803e003c72d8f5b0f8224e460f8643118a0ab464284bb1b3a1dac38f824d143a14bc55289511d41007e72d8f5b0f8224e460f8643118a1324635801f0b7a010c634868d0c7e11041568c8505e6217c2a08af3115e0e041bb8ea11d764d2c76a81731dad190e2f98ed48993242c7058874803f23141568c850f82396c49c8c1f008631a431f90bb1eb623b434686e9003e2c8c75d8eff14a6296487d8d2b1d3a3f1446583cf0992115c76a44c9983e396c3e088c51ee20e0417d8ea110be48342a08c8115e5010e46287c11cb624e460f8f5b055a321400380430b7a007c77f90fb1daa17cc43c8789115e1bc41c084c9097609ea00fc8c518d6307c6ec801f1da9010e00387c11cb624e41568417001e190c0218efe8c873d6c2b9864313be12ec6ce86390ed61c7c2958f9d0499010e76a88c518d63dcc8f7803f0085190e7ad90fb02c61c7c6ce95588b7b2ee43e38bb4855b396c3e08ed5055a16f43218879108f358c17d8c830e3a3ba2321ced50c8621e225ec847097a11f49a18d27884e003a423c5390a6618c2377c8a31e35190e2de8eff055a358c641871d1a4e12f22dec8c50b7a09147b845bd9c7a12ec2de800f0372043425c80db055a0dbc3b3837111063d122dece3d23b60ab472d87c1118a0214125843105aa16f442e891909761d9c423864310ba220c37785ca8b7b38f412584b901b63b5472d85c70b7a0dbc1b888af0f2a3902723ce3702160db438e876c9c7b0ab47ab8c83848a1daa156c2ad19063bfc25c80db1c8d0ab672d8f5b19063bfc71e8c1f0d5a23144108c6b021a3b542e885cf0ad633ac2ff8ed704920ab42c74e479cb63d6c6418eff021a3b543b1836f06e222bc3ca85d31c8317dc3c485ed16cd38f672d8f5b19063bfc0868ed51c8e39049a48e3d1d76474c43c4e4781b612e43ca8789193e2d9a720ced51cb63d6c6418eff021a47ac43c4e3d9daa17cc9854c839cb63d6c76a85e31905349e9a48d271b4e3b52693ce5b104623147b88391070e4a4c6b18ea11d761c749e191d299eb3d6c04d876a8c873d6c321800e990723144578f71048a0ab408091d3083e3aec1c39348855b23147b883711cb63a8402283911a1e4d220bcc79516ce23146428e5b0f8222bc74392c1269205e417d93e9122a0ab250ece5b05f61f0442f4a0792164e824efc6b70d66003a4ecc85d1e9e20fa4e4cc270f8e30c24bdc7c11cb63b5448a90df10f124e648a8f5b140e21d243cc795192921d67ad800f05e62172423c4b909760434aac810a8acb15942e645ed918a3a8407f84bb0972195464285ed06e2) (ReplayFast.packedGroup 6 0xc1c695830903420f8c59c8473116e0f6446583d709fe333c2828ce305560154511893f007e1b342bf820d1ce62b945e883bd04161f5a739cd2b116e0f640d083e3119626741848b3907ae13fc1838473199e141467182ab0d9a15fc1068943130600fc4d88d771827184c0f6c9ff0f2207b259cc3870905103655489fe87c70c2421183e3121a29b42128831001d0f8e18484230d6226741ec8307116e34ac0d083e3081a0cc405f890d000e48fc465863b1ee6224469a90870e674b34457440d9196103421186b0881b18ec1bb890d000e0c942108b39173234d422c93b887c7068469583d91e320f8c1bb913687c7001c0d083d91a563c6460a8ae5153a00fc4ce8ce3077b13fc69588b707b2333c465864b077a10320d0c73303410ef628284ff136222dc1ec8307077a335c4ff41a18342304c69588b707b2232c6678505108213fc4d8899d060e00fc1c389ff08e60f5c1f18ee31dca1f363d083b68343304c69588b707b2232c66785050f82001c27f89b1060e29ec5608bc7007e27fc37f81a1077a2f3c7c987b8877b22dc38887cd0779068640d8821179e06845e64c139a5622dc1ec88cb000e26c41838c13178e184c1dc4c139a5622dc1ec88cb199e141418486cd09fe26c44ce830718260e1c707847306620f5c1558585041a24fc5648cd69827155c18489090afe304c731c6ab0bf6348466fce630b91304e18486cd1a5622dc1ec88cb199e141427f89b1133a0c1c1c38e0f08e60f5c155820d127e15845668cd683c7242460985fb1096078a656d18102d5304e48490ce94db108c00f49578e2a206c3dc4733861224242128423001e1ac488f43098e66001c27f899d1a5622dc1ec88c5060e333c46587c10962337c448803f195a2a246068f25061210344ab8a6d19c60cc41038eeb18220684606857f01463cfc0674a6d800e0ddc1c38b9908423a82184cd2b116e001c65683d911961ccc66f88c50962304c1848a6c9bfb1e3c5ed4a6d8e2a224469588b707b2333c3e089b1060e29b2184c377070e0c22656c0071a5622dc1ec88cb0e66337c46284b1076633ec65683d9076634ac67d8a8d15aa22dc465864b007e224466785050f8213fc4d8899d060e338c10382ab127e335c85b89fe877b26c467687a10779335e309856703d64b82656c377070e2e6c2108bc8989b30443bb8c1494db335c24f849d1f2614da399c007133a34ac45b83d9118a32b46fe8c0d199e232c536890b0e663a82536c007195a1c9c6958dfd181a333c002881b116e0f644658e810c761f044d883071ce64ed413b87b910fa220c5368e4f202a2a1c5188c4d1b2939ce7c987ba877b28bc1de4dfd800e32b439384ff133a34ac45b83d90766333c46590cd19f60014282864b15aa2a3440d820f127e2d941058bc9121637f2105c03f133a22dc1ec8307070e082c7074dfd8f82437a105cee3041532b669583d90766333c3e78c2119f63052554c2ab195a07b2536c90103724ed436182770a6a1eea531d555220d273e0398150931f1c6c72d47338e66383a27fc04d009201b4037804b00d613fc385d51d0e0b1e2458444ff807e1c14586899d1a5622dc1ec83070766224427f8b1502fa15b466788cb0f8218ec3858003131e16a42e988af00de01b4035804d0092012c1bb838715fa2c1458489e30e61263e44880bf066a081c3a287470e2a4cf2385cd2b116e0f6427f88cb0c76333c3e08705161a2c542b688910e160e2c57886011ce6509c53690928e172c246958ccf0f8201bc036806b009a0124025870b0e261cc63be8dc289ff34ac1ec83b319f62c64398856116221c145868891133a34ac45b83d9060e263c58283871bd60cc431d84fe931f1cc42b08b110e0a2c34448899d1a560f64183898f017e421c31d8e8a931f17ec2ab8331139e0ddc5788dfd15f91cc66958ccf007e22dc18389ff0dfe1f0478b863f16321cc44c6cb2912e71e3c58447318e160e241bb838715ea2bf458282fb122a3d3c767470b8e0a2c34448899d19c6081c3a247059a563a2c3228b150c9e2c644ce83d9060e429457887050ab2161458883310dbe0ddc57e4705931e0c1c1ec8645214a2bc46958ccf0f8200fc58a864f1632267468188b713fe1c140618331066a0ddc103873115fa2c7436f8b110e8e17648094705807e22dc18389ff1a56333c036806b009226c43828973131a05440f992e08e0b00fc45b830713fe2bd45548a63009626741ec898103da3a4c7078377160a2bf438289270e1a432c84f47058e0a1c2c84fcb1d13c62c820f6c73103d9263e6958645199e00fc036806b009226c44ce88b707b20c1c1c48331276a35dc061858502a227fc4ba898f03e541de3ca8ac4a0eb001c5684e239226388a838c2f3122a412480486e4940b1dfc5b848cf919e0392115c34d0692224c115433d800e0cf48388a05184941c619e80070cba2fec2da8be8954f0c841e6433d800e0cf45c68aa724c24c844f1924e954f0e245b8433d86e2001c4499077238e427c1138225154e2dc41bf839320e241d45d38b5320120cf428a87430e26454a84fc89320520d248048744a0ef064c449800720ee087c113822500d22dc428c851507262d4c80e8742a0ef064c4498371000e41dc1a588850e8a1fec8fc50779126001c80487450e2e1c64069874716a614541c883fb17a9)) (q (ReplayFast.packedGroup 6 0x2bd4a4a8771164a401c58e46d983c22c141c38af906fa2bf41c88af109fe2bd4037806d00d60134024804b01ca09146e1877d1611083e11287cc83c3263405181e1165a2c2448884ff15ea0bec3c4877d163a2c843f5888b1e6e1c4c6ee94da83c3078457c837715fa0e2c57880a31632108459888b10e0a1b6458684150c9e2c041ec820e8e0b028c58c81e115f20ddc57e8421166240ec04780930db622c401f8d3d14191b6634486911e99083e04780931196292c74e86dd0db2177c2f586890e69078627f8af503c22bf41c0820f15e1078621084ff15ea0bec1b8870515e20e0457e81e11642250e0228dde83c32cc427f8af506e2028c3828af107022bf40f08b2d11620c4458c903b00de01b4035804d0092012c496864f161a28643b8951c925b028c58c837109fe2bd4a008a0f1a561dc44658b1d079e346a0f0c2fb24960ffc4888469083e0782382c4ff15ea083e584870507f61e241078b1d044a26d2382cb0900ca083e27f8af50f121df458e8b210ff63b5a051c03f09fe2bd40518afd06ee0e041be8af915e22c140ee898d05f6245410783cf07f60ffc1f4854f165a1c14598892d0df21a240dc952d2ada10fa496c63b0a323aa459347058a9e245421184250d62003c37c8519140d028e0518af107222c14382898c90f3208c8f1470589fe2bd417d8b09008a13fc57a877d1bc22c82051c98d06e21c1457c8387160a13fc57a82fb122a028a382c879110613fc57a87051cc22c7245bc625042e05aa43cc4ff15ea0c443eb88790e0a2c7444988f7203a398243cc4ff15ea01bc036806b009a01240258f350e151f5e07088950c4a08848e447cf8bc62c223e6c311111e0ffc90b47359e9a2c32320c5f71611161644a9124889b1cd422645078bde2c22095c0f1025513fe3ca8b0888e71c6c3ec8e5a82cb412c44581650fc21d0ca63850924e6347c9ef429b8e3620643ed87b90f6e217442d829b05a214ac28382fd001e322c74184191be110361598d0c87af17bc2f1916516190ef6568856f15990a1e38a941682eb47e40ba803d249d05d68fc81ed02ea2efc01f922f0e3620643dc828711d62acc48a8f991be21d12143d22f0e3607b440c87b91e920a0c9ad83bd20660a1c940800e877b48bc38d81ed10321ee4141935b02ea46dc0fe83d71f1a3e640fb83bc87af206438d91b70f6e139c1fd935b1f8a0f5c9fb80e7051e08ac319905707460e547c2876c87af01a41fd8155039a065a1dec8930e890a0e19e81a0841f0e8c82441ed80220686617818b8f0639046204175a3f205d49c99103083246720bace41185d01c644887fb0fde4c9202ac055000201c47f940a384163b3a039c4890b4d01c669588b707b2232c4d8830704a601cc01f8d2b199e22dc1ec88cb0a0a028c01184ff060e2aa44ff8d2b116e0f6446580a313624ed46bb81eb0c2601c2000c9b11a5622dc1ec830711960004039c175077100066958ccf116e0f64465850501460aac01f802309fe26c4183892d12ea07b40018253155227fc00081a1282601c60518d2b199e0aac45b83d91196141427f80231286264449f8981125a25d44d88307042638841dc80a700e60542000c8b7076600040388ad519f6062a0f6c0a3004634ac66788b707b2232c28282ab09fe24b44ba893b007e26c418386cd03da2aa44ff93b51aee07ac0538613041a0544038900e83e70e6c7d541ed814634ac66782ab116e0f644658505007e008c0f684ff13622674183820f071235dc19883d71dca0a0c2c281f28343028c6958ccf055622dc1ec88cb0a0a008c27f81a110f10cd600c8a3b0b4d082e0ee817f209107ce309820c82ff15347a788631ea2402400640a3933a0c1c1ec8335004207b427f89b11a5622dc66788cb0a0a05fc0f987270146082c772803f0f9a27fa141cd2b199e26c445b830713fe1e849da420b860e34ac4d88e008147267418383d9066a34ac45b88cb199e3a4c27f89b11c02028c2c2817f0a0a00844968959041507ce01f81f284170e2c06741f3933a0f64749838b116e0c1c6958ccf000a1e644ce83d9066a232c0bf8505004207b427f89b103e6380477241f39a5622dc1ec88cb02fe333c282802109fe26c418390cd125a250c4ba89591322321432281f283db13fc4d8899d1a5622dc1ec8307199e232c3208505050615fc1de864b03da3a4c19a8021125a256410541ed807e0ef44d88d2b07b222dc32088cb199e141427f864b0046250c6bb861313060c1c0f643e58e2a22443a2428385060ef66958841116e0f6446589b1077a41ec1f281751aed0f960118d2b199e1f3c45b83d91196141432084ff13620c1c4a189832826084a0f9cd2b116e0f941ec88cb199e26c418381f2877b00fc69588b707b2232c66785050c8213fc4d8899d060e3a4c19a838b004205fc496894312ea25644c88c8503e7161406189ff276a35dc4e781f2850734ac45b83d91082232c66785050c8213fc4d8899d060e11643258a83159224b449f803f12b241ec0d08e93066a082e1c58c84834334ac45b83d91196192c667850509fe26c41838cd70819015627f89b1133a34ac45b83d9060e001c0d083e3199e232c282803f167211cc671833107ae0aac496894312ea260c4c8805504163c646bb809f00e6304c0a8407380e60a0c9da420b982a11645fb4055933a) (ReplayFast.packedGroup 6 0xd42ab888722ca22dc55a8dfb135627dc0f185b8877b161c1de8887097a0e3c1c3839115622ad445b8aac897b161c1de916503c6161c1de8cf922c90ef61de8aed06be2b742c385dd155a12f41c7838715622ad41228895224a342c2198431042e003c3e993c2897b12f456681e319f1259e3008905006e19c48888f11111a169446f8ecd081117764c884bd877a2bb425e8ad50bba384455645dd86be2b742c385fd0862013225ec3bd15da161c3558ffd158a2ab42fb8d10877b0ef483b8ab0877b0d7c56e83bd155a195456681e310760ef45568587073e28644b78ab4877b20ec01f839112ea179c25e8d83077a022c56a44bd8b0e259c92e85dd15690ef641d89750b620d7c56e8e1f100a31f42c3803f19fe374c1de8abd0ada197425e497587220d7c56e8713048a54e42c38acd22ca189c1b391070b9617ec4ba4991959a0e4414245878b0e20ea2ddc39b0c4d161e1af8add0e262b242dd8aad0be241dc55890a5115e2ad41b883810b0d22ae17d8d508b77141c83b8ab115920d7c56e8ac50bde22bc1b8878915b21c4c2828ac1070e0df455a85879cc22ae2282c35f15ba1c4c4f18ab906ee2ad41128d3e841b222c7ea417b8d5617fc2e5804d288220dc12191ca811700c401a85bb0a4e1a444c8404b800222c456688ab133626f45208033006229746708a811ade3d8c182837307c2012c4d5869902f6444c282833113ee08342c3808a932341d4576498d920248c4779498188623bca4bdc137099125d62fa8ad4925b1aa44344695873e1a52459c5f7158920ee56c878915891cbe44987490e8e221438c87170ff63e341a8470b912608941d082fb211e09b4382931f29691c161d0822505f609d4847889307fa2a6c38b902901a601122eec311005e00c41128f350c4a2b1405f8aad0bee04a2283cae509ff1e3c562444d893a036a225ca8f052a519a1ebc88b1d690d7e3be8ac483c7178c562412b8e321c5c7bf411f99fe22ac47940ab81ce0a3c82b40a3862209141cb91d31c1a02ac1a6409395d6230c60b40919f7e2e02047c085010e349c6d7408d87fe3ca2037d4ed0a5a218a036cdf32aad01ae3a4847519a901367798d0880970dcc41d404990423bfa000c04b009a01ac036806f00921c2c4c6809309fe2bd4048806f00da01ac02680490096141c5868891011a2c1400087c10fb21fac3f687fb15322cb4459844d0e5e0f845808af9044a038c9414001811a2c14051812b0462000457e8093007e0244047811f1662112c4e08e131da601d4580411f811a2c1427f8af500de01b4035804d0092012c2ee870515f226f46c08ed719fe1c546e18e151531023605184ff15ea04ac17d8915125a2cc4046811f21be1094701408d814624b45988b090a0e2c34656812b0462000457e8093007e1fbc03883d71cce2bc40f18b11011a03c44b38cab06bd24b60518507161a13fc57a891505f635ac3988b2d012622c44968b09115e0f5e2838b0d014617dc1eb807115e124b648a84ff15ea0bec095823100022bf404990df1e9e2014701841916020c2c3d647318fd6322c81745078126141c45745dd825608c40008afd007e1c149d289c082fb15347a886f282e721f438f8f7e82572c24037806d00d60134024804b02561e24a8e412b82fa04ac58885dd163225d457885ff09fe2bd407f84bb125a1cc41d38b090e261e3c59482fb122a441c7738172925b2c24049892c92eb2c2404989738bee22ba398cb09160a1cc457885f700024a12398c12b0bba2c6458480930e6224b62da8b0c8e632c448b285ff00022bf4049803f09fe2bd4048808f089627044de8e1319fe1cc4075940906b62be418181308e6334842e5873116611f5e33790b28f9f222c7f447318d121a8447988bb16291c1604993e08dbf220c58340138c02224400946db939616b424f849d1d923552320c63b1a6d01d603a842d104e27220f0c5e10b5905f6584806b00da012c0378049009a1cc2095cb090bc60782046c00115fa024c046808f0255000604988af0c8205f40518001160a024c01f84ff15ea0e7c36f8695162a33ac43486890d562cc445d907927c100060f080010c831f3c58840018002028e2ee8b18800301ac036804b00de0124026864109fe2bd41cd86271b861b6c596864101462be427f8af5082a10847678b01166200043bb8a531652385417d89151e9e1f6459246db9546190236cc39b045e1c7471a464180960134035806d00de012438545dd812640ec45740a38146078604988ae8147028c0bec64115e1028e18884ff15ea028c58885df0bb22c645868131916e1f5a051c4ff15ea0e5c4bd903b1631024e0518b1920760784582838715f20df457e839115e213fc57a897316521b6459880931642031e12291d301ca36647bc871d2785024e0f08b0506fa2bf436c8b31000e05f44b98b29070e2be4188839115e2028c0498b1101ca10c421580c702622c0463b8ffd11862cb4258892c81271b640be80a31632023c049868b0db628446c285dd16111b664b98b2903c22c141be8afd01462c6401f806f00da01ac026808f0092024c02586d916221a4436d8a0d19fe25d43828dc292eb13fc57a806f00da01ac026804900963db454c8735917223ca382c0a316320784582808f01261b6458886910db6283467f838715f20df457e837109fe)))) (q (q (ReplayFast.packedGroup 6 0x1eb24e4cd750e852646878874a92eb1dfc5ae496f9b3a3d6c877800e92d3037c0cb49558e461ef24a5cb79199e2eaa4a3c7170e32034a2d1c7ed0e8d168662f88ae81eb04dc2d440b98ada058405c80f50b420c4c0dc8639090a22222d0c5a3083203d405c8161010a15b42d089df0c7239b42428e07010a277c68e8a13020645222d1c0b9037242022d0c4291f1e1064ace4599833e22ba0d0cb8706ee2e8207ac419000e22347c7887d017216840b080870ada24640dc8de92756344c736863b0b3248b40d085c90ed241a407a837b28964a5417b94ec86f7001446340f5948203d492741a182c202e40dc8de90b3215b46898e6d085217247c781b5112a05840dc81ab1bd2168c2cc826515c502e62d08f8f02c215b40038321017206e46f493ab0c76199c14681ab036a10a420c808f079e0fc480482bd06f621f42d185990f7200fc82b85cb100a08141328cb1164e0682132c13f027a09941d4437b82c206e46f486671f1e0c849d58419000e246405c828d011e0ae48048429036a15b431c85a120de222482b871b0f66166c06a885d0b9647e41bd92e8817315b404381b9017116860b081b9275622442b685a1128e05840dc93ab036a22442b69287093a02f41908eef20ad16860b081b91bd24eac448856d0b42251e04394a921ee1c5c05c493f81ce058c31b493da112415a424d4410b950f7e449821f218d0a2e145806886870d1c1a1827483830f7c0e0473f8cf2347c64587f711c500be1b982a91c262122000c02f00021cfa49dc02f00022a7a497c001005e4262294c001005e14a234bc02f00021a5a495c001005e3d02187c02f00020c3a493c02f000228d20a3c02f0002051a48fc001005e3a32424c02f00022122459c001005e24ba030c00100c1205e000802f102d21160178001145d0aa6000802f055120ee017800113a5159e01785668edf00bc7954725805e371236cc02f00023f222eec02f125516e601789268b2b00bc48f4593805e00046464587805e00044a54525800200bc4a34507800224fa282c001196913fe000893a899f00bc29244bd800200bc49e4467903a36e21bdd42912aa38e41bd876e877b2f244228bc4875b06e437b415982b2231a1afc8af2b3246845f8411182220dba1aece67210d0aee97b8c36848f001c44783ff120e25a2115c71d0e3e4222049c0930b2907367e281cc84530744081813e83f3242c85e8a7883e7510409f403587fe0bfc01a8a3e839b034c115408ba2ee26e45af879117ed012e4588dc6806b11a415d82fe8067224c9b140318d521ab4007402f80622b042c3835f15ba2b140178033006a2ad2019c04b158a00cc4b98aac806713fc572858706be2b74562804b0f122b643408031158241dc55882fb00662ba401f83a713c637ec4d38055157a0fac8248506809713fc5728031158241dc55882fb06be2b74192802f06ee2ae44f181f30db207e4a9540358076012a017cac50f1e2b94562802f0f122b62017cac50b0e00fc1af8add005e00d438988911dd61d0c24483ad15aa17cc0e68f5b0a0a08a42a08fc3099e36744eb8acd1b06022a114cad50be6161c448835f15ba1c4c3a1849d1dd61a040188ac1097a216c42f83bd05f6119c03482291f8a091a0e6cac5075a2b542f9835d0b0e22441af8add0e261d0c24e8eeb0d02021c7e184bd00622b042c385050f2a2ac41118069039a054a25ec35f15ba161c3408031158200fc1fd83eb08c62ad455e882111d622bc92e84bc875b0d7c56e835d0b0e22443898743093a3bac3408ac500622b0449c81d5075a01a4282816b1aae054c8e4908707f62ab4966925d1569141610c804a82a7355c0a98196875b00c456081d5010e24541af8add0b0e224438982f9057a507c111846903723b3c69a83ac86bb161c448835f15ba1c4c3a185930b42165c282863b1dd6081c562803315d20d7455e8a65156a3604025435d8b0e22441af8add0e261d0c2c985a10b2e14143408ac500622b041f5835d122a141e22b8ad48a0b00c4560858706e234ec55a838907162ac425ec50515590ef6111804a86bb18ec1af8add0b0e224477582070e2600cc574803115820d7449c8e6703aa0be4a0f846908322ad41b88a6515790d762c3835f15ba1a0456280311582536c17d804b8f2a2ac2019c0311582161c1af8add107600cc02584ff15ca24443408c8b03c7536c47382f91a3d012e41d87eb0a0d00ce41d803115462b02018d07715620ef455c837d00622ab445988ae80630ef455c837d0b0e00fc019803103c6012c55a84bd15d216e456a8131265e0c0c189863b06ba40d455e45b98b0e03841d2835f15ba3e9456685fd01fe33cc7788d3b0e4912f60258ab503c60ef455c837d0b0e3c446f38ad51f4a2b32025c1e3077a2ae41be8587007e0d7c56e8dfb1c26295427f8ae5097a2bb445785d3009603fc56284430be61e242e58ad515b21a24350801313d23622025c3bd157200fc1be8dfb1c2629546558587159a32742be8ad500962b44574890f281912f60f184ff15ca00fc1de8ab906fa37ec4d3830506be2b7425e82430bba16e456245dd877a3a1c55c45b986be2b742e985e3009a2b3225ec35f15ba20840038ad10b0e00fc6cc85db14721bfc43e871d0e3e2b8406a88bf13fe158456685fd1b5645420f1c3bd15720df42c3803f0062) (q (ReplayFast.packedGroup 6 0x35246088aa3181e1dcc5ed43e3973224346998b7f007e305c1f189a706b208c46e18863182a1ddc6088a390101370e2a68986858b261c17d82c494f3153453c4d339bfa30545fe88af1b722fb41c68b63074231dc6998b449af3048c4574d49921a29b42118425106a003a077cbb1195633fc01f80ef0616372a69ccbfd115d34ce2fb8bda995f22540b58d33155131de0ee86010fae32bc1fd93f5008d31361c7837d07222d8c5cc8b45062204c25fec2c5159a0dc45788c0f044a2ff45cc837d07022f1c5a28bdb19de0894449878f1a723052606c22518192ff65668af1181e08941b8831117fa2f1c1c88b45181b33bc7354bfd844a224c98f89e30e0a3132578c78917b52b365bf837717320e245b18387178e37145ed878913c6303a4c3cdfd1829227e17d9048858b0e345b1425997fa09645b1838f1b850966566838706fa0e445bf8b99168a089465a8f3481af225406b41c7930e161a0cdcd79181905c66fe803f113e30641d98af102ee374c1e883871f5e350c0a88449115e0e340cd415187a20c1c4e089bf133e26c419883b724e20b340d1809f02e205420cdc03f113e30641d98af102ee350c7d78dd307a20e1c0158c77033626fc2238529059225dc4c9893b05d2179c02781c683370f44183899d13620cc41db9271024a0b340a3417787a20c1c1c38a5514a6296c4cf89b1126a383c19883b724e2112402e844704b205dc162819b013e3522566cdc317f9227e60a8387115e31dc6068bdb0efa17bc3ca87890bc617dc6088bed16c6303c5fe8b45159a227c8b2817a9b8b30443be8bda9b8722bc2f18bda98ef0e1c6bc88ae95d731dc74f4ad595aa2baa6dcc5ef17b536be6078007185d36ae1d380d102750c7e18f94249b3733ac2e84d999eb628e26a5c8931a95360e1b68e0c81070e840414d6f84323f3a6b4c88d0035355640c885e955305ac44a8aa89aa31f043fd8e571e0a194406f81d70c7640fc5cc4d3f8e2644fc51191989a7b345c86f81ab1eb51eee3dd8ccc84072e5c5c982030f2a2d5a101cb9b17261e245ce8a2316e632743c78b9117461df44858b9f00df2084389806e816b224457f87b9078e22442b587b90f6e51441018925093a02d42e84acd92121c6c5664d3b849e16a42d280d501be127c38c8b2a92a32e944a88b509a4b1c6c9b54d1b893e3f72534d35d18ed1eee8b38a68885b10bc216800f104e34743ed8c771a3614d443e87bb0782238a68ed0bd1ae1346e3ed881b14362402688ce191042320c29c8e9e85a73bac41082d29a1708946988ec9136934261b891991cc216fe9ea85be98cb224c6324cf9846e0d6256ac8c513d23e0c484881b15a920e62a6854f122a0fec68b81ab03b6026c41c46c58fd6145e3c48c0e81df2d145d883810d8a0c2c077893a8107224c78082251b0239848a087490f82145c44383031f8a4a7c24e90c308ee11d405f94bf008a434ca6c827104ea18dc0418f6b04620bec04994a7100a20ac6858d09172a2d0467c8bfa9a172e945a88cf91885342625691f91a9e2e645a28cf987021eb2677c9472051335e60e8e9706e20df41c78b9f16d2333e1888f35128e4502367c6cf115d1b4e52d8935115e1b4c2244cb5912603744a38a9a99630e9c7aa4c8d8d2a33aa642c54d1d9d304e2f8916a811b24440464b3985f64fba4f0c9e10f751bbe67786ee96630c3c01780bf0aae16a2596cb8701922d324b6d53b12d92ca638f871d01a63a121adc09d06b52c9644185cd0b961aa488b4b2183261bf20a1c1d30202050a58ec00f0a9a1aa49cb4373860a0dcc6914b1984e6003a58acb7901922cfa0a7c09f02e2053a0a8c15112e2164a252ccff094926963468ea3164504a61ad89a502512c4652989fd14aa27ac323858b02e2186a4f0c4ed001d148e291852513c12c36559807e96133cd486b4b07896e32e2582c71708ee1d0a18ac893062a366a580c7ed29a12a3e38d8f7109de2a3caaf938295032a0461045dda0a21eea11cc5dd047101be17d806f0ec92bf65e8837d17452be63f08c4a95eb32fc5764af19f963ec45df408387fe020c4744aeda896400c711888d0e2a1f848258743093e12746458d690a6e3c741588d1e95d319ec66442898cf2347c333916f22be0a22095c88302552b9644688e095c721f444185a895c30e7c56ed3c306dd2b663b88c1c825722440954ad5808627a2225c72308952b46914854d05c901e645180788d2f229434b4acd94c6386a50dca1b0f6d2b263bb87e8958b022404286c29583223c0c9840706991c0650a87011c4d28f63898a3d0e891cc6645902283c71fac488868119161cc40f14abd8fe2239a497c27d04f224ba18dc6890c6a3eb2088c31b0221086e10d816a957315ac8304ab58112209c7ef43e580220f92559c3150e3e2222558c217254909ee188827a955b0e946924aa980fe16a254cc0e115323d5a54fc0e11cea0e6454cd1c702d52a4e92c94a8951f20b43df4a81a24e301a52ec5fd009922de44388b6948b33244738d1f05f22a4a51ac16b0ad6092436f4a2f89722c4a511c0e1074a089424843e7aa2e536c1f38550943328440b545a3893e168a3c0cbd90f02300a508c23f1ef128360318357056e2a6a1dacbe7184617cc3068c09076a4b5c86e8821095232e2503c3971431275e522921893a7038c90a49cf8462) (ReplayFast.packedGroup 6 0x225c5474265989e2e2c5fc90a516a204dc13249df989e001c2b9926f1162012c5fd8c0b19322f524aac00702261cc431c863501ce0a544aa900919b5248e1c88b5280bf13bc2bc805f0c6d18ae9579155184617ac5fc4467800e044c0ad862b1246058c390846692a3058440e95aa924718ac003811302c20a5465d8955103a3232055c05f000e044c05581630c5632ea055c0070226017c1908923032a198c0c9951919b6308c0558c4d001e33745e993c31c222d42491c0070226248c14a87231e35248e003811300be0c840738c4d17a6248c276894f0c721a8c6118e1116a2254482b93c31acd254606a8950924731345e980070226003c2138d6680bf001c089872109de017c0ad846782c2119c003811300be1374ad5405f9246344c0dc8d130e42277c9f68ac3255e017c36149df9f020b8c9b6492389de1c8400381131946313468986b713be0a4c21389230f7d328e2778721000e044c0ad816109ba119cad544dd82c2056c2bc84ef0e4202f4a9392fb00d213740074c8d802256aa626c00702260b94626958280bf344c3908007189a1a8c02f80111f8d2546a248113115e32340698b5112a20e4420a8bd2991b044c5c5838706ee2f4c20a8ba4989b310c90889e9272630666de8c2c982f27a4073811306321c8420a90571232064c67b885a850b2d445e98391050a302260ac82119052bc6414800e8ec720843b1462599e6145457886251bce42a489e4c11a2323aca607c8af181e521c5bb4c0f870e497459e4bfd99462ea23afc8830f8e1744240875f097d0576621888d0ad62d4c2fe91f518823fa45fe8ba706323ff473481051c0e14e424092bf01aa415c82f815d0d8d2ff662191f5188222347f48c2517d217cc65f8e8717a919ee65f888d1fd217f42b58ab922a219e433d849d06420a24a2091a920ae0574abb92df26112fb618590d51c512f6e1ff89cb1be92f1e28b8ad4925f001c04047a58f4e24bc3d24b29910a2ca25d8c05514a507de0fb8d068f031e045b04b99a88246a25bfc68d0f5e3f325b1c71b05260074417955e866f221419b4acf8a323a3a2dbc5610bca16da491c8331245104e0ca8412863f1c8c18f47af9a563c12375d0a90dd51bbe377857c866f1c843d781570799008e183814b129a527a010c02100460cda538c5e10da525c64468a708fcf0e1c56742c385ee0b0a3b7c88d1b291b6e1fa8ec90fce1e12369c88f0b5a1b6c24f874127bd111601f8c7b0da62c9a1ddc7231ca10d6e050835a86970c444478ec90aee50bc1a542a18ede11144b8850505420eea501c3990622223c764857714051b3e01f86d30d9e3eba5a2c5e111261cf49a341e19106224c4e5849f03c12c2638c8713128e4f0c1cc8b0883cf224c0f34af1912a038492946b58e3e1ad250ec71714391eee48187ba95bb222c6bf442d920610b256ac9070846356c8274a998e3609147228ece9513393c543473f9116241c39f81279116241c09349878e4a1b724bfc7b70c2b414442f451788463bca0fcc42503f10b161ff888f1d050a2633d828883370b1456e408197fa02040cd88ae858b1c7430a84b70ed9096638d8d2519d609247228d2681df32344344081810236e469c4081930e2fb428b80ef18322f6c04082c5178e2bc460788af04b2174c2fb877d1a4215ac2e48b450886304228bc2c5178e0e1c62640ef9bfa30545f68af1181e0b145e380ef1732020428b8b451ffa096228bc97317b50e364bf821282e318041cc8a9881df2f6c3c782c5178e2fb460a80ef182e22347f48bb102e235aa077cc15058a2f1c1be8bdb17da03bc73385170719181644a8351069a0c54112816b2639145e45787890efa174c2f18c0f1822093c8b2889118d10e361628bc706fa2f6c5f68bb102e22dfc3c4838d0efa303c5b18c1106ab288c6bc40ef81de18ec03182c5178e0df45ed8bed0f12303c44887fb115e09642e985f7210e3bbc12780d5168903be56a82c5178e0d545ed8bed01de2a241e783e116fe145c189889500c6019c3fd82270c0a4a0c2f08d8095130df44658a47149a1e241c6877d133e24d46078b6318222a2445740ef858a2f1c1be8bdb17da1b345d881711a6e2dfc5208789071a03bc6078a2316c535ae6ea8b7e989b31345bf478da97e1e32699c2f10f821b9a58bc71316651b9e42e86e710bd020604082df0e622bc46078a391b8902060dc8731058a1ac40188b17087a14e40408c151a66303c3c5877116c6320c6084d33858a09645e340818e6221043c880810eee2d8c70f8c1095131d3c1be8a890e4e1c4c5668b7f02460c4c7354acd87c21a5c182927a8a6f4f6c29b42c5858a261a3b9c84b122a332433b81db0df21cc617181b90a7a003a162cbdb058a145a362c9151e5a1cc2162c915058a20146998b7f0f2a1df45b18c11104222ac7ad8c19182e10645d8805514a63d822a9c2fb1ad50f8e1828dca858b34cc5668d3316fe1b3401f83e31832154c60b89e9058a37f460a854d1d9e0b945ed8b9917623b1402a89a714a637fc6e588af0bc624ea162c6c5058a261a362c915130d0b1616288628aa70b1448985531bfa218c60a45539b86154c645854f130d154e48987730aa61b1460a47738cea144c47346c597b61b1484545539082154a172c41705c90f8e1628d3316fe108420d842508463b145d8800f07c6))) (q (q (ReplayFast.packedGroup 6 0x1c5c38c810a831700445d29369118d01dea20807682eb09bc1d38044825f2e2c31f8b80822722bc3b88387170500e60b5807f007102f68cc804b9ede22ba01cc89515524a342d5400780724c6c0038113009610bc05e404b9036012c18e871b024325b43b2411380960c7440d871b0f72001c2ed81fd00ce262c80c40b59a56001c040931119f62ecc1848b8080533bcc67580288097001c3ef804b016a20bc2ed81fd0965035e3b88b48817328ec2d640af815e355c7c6936480bf39c47828bb28097017c02580391036001c05c842f085602f406b8d710ba61af4640856b1426172c7b78925096a32eca2040bd8e3602f205cc7dd19ee012c02f844118ae02e43918337215228ca05cc04b18ae017c01c80b90856035e743845e817335c440d8007009620bc65d87650952315c3e080b900be110401c801101021f4c21583211832044c2588d010c7e035c8878b9a8227315c01f8441118e291c6c28e87250a37cc1019556817b2d8c6ce800e8173012c40d842d12061f6c08986211c5e02f420080b9191502f648181130c4202f43ed804b085a206c003819508120ae41598a6921921c846e8915682271f6c481804b103621f4638898d143502f63ed8903009610b440d91931e52285476480b98a16361a049c6251de1017e02f8093016b00e498d409383f2012c0978f59084a1b0a02fc0391d65012e03a809300be2424025881b24ce02ac5e680931036242402f804b24ce02ac5cf837d0126206c48490cf047502ae003871b1c3606e4358809b05b629f4aaf847d1bf1024e01c8c9080bf206c4848a6c807300e4484881b293a007a01cc0390126106c02f88931ced017e049841b00be00e462b842b07820f1c34740938e2a206c3ec87b700be414442f82d1146e1d1c3a2889124e500e638a881b0fb21edc4c6803920a2024c16b885e8127206c3ec805f0e2a1edc04980071de628dc0558a310e8d02ae40d87d900be1c543db809303f214cc93381051cd21744939887f28b1024e21783bb0526003c6758ef3012500e63ec881b0e2a263448181f90f6e017c00380ab293a02d4215842f07760f2c1e083c7001e0794675803909d614cc27085d10cfa14dc79d8196816b206c055949d0fb21c540fc87b700be28dc05c874b12be02d493940b99122224c32c8c0e81571f6440d8715131a1edc77982d70c29024e27585332882174202fc7d912ad012e484825c8073224457f4011802242ec003922c802300e40088081116a27a44158c3510362b2201cc011010222d460c804b0072004404088b5012627a438a87b90f6e0a4c02f8bd308562e941be80ab19d610bc0078533026e234a055c0110072012c38a87b70126017c04088b5181202ac05e847706422f4c4f4842b174a0df46bf816b017102f604088b517a627a4049842b174a0df405e40ab8022020445a8c0900be2f4c4f4809308562e941be80ab017b224405cc9b907f102ae02587150e8501de068905680bf0044049841b13d1012e0088081116a012c3ec942d0fd1012e0088081116a306201cc011010222d40498cbb00320a543918df90a660eec01c8cb909ad00e60088081116a30b4417942a8023001c089801102c200e41908163052a1c8c02587bf0776332c27682e5257e10f2025c007022600440b0881d009622c48fc404b8022001c089803902c60584233805f017a2c6c317804a80bf004400389510225012e39180772462003a01cc0070226004430684dd0072062c4588ca3002100e661688b11b5d0046003801100be22c42bc84ef050618da008c00702260c8405c80111abe0f3466d828d01ce334c95791550096003c4a78c47007202aa025c0e7037206d431c93e720ad00e600381130642004466d80e719a622c414140118172001c08980111162048401c83f121520fcc273844b127e402495785111232216c8fc4039800e044c05c8011116200e40f683ba8073001c08980b9002222c40908f53007205d466394c1122e331c073800711622e345ea83cf0642183443988670096095c034819120ae03ac27c89a7133a0cbc45782070656062c1f28dae84af001c458828d05820a1c3dc4175802222c419e4121800e05d201cc007002222c401c8175264100e60038011116202e408983e907e242a41f98bd509ce112c1c8837d127e2d4c5d392af0a2232f49e18c1723f1004605c800702260c846268bd300220e441c3837d16a22e2c5d281210072039c7864011800e313405c811300220fc485483f309ce112c49f862b115d004605c800702260c8400884270242039c01c9057032253f41e0842913c100e600381130172048421393c30072042c5a8800f181253042f380aa824332ec27692be80232f4c5c583cf0172001c0898ba504ca04841dd801118310486090800702260c8443380e720ae03ac27c8e1313821124457812516a251042624121800e044c190887310ce0cc44cd899d195626fc1ac9409088e1124457823101d6095c0dd81210ba62dbc5a8813f027a09a418f80e720ad09960c894fd07821ee438d871506d102e60038113064221cc438895509ce13b43d987b50f560f3491882e50f8e1cc41e790a9001e02e40d58429189e277c319863b032a104c9c3826520ae02fc19e88b117162fe427b8d04867b001c141426593be001c0898e4b26a20994458833d25a6) (ReplayFast.packedGroup 6 0x36045a2874691fb19b447e495182c6415a4a7c16301011db60fa821907621db249fc713112228d4703491f81c2224457f8b4522a1245e2b98c88921b0f2403f462982c618a438b888891fb19ac03441f79d8654640fb48fb8d6e1acc00748f791c623843358c8a917f1c74219810b094d1f0e2fe85d120b212e458647318c624b3c040461fa03e3afc99d86328a7f1c7c38e80d486db1c7c95e436590b6209c74f431d911e289217ec88f0c76236c66c419ba4b21d0a014c7c1003e00a42108e9f086220d430f80b1050a315c0cd8bd1258e3b5c29f42859d3e20d44c084bb214e391c6cd419b803e00a42108e9f106a1f0421880b11c16510a058cd1112061cc451f82fc80530c740148e9f106a356c29c8cb90f86001460a90da80530c743e0801f11f622fc01482850162001460c40b1873223ec74f8311125e39d476b8a9f0c6e066c1b691b9160e02c2142c8fb117e00a474f842108561f041428e750eca14b41b28ed707ca2ad21b2c47f11260d947a3476d822202dc1b7436588fe0c441b2824902d602c4ab084a124760d32014c4311d3e12ec85380290ed922fe47d88fd1d3e1084441871308660a1425d882b9c8e1742142c005050910ce38f871d06220e649e191a5112d0c7638d882b21de1f0438d831d086654ec007401f96f222fc5bc912b00de2e048988b8921c224244109593003d02ae41589050c3e02aa037cb790be601bc36688d984ca22ba16ec98115d50b0e8738b82853b0bdc777885d053a088c161429d85ba0a72469c2651fce22ba3aac5fb1122172468c824f08fa1b2c733406fa266242c210875517022de42f987890efa22bc5c18b8500de3ed23aad13322162434413854d10c60bec3aa48bf8f2a2d5245ac55b21ca1162454c3a708d2064409f48a781363662452c30726f1225e3898b2890eb1c7c1248e0c85bf0b7c072419d9782067492d48738c0215b436940ef806203ba1bcc7711799043e2b5810e84670de411947bfa0c61efa438c55b18cd1ece01f87b28e031e1496a46db8ce21c02369c88d0db519f603186d286d733f433e436786ce0daa433c835160d05ce38e817283970e640e545798e2e15e2240c6a9090111b6483846c8d97018ca93460d8c1a1b2a341c60d0d051b1e30686c68cff183433f40178c1a005a00ac60d0029059e30681668c6f183471f44f58c1a13d2278c60d09e105a63068168810318dc04046318c620202319c6330101057e0af808082c7058c040428f851e0202274c4e90101199633280808cd319a4040466d8cda02020aac1550101056e0ad808082c3058404046298c520202333c6670101138e27180808cd719ac04046b78d6e0202353c6a701011a8e35180808d431a8404046638cc60202330c6610101197e32f80808cbb197404044ed89da0202359c6b30101137e26f808089df13bc04044e789ce0202073c0e7010115ce2b980808adb15b4040483f918a0044465482f918a00446f5481f8e3a006425c8df6821f223408746a5807e1a923d2c8bf0f491116458844480f322c403c481b8e26207a1f1c37707c51fa600c8a3c8f7f24244c444c195ce13023dac0891c751ece624953e8f571e144794793916a2dfa3bdc88d1a751d2e2ad8b108e63240c5344723940e34fa380c8d71d75082e48a820a8de3019479145d5914617522aac8a70aa91bae4478da08db7243c83f46d3858252da35ec88b16551ac6452891e80c3018434b468f807e23ca03bcceb00ed19f64e586d2804b13ec012436b86d6360a31cc8a919f118d606d8ae08c5f036c5304173910605ca047c419011d18ae0dc88748c4b22ec6c5461591523c0a2f4c9132081179e4488a2c8bbf0e9446c434b87320d2a2bccfc5161114de1d18c768a6715ac50c44f79126275a275c88f0e011386389913e82cb1c540b244dd8e3a47ca26bc87f204d13164528ce08967229476944b1911a2a12240c56b13a111de1cb877a88db0ffc8ad446791163ea2225c907225d10f61cb8e60885b224c47b441387421e4a204c88f23190266300809887f3225437543f78e363e221f8c71b2abd0f96449941e8797222c73743c9912228721e3c82114710f064458e2c86d32234236433d920a1bc219bccc9208d00f6003803c8657223c7ca428791160fda141c6db002106765e08371189e3edc5bb838b167a3044990819d178a178c1438101037206c48d288870f1e2f447b685e909520a0a143c371189e3edc1e482699eb608ba132c265070e120c6278fb704ca0e1c1348bcd07162cf41b8822f0caa3d6c1438bc484d309a413242d78c6a0202132cb7904ca0b5c5be430999fe45ea132c371189e3edc5bb8391166e041434a8ceb04ca09148d2888501b612e48f987310ba10b5e5c08b771f6e313c16b877d170a1e243c78b8317123d6c70f42d785ae50cc1c3912885af177c2d88c4f070e0e4459b81011f6e0dc48d28433110a221c99081b103722de43c48b8318fa12a44b686ef05a318e404042878b62315c7db8c4f06e20e1c1c58b3d020209a45e68f6d0bd2469421984a9110e4c840d881b905071bbc736808084d30e1c11641ed8d2a33ac4348e7f006209040f682db05c6221406d847d0f7d09968949432845f09146418a391ac61204442822e84bb2e2c1c38bd284af14ec171883e8407174429684be83db04141cf836e83cb)) (q (ReplayFast.packedGroup 6 0x1a9c93982d687e3290467f94b31ec1022604495ba87db035411443ad81fe110c2e541ef8bfa05cc6ce954a822b0bec664891109790296007918307e1022653981151f6a029c1bb801f171a067c04487c1189e0dc480d90e303de1fac3fd8b8b277602949dc85ef075a0fb22f4c44301fd0fb60eb801f171a229c0da81b1037204fc05f81931a9e203c31943ad86e2313c7da80a70112067c1bb801f022a406c8718b8d03de02949dc81a1007e0eb4007811b1f821c4c3fd87eb05f6201417281b503723a9c5ba83ed2092180c55290fb147201ac12f898c87db2e2c402801f171a1f041e784551e1e0fb45238a410bfe26bc5be83b70ab22ad21d6cfb5014e0ddc00f8115171a07bc4029592814b1fec0eb87eb1716007c5c687c1112224dc29980df170202942fe8b7d1ac2294c69587af119219a41e785ad12d249640aa8cf4814b1fec06f85331122075c09f8cb30e8206d404d80a4822b4eec5398987277222440538377033e02247da8c4f06e212543f787fb03ae17a45c089150c02399c1d681148bd3007c5c687eb17161fec06f88910f8217a46b285330cd216b43a08ebf093a029411f828f0101261e4c38a738fb225924c3cfb5014e0ddc00f90e3033e313c1b88965003e2e3401f87c105f61fac5c58f61273e294c3278d2b170223241e79048926f14cc0384837906e564a413c2f505824fba08ac60100c6037c1ae91c9027e04540b5408981122592407c87f0d92039a349c4bb01fd12f62018cb081131f0405387eb0ff612f40448fb5189e0bec0538371033e0ddc1058b8081130044053819f06ee2e2c044818b0cb717a49dd4089989e075c9308089010e2df46b08a531a56395c46489370c760f3c9dc8969087e1ebc0ad45e98efa2e1225ec377003d029e62784411f6a0dc45b9819f07164eecadd892917460bec0538ba7125e001c48581a1084a059c3e087eb0ff605b420d8423171e003c28e882710c6150425e820b173512f65d285f30c7e3c145258aef11363a7413e814b130d059e48582fb21be3d3c57840a79f6a56ec4948ba3189e0bec9dd803f14e62dcc5558ba502ce1b342f980a70d26201442f854120a217a45cf87130cb619442a88fc3010a066413185110d0221fc0d08cb9097a12a45238a4b1b0a3a740368af311f618c232dc0a71f6a56ec4948ba3189e0bec34988050cb51a4e05393bb15562e947da95bb12522e8c62782fb16e63d8452980550efa2e3c5cf82e508323d6c32dc85f0a5a32e2328cb17001d17a63be93ba834713b43db418b8e263672053c16715562e94add89291746067c627818b148233fc7b08929174656ec5558ba52776059c627877d173e1c4c0d186931b3a1f640d087fb02da1f0400882e5014d068e627819f2b7624a45d18aab02ce062c5208cff002235820c5c7c10d9a2e946a8818a814f20444078b73007e3a9c5c7865107b23504577889b148254b43d181a3128a164c053865a87db0bec65894ed07da4a3a0b3caab174a00447da95bb12522e8c62782fb16e6067c01f83711736077448a904902ce0fac2f48ea7171e01545298faf1ec21a2440286f71a6a437c2ff87c10fb2502c3288aef0342291c55ac7a312992aae4768fb52b7624a45d18c4f05f64eec0cf844106e2404444587eb14663d3c5558b9b03ba28fc8244aab8d9a3f0c3be8713173d2a3e0908a11156e039c2a98630950b17fc87d8a39047e33ac4244a7d8aa6039c53ac4ed0d4618c2536c8910bce037c1ae4a698bfe15c2530c4e70c6128fe48a8c8b08060fbc66490950a9e4a3c3728c610d89255e4468956892b1e3c24a45e9879e00fc31d85e920122e9481e885c91530bec9cb85ff0a9e172c37b88a91916376a51ec1d11eb528ce48882fb1e6e1fc46648c8b196128c60ad808087130c941c484508c47318c92e8b4b0716188a516d5491c3d066e389819b18f9289631d8dcf0cc1272688b89c8943b21a444885fb210e132412785c90eba12fc2a686f494371aa444885fb210e16941278d750b8b31e42e2489d8e32227250cc1630c65278643f8a74855f0abc74f497d9eb6358c877800f0a9a3fb442f496f801e3d6c82e48a3873200ca422d4cd1dd51f2600c871d097233ac243447f8b9e11fc25f46ed8dda21723d0c71312dd1e7e45186991cf916be33786730ce2376c2d745538cbe198c0344167922a154a056c1670159185632f86631d22245430a479d8a9a1a8c37c461d92260fbc4738d0d05f218567a782e4895f174c25784ac88fb0fec2a79396841311f4104455d8ab615744a687110f421e7c422861c877324146358fa3057a019c389874713c21282155c2ab0c2a0ee434d87c90a4a25f2119c70904650ee61dc83b7029605243ce827d09fe23e434d85248d0733cc24e8fc50ad617f467990eb0a2a1a0c9538189043e01da4f4ce69265a3ff2467c399211e233a4f0c479194d277e144816b18d2127479949d78a1613d23bcc7130ef21d0a4e8d1e31bed270618983f51cb207dc58081890cfd207e40f8aab0d6e25ba4c6c1d71b550bbe12282ee82eb0bec0ba80a493172764295c2e310b90d5e445863305a219b43358b0509e65264034852b05ee0d5a314c5730632381c58186292a3223ec976892505a1238e7ce88e30cd645ba4c4c7191da125b644887171d29257e389950292af15ac7f74955844a) (ReplayFast.packedGroup 6 0x45941b780eb1d4a505a0b8c283062237541e28171026237221e2cdd50b7e45fc1b882830b7e11ec6ea8271808a54941388241078911ee6ea828306220dc413d920f0b7e089497f8391169e1e0c5a4445b85060c441b8888d1d9209ec1a6920f01c601a411085be822315ac0b588b7047a044221dc6670ad60a0c1888371111a379c022840507ea3b2421d85ad156241ac24c810b0c620dbc12088fa88770c44878873104d6138c03f44058ad60a0c188888d11120dc41a6856911ca3284071847b19924f2a16ac3110b3e32bc135c23d06de09ac0da82d50875100e2028aac85070a0c1fcc2c11d650ef61de837d1be50b061be896a8507466460f8a2318b906160ee86010fad02ee4468fe312be127c68f8c8b194101f6aa492ac804f00fc446917b0ada199c013807d19160fbc20188bd11e623c46b086890c6218cc28484e70f5216942d688090f860fe203ec07d01760a0a03ed17b0cce32842b6803f111a1a2434886310c661434160820907f201f4698815b030a22f42d6952125ca32e203ec6670ada18c4013888d20d616942fe807c87f32a0456b8c048583199c2b6888d00363c740c2906b0b590a0e8bd86670ada328431988ed007e23cc47a8735117a056c6988d6915961e0c61c40bba2f6009c03e803f0d1223cc45e841505ca4d2c4b286b31db5009e333856d11da00fc446891b11ca238405c868911e60a0c45e8265004d02e647088e5058218c43198931290901f6333856d11da00fc446807d117a23cc34486310c6606c491185ad0b521424835860919163c7465095211d7e2c3c884928e80fb199c2b6888d23da0b9420b807d08b602e430485a9159e0fe482c86330a6a020205cc6670ada223447d86310c66137c274815b07f2286469880bb0171184e70285c88bcf1914a7488708bab01a48bc834d0c0e2c822cbc8931c4915a644a8fc5231e01fa283c893062a0d340b589211f8909fe4d88ced0c9215a430985070b7209fc1df45678c8a3a222aec7fb112650822a2c49905f6437c48a885f21f614449c8454182b612546df81628a6301545298fae8a4b375c6f644bd9bae1eda24ac4ef0e421eda234c71f13e9054e25d815288a70bec0ee889f122a446c1058f5b0f8e1ab445444119222114c947843f11ce151437243db8a622b421d9c05520990dde442872102c60f32052c11b09ce3ae404086310366029218fc53314b90bb62b390a30b710b362ff80f283e7180444885330b52257c06f85e6838b086411f831e837717fc0188ceb14d221220d1c6a70c61068627686cb163629f20cfc71b0f6e029e27682e4812322444b6898901aa07ca044d3bb092a029c1bb809116ea313c17280891f6a313c17d81c51046217c2968cb92b75054e2978aa482371c6c41681a281234eec24a93bb2b72071462780a7033e0ddc7da801f171a06ec0088b8b02a64ee404883cf06e20bec824808927760bb45c0864f059a0f6c1858a6f007e1c4c328811b14c606c47f189891f8649cc675885f1aaa1fe440281a10972125c9cf87cb1b9a29542ae82d685db2e04327803f16fa175489184c71db90b361d9928e82a7029c7da8377003e0ecc0e28091079e02240cf8c4f06e22594add86810e2622444b68fe325be26240eb80df251e19440da81530b2e04fa0ddcc4f1f6a067c0448091079e0b34053837706e224a45c493bd03750b3648993ef11ce0bd468641c5814e0ddc32d412f8f6e5544273806881e700c40794091812220140e28fb5014e0ddc00f8b8d0112067c6278371115a56ec448896d131205ac06a9129170a257c38993bb23921d0c3a2878f1702127c5c4806905f6217c0f18dd703ae3f0c36080110a5e062c3b58b7d04be35840a2813b14aa165c0758d8514be18c2048c1c5014e0ddc01f8089033e3ed462780912b761804448896d13120b340b580d5171611a42d44091838a3ed405383770112067c627841100222e2c0488d2b119618ec097856d2b7622444b6898901aa16b455c91292776127c5c2878f12be1c4c5c480690e8a075c1478633010225a4562901f07d628dc4c74091814e0ddc5c08fb5003e2e3401f8089033e294c24b88ef16ea1a240488ffb0d1a17f4176889112da2624190944102c6035482b42ed814e0ddc0cf8fb525820bb43b883ad1709104620881c488d3007c5c6863b164d10466278cbf12c90fc62b585fd111a257c68f877a859b244c3388ae4838b25949dc8fb5014e0ddc00f8b8d007e02240cf8117189e11041b882fb07e241245c085eb037600445c5864f119629045258cff1d3a11c425e8689012207145ba8fb5014e0ddc00f8b8d189e0bec01f8089033e0b9459388052776217c3be852d154a2e120e2c8cb148233fc78f8a4b1d3a26bc1858de5163e0edc40282cd10be14942a089770dba05bc0e241bb85f641245c0801f171a2444a0c84690c76046c0dd894911ee26945ba43f1814e0ddc62783f11716322c6278fb5014e0ddc044819f1466143c9dd87890efa4b045c2888b1fc50fc69dc80a706ee10445c0801f171a22c432788cb1f6a029c1bb801f171a0224627845507e112f64778db10da910469dc80a706ee3ed400f8b8d0112067c627891503ba28fc0088b8b07e21164465863b0f3a0b9420880a706ee313c08d93bb122a02247da877d0f12437c5c292c11eb61c4c7f192df02aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb40d48107a4be22ba01bc5f317bd00b601b800b005a15ac142801304ca22344818821199a357408384351dc2026c26e84a30aa2365457486e48353236465485f309d1057670c92671fed00de01687bb289500b601680130ad600da016d4171d6615fc005801302ba00b40d48265192e00fc03e829116f22eaca3f8c6f167e22bc32a8a008523002c009826508ae325a0d4c2650352325c01f88bb1d4e1a3c52a8a5314b6267c70989b1126a3acc70888af259617cca23900116f22f7c5c982530fce0f44938940706624274785899905d106a63468c96805b004c03e815d03523dbc01641a98cce223455c895720d61cc20aec15d00fa002c009888d04ca06a42fe8c97115e17cc8008c9117c20a4407f84b909764af4363853f13990a462e485cb09720db4a2041a98016004c132804a82bb01f40058013118a06a45c6815d1e7e30920d4c01300fa2234005866703521adc47d82910cce22344b8829312360b543ed84e722e10a4614888b91f2e2f8a148c00b0026099403e888d0cce06a434490c50522174c7b785a90b4a037c05f845b079e45bc24c80d506da27a43d88a55133e0cc4182845e8523002c00988d8835315a431986310bfa416483581a88507139c04081e18a82058440e407d802600de62b802d80162362009c00b111a19c4009802d20c64444215803714ce2414622813b1dc201a43fe8191031a01f40b58019110e220c77086af0c0216443b6874880fb22342d6849d0e722682016c07d0bf615ac369802c80fb00b403e87eb096101f601681e10c0219c4141816b13c201f419a4283801643140558775005a0784439856100163d0c1b490c51e12037c664902f079e02fc01f88af0bc62f8c5ef8bab0e06229203ec671111a42ac75e84b0805b004c016807d0ce222342fd856b0b4a31fc264892d054a35d429f954a80fb00b41528671111a17ec2b585a500261324005875d2896093c28480db0dea2b7401886a900fa12fc2e2424b93123f5a03ec713049628b41d8836f0b8e01f2136c19d0722508a016c01328960a0c441888702d607840168fd7073e08f410c836f040a040432b82db001d00b60f082832896004c7eb816b11060e7c11e821926a200b41364283a89619c42cf81e180164b3460740ab870e0672009c88d0ce2004c5339111120a04ec0558ebd07820a0c446867114ce18042428966827715ac73140ab911a19c40098a67027602ac57c413b80262414446867114ce0784300813b1a621fd416c413b8c022414446867114ce00dc00587fd158e144c3c386f280270a0c09d856b05222fa43c48013185d0a4614882830ce204ec300856b0ef6002c338888d157218d4862413b8522002c14180890df61804338813b0fd627843bd413b80163d0c753887306d21804338888d080618d42d485a70276278231ac3691e861e140058ea7121e022405f80df199240bc1e78ec70662266c42e8cff100a31ea201d02513762df2148c2830c0219c4148856b0ef6512a165c6a10ad10a468fc867105061804201944b0522002c7538f1d079e1c9c01f8089117a004c2b691650afa29545298a5b133e384c4d88935115e314c2f1835917822de45f28bab11320cbc3bb82ca8b3f18043bd42918fc21dec0b5829122e515a62b690730c61100e1418601007e19c4a2591f900161dec044856d22ca100c52a8e13115e178c6298bc116f22f94262877704621b7c5f04283850607842aac56b0bf61b4a271c089115d0a0e0058671111a512c0f0856b054a17ec2d2849f0506064485791a90d790a0e3388ca1001619c4a2581e10bf6093c1528045075634c46ab8f671fae35bc83641e180160224399410f8ada06440c384df0b59002e0878ec90cf2002c7788283021e3b2433c800b03c23c4427189e1289513a63c18be4868f4aec3d5400b868e043c764800b09d2243c09b86f089d3043c764867903c2512a26fc081203e18ca22dc88d11ca137c65044038afa116a013c02723f1043e08789cb1a3e13a40708403200113a6005810f0ce2012a087c10f04f613a41a3451b8d1a1eaa274c10f1baa13a2284c50f0aa913a6a258a071fad043e0878ca11baa0daca2544e381c2180478884858276169a22dcc0515ae301a1b5cc5106d510168bd857d17fd05c63048170821f043c141cc570505043e2028ef108b615ac44685fb0b4a328451d8475021d116e15280e31a62328221dd17b201631ea202cef1068f3dbc141c00b115d078676483f5111a33f43fa849f03c226442d64271995e01a20b8c1a90b5204ee23c8a3a8223337c2e5400b88b619e41b88283027616fc08881710622002c538886d289509ae188821704d5069e59f8391178105c609d845b09c6069c022828306e216fc088867900ca0c444468405111229c421d81710fe210241388ab10b5a12640859057253205a216ac81d22ad09c6188834704d60b5403f84850a3621641a1417188b619e41b88283027616fc08881a706222234444840502e2246c4709145068e09c2271c13b0b7e116c33c817100ca0a0c44683f51dfa239426fccc91235069e141813b0b7e05c40d3845a88ef0de45e541a78cf201143048477195d04ee22d867902e20a0c1888371111a1614070827b09be044410b85ad09324f0c82b81a70276097c31a44df88b6346c800447b97aa0e3c5b843c58ada) (q (ReplayFast.packedGroup 6 0x8cc384894510f639ec5f6899b136e08d4a0b87271baa2e341e88e0f05220e1445283b701f209e41c689608047009c1b48467090a116c3c2803f0006008c5ca8ba1173e156c3848e1514aa25346ea8ea68047009c26283f106d2119c242845b0f0a00fc4878003023229ec5e18bcf17522f342ad8dd518d60c2c3bf880d0e12282c0d78b77079e21ec4a68e7b14a6266c8168023065e07c44db8a1f046e0aac3d24119804e13141f887eb11160da4233848508b61e1401f86cd00060cd475381190ab6163ca5587ad18f629544cf894d0dfe1d4c3a28f91176d04663c28a8317ea2eb45f98b7b196e4aa41e8901702321eb452a89c50292052c0a6823505da3d12262c467098a117a274c5ef172513162338369090a116c001833508ee3a9c0448ec10f0a16c401f81830b1e27c42ad82c3175627fc4a2884307a2269c529899b0d361a741988c7b01861b62242c6610ae61212233c45b06d200fc013890f08ce50542588c2e88cf243c23384b191161fac170c71305c23f8a233c467000637544b58ea701121e1445785d3096226743c28f310ab6163c4ff8bdf0e061cb456944b19d4e02244d38a531a460d6463d88831a29119e4878dd50cc215cc350802d0c66124c10484670b91124e7708abc88b7116c01387cf282d116e0138dd51fd221fc3e783690006116c249847708be22ec7608089007e22bc0c185d30ab60b0c18289ff06e5124e7f4887f0cc21216350802d0c66249416c84678ba217fc585445b804e37543e78fe906d2000c227c089087321fc43e88af0ba636742569001166603ca201c2bd1cf21ef428184f087e3375404443c9867e22ba1d8d17d18010e7e487866111ca2384664818d0f3a1be43538da286db0584353863286d3000c19f833509c50d2e33080b908d2039a19acdd5004d0c261be8ba685e3109c07742e787ea165a16dc4f305ad0b4e1698b4a85b315cc35085c885a707b45b44295815622ba0e3c8bb19fe32ac6a1880b0c4a071c262424b8e36223c18983f504964dac1698ceb052a3152013c02723f1096601f837d1da5092e4478258804f009c241407d8d4e003a013c07d004e000ca25888b0fc21c5416a84ad067e419c12581bb003a0c3216ac78f115e3f5c1c38d8116f10b4e447936b19d6337414a8e3285632d740f68b92849f1b34459824f12750a962ad849320f9093e7d782e683d7056c66d407d804e000c03e830d258d01f60018bf717ca009c03e858f06320e3c1c8838716da2d3c5c483f5069619d4a18407d80062fdc03e8be4804f512c04791f5007e07ac013944b049e023a144c7131c3e0b8c177424f9116000c7eb90670f1e1c4c5e08bab17ae40c452a899f13e22cfc5348cd5040e08947078b7883d7512c0478003067e3f5c833878f0e262f04457838706fa2de421e8b928383222c48b408f97ca000c5fb85ef17a23f5c8338713115e2bf41c3843d171101f657e858e8087039c72a402d8d4219842b98630804f009cac4802723ea512c445802d004e010c00188b9100e3f5c833878f0d921c4c5bc8ceb1dee381c055830306422e4c25c89cf1411009e0018be517ee17bc7c38003258e009c1434043805a000c227878f16f22f645eb80ab137100b6a2582870006009e1fa8fd720ce10b42ef82251dae1e34793401381ce2862005cd71106a010a001c01300062f24005826508ae2f02001c02720aa004c0018027005a01f40478f650ad6240c1e083cb217a347c33c82bd057215441e48861097e20a4067c7f9001d023e013802d0fd63d92013c0cf005a002c0098265004e3b6c4578f6f07e2510a013c02d0006033c04780270016004c132888d00fa0a1427e890302ba0b4a067c08f0006002c00f824f005a1fdc68f800b002609940e0408f805a1c4c001801317ba023c3c78c2112061a046cb408f80262f7401687eb0f1e3082013c02d0016000c00f81eb004e093c06740278006009c3dd808f0016004c132845703d5023e21c8be0804f07ac001800b003e004c132802d004e093c0474027800607ac01684670016007c009888d11ae34c43fa8027049f32748b241eb80061eec0098c74819f22340f580cf1eed07ae38a87e1111a23a485a916e819f1c543f0892f111a347c33c828d0d96408473c849d09e1023e4468c69093a277c3b74027925e31a424e8867049e16b427a80df0f921822001c0031782000c009800b1792099422b4003819e0a94013808f03d6493c01687eb0016004c132803f111a0a244cd88af0ba6315c9658f6f0006383c4b68989040e51048d487448513004c109c30926ad07ae016800b002609942b68667038322bc2e9877b1edd033e013808f0016004c132802d1db615ac3f588af0ba63dbc3bd896d051227a406a867a811f002c0098265007e00b44468713004e1fac340896d011e033c475895f13124b7c2998d1f1aae03d2067c265013f4b2c457408f805a1fac4b6820d0d02223449f916f0642328468f8289056e0ac477b808f1dd2337467a40278016004c132802d0e4e15fc48d875108ce1e146c782a5060e0f4483d8c75004e29545298a5b133e26c449a8e0f066201747089271076e07040f58213013e260c4ad80ce854b002c00988d28523230c0a5927082bb240c70c882102ba357477981a985e253b2016c1a9005a4c5a0d4d2c9005b002c009826500fa) (ReplayFast.packedGroup 6 0x1fac01188af250a0dc41328c5f234e00cc28a8c92804f008c0018c81004d07063bf8b6480871dfc5af4027807e02840478023004e30f45e7832300861e145dc81c10e0223cc1208689040623aa0e0cbb90f0a21040bb8b87115e0bf41c78b6a804f00fc050808f1082008c013886f0dfe1c24191804304ae15cc0e08e55186e2f345db8b8511d605dc10186890e69095e0218323004e1c2437f886f05a600fc050808f1082008c12b8c37179a2edc1a38177170a22bc66b8d0884af1bfc0478023065e0832021c32300460e1c46c40278046236412b80a10646010c04781c1004e0bf41a5404384ae0c8c16980a1011e008c605804306960bf416a434b88f622ba17ec29b0fd636042cb8f351926220c46d839e8087095c1698323008630dc01180a111b20b9c50240439816023c0508023041a1c4c02182d484af0c8c01182fd04822362101c573011e02843f5888b0406221406d874309362c1496f866d0c61080e2b9808f01421fac1ab81c1004e222c63c88890e2e07949768203051e095c42f82f71d8e01a433588e8804f222c2b98c791c0e1c5c0138013084e23ea013c0271116236c3144241814215cc0118003062239542bc81e5069623ec45783710b7e09041b7434b8ae639540f28579094d07062b981c10f42036c35b810d1a5d0bf601188d901420c8c1a587c506460284169834b070e22e401f808f0fd6008c001834714aa27c44578371071e423c073838d05fa156484b8b430af2360217ec3711b0a27ac14d803f129a0bf484187eb1e6a324c1cfc61f0e610e36900877d28050e1e04780a10fd60b9c72c866b11460e162df88ae86d3309435d8ba68647008c46c80a106d2023c3f5888b070a2f343bf8b5b1b0208949428885128e0c8a1c2c02306d24c1416986bb261d0da6050802311b2023c3f58ed70b410b4e169800301423be41a5c023011e0834389832f91b2010e10f804285a7000c1d741499f8a034c1a740a1a82e3acc16088bb029200fc04788410046000c0508c1b17e230a431e85eb059f156c16782a594aa294c52c89eb13fa3a742c480258c321b5423784d509960092050c0a1019b1e245f140a18006023c0a482c1117639244f8855b007e210438182d30c7a17ac74b8789070e0b3c52a8a5314b21d2c4f5894d13fa3a742c582a50c321b5405084d50a9203344ae89e485834c6c759802305a60b0419783691c223a5c5a4837104ca10cc4478311111221d4073432f85820b4c011832f1c221e2474b837104ca223c188887501ce22242198b3e865f1e2435d8b928583000c798414982921a341694149a6363acc1a582d30d12008c00182c117e205240018bf10ae6008c447832f06d31aec5ce42c186960b4c344802300060b0413283688583000c0118573111e0cbc160800306d33a5c724434b85a61a446008023066b1e24a01432f95660c4445f888885ab09944dc42d38046325a155cbc907220e3c1de8b4718b22d9214dc409232623f2104c66b14c1052e3f0888b11c233c40ca87150f721edc159893100d105261328e9682271aec5d1408f811e419a06bcbc30bd62f22047c48328961c4c0118003011e3ce43c78bdd1d2e1aec2f58265071e342416a888b1a621fd420385771a162d5a047c08f289500b61fa8f28804f222c7ce88e30cda34c2011c027004600b40a581130bde08242f881491baa000c6da82c304a602ac1e482d303da035a104c027005a05240118f6d035f565c5ef4113804e00b40a481af08ee009c01681af0292375408941af804e008c016890f1eda0a6a0a5c14900062fc4515800302922fc47b692d082931f6c4878149041100b6016924f004e052c0d74291933a160c4ff41afa82e00b6013890f005a1fac104814b0f9e00fc00181af066a156c2ce85ef29564f5c6e98a5317c22de491e87091fa508263309120835f009c016814b00063be20a5c90f096100b6016931a8197156c32380ca822722bc0899432805b008c001802d066a400432a826d04a100b60138023066a3acc016814b035e1b3410480ab218908262ad8785007e26e45be9037280a2ebc1e88fd3214a25344df8a531366501c2248dd31a8649c40efc2c9028d06be0018b7b034702ac1e4402d8296243c6ea86610926068c2b986a1005a21a405c86330412077c43e85d10f3a04344b741a3921e052c6ea86610926068c0d78b5b046b1e2c5e541af9baa243c0a586610926068c3c281af1baa3edc9ee878b0469068e3308245052221f443f8d630ed23d6c10481a285230914330890f11c20e7c42588571ac61dac11bc71d098506be6ea803f121e21040018bf1175a2dec0bb8faf0f164f343448b5f100a358c43e834a8297000c7f48dd5035e052a11ac9b916c106be18c810110fa10e40d7410186e209b47db91a5020209a20d7c9b90762358c2148f5a82973fa46ea800316f602ac21c83c88047009c1b48023029612140a481af282d05266ea87db121e222c3e7871519e244840a48ee108063432119c7bd09e20af428141af804e052c6ea80030112060c2c78c9117c1053645d8cff1956046463d875706b1052e01380231baa1f6c1b4800310321c6c3dc81491116113a0a4c90f0c42103474d411999fe32ac3128dcb102d008e1b485b1007e009c001845b0f0a119c242802317aa2fec5d38c3d177e30dc1be855b0616))) (q (q (ReplayFast.packedGroup 6 0x65622a8f1c82cb387c54c882d033504d6a258181026a02c40b24135826a053ca25802300063dbc022804b0c4606361cd871304e60bba0c1c2e509da1b2a0c0c9cb00060ffc445836b11d1053e0a78f9f02cb008c025414fa896053c047c08f20cd057662b84e2829f008c0a5c089009504d6576800282272bd40014109a6463d7a053c5730c6218cc49292b88037000c1f780a7003607ac07340d7924a18c2053c00307de006c0538a30806b00d400140b1a766114201ac3a3006902b65fb85ef17c9023e0c08002804f156c79740258d322f62011c0031546512a00acaa30005002e09a8e5280132f6c001c0270016008c01283cb078206540588009125e000c623867f002a3b82013c00b004600941e583c1032a240c058888b0006343405682bd067e1aac867875f1535009601180d70162000c0128c47050a33042f58c5a804b008c06b80b100060094047802681af02c40018c810212002c4458009004624bc4828c6b1dc2035c0848113004624140588003004e433c9338e16822700240058023120a31ac77080b10ba6222c00183b91a6240240c686ae821302c40018c810016008c482828681fb25043d340d78fc21c540a58a671f4620c41598232816300240118295003d002e00580031902002c00488d8815b323c011402798b617648c4400ba636008c00581092895002e01180270016002405687bf200102b600f80ab27ba1e0c963402780062fc4011800b1e961e2c3df8b5e80172414005401592063472004c003001200540138c81011f008c0018905054612b200ac023002a023c0018c810011023e482808e802b00240118003002a0cac6404015804e00242e980031902008c4828dd510d61bac00a862b0869009e00480230006311c6ea832b04cd002605680b10622008c013888f115e0dc484780090b7e435c50187f501f900261888f350b2e45040c89067110633244818009192502b6058802701663f5c3f580ac81670c448d940b18162009c457928506e2317c1129067196a40a479040b1804e22bc9428c5f1dae1fd468540278046009c003944a815b008c21880b11d3d009e01380ad2896008c481840900060c4449788af06e22b04664867f0a220d92056c027000602cc01180ad120600b4013802301ae1e2c5ad815d06f1035e01188af0ee2317c1be815d173d00b6204888f07ea0c4c0168cc9254e06240fb40ad804e000c0568bcb183645d45f840ad804e000c3c18c2117a2044c5fb408f89d619dc50a40279baa512a012c33d106a3a7a00ac31d120a223c49783f50626239468682b5221a3b0c21780150159008e01180031902009401188d8804b0824012808f004e092c23d8d7b1eda4b4a013c88f0412023c01287db0046000c01380d7115e053c5e5871502ca1d0c6848e590a2a228a0a7c7710f162f347b68b5a804f008c0018c8104960e3c1048203004a1e6404788410046000c0c1802716ca35ec12b40278ab622ec01f868d0c7a009c57b8db30482294c27d84cb13fa1864237851f09b6276c2a440278c7a1a342ad88bb22f629545298a5913d627f474e80270b16162430c90b1037a1b5423789dd029d095e011808f004a0824125838f16ca306c7b68ad883072d7c6bd8f6d0305092e01180030531082610480230006092a104c023000632040478025041235ec2d042098406023c01287db0046000c1258209007e095c14c8283014302841be80d685070a641d7855b05062f245e58b910d1a0904395875a8507156c461837d17362e743b8868d0c7a2bdc5cf8a5310321c6c4fe905b0c31092e04482988413008c00182830626023c01287db1cb2080c011800304120dc4560867f0a1615d498d4209804a008c00192c304964b8c4574203811e0094160820304120594011826505263b6c2b98adc8527082438a87db01b613bca63904a851b035c457420380060094160820306190a0e5c78ba9175a1aec5d9420d903228e2101c08f004a1f6c1068025011e1f6c0f0916f19b6039c1018d4505260ddc91842038fb607848b7820305a20a342778aa684131f6c0f08209041b19ac27382831636039a104c427063245bc66d83cd01ce10a4146800f00d213b43368a3084070824319866d00d102865ca85eb1735009e3268500804b008c0018c81004a02840118003004e2f545fd88af13e2099423d820d16a5009e1018785004a009c01f808f014221040118003054a156c169868d0c7a22bc13282cf179e0b5428d8bcd14aa330c3bf89eb22d2426c5ad42d586220dc42a38efa859f00fc393838f059e465c1068b6a859f18f434682ce85a7000c01180a1004a0a945e488af13e209941c78b47041a2d92152cbef178622bc7088265071e29445a0420d8af210f2101c0250142008c10188af04ca0b9c23d4203804e023c05087eb0e4e2104011820d0ab6080c169863d054a30c48bd8a5513d61624457877f091209946498b6a854b18f4346855b11760a948bd42d3840600940508023183a008c46c802305ce0702106c0031df2080e013808f01421fac44580230006083438989c111b1009601180031902009c04780a10fd6222c01180030406009412bcbd506d22fea012c7850e4e21041d782570876294c52c89fd1d3a22bca46855b260a1a3431e80250481095e7f18489260a09062ad917b0c7a24ca101c0a1011e) (ReplayFast.packedGroup 6 0x24449068fa1148902e600480b90006244444587eb0222002c09a801f019904d600480b902fa000c488888b0fd6044400581350e7e078c0c141358016002405c815d02fa000c488888b0fd604440c78713026a3fcc1c4947f2901063e0be80031222222c3f58111001610840c1417d80163faa0aec0030012244405c888b0fd6044400582dd019a05f400480b905ba000c488888b0fd60444005815d030748bca3f818196b21dfc5db417d801202e40058b6502ba05963bf8c1c82bb1fac445800312220b82088cf07000503364758b748173000c20a80030842002c4758fbc80371e2c5b2400b807e000c0058aa30006002400587eb1e6e0bec0c1400b8006006c00594171a924c6a00dc0090006244405c801b26362b5489c8ff68037505c005c009017223b40c7815d0302002c7a186071fd2000c17d89110c3a059446e817c801700240ae8dd501721dd408886990ac2006c3c2800902ba02e4476818f03024b3475381ab0016387406684a904621dac4028fd880173a9c044819b0e062e740058b4883372e840058b4c819b3a9c0448561259a03344ff819b254506ae76085e5062d044600488ed031e05740c0800305f6244405c8661019632fc43e887f0c0e4c6c599817d001e1a9c0884181800624440c0419b934e12cc4b5415d8012063c476819b017205720cdc00305f6244444783ff0742345c54b894903563324208401b8012006c98d4195811235620c7c0092636000c1cd82fb15f6000c488818f19161fc4a5d88e0831f000c488908c8197000c48880ca831b000c65f80088303077451f8b38819b22ec34c85b6817300fc001800905f604540c080b90fd63cdc0668183800624443f594db0a225392066c00312220f5c3f590df115603320c0c0031222223c1ff8d2d1a2d04560fc8002819b000c17d89110ee60b8c4ec40b9a636000c0048cbf01723204001800905f6022c0448bc71ab2505a065c8f70fe6332447e8dba817300242aa8f310012000c08a84ad05f6022c044801b178e24440668a91185e2e746148b492a822e0c5ef818101923fa45da8113144a02e445c80090006156c01a86ff01962ccc018403590f639ec4d180348197000c00481130192156c2c6848b0dfe1c445998d9d001e075406540cd80062f1ca0a8009022a000c17d808b003624440c080cd0cc202e63508573017104560018115074e114a066c4ad01990606001800905f6022c044801b10fa21fc5998d9d0062003c0ea84af059a044445d855b019a2a445ce8c29169255045c18bdf019205940d681130b1a289424586c50ee61d9c1188e7b0e22032a0b2c2e50005032e064855b1176000c089858d0196289424784cd0d8a04a43b980ed0ece165411884ff09660f5413c81ce8227279c4f78cab134612cc01ac375046200d2088c00303aa198431986c502aa3322066c0891176156c066878916f22c545c983050665033638180cc81170e6c32a8942806b081c0ba401b8006244440c87db21bd0026001816500122a8c6e4400982ca000c00d80bb08da0ffc7048907125e002433f8063031e0bfc1b8808b01760594001801b120e3824236892f001219fc0c780350326492c1ff806305fe33944478a89048e135c0c0888902263f1423a860b0222173435f8de28303221439d92a6822702ec447888906761d22004c1650006006c05d89070012044c1b88db70176000c00d8113072a33947048d1f057e086c225900308da223c4838bc70a2e240434281110ba251f42cd8de324290596001801b017611b4672888f1c12241c49783a10226059433f8069104e19f20b2c003003602ec704890719ca0e842118425001e106c1ff8ac10326221484294651dda339c41989008227000c6728e0908961b6a05dc01b0176044c0018aa30e7e3202089c01b0226138a0a7c92f001e3e0446a85390c6e488209ac88b0006241c75740bb8006006c21080ba8227108400140bb9896022400d80031a922f1c76d408f8746075c06e814480471274147401ba3f23f5c00d808f2895006e7eb80bb0226008ca25801b0512419a00dc88b00061f8438a801b02ca23dc09a88fd0cda236c81082f527e249cc6e680e703ed04d6001888b0fc2065447b405188e21b5436b852300a21c9200dc88b0006006c0c188fc804704d4a258023000602ec0a78c2117122fdc34685eb0ab6060461c818d073a45646618c3305123ecc5b6418d8bd6138a0c0c023029e308405d8bf70bd62e24a25888b00061f847d988af16da066c044414f9fae512c0a781130f1e1ddc1448be0829f512c44580030fc2066c089c0890176008c14c40bb9fae512c05d800313c6419a05dc0892896044c09a800320ce14cc05d88af0fee451c2e9877a826b04d45a7944b0006053c0c6820f16da0e4c0118c211d2e06045fb4135829e512c0018135031a492c3e694bf043e089c0de80e711fa020431985351d9d06f60a78003026a0634925841528961f34113821f017e0e5410783110046196401f88bb037a07ac346820311de1e4452a8b5f13d63f82101c8070f222daa0f5cb4717de304c5b241bd80060ffc3f087151e3a3ae4560850b0cfd063601181350cb207aca25814f037a000c022818d20cd07de3db883d25e614f404b82d0837b008c09a8659037a07ae05888ae837b000ca25888b029e1f840cdc16520cd)) (q (ReplayFast.packedGroup 6 0x4c6a00ec915103a216c42e854d02b9004e00e8107003a004c00a95c7115e174c8008bdf0a66178c2fb8c0116921aac1d6401da0020074a258013002a208435a816b115e174c62b90fb1ede013406a8b3302e64a34571401da8960054009817d0f12400400f892f007e2084003807512121ad40028763009205ac753894b148e22bc2e98bab0012267c4d68ce3017e1cb42d485ab129a399c2b082f710ba28ec87d8bd88027511ca0b80212002004c615810717be22bc2e985e30bee30045a485e90195004ea258003200200dc010817d0026246400e405389ca216a00ec0150ada3b6c45785d31ede03fc1d684bb11f620940d44013802a15b4862865d00a60db47ad807300261c6c00e805d19ee04845184013802a001445785d3013a1a842408012813b002462992cd060a045c08883e11936290c1a28a4714820274709811b99fe002401f8d8918f6350c0d285b30db104469af8bc080e715b432e836d1eb601cc6b185fb10fa0b2a029c6cd002a15b4862803f2622014c40c805d02221a2435386a32a5a34cc00741118e362a3a02ec5fb031d014e004803f000a23244578a41149a33fc49a878917562f045f189ad1136374c8fb8d43102204940a340138ae2004a027c00300122f4c550803f177a0c1c1e881771ba63ebc6a18151280e02e422482c90a52264c174804f00a6017432982a080e7358c64184690e3a42444a740138cba15b4009863302c2556200ec8190236125400e83bb00fa004a01bc021200200dc6158107003600542b6865d122a04440394037a0020084862817d289600dc00a856d007e059c45785d31ede0eb407f868911f612e42988243166633449658175110a058c8a6951882cf3b6c01bd44b02fa005432e856d003624540c1803702231a8424085fb031e15c406583ad0de62c2c2a782da806f002432e8915007e22bc96681951a6a351c520402d8f8204440024021a18a40040108c2f02ce2f2c0168c1b006e4c2a016c009179630ac00a80730ad617ec0c78bdf005a22bc69585f706e62d2432a8b9c80e701cc6004167a00200846158107002a01cc60091650bf615c45ef88af0bee2d240c283ad094606e40f740739b4e2f7a010d4152002431400a817d115e1e240bc802118ae15ac00485d317ba2f047b7863f0caa20bca888b928043512c00486cd02f222bc2e9878902fa400412990c5002a15fc0b3856b031e2f040028be307c2326c0108a47142e267c039416782f21e24457817d2002431401f8bd914fe2f042b0869907c254b400287291eda1ac462940218012326c5208cff07c2291c4cf8021149a24d44e38a491442059c4c9816f09a6234440882e915b505e63c488af02fa4004862803f002a05e462b944b0ad6174c17d8bdd031a3dbc3c983a7075a03fc4028539097211a41f686c682f322bc3c4944b0ba600540c1819f090205e452082e5129505e600480150ad6006c5c983052a1e00246558cff219a05e20cfc195148233fc0cdc57d17b10656004891511920f3c59c92cc831f15c440c901907ee11a46d680312112172a0c6c7c110aa00120bcc00902f2006c0c188c70c9229fc4a58b930a0a0f8c6ff85930a3a0b920c1c7c1000a206488d417d800636f2039c29f04220f747338877017e01cc39b416f801227e427f84490c9606fc0b785f90ac21a6430d4167807e189441d8f6082bb0bcc00740b98012547a00ad44b017205741b882650112059c5c18bdf071200543be8c2682cf02e40ae826501120dc48608389002a4c6a0b2c82112160beca7688630a5e24020aec0b90531053e2128166826b00243278329064e27b48b441119032067a077ce4d083a03bc02340bb82b633dc0f040b9a6363cc405c8111017617bc09a8127035d04d619f80ba824f20641fb8469037504566ac803c8223000c004803f0172431405d85d30bde0cfc5f38bdf247a0014381878b16ba195407f8b9308860c142b380ca8177431405d88ae81971a842b985ca817702ac044801b071102e625690c524164974046c789167d00b60018009179630b40028c9a80370e6c00ac41f04d1004617d8de080130044001c03f00120054001400b89d22e52004c00b2001000e0c6800300360ffc447808d0016002406582c5005a1e1405d88ed19ca04541e58cc918ae321c7b480b902222d9c5b28b6b16b22d8459a87030d161f8a088c00b011a006c447800900060b1401680bb022a0ffc1e588ed190e33946648f691f3e02e43c28fbb061636d42118ad5084a053c3c586ff18021a7c5a440b981722d5a05dc0030012006c38380ba819b1de46e68fe28177000c046801b1902002401682c5111e032c00580bb16ce2d945b88b6b16ae2d7c5ac868d0e06156c3ad40bb81720dfc3c58134805b000c1628911005902e63c58b9c8037002c05d801b0006244444587eb022202e439f81e3024e060c066412782ca2d9205ccc810176006c001888b0fd6002c05c81270796322c20085150e863fd43a340b98172002c7f9401b8176000c65f801a826b3564617401b817602340058003003604d46da842315aa208421286c30a72080209ac00b1f32006c62b80b88037002c00d81350bd64b445f84135817604540058f99017302340ca401b9836002c00d408d801202e41888003072a04d40018911053644540468ac10a3219fa09ac00307fe) (ReplayFast.packedGroup 6 0x964fd896307b20c1c07c85f901520b4c38682da803b013c00e912b249e0c34a3c8d5900aa4d045298faf0efa009200ed12b249e0c3400e805300c251e46ac8055095a294c9b8877d025e52ac6e9412f8efa1dfc17382b080c34c4402780530042224484380bf01ae3a9c19882a51336268c67f89af040218443078d77041e2edc53b8ba900c22e3a06bc56b1436287200ed12b249e0c3402989150042035ca3c8d5900aa174c2568a5303ba1bdc344801d03c252ac2f78cb681af245401088910bf6421c6d480bf001e0bcca3c89ad0f8214aa024c055137e0c1c5e18a8300922d02065c2432a2502ee14088ae809f02ec029804f00421ccc1e488910d0215b432e860100e216a477580bd01be087205dc053009e008438980bb0ae61a8406b88af0ba612b4065865d161618ca06bc57312f61e8205dc5730bfe295c22180ca8123245423987d929ea28dc6f88eea809f493c89580d70792035c0f680d7009e067c2c78176809f15cc02986a1009e024406b8d730efa22bc5e08be3095a0f843848869269a2e4c52983050521013e0298021009e02ec06b83c881771f640d080bb0e2a1a842b9863305a2198c277812f21f22072048c02100a6013c0d680910356027a0d6c7d903420b920d5c04f01ae014c0d584ad1ab1024604886630ff618520d5c6a1272e1534172404fa49e035c027833f1ab1013e06b804f16f6163c5bc404f9082014c06b82fd009e4c442b986a10b621b340d581ad00aa294c45787ab095a21a416041ab9082014c06b82fd009e4c442b986a1004206ac0d6832303db2f842c78bf2835b4f5c5fe41ab8b621b3415081ad00aa294c45784ad03da0afc16082ba809f06ac027825305110b0602a8a53134e0c1c15f8b9f04660b1416088b286470b9c3bf8b5716be21a48528b34857f015452989bf05ce1ae45c880b9057d0bf689582fd06190c7602281a504de081c72f42fd8042014c17e89150d42035c45785d3095a4f5c91e81dd00aa1bdc52986630aa60be43fd84d110b90bf606b802100a615cc350801d095e22ba150c7d90e2a532402040d780a6008415080d7013d0a8632e856d02b6035c399415b912201c44c480bd9122261204fc8af0f024d042f1897481230bec48a898b0ff6076c3ce82e4803b1f6400e4053807e02f40ad8b811792461c0ad8bdd05420084048809f017a06fc29982fd00a63b6a17ec0bd02b62f246128a8d02fa2e04048874f00421c9c5d98edb00aa0aa44df8a53133e22bc0e78acd0ba63dbc3448ff917350a863ca8b6482b70a6405e8fb902ae008404886811122027c05e81bf0e263b6c6ce87b50aa2056c6c988050f261f04422951682b718fc34681bf0d4a014e29988910d021c4c6ce805309ea05565178c68813f0a6476d856d00420244448815511d6056c04f41558532024476d80210d021c4c44892df0cd215b46ce8b3311f6003c0aa863282af115c0bb40bd853202f447580210122055c457415b8e26207c634415798ae3dbc965856b027204aa05ec2990042024438988910d024b7c45785330ba6315c7b78613074e075c06f8443027d0246048829880a722443ec804112da127c029409181224d5c45785f321723e6a048cedb22560c349278021012206fc18e82fd013e0c8c9ab849f093a014c2b580bd0f821fec0ad868d0f5e294c15040bd893e127419088911312536c17b806902ae01dc05e4053864215ac44887150fb2014c96f8989103a055c6ab893c864704ac05e431d804222bc18bc56b0ba63dbc63f89e908ea04aa048c091061b060c17fc77d02ed024676d802105fe127c24e80910095056e0ad866909bd024644885fd0426024492742138ff64b7c4c48b98812317f41d3889101be075c55c80910c7619a43e081470426290217fc021009604ae2b588910bfa04ac659950a85fb22bc9ab85f317d22f8417ac2e7172504ee484813a85b3213437a40d78bf615ac32e86a101ae0b62177ce6703ba06141f58069013246d44b442ed9c9e35c2173c055134e0ecc3ab84b2806b33dc6eb4009801200d2028c00900a1047e004811e85c300246a940fd801203f2148c00905210466004811885bb00242b34003800600242f342db80120bb213fc00904fd0b56001868285a7002445a425d80060972167c003183102be00180ae8597000c1da42c980120dea0acc00902b10b160048dca858300246ff42bf801224ea15ec00322790ad60048d6c8567000c56f42a580123ffa150c0090f610a7e00195b0853700242b1429580125382149c00322750a260019294850f000c8cd4283800648ea13cc009235509ce004881684d3000c72142678012289a12bc0090da1092e004836280570024015424780064362119c0091a85086e0048d2284230024267420f801221ea104c0091289080e0048f7a8403002434741f7801231ea0f7c0030ffd07ae0018aa083c7000c61d41e1801223e20e7c00911e506fe0018918837b000c5d241af80062f4a0d5c003171506a6001891c834b000c5a8419f80062fe20cac003187d060e0018c3482fb000c61141798006310a0bbc00317cd05ce0018c0882df000c343416780120efa0b0c00308150576001840e82a3000c40041478012231a092c0091191041e00488cc813b000c5b7407380062ef2024c927024a47da01bc915167206141f540218026)))) (q (q (ReplayFast.packedGroup 6 0x20dc668957701aa4c22066c9811ffa0a6204cc0991db502d631f8bee8133012c04c801d0012007c7f280b4813302640ab817c81330074004801f013202d660e8bcd1d964c2a04cc01d0012007c04c80a9a30e0a3204cc02104a6026408b8009003a007c00388410afe22442b585fd0256127c24e821302da018c06f88df157218ec0c480a90e12034405a8321019902d698880b5052a0a9415a89a7137e51e43be941b17822e4c4ac8fa70c72265c15382e881a30c0c76280cd96064e22054d37b26162f3a04cc021115e0c5c640401d8012007404c82ff1a92060a04cc01d0012352402980d7003a02a404c8009003e001c4978075067e03b406680f901a103b617d83a704162a1a06bc053003a008405480990012007c003892f01ae03b403a8ea701f22edc6018b9f1696015487640f99d4e03e42b0916281f34b3450589a713e61df45ec8b9303862cfa076cc310efa2f8a06bccad00e2053a021c0c100860702066cbf5169a17c406640d18c862eda066cbb917ea2cb46a640c197e63a5c60e40439d2e010a054c1f900110266210800880a73f94060401d801207e476d4009807e002400e83c88093006c48a81dd073a107420f87131eb6003c3b38cb90a9a092425b885b27861fec0689206803b0024010801d00a6012404c80a9075238c4030c04700c102a604c804900420074340889100121c4c029853325be19cc0ad8e3080c302a40e9806081531a043898f5b1122180487981d90ff62a6c0348eef056e28340b586ed01790266010801d0012014c0248733009f28d444887130c0201c44b68eeb0fd24f0c4be80d503a6410a024c02100a600740048049009e002439940919d6e15bc24b8bae809f075448a868111221c4c300804f00c214cc59c88df25bd01860428891008e0184789881a80c318044488713153601840db809880f739745d5404f8036013a039c6990a61013e4488713146a31e4444844d1fa10126010801d0012014c02787331eb61c4c3b280490a721832024c601226a153445340098042014c00e8009009201cc12886ad010a062c38985ff03a6040c16681bb0b9e21fc7e0806b008e07d409e8a391c96064c16c86f680e700840c587131eb6003c3d0953d2ab23b545999553008e0ea403984ad0b3101ce87d85ff088605042e580d10ff61b9a030c8910e263bac0d5879680130084029804f003a01240308073001205e45c68bfb17d217bc5a98def08322efa039c0d701510026010804900122de42da8b7a801300840c582e50042018435681d50332012448a8713012203340f5807302ee067c0f1807b0ff605b406b81a5083e06f400480c98f2a0272004c0c90bde156c18384410d9a0024089870f0e22162c2c6863b099a0034094876701da08c42dc84b312f226ac0e4812c81af1fb4356808503161c4c53485ff226a0b340dd84a1109621fc7678dc10ece11a4789407b8042018448a804903aa03340bb819f0bde156c03983070122078c0f5874f01520694064807b134e294c3ca809d0036437c17d81bd100a50241ac80090226078407682310e1e1c442c58611063a08e44cd827d135e059a03dc0c91a0626742c6807b1cbd033635687131ab2174c9eb84af0ae21bdc18383d910fe335431d8207056902a635681d5010a24540c585ff059a06ec37b887f1f823b3c066406183161c4caa5404983161c4caa585fb0ad61ab423540259eea078200ec04f00a60084012801d061a44ac1e4924f047622bc966809f0f8a0f843be8bd90d320184024815a80c3224431d866f0ce61e7c96f871529550126448816b13121f04a96402f8b1e067a00ed24f225600740608fe5003b014c00e8be1005e25cc5a5402f804201249b888ae803b009400e804f00a60bfc0178251004222442fd8061045a1df453f8b9307c22cc434b863b0eae2c9a030c5fb1122035c337867325be0794592402f80420bc40248d730ab622bc2f78a7f178200bc5c940498bfe22442b5815b025619bc339849d042500de3bf8b34804b493c00e8419004a0f24012801d00a6008401b92cd1ab100de48a8601082a00dc0ee804705de105c3f782f907b6003a012c01d08320074029802504a2105c58e402580a6245401080250bf624546d482e4803b493c186912b28f2012400e804f00a600843938d5900aa174c529806101524d043be819a8153021c35684c9021a11fa030c055137e02a454a8bcd173e0aa44cf8acc8093493c895801d00a6013c010947900920c341838d5907b212b419f9371025e1df491e8bd70e120b4a024c30d010e35642e9804926821df41738ecf172501261ec830703aa245435686f70c760a9405f8060803b007418640259cce0be433987fb12da21947a786e1097e16ba00ed12b249e007431d804f00a600840129479060e35647458a6526820cfc52082070efa22443398bd91536158437f8208804b007431d804f00a61b3401085b101f24c4494b8a471482292c4cf8cff1a5222bca3c830714ca0a9410381a1035612b49b88049025e204c3be87ab0d3a00920d5c8910ce62a6a0d0c307135e33fc37f871504121eac30b8d7681f318ec0109479060e35641ec82a50ba602fc03084ad26e24034054c77d05e9018648a88910ad619cc73385ab0ff60be44328f4f0dc235d4509402580aa294c35c80250b0d012608b85f10091) (q (ReplayFast.packedGroup 6 0x7c7eb878f106e2e4c5d5831f00aa0eac02289a71afa0c0200fc0130156006c004801f005501e62b580130156008400d804101521c9c01f874f001201e40398fd704a602243c78b9314fe0c1434b82a9125607a44cf81c7137a2b32044c04101520f8400980ab00421c9c01f801b0e9e002454e8ba305520c141878697133e384c0f8825509f20d6c45789bd023a046a039c0130156008400d800900e63f5a03cc041002602ac45785d301121e3c5c98079175502260048ba300f22eea020c0890082004c0d14089802602ac01088910036010438980091fae284470f8c7d0a7649644578edb2952022496640ad81520024056930a8083006c02080b10f1e0a145f440b18082006c00482851881010600980ab0042006c00480411fae1e3c70f8c7d100a36947b08bb11755010600980ab003600247eb865500823562054c0090026120a04fc56b013e1aac3aa409f802600240d482ec8003000418790a5133e384c0618acd09f222bc08d89bc8113399c03bc16b017901ce299889101520a7c0aa4013802601dc6a4801a803f00245f288af0bc617dc7eb8c07169e0056534817a8027007c04c80d1013e004c00a873280270024899800923f2005402480b100e60f2400d801300ee00fc00488910a6602ec044863b1cce257c3e0939f0f1e40e2044c533017622443008713011102ee44881c5017a399c3f2895e80e700fc3c78bd900e62eaa058c01b002601dc1e485330cba284405e4049801201244574089817a16940f9823f04324d4424f81ee802b002403b801b0176022400a83890162036c2f64015803601dc2dd801509023b3a05dc0ed017603b406f80d523ea006c009871300ee03143c78b3f01b22f5c2fd88910ad615c403c92bd175503b606f913101be03548fa8009003601dc00980ed1fae17fc01f869301de03cc172937281f317fc34982cd037621fc7e040f3876614c44028689150903be5c985b5172903b603b85ff0036004c00484810ad629b40798fd705d60e9c1218ee681bf002406f8b4f12e62f9206fc00901aa31047eb80770bfe00245d18b8900361a4c06f80ad115d037e2ff856b00f203cc20b8bba81b716ec2de40d58036004c2dd809e80ef0024037807701aa052a06bcf05028e19145f7407781aa022476d801b01aa02240098077001222bc026c5d3190215ac02688371fad03562108077813201dc068c08900360e24004914e80ef01dc76d40a98ae6224468c84ef145d01de03b809f80123f5a03bc009003601dc1b880890c4e512a03bc0770133002489940778096006c00985bb0e2600248fc88af0ba6320407f88910ad612e403b878f172601e47b892ca80f30c1402a821a80ef0b1c610406f832a1e3c0bb40518ae61a844344049980e178c5f24041969e17dc5f2402b89fa308200fc177001200763c781948037419c004c00900360974044801d06e200fc055819d02023edc136801f110a220418c82451eda08bc32a932116ea327ca9c88051fb649643e08fe30009006e00e80090112006c22893b30012022400e802b003624541b8804903ba005420e8601030a011c0a2814301be3d6c00780690a9a0be485686fd20124122015c00904ca0074004808900360e245c0806f00120074044801b071200fc475841516e90076004801d003e02ac00e80090842022200ed12b003a00241c58389015601045a5800907160e24055802b0083245417d800901122ce40ee817f1d9d00768958009071601dc98d872700120e2400e82650112010404f924f071202643a69357061a315c01f81350c9e014454a8c0317c2480461880790422131c71585c30f3609e2028c0a914a60142054c64f1a0634ac41f832d165e458a04fd31b0fb21c54004808904ca0e2417d897f083e2072020c4150082493c04cc03f061a4d5ca3c805514a6014490081ce80a31df45ec949517c5010620a889105f61c543ec804112da1d144c4849f01aa088c0b592df083a0a5c317881d0bba014200ed12b0012007422e808901de0e2c03bc02b1695007600e912a80e308f42bd401d801200741c58b4b00120e2c01540518fb2207442f402b8efa2cfa00ed12b001202241328415003a01c408b8099071201dc9ab830d190200241328441007e21040158c371a822eda015c63f28ee0154529877d17d21ae4401805514a6283c829802b00a101de34a8ceb05f6041447d85d11d9e14ec25a852d01b6217c3fd828f00ed0266161801500e200241c58b4b1ede49f2038c00904ca38f4044401d84ca10740444009807e007404c80a9013e1ccc00483c880c3298c480404f904232e4484911909821f4c74f4009801201d40b08909000e0084027807107520182038c53300e103360888c5300f601544d38258813f0c3405483c901521ccc04c800900ea033404c802101520024484801d003e001c0b08ea7115e22440888c5300f64d0404f805500e2269c4418557110e05ac12c877d1312086411887530eae2f8c3e0820504ee03f2066c099055e0022038c0711122056c14e8e668153002404c89090d5633141868009013224243558cc5013203340548250819b002404c89091a3a00749888007125e0a8c75380a9115e48f49b8870905a635ca054c13b0011026676d804b01320074004801f019a02a40108009104232e422190fb112215ac2fe804d010a) (ReplayFast.packedGroup 6 0x315c9668e13132a03841d28131003e4724931830305ee314c1ac823110a500d60008007112a0044002801b0ad62acc67490011d6639c44578a410ba633fc01c8571006902b667483d31d6502ae000856d18ae4b3432e932e806b174c64b8f6f0be60eb45f486890401004601a801106bd012e8ed882a8023000401a801b07420bec14c804b0022478c10580448097000417d801b0742012c00083fb115e174c64084ad122a07742a794bb0df902968ef8789275101ee2b985d3190212b435083ac8097227c9fa804503aa4a3c58c4035a00201ec00082fb00360e8402588950132011401a8f7d068622bc1ae8f6e81330004299803b074233cc77885fd08a6038428a83ad045243fcaaa86c68097012c03dc8af0002315c29b92cc80bb000443c88468097000444a88af20020bec0098045006a3dbc1a1865d210d00d6000801b007634f448a804a800f512c00383c9000e029401a9001000221043cc801b1eda00f4299805d148222bc2e98111259a01ec32090ea80bb006c3a78cff195615f404c8bae800f4004003801b103211a46758299026e063a003c01b014a4004000856b112a001c40c871b00ba36742ed846921f606fca768fc500fe098412d834e814b512c00d80a501560cfc08a9000813302645cb40ab8036027c80040a58036029480080a9800233dc40c871b1666367423490fb06a6003c6758f8d13a9029600d80a52001029e32280b4814b206438d82fb1b3a446c13195a0806b512c01a900081371a243cb406780020394124809b01a64a6201ac035003624bc7b68436806b400401a801b00ce0cfc08a40a390321492033c001103222542b6809f00ce1f7467b87df01c619a47b4817114ea16b4755957300320ce2033c001112a1c6c03387b9092a39947e2921501c60a2c03f409f8002206438d803b097900d600d80352001026618582c5049609ca01ac0010ae6206438d8b3308d2406487d88fb1b5a3f14844815f20ae0b44057803480cf15b438d80670cca0292044c0010e260f9203cc2b30c8a230202fc05f1e0a2f2203bc00115f6028a039cb53168e37645a1401b8036419a015c00101c21244113908f1e0a33ec3e083cf12da073200dc02b0e66006c98d8077055e00ac02486ab24ce01cc4574077809600ae00080492636224c00d802b12120abc029822514460e943648cef0e92052423c9267079221ac166402b80924c6c76d80011126006c49782d5005603043be8c81273501ce00088930ba612b42b58a13132a1fec4e4405180020e6418888930b0a09ec070821f057a435c0b585ad093a4f0a020d141000100ae000839900b1006e1869067249e210400d804d263600fc0158041176e2f345cf83d3061601445f9864508b20b4c99a8a41135e04643d1820280a300045f088af0bee2d2c51191ae80830134015801b263600fc020805128f20f4c0398089148226f422c8e711a6e2a0c5ca8bf52552444c325830b14a609fc4504073800201441e98841007e1e646bd877f16ae2d7c1858459029a2902028c00117522e445e1830b0ab61dfc4508b5b1af62f3a020c001009a00ac98d8893008251e402888af0112174c5208e711a6e1f0431d896d113a2aa2028c0011af6014a020c04d045900ae000931b005601445f989b91ab2300c2f88041119e2d2a028c001140e014a015c01b009a4c6c01f807900e608b401588af0efe01049ac8b5f0c8a4cd2020c001044a3cd465a84ac8057000498d8073175a06041128f35196a01046ac401ba49e00ac00d81ec8057006c1e4804d00a201dc00d803f0b6201e43be8089137a22bc0158a5327ae48f4a558b9317822f5c99a830b0b0100ae0fb8e15046649a440a8ed90055022667f8cab03ee3854934875727a609645d040798c5a0002028c01b079201dc00d805104a101de00d80770265006e000856d00f21974997801b0e6501e6000931b00ee30dc61285f50efe2d4c5118b7080ef000402680770efa2f045d58bdd0c5a0f4ca55844480ef00fc5db8bcd183a0f4c36782571de901ce000931b140e3f92031c00100ca018c0ed83fd0ba9008e2b6865d00e6000432e856d1126076c1fe80e3032e16b418a802280e7000444987fb145225b444287190bc22aa42d6873d155d01560008395211e224c2bc808f0ff613dc3a1849b0a850136833804980024c6c3858052803717ec350801b0cba029a020c5f1167500ae05c824e80431f04002881d10c1006e00085fb0ad622542d8865d0036157a00fc0010442085c733827080371a8426492230c65004e00080e11de219a4332841280130c94000c099001201bc00980ab003e0f2400f80a9002602ac010801b001200ac000878f1fae2fa45eb883701b22cfc98580f900990006015801f008202a400980ab00421c9c01f801b0e9e1e3c5eb8b9314fe0c14000402b815a007e02080a907c2006c00980ab00421c4c0048891003e00ac7eb878f0a6604e45c98749060a081c6ca863b0569007e00f801301560084448801b00821c4c00488af1fae4b3462b80cd142208c403b8a092a722a4c733402b803e004c0558048803f004c05580211122006c2b5801f00e600ac02a807923e9015600f807300f215ac00980ab0042224400d8009188200ae04f8c6910ce127451789d71b29007e03c856b0036004c0558021008202a401f800923f2))) (q (q (ReplayFast.packedGroup 6 0x1acc1238168802702bc04c801280330004010800706e20074013802f0b7e10cc00c80411126022484780470cae229c1b381d30396481c3fd806901a6126c7f14041800e00741b88021004e00bc800401980020084003801d06e2009c01785bf08660c4400c8089008e02b43fd855d01ba051454f8602803300040138c57000e00741b88021005e03348b0847b0b7e0c44020889501c209ec2c28abb05060af400c8249078a128c9c8404181920e3c11a402f80020c4412291d30cae38340da8cf508661f42013c001003a008400380270b7e0b7c07286571dbe092467581051a5e019a013c00123a600bc32b87c6803b00041888021000e0dc400e8915190a009c020808b1126018c3fd887910b5009e767882309761aa471b8ceb00950076010805d00ee3fcc000802100ba01dc62b80070082022c449871300aa007402480b1014e009c346841f22f63d6c52a8267197236145f584a90bad022e010805d200201de00083111c6a0bec43c8c8300ee115411b404180020c44010800706e23e84020868109ed01060108041200101760108ecf010e1e84010900105f6022a024c09d07260692020c00100760172010c001000e0dc402480df18be466407780f50042026c05088931af608946778d8118ca0f9454d948d196a0d240208cd50f8211e40c383cf05260c0c05a84df004e1a644508c028143001c07b8e98813700048cc8c5f14464c6a010c001000e03d48cc8c5f06e202842ff8021112608946778d8107ca32d41a48a9b0f820f3c14981d9013602d2010c0070142317c8cc80f500423a64005d3fb06fa002a010c0010bfe225409888b7144603847788cf31f8a0d7423a85c905ee2ab434486ad0dc61b8401080c48143028407940f5835e0df40de40a18002001c07880a12332317c1b888931af60894677842d18ca0f9465a8a9b069233ac2449305030e0a4c26f8241075d03ce003847706fa117a078c001000e466462f8a2307f103be1848bd481bf037c02940e9a2c2176407480ed871e2d7a06fc049000e037c068877d034d037e00383712636036e667800081b32d241c88bca81ab248c5ea40d196960e445e640cd835e0e3c04e40c996b62d948d18b5e80b70a1c02d409381260002062c3cf016901f6351807c81872d2c1c08b9e817700041fd93f5251e0b8c37440b5807e54b2041cb9507022d02037c0010bfe077444f806f037210fc1fd854f20e242ca037c00108fa227a030cb6506fe2e6a02fcb9b07022d1a00ecb6507262d1a00dc70b263500560418000800f001c0bb801d000e01bc0b98015125e158400d805f0e2600fc41083c7046202d413489ab13ee0184165408580020f1c44980af010a367c216821f03fe1fec3f689d2816b000405a817680df001c0bb801d0036001c00a805f02ee0324000882121f63f1444986b51ded0056003801500dd00be0008397048a474c32a84dd008a09ac0854015800e05e400d805f02ee005401780bb037a02f400080070036030c0b985e31d4a03c40d28a230191030e0008681112615ac0c58c8908c213d45898fc481833fc477b40bb8002001c0bb801b016b02cc064402f800e017c0bb8179005e000400d80150112224c340856d00d2038c33485ad093a02d4087831480bf001c167405d85f6022c02e4007800e006c02f80bb0002017c00380c10035017e00d805f000e1c4c41080c300c20a62061c01b000e017c41087130186018648480608187000402f892f000e224c00d88af02460b5462b405f80be001c00d80bd817a22ba03cc079028d02f6000842d0e26174c19f8ceb08c2184a056c001112606fc7c583e680bf017c003801b1fae0d54000405f800202f405680071126006c044868100d2038c062805f148233fc457812314463fcc2be916523920b54061405f8002224c02f81251cce0f3c18a816b1cea16b464a8604818b000400d80070d02022403488930f823bac4b6821f1f8a05ac77b88af018700042e9899518ad02f60008007003602f4060c8af1fae288c09140bd800215b400d800711260224340806901c619a407a40b5851e137a056c0b5015a001c00d80bb80021c4c44988af1fae174c256833f01fe089403540b980021c4c1c18082816b00040568007003613847eb40ad800e006c0578047016a02b43fd40b58002006c00380b9085a02ec49c8087016a0f2205dc2990173006c0038681011201a40578047015b02b44574085815e1c4c48583c70842021205ac001015e1c4c675846113a102c6000842d01ce39d202ac0af008e1c4c02a8ecf1b3a180a057c0010e263b5c04182250e0a26d43fd4085849a02143da8a79157d02b600085d3011e048a011c0010d020fec044806901c60c540b584e10e26224c01186690b5a141c2d4849d07463f14147860920ae36742e089d0802b022423981fd0419001ea259001000e006c35a80ad115e0a64256833f19d60052056c0010036001c35a8821112a14cc45785d3007243ec3e98f6b259a496463940359a920592008c00100760d82003d44b000e001400d803f002200d405789bf14a622bc8008ce91d6602b4256923d067e32047988e71022e195403d86cd0bde29045f48b93135e111c22482e103ee077c58f40af800a34ac0568124806b00040088007000a006c01f8895006a40046748eb30a6639c44578a470ba6) (ReplayFast.packedGroup 6 0x44511800706e208946778893001a000c49780db1b0203d454d8c650f8226d424483cf002a19140838a4713d6002c8324015801a49340034011a0020044003800d07f10046a2580032636031c000400d8022001c0068021002a1e3c00e4015802200340018015010a014a00ad00100230004003800d0022008c00a80188023000400d80030022008c0038371044a33bc00082251126419c0358cd510ce1094a9e4023a896006e0008003006a006a008c001001a001c00887231446006638580188023000c98d8011289500362108003800600347eb401781da2f0a007c0b320cd0036000800d000e0dc401f800f01de03d4011802b002e224c11285470e263b5c758806b110e1f049398cb91412201412181f7273e294c31d8d2b02b201e403e86308057003400780f08047001c006800f00062bf42468c6c80432d741bf8b92803b2e8c1bf8b6c801b000c0068fd6802b1c4c00a40199ece030a006c0010006001c006800f002e224c38987231dae3ac41128cd5017211d48158cb8802f000ca25400f8002003400180b32895003683380038002001c1b880210032000c62f919901de03d400780170112151c76b8eb1044a3f143e087fb08ea32d41a481d919720f3c14980b50d12003200bc007000600641fc40138d1220141d6846919d5003e00080070032000c07a80ef18be00840df800f077a03c41fc82011dae294c3e08d2b02b1003e000800718be03d48cc837101e2003c2a38ed71d62089484788871f8a1f0423a8cb5069200bc2e883cf0d1202d2007c00706e2004c4028819000a003a009c00121f611a47e280d300260a0c78a9253069221f479e40138026218c42d82f701520542009c1530aa1000e00080190042001c1b8801300063e7c44b80170a6e077400e88930112423c01188231eb600ac2a787ed16023f8c4d4849b036e034c903402b8002077403487c701ba481a011c001211e270c51c401d8006400200bc001000600640038f9f008e411400e802106e2225c0098061002e180c04790011126022484787fb00d23f8c6ee849b01a607340a28a3d08c5005e00383712002008c0158a4119fe1012001c00100260064010800706e20bec0018915002e011441c886310ca3d6c05d803b0a32075430390b2802f000448a82fb0a6e227c1fd854f1e2a52ec7ad81b91351000e0008021015e001c1b8802705f6004c00c803f059e000c0fd927f00be01143048f7d04ea005c041864f00820b2472b87c10145010600381fb148e29046c28cff02121e2403983811725005e00080af0a66027c01c8005002e20143c980410cca32ba020c001112a015c03483410cd216a200bc0010a6600ec17d885f0a8a1b047b540038032004c01080af059e001c1b880410c06012c002941700062014007c03f014a4e7a001c003004202bc020800706e2006400986030096505c00785190a1a53ec0328027002e00040018021015e010400383710032004c301804b059e0014a0b800f0a32143417d8f1518ae009c01f8fc501a6012407591b5016e0c6c04080d7148e290464b8ce91b0a33fc2938b23172d0126000813f02821194929834910fa097c3b3400f80060bec010885f0a1e14440128dd7000e0dc4013801900260104301804b00ca02bc1678005007e003c0e88049002f1c741678005007e015406b801714820c6c67f81ce80ab0b3c07384870952015405282c880ab315c01f8a471482361467f8ce90f6601b419a8b228093000406980fb027d003e00786c3048643f48d8809706360b5c0e78d8d01ad000e0008021015e006400982cf000e0dc402086030096001462b80270092091c0a8841302de088405f80d302ea1c741218f6b087e048425481b903620b5c0018beb0dde505a024c2fb0092217a025c001014633dc06e81d7027e0fdc3ac4041800200640098021015e0b3c0038371004e0bec01d809f0082217c4028f5b000222dc02594170002001402e8499272218ec33280550591017600080e11f8a03ec9069057079e057c09280559b1a0242025c001000a0744070803f07f6104c0d881970c764e7ca0b4041800222dc0208049a51e1542020c0010a22143c9c840138002001c009802106e20104449908f018101060099000803b02741bf81bc80270004010800706e202bc17d8013003a24540228839019609d44318865006220647ad8247066e2a2a00ec001000e0064009801d004202bc93f8371004e33ac17d8045031a343c06580410c16020c025800f00aa15947ae804880ab33ac844822b149d012e01f84bb1b3a172437f88fb0f120b744a98baa8093182c7b78ceb094e159447d84b91b5a000c0d98ca4808300046758049110a3f146ce80408093000401d889519d60bec02b80490ec22222024c001004a225467590fb10be01fc28892510b590096411854b10bd00760de83810349004e01080af0032001c1b8806f0026505c000800706e2009c01780af05f600746758025110a3f1459980418972033a017c103088651047ad8f6a804b001c1b88027015e00941674027800208fc3ea4025800202bc17d818d003a001c1b880251eb6003c87d94ed1666034c43e84aa804b33ac01f8027097243ec2e888050d121adc3c9802517dd009e26c8000803b00040438823097636740a992931daa43ec6c88aa5110a217ca2080d320ae)) (q (ReplayFast.packedGroup 5 0x85413780311cce213c42886f2800f000c00b802d05f600cc01282e4800b001400180170016001c38980291fad002e002944a800f419c002c003000a01d400180050856001c00b800b001a317c76d80070006001421580170016003462f804b017a000c0058005002e012c003842b001a317c021400181660002028c9550001013e64980008097247c00040499c4a000201cc0390001011e6bd800080831cbc000403d887a000201dc995000100d62168000806700ec000402f82460002016c057000100ae79a8000805339ac000402785360002011d283000100868548000803b3c04000401b81c6000200cc3510001005e1898000802b0fcc0004013844a0002008c3970001003e4498000801700140018075001e315c00280030856001c005400f80020014001842b000e0c4c156800e800b00040018313000a00340038053002e00440098c5f085a00541e44017800200140018313001a014c38980891126001c05687fb0fda0374019928306e21d0414c812b1db50056000831311263bda009c00100221c4c1f2831301c21a0485486048023000438983130732228c6a587ed085225f2006c001074a3032004cb5f0efe2fca002d001059e003400894170002000c1898131000e4c6c0048f3107f21914457800100060c4c098803f0ba60cfc2f78127172600148028013273d0046a0b8009000e00441fc8c97012a3cc2008c001000e000c189809318ae0fe46ac400d801a00240008003062604c400383f9263622bc03d833e801b001c004800d001f3204005400d8002001c0018313012602ac005c3f9115d002600083a500060c4c98d824508663832003c00100060c4c1f4800703ce3f5c00080070746000c019831307d2224c1a683df01a6126c0f387ed1fc6014a003d44b20020b3c000800307d20e8c44f841b26961d3401f80a5192e4c6c00380090592505c2528a40801300fc01e80a3094a1f045208520800f000400183e908324d2c1d1889f08364c6c7ad8415004e325c0528c81005a051c5238a411496361474e9417000e00248f38bdf1d5a1eca004c7891726500c08f8bd8800f0004073831321f600bc0698950800700040038371001a000c2df91990012224c1128f350b2e0a1c0c8815d057201c400580011e6a165c0c890c305060894449805a801724340004009800e003400180d90f12069a001c00b1fae00240008007001a002c00783710006004462f801501d2458400b80cd125e00fc0298029009e208403c8cb9148e12a46c290dd055629aa00ac0590001003e0008007001a002c62f8011153e0142005c00d0016001c1e180010016003c008400b8002) (ReplayFast.packedGroup 4 0xa00040038f9f0012000c01788ae800f000c0048005005e0004012838480074004000c009000a000c003802f003a00049424007a896000c003801d00120014000802f2509001e00580071d663cc44f8800c8017001400384ad00061054457800d000a49fc1c088fe800f00240028003002e001c0228eb3001a0e4470888af192e002c966400d800a02345a44007800e0026029906700124c6c001801d000a10ac8cc801b04a1002698d8005000600240d281830eee1dfc0ca809d003a006c0d789f1033d0026833804d0052001400685bf115e002400293710be200da006c04d005200142569285001a00a477c86450ab64c6c00284ad008e0134007803f007a004437f8027115e294c06a80d11c2a465a006d31b002600a400780050006007c016880f006a003432f80210046434c020400d8026003c0028003002e005400c94bf0019005600180470026003c01080150fda2a6c027871702c6137a00fc005000600f401588830e2e52fc00f402d800a00a432c804d250900a6833931b0006006c029401f801e012400a87fb008e007a012c4150005007e0278dcd09bd006e007801300a2168c3fd801b0045003600b951900fa18ca005c5330bf615c401d8039003e08fc38f846919a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436973 : (runProg 6 (evenMask 217) (s2436973,get4 s2436973 0) p2436973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h52 h58 h60 h64 h95 h100 h123 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u95 Z1534 95)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2804,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z834 65),Z3737,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1522,Z4125,Z1522,Z1522⟩,Z2262⟩,⟨⟨(R u71 Z309 71),(R u121 Z2934 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),(R Z3916 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),Z2378⟩,⟨⟨Z506,(R (R Z3258 u123 123) u125 125),Z506,Z506⟩,⟨Z1213,Z3987,Z1213,Z1213⟩,(R u6 Z1923 6),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3491,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u60 Z1385 60),Z4055,(R u60 Z1385 60),(R u60 Z1385 60)⟩,Z2118,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2837,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3806,Z882,Z882⟩,⟨(R u95 Z1567 95),Z4143,(R u95 Z1567 95),(R u95 Z1567 95)⟩,Z2303⟩,⟨⟨(R u1 Z376 1),(R u57 Z3010 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3935,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1741 u100 100),Z2409⟩,⟨⟨Z534,Z3318,Z534,Z534⟩,⟨(R u121 Z1261 121),Z4003,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1965 7),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z697 7),Z3569,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4072,Z1412,Z1412⟩,Z2161,Z2707⟩⟩,⟨⟨⟨Z161,Z2859,Z161,Z161⟩,⟨Z929,Z3873,Z929,Z929⟩,⟨Z1587,Z4164,Z1587,Z1587⟩,Z2333⟩,⟨⟨Z425,(R u57 Z3123 57),Z425,Z425⟩,⟨(R u70 Z1103 70),Z3953,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u100 100),Z2429⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨Z1303,Z4021,Z1303,Z1303⟩,Z2011,Z2586⟩,⟨⟨Z755,Z3616,Z755,Z755⟩,⟨(R u95 Z1456 95),(R Z4090 u100 100),(R u95 Z1456 95),(R u95 Z1456 95)⟩,Z2205,Z2753⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2909,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z3898,Z982,Z982⟩,(R u95 Z1623 95),Z2358⟩,⟨⟨Z463,(R Z3205 u125 125),Z463,Z463⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2463⟩,⟨⟨Z622,Z3424,Z622,Z622⟩,⟨(R Z1348 u31 31),Z4038,(R Z1348 u31 31),(R Z1348 u31 31)⟩,(R u57 Z2076 57),Z2633⟩,⟨⟨Z787,Z3689,Z787,Z787⟩,⟨Z1494,(R Z4107 u100 100),Z1494,Z1494⟩,Z2230,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3756,Z847,Z847⟩,⟨Z1528,Z4130,Z1528,Z1528⟩,(R (R Z2274 u100 100) u124 124)⟩,⟨⟨(R u71 Z313 71),(R (R (R u121 Z2945 121) u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3921,Z1035,Z1035⟩,Z1693,Z2382⟩,⟨⟨Z513,Z3298,Z513,Z513⟩,⟨(R u57 Z1225 57),(R Z3991 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),Z3505,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u60 Z1390 60),Z4059,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R Z2138 u58 58),(R u60 (R u52 Z2661 52) 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3829,Z892,Z892⟩,⟨(R u95 Z1572 95),Z4148,(R u95 Z1572 95),(R u95 Z1572 95)⟩,Z2309⟩,⟨⟨Z391,(R u57 Z3014 57),Z391,Z391⟩,⟨(R u6 Z1073 6),Z3939,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2413⟩,⟨⟨Z551,Z3323,Z551,Z551⟩,⟨Z1272,Z4007,Z1272,Z1272⟩,(R u7 Z1978 7),(R u52 Z2542 52)⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1423 u124 124),Z4077,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z2166,Z2726⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2887,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3877,Z939,Z939⟩,(R (R Z1610 u31 31) u64 64),Z2337⟩,⟨⟨Z437,(R (R Z3180 u58 58) u64 64),Z437,Z437⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1805 52),Z2433⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨Z1316,Z4025,Z1316,Z1316⟩,Z2034,(R Z2591 u116 116)⟩,⟨⟨Z763,Z3632,Z763,Z763⟩,⟨(R u95 Z1466 95),Z4094,(R u95 Z1466 95),(R u95 Z1466 95)⟩,(R Z2217 u123 123),Z2759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2920 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z991,Z3904,Z991,Z991⟩,Z1639,Z2362⟩,⟨⟨Z472,(R Z3209 u125 125),Z472,Z472⟩,⟨Z1186,Z3975,Z1186,Z1186⟩,Z1889,Z2471⟩,⟨⟨(R Z630 u69 69),Z3434,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u95 Z1359 95),Z4042,(R u95 Z1359 95),(R u95 Z1359 95)⟩,(R u57 Z2083 57),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3708,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1508,(R Z4112 u100 100),Z1508,Z1508⟩,Z2234,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3760,Z863,Z863⟩,⟨Z1532,Z4134,Z1532,Z1532⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2980 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3925,Z1043,Z1043⟩,Z1707,Z2388⟩,⟨⟨Z522,Z3305,Z522,Z522⟩,⟨(R u121 Z1246 121),Z3995,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1946 70),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1394 60),Z4064,(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2145,(R u60 (R u52 Z2665 52) 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2846,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3837,Z898,Z898⟩,⟨(R u95 Z1578 95),Z4153,(R u95 Z1578 95),(R u95 Z1578 95)⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z403 65),(R u57 Z3106 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z3945,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2418⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨(R Z1292 u58 58),Z4013,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),Z2548⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z3591,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,⟨(R Z1427 u124 124),Z4081,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2170,Z2736⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2895,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z3881,Z950,Z950⟩,(R u95 Z1615 95),Z2342⟩,⟨⟨Z448,Z3195,Z448,Z448⟩,⟨(R u71 Z1139 71),Z3961,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2442⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1320,Z4030,Z1320,Z1320⟩,(R Z2059 u100 100),(R u52 Z2597 52)⟩,⟨⟨Z771,Z3642,Z771,Z771⟩,⟨Z1482,Z4098,Z1482,Z1482⟩,(R Z2222 u123 123),Z2767⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2924 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1001 u116 116),Z3908,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1653 1),Z2367⟩,⟨⟨Z484,(R (R Z3233 u31 31) u64 64),Z484,Z484⟩,⟨Z1196,Z3979,Z1196,Z1196⟩,(R Z1900 u69 69),Z2480⟩,⟨⟨(R u6 Z638 6),Z3443,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4047,Z1375,Z1375⟩,(R u121 Z2100 121),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u1 Z806 1),Z3716,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1512,Z4116,Z1512,Z1512⟩,(R u60 Z2239 60),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3787,Z875,Z875⟩,⟨(R u95 Z1563 95),Z4139,(R u95 Z1563 95),(R u95 Z1563 95)⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u60 (R u57 Z3000 57) 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3929,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2394⟩,⟨⟨Z528,(R Z3313 u124 124),Z528,Z528⟩,⟨(R u121 Z1255 121),Z3999,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1951 70),(R u121 Z2523 121)⟩,⟨⟨Z686,Z3550,Z686,Z686⟩,⟨Z1404,Z4068,Z1404,Z1404⟩,Z2155,Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2855,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3854,Z921,Z921⟩,⟨(R u95 Z1583 95),Z4158,(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3116 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3949,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2422⟩,⟨⟨Z569,Z3353,Z569,Z569⟩,⟨Z1296,Z4017,Z1296,Z1296⟩,(R u71 Z2002 71),Z2573⟩,⟨⟨(R u95 (R u71 Z732 71) 95),Z3602,(R u95 (R u71 Z732 71) 95),(R u95 (R u71 Z732 71) 95)⟩,⟨(R Z1451 u31 31),Z4085,(R Z1451 u31 31),(R Z1451 u31 31)⟩,Z2194,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2905,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z964 52),Z3885,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u95 Z1619 95),Z2348⟩,⟨⟨Z454,Z3199,Z454,Z454⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R Z2459 u64 64)⟩,⟨⟨Z613,Z3417,Z613,Z613⟩,⟨(R Z1344 u31 31),Z4034,(R Z1344 u31 31),(R Z1344 u31 31)⟩,(R u57 Z2067 57),(R u52 Z2604 52)⟩,⟨⟨Z778,Z3654,Z778,Z778⟩,⟨Z1488,(R Z4103 u100 100),Z1488,Z1488⟩,(R u60 Z2226 60),Z2780⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2928 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨Z496,(R Z3237 u31 31),Z496,Z496⟩,⟨Z1204,Z3983,Z1204,Z1204⟩,(R u6 Z1915 6),Z2485⟩,⟨⟨(R u6 Z647 6),Z3471,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1380,(R Z4051 u100 100),Z1380,Z1380⟩,(R u121 Z2107 121),(R u52 Z2653 52)⟩,⟨⟨(R u65 Z826 65),Z3725,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1517,Z4121,Z1517,Z1517⟩,Z2245,Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3739,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1523,Z4126,Z1523,Z1523⟩,(R (R Z2270 u100 100) u124 124)⟩,⟨⟨(R u71 Z310 71),(R u121 Z2942 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3917,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨Z507,Z3292,Z507,Z507⟩,⟨Z1216,Z3988,Z1216,Z1216⟩,(R u6 Z1924 6),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z4056,Z1386,Z1386⟩,Z2121,(R u60 (R u52 Z2658 52) 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2838,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3817,Z884,Z884⟩,⟨(R u95 Z1569 95),Z4145,(R u95 Z1569 95),(R u95 Z1569 95)⟩,Z2304⟩,⟨⟨(R u1 Z377 1),(R u57 Z3011 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z3936,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u100 100),Z2410⟩,⟨⟨Z539,Z3319,Z539,Z539⟩,⟨Z1263,Z4004,Z1263,Z1263⟩,(R u7 Z1967 7),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z701 7),Z3570,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1413,Z4073,Z1413,Z1413⟩,Z2162,Z2713⟩⟩,⟨⟨⟨Z162,(R u52 Z2871 52),Z162,Z162⟩,⟨Z931,Z3874,Z931,Z931⟩,⟨Z1599,Z4167,Z1599,Z1599⟩,Z2334⟩,⟨⟨Z431,(R u57 Z3124 57),Z431,Z431⟩,⟨Z1105,Z3954,Z1105,Z1105⟩,(R Z1797 u100 100),Z2430⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,Z2016,(R Z2588 u116 116)⟩,⟨⟨Z758,Z3618,Z758,Z758⟩,⟨(R u95 Z1457 95),Z4091,(R u95 Z1457 95),(R u95 Z1457 95)⟩,Z2209,Z2754⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2910 u116 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z3899,Z983,Z983⟩,Z1628,Z2359⟩,⟨⟨Z466,(R Z3206 u125 125),Z466,Z466⟩,⟨(R u95 (R u71 Z1156 71) 95),Z3970,(R u95 (R u71 Z1156 71) 95),(R u95 (R u71 Z1156 71) 95)⟩,Z1883,Z2464⟩,⟨⟨Z625,Z3425,Z625,Z625⟩,⟨(R u95 Z1349 95),Z4039,(R u95 Z1349 95),(R u95 Z1349 95)⟩,(R u57 Z2078 57),Z2639⟩,⟨⟨Z789,Z3690,Z789,Z789⟩,⟨Z1499,(R Z4108 u100 100),Z1499,Z1499⟩,(R u60 Z2231 60),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2815,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3757,Z854,Z854⟩,⟨Z1529,Z4131,Z1529,Z1529⟩,(R (R Z2275 u100 100) u124 124)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2977 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3922,Z1037,Z1037⟩,Z1695,Z2383⟩,⟨⟨Z516,Z3299,Z516,Z516⟩,⟨(R u57 Z1229 57),(R Z3992 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1940 70),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u60 Z1391 60),Z4061,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R Z2140 u58 58),(R u60 (R u52 Z2662 52) 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2843,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3830,Z894,Z894⟩,⟨(R u95 Z1573 95),Z4149,(R u95 Z1573 95),(R u95 Z1573 95)⟩,Z2311⟩,⟨⟨(R u65 Z396 65),(R u57 Z3015 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3942,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2414⟩,⟨⟨Z552,Z3325,Z552,Z552⟩,⟨Z1275,Z4008,Z1275,Z1275⟩,(R u71 Z1988 71),(R u52 Z2544 52)⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z3578,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,⟨(R Z1424 u124 124),(R Z4078 u100 100),(R Z1424 u124 124),(R Z1424 u124 124)⟩,Z2167,Z2729⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2888,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3878,Z942,Z942⟩,(R (R Z1612 u31 31) u64 64),Z2339⟩,⟨⟨Z440,(R (R Z3181 u58 58) u64 64),Z440,Z440⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1811 52),Z2434⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨Z1317,Z4026,Z1317,Z1317⟩,Z2040,Z2592⟩,⟨⟨Z766,Z3633,Z766,Z766⟩,⟨(R u95 Z1468 95),Z4095,(R u95 Z1468 95),(R u95 Z1468 95)⟩,(R Z2219 u123 123),Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2921 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3905,Z998,Z998⟩,Z1640,Z2363⟩,⟨⟨Z474,Z3210,Z474,Z474⟩,⟨Z1191,Z3976,Z1191,Z1191⟩,Z1890,Z2473⟩,⟨⟨(R Z631 u69 69),Z3437,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u95 Z1360 95),Z4043,(R u95 Z1360 95),(R u95 Z1360 95)⟩,(R u121 Z2093 121),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3710,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1509,Z4113,Z1509,Z1509⟩,(R u60 Z2235 60),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3762,Z868,Z868⟩,⟨Z1533,Z4135,Z1533,Z1533⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2981 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3926,Z1045,Z1045⟩,Z1710,Z2389⟩,⟨⟨Z525,Z3306,Z525,Z525⟩,⟨(R u121 Z1249 121),Z3996,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1395 60),(R Z4065 u100 100),(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z2148,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2847,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3839,Z907,Z907⟩,⟨(R u95 Z1579 95),Z4154,(R u95 Z1579 95),(R u95 Z1579 95)⟩,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3110 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3946,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,Z2419⟩,⟨⟨Z562,Z3337,Z562,Z562⟩,⟨(R Z1293 u58 58),Z4014,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),(R u52 Z2554 52)⟩,⟨⟨(R u71 Z727 71),Z3593,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4082,Z1428,Z1428⟩,Z2177,Z2738⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2899,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3882,Z951,Z951⟩,(R u95 Z1616 95),Z2343⟩,⟨⟨Z450,Z3196,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2448⟩,⟨⟨Z607,Z3408,Z607,Z607⟩,⟨Z1321,Z4031,Z1321,Z1321⟩,(R Z2060 u100 100),(R u52 Z2598 52)⟩,⟨⟨Z772,Z3645,Z772,Z772⟩,⟨Z1485,Z4100,Z1485,Z1485⟩,Z2223,Z2768⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2925 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1002 u116 116),Z3909,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨Z490,(R (R Z3234 u31 31) u64 64),Z490,Z490⟩,⟨Z1198,Z3980,Z1198,Z1198⟩,(R Z1901 u69 69),Z2482⟩,⟨⟨(R u6 Z641 6),Z3445,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z4048,Z1376,Z1376⟩,(R u121 Z2102 121),(R u52 Z2650 52)⟩,⟨⟨(R u1 Z811 1),Z3718,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1513,Z4117,Z1513,Z1513⟩,(R u60 Z2240 60),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2834,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3795,Z876,Z876⟩,⟨(R u95 Z1564 95),Z4140,(R u95 Z1564 95),(R u95 Z1564 95)⟩,Z2299⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u60 (R u57 Z3001 57) 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3930,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2396⟩,⟨⟨Z530,(R Z3315 u124 124),Z530,Z530⟩,⟨(R u121 Z1257 121),Z4000,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1952,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z688 7),Z3563,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4069,Z1406,Z1406⟩,Z2156,Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2856,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3861,Z925,Z925⟩,⟨(R u95 Z1584 95),Z4160,(R u95 Z1584 95),(R u95 Z1584 95)⟩,Z2329⟩,⟨⟨(R u65 Z412 65),(R u57 Z3117 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1099 70),Z3950,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2424⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨Z1297,Z4018,Z1297,Z1297⟩,(R u71 Z2003 71),Z2574⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,⟨(R Z1452 u31 31),Z4086,(R Z1452 u31 31),(R Z1452 u31 31)⟩,Z2195,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2906 u116 116),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3886,Z978,Z978⟩,(R u95 Z1620 95),Z2351⟩,⟨⟨Z457,Z3200,Z457,Z457⟩,⟨(R u95 (R u71 Z1150 71) 95),Z3966,(R u95 (R u71 Z1150 71) 95),(R u95 (R u71 Z1150 71) 95)⟩,(R Z1875 u5 5),(R Z2460 u64 64)⟩,⟨⟨Z616,Z3418,Z616,Z616⟩,⟨(R Z1345 u31 31),Z4035,(R Z1345 u31 31),(R Z1345 u31 31)⟩,(R u57 Z2070 57),Z2607⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,⟨Z1490,(R Z4104 u100 100),Z1490,Z1490⟩,Z2227,Z2781⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R u57 Z2929 57) u58 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1017,Z3913,Z1017,Z1017⟩,(R u65 Z1676 65),Z2374⟩,⟨⟨Z501,(R u95 Z3246 95),Z501,Z501⟩,⟨Z1207,Z3984,Z1207,Z1207⟩,(R u6 Z1918 6),Z2486⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,Z4052,Z1381,Z1381⟩,(R u121 Z2109 121),(R u52 Z2654 52)⟩,⟨⟨(R u65 Z828 65),Z3727,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1518,Z4122,Z1518,Z1518⟩,Z2250,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3746,Z840,Z840⟩,⟨Z1525,Z4127,Z1525,Z1525⟩,(R Z2272 u124 124)⟩,⟨⟨(R u71 Z311 71),(R u121 Z2943 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3918,Z1032,Z1032⟩,(R u65 Z1685 65),Z2380⟩,⟨⟨Z510,Z3293,Z510,Z510⟩,⟨(R u57 Z1220 57),Z3989,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1925 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4057,Z1387,Z1387⟩,Z2124,(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2839,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3823,Z886,Z886⟩,⟨(R u95 Z1570 95),Z4146,(R u95 Z1570 95),(R u95 Z1570 95)⟩,Z2306⟩,⟨⟨(R u1 Z379 1),(R u57 Z3012 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3937,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2411⟩,⟨⟨Z540,Z3320,Z540,Z540⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,(R u7 Z1968 7),Z2537⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,Z4075,Z1415,Z1415⟩,Z2164,Z2721⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u52 Z2872 52),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,Z3875,Z933,Z933⟩,Z1601,Z2335⟩,⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R u7 Z1113 7),(R Z3955 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2431⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨Z1308,Z4023,Z1308,Z1308⟩,Z2022,(R Z2589 u116 116)⟩,⟨⟨Z760,Z3619,Z760,Z760⟩,⟨Z1460,Z4092,Z1460,Z1460⟩,Z2211,Z2755⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2911 u116 116),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z3901,Z985,Z985⟩,Z1629,Z2360⟩,⟨⟨Z468,(R Z3207 u125 125),Z468,Z468⟩,⟨Z1163,Z3971,Z1163,Z1163⟩,Z1884,Z2468⟩,⟨⟨(R Z627 u69 69),Z3427,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u95 Z1353 95),Z4040,(R u95 Z1353 95),(R u95 Z1353 95)⟩,(R u57 Z2080 57),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z790,Z3696,Z790,Z790⟩,⟨Z1500,(R Z4109 u100 100),Z1500,Z1500⟩,Z2232,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3758,Z856,Z856⟩,⟨Z1530,Z4132,Z1530,Z1530⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2978 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3923,Z1039,Z1039⟩,Z1701,Z2385⟩,⟨⟨Z519,Z3300,Z519,Z519⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1392,Z4062,Z1392,Z1392⟩,(R Z2141 u58 58),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2844,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3833,Z895,Z895⟩,⟨(R u95 Z1575 95),Z4151,(R u95 Z1575 95),(R u95 Z1575 95)⟩,Z2313⟩,⟨⟨(R u65 Z399 65),(R u60 (R u52 Z3072 52) 60),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3943,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2415⟩,⟨⟨Z553,Z3327,Z553,Z553⟩,⟨Z1281,Z4011,Z1281,Z1281⟩,(R u71 Z1991 71),(R u52 Z2545 52)⟩,⟨⟨(R u71 Z721 71),Z3579,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1425 u124 124),Z4079,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2168,Z2730⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2893,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3879,Z945,Z945⟩,(R Z1613 u64 64),Z2340⟩,⟨⟨Z442,(R Z3183 u58 58),Z442,Z442⟩,⟨(R u7 Z1126 7),Z3959,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u52 Z1815 52),Z2435⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨Z1318,Z4027,Z1318,Z1318⟩,Z2045,(R Z2593 u116 116)⟩,⟨⟨Z768,Z3635,Z768,Z768⟩,⟨(R Z1479 u125 125),Z4096,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2220 u123 123),Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2922 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z999 u116 116),Z3906,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z477,Z3211,Z477,Z477⟩,⟨Z1193,Z3977,Z1193,Z1193⟩,Z1892,Z2475⟩,⟨⟨Z633,Z3439,Z633,Z633⟩,⟨(R u95 Z1365 95),Z4044,(R u95 Z1365 95),(R u95 Z1365 95)⟩,(R u121 Z2096 121),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z802 1),Z3713,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1510,Z4114,Z1510,Z1510⟩,Z2236,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3763,Z872,Z872⟩,⟨(R u95 Z1561 95),Z4136,(R u95 Z1561 95),(R u95 Z1561 95)⟩,Z2285⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2982 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3927,Z1048,Z1048⟩,Z1716,Z2390⟩,⟨⟨Z526,Z3310,Z526,Z526⟩,⟨(R u121 Z1251 121),Z3997,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z4066,Z1402,Z1402⟩,Z2150,(R u60 (R u52 Z2667 52) 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2849,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3840,Z913,Z913⟩,⟨(R u95 Z1581 95),Z4156,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3111 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3947,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2420⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨(R Z1294 u58 58),Z4015,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),(R u52 Z2557 52)⟩,⟨⟨(R u95 (R u71 Z729 71) 95),Z3595,(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,⟨Z1433,Z4083,Z1433,Z1433⟩,Z2191,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3883,Z952,Z952⟩,(R u95 Z1617 95),Z2345⟩,⟨⟨Z451,Z3197,Z451,Z451⟩,⟨(R u95 (R u71 Z1144 71) 95),Z3963,(R u95 (R u71 Z1144 71) 95),(R u95 (R u71 Z1144 71) 95)⟩,Z1866,(R Z2456 u64 64)⟩,⟨⟨Z610,Z3412,Z610,Z610⟩,⟨Z1322,Z4032,Z1322,Z1322⟩,(R Z2063 u100 100),(R u52 Z2600 52)⟩,⟨⟨Z775,Z3651,Z775,Z775⟩,⟨Z1486,Z4101,Z1486,Z1486⟩,Z2224,Z2771⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2926 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1003 u116 116),Z3910,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨Z493,(R (R Z3235 u31 31) u64 64),Z493,Z493⟩,⟨Z1200,Z3981,Z1200,Z1200⟩,(R Z1902 u69 69),Z2483⟩,⟨⟨(R u6 Z642 6),Z3446,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4049,Z1378,Z1378⟩,(R u121 Z2104 121),(R u52 Z2651 52)⟩,⟨⟨(R u65 Z821 65),Z3719,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,Z4118,Z1514,Z1514⟩,(R u60 Z2242 60),Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨Z878,Z3803,Z878,Z878⟩,⟨(R u95 Z1565 95),Z4141,(R u95 Z1565 95),(R u95 Z1565 95)⟩,Z2301⟩,⟨⟨(R u1 Z370 1),(R u60 (R u57 Z3002 57) 60),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3931,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2398⟩,⟨⟨Z531,(R Z3316 u124 124),Z531,Z531⟩,⟨(R u121 Z1258 121),Z4001,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1958,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z691 7),Z3564,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1407,Z4070,Z1407,Z1407⟩,Z2157,Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2857,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3866,Z926,Z926⟩,⟨(R u95 Z1585 95),Z4161,(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2330⟩,⟨⟨Z417,(R u57 Z3118 57),Z417,Z417⟩,⟨(R u70 Z1100 70),Z3951,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1794 u100 100),Z2425⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨Z1300,Z4019,Z1300,Z1300⟩,(R u71 Z2004 71),Z2577⟩,⟨⟨Z749,Z3614,Z749,Z749⟩,⟨Z1453,Z4088,Z1453,Z1453⟩,Z2201,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2907 u116 116),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z3895,Z979,Z979⟩,(R u95 Z1621 95),Z2356⟩,⟨⟨Z459,Z3201,Z459,Z459⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R Z2461 u64 64)⟩,⟨⟨Z618,Z3420,Z618,Z618⟩,⟨Z1346,(R Z4036 u100 100),Z1346,Z1346⟩,(R u57 Z2072 57),Z2620⟩,⟨⟨Z784,Z3666,Z784,Z784⟩,⟨Z1492,(R Z4105 u100 100),Z1492,Z1492⟩,Z2228,Z2782⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z2932 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3914,Z1019,Z1019⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z503,(R u95 Z3247 95),Z503,Z503⟩,⟨Z1210,Z3985,Z1210,Z1210⟩,(R u6 Z1920 6),Z2487⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u60 Z1382 60),Z4053,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2112,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1519,Z4123,Z1519,Z1519⟩,Z2253,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2808,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3754,Z845,Z845⟩,⟨Z1526,Z4128,Z1526,Z1526⟩,(R (R Z2273 u100 100) u124 124)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2944 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3920,Z1034,Z1034⟩,Z1687,Z2381⟩,⟨⟨Z512,Z3294,Z512,Z512⟩,⟨(R u57 Z1223 57),Z3990,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u60 Z1388 60),Z4058,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z2130,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2840,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3824,Z889,Z889⟩,⟨(R u95 Z1571 95),Z4147,(R u95 Z1571 95),(R u95 Z1571 95)⟩,Z2307⟩,⟨⟨(R u1 Z386 1),(R u57 Z3013 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3938,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u100 100),Z2412⟩,⟨⟨Z550,Z3321,Z550,Z550⟩,⟨Z1270,Z4006,Z1270,Z1270⟩,(R u7 Z1971 7),Z2541⟩,⟨⟨(R u71 Z714 71),Z3574,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4076,Z1418,Z1418⟩,Z2165,Z2722⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z2883 u64 64),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z937,Z3876,Z937,Z937⟩,(R (R Z1609 u31 31) u64 64),Z2336⟩,⟨⟨Z434,(R (R Z3179 u58 58) u64 64),Z434,Z434⟩,⟨(R u7 Z1116 7),(R Z3956 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u52 Z1802 52),Z2432⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,Z2028,(R Z2590 u116 116)⟩,⟨⟨Z761,Z3620,Z761,Z761⟩,⟨(R u95 Z1465 95),Z4093,(R u95 Z1465 95),(R u95 Z1465 95)⟩,Z2214,Z2758⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2919 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3902,Z988,Z988⟩,Z1631,Z2361⟩,⟨⟨Z469,(R Z3208 u125 125),Z469,Z469⟩,⟨Z1181,Z3972,Z1181,Z1181⟩,Z1886,Z2469⟩,⟨⟨(R Z628 u69 69),Z3432,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u95 Z1354 95),Z4041,(R u95 Z1354 95),(R u95 Z1354 95)⟩,(R u57 Z2081 57),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z792,Z3707,Z792,Z792⟩,⟨Z1502,(R Z4111 u100 100),Z1502,Z1502⟩,(R u60 Z2233 60),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3759,Z860,Z860⟩,⟨Z1531,Z4133,Z1531,Z1531⟩,Z2277⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2979 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3924,Z1041,Z1041⟩,Z1704,Z2386⟩,⟨⟨Z521,Z3304,Z521,Z521⟩,⟨(R u57 Z1235 57),Z3994,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1393 60),Z4063,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2144,(R u60 (R u52 Z2664 52) 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2845,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3835,Z896,Z896⟩,⟨(R u95 Z1576 95),Z4152,(R u95 Z1576 95),(R u95 Z1576 95)⟩,Z2320⟩,⟨⟨(R u65 Z402 65),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3944,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2416⟩,⟨⟨Z555,Z3328,Z555,Z555⟩,⟨(R Z1291 u58 58),Z4012,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),Z2547⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1426 u124 124),Z4080,(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2169,Z2733⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2894,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3880,Z947,Z947⟩,(R u95 Z1614 95),Z2341⟩,⟨⟨Z443,(R (R Z3184 u58 58) u64 64),Z443,Z443⟩,⟨(R u7 Z1129 7),Z3960,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1821,Z2436⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1319,Z4028,Z1319,Z1319⟩,Z2051,Z2594⟩,⟨⟨Z769,Z3641,Z769,Z769⟩,⟨Z1481,Z4097,Z1481,Z1481⟩,(R Z2221 u123 123),Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2923 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1000 u116 116),Z3907,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨Z480,(R Z3232 u64 64),Z480,Z480⟩,⟨Z1194,Z3978,Z1194,Z1194⟩,Z1895,Z2478⟩,⟨⟨(R u6 Z635 6),Z3441,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1372 u123 123),Z4046,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2098 121),(R u52 Z2648 52)⟩,⟨⟨(R u1 Z804 1),Z3715,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,Z4115,Z1511,Z1511⟩,(R u60 Z2237 60),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3778,Z873,Z873⟩,⟨(R u95 Z1562 95),Z4138,(R u95 Z1562 95),(R u95 Z1562 95)⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2998 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3928,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,Z2392⟩,⟨⟨Z527,(R Z3312 u124 124),Z527,Z527⟩,⟨(R u121 Z1252 121),Z3998,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),(R u121 Z2522 121)⟩,⟨⟨Z682,Z3548,Z682,Z682⟩,⟨Z1403,Z4067,Z1403,Z1403⟩,Z2154,(R u52 Z2670 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2850,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3841,Z916,Z916⟩,⟨(R u95 Z1582 95),Z4157,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z409 65),(R u57 Z3112 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z3948,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2421⟩,⟨⟨Z568,Z3341,Z568,Z568⟩,⟨(R Z1295 u58 58),Z4016,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u31 31),Z4084,(R Z1450 u31 31),(R Z1450 u31 31)⟩,Z2193,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2901,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z958 52),Z3884,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u95 Z1618 95),Z2346⟩,⟨⟨Z453,Z3198,Z453,Z453⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R Z2458 u64 64)⟩,⟨⟨Z612,Z3415,Z612,Z612⟩,⟨Z1325,Z4033,Z1325,Z1325⟩,Z2064,(R u52 Z2601 52)⟩,⟨⟨Z777,Z3652,Z777,Z777⟩,⟨Z1487,(R Z4102 u100 100),Z1487,Z1487⟩,Z2225,Z2776⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2927 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3911,Z1004,Z1004⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨Z495,(R (R Z3236 u31 31) u64 64),Z495,Z495⟩,⟨Z1202,Z3982,Z1202,Z1202⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u6 Z644 6),Z3469,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u60 Z1379 60),Z4050,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u121 Z2106 121),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R u65 Z824 65),Z3722,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1516,Z4119,Z1516,Z1516⟩,(R u60 Z2243 60),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3805,Z880,Z880⟩,⟨(R u95 Z1566 95),Z4142,(R u95 Z1566 95),(R u95 Z1566 95)⟩,Z2302⟩,⟨⟨(R u1 Z373 1),(R u60 (R u57 Z3003 57) 60),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3932,Z1057,Z1057⟩,Z1736,Z2404⟩,⟨⟨Z533,Z3317,Z533,Z533⟩,⟨(R u121 Z1260 121),Z4002,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1962 7),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z695 7),Z3566,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1409,Z4071,Z1409,Z1409⟩,Z2158,Z2706⟩⟩,⟨⟨⟨Z141,Z2858,Z141,Z141⟩,⟨Z928,Z3868,Z928,Z928⟩,⟨(R u95 Z1586 95),Z4163,(R u95 Z1586 95),(R u95 Z1586 95)⟩,Z2332⟩,⟨⟨Z421,(R u57 Z3122 57),Z421,Z421⟩,⟨(R u70 Z1102 70),Z3952,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u100 100),Z2427⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨Z1301,(R Z4020 u100 100),Z1301,Z1301⟩,Z2005,Z2585⟩,⟨⟨Z751,Z3615,Z751,Z751⟩,⟨(R Z1454 u31 31),Z4089,(R Z1454 u31 31),(R Z1454 u31 31)⟩,Z2203,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2908 u116 116),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z3897,Z980,Z980⟩,(R u95 Z1622 95),Z2357⟩,⟨⟨Z460,Z3204,Z460,Z460⟩,⟨(R u95 (R u71 Z1153 71) 95),Z3968,(R u95 (R u71 Z1153 71) 95),(R u95 (R u71 Z1153 71) 95)⟩,Z1880,Z2462⟩,⟨⟨Z619,Z3422,Z619,Z619⟩,⟨(R Z1347 u31 31),Z4037,(R Z1347 u31 31),(R Z1347 u31 31)⟩,(R u57 Z2074 57),Z2632⟩,⟨⟨Z786,Z3670,Z786,Z786⟩,⟨Z1493,(R Z4106 u100 100),Z1493,Z1493⟩,(R u60 Z2229 60),Z2783⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u121 Z2933 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,(R Z3915 u100 100),Z1022,Z1022⟩,(R u65 Z1681 65),Z2377⟩,⟨⟨Z504,(R u95 Z3257 95),Z504,Z504⟩,⟨Z1212,Z3986,Z1212,Z1212⟩,(R u6 Z1921 6),Z2488⟩,⟨⟨(R u6 Z651 6),Z3489,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1384 60),Z4054,(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2117,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u65 Z832 65),Z3735,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1520,Z4124,Z1520,Z1520⟩,Z2256,Z2803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436973 ok2436973)
