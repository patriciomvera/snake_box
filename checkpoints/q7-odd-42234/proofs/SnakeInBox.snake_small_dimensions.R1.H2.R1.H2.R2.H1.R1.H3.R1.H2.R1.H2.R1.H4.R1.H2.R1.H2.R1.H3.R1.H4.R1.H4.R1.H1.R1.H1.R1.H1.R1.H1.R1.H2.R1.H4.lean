import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072805) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1917061) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 647199) (lf 3260681) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 15033171985) (lf 128104447385737) (lf 128104447385737)) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3309885) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 14631223350) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 12684894365) (lf 3178861) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 2064602) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 132507057823917))) (node (node (node (lf 172037) (lf 16711884985) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779568160) (lf 9150562459341049888920)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 100065759117336) (lf 129204227498147) (lf 129204227498147)) (lf 47834057990211) (lf 12986944727638820388896)) (node (node (lf 84628054252196339615170568) (lf 3227975) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497320592) (lf 1917114) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184553) (lf 16108044400) (lf 136902151184553) (lf 136902151184553)) (lf 14832836821) (lf 7449927759))) (node (node (node (lf 1122313) (lf 7449862207) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 15301640199) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728433) (lf 1567303803253391388)) (node (node (lf 46731190509587) (lf 3359011) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 12483625000) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 119309428072601) (lf 3473749) (lf 119309428072601) (lf 119309428072601)) (node (lf 1396149973103861798) (lf 117661166649416) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 53330676293661) (lf 1089543) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 122609976533143) (lf 62129856946257))) (node (node (node (lf 630829) (lf 1157561459784024256) (lf 630829) (lf 630829)) (node (lf 57727649128485) (lf 12080021521) (lf 57727649128485) (lf 57727649128485)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 114912455614601) (lf 1612349146718330918)) (node (node (lf 120409073868947) (lf 3440993) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 136353669906516) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 12885991488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 66526426882073) (lf 132507057856689)))) (node (node (node (node (lf 1204357) (lf 1876149) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 136903762043033)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 1008928926708973726)) (node (node (lf 118209782210711) (lf 3408193) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 15704965174) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 131956428636256) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906966672) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 17249050861) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 12885426183) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421881) (lf 122610379350171)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 141302345490593)) (node (node (lf 101715094462613) (lf 3408201) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337476644) (lf 109964048269376) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594024) (lf 16913399920) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14295802005) (lf 132507192090831))) (node (node (node (lf 79791760605864921497911300) (lf 141304224751809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 1916935) (lf 127005875364007) (lf 127005875364007)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 117659019165736) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 8855486620552901755048)) (node (node (lf 87046201075363972919820304) (lf 1187973) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1423171020843745308) (lf 999917878962077846) (lf 13577312605488510992464))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 1523729) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 47832447000599) (lf 3391797) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 131407277777095)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023607) (lf 125358687682646) (lf 66524816023607) (lf 66524816023607)) (lf 62127843418185) (lf 1639370194458083372)) (node (node (lf 1306066984232058915) (lf 14228168788) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9298023808194401632412) (lf 66526426865737) (lf 141303419314353)))) (node (node (node (node (lf 1335431) (lf 206716307046488) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 864796144030826654) (lf 119311307448473)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 16107044881) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 12886425664) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 62129454227497)) (node (node (lf 4228128799) (lf 3408241) (lf 4228128799) (lf 4228128799)) (node (lf 101717107875993) (lf 15705342052) (lf 101717107875993) (lf 101717107875993)) (lf 51133264076869) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 141304224522429) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 14227767303) (lf 56628540203047) (lf 56628540203047)) (lf 106115691389105) (lf 122060556427418)) (node (node (lf 1234000593027235859) (lf 3490073) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 141302345375905)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608667668) (lf 123158187999296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 7379454313395251101828) (lf 141303956250849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447494) (lf 16643981319) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 126455112319016) (lf 15906349229) (lf 15906349229)) (lf 99135164195684672269221896) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3178845) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168998) (lf 16913072200) (lf 104465954168998) (lf 104465954168998)) (lf 14966989007) (lf 130307900137643)) (node (node (lf 123705863954585) (lf 11275378728) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 48934106603593) (lf 132507192107241))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 13422362641) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 6510338079)) (node (node (lf 47832447049751) (lf 3522869) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 128107668906121) (lf 130857454854310)) (node (node (lf 4093878293) (lf 3506533) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 136353804124246) (lf 35737953542169) (lf 35737953542169)) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 93469629776035) (lf 1785989) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211759) (lf 53332287234073) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597603) (lf 1693419987324829752) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 11274616839) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356260897) (lf 136904298930329)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 163830319906859) (lf 2064401) (lf 163830319906859) (lf 163830319906859)) (lf 56629748359235) (lf 53332555735073)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1786042) (lf 132504104607917) (lf 132504104607917)) (lf 1679437) (lf 66528037642313)) (node (node (lf 4228112407) (lf 3506545) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 15705358438) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456747122708) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 1785863) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744817) (lf 1810525)) (node (node (lf 84672462880915) (lf 3178785) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 3473791) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637210) (lf 12617996333166656798742) (lf 1080995317913600174))) (node (node (node (lf 237573) (lf 1157563659344281824) (lf 237573) (lf 237573)) (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 1450199766641705027) (lf 139103322218701)) (node (node (lf 117110136316053) (lf 3522857) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 16912810024) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 3162463) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 125358553464916) (lf 104465886920854) (lf 104465886920854)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 123708011454621) (lf 12214902838) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 66526963769431) (lf 132507192074449))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 14362001425) (lf 128104447402121) (lf 128104447402121)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 100615582834835) (lf 3506487) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 15436824678) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595529) (lf 139104127639757)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 4362592287) (lf 119311441764553) (lf 2072825))))) (node (node (node (node (node (lf 548883) (lf 2072789) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 16107044869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 15033573472) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 100615985488019) (lf 3211583) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 14832378013) (lf 3195245) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 125359358771296) (lf 106115288719541) (lf 106115288719541)) (lf 132506252353737) (lf 139104396091597))) (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 12214919222) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779502624) (lf 9150593986187843141784)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 12483493912) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 141302345490649)) (node (node (lf 84628054252200188107210760) (lf 3260743) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 16107651184) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 128108608659657)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 16644915320) (lf 136902151184537) (lf 136902151184537)) (lf 14832804037) (lf 7449927727))) (node (node (node (lf 40134926082057) (lf 210014103650366) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 15301927012) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728417) (lf 123709890978005)) (node (node (lf 46732801122323) (lf 3391779) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1603340847951945796)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396149973103861782) (lf 14631370824) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 53330676293657) (lf 1106053) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 122060287959238) (lf 62129856946225))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 12080783412) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 128107668906183) (lf 1612345848116068390)) (node (node (lf 837756402579759250) (lf 3473761) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 16913170516) (lf 66524279136309) (lf 66524279136309)) (lf 1712209) (lf 62129722662989)) (node (node (lf 8265006124671624741008) (lf 13422362629) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 53332287332425) (lf 141303419347153)))) (node (node (node (node (lf 1335429) (lf 1745077) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 2064389) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 123709622493385)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7822338331541218279556) (lf 1008928926708908190)) (node (node (lf 6715326495144419672198) (lf 3440961) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 136354475212896) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609906933904) (lf 9298240007368016167116))) (node (node (node (lf 1351813) (lf 17249050845) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 12886007872) (lf 30239724199971) (lf 30239724199971)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 117657945423896) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821735768159698950) (lf 123709890896033)) (node (node (lf 119307280507029) (lf 3424585) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476628) (lf 116561118134336) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594008) (lf 16913465464) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 990910679573102740) (lf 132507192090799))) (node (node (node (lf 110512261243017) (lf 141304224686305) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 1917063) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545776) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 14631108648) (lf 15906250925) (lf 15906250925)) (lf 48933703852101) (lf 15906709733)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 15705112648) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 9150634525732254580904)) (node (node (lf 88521357631641) (lf 10200743941) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 122060220711062) (lf 13577312605488510992432))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 1523857) (lf 97318121824421) (lf 97318121824421)) (lf 55530505150531) (lf 6510338135)) (node (node (lf 30238650327059) (lf 3424565) (lf 30238650327059) (lf 30238650327059)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 126458199326806) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 11208532131) (lf 14362001413) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 48933972287513) (lf 132506789224625)))) (node (node (node (node (lf 1597575) (lf 206716307046456) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 136903762026649)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 16107315312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172896167501956) (lf 53332690051153)) (node (node (lf 1253401) (lf 3391811) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 13423296584) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 6375612447) (lf 3441009) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 131956697071716) (lf 136901614297257) (lf 136901614297257)) (lf 48933972254741) (lf 9298240007367613317292))) (node (node (node (lf 188423) (lf 16980484317) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 14228185172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3522841) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 126454038577176) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 125357211287616) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 1540282755513507910) (lf 131407411994799))) (node (node (node (lf 237585) (lf 141303956250817) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 16644104312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3326247) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 15704850472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527523827993837576) (lf 15906676933)) (node (node (lf 120407194837147) (lf 3195229) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168982) (lf 117661971955796) (lf 104465954168982) (lf 104465954168982)) (lf 16040730831) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 12080021509) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 66526426882133) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 13422960712) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 6376054863)) (node (node (lf 84022336846697872777953286) (lf 3359031) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 3539301) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023605) (lf 16913186902) (lf 66524816023605) (lf 66524816023605)) (lf 114912858317001) (lf 139104127639781)) (node (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 66526963769369) (lf 9445818464107209818288)))) (node (node (node (node (lf 873787397950718084) (lf 17249018089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 11275395112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356228145) (lf 136903761928345)) (node (node (lf 1187857) (lf 3391763) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 2064529) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 12986944728738600517712)) (node (node (lf 48930482233367) (lf 3342661) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607913) (lf 15033909344) (lf 132504104607913) (lf 132504104607913)) (lf 7315497035) (lf 66528037642281)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 131956831289446) (lf 101716973658265) (lf 101716973658265)) (lf 1531272257522401300) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 909407) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 1785991) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 53332555767885)) (node (node (lf 1220629) (lf 3211553) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 16912678936) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 119307280490633) (lf 3375445) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638441930791) (lf 136352327729216) (lf 34638441930791) (lf 34638441930791)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 53330676293663) (lf 3506559) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 1540282755446259734) (lf 1080995317645164718))) (node (node (node (lf 368645) (lf 1157563659344281792) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 1892455)) (node (node (lf 102815008776339) (lf 3318163) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 1523717) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 53332287348761) (lf 132507192074417))) (node (node (node (lf 385041) (lf 3178761) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3522871) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 1917146) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353743) (lf 139104127639725)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 136903762043093) (lf 2040037))))) (node (node (node (node (node (lf 548899) (lf 2072757) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 16107217008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 15301640209) (lf 128105521225897) (lf 128105521225897)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 125356540198966) (lf 62126769446953) (lf 62126769446953)) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 126458870415456) (lf 101717107974313) (lf 101717107974313)) (lf 8265082710607389065360) (lf 139104396091565))) (node (node (node (lf 565253) (lf 136904835801273) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 1523719) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238511067168) (lf 9150593986187708924056)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 105563317338136) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 84628054252200188107194376) (lf 3342663) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339638464533) (lf 16644522104) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 2064618) (lf 136901614182553) (lf 136901614182553)) (lf 121510330671253) (lf 13503521126143398363182))) (node (node (node (lf 79790579942186610048679940) (lf 141304224751857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (lf 141300197695665) (lf 123709890977997)) (node (node (lf 29139004497941) (lf 3457315) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 109962437656616) (lf 15906218155) (lf 15906218155)) (lf 8486466157489772093574) (lf 1603340847951945764)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396146674501730326) (lf 123158724870216) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 87045020344130017658339344) (lf 1187845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977629) (lf 122060287959190) (lf 62129856716849))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 12214255633) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 30238650343447) (lf 3326257) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 128106595147913) (lf 13208364209916567142438)) (node (node (lf 981871590655615122) (lf 3490145) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 14631485526) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 1335331) (lf 13422862408) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 66526963769429) (lf 132507057660081)))) (node (node (node (node (lf 1597573) (lf 1135043460841767092) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 2064517) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 136904298930389)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 1916945) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412634141899923931268) (lf 1008928926440472734)) (node (node (lf 7895918115861830975622) (lf 3506497) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 66528037642341)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 16913268832) (lf 106115288719513) (lf 106115288719513)) (lf 8855446076609772716176) (lf 9298240007368016167084))) (node (node (node (lf 1613957) (lf 17249050813) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421857) (lf 122610245001371)) (node (node (lf 1204243) (lf 3408153) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 14630977560) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 141302345474209)) (node (node (lf 88520954929289) (lf 3457353) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387139475112755220) (lf 117660629778496) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 1761367) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 141304224686273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 16107044871) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545760) (lf 139103053766869)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 123156577386536) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 15638241477)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 106113677910173) (lf 10201636888) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 1777753) (lf 13577312605488242360368))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 12885426193) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 53332690001951)) (node (node (lf 47830836371475) (lf 3473717) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 15705227350) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 66526426865689) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335443) (lf 206716306915384) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 10200743943) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 136904298930377)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 16643981329) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3490115) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 14228602964) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 4228112411) (lf 3457393) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 319495) (lf 16980484285) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 14362001415) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744825) (lf 120960977551514)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 15704719384) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148056213) (lf 126456722931776) (lf 12148056213) (lf 12148056213)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 1540282755513507862) (lf 1080995317913796814))) (node (node (node (lf 368657) (lf 141303956119745) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 2064391) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123709890928845)) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877768) (lf 15906676901)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167352037526) (lf 14631469140) (lf 101167352037526) (lf 101167352037526)) (lf 13893198023) (lf 130857723322570)) (node (node (lf 106113677893785) (lf 12080685108) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 48934106603545) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 14227767313) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 6376054815)) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 16912908340) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 127558852591782)) (node (node (lf 6241624093) (lf 3359079) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 15034171488) (lf 31339638497305) (lf 31339638497305)) (lf 123709085573325) (lf 130307900350669)) (node (node (lf 55528088969251) (lf 15033475168) (lf 55528088969251) (lf 55528088969251)) (lf 4362592311) (lf 66526426767385) (lf 9445818464106941382832)))) (node (node (node (node (lf 1089541) (lf 16712016089) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 12080021511) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356162593) (lf 9150593986187843240136)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 12986944728738600517664)) (node (node (lf 48930482233365) (lf 3162439) (lf 48930482233365) (lf 48930482233365)) (node (lf 7084346957107568115856) (lf 15302344804) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448837) (lf 66527500509225)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (lf 1531274456545656852) (lf 7584211023))) (node (node (node (lf 1368199) (lf 909375) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 15033171975) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728441) (lf 53332555767837)) (node (node (lf 29138736029715) (lf 3244321) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930775) (lf 16913006656) (lf 34638441930775) (lf 34638441930775)) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 35736342732825) (lf 3539327) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 122610110881991) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 1157563659344150720) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 11274616849) (lf 57727649128487) (lf 57727649128487)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 3309867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 12483723316) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 3342687) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 15705210964) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 129758144315562)) (node (node (lf 7084274890716363292816) (lf 1523845) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 66526426882121) (lf 141303419363537))) (node (node (node (lf 647185) (lf 3211529) (lf 647185) (lf 647185)) (node (lf 101716168319113) (lf 1785873) (lf 101716168319113) (lf 101716168319113)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 100615985504407) (lf 3178813) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 116560447045686) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 14832345243) (lf 3506535) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023593) (lf 16107913328) (lf 66524816023593) (lf 66524816023593)) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 4228309023) (lf 119311441764505) (lf 2040021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1876181) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 16643981317) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 119311441666201)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 15302008932) (lf 128104984289417) (lf 128104984289417)) (lf 125907840344261) (lf 1008928926708973774)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 91880723694654925561987088) (lf 126456051843126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 15705309280) (lf 101717107974297) (lf 101717107974297)) (lf 8855378520966094717072) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 1523847) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 122610379350219)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 109961363914776) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 88520954929301) (lf 3375433) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 2064570) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (node (lf 7084382990303170461848) (lf 136355548954736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14832803989) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751841) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 15436144742) (lf 127005875298467) (lf 127005875298467)) (lf 141300197630113) (lf 139103322218715)) (node (node (lf 46731190542357) (lf 3195173) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 116559507521576) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 1603338648727093284)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835849238) (lf 125357748158536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 87046200935750735069642768) (lf 1089553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1423172670715166748) (lf 118761685827734) (lf 62129722499121))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 12215001142) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530236715075) (lf 1826911)) (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 14631206964) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 1612349146650951718)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 123159664394326) (lf 35737953558553) (lf 35737953558553)) (lf 53331750395977) (lf 1639371844329504812)) (node (node (lf 2617548835) (lf 14227767301) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 53332287332377) (lf 141303419314385)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 123709622493337)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 1917073) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670170696942895236) (lf 1004422578034032798)) (node (node (lf 7896026205551489900678) (lf 3522881) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783081) (lf 16912924726) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 62129454227529)) (node (node (lf 2214846487) (lf 3342703) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 126459138850916) (lf 136902151184567) (lf 136902151184567)) (lf 1744981) (lf 8855504637150434525356))) (node (node (node (lf 1105927) (lf 141304224653533) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744829) (lf 122060556427466)) (node (node (lf 1543675923) (lf 3424537) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 123155503644696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 123709622460577)) (node (node (lf 101715631349911) (lf 3490121) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674136010772) (lf 14631305280) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 52232775721031) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 141304224555201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 16107233392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933595480224) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 125355600674856) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877828) (lf 15638241445)) (node (node (lf 155033153011739) (lf 3539287) (lf 155033153011739) (lf 155033153011739)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 131407546245323)) (node (node (lf 106113677910169) (lf 11274616837) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 53332287348821) (lf 13577312604388730732592))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 12886089792) (lf 128104447402149) (lf 128104447402149)) (lf 46734412161093) (lf 6510338127)) (node (node (lf 47832446984211) (lf 3506485) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 15704948788) (lf 16040452267) (lf 16040452267)) (lf 128107132035209) (lf 130857454854342)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 131955757547606) (lf 35737953542185) (lf 35737953542185)) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 11476983971) (lf 1785861) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 66526963769417) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597587) (lf 1693419987324829752) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 10201653272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260913) (lf 123709622395033)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 16644186232) (lf 25841543503907) (lf 25841543503907)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 14362820694) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 6375596059) (lf 3482023) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703145) (lf 16913301604) (lf 106115288703145) (lf 106115288703145)) (lf 1531274456747122756) (lf 7584211047))) (node (node (node (lf 581639) (lf 16980353213) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 14362402902) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 122060489179290)) (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163456660) (lf 15705047104) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 35736342749209) (lf 3441023) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 1540279456911376406) (lf 1080995317913796782))) (node (node (node (lf 630801) (lf 141303419248833) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 2064519) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485861384) (lf 15369543845)) (node (node (lf 120407060603027) (lf 3342685) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 123159530176596) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 130857723322538)) (node (node (lf 123705863938201) (lf 12214255621) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 53332287348809) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 3547567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 14228267092) (lf 128105521160359) (lf 128105521160359)) (lf 97926090784102505085681668) (lf 12913153249393488019486)) (node (node (lf 87421443301523) (lf 3424567) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 12483739702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 130857387475110)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 15302606948) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 130307900350637)) (node (node (lf 55528357404707) (lf 15301640197) (lf 55528357404707) (lf 55528357404707)) (lf 4362592303) (lf 123709622509781) (lf 9445818463007429755056)))) (node (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 9150593986187843240088)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 12986944728738332016672)) (node (node (lf 84628054252200188107210772) (lf 3211591) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 15436562534) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 16913317990) (lf 106115288604825) (lf 106115288604825)) (lf 12544200349672429617172) (lf 7584210991))) (node (node (node (lf 1630343) (lf 778303) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 15033491552) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 1567305453124812828)) (node (node (lf 46730922074131) (lf 3277089) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 100066832859176) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 1876069)) (node (node (lf 101715631349897) (lf 3424597) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 136905372803241)) (node (node (lf 53328528777241) (lf 1105925) (lf 53328528777241) (lf 53328528777241)) (lf 104466155389082) (lf 122610110881943) (lf 1974385))) (node (node (node (lf 630813) (lf 1157563658807279808) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 11275477032) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 128107132035271) (lf 1612349146718330950)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 131955623329876) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 130857655943338)) (node (node (lf 8264866511433774596240) (lf 12885426181) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 48934106505241) (lf 141303419347177))) (node (node (node (lf 385055) (lf 3227913) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 1786001) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 118208171548823) (lf 3277117) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (lf 181424653697099) (lf 57731273498697)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 16644784248) (lf 66524816023577) (lf 66524816023577)) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 55528894308389) (lf 1916933) (lf 55528894308389) (lf 55528894308389)) (lf 11732417495893667069982) (lf 123709622509769) (lf 2039989))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31444e58399073634c64ef8d31139d35164258a0a9a8733ec070880b1a83279c69fc5e518de27ca69ec4950ded34ee69988189a73087c1a04d3785b6109269ac815195a34ce63a899e9a63008c00f871b060a204c62e826899f733ec5034d2f98ea167a696c21f06a934ae43c8d29928a16ca693c5830f4e1fb2626cc4d0b6525264d189489a4b301c2d94d2393662512690cc3912d1347e0da814a9a3b20145054d1b99ea27da482c08507fe22544c5890499a7127c36f4c5198a2281c0708cd306b60db41bf8d0f9a1e275a669cc51140e334c68cc0250046008440a899f10de23a449e832d0b36274c68bc80b13cd34563238838991f008c0108c8e98af1c2c38e8c5692b326ac4ac4c5798ae27ea4aec30f089122664ae886d810a21b444c4d13908634462128cf18f8a1a7a677c56d0d3d314666980e118a20d6c67789d719e2343e67389de9a1b275c673cce313b5314662888ef10ea1ff44a18ce699b333642cf4d0b927a26bc4af4d0999ae24aa683c4950b9534162b684d69a0715b4680c6670d3d334e68085e10baa334a680c0e113d633ec50385ed0be633da67fc161077d1dfe3bf807691b321dc46c4cfd8ed61fc2669ccd3140d33be1b08cee99f71fe45054cf98cde210a67bc9f318e2279a67ac02500461b1a679c7830fed330e3c18cc299e30dc4677c7ff13a533b63cb86de99d7127c3714ce98cd627ca673ccad13cd33963cb86fb0dc1338e200835299c309043784cdf896e1bba66ec6fd1945336e178809899b324fc3508cd790e2258266acccd121123f647e83c699a71ff44f34cd1916221d4667c9a7102933364d788e8999717fc2e24cc98e12205a663c6790b89314601180210ffe3142662c9af12d5330e3c280769983269c65fc967116132f643889a0916b26ac45a4cbb9342268c4854cb98362104265bccb70802276a65bca0b13b632d61e883b89967144c31a4cb186361142657c3d7077132b601280210b3532ae4d28c050dc132a62cd89e6994f21cc46b4ca58d06144431b47898f1201da651c80913ed32865f388e6993f0e0c1a94c5d98ba235a64ec6850b95319637e8c6499370c6c2294c99991a0ca264bc5130c6d3256321863091e321dc4784c9386360a42648c6810131322e2cd8c8b1279323e1968c8d91d2322e437899f102932261f18076990f008c0108c85902e320e4cf8c81935e23a41964c7f870a0d5263ec875128531ee2cd896f92de265c4a04c79928631de4b388ee98eb26bc49e4c73982623b2638c5f718df171433c89ee98db2674635c9b3136131a636f8c6798722672632c02500461b1c612881698c71f34630c9a11346264a24ec49d0dbd317e4968c5d932e2692467c99b119d316e042853f0131316601180210659315e4f18c55896e310a629c48909f9314619689d2925f21d44974c3b804a008461d84b7133e310c43789e7127a166a627c4a50b66152c36f4c4d9292268c4db4c4b896e1bd2624c893187b266c4904c3b987630f2623c383187d311624a86de988717e42e34c41925a21cc4d288169847308c4744c3f87c2114a61ec819140d30ee25b872d0de930e64d98974986f11cc3634c318aba30c261ac2ab0ebd30ce3d6809898630bd404c4c2f82b205840af8c2f00360a7c15280770a060262617c15902be141c286807705360262616c5130556006a5fccbf9170d30ae297863498530a6c1dd4c27892a118c2304c2592d6308e4d7899e984303c40778bfa980b265c4bd4bfb845e08c45eacbd5000d2fe65c68c0517f20aa415582a3150628fc4fa8bfb16ea144c288850b0036026403b81610ca6307260fc0bb065930761dc8c1b836218c260cc1610c61305e20283b8982b11b43614c1390e625ba608c0e90685303e23985d10b2d30361148340980f301c4a24c0597f20aa41518a83147e27d46028b8d16ea057c0ac809917be01dc3aa86510abe18ba605c5cd0b862eb2602cbf905462dd454189f50c6a2e34602865300ed302643788e90655301e43c893a97db001c1008bec980b194431a4c038ca201da5ffc3db17bd2fe65fc8a8313ea2e345ff83bd17f72e341ed8bfa97ff1d745ef83db07792fe654189f517f205ec5fd8b8d17be1d725fec7570ebe0b44297807697f32fe44fa8a3f15060edc0d48bfd0eae1d7c2978bff00362dd40ac851100ee02641678c0185e207c25ffc51316e92ff60d48a83147e27d417a80990ab21d745c68b7502b22f7a5fdca8313ea2e345ba83d90a1601da5fcc16116e922464488bf780c621a6434888497eb21940618bf390c6001a5f8c5130eb92fbe0038bed80c6218c4d5888297d70d045f4c99d17cf26cc4794be58e1a1b125f1c88f135624d25f0c9750dbd2f7e3bd877900ed2f761e583b897b712dc2e14bd9895a2f5e286846097ab021443389ad11212f4e448808497a311743aa4bcf847a026405280a714b62f361c8814a979704042e34bc98e06204a5e3c2410de92f16386881297870da440a4bc18e0620425dfcaed0e062bc25dec37315f12eee5ad870316bd2ee65dc8b670bde2d025dcc5d90bba2d125dbcafb0bba2bfa5dacbb315f20dcc56d4bb386c60da456f4bb197622e545ce86fb174d2ec65d88b8f0e062e4a5d8c6fd0e1a2e6a5d7cb690bb22e0a5d6cbad175e2d4c2ec8b56975f17942e98b66975b2d845b885cf1715) (q (ReplayFast.packedGroup 6 0x27dc67a8ce9984a2042438c93b13a633ec66e89eb18e2354c5e789f30bb231444e5804b01c2052c6b789df036a33a4408899f134221bc438896b12c233d434f89f70ac6314a643cc8719f52f3e62889cb01c2012c638893b13a633744f58d530292034c67d89bf003a1be46a2836313ae2f3c27c847d1ad2006a5e7c93b13a633ec6a2836313ae31444e5804b01c231c466e89eb1aa6052c6a58d6f13be073c37c89bf1ae227ec3818d491406153c18d8bcf0521351649d89d319ba352c67d8d4513d5352e37c8c51139603840258c711276274c66e89eb1aa6052c67d81d11a9627ec6b28d71938a26fc25a8099047e0a4417486f09adf33ec1b98d459a8a27ca6a9ccfb18a2272c011802106b60cb447488ef10de21d44cf89431a8a27cc6b589e70c2e354c4094d6b8ba632b26a9c6f918a2272c0258cfb1aa6359627d84f90b0612246b84d5399f631444e5804b1a9627ec37c89c5137e12d46b281d10132354c2c187af06221fd26b2ccfb18a2272c02586f901c205146b285831aa5359635e85a509f9352e3818d490b06280a6a2c5d9191d337649d89d318a2272c0258c7119f603844e289bf0c0e33740a5814902fe352c4f385c70b8a12dc25981a513f602646b589df03b60c3c4f985e51aca35141b18c869acb271400e86f90dfa1c0c6b2829313ee280c108857f00ed35ae4e280e118a2272c303804b19ba052c0a4817f0b8a069420a8c6f03c1359637c870314060c443fa82f30521352e0708c511396012c3038cdd0292052c49d89d319f627144df801d18aa310c06989fb096612bc2e2801b034a026411b8d6513be0c3c14884df06aa275c1b18d4a9acb31444e580e10c0e052c2e281a519f631544fd814902fe271420a837303c21a9c6a54cdd99f624ec4e9835b19ba279c6b289f301c231444e5860718dd35962f28c8e9aa31fdc17487ec99bb0d6c011893b13a633ec010832d11d221bc4cf80e118aa27ec4098d5119f524ee67d8c51139624ec2e6861113ce32b449e886f133e204462889cb127618444f38cdd13d60e6c0258c7119f627144df801d0df235bc4eb8d5d13be35940ea81cf1ae60a4c1488213041e27dc03b86fd0e1a27ec501823f0afe02643d687f49acb1be462889cb0736012c67d80e1028635cc2298333052524ee67d8cdd13d631444e5839b009603840a480d913ce174c656893d10de267c408893b18a2272c070804b0736052406c89e7029605fc66e89eb19f6271400e86f91ade13ec27c89d70a62357403b89df041e0c54149493b99ba27ac67d8c5113960384025839b029203644f385d3195a24ec43c894501a2052c4e289bf003a12542d98ce913be35946aec5d3195a24f4437899f178533a60ed8ce899bb337462889cb01c2012c1cd8607029203644f38cfb1aba27cc2f28d6b10de267c4084d6b927a32b266ecc511396038430385c719f612dc66e4d5d99f631444e580e100960e6c303814901a2052c0e881db13be35ac37c873b13ee33d44b5886f133e35dc6ae88129aef31444e5860701c226fc63f8bcf1aeb12cc2e34d6b9ad613ec35385c89ad727144df801d096612bc04c801b1a630824687c237051d31c667d80e118e20d6c69889cf06d60df46874d3199f631c41ad80e11a62357a6b4c23906a9359e24a8d6713f6358e12083549a6333ec6b189e71a6232b449e886f133e20446b48cfb18e20d6c6988d6313ce32b449e886f133e20446b789d706d2277c37c8c511396012c6b98293042627dc3868d6a9ae70c6c4048d7194061c344fb4d6f99f6038463f824119bb33744fd4d6d8cd61a7a6b2c9d718fe0d4c6b2823d0346006c25680989ad7282c4268a029a8f171c4f184951a8e35a64f18ca38e26328a6b3c7091a8d359611c8c7e9ac731c41ad8cfb01c2202c6af4d47804a007c6a34d61932e24b26afc9d306e60d8c6874d5d86d2275a6a3c4d3125a21cc4d288109a6331c467d80e1138a26fc2e68d3113ce17942e985e913e627ac4f18d47139e0dac1bb837d13ae274c4ef8c9f0812101c04c8d5b8cfe355e25985c89a8f33ec69889e70bd2278c2e989eb0bca27cc2e68c7106b631444e580e10096351a698c5cd18e233ec62889cb1a6227ac2ec85dd13e6278c6ac804b1aad35661ad8cfb18a2272c070814b0292076c06c89df06e6274a698cc7119f634c46abc9cf06ee355640589d29a6303842e685c70b8a156c638835b19f631444e589c5137e34c43548681028e026406c89d306e60d8c4ef8d4593ae101c5e783569a6303842e685c70b8a156c638835b19f631444e589c5137e00744f985ef13c612bc025814b029205fc0d280d901a6078404c89d3003610ec11b836306ae275a638ccfb01c2008c0108d3113a60cb4474886f133e20542e68c7113ce17942e989f318de27aa638ccfb1a62274c0118021065a23a4437899f1026205463889eb0bb227cc6a28d5394061c346a74c7199f634c44e9802300420cb4474886f133e204c40a80e118e227cc2f789e318aa27ec6a8c6fd1a9f201c4fb4d4d8f5a1bba6a5ccfb004600846418d498df21bf427e848913ed351e0a586a90b89350e67d80e10046008462b8c839906204a698ccfb1a62173468c4d3199f6346467d8c51139603846a189eb0ba617642ee89e713e6278c06c8d451406351c0a481470096076c6984d4799f6) (ReplayFast.packedGroup 6 0x29ba6f0ca5b1bbf04040a54ddd8bda0dfc40a4c478152029c6234ddb9ba201a403286650cf2198a6ecc94d12ce23e26ebc0a7014a0d6c1bf814b14b5375669f88149ba70dfc0e188150d3a335e66b89a09ba3022c043868d0d1e373e3238a9a9a4b34942cc4dcd8ff22a6a6e5c1ff0d8d372624a84f49b8f16d46e2cd231339370e38e88169b8303a42da4db79b6e0caa6dfc3050f9536f623985969b771e5436f4db9815202941c98d0c9b6f348c4734db5892a13da6d9c39306a936c65398daf8e2633a461b4dad8cd61a6a6d5c1b90d3d36a667486c49a9b02a4052835b06da35326d3cc250d89369612386f69b47091c37a4da1991a0cc2487c0a9014a1be438a829314bd21de43b890e9b3f0fd41a04d0588e634126cec56d0f91366e2b687ce9b3302a405283930525365e37e88109b2b0fbc22783d114d5364e37c88109b230e0c2294d8f8e2a20426c6c24703e1362e233849709a5362611486e297d32fa41a14d8784be04926c2c35b0689360e0de80c5023d36060cd8bd490cf26b44334d7f8156029439884b709ed35f61fa8a6e912322440424d7b8cd616d26bcc2b90566109a5f0c9b317c135de0dd83f3084935ce064859a92eb25d443c8d71933a20426b7c21f0dc1359e6108a669acb19ac2d94d5f8e621bba6aec24106b1220e44180629a8302ac05486f90e1a35026acc6f90e521cac5398a5f1aab07fc61b4d538152029c1ad83631a9f11242008a669a9b0a441208a669a9703242cc4d498e2611cc3614d4786f220525f9cc7b0d8521964328bf29a87127c2d94d3f9a7e269a6a0c7f7152534fe63e85989a6b11cc361896f0b2d24c64d589309a3b117429584909a330e2c686c241052132261f28c8899ef1ebc12286f099cf0e2c1a84cdd83b2196c35b4ca9897e3532648c53b00ee196c3c84c8b8a6e1242643c7af0fe931be1ba80430249315e31b862f0b9602dc32981629877171426e85ca980706840d6844e93e7194c60148738ab215343fa4871873e076c0a5486f81c221bc4ef8cfb10e2273c439836b13ae0d6c673493b8c2e1aea46bc4b50ddd21ce4398cfb11ae24ea439c871139e21cc4f58cfb0ba6279c64588d713a6008c0108c8291af33ec68c886f13be31444e5839910e627ac67d80e10ba617644f389f303b63372439c87310e2273c67d88d713a60ddc6a58c8691af33ec62889cb10de277c43889cf01c20e6446b836b1a19235e67d88d713ce21cc69a48d790e621c44e78cfb01c2315c40589d306ee321a439ccfb01c221cc4f185e90bde33da439c5cd10de277c43889cf19f603844e289bf10e60dac1bb89d713a6327c2048407013212cc62185c913ce19fc2f289f290e7173467d80e11a82324443889cf18a2272c0708c5513f634746a189d713a60e1c46b486f99f621c44e78c3b13c621bc4f585dd06fa3462437cc6f19f621c44e78c3b13c61c741be8c51139603840128021003e20644cf89a510de21cc49e892d09a612546548d178bfa171a637c8711876278c4e78cfb06fa17a44f38d431aa930ee43889cf19f630ec4e98c6f06fa323a637ccfb18de27ac61d89d310e2273c1be80230042174c4f38c83191733ec38a8d4e98df33ec61d89d310e2273c1be8c6f190e322c4f380e118a2272c3038d3f19f5322e67d8c3b13a621c44e7837d1a8531be67d8871139e1be438d870b140627ec25b86ef0f4e27fa61dc871139e33ec1be8d1919f630ec4f585d31a2d30ce3d78c32987730ec67d8871139e0df40708025004231bc46b89fb18aa322c4f348d790e2273c67d870b11ad31be61d8c511396181c67d8871139e0df40708c911a8e235e43889cf19f60384011801f1a3a204c4eb89a510e6235c1aa4c3b99f631444e5838713ae30ec63789ea987733ec62889cb070e275c43889cf06fa0384011801f1a92352c40c8d1d134a27ec4398c3b11af235c10f82649a9721c44e78cfb01c2315c69a89e69a9331444e5860719f60e1c4eb8871139e0df40708c911a3a351e4fd8d45896e171a68eccfb10e2273c011801f04520994651c8d710e6326e4d28812992331444e5860710e2273c67d80e1138a26fc37c8c570e361c2c4f38a0313f6179425b89f30dde17243d787ad19212f3e0ed8c9a90e3038468e835b19f6357c43889e3179e328c4f54cdd81b2183c0a34ca3994633ec2ee8cdd1021347667d8d1d13a621c44f18bcf13d617746474d1d90e2278c5e789eb194633ec2ee881919bb267c437893d101635ac4f34c6f9aba345a5e7ccfb01c231bc2e68bcf19ba34746af4ca3994633ea66ecc6f0b9a31c668e8cdd13a531be0708c6f10e2278c67d80e113e617bc5e78c7113a635141b189d71ace171a6a2ccfb18e2274c4f9887113c617bc66ecc8f19f531c64f9887113c633ec2f780e11a8d2f3e67d8c5113960d6c1cd893b991e274a43ac31b089521c649d89d319f633744f58c51139621c430889e71ad6250c43a88ef01c231c46a985cd127a21bc4cf8cb713be31641b18d0c90e331c449d89d319ba27ac6a98cfb18a2272c02580e1003a052c0a4817f10e2279c06e85d31ad602d449e894310de21d44cf88ef196e277c0ed8bce996f0dcc40a4bcf99f635bc4ef8c5906c632dc4eb487198a2272c025893b13a633ec0118021179e21c46ac8c8290e32f3c67d8cdd13d627cc2ec88710e76))) (q (q (ReplayFast.packedGroup 6 0x267423689af132e26cc49e897b128a166436f8c4f0dc616dc2d982df184202bc3368863810a03cc44a898b11550a5e53f864d1b9a191c54b8a83150e1bf453b829710f2251214bc92d092a29fc3268dcd0b5a191c31c8a9715062eb4694861d0c3e2a1c37e8a770156029461f8a6f1b2e387c4cf846308ea26bc27b893d0b3202ec54b8a871b2e26844d18961134a265c4bd899f135e230c25184a502261bf436d8a0f014e029404d89c50cd616d434d869d01c202bc0dd81c102860a5c54987470f2e0e446b386e0852f1324507809b138a1efc3a0857114be24d449b89ab135a218c44788851142001c0428063019a088c0fc829703d130fe53f864d1b9a24b42d686470c722a5c5418bad1a52187430f8a870dfa1b6c53b80ab014e02943358d971c3e16d44cf846301c226bc27b893d0b3202ec0a1838d073e299c61f87469c9b165c4b786c69a532a1c53b86fd0cd6365c70f899d08c626cc7088d289c9738d42d94e45860a1f3a708c0ab014a125424f8e109c1f1bec3614cfd815602a43d38cfc927f268c49f496d934625b26f3c3d714d524b64968de39b9a2a5a457c9a3115d36563808dca9257268c495492d925a2a6a6bec5f917b531a61f78e0e987f29fc3238a830c9a29dc2f28c3f102a26844d189b7134a265c4bd899f135e24f45458a0f0136271431c884d1b2a379c7188de30df2210c338866f0dbe1b842cc859708ae02bc5fd4c3f8152029c61f492d94fe191c541864d14ee179453d892d152620c405480a71c8a299c63485c30b9603846be8e4b187f0d6c1b4836314de298c4268c3e9c972fa440a4de394fe191c541864d14ee379c37c8d71133a26cc479834306c6378a47dc91111f531a653f86471506193453b85e5125a2a4c24a8e4b151620ac4008e311bce2a1c37c8c691b2d391653d892d152620c472285cb1c9a20ac05580a910662a3c3d387f29c9b125453f86471506193453b892d15262a2c4158e311bce1be46348d709c8b29ec4968a930202296c72284951c962a2c53f86471506193453b85e5105620044198e31188e2a1c6a08c69102d392e05580a9105620cc3f986e90fed391653d810114fe1934323892d1526203c41885c30c4a3914394882f905e39263d38a8e9c8b29ec4968a931c8a1be44158de69c8b18e453f8a7b0c9a29dc3238a830bca040452d8d71133e26bc49e8df90b31390e52d810114cd24b653f892d1c7b193454d4d7d87de299c05480a707ea29ac53783d1089204cc71e492d9c86299c53f8a9b0c8e2a0c53b88310152029c49685cb01c220ac4008833106e20145438d4114c635c41b1899d136623cc1a183ef089e35f2496ca7f1536191c5418a77125a173424a8e49096e29cc38c856d1c89392653f8a9b0c8e2a0c53b8a8b1be626944cb897b15161c0c24a8cec9c8f1f142124e4394fe2a6c3238a8314ee24b42e688311c86181c0808a730b961c642b684951c8b200454384731022317c2674e43953620ac54d8a5b14ee18e46238801106620145438d411a7e298a720c017097a042c2e5492d925a2a6a71fc4730b3d37ee1cf8448925b20c453f86471506193453b85e51bf635c44d2899712f624b42e1849519da2a2c25b8a730ada133c4008473150d38f60438a13021638ee05b83b89bf71c646fd8a729c73127c71bc5b30dbe38d6602894a9c6702ac0528a13011613ec27e847d098d379e05580a90112022c4178de70fed38c605580a90f2a1fcc717c76d151d365605480a71b2937b62eb8dec9c07051452d4de19c0637845334e2d8bea2062715cc6d102537ee05580a50df21c0c6fd84fa98a702ac0528c529c5312542d94e27932e2652712c56d099d388e0a68a5a9c431c642f48e1f90223876699859698ef212c35d4943928631dc1954e1b81d20d9c6e083f51bb20d0a70cc34318420d026f1cde314c5224e44980849c2f127c2db4e1598d22042623c37f06da0de45378a67188e298a709c0e1028535361c08d4d14bd25964b389649c2313d45394e0f81c20d0a706c0e10b71382e52f8d19151538263dd87549c07029c052835b06c60db45318a5b0bfa03640a64831953620c404580870c9a195c3454df58bde1c646fa8e018ada17bc34d4ddb892a36ea6e9c0a7014a0d6c1b4837f14ce296c08085fd0295345e0808d169ba317cc6e949b183fe1b12418cddb14ee199c03480651ba22a0c33086270c52380c5498a8f1c1202a4055876d0fe61e5441886f9106e26c26b8c5e5102126c670087f913622a5c43cc8790bca35c2704c8310eda1f5c3aa4e0781761662418c76d015602a4052882f0f2a1e9c3fb8a8b106221144268a9714de179470089b110f2267440888151b2e1c2c1ad8373150e297c5318213052520be05580a90fea20bc3f84e05815602a442287270fe9380e6ed88011bb63744541806900ca198431386290cce29dc3fc8a970bca2a1c3868811133a21e44d88a8f106620dc3aa87951c03210c1f783b914d537fe3fc8a969bfb1d843614dfb896e2a2a624cc49010937e60648df7900a298a6faccd7102137ce2f28bc09be303241964def84521b826f6c56d0d3537466e8867914fd23de4d188f69bd726dc4bcc9a312f137a619685930d8d379e3b687bc9bcb04041c6814a9a7f17b40648d3f102d378605380a506b60de46f04de38152029c1ad8369187e) (ReplayFast.packedGroup 6 0x3a0c04c868516a93a9615583b692d70ee475084488fc72d643ac8b530c0e012c0a581cf0fc6181c025814b19d61b6c5198447088625ac3a08291052607ac12982eb076d30b623186c692d727a4303804b0292052c0bf8443185a2d842238e9d19d62bf420a8a7513ce2d7c42c88e1178a0d8c48cc80515c523863cb84c904aa267c4d28ea5135e265c3b1876512d626544bd8e6319da087c1188495051207cc363846308ae11dc27a89190ac6266c3e688e1060d30b63ff80dd183f02d41dc475999d62bf45a98a3314ee27a4070875910122b8c3fd8b61183e0d8c409899d136623cc1a2821f185a3a9a737c3c103e60ca2616c73b01fe181c02580fb05220a3c187820b0132006c2598e6e983f1cec3fd8b6119d62bf44048ae301c2307c55483611026267c4ce89af136623a44798345043e30b45198e3b9c76042c734c1a70771307e4048ae30e76181c02587fb16c20d8c409899f133a26bc4d988e911e60d1410f8291051e111c0f98c1f029930b61e0844118591d666758a330eb239a4753cb6307a2113471d81a1021539a63ac8b5301fe1f8e5b1804b0c0e28cc53b89e907a2112c226830f062a075404c8077096615cc27a847b191614e441c475996a61d643f14c2d865207cc14547e396c60f446758e3b16aa28cc0858685034e30b41dd475999d61b6c5a98a3313d2181c02580fb1cd22d7c18d874105260a440f5801b04a612bc17582f309f213ec68e87e30eb22d72616ca3314ee27a45ae8b55054627cc616862e9cd32d4c30380ff19d62bf47348b61146629dc4f48b6307a2201441483b715c60d8c40989a5132e25ec5ae8ced05560aa415184950132170c2af8e6b0ea93a964cf89a5135e265c4b5899512f61b143e586e103e60be4751c21f051139a67348b529d1f12547474e738b0607647394ea1833e05dc0ef4e9f9ade0d5a74ec04b03b6185c0a54e9b893e17744bac9750dc53a665b08b530b9a2eb42f08aa9009621c274bccc102453a5624f85dd1c293a4e3c68b5e9d23213c5b14e8f8ac613d2746c7cb03e60be41444ceb99d63a2e7338b609d133a142254e87889a3a161e88b629d071a0c5aa4e698e8618147344e818b9a176c2ef8b57167e39fe42a8e7d8e86209a734c849104d33ae1c58351047208f46718a3314ee27a44078ceb0b9a39a45a98bad0bba178459f8aa901f2012c69481db0036053404c84ad0aee13ec13984491cdb0f2c1e780dc9cd317345198a7713d2040408481071552026400d85f309722d5c33f85c299d733ac5a9838b06a209045ad821f1cd22cfc3848811134a265c4bd8e6d0f2a1b82736c38b06a2087c1208b5b101e1b8451989e907160d4411c8ce3020e006c53b823d021202641208b5b0f2e2d7c5ae831b0a1e39b43aa8e7b8ed61db44064e6999d62d4c5198a7707160d4411e8ce3021202644f48239020e006c25c824116b639a437e8b5908fe11842868b549cd30e2c1a8824116b633ac5a9880f043e20444d2899712f61b843ca8e689ceb143c2304e69946629dc1c58351047a338c084809913d208e41208b5b0f2e2d7c5ae831b0e8215e473687f50fe221343b5880c99d70e2c1a8824116b608e411e8ce3146629dc4f48e690f2a1e5c5af8b5d063639b45718ceb0e122cfc73a8e7b1a8e2aa2675c38b06a209045ad821f102226944cb897b1cf633ac59f4e7b8716338c1a88e690f2a09045ad879716be0c6c07087411cf239dc5ab4e7990ae160c3fa4e77933a26cc4a28d7a9ceb1d041c58ce306a208f411c831b1cda03e40258d2900360a4c04c84ad0f0215e427b82a308fe086a736c3cb17ba11241db81a702ee0a8c04c8e6b00ee1dbc3aa4e6987160d441208b5b047208f467180e1146629dc4f48e6d0df22eec37e870906362d6459f880915c639a46e38d47155203e40258d2900360264256847f0af213da734ca7713d219ac7348b5703b2215c2c18e738efe1fda738c4ad1cdf11fc27c4e6d86a2087c65588109cd71414287807700360f3c0aa83b89cd329dc4f486670cd62d5c5aa8857089a0f3c1e680770b02191435c478d909a2d8a3c0c3bf076e05ec5fe477f8f021dfa3c5c78b00ea1e32733c7f916c539961b983631656100457e491d93562472731c7970dc121264248b629cc309041a84e5f8e2236fa72ec24706b1396e384849f102237142dc4e59881a30c232fcc230651197632f865d00ed395e32c865b00ed3956334869f1ca715042d94e5180e601d41f34e4f8b9e165a6b3c6fd1026359663386e29a53102407e83529a4314d42c24cdb807a336a49ec9ab111d248622e8516910b1b7c69086c2905f2a6c14bcdcd152e2a1c14b8a8b110a1be4386882f152522166e68a9714fe191c541892d0c9a29dc2d68bad0156029431c8d711c3e22144ce846308e6187c4d98a7309ea2514450c4951ac922164968a7f0c9a29dc2d68dcd0c8e2eb45418a970c7235c470f899f13422674231847508e611b44d789a3136624f44748961128a166433580bb14e6044c5458a0f0156029c052809b138a16cc2da869b0d3a125407080af0a82063c0b584f7028612a4398835b123e248452f89ad1336221445088bd00c603340e28c3f83f621e61e18328852f24b453f864d14ee16b46e68647175a2a0c54b8a87141e026c4e286390dfa34a430f8113052e365c70f899f134a)) (q (ReplayFast.packedGroup 6 0x9cc3e78761076e1d541558e6b0dee3a1e22f84c0985f1e5c5ad8b5d0f2a399c5b080c5167e17bc40889a1134625842b68a3314ee27a461781b508920c3c13986f7097e12f41db8e8701313a0e74183b8985f28cc53b89e90d3e1a84333863916aa18bc3188c2f0f01222e031895b11153a1e1dc82ab1d07056c00d4c5b879620324a2c6af0fed22c63f785350fe9223e4ca899712c51d660d284508393013c1df8ec5052503163ac83a116c20e7c554839715c633ac57e8255082a13241ad8c5b01d2178440b899d1366251447983431462279c53a89a712ce22c41fd83fd1b8219ac3398085112a223c4c589ab117e21ec0248121024603140e44e6f94ee3302736c1d9089d316e7428c5b16a5398e33c85c29c7712dc6af486790ce001a660ceaf089d32863f18b5890d30c1c031886911bd316e5b18c1f96aa28cc53b89e916ba0edc15482a31d0627cc3178c2f0c61238616c82d70681228615483b68eb333ac57e88e110122b8c4508aa906c2307c3ac87fb16c2316c66081b51d0d316e264825514ea28c44f388a115521d644708c1f0ff62d842f08ceb15fa20245718361102e269c4b388b101d2267c4d788e90e7626744d988f3068a087c14781f306520f0422681b50246012443d89ab111e0d0c16e8ca1061e28cc53b8e3b07fa074c62d4ca199d62bf4470880915c6228455483610eb203a439d8c1f089611441e081b5194233043fd8b609983178440b8cc11d7922864f48c1f1cda2d5c0258ceb15fa23844048ae30e761d642d68a3314ee1fec5b08e6306c6205c4cf899d135e26cc47489451cde0c3c18a8ec91d3a07540e780770132121c2b988a109ed3a762268ebf1d330f0405d832a9cdf112c73782929d03118c3614e6d809639b474e4e63809627a45d68e6d1d31238660f8ceb15fa1d6453b89e911c22aa40748e6305f20c6c18a8b5f1cce2d842f0836d102e26944ce8997136626544798e8116b61cc471d8ea31d631f2c5b1876107a2395c41c4ea38f2a3aec3784e819d622d82731cceb15fa1d644708aa901d2307c225845107820f2c0da8ae306c2398c5b085e1102e267c4ce89a7135e26cc4b388e911e622c419483451d7a07cc7514e6399d62bf4554844b07962b8c1b08451036a0f341e080e914ee27a43a18e81104e328430a80411d42048c1df88b11d8a259c14588f91d75238660f8ceb15fa1d642d688e106360c3c5af8eb71d923a7474c8e6316b61cc4760844d07960f444064e6396c220444d2899712f629d44f38a311cc633b425284a3184238ea764cc1f1d6e012c3ac89e901c238ec736c61703b60534736844c9d6f1d0c30d882691c3012c60f8ceb15fa1d642d6841513d2112c22883c107960f340e781db15c6238475b8b611d320d8c408899f134a26bc4cb88e912f60ca40f9829305121cc43a0821f16b6398c5af4eb78e863ada470c04b16b22bf45198a7513ce27a40988111002a086c14987310e861d045ad8b61175a2d7c47088109d8f02d40bc80dc9d8b07b410d4ebf8096050a754c1b5089132ce0f783b6983f33ac57e875910923b243ac8ea91d8a3afc4248b610b5a3a6440889a5132e25ec18d8b5f0882111c18a830f146629dc4f4804b1d3a050c5ab885916ba3b1c10f8e6316b608ec60f84b10dde1ec404c8b5513e6057c6594c1f983e006a763cb61102219ac4ce89b3128a3b1c5ad8e290de93b2e025861b02953b265548ea781d23a9a763c9a1134626dc4d2899712f633ac57e866b1d4e1e5c731833f10853286149829103e6087c1948ca106893b167428ebf1d5233ac57e87590b5a11240da884916c23a6440889a712ce22c475e82911d26087c408899d136623cc4d2899712f6398c5ad823f1d822aa40748ec386da0d12760ca3314ee073c04c84b516ba1ec43774ebf99d62bf43ac874316c216b47548e99102226944cb897b0e822d7c3988b5b14ea279c5188ced1cc612942518c211d4d3af6020804b155203a41b681229d73012c27e4e6d816639b275bc04b05260a443ff8eb69d0327a474087ff1552012c14982911d6f07ac10d82cd05820eda754c0e10eb22124753ce911c772d842d68b57175a19ac4b5cdc710211d666758afd16a61d645ad84b70e6225ac40487fb0dea2b8c5b0821f047e0d8c409899d136623cc1a280e11d5125ae5a9875916b612dc53b896b1c76171c2e586070bfe3a9c1878e829d4f112c22883cf034a077a71dcb5312d629dc519875916b61cc467584b713d238ec1878eb91d4d38ee25b87310896114475b83cb079e0f340d0810b03be00542ff821b0b860a2c33f823f013125ae5a9875916b612dc4b5830f1d5225ac220830f16a61d645ad8731096e33ac5198eb91c753aee10f83449d7328cc53b8607009603fc27d80990aa2170a4b5cb530eb22d6c5198a7712d63ade39884b70c0e012c14884fb047e171c2e180ff0aa202623acc7e30eb13ad611786e08fc720045b1475996a61f8c3ac8eab16c23ac4759cb5f06363a22758caa919d62bf41b68a7713d21e5c40989a5132e26545b183d10896113417c83150f961d8441c8e571d5f3a841dc4eab8e86181441347598fc61d645a9884916c23aac7494ead8ae22f8e5f180849d5733ac57e8aa906da204c4d2899712f633b424a8eab12d729dc5b183d1109e25aa755c30f1d53172c741ca3314ee) (ReplayFast.packedGroup 6 0x9423c4477804a11da2b7c0a30add011e00f8046808b007c0224571814615c2024c01f0091033601080cc9ce70b047624ca181523282690c0ab1a4133f638f8cfc9b731cbc6dc4c8b805a322a2c5c0ab0b15131e01f84c6898300fc26044c5807e1312261c03f0985123e016848e80a300e4028458d815616322c2c0ab0b09162605585888b0f02ac2c340db8052036a06ec02901b90c7e054831e863b02a418e41dd814e07720f1c0a703c5013601c804c809f00e402741df814e077a618c03f1861042e01d810a821b00ec086410f8076043a128c03d04a1092e01e824a822300ec088448b805a122a06fc02901bd0c860548320843b00ac10e41e1814e0782127c03d049d094e01e8252849b00f41264491805a1242246c02d0919124e0168492843700ac10d42178056085a10cc02b0431085601582149cdf029c7504e6580523b1a490c52b124134760168d1c99d717846e04ca1857e0c82619c1c306e210825ddc1890cca268e03a83ec9343012c0a546af897e1bda062c6af018a28cc53b8403080a02645b18a7713d22d745aa87b10a221d543af8bdf076a194c31a46af8d5e03145198a770806101404c8b6316ba2d543d4876d0a221d524bdc1d508a524662af85510fe91f8e3f785530fed1abe7338b610d5e2d5c5ad80c516be1e5c5198a770806101404c83ef16c61f8c4db89a313422f2473289188fc7210c3338b5d16aa1444323862e8d5f2d6c5af8e6716c203142008afd07de2d8c3f186af16b123ce28887b10ea9212602584fa8f1b14442b046af8f2e1bf44028ae306c6204c4d289a1133a265c4d189b312f626dc4798ced10860d0c24a86670cd603842e58b5283930d8460840c5818a212459f81c906362d7c38c870f19d507264248b3f17762d6c35780c519421e344248b3f17762d6c35780c50df228cc53b89e90742112c22887fb0ffe0f345ac870f16be30cc0cf81cf039132865b087191cde2d7a5ddc0c50e121bfc67548499d0a29dc3578bbb0f1a031437c884916c23284737c7a716b932865af870d194121261d0844d104e3adc30a8eae8f1b1e34748884916c203147378b5e9983012c0a64bbb9d0a3a9c5ad80c50df229dc4f48e8316c22eec37e831b16b2113c739844b073e3302741c3a108960c6c75946af818a1be47498e83167e3a245ad86af16c21c643898b5f16b20c6c74e46af967e1be453b83a10ff6209c5ac86ef0e1e2d7c18d87ef0fea1144357854f1a413a2606286f914ee27a438287090dfe2d7c5b08b5906361fbc1d0877f079e112a741ce85018a1be45198a7713d23a2418d8e831d672d7c0628b5b17761bec675cceb16c13a2674980c50df228cc53b89e908960e845b08e831d113ac63a886349d2703144248b611d622cfc38c8e929d633a1475848eb934623aa758cea7018a27a451986f914ee3a0e378823f1d053a9e4248b61018a1e345dd4ea382ee113274ec7ef0efa2d8a744c6f916b62eec37e87ef16ba1dac5ac4e838de21bbc65984b509623a0a737c8590e1a20045ac4ceb8ff62d62474c19f077110f60d583b8818b10f453b89e911d20e7c0628b5f06362d8c1e8844f198207646758b5c932b160435c42718ede1dc403b40c59cce2d840628b3f11d20e7c55485f5072e2b8c6a389a5132e265421e8a7713d209c45b183d11d4e2d5c5ae8ceb03b2196c227883905f21d843e54ceb97be20e472b8c5b85460eda138c8e9073e10f43ca879716b62d745b18c5b050a09c43784c5b87a229dc4f4844f1cde07645ef875710720a8c72b48e9887a3acc75e8b571cce2d8421e8ceb15fa29dc4f48ec115c60d8c40989a5132e26544748c5b05f20c547584c5b887a3a22474cec115c63af45ab843d14ee27a45ae88e9062a2d8c1e88e57089a20e40ec8bde91d31e5c5ad8ceb15fa399c5b08363102626744d988f3133e26bc474843d018a112c75183d116a63a743928c5a9d8320145b14ebd887a3af4759493d927a021275ece6716c2031459f85ef102226944cb8995087a15b475e87cd05f23a2275ece6716c2031459f85ef102226944cb89950ada1a4421e8a7713d21e545ae8e8905f20c543e787610eaa2d8c1e88839089a060c29689f30cc13aee16282ae9d4f1a4453b856d0f9a0be45b183d119813a8e5198a7713d2112c22883c103b60ca4554804f03e603a475d82889d0f199c735c5630d3d10f621e8e92985f1b741a04c1f85c20b7c1a0443d99d62bf47338c2f073e2aa421e8ea716a510f67338c2f087a3a443df8c1f10b130be7338b61018a2cfc7518b530bba20444d289a1132e268c4ca8961185e3a445b085dd0f7e2d5c42c856d0cd60f443e6869f05f23aa2617ce9116ba1e5c5ad87951cce2d840628b3f1d462d4c2ee88111342268c4b089a5132e265461787bf146629dc4f48b5710b215b433583d10d3e06d422482f9062a1f3c3b083b70eaa0aac3778e6b1d0d3a8e5b183d1183d3a0e74180989d3b28cc53b89e90f2a1e5c5ad86ef0de212fc25e823f0476026400d868103a6056c08281b2985f399c5b080c5167e2d8c1e8884f16ae17bc2b68811134a26844cb89a3132a258461787cd05f211240da869f0cd6307c5a94c2f9cce2d840628b3f0bde20444d089a312c226944cb89950ada0f445198a7713d21e543cb8b5b16ba30bc5a9866b0d3e06d422482f9062a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e6610f8d3c9f2f010c2694f95835618d27c9c1c51f23222445f4f8f8d3e147c34e4f8d84921bda7c5c24306a13e260bc80b501b53e0e7c188149f0f201c5cb4f8595f221345854f83934e25947734f81843e3dfe4d28c050dc93df62e685e5175a3bf455c4f7b8be620527bcc4071ee13dde38582291eeb2fac4094f738a5216127b8ca63001e004c00889829edf3bec3704f6d96b61e5c5af4f6b8e021b1a7b4c01112993d9e008899a9ecb17cc6a34c8f991e275a7b1c0af0b693146010801f18a204827b0c10102913d7e0e28e549ebb182477e4f5b818616627acc0f31eaf19cc2da4f558a9216ca7a9c47511213d46578879715d93d3e0e18a9e9e9b179449e8bd31e1237542cb847508da220c06088669e9711cc2694f498e52337a7a3c4731c3d3d162f2893d17a63c246ea80c7017e220c23488669e8712dc2e54f41896e1bda79fcf091e0d23be4778cbf18fa23b46b080c90bce010c2398dbd18de1a6426b4f3d83de0ab279dc0cb0186220c44388651e7321fc1118f37808e09924a1c9430b313cd60808d449e673cc412385cb0d063c5a6a2c6071a893cc612384bf1e2d3cbe04e80a104d13cb616d82df04c53ca62f28815133e31d47944f2b927a2f4c4418f0908ea167a794c93d11262f4c4418f0908d2001c793c0c31ba911a623485969dc30d0c60f8ee101e93c962f288149e471e5c59a4f21819230cc66a832a9e3f0a843ab4f1d8376108278dc0cb06553c660d2844e9e2f004c007803c9e2b1d8c2b587c89e271dcc5474f1183fe1b22787c55712413c363d386ee9e1714743504f098c7a18ec5fb4ef98c763be2783c5e71a953c163b08d9a930f1d9c03189869e07040462a4f01951229144484eff8bfa3bf608085c49df7089c1118bd49df3159c34d4ef78efa1fb277ac305083d3bce08083529de30ddc40a4d2b9a562672777ceef16ae17445a24eef8b9e175c59f4eed9b822c2a775c7210ddd3ba62a785849dcf028c04f869e9dcb29fc009800f0022248a771c46d09513b8645488929dbf071476ec86b117d3b6e31d84750b2d3b6676c837d06e62af276ccac306ee2b7a76bced706d60ddc56d4ed7957a0d8c55f4ed596ea3b4e3358b649da315442ad84fa9d9f0aac3c04ecd8ad615944484ecb9d962afc1c08aa09d970db41b58a9c9d930bbc17981f09d8f091437b4ec5855609c43ab4ec184e21d5275ec0970aae1d7c50f82ac9d6f1ca43774eb38ab6155c2304eaf807e00ec2e34ea78ab6131a750c1ab02c53a76049868a9d27157c3dd868981261a32343c689012a1a1a748c091011a1a32744c7d70fbe1d52739c1af021937662da8dd9068933b66768e730bde17d45574e73968a17cc5534ced97162ae42f88b4e99431c4438d8b9480a302940284a57970617cc5584a53955a03a45804a4394862d9c2f08aae944f20c43258a26949f041c1a94a4b863e0b2c523c2bf0ead290e2ec85f3155528fe4d585d9141928ee5748ae50bb22bca51bc07302c528ce01f803d0ded28be3aa8a1f0f2508560f6821494571c6c4094a278c4e193c50f80769447144c2304a1f8eaa0b143af4a1b83860dec21342158582085250bc1fd0d89284637d8cec8037281400d4a0d93da28424dfc9e9137d26ce4f089b2935f27644d749ad941a26b24d5c9f51355266e504899a932f28044cb498b93ca262a4c1c9d51305259e4e6896692b727f44ad495393f2254a4a6c9d1129924ce4ee8932924727c449149c9880232d204cc9c9013124564e489149227271c4894039804e00e2017c9c1005d241e00e8906942700ac73949c385c63282028c02700a10136013804c809f009c0274047813a011a022c09d0089012604e8048808f00c4023404580620112024c031009102664e180988027004c04c401180220262007c00f0131006e527801a942328dc00d49bf9466006a4d9ca2b003526be511801a935b295c00d49ab947e006a4cdca530035265e525801a931728bc00d4983943e006a4b3ca170035256e523801a92a7290c00d494d9436006a499ca270035248e51d801a922b284c00d49139422006a047c08f00350236046801a807f00fc00d403d807a006a01cc039003500be017801a920f26fc00d40918122006a01dc03b0035018e483806291cb241c47248d3920e234a042c95b010922264c5888890d7262c43549119316248a440c98b1101001e4cd80069193266c46448a9933622a2451c99b114521fe4cd887e91b726b44c148cb935a254a463c9ad126523164d688c6918726ac46d48c19356232a452c9ab114911664d78458912f26bc44b40b1935e02c244ac9b311292236488888c91672444459489b92ce226a44ec967129907a64cb81e888b3244c22c489b922a11620f4c8c503d1225e46181e8912b23040f440b1913602c2446c89d0161021644b8084911322540424063911a018a443c88700c521ae4448062800f21ac0034e5b8bba396a69ac6ff1a6930860198c2097f700d45fd4d3f86f234fa720c0131c81360e1b88d829cb300fc72c4e85874a3b2a694c38d1a513a0e38089b099bb213c66e4c8f86c6323a65bc5d9196d03d601980f48613028418441c5813e07120e3c09f038d0c1e05083068407008c101420580460812079c03301e508d601a8234846700d411944a7806e129a255c037095512a601b84a888f3) (ReplayFast.packedGroup 6 0x427a863c6670b89431603789e107ea2762861c11f036a1ada85fc00d0016002485f50c18e7a414271fc5eb1c7d01be006800b001201bc50490bf8ff226b2477c0c911dd42f6429873d104d42ee0ff8717186d01be006800b001201bc85cc9d5216f20144d650b584961bc2415c24b0ded01be4ec800d0016002403789ad001a002c004894d105607fc38a83631026267c6628ccd20c20cb41948171082a271c00e82bd078e240444585250d8d42ce1db82eb055d03961fe80e5068542c6238851f099d42be1cf9004a15320546e2cdc50b6d414601680270b0617fc27e406f93b20d8c4ee800d001600244d683d100de259c8548a05109a200c4f485ed01924144856c6391ba9133609284cd0ae141468288838a15700340058009124542a6004800b001a26b420a909f06c60024005800d135a340c409899f199a31d40648ff9065a0ae4853c0c90bda271c00e8d3f0b3605d429190a5878e3c1643588fe9a071c34415406f93b20d8c006800b00120e7c853801b00de2f14415c80113f101be006800b00120e7c853801b214a27d44ee83d113b20d8c40789c700da01ac0148027003a00ac4d2899d134e389c6028be71a4625944158143029206d40e785cd00de0be421b830f07720edc15780991002059429f851113f21c34681828f1e0a256c3a2879719ca1b7c30389ed0cd6128c61085b49e0b1cc43d889e51e0a1d52681c2f9005a009c006800b001209cc12987b10eaa1d843e785630ada262c25a84f680df00340058009214e006c4fa89dd07a22764036806b004e01bc01582890526087c1a083ef07720edc0b282eb055e026412985110e621ec437589e50b1a340c2b050a793ba0f44013800b00560c6c82c887505121cac201825290eb213443a482b934e25944ce8be7073e42944fa89dd07a227641b1806d00d600b4013800d0016002401580e106860d141f7821f07720edc14481a705c60c6c0888165055e026400d86830a2218bc31c864d13d2179441581b502621a842b1856d131612cc27a482b87a220ac22650a593ba0f4401480270012213c0ed9005089a050c30184050221428e2e9881497ab125c5ea50a180120034005909f900626fa84ec9a91029401601480272009426e61e84a8a13300a4013842d0852050a84bc0f10b6942560af86370ea60efa849c049024132ae114836b195628aa82bc0e10202415a848c3791ff133e63ce8cf8a11f1e743398842a11b174c2cc416d884a05b420f508b9a7e260a844c2fd183e1f32843c51d0a3e165a842d083084205bc0b58598a10705d40b88598a103181c2e2507f934e25944d28e270f9a1074350507d8286273283dc2fd183e1f2a83cc00d001600244d64fe583b61adc35c86171fc941de11e840706ad41d63018cc7124541ce6bd89ec90f3080443c507185521d5a837c1b501c200a401385cd023605144e6506d89ee262a835c595065941a63d38f48a0cf0cb4360859ea0b3009c0159058a0cb160c27e5063896e27f2830c71503fe369e6d38812a0bf06c40d583baa0bb4134506505b836a050a82cc31b0525415e7fb89eca0ab1bbc37a87af049523be0ff88ef0659414e036802700560a3c14982e5064141463b68a00a09f0c14131504d8052009c7b04db78baa03246db8dc0a097175470d50498eda1d52823c5cf1a97070c6a58d0b0d3941167ad820103f2410e065904188ea11b45f74c078b9e37046038f06a07f00a401381cf01fa050a81ec1a503c140ee3bb877500ed40e603980710f2140de2db8e350dc540d639e84fca067128c2528bd4a06317546b9502f82b218d2816c58309f540ae22d84c6a053160c35e50278baa352a604cc0911e940961dc82c3077d408e3e48c6110254086182871b0f99407e72f901d998a264280dc1a503b940665fc8b1aa02f2a0c008800f135540563188637031214b403b4bed83f22fb2809c1a7021540461a182dd0689403e05e832aa01b119c5f7500b8e76012c27c50098e2a204a803c011002600ea802c1db0299400e3d386f08bbf17d42ef8b70a003028c04e84d714e13ffe2c086bc9ffb0c643f94fd58cf23f527c3c8031f0d3fee32b864317013fe62f680c91a8e308e611832a9fef174c2da4ff58e1a2b3a7f9c6791df93fc638c8fef8bba20427f6c5d30b6a371440a4feb819204827f4c0c3000d3f9e0ed86b69fcb15342c34fe389b6116c2464899913219da4f8c64713e13f8622f855509813f7e49a856e9fbb1a0433f8f169fb700c401a8a4103fe09923c4c0a301421f323c3c7870f113f6679781ff15093f4e0ed838d089920c67e980a7015620c435e4fd783b6180c6f24fd599ba191c7e8863103a6058c05b8cc69fa7029c05586ba9fa3191c33c86b69f9f15bc7e6c06312713f2e1968bf597ea220a7e4c4750ec63c427e3c37706de2cea7e2c5ff17b50dee1bd8fc3838610927bcc4091ef13f063038efc9f7f1d943e54fbd83ea3d127ddc2230dc13ee622e852b09193ede24f84ce924f249c2674fb58ad614943e44fb3892e16ca7d8c1c102e61a727d7c0af01e93eb67c881c69f573bfc53c4fa981463b32493cd23124d3e9e0a4814b02fe07827d2c3571f47087c6724fa191da30145084d1f8d3e038468f4f9f8aaa145a7cacf950c5d3e762b5869a9dbb1a7434d818f038a15ac76e4f9b8bae15b46f6816f0d3d)) (q (ReplayFast.packedGroup 6 0xa144cd8815133a31ac5f38d2310860d042d987950dba125437989fca1bf43840d190c5139a009c01481ad028a437c0a150e180de05a410290c5139a01ac0148027001207840888411028a050c17382f121bf437441090db840a05a486d50dd8b9a08144f6816913ea19ac03789e113b20fd486289cd06ba0c8c013800d00160024015861b13360ea440a828d133a1cc46358be71a46256c42183410dba16ca86dd0cb0c3943562b687cc922327640b490c5139a01bc4f0835d00d600a4013834301c224440a250c987860ca4837c2b3083d2236061888c922306d40f081a309a3067c850420593ba00340058009122208140af8922840b01bc4f089d906ba43144e68169122203fc83a89e9001a002c004906f0c12266c2e689f5102a267c6668f1b135221dc4d38965133a2f9c4d28d6118ea181c4f2818d0b5a0c8c014802721920fbc0d881a306860d040a183a904aa248c31886391e4e08141e184d0a19301bc4f089d907720f041fa806f218a27340b4891101fe41d44f489e113b20d74006800b001241bc304899b0b9a27d440a899f199a0cac0618329135221dc4ce8be7031a16b44e3801d21420d0c20f81b501ea0acc1028f09114d428603789e113b20d74006800b001210841e090d4a0df01bc86289cd02d2244407f806b004e00a4837507580d600a401385fd20df051481e85c49223003400580091222362e86489be922301bc4f089d907ea05a44fa806b03c216b486289cd06ba0c8c0148027001a002c00490bf1336179440a899f134a26744d389a9198a31d46668d6117ce259443b8f1b06860d0407081450286181c1d489e504aa26b440089f908e61c4c61b859b064e0804061842103761342462c2a9077d22062e084f489a3271c4e0801d01ea229c4558f0917ee220448885671df211bc234804510ce13441178547095508160b489f500de27844ec835d084206ec20f85ad218a27341918029004e0034005800901c241bc0a281430c12181c2fe83a9133627944f48255102a3c9c4cf899d01ea33345f388a706520d0446282b303ce362c7a3820482d30024005800d135a0024006800b02d2283483a8679124541d603789e113b20fd486289cd21420024006800b02d22834301835d20ea03841a188fb1352170c86d895b0ff2266c40990d917921be44c590511409436e25b89e521b21fe450450d98bd2205286bc2eb0ead41d686289cd00120034005816920ea283286ac3b9126542c6154875ea1130bd42084169801a002c00489ad0ff205a2832c2af07793e461ae83f301e20d0a78dc3c51e35362e17c821f004e00ac37c825d051a2742681c81511bb32ec2104169a18a27340b4861713ca432c4f4800d001600244cd85d313b21a4403789e106ba271c4e083f5102a267c4ce89a918ea2f9c6918877068642140788c0f11ba108420f81c711c23e4246ec9d90ba601bc4f0835d102a26746918c0f0012002c006899f17ce31d41fa89a910ee42141a180f1135a33144e389c1003a0f0c46e8bd317ee11bc2cd8327100227e43898c36981f19cc24d85b291bb01bc4f083c30012002c00689d906ba174c40a899f133a31ac5f38c7507ea26a443b9085068603c44d680ef068226946b090c5138e270400e88e1183e08ac2128843038e16c445c88bb100221945fb89f908d21c4c8584169801a002c004816913f2225640089ac82d30c8c03790c5139a16b486783a921960034005800913361afc4068c0f219627a42e989d900de27841ae89c71382007440a899f134a26746628ccd1c4e05a4194832d07860f1406186c708ea11b4445888711ba001c44a847313c922565f389d900de27841ae806d004e003400580090056360400d8d030ac6422414c8895043e08bc4fe87310de20a3417483209a0700b4013800d0016002427a84fd092a1cc44ad822f1acd303e006800b0012340c3898a051b02262a0b4c9d900de27841ae90cb13d2174c40a899f03f208044d28d6118ea331412a8691218a271c4e0801d02d228146c089e508e6303c6a4859b0a4e032c061888710fe001c0228d8a9b0300b4013874120c905a64ec806f13c20d742e98815133e07e4100899d1a462f9c4d28c051c4e33144d489c713820034005801d001236044ad8c4f21aa1b0c83d847508da38641f9889317a6001c5fb80c31e4e03bc0b4888ca1ab08044cf8c75138e007486a4d8193b201bc4f0835d0ba620544cf81f9040231d44e3801d1b02435636087630b2e166c06590d390d6255431f4d8180de27844ec835d0ba620544ce8d2317ce2694713899f198a271c4e0802d004e0034005801d00123524361907b131611b439884fd09f2158c24a90230b6e16cc2a580ef1b01434685089aca19f00a40138009029205340d08110a19b00b401485aaa18b00340058009135a01bc4f089d907ea20044fc89d9100627a4064806f13c20d74006800b001242fc4cd90c513ea37744cf8ccd065a07fc4e889a910ee26745f389a51ac217b419181130756009c015834306820384074821f141a0a3c14486f905f2109408c89230cf2331c2e585ff092a3d2c4f250cb801a002c00490c9900626b2862c00d0016002485f899b13b20c8c0378113075627841ae8027005617cc0e18d47133a269c4d48be7197e21dc4d690c50682109410f82f90512253412d81250192) (ReplayFast.packedGroup 6 0x340058009217e266c40a89a910ee269c65f899d1a4627844fa8c3301c243e48394c3393ea2784037806b0052009c1a983ef081a30cc0f0907ca1f301bc006800b0012038408090cf12cd134e0e1811e88d3003400580092172364c006800b001242fc4cd86f9103226946b08ca7133e333463a8cc521ca27e486589e913c2270400e90f9140a43f44e887410e5627944ad84730d8630dc15d81f92206030c06480cb09a61484293846909ae219443d804489a7271c4e0801d17ee220c43e8865008a1264269510398ea166a87ec6f921ca27e4006800b001207fc87d898b0e52256c7b584751e7711b487289f903fe271c4e0801d065a30fc0648f3aa1f743946aa89f8a1f3364c006800b001242fc4cd86f91032267469189a5194e43944fc89e100de1efc87c894d0e8e07fc1828263132e24cc10f8351081a102c04c87b121f943e63df8d93001a002c00490bf13361be440c89a5180a01bc87c895b21f60d448728fa313f143ee006800900161efc87c895b134a301487289f900da009c01590e71f460a2287cc06f00da009c01590f8a1ef364c87289f900de20646cb871513fa39844e850f580de01ac09881e103460d4a6c9c009001a002c6c990d0a1e343c403750f3880224ca878c609209940de87289f90dfe01bc1a9835101c2040410f89ed093e40da6c9cd9321df42fc50450998f521d527d2cce50035364e7d2835b21ca27e403780270056365c4fe909913a209046c9828ea13343946c789f89f4b0034005800921ee42644fa90ef139a267469189a5180a0d6c0378029001a002c004802b21e20cdc4c1837713a243fc006800b001226b40068009001601bc730895b10ea006c7d2810120ae19ac4f64fa5a1ca27e47d2806ea1e300340058009214226b2877c00d001600248775099933a348c407858f06b60034005800921e6281484c895b21ea43c44d950f5801a002c00490f4a0db26a443b89a5180a01bc0168027001a002c004802b05260a3c17c8311043e1b8c24a905b06a6040407e89ed0132127c2bd906ca0b701bc014802707de0d3c82d8422a1330d6c0378027005642644f0837d13a21cac120828ea1330d6c03790fb080e102404c87ad213227443959058a13301bc203840901320d6c014802b06ee0e044ea89cd21fa0cdc1a79098a1f701bc1ad800d0016002488150f39a460d6c037800d0016002487989fd21f6440e730894d06ee42e287dc7bf21f6440603790ff8802277287ec06f06aa1bdc0708495097e16dc4f650fb86b601bc0368027005627841be89d121f3090473090e7051143ce006800b001243cc87bc9e121eb0dcc85c50f3901e163c1ad800d00160024878cd3712ce43be1bc90b89a6f01bc0138fd7200a185c69b50ed8c2e4012875c62f21d3157c3aa50e785ce0c82872c00d0016002444a50e3871a43860808ce2a1bf04043018cc6a1bb077435d50db85e20932867c1c3218b032408f50af843e0d62850c3d113b942763cb86e49c27338c4ee4d3793ca00a401389ed0c42187424f81db1c2616da65bc7970f9528fe2e6800d001600244f68a3f0bc242bc4e649d985ba27625eac1e70651276616b841e922331d46de490d83863744410c6a10a8615c2309c80513a913463e38426849f17546e04205938e270400e86e30dc215245e98bf708ea1b0c2938597023a1672037c06f13aa05a6006800b001242da037c06f13c227641fa824f09a205a44de8877122105a612790c5139a009c01489d9040a27b403789e106ba0fd4268834301c205140da8f91219e05a44fa866b138e2704006800b003a00244218c1f122226b4485890d100623ac4a48cbd12ca27a465b85cf1412395434e83a517a6253461f8f0889a3093c84e820513da05a44fa866b00de27844ec83f5218a27340358029004e0034005800911f223dc44e890b135a200c4f485cf0b6a03842688144849f08144f6816913ea19ac03789e113b20fd486289cd06ba271c4e08029004e00742e6824f104232dc50486130c3627a44f28bd511ea23e447b8c75199a22744b2890b136e42142da8c0f1df2432442180e101e22fdc0a18bd3036a34da5eac9d902d243144e6806f13c2093c84e83f506ba01ac0148027068603840a181b503c2067c5ea89bd10ee42825eac06f02d201ac1278029218a273401389d9040a27b44f0835d07ea0d0c070814303c2067c0da80ef06823e444fa8821196e282430d89e50b9a427433589c713820034005801d0012210c4998c1f077242841e0890b11d625241948c0f0b66079c5ea4821a13a01bc4f089d907ea05a486289cd06ba01ac0148027133a26a45f38877068603840a184d1836a13440f0424f8b9a08144f6816913ea19ac03789e113b20fd41ae8323001a002c004824f1042266c1d48815133a31ac5f38d2310860d043ca85b321b6125436e90dd13fa0a14379424f8b9a08144f6816913ea19ac03789e113b20fd486289cd06ba002c10f834111f223dc47d889d136e26a44218cb70f2a28242d983a5104a1254377824ea13b01bc4f089d907ea43144e6835d0052009c006800b0012438404981ad034605140a185cd21be087c1258341074a23ec84e899aa1bf43840d190c5139a009c01481ad028a17340a1809300de27840b4820513da27641fa89f50cd60d74036800d0016002486f831d074a))) (q (q (ReplayFast.packedGroup 6 0x10c4f690e513f200340058009129a1c046cb89a5180a26746918c4f133e33144d38d93138e270400e85b71ace039c07182271df62f4c236889b118e1b0c28d84fe80d70034004800b12ce010c4f6894d064e00ac6c990e513f2260c1d680c913e224a4306898b0c2a01aa306c701093e11cc7cb406b9b260c9c4f0800d001600244a6898312ce03244f88991125200ac1d6804313da43944fc87010db6183400d830500d6158c3cb87cc80d701ac0168027001a13f427a8823098e3a9c04a90dc8c1b00b40138c33206905a632190cd0c1a183c40583ac808700340058009005601bc6c98327215605a44fa867921be42dc00680090016259c4a690e513f2260c1d687fd0c0227a42e285c30192038424a89f1115a25dc0908a1100862814860898a82d301bc006800b0012253419389e10056364c016802713ba1e5c5028169130634dc50483950ffa259c4f481c3019227c4456895f21f231bc4c586050b8a3a1c81a4d37a1ca27e4006800b001225340b4898303fe1a44380832713c200ac6c9806f101e365c83083ad133e26940809075198a333465389e919033dac87d89e58a4a3cea4eec00d0016002485b89dd215634dc341903700d61a44193903d21ca27e4006800b00122534380802b1b2601bc0148027130632040ff8395020241d40a2899b13d2181c6cb89e5133e331461b4d3793ba01bc87289f9001a002c004894d0e0200ac6c98d37206e0d2c2e5849509661b7c4f28c05134a20645048389072a1ff44c1896711de27a269bc06f001a002c00483270db600ac6c98d37012e09341ac81011c2534de36d800d00160024193802b1b2634dc709d0b7190134de037800d02023bf42e58607098532060058009001a260c03790e513f2253438089e112ce0eb43fe89e9019227c4456897721f242bc37049f1a1ca27e40ff8c80864f43944fc800d00160024015806f071e266c6cb899f18ea0e0c4c18d930716253483081ff0dfa0e344b38415064d11a607380e320650c9e6c9800d0016002464c89ad057a429c84f406da0a20932015c00d001600244d689dd001a002c00483270ff2266c87289f91b2620544ce8d2308d2269c65f89a5180a01bc036840119c627241e883b706a2069c175821f005639bc2268449109a0c7c00d824119ca256a015c009064e00ac03789f10bfe043470949f1864e213c00680090016259c40289830056364c0378d3722020d4c070880313d203244f890c29a6f01bc87f806f005a009c004835306a204342e0867f09ea026435382e508a111a6015832721da27d4193806f22020d4c070810120e500ae6c98029004e0034005800913ca00ac37c90bf133620644ce8d23219627a423489ed1a6e27d430e8fa5139a3edc0a44d37a19627a487289f913ca11cc006800b001242fc4cd8d9300561be440c899f18ea165c31c899d1a460c9c0378029004e416469b81db13fa050c82b8667135a248c850806f207e01ac0048fd302c618c27e9d0e500de10047308fd310ae1d3282cd0cb13d243944fc89e508e600340058009217e266c6c9802b0df220644cf8c750b36259c06490b888d3279486589e900561be4006800b001242fc4cd806f08d20d4c08089671f4b003400580091f4a42e2828c2f321ad3e9687289f908e6364c40c899f1aab31d46b94469a2020c9a015d0ef13ca0c9c6c990e513f201bc013800d00160024015871310322694602846913a20a3c1209059043e3e944ad446988d2279224cc56305f21fc2234c00d0016002423490d088cf119c36344699b2643944fc87131032267c66290e513f200340058009135a20146aa8982864f0034005800908d2279419390b888d32784006800b001242fc4cd84690932006c829894d1b2643944fc870d103226947138c0520b612548288a1120c6283282dc02d004e13dc2b190210f2a1e5c37789fca0a300340058009217e266c24c801b1b2643944fc870d10322694602899d1a4601bc24a8a110b6e27f407084b506a640dc4ee449989322772696c2f9083d1266234802d0052009c006800b001200ac24c8337130634b45068327131641444fa905b206e15e425984f6a0b700340058009217e266c86589e913c2364c03790f706a6269c65f90f8a06f01bc206840b01310c9e234800d0016002485f899b219627a44f08d9321ca27e4037802700561c4c2398819133e26a4662887721f6274414782410526256c17c8c372206032419389cd20b640da696c49900160024006802b00520cdc4c18469217e266c87289f9219627a46c9806f004e428c4cf899d198a348c83689e50e2643ec4e8828f0482256c24f8d2ca0db432c4f4800d0016002485f899b1b26428c4ce8d2308d201bc83684950b6e34b407089fd06a60d5412484b5081a0262836c5ad005a00a401384f709f2160c30f90f513ea050c7dbc0e11af534b66c990e513f201bc2db8d6701c234b2619d0e513f2158c2c189e508e63eda24cc3c120f2002c004800d100a260c23490bf133643944fc90cb13d227846c9806f138e2704013801d005620544cf89a5135233146668c0510ee30cc4258a010eda41f44f2871321f627441478241052627f410f82f90dc241b43d08d67083e30dc3d1896709320fe40fc8893201e001a83ec02d004e00342c1905109ee1fb42ae87a7098d30ce86589e91b26) (ReplayFast.packedGroup 6 0x32424f4c009198527960048c8893c300244f94077801201da4eec00917f927560048bde93a300245ff49cd8192070c0db81251e7e21f402449c7831205f41dd49c1a08a16624d8c7950ded24a638d870d129a084c4a948ed85820ab2412c0091049231e0c181de91370d8c32f8812904b1e543cb8a3312b5208e33a83f91085183623a846d17d9146e004803d007e1be437e895b08d31e9c37941bd85f606f41c48468837b1b1450b81bc81cf039c33a85b488d33bec5e98263056e2fda1c4c2271e5a1b821a4c0e70b6a064c08f42fb83fa06f60fa8bee813307fc196406f8b9a2052021c38b08023982016c1b7110500ae1bc80c9199a31d42cd84751ff20cb4841820121a500a60fc832c804f0e2c1ab401d9a66166a006c0c905f5002e39f8826801301bc006800b0012007401589d5004e0e241c3899b12ce17b440589be804f00ac4ea801d0b9a01bc0148027001a002c00487ff1016266c4f485ed0ba627347b08a0c805700742e6800d00160024016835b013228240de89cd0ffa27a40158043131627d480289e106de27446c0874320a506f60de89ed01322824006800b001217543fe89be837b0264504835b0b9a003400580090ffa43c44f489670056010c1ba8371131627d44e88e7f136502661ad85cd00de00a4013800d001600241b9837706f226cc4e889cd1ec228fa016c01d0b9a01bc0168029004e00340058009037a42fc4cd85e90bda17942e9898b139a27d45068101028a02644fe84b70b921a9c27a4099a1ca27e4006800b001242fc4cd801d037a17b44e6806f0b9a174c506904d0722253438a81ff1026267c66289f10b263daa021c06f001a002c00485e70b9e2734506839521e100ae2e6806f001a002c00485eb0ba241744e6401d94020024006800b21ca01bc015801d139a0e441ca8933008627f404c8349206e1ec437b86f1096a1554234874c81330024006800b21ca27e4037802b003a27341c38983072225341ca899b1b261c5440c899f1266331402189fd2156146c3b088f30c26183404c46138f6641c2306c06f003a273400680090016364c0158395133643944fc8391129a0e1c4c181ff1266057c1dc83c11931146e87289f90e2a26c2234c7550eda26b200ec00d001600244d6801d0c250c9e3b687a70ea90bfe0d3810c85c31cac670401d801a002c004801d21a1081629290a4803b43944fc802b1b2601bc006800b0012032400e89b3071e0e2c4cd894d0e2a07fc642401d819243944fc83230226010c4fe802b1b2600b4013800d0016002420a801d078606dc4768ccd1c4e329c484899f040a25341d682ff14360bec4fa898b0c2a1cb427e85630b060b8400d42fb88e631ec85d401d803a105401583230226095485f83ac85c343944fc81ff008627f46c983050e221f34131825b8f2a087c378401d808627f46c989d1040a267c4d38cbf00390816006800b001201bc01583931336364c40a401d93a2032487289f9138e00b4013800d001600740048ccd065a3c6c0fc910308ea11cc2368bf71316081443e8731141a012425b812509f2070c2ff89f480870024006800b00de00ac021838513060c9c4f0839313360e444b390cb13d243944fc8d9304aa365c4cf89a7197e333406481b71e36375488190e513f2271c00e847508e62fdc435887d12aa012409281c30c7d08164e389c1003a220c5fb886510fa038c84941b78786080419841698986172a035ce6b09e9010e02189ed001a002c004894d064e278487289f9005a009c03589f5037a163c0db82051336365c4cf89a5133a269c6628d611a4625940b489670c3e070c306898b04b616cc747869e84b7010c4f6806b0cd627d2102c04313da06f403589f5001a002c004894d064e27840158d9300de0e241ca898312ce03240e189f1115a251c4af8c6f131619ac015802d004e16cc34f84950ac613d441284f6837b0024006800b21a101ae006800b001201ac49141b7a1ca27e4380802b1b2601bc006800b0012235465389a5103228241c483951306259c06489f082d343944fc800d001600244a68701064e27840158d9300de0e541c3899b1306365c83081ff133e3dac61b8ccd13c901ae87289f9001a002c004894d0e020c9c4f0802b1b2601bc0b489e900d60e541c3899b1306365c83081ff133e26946628ccd194e3202035c04313da43944fc8691001a002c004894d0e020c9c4f0802b1b2601bc4b3806b0712266c6cb899f134a33146538d61180a146c0db86e10f2a06f43d1846903ea1b14131876105f20c145028c330fe6212c4d641bda1ca27e46c9832713c200340058009129a1c04015806f00d60e244cd8d97134a329c3488967036e097c02189ed180a1b8428d899d1a46313c4d48877134e32fc4cf8c75198a16d433a825b037a1e8c102425f85fe07f4131425b808627b487289f9001a002c004894d0e020c9c4f08d93138e270400e811f0246031c05f825b084a098c17081f52065096e87289f9138e270400e82ff05f6097c7a986c6836f146c02189ed21ca27e4006800b001225343808d97134a30144ce8d23189e26a443b89a7197e267c63a832713c2364c113822308d216d441181b7033a048c12d84249047089c111846921ca27e44e389c1003a2f4c81988cb017e16642cd811f08ea06f431f4469938e270400e84688a37)) (q (ReplayFast.packedGroup 6 0xd0c6cf80e10c42296c0748a7b0bfe17dc5398a770b9611cc6a484950f82133a310c5cd141e026c4e286030c2e183c53d8a7314ee03c40778fb31b5e2f4c0f3886682332a4c3868e430b9a20444d48877133a348c63589a5194e267c63a86bf109e29bc507809b067237e453d811907ee0fe431081130c2e183c5398a77022e3fdc23988930b3622a47b180f28c4329ec407903f1006188281fc70d0b9a20444ce8d23134a30143058a771fee03841f7883d0e1a203c1ac8353043e1b845458241207720141d641198b9a203c54988430f2a1e5c2d985b51516125437786f7043e090452f874d06fa0c1430b842504ce046452d4df98e1a390c2e68811133e31d430185ff0bee296c5398a7708e637e42cd4e438d7e0a5c05580a70112021c04586b500d229ec33c8ee49baf0da46eb837f1c8540de1b48dd706fe390c53d44d189a21a7a80ec2bb130d379e8488de6a02b08c47a250058a4e165a6f3cde714c53f761ac8a669f4b0adc20f4f6f80d229ea7a9c35904ee0d4a79dc811184a1b1a71ec161077938ce0b58e239f9a15c2708c9370ae137de3b68a9a9b9f211454d4cfd82c218d2629c56d08e61f2480e86c280d33f747018068892f029c052838702950bee1fd879f1085045e6918c0e80d3045c37c8c5300d229cc7088a8b150e3e944cf8c751fa603842398dcf1bed09964028a9a822f01a45398e111516314c0708cfd102a267469189a51ac2329c4cf8c751c062a1c41787131e763f4c0708a0f014e029404d89c508e616cc2cb859b092a125c05d81731ec6051452d80e9022e299c26b851f0dea087c1208a5f05f60992701c8011535373e05380a50b3602ec0648e0299fb029c0528e3298a701a45398e11151616b405480a7014a021c6e78cfd14ee314c40890a30e3a0d6c6a68a5f14b60a440a6814b0482388a629c089010e022c6294e29829a052c711c0b3022133f667e8e3d14fd33f679d85b500d229cc7088a8b113a269c71187130e322a1c5498cfd151d388e7088fa51515373e37c8089010e022c4088c53933a348c2da8d7b1e763b946e78a8280d338445458c5300d21be47d2899d1a46267c6628a8b105e3cec54380ab014a38a427a873114be1be423186c703fe37de6fb8a9a80d33844629882f1e762a2c2d680ab014a01a427d84fd092a116c2488e231a56205279dc0ab014e199c33586b51505388e05480a7014a0224043808b06b6353452d814b029a02cc08880d9122a091c7b8829106ee297a629ce11151602ac05380a50e46314c27d84fd14ee12542318f3b128e227463a89a70b36205405d835b1a9a388a79dce11151602ac05380a50b6616dc333866b01c22a0c35a86390b2e31d44cf88151c670d6c0a58d4d14b538462d68a0f0156029404d89c5206e405479d899f134a267463a8c0518d6348c7a99005207629cc7198a771fee16cc24a84a3094a384427d84630e761cd42cd8a5f15263d8c3cb884303323dba81dcd231a85401641790049c671b6c2d68e330e6a12245498e110f2e2f827a9c5d30bb229dc5418f53207d3cee81d85d314ee3cec81fc807150d40ee2d68811206f1b6c05580a501161be43848f9714e540563358a83010e02240458ee5014e199c0558dcf0d6940165438f53150619ac5438f5315061764802500781c216d27a9cf53106140165438d97133a348c2d6808701161a347db8089010e022c2d98e111a3a18bc7724fdd8ba63f4e53b8fb790062a6a7d2c5ad0152029c0528089010e022c409881106b6174c2f085dd14ee296c539814d029603640698f7102220dcc1bb8a6f14be1cc468c4f538dfa3d4c79d88110ba629da7a9c6fd101e3d4c54d4f9789f640ac27e4f61898e117c3aa4f53933a31ac4d28c05133e33147b08a6f0d7e02ac05380a5052e212c35a8a930cce1e5c6728a111086125424f8e1107ea29cc23184fb0d8e079c7a94f61909e2a6a7a9c99d18d6269460286db0d7e283c05580a701360a5c42586b515261d1c333879719ca284412a8843104612941fb808511a208ca79dc6fd014e029404480870116204c408835b0bb22a0c41885e11536296c427814d14de03641b98f709e6f1dd424187550aba1182799c4011e6605e45ee4f33901201c42008383066e0d441db83b903de05dc10b826b08913cc618d87ee9e5b0f944ea4f1787ae0eda0fac99d17ce0d1407780e9068206644d28c05194e1b8424f8c1f206624f40fa887b1e6d36f62f48dbc9d9f0d5486d83529d8b0aac3ae4ec187a60f5403b4eaf8e1a2042600c74f059e30043c04e91879e05640c54e878d0a05743184e7f8a76062403b4e6b82ee059272bc72b1c2708fc3784d9394ce00440078013135d3606426831b0fed34de2c188570d79330e01280230d913246258803e9913173c0658c6f1a161662642ca5b0022004c007896699030d741a04c7b8ad618ec6d64c6f838218f434e4c33860622425ffc4570b650026004901497fb00247ee4bed8012401a3c3c0090f0d2f7e004903a947f00247984a3380123c5a513c0091e6528260048ec4940b0024767408f8012023a500c0091d2127f60048ec093f30024513408d8012023201dc009007502460048090807b002401e49f580123aba01fc009007d27ce0048a328cbb002432e477f80121dfa4f8c0091cad1e06004878084e3002413849ed8012) (ReplayFast.packedGroup 6 0x7c2255cde309562a2c233802b15060224043808b1af62a6c4d2899d134e30146358cbf0dbe210c24a86670cd629ec2e585c301c204042e68803100a296c53b8f7103860dfc86244ab88ce00ac54186bf0112021c045882f0956297c6dc8241152e2a6c6bd899d18d6210c54786670cd629ac7728a7b0c6218bc40181610a2629dc68e8065122a17946bf81f114e607cc6d74d7b80562a0c40988110b9a176481b44ab89562a6a422c5cf1af512ae35f846704aa12ac4db8cbd108935661be9008908b00ac54188030ff229dc6b88a96895720bc044808700ce022c4218a8f0cce29ac54d8ee50c6218bc40281610a26087448a80651b19119e0158a83141e026c4e28a6707ea119c52f8365108a373454b8715201226944ce89a91c4e31ac5f388770956210c6cf8a930cde19c411283051cbe3c5449e816d1a831d944414d1386ca1c0411486e112fe23ec6cf4caf9c923812531c2b90d8921164228a8b15361e543fc8a6700562a6c35f829708ce297c1b283f5082a0224043808b152e1c5440989a910ee298c5498861060a107c1e088390ec220148308f7094c7299c2338a5f06ca1c54409899f198a2a6c05580a90112021c04588051ee241843b087f11006356453b4845810e02240458a671dca2a6c3ca846714be0d941fa841508221e5c1148a93151e38c43b688450eaa1d5c54b85131a8201944ce8be71902298c6578a6a88cf02ac05484671526344c3ca8e3b152e1cfc6e787f49e2702a4052829303d60a42721c293052207ac10d4e3b94ce119c5498d130f2a0da46a0899d17ce267c6668a8f1536021c044808b14ce3b941fa841508221db43aa87570a2601941a18a6b01c20aac65789151ee202e474c83b880cb021c0328e3b002a0aac0b14e3b8112019c48a8161055938be22f84c29bf300ac05580a90fea1fc43b6885c9bcf087c6cf4d4180562a0c40988150dfa1c4c2ec8a8b14e63d2453d4d1388ce2a4c533802b150602ac0528dcd152e0da425589b7197a204c40a86f90dfa1c4c2e685d9151629cc27d84b714f512ae533836907ea0224043841508221afc04588431536199c5478a6b1dca0a5c3b6862f0c62144c0b0891505563c5c3ab83b71ee21e9c1e08a8b0dfa204c44d89a503e630146b781f088cf1efc12a8a6707ea00ac54184150d7e283c04d8dcd152e21841b48bc50e1a26744d389a918d62f9c4b2887719f2119c2f981c30956108421283c105fa224c4678d130f2e1f0c6cf823503ce36a2689ca6707ea022404384150822022c4218a9b0cce2a3c5358ee5052e20e41db87510c5d119e54b836907ea3f4c54b8bc5133a348c635802b1506163c2f2846714f619ac03485b31086187424a87950f2e357c545446794b62f144ce8be718d609542d6846714e6181c6898343108603848634d138f2a1e5c71d8a8a89570fd433881bb1a25119e0158a830bca2f144ce8c6b19f226946b08e27133e31d4662870d013627142b6847309ae133c022887b10fa247423384ab0f2e408c78a8dbd0eca18f45fb446788e600ac54185e5013627142338d490b2e0aec7844c339e1221f2015c02b15352fd61b4834697df0bf46194a7f8176050a423c38b1cc1152e2a58f548233150c2a587c880574134015884b1526211c54b884f14de029c53f80ab0232199c35a85cd17de29ec3018a5b1bf2267c66285ff14e617dc53b86bf1a822fd41e08de69a831d846a44bef97de311e4018a7697df00ac0538a7f0156211c54b884b0232199c35a85cd010e02240458801150e2a4c3868811135221dc4cf8c750ce619d44278a6f0d222fbc5fa83c114d60f5c7b88373188e044c41f9050988f00ac4238a9701160224043880117de2fd453583d71ee20f048488a5a97df20a401548318a2618ba015c8310b9a2fbc3fc8a970056311c52d86170c1e29cc53b8d411bfe38bc5494dff8e3220426a0c761133e33146a48f13150d00ae3fc8a9717de1d8441885cd0d22283c04d8089010e27140458803100220145478a77150e3dc43b68a930e1a204c4cf8cc518ea352436186c514e6270430b802b14b52f1e3928bc697df37fc4008a7f10720f0405580a70d72199c41885cd01520224043808b150e350440889a5133a30146358d231c8619e453d8803100a2a3c53b8f711fee03845f787f30f2a1e9c4218a8b07de1b8410f833f1fb92fbe41880ab014e29fc35c8667150e2fbc2398a730c2e296c6238ff897df2a4c2e68a87102226746918ff701c2267c63a8cc5141e029c052809b138a387c2cd909102e602ec0618a5b0286185c1ad8a731f6632646a4820103f21d8c5f750578dee1bbc13b874c9c870224043808b1dc92fd6044808701163b9453f8a87141e026c0448087138a022c721883910061734351884b109e20145478a77152629bc318862f1ee21c342898373102e267c4d48ccd10ee29ac0b0891503ca0aac3ab83b70f760fbc208824703e207cc8648f1b1b523cec196876308da2fd2829c3f518214146507809b083e108484282fd1f59046608c904d90022a1a721c0ab014e390c35a50458192296a53fc64714fd40fe38d8dbe9edf338452f4e438cf23dba6fcc37f1bba206453b87190c1629ca310cbe7182104664278a6f15261c3472185cd0d4620444cf89a5133a33146b08c6b17ce348c08c8a6706d20fd417d88430f3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa240f987c59be2311a311c0a9014e0e2c20084488957019453780a9014e2a6c53583d10956297c1cf86231a9d12ae0458089010e09947b88dcd152e29ac0328a6f15360f446a984ab1f6e29dc24b899f199a026c4e281ff20c20ca41968f3b057a032c10246239b9a2a5c0458089010e09947b8836300ca29bc24b899d17ce267c66680a9014e029431181f303fe297c144821f06820d141f780e108923a640a146238152029c052889b065a0f0405d844918d2050a255cdcd152e00ac54185e51fa5125e0458089010e09947b88dcd152e00ac5418f6514b6019c4088d71102617342ec8a771bc229ea033c2651b9a2a5c0328a6f0d7e019c37c871514be0e7c255890e88cf373454b806514de02a405286f90e2a1bf470540ab9bd6210a034c10d1d9d019654d87f900ca119c0158a83152e1f14545879700d217342f285d90be629dc53d8a5b1ba6040424b406980562a0c54b87c515161bf46bd89a712ca267469189a5194e10540328795151e1e5c5498df90f461e84507809b015629ec3358069121a298c34f892d0226188c2648571126a039c49e492d80562a0c0558a7b0cd62a5c3e28a8b0dfa35ec4d3896500ca1e843d18797152610543ca8a8f1bf22694653899d1a4601a44868a630d3e1a7404d89c514b616cc6a186dd14e615c43088741126e29dc52f892d1e11298e37e802b1506283c04d89c5038206ec49e88830b661b7424f8a730e82297c496c37d04bd243637e8d7b134e25944ce8d2300562a0c7c781c314b616cc24f8a730c2229dc31d84cd88ea387a055c02b15062a5c3e28a8b0dfa35ec4d38965133e33145318a5b038624b436180ab0a463c2a055c02b15062a5c3e28a8b0dfa35ec4d4887714c6296c1bf81c3133e331449686c51af2269c65f80650f461e843cb8a0f0136271405586711082021449e84250842238c441830902e2361a055c02b15062a5c3e28a8b0dfa35ec4d4887714c6296c1bf81c3133e331449686c51af202ac4d3896500ca1e843cb809b138a1a7c2668bf7126e3edc2b884c90c4913363e28a8b00562a0c54b86fd1af6267c662892d0d86298c52d837f134e259465f80650f461e843cb8a0f013624345f181c30d3e3ec4266490d80562a0c54b87c515161bf46bd89a712ca2432496c02b15062a5c3e28a8b0dfa35ec4d3896514c6296c0e1837f135221dc03287970f461e84507809b1b32373c3b38d8d130224f4486c6711f6e31bc53b40ab80562a0c54b87c515161bf46bd89a712ca298c52d81c306fe16b449689a910ee32fc03287970f461e8405580e1023e24346cc8db91b9f0adc15e84269b7300ac5418a0f01361d9c6c689811f6219c449e4d998a4e14843504d8d813627144c3490d81760dfc0158a8303861bf46bd89a910ee269c4b2899f198a026c4e286c50d8635e423185ab14ee11cc2ca80c708ea3f3448640ab952e1f145458a6314b60dfc2338065151e1e5c5498795082a171c24a8d67043e37dc6fc802b015602a404587f30eaa2174717874120760d52531c0650f8a2a2c3cb8a9708ce04045318dd7092d298e2338101152e1f1454586fd0c0e17f46e78a72892f1bf46bd899f199a331405380a50136022404389c5011605140a5849701760e447b881b714be07fc8308f6b0662245629283c5130d1f1654b84670f8a29ec48a802b150617942f985ef14ee296c7818a72922b1f1453d8a9714c6119c0328795122a35ec4d38cbf1bae3edc53b8089010e022c54d88051ee236342e384b714e636646dc9044995f0ad41844a638f8a29ec54b846700ca1e5448a85cd14c629cc6578a5b020217f46e7ca771b7311cc6bd899f18ea166c2398467014e02940448087011602ec0a1838707223dc452f8db183fe3cea6ccc473003a35ea657ca970f8a29ec531802b02263edc3124a6380562a0c23380650f2a24546bd89a910ee2694653899f18ea283c04d89c5096e337c7a485f90c0e1bdc3988a9314ee296c10f8a5f0f3a1e7c1bf830506f6097c13183f91f791f160158a83152e119c0328795122a35ec4d48877134e25944ce8d23133e331435f8a0f0136271433585d9195e2a4c3cf8d991b62070c1bf8dd10d3e1f143e08427084a05d41fc8a631d9936c6539806900562a0c2ec866b08ce01943ca89151af6269c4b2899d1a462694653809b138a296c3088a7718de31ec2d984950dde1bdc398821f14be0df4182825f04ce2fdc43e80469b3300ac5418a970bb213242d984950dde1bdc120874c995f2a5c034802b0b5a01943ca8415195e1ca47db861c995f37e454749158df21c547b7406588ce019437c8915152e1c5437e870d14be2a2c5498e4919c124562338065122a36e452f8711152632bc54d491588ce019437c86bf00ce2a2c3808a5f0726366478987ff043512ae789821a80cb119c0158a830d7e283c04d8089010e271404584ab07de0fe41fb8a6b1b9a2a5c6bd899f133a33346918db10b5a19ac2ec896b0d1a038454d8ee5052e16cc54786310c5e0584289891500ca079472e83b71e2e2a2c1e08f7120660dcc057832a9b6300ac541846709560fbc6e68a971af6269460289a7197e10540448087011629ec54d8803100a29dc7b885e506e636341ac8353043e1b84545824114be0eb40ff8f351b6136360158a8301c204048678a5a9aff032404c482f843a) (ReplayFast.packedGroup 6 0x12c576870b15793de637c87190e1217745788aed19522b926bace5f15e63de404a8097209a2a7c80a841120a63de404a8097202a104472f8af3209a2a7c2e68d752089405672f8af31ef2413454f8097012a0d6c2e690511dae405482c8ae10966170c7be8ae90bca40ea82cce5f15e617a481d505395c217bc2f485dd15d22b8c572867f1dfd41462008adc9aeb04046ba504d8b9a17cc2f085f515d22b9457090338cfe30427bcce5f15e63de41ad85cd1cbe2bcc81981b1035a068c2e2814b15ca1774570804b1db234a476b503386b6397c5798f7114be40cc1aa8101208b2b942e9903b95c640de4018af4a067397c5798adb1766100c56e4cdb8e82336a80ac5cd15e62b9451d85dd03b62b840258e28a02703ec5f64fb786fe0db456f840915b53de654f837f06da2b7c7bc8ada9ee70db456d46d79cbe2bcc40886d720262bb472f8af315ea2004575870d1f6e2bc2724c1b11c911b5e36b8e5f15e6204480a8f7315e9404e72f901315e51b5e72f8af31022205480a86f90dae40cc57690139b2e404a819ce5f15e61bc437782f10a9e3dc4819840919c23b62819ce5f15e62b6c5d9840515b91b5e0158e5f15e620541ad88110df21fb43f8843915be2ecc76c837f15b60c5c54f8ce115da365c3848aeb15c22004025885d0c2e13f424386d700ee0a3c0eb834f0295405672f8af315e21c34809caeb1ff3200457a45698ad211c42674fdd910641ec49e4fd383b61aea7e6c04b0c3d3f263a087f69f7b0d441ac835b01c2371c40b4fb78f4e2bba7d9c1b10d713e4e1e88adc9efb19fc3408f709ee71db45774f6f80561fbc3f683190b0227c44f288389eab04140464f3f835a02e279ec3a519813cde2a68f729e2f03dc0464f13835e06c41a94f0b857e0c72782c02b0d4e076413887f29e0708f46734f018c0a23b277dc23b051d3be630085c29dbb06c437886ef1d9b156c52f4ebd8c5e2b9a74cc02b02c205640af85110a16144c7b8807713060a9c600875705ea3b2416683b69cbf1ffc3fc8af4980300ac289850b02b2058403b8c01011d395e3ab8aee9c9319ec7b84e3b80561cf42c18615217a1acc1d183a1009a40d427d845b191538c6239849f0dfe2212717c5d11a69389639e861509e5382e58e81ff158138161ae836f157d380e31b862f02fa058a6fcc0710cc937de05b81629bd71c3c23985e31c49378e37f86fb169937860648aa29baf00ac0078bec9ba703ec06e814c9b9f0a941db4dcd9b6e18dc317817d1b7314cc3324db78a9a14a42c44daf9a3a18dc317817d0a6e19926a5c5e71a95363611e835089a703241b884d283c707840f1817f009605226c3c02b05521e026c2c18507d9249e2e786fb093e11cc2b689271a85304625985c2981330246084d7b80560044009800f135935e62638d5389f213ec29884909a9f06b46184d4d80960a4a66dc04b052132ae1798716946704242e24717805628ca1bac3750e2d31562c78c5486cf0d9c82947b7805605e403b47b58f6a025c3db4c539dce3b72477c70f18a51c5e38b88ee8c1b008c3064c9b8e1632aa634c037206531562f38f7c988f00d477d45018a023cda622c5e91b5d30fe1bb906097c70d846db4a9b813e3e4a54bc9fb1e012a4e1b78c3e951f1c447e44a8b8bc63be250bc701142d2a1e2af8ebc95071ebc72b4a7b871641da53bc2eb1e7923b62aa8e2e83db07b44764a73816e404a537c4f90a9e13f2535c02b0022003c009895a936700ac008800f002626ca46bc8d714cd0bfe05b82fe94cf00ac0078013002227ca531cb0f0ff22c3252fc02b19b528ce0088a3294b72d8c4228b72805700ac7018a86941f0d7419449c58f9224b66308818921f04041c38354921b08a46cf47c58bde37fa311c0c906c20caa255c3f51901125e15c82b504c5119e0f6821687933c141e442d9988a13d214bc2ab0ead099608083548153304c64d40a798ea165a052c23906a1022e00a80dc81130e6c30880d91981021e66286c480cf108421382d9061101960f386c4805702a40538089010e022c0328a6f1b9a2a5c1328f71092e267c4ce8ccd17ce00ac37c86fd0e261c342338067151629cc5498a6714b6353405283291be20f0453b829706860fbc227884d15350a5e07080e918aa29ea052c02b00ce296c2338a671b9a2a5c3868a930e2629cc37e8a8b0e2a297c37c8497133a2f9c05480a503e6243c146821f1b0a03a453d8e4919bd00ae54d8dcd152e022c044808704ca3dc40158a5f03fe12ac52d8379092e267c66687c4805729ac54d82550116022404382651ee2373454b84ab14b60de424b899d17ce267c666806514de02a405383d10c46299c4868297089e2134549802b0192311a015c02b188d026e2b2879d204500ae0458089010e09947b88dcd152e12ac52d8379092e267c666832d040200a44ce8be701ca00ac54185f318d626947138c7500ca283c04d89c51e7e237c4968f45060e15943ce87cc925b0bec3cf88e10f961f343499066852f125c4ce8be70116022404382651ee2373454b837901ca1afc14b8c6b133e333463a8cc500562a0c0328a6f141e02a4052809b138a0fbc21a83411072087c401876114ee37c40f9820103f235241468a730e821cc45498a8b19f24052486c08b0112021c7b883d10c46299c05480a7014a11241f78341043e)) (q (ReplayFast.packedGroup 6 0x447e2af81b105ea004288ec40914be0e0c2038dd706a9446e3d987b11bad44663d687af1bad445e3fa87ed05960c7288ac8c9110d444e6538266a2230e14730510f897a12fc886c00f007d442e009800f00222832884c3851ac5441e49e887b00910c86148828f058e0c82882c3851b19440e163831ea2031cc43794edd8cfa3b72603cc0701d237c45f1863d0c76134c10090a4a1ff1bf41b18816858b0b141db50fd871a338a6e2c5d31b8a41ea87dc5ed1a8d43e6409907b1ae20d8c1bc8b6917062c1486f8ab087bf1fa43ef82d287bb0f7c1ee8076a1ef18c431781590a1601da66ac41f19aa0ca287ac5fb0b8543c61ec8c5aa1df43bc5528369154143be1bf836d15f143b655a837f166d406e35e901b0d650dee182837aa1cb0a9c00850dd8fce1ada86dc3cf079a01da86bc3db07b201da868c40106a13e9615e8fa4a0df0ae483750cf86ca08846cf50cd8f521eac00750cba1962b3c3858b8ea1971bf438a8ad09e5b2e5c38a8ad8805700ac7964e7f805639fa004c02b00112ff60158bfc97db00ac5f6478780561e1a5efc02b17bd28fe0158a3e944f00ac5134a0980562822502c02b140927f601589fc802300ac008400f8056003a009c02b00251976015865c8eff00ac3bf4e59805639624f8c02b13e11e06015878084e300ac13849ed805627b24f4c02b13d1279601589e493c300ac4f0404d80560132027c02b009d30c60158c3080ef00ac03b49dd805627724eac02b13a9274601589d0a18f430c862cb970ff22e52861c8010ff62eaa860c02b076e0ee4151815900ed42fe194832d0d8e05c42928886a1731bf410086c5216f0af419450ab8e521eb425a86f2a14f00ac38b800f0026004401f86f2a1431bf43614ddf8722377a849c02b0c9e192c03b507d86e62f2283dc5d31021385e2ee8e16a0f30b3410d507787223bca807c371201d3d9e01580131ecd41d62f48dfea0e70fd459c50718d6e1aec29985869d8300ac7604e238d363ec4711506d80561cb427b84f30c360132831c02b13aa1d5a830c02b07b60f641d8807713c2142c3194f698056004c7b44d4f80560d5437a8d4f0de141765838b03161a37cc585443d836210f247ec35f04521c040ff86c712d225cc61c8be711b223c437086e306820d141c4826306520cb42a48199056a105c0b8893d11f9416e179824aa0b3005c00a849100ea086a829c5d71a8502ae3cb80ab19c941463258634a09b0fd44214e1b8cd6386a6d3c70d1b4d41163ae875505de0ab27dfc3031f7d40ee0158011001e004c49950158802404e4028b269ff325f444e85d70cd6350a005c3a110a6002a7e1c6490c613ede00c850f055d3b76015850b00ee19240a9863098971cc46254ebd820e0d6272bc20b1d9137de00b810c98af1adc35c85ff0b0d1b5e0d38df68da71b5c3698ae70a222bba369c6d71d7a1b4c2ae8e568da73af462b8ae50da61e5472bc75515dd1b4e5738af50da6267463583ef1086395c335864715d1315e5738ebd15ea1b5c04a868318ae18dc1da875d15dd3af6573802b15ea20cc31a8add15de05644ea4e578da6267463583ef1086199c75e46d795ea397c57986d715c240dc57186d3133e31d44008aeb1b7a3b743b086391cae2b9a76ece5f15e61b5c570903715c61b4c4cf8cc515ea20046a48aea9caf3a647b882f505da395a74cc1b11f6d39262f4871308e6133a36bc6d715ca3b7474c8ae915ce0bd47b88e4915ea06a432386309dbb2bd436b8ae51d322ba457386471dba2bbc3ab82ed1ee239247dbc1a90c613df642587ec9dbb2bbc01588350dae2b945738e9915d2191c4ea8add1dba3de60ac83bc9d331b4c4ce8c6b07de2b9c33588430f2a2bd456e8aef1aea3b743ab875f106a3a641de4edd85da0ed460d8f709aeb00ac41989e105461d5a36bc6d70bfe17e45748edd0c0e35d454f4edd80561b4c4ce8c6b134a389c4cf8cc51cbe2bcc1f789d3143a0b5417a82f105da3d045768aef0eae1d847fc8aeb101a1bf4362876d13aa2bc40b3879710861f2c3e4867105663ea26bac6d70bf217fc36989a5180a397c5798f71036206b42e58c3b092a12dc2718aed1aea1e5457a86df10021bf45754d759cbe2bcc7db8ae91ff21b4c1f78aef135221dc4d28c051cbe2bac4068a1115e21db43f687f1109a0be47e18ade8daf1b5c7b881b120291b5e17a82f105da3d045768aef0eae3fe481b86d3133a31ac1f78aef134a301472f8aeb101a1db457887971422210c24a86670b851b4e72f8af30dae17346ba88130df21b4c54f85f30bda17842fa904d15d22b8c5728ae11efa201c17a8aeb19be1bf457646d39cbe2bcc36b8d751026173476e86d315c217bc38c87090e3a17745748af115da2af45728a831ef91b4e76e8e5f15e61b5c6ba88130df217347bc901315da2efc38586fd157a2bac025880715c61794574858309fa1b4c7be82f505ce1fc27becf711efa40560d685c4a02700ac66f8bdb1a8a0bd40d890129ef33b7472f8af30dae35d440986f90b9a2b9451d85d315c6201c5758bc520121bf45788abd15da160c0258a8309fa3dc42d481ad0346051276ece5f15e61b5c6ba88130df217347bc8ae11dba30445728a3b0ba615dc571880715d6402437e8abd15da012c25a84fa9dbb397c57986d71aea204c7bc8ae10df217342af8ed11dba) (ReplayFast.packedGroup 6 0x47c61b48812a3df28dc2148d1d0eba0ed431a51eb8e7a1cb43dd4a378d9a10a44178a37100647a441784291d3247bc8f58a87001d47be3178511207547ae4178429146e3a648f591ed88fa26b28f5cfb90c6a058c0389044a3d346b4214519f9026267c666832b15b928de68e919f23ce28dc543862e946f347451b8634a3cf0bd43aa44298d9a10a28f2c1611359478e4db8cbd1ae1473e60c91cf0c5d4786007855719f9477e67e8996a3bb172c2e1860914e5476e3dc8a66a3b3472459f85dd16a5475e2ee85d3167d475658f87971645314676c8812939731444e54ceb962e33ac551434b828a0d2c0a64429a31210a28e8c85d0fe61d128e7c92108ba02428ccce0b15b92fa62fb8be8910b127c4424d558d06004c00789f497d317142e18dd7020e1fa625c803e821b02dc08644299a3a2c845d291b310362c8468e8ba50c5e46cc4028be9233e20bc1f784630df21fa45ae9199080210a4427843b0da618d40b08e65239e004c3419161175a35540a384e90c39473e2478a0109d227d28ccc62f2366467c430867b23311fa65908d1d174a18bc8d98667100a2fa48cf882f109a1f5c3f4884b0822473c00986350d060ed41d881591cca078436991d108f61d0403b821905a547465d68db10df218748e891d3a3a626748cd51d39a462fe45a58b9920a62db28e8c72b0dee01441a7814516962b4c5ae8b91001a2ad28e7cd1d091e13a431a8161239b27d450051b3a36620e2415c72f105546d6007801a96cf178c5b351998026412e007899697d32c8468e919f1b620fbc04b82f505e2100c20586350c5e0ec43338ba5100a20e473287f90da61bdc5de886f10c246d45ae87450d461aa48b084eb028a2db459b8b0920962ad2437cdb108c61be43df884b0d1a2fa4070886f0b8e173427484930a322e8c800c813133e26946628ccd1ac240048cc8b9116ba2cdc361820123973c6c4c34bbd977a2c341ae8b3a977b2ecc5de4be997f22d745d18b0917d235c28e4d07b0bd22d02214c435085220e28e3c84d238a10ac41c4a378026003c51b8490a38b21343f951c382f61b5a8d3c0b5234d47065b18d71171946fe5b1907b16e546f65a585e916b946ee27385310925467683d8b5c9b63136c22d848e905f36c474c8011235a46246d88019233a20bc36891b90022057c0d886331242142c155848b0eae1c8c39a87baa3730bc48c0c2a503e120be8ce8db10032118c2488d1d091e01cc03a8ec509d213ac31781b10022297c15291810e862e94402882ea30306c4008840b08060a9452f86671d8a005437c9181100a03740f881f3043a09fc3a091b5022205245ae9199236e2cec5b88b0d20962ae28dbd0ef102546664cf8cc5233146d633c863510c20ec441c51b3876218d28d8cac91ab22cb28cec6cd233946be5928b1521222a8a8d6c2f505da1d5a8cec01909223474039919ca357215c3f9519da33a467e0d881a90c65467600a919c9b6336c48cf91a990062c9a8d3c17902c5175e5dc8b4f16e2175c5c5519f8d9a467a8d2c01d1021468e0a4814b02fe03728d0c4e909b6170a8cfcdb1012a347400a8019092201cc8cec1630c6946663638b90a2f307fc5694db19b62200c8cc9178a3173b5c40951799b62462c3174db1a2f200646d8873d0e66123a6d8c6cd22f2006423186f90922347424780750a621ca43a08db0a33720445d14db19d8a025c31a862f076a1a0c33d855f175a36c40f881f3043a20145d58f3b172d36c61288401231e20143698b9115a636c45d1518f863a21743f95179a2f21ff48c751998aae46028cbcb9714aa2a645cf8ad9161e23f457a519596e619ac5c6517fa2fe2da28c9cb850cd62daa8c8cb6f0cd62e228c7d1790ff645e468e8ec5231b1fe45d251798d9a45e28c1cbe3157545e68bc9183231714448c4c8031749461e5b8866b1715461618a82d2a30745e440191819d8a2e925d7cbaf172945e600c846309223474247807309d213ac8bc517f8cd62e0a8bccec5002a0fbc37c862f0c6a1a0c33d83b1175a2d745d28805107203743698861087610d4200814d1aab2ad46aa9178a2fb20145d2517ba2f645f455485db16ad45f62e785d5155d45ee5b38b530bce2aaa8bcc8f5133e20445868ab903922dc28bbc80322eb1b34248517387b601da8b8c35b06c60d546c9516f82b206141de4bfb97f60d028b6c53b0ea945ae03b91698a1627f28b3c7570ede09c47608f78a2cb06b40d383bea2c70bc42085161834e02dc0884fd390ae3f4a8afc6fd0dc2319c4094cc986f233227ffc8571ffd457629885370d79456e187840708a1312618d872b052107d611489a5180a1b842a4899d17ce07d41a28341183e129c0cc8c48991b323419551598f521eac6eb515788f613dc2948460a2ab082477d493b8b0624ea8a9c6ef0dee1c94125492d8e320df4182892ca2a3083c19b514f81fe375a8a6c87d008924b62f7892d1b35452e39286f09deb0df477a5101896e44028a4cd1d09ed451e07c83aca28b057c5355143820245061c68356a27f17e4608513d847a0d6289dc23d06ad44e61878288a26f03f41ab51358a261d52899c4bd007d44c62f685e9154d44be25f8e5908161034533512d99561bd2895c4bd0ded44a61c58d62a24f10041dc512384820e2c3959122a24b279441c51239a9e211a890c2e70fe5))) (q (q (ReplayFast.packedGroup 6 0x184c05482ab002216a60af83be81531b3475092170df216a40548731248502a623180a919fa200c68e40a99336260c4a6895303fe0ddc05452bf8c5e14ac8bb45a9891e1b347508613105e26b40b08cfd23c234740d785a901714af667e89ac815302a4363448fa312123a4cbc55b0abe1bda1efc29f07be0eda247c6cd1d42485c0348491091e34746d8807300ea13a4275873119fa3e5431780dd043a265c95c8b5d0cf6157c5d286f71b4a32cc1e083d103c20ea40a68aef17464aee8488ab4a57346041228010a56f0a7c0f852b584de0bda90ed21d15b14ace0478091011a476a839d07316154ac659a83f5160d4a8e15583bea42f202c90b92a2a55f00441219180a55b057c33e8632a557460411b8d7aa303460400852a39d424a8c4028ba519fa3b144d64d0397462cdc58483f51a054aa6762809125494a9e33d8ba5254b1d5492c87baa5471b3468e52a18ff22c9a344c0970d114a7e5cf8b9717522b6459e8b0f0f2e344a94ece930eaa2e92704d25921d63822777c5cf1c992d9e7778b4116ce2d4a94dc811102633b41ad922b02023bf481e8146a53303f46eb5297959241ec5634ea18d9a3a8294ac797163d4a4e33c862ea52306645e952318fd61142094c35102520d622efd2310bbe17845a0504b8022412a947c7171bae0d5a4ccc0b7007524be4978998a51b2c0c3358afea5170fd45885289831601da875c51121d54a1e14e9285861a0b4a941d0e523f94a0601d803d004d43a628890e8a4ff2c6c3358b169e473c8c59c527d8d261f328e1c6790c62470c2e4524d812a49343428630a4f749e433e924d0c6149e6288867b0c5d47f63ab8cab23fa1eea93bc04f24eb0eac144527396da370455a52718f9a0adc3e4526f96ae2ba46b98aaea3f747ec5b88b610baa2ae28fdd1fb16a617845544c5998b2274a751c17b1d4549b61398448a4d72d6c5a98b5720a62cfa934c07102ae023c156526781924692932cee71501498e225844f073e39ba8d7d1af15b9498679d86c30eca445688a8202a4bf46940b98e1e9d8f299c76389f29847308c409525d964a33ac4ce91b699d7348c6758af69d432c8459388031d414866059803a9d43486468e8ea10c5d2f8e5f18ab8a4b72bd41b18b0ea4b31d54177875ca4af0d8c1bc8aa0a4a70a74929808ea4ab0ab43ab4ea19916124468e807300ea18d475080152089494e11b81f0a4a32d8c57a8d731575493e10381f0a49b024c3dd923a82bb05740464bed97da043611e835106b20e44086524b8b46322a924c85b0d72067c0ee5247977a2bba922c7412487200c247524196220fd457b523f853a40ea91ed0e50ead48de150875ca31f3e542858093247618c40d7867d017248dc8c7523b82a6057491b8076a28f0d641a89147007548e66128f6aa34f18bc8d38634a46f3c7c046523596e62e7c6a18b50a4670d4c1a8803b0486375a8d3c1ab234d48c655585dd154d48be124835897db003c5f6871706b148b65c58ab90bce2d82915cbb3177a2b6a912c4e909ce1aca90ec1ff15e948663268c8aa3f3003c0b150f58c86322a51bcba10f2e2e621efc3d9174901a651b921907be463403450658cf61582543c40d081635ea490d0f5244a171a246c7330e7a1232034c6cd00d110a6205906480d328dc90c83df085247e403443df88ba1d748d68bd1076a18dc0d88a8680d310a429b849309d246ec034921908b6117451b863908c61be44908ba507be1ed490e92052456100c00986830ac148ae4f083d908220bb42e1862907794876205921d24090f7e37c83df240b2d745b68fb917450f7e90285c280d3486422e8a37085201a4849834b07bd487e582836315d50f7e21491f900d3486422e8a37085248ac4f0806906970a8c3ae4069a45628dc21489e107b2194c323853709261d0439484eb09d246ec90c845b08ba0064231892100d2100c8f68013100a157c10c8637076a0f7a034c3d90df248b490f84110032005c20681e1100a03741a583ad00d148b617682e705a607cc5d18b911e761b1c60989a516ba2cdc6ac85e5159948ae51b921908ba48ac31b83b517e22e921efc3df05a644843ed8561002548ae90c81b1174a46b45e887a9002548a690a8ba4a44f1cdc3a0848ca44b1a0c6eb492183622482911c2a31749486621485a32431488653985c8a43f487420881ad0362172290ec40d0b861a0c90dc0111aa9486621492178d9a322a90ad1ad0546484e3ab875d0a221eea908c3b50c6d483e0d68dd6a41b0a8c1694a378d9a28da905c6270eaa157c3dd520986d63dda903c64900ed48160d8868314be004c17a86f6a3ef02548fb5203975a480659291ff9c3e2c52219c433086a1aea8fec1f1011d47ee2f685d31555479e69d8596950f157c0094a37964210a451b862723ce06c48fd8c8b00322a1c0094a37885228dc8fdc64d164d28de68e8c8b002e28da890c2f5224147e63268ba4a3ef025c20951f58b921b5c31b51ef971a17645b94a37946e18da490c0950352248431b51ed8632471263ecb591c3e2e524b8c971182631f44d288110b2e2d828f4cb6316e62eac7dcc5d31c3d28de0be81a902c510a63668428905f30644d64429a3de200c8f78e99146e47d48f491e1085220bc8f68e991f721d542af8d7aa3eb47bc74c8a37085220bc4188c19011e02448f9c8031af5) (ReplayFast.packedGroup 6 0x1ccc31385370d9a3f8c13c89209b97436c1dd4733a2ea1fe42469175015214dc3998dcb0d12480c249872d24162e92901cba50152424c90180a90c5201a492e4dcb8e6602a43138dcb21e91cce24691750152189c3908733253949768128ea08e6745d4390848d0152189c953448d815245d439985370e7a124c3268ba5015245d439985370e7a124c3269093091a480e9378bf0a2eb480c9428069015218a492e89e1257a45d2942c0a9250a480c31c84630df2481295ed22f18532c841ec8c28a53723f458652858152193492ecba5240745d4054862708c61be45f89259231e48bc942929b0c72118c90144eba08a01c437c8e890f4e2004402844f0926037427484eb0e820514126835924b94a6e31c82a313c247a2942d175015219345f8909324df0a8c5935175815201a4750853722ea491e3149025212502a605487f9257944f689e8af4a45f1a0c342801292431a142fdc5fb1241474e2af87b8a31f19ec33e8012a27b2d445b18ad9172e2e341ba8abaa1bb0edc171844aa07b436c94280769b9719f433d801304f349645d240a98152117413c862e97c7437435a42798152117413c83cf164121be408918f09032cfc2f78b5684f302a422e8635257a200c3668805079e3e5422d801900d221bc03a847b09021d146e583c107a2474c5d18159207a199c3a68745002e037437c82790d06004c11f86f70f2a2f8c730922f20ee0d6c0708ced2582204a5f1d247227a2c2213cc74d0e8a199c346861d132e090413c8be2a3a74af403480a90032116c22e83cf10de01d431a86cd08f612043a28dcb07a2199c3a688051f2a1be433d8679002608fc5d1810d0dee491c5848795227b204c4ce8c6b209a2cda6e5c3b7105b0abc273c2eb05de1bda240c0a910de01d422e92bd0d9a200c8dd83cf1f2a116c00c806909021cac6e584e70f5e1bdc172882d0fe5139e1e8882d09cd42ce56f83f515b5400657181ff158d372e41c87d721661bda437c0a908ba18d40ac92bd10061b3440283cf1f2a199c22d8455003201a423186f900ee124c15883d9099220e41db829b002614fc2af86830cf62eb44378b5d240a21845d188111b96267c4ce89a70db61cc437b8c751a4625941258b6d24ca35ac7fb80e10b6643f4254926f1e12247a6e5c7470df220444ce92c51a462c245b68f5301c23fda437c72909031efc054845d0c6a056495e86cd100a0f3c7ca801700d2118c37c8dcb0a3211ec240874b01ba21bc1e891d300264b1c3468ba320024a6c89e5001a4562bbc4ff91bd20014b1e3338679021a2e8c9158813133a348c62dcc5b1695474e33386830cf62eb48e9486f8152372c240847b00ea11741e7863502b24af436688051f2a00640348839076e0abc04b8ba310961a34426801701ba1d2c37c886f1ea64a6e83b80e10b7e33b494d92c1934e32fc5778b5d166e2e1c2698ab490df2134915884d15de2cdc58483f510dd372e054845d0c6a056495e86cd100a0f3c23186f900ee0f6441c8803109a124c3a08dcaa57f26746919234a57b02a422e83cf17494ad61e6928585364a12922cb0d07ea2cea913c23d05ed485e8e48810a31f20446b891778bd22d1262dcb9916da46f46a146d185364ad416944e780260c741efc5510abe1fca1e7cf9521d6496400940a9879e463405443cf81523a841e783df183218bc31890f7257e057c166852b091a144475089ad25724a0a1efc0a90ff201a47508f0f257a1b3405487fd1a390f3e0548ea100d21fe41e78c5b21ed0f3e0348ea11d4a4912054c3df1d4201a436892c107be43ac05483cf00d23a8491c86d0879f3a841ef9177079e489c29591ce879f45dc0348ea107be1b4478786cd0152485c37c874b09ce0f3a787cec50c5a4a8a1e7c463239e14ac86b91cf0c5a0efc15182a90ea601dc1e781851e1e463c8f0517787be3a840348ea507be3a8403492c7107245dc2958e88a58f4af429590c0a583473c29590d72337473c31692a3077e0a8c1548077030a26b48cd91e0a47348e49525245a57a48e631683b8a39f18d41d9875ca33706bc05c46d187be02a475080690c5e18c487b852b0a220a8c3689227076e0a8c0af8c19059a47f2368c6d1242e0f7c75090f7054618c40af862f0a2202a403484630df20edc60c83cd059a3c3c5028ec900213c3e4cd898312a6256c4a68c5103fe48e2368c3df1d4218bc288863102be43dc151875719561b4495f8c19256e26b21efc3df0d9a2e949228ba51d420f7c366921708c61be47878839109a372a787c46307a2372e5d18c51133e33145c88aef1b962b4a1efc0a90d9a1d1c75091cf242e01a437c83df0cce3c3c7ca8ba52582200c41c83b71966284c8c086830cf62eb44308ce71612466c962ca37134a26746028c6b1a462db442185b5067e1b845cc52c19d4201a490b80a90d9a473c1ef8f0f0c6a056400a87451f2a2e941ec8077090a03741e883b30782199c26d84eb09d21ed43a392c103c24b0c5f186830b8e00445398237198209fc8c052c384720d4413f81f0a583005406e86670cf619e40088bed046e458417b8285234607745f143df87be490a5f1d16115de051495d8b61161a2f8c5b852bba5762d72921c62f0c6214ac0ac8076a3bf2c241fa8b36a39f3a848e78f0f23bd123e01d803d06b60d8c1ab89ae81533a84034848f11e6)) (q (ReplayFast.packedGroup 6 0x2e445cc8aef15a630fc0ff83770ec2204c4cf8cc5199a1b1c401852516ba472c59b884d25de0ac44f08b2125e30f4441c52ef86ee1d9c4c2888b01960cb27f4c1ff06ee204c4cf8cc50d8e11b44d28c05199a30fc7dd90b91fd1472e0ff83771026267c66286c7187e14944d28c05194e0e244d48877199a4bbc3d0898107f23e948e5498186ee24f44c090b90ecd4bbe0ff83771026267c66286c708da26946028ccd187e3eec5498fe9a17e3fa419652ed8c2e4bae0cf92e982ee0772973c5830bfe1aca972c8570b0617fc33c8ffd25c7426435952e188020eda96fcacf1bde2c1296ec5f90b854b6e08392d9895e00fa898d131155217d459f52d7a23a112a96acb130bd22c52969ce9914bd4b46595907b16594b3e33e8630a58f462c4d28c0515a62c246f78b98841b200410652838cd62cb2909c0f9007546768ce8b6c848701b496382432425380e70184e38b96138c2e24e03820e042401d92830a2243a470152cd860e1f32965cae106c62bea964cae306c62bf2106c20d164d4b1e0f7806ca58b0ddc1c08a9e8d972b041b58af6841b1b2c1065127a1b6449a960c4031af54af63a883bca54f2ea45cf8b0f167a1e5c826529d8f2e2ea2162c3cd05894a6e42c8452a493216c35986172491466e84986308d9f478460c45a396a2127c5b9420d90020832232c40d0816004217bc3bf05ee057c008420d80d211945d2820d0d9e168c874919b247346b40d88f66841b3b1415592850a1614443ab820d00ee1eec0ac91ad2545168e94b85a313351b3e4048ba508ca1b3c874919b235a06c46bd519ba1d24a9428986270a16466c91c46cf974a119403486f90d9e26946028ba9173e1e5c370821f252e168c95489ad0a161444155929b03e11b3e23286f910262e9403492970b461b3c9548511250a260c046808f007600f48b8529b841a1d5c87b80770f7646b44e345a382c2480c60c8637242a46b4285851100ee168c00752978a2611843aa855d25494a1676282ab03e214443ab82f30f75488e2578460a40f437c55252058c6218bc0ac850700ed480e0b08c19204a0ee431b909321320624296866497b340945ec5201a1322f428e4c3cd19664ada5ecc00907712f4635c84ed0d6d2ee65ec809088cb2eac2328ba50e6a1cdc37c88090cce201c5dc867d0d0a175c95f8bd088cb11945d545a3835a168a7b3c00f1ecd1196404846497733f8c6fc8d7a8b47061c05c4465974a3f8c6fc87350e6e1be42d184651772201c5e891bb02be18c484c82a3239146ee0088013001e442c2ee898a88cb20444cf89a5133a31d46028d23100e46ec0c6815f0c6218dc31c851314162a645cf8ad916a22bd45b98b6323d2127c2cc8dc51eb6119405d9235181e038462380b9232a1b944d68edd0f2a3c7a8ddc99d1a4629ac0088013001e442c4c58d430cd6405c8dd87950eae0a8c8ffd09921ed47263ab8795237726946029222a2ef130c2e15141a35a228284cc645240d168e40385a29d4310146bd45a38e6a1cdc84c8df91d423f8c1f78d7b080a10342d150999bf23f8c0b4815f0c6e23b42e185cb01fe18927f1d1ad1c813a86720816902be42547e1902522d539063d58d8682d3004c6eb81689bf3144484c4d95880245025e8c811252e204c8e4837715c525c63d186de9243143400946d180ea37e2240c4810bca45da366c3b9077a0bb415745a3973e2b645d58b3d161e0df47bb448d859a0fb2054c63702c20a7c14d803f097209e2034c4db00d202a429b85a3091909e6009815f0c6d01a605480690c9a191c3668ea108b6194c13c845d0c6e1b5c00b8163193a4802366c0a900d219344f082790a6e18e423186f90d9a3f8c68e8493069613a42e1920480d32c9c05480690da2424c49086d10152480c84946d18d9a02a429b8fe304f218e423186f9092613a42e191e889d7170c3018e4089b7136c3fc928489b7136c3668d1d015214dc2488279250a18dc3298017092613a47f1863908c61be436891f502c6025427592a5240913ae26d86cd1a3a02a429b849104f24a1431b80170ca61b440b1819f0126191c7f1849309d247d45d686d713c2006431c806908c61be45908bd117e21f6c16184eb23fe461a368c4db0d9a34740548537092209e4942863713c246ec7f1806907b20d2c0af89710e8e1ed42b0801306161b424b8c4db0d9a3474054853704f24a144f0834b0c8e124c2748fe30c72118c37c8741100a170c5d6897098fb294454a8b9d15ae4a6c5ca497192e236545b68c7d1f7240043634d95973a2b5c5ca8d9515e54a16054853709b61b3424882791b5e192468e8637002e124c27491bb250a058c04a819f0d762e9474492a4a50b02a429b84db0d9a09e46d7864900ee34749015201975a18e423186f9240149be5ab856d167d4976355844ea4472dcc5a88cd3173d480e1a58ba4a2eb00fc01d85c8985319ac5b644db8152193484984db174a11741a58b2689b702a4326806909b5086686d82a31d4a086439944db9d42136c5d290930eba248631590248e670c6486d82d289b719349119092891b1c84396849289170b0c3ae4279a2ea02a4314862700d2123439986830d0a09e427484db0e5a171c4908dd684f309e439986850d0645d424680a90c52189c29b80690926122c390801312434a945d28c2913c109e6054864d22ea) (ReplayFast.packedGroup 6 0x14f2782c84d224937f64028add1b33430487891729b131db437c86471096160c40292fd10721f7c33e867b13ca31444d2899d180a31ac50d87950f56433465588430dc2463c0088f6907de08a48a389ae94371fcc3ab82e305920c72111c20d172e2b6405f86f90446286c53a8a810fb6335c6b84a1b96c63664111820d22fa1d2c37c8b272032470459e85e5133e331463a84db1db6286c1b58377161e2bd420083cb1d4a0ee41db816102be0aa45dc8d7a94372694602899f199a331452a8a0b09921efc6fe83cb143601d43b7850b0afe14f47628639042e375470f80bb08da0cdc1c18b0f03ea36226feca0b15ea487474190b925dd286e50d8f3307de3ddc5874d99844602fc106917d0e961be46ac899f134e33144b284db0fb62d8c6ac89a5180a089c984899f198a33d44d3896518ea0df426487bf2032472c57a85e518de3b6c1c483f9107a4c4c36f876f0a1615fc29e86390d36150475647dba4ca29d42f28a808713267463589a910ee210c97987a11e39088e106917d0e96160c3ef822306fa0dac1bb8381071219f433d8d9887130e244d28c050b061f7c59e87db15e90e262c187df0df220448d885cd1fa5088e8be820d0e96160c3ef86f9044619f433d8a990712366250dc3dd14362f726cccb27167a35ec42b90db0f560c4c2018f05089d0e263df8b63102626946029309133e331467a8b27239635ec57a82a91d824c4c1db8f7708162c3a111c20d0df2204c4d48877134a329c8be874b017e0e241118b630df2204c4d28c052612267c6628cf50b061f7c59e87db1ffa2bd43ca8fe894370edc0ac930c8713160c3ef86f91bfa4c1a111cb630df2204c4d28c052612267c6628cf50b061f7c3df838904464bca1c4c6f91026267463589a5180a089c984899f198a33d44d488771a4631d42c187df0f7e472c57a931310863ddc3d08b0f07122dcc8f48ff70ba642141e48bf70842063c5e94223a626472c57a40bf841a45f43a58667260a02fc1118b1f0eda4bfc15183d91bf245048a283bc8447199c1118ac10eda4bfc15183d91c7a37e48a083bd02be3da2111c6f91436088c4094a1b8cce0ddc40286d314362b72111c6f9134a30141139309133e331433392fd0f7e088c53a8b570cde19c45e988db100a2b8c8008b15187e3dac97f852505621d9a50dd0f125fd285e4d38965133e33140e185f31b321a8428e90a08447269465386f90446201498342238df2269460282272612267c662866725fa132411182b103fa3dac2368a170cd619bc3388893187a129c9874a17a5fe2c6a111c66725fa1be426482232031260687889e0817f02fc5cf47df8ede01a498540bf817e2b621c4c5830bfe331c0849159240e1dc43ef92e2817f199c106874b0df20e2405f881110262eb41b58381037a35c44c040bf87124c14333820d0e9602fc1b58381232a2c3c7e08aba9303199c5ab8afd155219ac7e08b52837b2c0c7e08aae817f1be44d28c05044e4c244cf8cc519ea269c65f8ca7199a31d426487bf14362a645b18b3d171a19bc33885e5044624f402e8061142e07f415b887b0d8e09a4131846d008e087c1148981037a2c3c57a80bf070616641aa869501c2047a903c5c30b8a12cc2578107247a45d2111c9a5180a089c984899f198a33d463a866b0cde19c47a682231125286e37c89a5180a089c984899f198a33d44d48877194e31d42648a9916c62e343378a1b10764bcc7dd8f4c87134c14333820d22fa1d2c37c85830712356440888130b9a0dac1c091b110ae3f4c32286b2a3632cac900907b23613f4e2c188571ffa3f4c35d87a90f56074c6424389841a1d2c2c193050cce45f437c899f134a26a46628ca7180a21dc26d83892616481c11387db167a4c4c1be92fa8fb71be442b83dd1ffa1e543ed87a90f5637bc6bd8b0f03a63642113c2270f461b82989c3ef164e4c4676090c0a5f726946029309133e331467a89a910ee31d4979931116e619cc97d53118cce17fc2e18495261f20ec36f52fb96c62dcc8f486750ba6421444852f3935221dc4cf8cc525f547a65b1847523d24b5e29386c2a40f160c6fe837d070229b49798a589bfb028404e86f904ce08a45328dfd14da215c1c183dd1ffa1f6c3d492d69bfb028404f8dfd084948069038af89ffb160c42b92010ee23ff2900c07703b24802799c3dd08023ccc1db930d854601da985c76f0a16191429e4dfd8142027c1f7842714d20f041db8ea507720a8c0b090991062244a1c4c6f9134a3014984899f198a33d46538ccd0cce1efc9838af516c648741bb8fe9239630fc1c486c70f2a1e8459e85251bfa260433a8b72a61300dc01a86e2a60f29841bb8fd8a60b199c106917d172e4c0e58e93018eda4bfc15183d917e238f44a98ea51bf23f8c1de81a900214bfe4f090f6a5fb1db4323884b0b0620e45e886b30302185c318862f033e142c4f281dca5e7185c7e952e58a1614f245ac8b510ca053c4464223987a088a6fec8570b0617fc97286b30ee2426226dc6f908c637f426d4f1d97ee0f2478e8bd288cf0b04233517da2fa4bca97dcfa5142d286e1be86710cde21041fb8fbb1e9a224c50b81fd056e0af443f82691436011a7a6c6711e99088e0028223094e1b8a97cc5ed023d4bde78481c10d414bd642b81db12754bce10687bf0df22e945468a4913fe)))) (q (q (q (ReplayFast.packedGroup 6 0x26944ce8cc5180a348c26d92bf246a10bc7e089ad140a4a8c3e8815f239510be97185f7171a17bc10c86f91022267469180bf0e8231f47318b9f133e331426d89a5180a4afc91a89a712ca2f9c6668af507de210c3ca842f201a26b460c8e8723c2102c201922b167a217485c8470a01b0aac61a8a090eae144403887611e661b1434281f314be4602238c3ef1532295450580ad02c230647438cfd194a4784285858508164484587876104e23204850806502ce11c4806442f971a1d04106863921261a6c3b8831705463c7c2b189ad0fe647442178e3ca57f144c8d881590c9e18d2731c80b18f917de9718c7d043202fc3a085f70df2398c95f88108bef190c33c85f7252623b42e14e638c8617342ee8b73252623b473152f38146027453c849f09a94b8e05f874116a14b7653d8d54a4ef2b841b992cb1652488e2009211a1b6430263ecc7d175515162a485451c911f7e2c087de98fb083405f87410f7e1be45058a99172e2d445b18c7d0bd211cc62288110576267c63a8dbd24be149c4c3421984322eaa903c2a31c7a0a844cd421984322e92674cbd5046531f65a88b6318fa17a467451e5983201d41e9820f05a60a7c14d86310c5e057c49080910a2d086610c8b26a39737e400887ab247946c628984611bb627f28a2c29d0ead0a8610382a105a53fa602284d69fa70e7c0ed84529adf144c50f42198cce083405f87410df208643b087711e6647fc2408811133e33145cb8c7d96a235245b14219841a08645cb49cf8a163b12399c50b030e01da10cc0bf0e82273c63e8b9f0cce3ccc10c82a300ea35bc1038f1f249e1ccc7f44d6f8cce3ccc10c8317054601d47a389ad02c2480c71e8637079a0b34288885d0b0a1fcc89090cd1e7e1034069825324ed31f63338f470c86325493c8c1902be3f4c4d649cf8df202fc3a08667139e120440889a5180a31f487b86671e8e35bc15582a9228a199428591e50c6d45160c381590c6e14444d68f3fa4063cfc0074d6fa28a35bc332514582b206241de4f478a2637e47f182789e3b056431b4d6f8a161d7263ec6d1106230645cf82a3135a3c7c92787951add273e5cf80690cce02fc3a086f918fa47fc4e7866705460c5c5f88f471e3a30644d682071e3e07c47f4c795043e08e4915915e9fa73f8c0084f1d8c723c727a3d0db1c46031278ecb5116c617a47a34e2385a638f40f98207188a262a63ec21923fd273e2c0930a84330f4c18b82a3041e0b4a05fc0bf043245143b68ba291f305643184219817e2e8c8a28803041a1d2c8a280691e3a02fc47c884d13ca201441c8df9043123e605f8b25041a1d2c05f9145139e01a478e84c90f7e20145798c7d1c462e2c47c8d990362102c6fc8f669c4719f433d8fd298fb02fc8a2820d0e9601a478e880515e6273c26487bf25fa2e2c47c8fe91b3123e656b8fc7172a07fc59d8b61173a2a545038b0d248a31f41148d13190211d43d088f511f233344b2832d152616542c98e22939f199c97e9187139e01a478e91b1109a279440288390433278410c8b24a363199c97e918700d23c148becb2522e74bfc1ec82a31c7a266c7528f1f1fd20ef40af9088a28b02fc5d55135818e047a7feca05226a266a7f4c40d08163d9c28887a924221d6a7e9cfe31ecd3f060b09203194a0efc34282a9001d3dde7628ea50a16436a10ccf69043136ae0318bf7127236aa7b5c7a1094a1b7a6d5cbd30ae236aa7b4c403080a3d9a4e7c7a90af212cc3c64915881a102c7b340bf922a08343a5917d017e273c7b4864d14362c727b4c20d122a2e5a799d09321ed3c162899222922b02fc4018b9f017e1efc37c8915082a282c54c8ad910162bd490e8377187e204c4cf8cc5199a3dac85c832d065214940b890a49d13011c1344d898be6296248aca0b15322b6459e880b15ea487448a49cf8ede142c2bf84850c9614f2113c09f01421092111c66725ba465205fd17d041a1d2c3df86f9017e2a244fd8ad1171e2d6c5cf8223170a35c42f2899f18ea333476d880515da07fc1bb8c3f19320af497742238eda4bf433e867b14d63f8c58f40bf817e08348be874b09921efc37c82230eda01a478e822713ee2a145ac89cf17062c741c48a1ba1ae1db441c87d7218237e4744914126023a6491e851323c2254a1c4cd71134e25944d28c05133e31d42f286391c3e1a6c28e8f050711273e3b680691e3a191c425858325fa20e433e867b13ca286c3d590cd231e00444a942278eda01a478e86f91b12089c5638acd1ae217944cf8c751db62b044028abd139e2b0c4f290c11bf245042028dfd801e3da24e7cd71134e25944cf8ccd198a179452e8a19139e1db43df8c6f06e642e444589850ece4284362860d015a030c793832b0c720f048608df922823a647b442279b121db40348f1d09921efc37c822714ea279c58a880515c6400448a83771656279486083ef08023ddc57e4915987e0df46ac899f198a33341948a93122a3daa113d0190eda1efc6b885e5133e26944d38cc518ea3334602896519ea3b6c3ed82271bfa18e41c4869b1e0b1e84719c5410dbd37f63df88051e0a33d476c8adf217207fc9778c3e871318e44f085990d3a1a6c1588e32844f35c44d28c05044e4c242f2899f18ea3b6c6628cf5134e25941be91cb18de0e241f78dfc9e3b1db4285857f0ca2) (ReplayFast.packedGroup 6 0x2ea459e8af51af61e5c1b9830b22be408c10f8761174a0a24731c2cd22810e6e05f820d17561d1c37c839b0cce19e433d867d173e398c5cb8b6316e641ec4cf89a5133a33146668e27180a31ac67a93091ed62ea43cb8789167a47a457a8d7b10460dcc16a90b91e362242731cbab172e2d8c5b9907b134a26746028c6b1a464a9c7fb838501c22ea45938ce51af6087c205835687372e7c1068b97164e0e6c05f820d17561d1437c8b631cc630648708b7320f6267c4d28cc5199a389c6028cf526122ea45d287970f1228446728831167a47a457a84a3043e26b41b981e5055607c485c8f1b03e63f2a870c6f9041a02fc3a28e6310b617fc80ec6b3201b137c2e14e63975618e484c82b11cc62dcc83d85d31f72267c4d2899d004a11d42368c751c4e3014635908d26123dac5d487970f12339459e8af510463d6c065888310ca08b449e4e639756398c40888130bda2ecc915920121be3ff61b98a9e9cc717fc4d28c051cc53c6641f834287372e7c1cd8b269d0f17fc2e1439b841a2e5c05f885b041a2eac3a287470df22d8c1cd8811133e269463a8c05105e3a1c5b98f19183218bc318815902be49242be857700ee3ff43c591e50a2e0c2c4904ffd9062494c6bd4f198c72191484c908d1d8202ec19b8385174a3b0498882a3077a057c3159089145d3a1e2ff8e638b8612545088ba887372d8c37c85cd0ba60e6c5b9881306b6388c760882f066e170c60884e309be12bc90c86bb03424aaa417c20f04124264902882e9c4719142be86b28737269460285cd0ba617b45b985c309c6125426f8a110d661aec55b864521320e6c0938ec122a134be1e8840324c60ee2676c84d1072114c0ea89e8999312543714c7d8ede273a639cccd141d2a2e3638c73141d286e0d88f1892233de40ac88f985da0ee2437c29b076d1f9e3b68df90fce20e431a8f95239e49641f291f88fcf1db428591248fbf1e141f188388bbf004c80b4471a1b6100c22743b199920324697899e84330e5c1078288817f11c45d1820d08e2086405f83b117221d0437c88030bbe2044240867923b1177e3df8667133a2d2c4d389651a46267c6628cf5151a2d748de8c5b188a352433c82bb0bbd0ec6238820d07622e423ecc5ef102117de2f48810876311c41d88b208bbf2e1c54587671222261431e888a8763086437c820d017e1d0423885f710061d043df86f916960ec42408811133e331467a8a8d170e2d746228d490576177c31e863b130d0ec6425880511f227a4318883902be0f041e890d70762160435c86b3036a077409885cd1ea648ac68145f78c72191c326848110222e444cf8481169624445ae45df933e31d45a58dbd16b9175e43e8fe888e3086423885d7164a1db403487d70bbe142c9728cfd0fce1f648d98ffc8bbf1db486b90c11bf248e22ebc0bf08e2086459285d725fd11c62388219017e08342ef85f7163a1db403487d7143601cc03a92e50fb245aa3ebc9e10c4e0d2a2fbc7410df217dc3eb8b49163e27ec54487bf0df21f7c5c285ef1022267c4d38cc518ea2594437880316b521be5458e228faf200c3a082550f7e1be43eb89db14d24b545898b15102211cc622899f24be387c6628c7d1a911f5e37c85f70eda01a43ef848110de267c4d2899d134e26a46628c75199a30146358d2312ca21dc98492650fae49ac34291cb1cc633b43d590cd245e26fa731c0730a1646c467e89be99db1d5428989bf23c20aa486b8e3c8faf1f7c80c86f919ea1db43df8edb1c4633b442183ef1cc61f5c41c91cf0a163662731cd9921e201cc8b54ced8f2a1e843d18ced00e645a2676c76d100a1efc6cc87550362144428991cb0b0a471c6764e239b7a352461b863d203933b60d88ae124ee262c59490b91e3647845fb840b11be2f4c57d83091aed1f7e3b6884b0fbe2d1686b88388bef1db431c89e10c8e193431384811022267c63a834b1689177e2388219017e083498186f90e82200c3df85df090220444cf89a7198a259467a9265203217dc5898b1508e635246228a8b19d917de3a088030bed2d165898dbd162911c610c876d0cce11c45a291870c8e212c3ef8831107227948be4b4588e20864333876d017e1d045a288310c6218bc28588ed1c461f5c91d91cb133602dc2e54e238c5e142c31888310eda20e44f2817b0b9645cc36b4b458cce278459285d7862e1db47a383d9240d11c61068219017e11c4333930288e3199c40187410df211c42eb86f90e8211c43338b450bbe464a5a2c6f9102226946028d61133e31d466286670e821efc67a85df168a4bcc41d901919a62d4c2398c451a923b6c676d25f20392d165a0866b1689177e3b687410c8e212c3ef88391bf217dc318817b00ee0b0c4ee87d90f561ae40cf91f88baf17342ef85d70c8e212c3ef8be30d66075c0e887d90af601dc8dd829d20c511c6401866708e220444cf8c75198a1efc67a85f716262c545348473188a36f46a4925f18fb149c80e47d18146027c35045f78eda3d1c97f83d9062e0a8c1508e231c7a26fa238c5cd08e2200c24044718c8e49e4418917684332e9410c8baa885f0fbc1ab4219841a2e5c59392e3017e1d0437c85f71cc608644db8cbd1022204c2f785d719da0d6c574837306c62cc48708b02843317dc9718c7d043202fc3a086f9173e2e342f78811133e)) (q (ReplayFast.packedGroup 6 0x12c11186f909de2c8c94a830b05420b4c305828906b60e44409899f134a267463a8ccd1c4e30146358c59067f1e245128b1f16362c4458a8af70dc20fd475a904d04620cfa305c0bf009213bc4f0877b00d24a5c323864d041a1d143a386f9043e00f417582532416380c07c8bad1ea620441f789a5133a301463586e12326210a185c77b13860c2c831875d0ab21eea277c9e10ef6194490a8d98885f02fc024864713c21dec15886530c9a088c10687470df2284c137827f059a418c3ae87950ab218ac3dd83bd05aa46b41a8922b1026267c4d2899d18ea33347138c0518d631645918789144a2c7c58d8b1115ee2c541fa8eb5209a0cfe67c8f4c8447201402442198b9a36a2094c57d25c902d64418bf7127a24dc3cd856f204501261068049172d02ce0428fa911c64b32024c049016a02fc1068bab0e8e1be40598ba9025247bc4084137970a17645b54129933a31ac4d28c05173e2e348ca8b730f2e33942ec8dc70432210a059c0bf009202d41068bab0e8a1d1c37c8129016620445c685f3157502ce37c80b3175204dc4cf89a5133a33146028c6b173e2e3455d8af5174a1e5c67283790be6136c421821f164e3c141f78fc1135a3a9415583c103e207cc64c4137973e1e5c5c68abb15ea0de42f98f65133e26946668c05142212541118b63019246946f88d3f0d821a4c8114129841a02fc3a38745175602d402480b30df2181c57a812910260d8c5878efd02021a0c3428a7b1af504a610680bf0e8e1d145d580b5009202cc5d486f902522e7c3cb804b0c0e267c4d2899d198a389c6028c6b09b628444218495174a2c9c1f784f51e0a3f042b18db7135a1f243b08ec48253181c3338efd1416295454c8b9f171a2bd458787970cde0d8c8af8813046208bc4cf89a5198a31d46668c05217228447a6849504462d8a059c0b310162ea437c8b9f0f2e47044cf899d198a31ac26d8843174a2c9c1f78f0507963f0475289ac816702cc5d48b9f072e0c8c2d684c904aa1be43cb8a0b14aa2a645c68abb0cde19c42f98811133e26946628c751c4e301478a8a1119ca087c09b8b0f025208de4058b62826f40541a841298be60db475a82311e8a224c02e8c3d24c211b425340b38096202c5cf86070cce1be45d491c1133e26946628c0509b628446e68dc8809308345cb8b9f016a02fc1068bab0e8a1d1c37c8ba90f2e012409b8811102617341ad80b316e646fc2f08abb1016076c0258af5029a052c1b18b0f01fa04a44db896d12f2136c5088ce5092a087c27a8ce70aee101c6eb412981fa190c4218ba507de49e46eb823d025102ce2e680b3157617b41bc8b6310162bd2059c67906b602ca09bcba90f2e1be44d2899d180a31ac6918a1119ca210c24a821f07de04345b9821912d63fdc2e685e116c62aec09b839f03b6012c33e8ce71c5108661f7821f01c20cfc0138b0e821b19e47434049817e2ea405a820d17561d143a386f90cce0124321860b026e204c1ad880b15ea0de41b18abb161e076c02590df02961ad407e85771bae3254203810c826f04dc3058643133e26946628c0509b6284467285ab092a087c4058c950b8605e43db8f89062a0e7c0ed804b0512052c50982cd22c24b8436b40498cce02fc05a820d17561d143a386f916c601244088813237e17342f6835b157602ce0ed804b21be05340a58b0f016603fc1b18af51d0e2c9c25984af007e20bc6eb817f846e44e2024c0bf16c62ea43cb8a9914aa282c05a820d17561d14264874704aa1be44cf89a5133a269c4d48cc518ea33347138c0517ce32fc26d8a1119ca12540bf8af504322dcc8f485d30cea16c4251842f157603241bc9027023e0484014816f009222d443d442f8d220e7c0ed8617009605340a584f5017602cc06e8563211a059c93890d28737255c31f42198cce3a1a0bfc21f092a199c5d4879717563a1c5b985b102fe2aec10c839a82ff185c0bf439b872e087c58790d1164d08661b68f1882ff0e5c0ed804b029a13d406a85630afa1f3403b82f90431058e5098288826f182c32184850afa16ac35a880b192a076c7c440db86c60d0a060c2ab03e102d605f820d17561d143a380b501822e5c5cf84c904aa1be45d48a0b14aa2a6459e8b8d0f2e202c57a837320fa457c4cf89a5133a269c10f8cc5199a389c6028c6b197e259426d8f1514222c9c24a8ba52172088c953884307de0fe41fb80db16e617644b58f6b01c224f41ab887b11060e440248fb10382049455d40db8bf23c147e089f505564b0a060c20d017e1d1c3a28bab016a20345cf86f90182199c5cb8ba9167a47043cb89a5133a30146358ce51086087c06d40c1972e1be45b18ba9167a47045c68797133e26944ce8cc518ea389c6028c6b1a46136c5088ce5164e087c0608a5b232a03849538843070a10ba060c21f17521e5c78a85e51532295450584c90b5a036c4218cf90ce22e9478280c10c72306487b89ad041e0a8c0f840c18b32387c23684a7123e249448e886d05fa08b43e588670eca030444140db87de0fd4587838506a102d605f885b041a2eac3a28747073602d433386790cf619f44058b9f17522cf457a8d7b20fa2c9c4ce8ba518d60aa4953840b17da0efa05ac60b0c861be49128bd11c461acc2d585630aee13bc4058c9502fe02d406d819f0f6e058c09b8b9f172e) (ReplayFast.packedGroup 6 0x1d5c87589a51b6e142c5098c0509ea12547b086e3249a087c872828900360c3c00742f7949a2a4426486f90c7219344f08b5f0ef63c7c2f28d7100d2267c4ce89a718ea348c4b282f701c221145b78f0501f6006a17bc149029602ec0da859f0d3a1a8423a86711d59081e1cf804b0c8e213c0ed861710e22f447e8867b0cfa38a48ad8dd68407081c5d182071732080c0248835017e182c4308203041a1d1c3a28223040e012459b8a3717422bbc83e8373133e26944ce915f198a389c6028c6b1a46087c1f38803146e012c5c38b5d16420bdc3038b6d0cd6211442180e107de3d4c8ef42f7a1ae284424a8069146e1ed437c8e8f0ac636dc2b987cd236633f431a862f08c20be41d982f723990f9e32883e68c17081c5cc820d017e1d1430b82030e8e088c1038ba10096012459b8aef20fa267c4d28cc5180a3a3c2be83e7a1ae2c82101c2071732081c59b820d017e1d1c37c87450446081c5d0804907ce21843588761146e012c80a88030c16173440889a51c4e1f2c17c8da903e63014672821f05120e441ad820300ba2bbc7e583c502de340a80ac6390c9a27841588aef166e3f2e83e8373133a269c7a2915f1b4e31ac4b285cd0c0e00d40118fca8d6320e431c864d0ca227841588b991742012c5778b37146e1be483e8373133e26744d3915f198a31ac4b2803519ea1ac42e686071f972e1c5ae8b6d0cd636b44118c6f10860fdc7d446b1934e25944d28c05133e331474785630b1215445c38b5d182217946d68b6c87cf081c1f38b990ec202fc02482071f962e821f3c0490c8e081c41c8803173202fc10687470e8a088c1038ba10c2e0124323804b166e2bbc83e899f134a33146028a111d1e125435886a50c62170c732814d028a0e448b042078092083405f8745040e0f9c59289d11f8701a486b86510a16273c9728cfd09be11844cd43e7817e081c02483e710c223244ea86531e9b0a9c59248c9817e012441c882f89de2c921f3c0490c8e0f9c4ea877b164a056487b867b0cfa3d9c3dbc2a907790f9e0248647017e08343a2806902524a5c93c927b067f3d9c8a08b24840f01241038835017e20bc4648207067e08343a287470096088c02486f900d2200c94b90eb1c1236dc28590d7163e1e5c7a687b71f860f9c0c0817b030a00246608ebf035e181c3464fc3859a0b241444f4d8f2e012c37c835b0722204c4cf89a5133a33146028c6b1d1e181c5888b1b15ee2c5c758c66b209920be1038049106a083405f87450c2e2324103833f0e8e012c11180490df201a409490d710062c7c75883e703ae06140a6814506b60e440708813133a2f9c5888add105e2bda758cfc30f2e0b24166899f134a26746628e27180a2f9c67a878919ca284410f84950512470c1c88b1115ba2c5c57b8f6b09460fd461080da9193081c19f8049017e23247048b23192b142c86b48c993a22c8a103c33f009202fc10388611072200c3b089d502ce0a9c5918b1f0407083405f874509921d1c12a86f90f2e182c2e688111b52267c4d2899d004633147138c0517ce42843c487cb0f924c246728a1105660b5c28e80650a82115c441888717ee230448e8865127a232446f8233094e03b41018307105f0fd406d460b841a02fc3a287470096088c37c8f4510263d341ad922b1de604046ef8e9903c5086610c8936854f05647588f78840f0cfc1118049041a02fc3a287470c16081c41782a70ec2325458f8fcb9006083405f87450c2e1d1c02582230df23d147e1c8131e9a437c9154f4d9e9a41f49684f4d95c641ec5724f458f2e1be44cf89a5198a389c60287c90ac63a3a64ac1d700e2185c02590f70cf619f464a4e8f8df21e5c26d82d89b93052c7148dd708164302153c82f03ae01cc30b804b0df201a441c929724f249ec64a82a706b60e4440989a5133a30146358be7163e1e5c36f849516222bdc27a83f5209a1a941a18e870b622c5a153c14b029a375c0679219054e47f264ac073122243046eb8bcd082120be4ea8069252e49e4704850b00ee49ec18582d304df0a8c91f4207841a02fc3a3804904460cfc30587450c2e012c37c81f3142609bc13f820700e601c40eb821b029a006406b916f092220bc3b08b1f126f1e5c3628969198a30e44c886df1d1e1f22417c1d7029a05e403887570eba3f0c2ac87bb1dba19e488f8f8b1c51081e0f989d510062fc470490eb20c6142c3ca87bb00ee45048d682b1040e0d44047922b015a204c4cf89a5198a33347138c0518b21e245128b1f15ba2c5457b86c5217e1b1c2368eb5000d182e37c8b9b16722bc41b98813133e331463a84db0c1620bc03989370ec21b1485082011646075c038816714062a44348815921ee062c33c80bb01ae2dbc5af85d308ea434c2cc4937a52e43ac93d8b23250a45048da482f93aa38242858b2300ee0a8c18582d28c171be40f98a1304f61b1459187611c7a2fc400d8f790542273c03b433f8446012410680bf0e8a1d1c37c864d13c2191c158877b085e182c1ec82c305922fc4591882f06b60e44409899f134a267463a8ccd1c4e30146358c5923aa0cfa417c04b105e0a2245acb3506e62bb2417cb2323aa2c7c3dbc21f009633948af8c052456269411c8811007a17345d680f90296293c0d181e28c1710bc05f80490c8e27843bd82b10ca6193410687450e8e))) (q (q (ReplayFast.packedGroup 6 0x1be4035918716e204dc3b0877913aa059c32981d505b217343088b611c6e128c2528b2502b23a4489380bb161a2fcc058894712ee16d46108ce4816311d466286c50402183443580ef016222dc422814f129206544db884285b3080c0248027173a01ac09b89d503aa194c3bd876116e2083405f87470e8a081c8c38ba70f2e0e7c02586f9029a052c05d80d716c22eb471b8b2517e6125487b846309ea154410cc1af0d1904de10680bf0e8e1d14024820700961be4034813709da2c941e8821925ca05e486085111ed108661e889e1062a4a5c903413796e2461c5ce8ba70f2e04dc4018bad1c6e125427a8db7164a05e667e8ec5252e266a09bcb71230e2e9c3cb864d0ca227845d68e37092a13d46db85890aa61d6c1518b2480d7083405f87470e8a01241018207073e012c30382d9041a02fc3a28607004e1d1c0248203073e012c034806b07ce02fc10687470e8a0124101802700d201ac7828e0921d6142c926833e80d73c1432889e113ca0c549038b24804f083405f87470e8a01241018223004e2bb45cc8207170a2e6c1cf841502261be403585cd09da1844274860710222d6c8c98b6b133e26744d38c751a4625942da86b101c204dc3b0877913aa059c0ea8ebf017605e48d28cc5148a2a243628b1f0c1a449c0778b06826f4b944f290eb163e43048a0840514d501ae1038b85073e012c37c821923262dac09b8811133e26744d38cc51a46259426d85b501c216cc0a58495036a01aa358c9fb0c7219344f08b5b0562182a10cc207073e012c10c82d98ef2275432981d5029a052c06b81790d6108661038b85073e012c37c80691e0a086416c83e787a227941f2850b0c6a469c36b814885b33824875850b249a29ac8a08b1e84330e7c31c864d0ca227845ad89e5062a17946b882a1133e256c63a80fb1c0e05220dec80316b9009e0de82d90f2e083405f87470e8a012410182070df208641f385cd0c2220444cf89a5133a33147138c0518d6348c67a878919ca2844506821f170e2db433588451ed6128c42180e118420fbc0138b0887cf02fc10687470e8a012410182d9037a0864103839f00961be44018bad16ba20444cf89a5133a269c6628c051a4625947478b8716da158c3358d1f10890866103804b0c0e2e1c3cb841504aa1be44018b5d0bca35c44cf89a5134e3d146628e27180a25943b28cf50f1233945088e8f092a158c2e187cd0cce0b5c183869b1e12237a0dec2d9041a02fc3a387450092080c103839f0096088c37c81bd0b9a13b430884e90c0e20444d28e27180a339410f82190ec20f9c4f2865125c90f9e37c8811133a28344d28c0519ca087c4cf8cc519ea269c4b28d2307ce220210cc7971d1a0862440d2e5252e43ac41c86f9102226946028ce5043e284498487971c4e1e244cf8cc519ea269c4b2899d1a4631ac63a839f082a095480c888100ee059c0ea8bd11a06284c8728289031a054c17c86310f9a1f2c33385650eca210c16e80b29a0707c43ab827b0f760bd42244bd184360a2418784390f76366492a48818f2e0e7c20a811305620c54150828914261d5c44087bb094a182c335884505aa3c24948884287cf0e7c20a81130c722784158877b062a0a841448a1317e222041f38a0d818a2c521f3cc750c160f9a440ca0d1c7a2c5a305c66b108a423434e816b18a50f9e4d58e3d163506f610680bf0e8a012410183e705b2083405f87470e8a01241018207073e012c30581bd0ec21de44ea8f4503aa365c0a6814b01ae05e45d686b1994a162431a86311a3a22020dec60b05b2083405f87470e8a012410182070096088c37c8069100620e494b8e0921d636dc28584f5092a131c508924d180a26946cb8813037a4b246f2810108763d4a0dec39f0bca06f4574901706c646b47c5905c8c170b6410680bf0e8e1d140248203040e0e7c02582230df2193432889e10ca61dec18a82a100d2182c5d68811133e26946628c0519ca3a3c10f8db70b120a242a98a130eb5182e16c820d017e1d1c3a280490406081c02582230df23c142cf8d97102606f49648de50202182c77e41bd873e012c08985e513562ba407d8363029641740de860b839e4b722cfc99f134a33146028a111d1e12546db85890aa218dc8fa816101210b6610680bf0e8e1d14024820304462e8416c83e793ca00ac328850b00d20e2629e82f78ae64a9216cca031522081c37c82f705b21734303881123222dbc4d2899d12d62f8425184a5180a038459186e1043e30846ca8b0a85b30bdc1038b89073e012c37c82d90ef227540ea814d0296035c0bc80e116be35c44cf89a5133a33146028d2309b61b7c422849516de13d4652858885b32e2437c80690712200c5af8d711c1226946db8c0505b10e265c4864d0ca227845af83151ae2269460286e10dbe087c24a828909ea284c6db85890aa61d6a17bc20717122bc45268a031522132437c87950f421e8c17b85cd09da1844274860710222d7c8c88b6f133e26741c48cc518ea348c76d884516460f9c3b089d51b5242840b382010c1a2fdc0768bd287cf4b9494b875721d6284c8609141250a10148da42f78f461e843ca820717122bc41cf804b0df20bdc1f389d503aa05340a580d701c22d7c6b8899d17ce348c4228b6f1bbe20f406d8b0a87cf2e2437c806910062d7c6b892971c12) (ReplayFast.packedGroup 6 0x39c67287cb05ae0c0c44182f79ed624f20cac371019231d46669027036e434a05ac67925fe2c9202cc0490c8e00b405f820d0e8a01a4094929721d649ec7b391ad1b322c92016c0591732012402c802d0df2088c01380b513aa0a9c58f40b19026267c63a8cc51b4e1b0c100839a80b31be410680bf0e8e1d1426480490446009c016876106162bbc17b8ba11006136c51b8255016201640ca863d16b90bde37c80bf041a1d140248223004e1d1c264802d016a0c2c51b8aef0ec209543488ba100b2365c409907d0b9a0de4552884f09e219e480e4059933e26944ce82f7198a389c6028be700ba014c02c805f0d8a42843e587c92612284467281f905ae15042b78457126a24e4460891d127a239411984a7060e0da41f98e1886171be410680bf0e8e1d1426480490446009c016876104aa27540b3830b07ce167c0588d9710060d22058c797133e269417b8cc51c4e301467a86c521421e243e587c91f6a4c245088ce503f2080416b856500c6222c44384571f52246c49288d1000e19c423b84a70466030c058459f817e01241118027005a1be405a89d516460a9e4e882a687cf02fc10687450e8e09540248223004e00b43b089d502ce0c2c26486f90d220f9c17b8d97102641f42e68379154a337433c84f1900647ea17bc797133e26946628e27180a33d436290a10f121f2450882010a3a0bda1f3c6910df22a445018a4d156e0de4409899f198a31d436290a1100608045af85ed073711d4306806307363d6a185c6f915e23d4453089d3153e0f9c574830b102236a44cf89a5198a389c60287cb1e2a3394159806522290f9e4e98a6109921be434883e7085f200c57143e78bda20446d4899f134a33147138c0521421f2c3e48a1108ea0acc17bc5411f9d02d631c864d13c21dec0ca402d804e088c024820d017e1d1437c802d07ce2e6405a8aef1742200c21782f709b7365c1a4c06b06922aa217bc415134a28dc7138789133e331467a8ccd156a2e1c5ae83791e2a0bdc31e909121724292217c86125760f0441c40b590062bbc05a83c1257502d65d08839109e02d4409907d06f22a9205ac4c917421a444cf89a5133a31d46668c051a462cdc55a8a8d149227fc5ae90ed142217b40648495036e04345b68f6b1ae6039c23a8df11e361b0405a43e7805a009c11180490df218e43268195832a2bba1a4cd71155d0bde69f8ab4832b2ad469f8b5c80d717cc2f68b56805b01a401382230092083405f87450df200b4576806b05ee2c7c86b90c1235a3a648758a6a81c701a4217819480d72acc31c864d1a7e2d6a016c069041a02fc3a2806b05ee1be410680bf0e8a1d1c0248223004e01a403583e7005a27944018839252e47ec4278811133e26944ce89a7198a33347138c0518d6348c65f8cf5067e2c8c3cb8a1119ca28343c4901915ba2a8c58b82d9019219ac42283490052210c07182dd18d10cfe87589e52182101426d402d805a0bde28582f725c900b601688611072200c1e0833e805b200c8fd802d0782435c8d7402d902226946029309133e331467a89a7197e26746358e2710064a5c875927b098e138c5518b230f2e28446728789043e2b741bc802d19d640ec58b91ad1f7900b66668c750a8e2c4458b8b152076208c8138d730b62032416a893d0a46360c01644e3a52e49ec87588392182450490a80110d9e4bfc01c86a30d4a13d21f3c06b004e088c024820d017e1d143a383e709c613962858e0889c701a42178f0510061be492690eb09b62c8c3cb8add13b628945348aa316362c5416c903b1eca17b4064915f05aa46b44cf899d043e331463a8ccd17ce339c2cc859b1be242e457b863d0d82039404d8f2a89b7279441c90c1228210d452f921500221b3c01c8bd0885f213c09485ff1072435c7ea43e7841a02fc3a2804900d6200c01382230df20654430883907823824285833fa1ae2b745518b1505b203248cf419580d23c1409486790bfe49ec31892e9201a1ad2035c0270446012405f86f900d6191c5218811133e193431c84ef15462b7458a8c75204e2c5a0a7cdb70b12154c3aa406b8092278432386510c9a18e403480270446083405f87450e8e1be4782806b13ca053c2e68811133e31d40ca901915ba2a8c7838b148503032c2cc4195862a0a8406282032116259a0a7c0bf029e0124328806b13ca083405f874713c20c54150874500d23c1432386530c9a18e401382230df245d40ca8203067e167c27282810b9247d494381050a22375a19fcd9710260c2c1bc925715523154557430b95d217cc54f42d995ba0de45514203854638f20cacaf1156e34fc5af406b8092191c3268639004e088c10680bf0e8a1be421784ef164601ac2e684f1102226946028ce51546087c0ca866715ba2c4458d8d4b1629065605f804909de08343a280691e0a194c4f087471c060c2c93a406b817e01ac0a7c6830c4e4a92035c0bf041a1d1403584e50b8501ae10680bf0e8e1d1401380691e0a1be4024864709de2c8c3cb814f085e194c4f0865100d60b0c164828906b6204c927859e829f087c8af90ef0b8608e42718107007d01ae27780691e0a191c32989e10ca21be4701830b236e0a842cf4027804e01ac5d1413785d607bc129406b804e2e7405f8ba70f2e088c5798a9514a2281c10687470e8a012410182071716)) (q (ReplayFast.packedGroup 6 0x43e6049815f0c6218dc2968bbb0da219941de81871e7e43d687a851700320aba87ac51305560232872c6191c514386149828f05ca094a86ec7610fdd42fe1c8913a9cfb0e8473e50298c2a40a2845c04d1f2d25161d0894500153546428873d0b0635427eec3111fb91d6642983a10636246434681b10eb134863fa8d210fdd41761d1861b2179405e0078013202d411e30d804b0e863b4434681af034a3a1280ec00f002600444c55017802226fa80acf5b0329403629a85889fbb1cfc3f74fd5862a08446a64fcb890e01da424c6170b0621227e1d2a1164933ce2bf8cf29f7b032c31e859885033b6c7db8bf71e120a027dbc76504021b12603c5cf180d07d638081f49383174c4e043b18bd20ec2440cdd7110135563428d549edf1bfc6694d038e86186c6814bfb868603c40778bfa9dcf330c7ee49cd86e227326d5cee71b55301e1b08c06938300944e0494590ae251279fc1611e7d3c861b88f209a5f0c3c69748818e2e45c21c1c383110102fe37d80be89d712f42754f69880643727b2c5d323cd30063a88c009c77214c71d4c898c7a322263dc5cf18f500362f5800c9b8717a46e145698e1e15a2269c5e709a5386e42b8f6e8bb7176c70d4a278492289a3f3c84d0fcd3d862e88d429e9b05649344f458f0a47b279ec38b22b53c7e37e88169c4b160c7124a3f849228fa3efc84d0fbd2ef61918bbc9e03025c7db4e6b833e39aa73fc2d11cfd3bb65fb888317a608b44324d4d873e3532756c7cd0d2e1092747c0cb0c7a4232116c79b045a1b82746c79b13b21b82703ce07217200040768f289c9b0fdc3d188429c331dac6fc4e078dfa3b6c85c89870329380e2e28f010b9537368bd8b6f156e46447764dc98c0a171496d85c29b331fdc3f185849ae732ac1484d4ba4a2148c8694c0981920d846044d3b8c363cf268fc6191a070e944134ceba4b207b43ae493b90a2160c49d8826992b215430c83a3104d315624a856309e524ee49d86bb0d66060c0d081dc927721442c1893b0d6604fc81a84fb08b643d24a2c31b05220a4c0f590790436114c167894497c7186c0258daf1b9a13f25e8cb73232a2cf48238aba975f2ebc5e88664975f14ec5d74bd18312060c2294baf8a661fda5c5ce6502852e168ca9234956711cc7264a5796ba2db44228b8694870c1466a4a0d9bae003c8d14a078c6218bc47691dc8d63282c54c8ba9172e2d445b9929d0d61266e1788252867f0cfc55d495b8a761e4a49bcb97243a24da48dc31f08a1221600891b48d6311cc2e88cd3110a25dc3b287630d61239628586450c5d0836007820c91932324428873d0e7e01441d181db0c32052c35d8e29035a48c2464c38f0e7a1cfc02881db0c32052c0a68be301f2192406e48b783d600f2440d11d24651ac663a85970d62166a417c5d316bd1d1e2e98d3b21191ac60b990d28d4b0d7c579462784220b4a0aec83102ba18c2024c0cb0091182e1e78a2e8b3f2e1c0e18ab489e32cdc1b48b0889df148c96b44e58aba1564230809089c722ec0e344dba1323b7431744778a22287a1f4c9dd05860fa21f3c1a3035a052a1e7c50b22d90e6e18a8448869314ec317433f96c62dcc8138af4861718a481242b584e237e2153cb630ba62dca111ca8925e629c2106c0110026254a103c1d90d7104a61cf845081cb144c1e740e381f600ea05fcc051c4e1e6c37082d70f9502d619680b38d82166a024c0c30c1900b60c781c6804f08340138b91004e083405f87470e8a01245ca802d17062e3c5c9879704aa1be40948a57156220444cf89a5133a31d47138c6b17ce2014575837901c6081c05a87610ef227543bd809b163a059c3b087cb082a0de45208a8513ee056487b91270cce2c1407282fb01660ad4159889a816b1be410680bf0e8e01240138b950e8a00b45c1812914ae20444cf8c75100a038c1038069163a4a5c05a8e08840f2ac457586390c9a3c1c5ac4129804e083405f87470e8a01245ca802d171e2e4c3cb86f90096088c071812913aa075410389b7197a204440985cd175e377c90f42078ef61de4103884307de366458e42078cce4bfc58e4129841a02fc3a387450092009c5c98b95005a2e0c1118aeb01c604a437c8207136e32f46b8880316b1081e0718b8f17261e5c103884307de2c741e884e52181081e33388310c5e02d458e4129882a044c4fb86f90c72193432889e116b22794158877b062a0a8487c85e500d2267c4ce89a718ea348c4b2860b16d23c144a982031639038e4308b1d00b213bc41c8c95239d00b65c8802d163a016432380690252038c86b84e3252e43ac263402d97262e3c4028aeb0c8e1e5c0258617040e2ccc83e899d18d62c74016877913aa1dec4e881d721ee199c33c867b0cfa41346e48391160900b632380690252435c27190c1252e43ac93d91410822437c2634027805a009c5d1417998ea3c1a013c02d0092009c592805993aa194c1534027804e01a401680bf04460124106874700b205e459241958d8a1834361417982f2144c0bc80b58a160cfa013c027017e00b4024820d0e8a21844648fc31649016605f802d105e0122013c02d173a02fc5d3822315e6009c02480590ef602d44018b7113aa059c3b086470d222ae454a8a51140e1be45b091fb032a2cec1f28f4c832b03245f984750f2e06544a389771322) (ReplayFast.packedGroup 6 0x1ffc3fd835f0f7e2cf47028f7886bf1fe43ff817906be011c3028ba51e42437489248f991f20ef2858c513245e1eac8584f7996c62e7c5058af5167a2b6454c8b0f232e2e5c11484751b3e23d46628ccd1d063c6c549898686bf04143fc87ff0ff62a2c3fc87fb0ffe0414023835f22793c862058e409b571fdc3f682e906392a2e5b18b9716a211cc8cb4105a31a011c0bc8a8b0c0a1ffc26487fb04aa1fe472f87e91b562e34892868516c62aec59e8b0f020a0fd415591cb1e4209c41e08f78a24b449460885c521f2375a6d5c7f90c0a1ffc1d2804b1b56449460890f9141936ae02586830d0a2834720831114be336a3f4c605072616fc3f48d8d182233660848dd6820b1efc5b18b9f14162aec57a8b97167a2c3c54c8a550bce0fd48b48f2112c226dc1e083c3078a04143338e4d10861e846d541058b8a38e48ba81051f8246ec1768e3c95171ffc5454bf3a3ba18da545d1d10ff605e43fc8ba50e7e1fe4023880f1cbe3364341868516c62e7c54583a517e52a2e8638b3d161e2d446bd86ff08e6390415483111fc6297c138828b1ef207cc1e08a8a99b344948e74bf3971a471c3df8a0b15762bd45cb8b3d161e2d4454c8cd901920fd437f84730c7618f479083c3130e2fca66cca0b15762bd45cb8b3d161e2d4454c80c908e6070c1fa86ff1c7e336479089410ace0f0c1e28c13130e1b0a8e8c04702f20e4c6c687f90ffe16fc8e78ba48fd316fc1c98db30b96380c1a982390c6e103452f81610fd116fe1c98d8d0b7e43728e7cf1d21f205a22dfc3931b1a16fa8e3d1c7167e179c55351c78bc617c45544e358b8617144768e34a38713ec27c85310b1147069458342a37b47549208842a36f2cac84a8ae282f31fe40bc8b26a36b1c5c190417982f246328d8c5e722d116fe34186850b7e1c5c6d949cd8bce273286ec6830d0a486a6c6c40b1b1942561ae83429ebb477c8b34e6787820eda71cc5c30b8a117c71aca730c6d05e63ff81791ccd376694291411ad30b3410e4d55a1ea18c4317815f0a2230040b44c33859e0872603c5c311da18ba5e8c2e905212e162058320929f0b441f6492785a2256a42fc1011ad10dbe29c849282f31fec02381790ff22e345cb8b3d173e2bd45058a9914aa2ea494f8ad90df64a741b7901f0ec20d7c55d80c90bce249c5a88047236a217c15592851d8a1d5c10e85111cc61eea42fc605135a37246aa840b1f810d7e7ae8101072a3bcc34184651d9d05e63fd8047101e09541af87f9171a217c5cb8b3d173e2bd45058a9914aa2ea455d86fb253a03241b885e70386249c5a891691d56242c4b08993136e0e4c78a92a714c619c433783f523462f4c0bc8f211f4a46c2493c56d11de1d8c3b29171127e23ac05a48d9807600f41aa435f84aa044c1d287f910be2e5c59e8b9f14162a6452a8ba91d561bec94e8b51171a11cc2f1856d11de1d8c3b29171127e24ac26b80451866165a036c451089606040ef4047808e1fe45b940478ffe1fe45d287f9173e1fe45b1880f1f862fe4023806d0ff62f443fc85cf10a62bd45cb8a0b232a0d7c82e8b51170a11cc37f8947232e38e4662831b0e7e1e5486e86c280db2f444078fc308020e3c1a88353242201cc03a876f139e45ac03691590e7e1d6484a40478ffe011a1afca99161e22cc55d40478ff21fec5b18b8d17a2203c7e18b9f15ea2e5c5059195153229545d4929d124e2d441af8b0f11662aec0238ad90e86411c5f148b3849e251c4a78ccd1166301a1afc401071e338c1a880e1043e296c71a8ce48603144431a40478b9e0d7c11487071bb21b8471c8e3701d203c44bb897d12fe30142528c7512ca23644dc8fbd18f60bec49e80470602220a8b3ca37108531f615591b722ce1ea4008815f077a31f476051bb82c2104400786cf077239fc6fc51b78f560aa48b34c2b887a10424adc79312b630aa8dac5131c124a5c92c920b1b5d1b36760807702b21b325e8c7ff17a1306e60d8410a1ab1c1486a51b397fe12a28d8c3c517ed469e81282aea3470fc417e8424a33f0fdc21251938ada2fbc3e641fb97f23f0a023c87b1106011c0fd8268a2fb128c36f517b82b20efa5e8c7f917a145de4c28768a2e718f40df869ca2e325844c987cd05fa1074338866f17a64bdc5f7441d936e264c4b0841d0d3d45b60dd869e883b210c20e87cca20f331463a828082f30dc437d87c90f961a4c17e81789b57070c7c78daaa03f407c74148ad87ea0d745fd4179838603240bc869d115a134c092819b220d45a649f88af11d627328adc2fd0f952f465e88af4a273144c13c4bd197a2203c5b98b8d173e2d8c59e8a0b14aa2a64863929d1752173c8ca86fb191238dc25284a31f7e23ac4a4897914b63394070821f1842298c1aa835b072a0e4c55d921d1be13efe2e786fb1c6e12944b08993136e31ec7268823127a3efc44150f58da2256a777c43d204a361405c4e2f80920ca25e8c7f916e61fe472f913921ea15442ad8557101e3f0c5d282b51bf205643b086350c722e345cf8b63218e2f447178b510e7a186c82384f315b2487423187011ddd44e63fc90f5101e3f0c5d28f1d8a223c7415a50f58ff2203c7e191390d1a1a2421e81ab035e06c45dd83bf204a18d41f68073030a02e487a5139901e3f0c3fc90f91af62e94892cfe30ee209c487b8bbb1221)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c226428785d60b941df845103b60bfa141c38f0802002442a87fb0ffe2f6426d8e65192a076c30c88c9050e0532121c7fb0ffe1fe4004824310a20e8433d867d10de0cfc30a873d0b06209c7cb8a4f05060e9c09f902906164262141c73d149e33f4141433f90de1fec3ff87f9151621bc00483a10cfa19ec12188510ff61ffc3fc86910e7e1ac40278d7b06220cfc3838a4f22c642242c0828d1fba0b3c3c8470786221cfc3fd87ff0ff22f8c38390391fb90cfe19f8e4090df00241d082430ff235cc790918c87431fe41d08ba48e0f0c445f187ef116221bc3c844db97b20bfc1a943a184861fec3ff87f900123c741c983a123fe0a8c3b8834b17e23f8c68e84c71c4a136c54586b190a21cfc68f44db9e3a35ec348850d067f0fbc19f43a18ff61ffc0048f210742004c6eb8717098e12444c183551c4a0e5463e42438ff200241218ba50ff619f43fc867b1af61ffc73982a909b61c1c5d7908912cd136e1db83bf02b218a4316894f0d61090e3fc8ba50ff61ffc3fc800904860e4c35684db175e0bd44b3c79305a228bc477cc0111f11ab61c98bd9240605648608967129e123494289ac872701d432290f6848700243fc83a11e0a18543fd87ff173e4a741218a870aee49e428886390c8a4264517921518621d8471c874309e613ec231804b12dd090e3fc8b9f253a00241d08f050ff61ffc5ec8e65072638e43b0824306b223bc1a843938c2a1d0c1c98bed104e0d4c93c86ad1a760bfa782c7f90ff62d8c00486910ac139ce2058d87055232ac67f835906a20e547394eaba2b209c43ad49378df224dc3b092289223215430a8e7d192a422a186c57d0d4e436c186891100ed3816509807723924ad44d68e051af5352e8c18b72926f01345cf8ba9232e118c49b42838e7a0a0c6bd87f50fee0bbc81c894f076d293e8448a4f082133f639e82831af61eac3fa47078c8a142c956908908220bb43af46b199fa039495445bf8e0e36fa26dc4110cfa057c2df86b109b52ebe8d692150822426433e90f6867f2dcc5b18a0b15322cf45878af515762ebc0e485d5078a0f0c47a8c751a960cfa71ccb9f172e2ea459e8af5203e2b625d7cb3d07ea2eba702c577095a2484832496f973e2e5c5d4833f12de383a6f1c67d0a19376610a917b091936ce545894590a21cfc4a28d1f009d35ce33d8d558cfa35ea006cb63172e2d4457a8ad9001a2aea63ecc851bfa083480e9017001a3dc2604c2cf04352fce84c920490df253c4374be38126025c1778cab077e0edc146815909192ebe5b98b6315ea302455d4a4f85ce1fd2503cc19054a0a6c902808e8e93004c825430d861a11c2143c749050e11424d5c3a303b643924c5c2a317be1d724c1c3931b66297c1a946058d2218124b3c5131062426473f834a91df0e5417f46b1a42a0a8c73f83bc8c0b15845b145bf82be18c22b0cb9f172e378c3588b9e8a1b110c0af920325460232221c093012a44e21d0c15f081a409484c92ce86eb025487c400b90a60e84005831b0e7e1824690804f1ae500263fc8009164d01b6189840700d90b164ff8a49151a224210ec9f714822a144484105924218da004c7f900122e92023c03f0076172a004c7f90a1a041402380090c0a087482e82c50d061a1485883750ac227d2162c5c5182238e453985bf17b20054202810a843b011c00486050ff2110c08282c50d061a141ba87ff0ff635ec20182a91b0e484465580750a1608743ae91810a723c148e642c58c0a170c2e284b3095e16fc15591650ffe1fec6bd84031bb2361c162821d1d9116fe8ba92191f82100c79f40098ff2110c2868105008e1fec47780090d061a1485883750ffe09442b0c01108063902128d1cd0c1209421bac6850d063f04201800e84a326fc4a6898b12a626ac4b38375130500260238a070da216fc2b08019055631f478e821d098607c48ee8251001223e22b0c0470ac2142c3b78bf31e8e00fa477c7f90ff604140238b6311de1fe45274561808e158450344438ffe1fe45d28047175e1a1434181050ff20e84062850d101e2f8c30287431d5642f46bd8403061e0aa46c383b7077e32ac2218e65051634ec0f98a730b8e12545cf90c717523e847c54be3808e2ebc34286830ff604143fc83a1018a23bc005831b0e7e42c4304804f05220a4c52f8fc1116d23be3428683171a35ec70284031b0e23bc7874baf8ff22f8c5d78ba497c71fec02381050ff20e8428686050e86304485e85c517c629cc5ec840525812ebe02381050ff20e842868a07175e293e3fd8105008e293c6aa82ab1d8a3ddc3ab851108061eea7c5caf5161e2aec7bcc3611be138165c68d7b08060aa47e089ad0a262fc43af88ef8ec21e545cb8ba911de2d425d7c85306361cfc5d74e03812a024c0af808d04f20abc2968dca949f011c6d7850d020a281c87a9297135a16fe7e08161080a100c65281688ac319940ac86371c06144c01d450d8ffe041420087f9008e0e3c671810906a21434341928f1956361c5d2450d8a1a041420087f90ff60e3c0238ef319c6042489e86051b9230447c580108a1b011c082838f19c604242008a4f06a216fc6c680a50e2e4a0428684b90c6e18bc0ac87f90cca14cc29b853b0ac2288c3da885306361cfc3fb41058ff204121afc31102f308f41484105964e05e408287f91cbe) (q (ReplayFast.packedGroup 6 0x4ae2101c0a90c121cb4390810b0ff20e4c8ff858708860c2c60c8203001e39fc309430b861627cc2898a2e888747fc03887ff0ff2024c2218de3011a3cfc0d180df1036186435d460982161fe4054839323fe1ffc038873f0126110c6f1808d1e7e06b420280df0e0e1824663473f8ac2480c1d085a90eee144c00987b3145d1c1e054810b0ff20e4c3ff91ff00e21c1c40780930886378c0468e991e7e0fbc0d681a3040618e405d80df0782397c39f86f509823a143dad0c71752298c56c8b3d243a0d74521473f9cbe203c1258e8516e62d8c5318b3d16a20d742e889428e0f1c1c2b083a1129e4302383c40d1bc5139637687f082171fe40858ba486eb1c1c5b1433f80e6268a085c4e5067e1fe4054872702161e9c15584830de21d5c2b0823b0ed610141ba4707971a173c5b944e5867e1fe40858ba50ff202a43938f1d0152158420284e4876b2bbc0648ab4867f0cfc1da87f901521ab65d284838a221ec461a4429853e0ef21dac33f012e042c054842908020ed42ac82150aaa20aa1dac33f01521fe41da862f0c6e1b440ac816100ee024439f8483097611821dac0a90ff60ed2214c0a902160cfc3fc87ff012e025420887fb076a1cfc0b08c190da22eec21443b591e6144487a862e867f042c19f83b5080a100c00843b58ff22e9405483b50e421cbc19f87f906eb02a43ff837500224ae46198612876b042c3fc80a90ac210141bac7ff21f10cfe08580a906ea10142018561067e476a1bac7f906ea2e9419fc0a90e5a1c843fc810b0d5a057c0b083b5067e20c487a8bf08d5b02a439687210ff2042c31b86310a5a144c87a8665235a061c79f808d067f011c19f43758ff2042c05485610ffe0dd2272c15f09c915861218a5f18621bc2272c0a90ffe18c431b8bbb0a5a144c33285a90867061c47c8f3e84f30bd43dc410b82161fe490180a90e4e09e43d686ef097602445028ba484f302a439382790866214c3fc920301521c9c27285a90ac21b447018243002612c418987af1a4109e6054872704f210ce67b801102be2f6213cc7f9240602a439384e50b521584219845f04f218dc3d781590de21994172853b0a661fc22d4c03d007e1bd22b0c62f0c62057c121845f007d139690183a10f4e09c44f98159192d10ce3fc86d101521c9c37a86ef0f5e32ac157815f0ffe2eec1dd410b815210cc3fc92030ac216a404a84bf0b86172c304810b071e0d443fd881d048e36bc27286ee8b531fe42b087fb0b522e92141cb8717420a0c5c845a9a40602a438390f50c5e20c43a78a05008d158605487f90b5215843fd86ac8f23206c225473f81524acc6d7860189762f5a2b0c7f9174a16a405484330ff2480c286860121ea0e84309872d0ac118063fc872107421dd490845a981521fe42d487f9174a18c40af84330ff23064054883121ee0f34752803d007e27cc04786f523d60cfa219c0a90ff610cc30087f9240643d46d78791012a12fc47985c30b961cfc304810b103a368a3c8c0a908661fe490187fb1b5e180487a87070e7e1ffc87c8bbb1b9e476a39fc6d1256644cc230852d0cca20b44e34707a40614343098605802600440234601983218bc3188605097e18042ac91dd1b4a011a302cc190c621ffc3fc815902be18148ed8a07076e123495c91330b86207426d46058c6205640af862f183220c428580472182123495c443388661fec05487f90c0a1ab63568ba48c0b1fe430246ad91e6260487a4605815210cc2d4c5a91749180604b8095124218ba2d4cc190f6220c4502809088671fec05487f90ffe480c87c85a90e5a10cc87a8bbb07420edc8ed84db054a32422d4c7f90ff616a4219c7f908662e921d0d2030a1a184c0098011007e0e822d4d0f5174a480c054850d0c261586009833e89b71bd437782f30f7110ce90180a90a1a20c419f872d074200fc1d3ca050f6600421d0d12d1d8d0cfe2608ec706171ecc6bd42458de209140f785a9214d0a1e3358c4d1d610a0e6f58b4a84871bd465586ee842b15642aa86ee82d31bc42ae86f48153203c7e187fb0ffe1fe400482430cf2180477c85c5061a085442a80a9182238ec7118dd708060c2a054c6790b8a0c3460388ed0c8a426486d80a9076e10042018e3502d2076c2a786ba842b002412186790c0217143fd8287042a1cf449d4215848600243008679050e30442e2830d1bae08543fd87ff0ff20a0c8448ba5072647fc90a8a2f00e2253c47742838cf20a0a186c15f035a2f6210ac7ff0ff237243f4810908ca4abc10a8dd9076d0a1e00482430cf23be4476863702be18046039099015219242e287f9050e3aac5d242878012090c33c8ef911da18dc0af8601180e42643fc82871862287c5d242878ff219e43ff82838d5a2e92121ce5f0ff20024121885505060a1c333867b0cfa0cfc30a8b63161e35ec1868911103e3da41e090db0c8a1af40ed8d4a867f1fec3ff87f91b661812143c2430506002442a87fb0ffe1fe414386151cfa38ec711830b080a100c6bd857708661acc35d88272132076c49b430ba1b62f64901830b076e057c0ac87b50f163812143c24305061fec3ff87f9050e2a2a185c39324210a1e0048691048603143fc87fb0ffe25142b0428380122154200838f19c60d4414382830cf619f49474283871e1004004885509b60a0c0ed86171c46) (ReplayFast.packedGroup 6 0x35c43ce879f133e269c4d48c75199a259443b8f1b21923b6c1628cf1837633c46bb4d3b94862d82636cba3166e291e8f88c6d20991dc63b88a470fdd347e16582d1089d342e02c9061107134262bb8eb8910b004c44249a19bae1c5c4d04cffa10e408c29285271ec933f6551862315b933de08c8e530f9102c678d80b0844b0c141128fad084932b636f8c6723e132861b190ff133e26746628c75199a348c85c8e8f1db62e5433688908253073c0944c95a36e2bf2648c06b155217945574c7f81fe4202302c00f0c0931f663a8ccd1c5e165a5f1c79b17c507be0f7824a989b27543ae4c338d2e1f32332c3cf0cc930466a681eb04a5301e57f836315c92ebe585836315e1001e4438883000e2ebc0779010972b12945ca4bed8f1232b43e587c9210e2fba5f1c2310dc12f5e7d487cc97a309048a545b7806e00cc2db8a34975f24f443280ef1ead2e5633485b296cf00dc0198dc514692a2e23991a490df2a1c5d3886f17252a1e6508ff515ad29fe2b08ba70b0f2e4c3898b4c8ac3161c2b08b4e94872d3c2398b94945f12546f54a0796b62cac57e8b590dfa47c2500cb150bca2c6a4f9cd1d1b6e26ac7e684f2938f2b846f58aea8b0f1c342c3466d8cda425a4d5cdb72291268e1828e8893433dc463f8dfc930700cc431496f86b644ec76c496795824664827495b8e4e2d243898b8e8e0f0c1456c41f7894603c40778eed18d21d940fb8da8893715b424d8d9b0e0e1a7a238c73108e125165a6893b9a922e4a49bd26f16bd249e0918a58918f231c227492180960a3248dc729004d24461c8804b06bd23be5308fd914b9232618892269163012c7cb486f8e2a2b521d5c3ab051521565de8bb515e5214e92b8f73153d20b61cf89a090571c345c8481f86c62c1a0dcc1b91f512076291851d0d35206e25884608fd32bc43868aea8f23183c7f34759971e2d1c5b4870919a51cbe18b820f05251c9e37e8709168d1c1e0dd8bee8dd3365c61290a08da30c5c14982cf0fe11b3e62f84d68d5b2e5c57a8c3f15b1186687788148b0f1c645a345618e1e2e52260cba90e1a2e5a136c315089209b41694493839e37ea238c23f0de5110e0e08420874f070c558438f84820c8217fc2ff06b10dd68da8cab17a1080e3d98e128217353c7304051962e2c5457b824f154500363d9875e8017042c005867d0152003439382030d0a1d640d8815f012601448c687a7254642d2128c0930c11002e054810b001a1c9c300800b19ee0042005c2030152003439388530216180412183750d1a1fec25b800b097a15843ff86190dd209421bac60106ea004422143758f5e0c4c64388b10d4e11c2006c10b074e06c40af80a904060694049800d0e5e409440d881f123500363fd810b074e1a1410181b10ff2057c5ee81a5035e19f404a866706ea0e3c24a84c108be3e5431c86ad00190e3e08583a70cfa1a141ba8b67040601440d8815f231a4a8c05487f9035e024c33386ef0dea092c062838f011a33fc05c875301763e5431c8ba916e62d445c685991a1637b21c7c51308c2124c7ca437582160e9c34282030362057c8c692a301521fe45ee867d035e199c2c3808d017210f490880bb030a142c06f8f95208e18e4645853320da12545b18b7306ea3492028c38f1e2500360288b6716c62dcc0068d25074629fa356c0c517522e5c5b98b51171a37ac6848dec892714dc2494587a31a144c08583a70152080c0d88f950962118429b921088ef0afc15743a7840646343fc810b01520e9c2c387210da211dc241801088ef02a40858203231a1fe41d385870e421b446bd87f90e421b4439789970aae157c479847704961d7c525895b08020e3c1d987908b0f18042b082430d1a12f42de8fc113ea1fec3688010874f02a43ff87f90cf219ec1d3872f0e421cb436880510e2e375c63e8d9513550e9e33d856104860e9c33d85870885080e08580a904061c9c3fc86010d9e33dc35680108d9f02a408582030e4e18043fc87ff231a1e9c786830b22d60564383867d0d9d1ed659e83f5161d1cfe2d98afe8e0f15842c390a68dd30e4c67f46018ab6157c37742038ff2042c30082030d5b057c0d892a31749080e054810b040618043fd80110da22e92300c0a90ffe080c08586010e421c1c5d286d11af6057c356808d0a263e5487a875500d21ba4511470781521804390820302162e946aa86d18c261ecc154875f0c5a249c47c46018c02080c08580a9174a1b4434682430ac23f0489946d1974a180405487ff0216057c367c1b10d5a16a42898f9517760ee2356c1af03623bba30cc68d221e090a304d1a7077d18060548203021619f4121856108862e942c3c7b305521d7c67f8513007d110e33e918f001e16a21d0c2e905ca1bc21c9c2eb05de1bc2101c7f901521ab405487ff0216156c2af8eeb0dde155c33d8097012a207410188f3145e43d429c86cf0c024732101c6830cf6025c04a878b00d2180450086cf0da22eec1578e3c8217042c3fc80a904062e9428887b108ee426431742038152080c085918d0f4e47fc185c2a30ee21d5a101d18d021602a4101830b0e5a1fe41c991ff1036207483881a300224ae41678612872714341d3430b84060aac08587f90152203c8ff87ff1cbe0c2c1f78561081a10140af83bd07820b340f8823b0f690c2e28683a1059e))) (q (q (ReplayFast.packedGroup 6 0xc3c07b800f0d1a0a4465582eb025615fc3f8853909ed04ae5c089ab174a0d243ad41118012186c0888b81004e35ec044804b073e050c1878dc90666353206cc39f00961cbc06c80768223012c1cf8179001204e44048d311702185c303868d0c22186c025802701b226ac4d6847b0c5e14cc27b40d9873e012c18d857f19b613dc23d803c801302241cf804b029221c4088882d01b203440e78805025605fc0bc820f046e0f845c08009004e0cd21f0c23702fe022441681cf00960e7c0a480d90e62202470280131aa50cd67cb84f9238614c43978076846f0224025839f02920344095882d039e05fc0bc820f100a03640888871007e12c422f8b810012009c3178db91f2d083e2e484af22e905fe09580891aae08dc402804b073e02240a480d101b202ec088887101f200240138bad02fe083c18a80770ae613f4231848717562ec48d28b62841f08dc044804b10e20e7c0a480d90012009c0688111052235340f5803d041e12b48ab8076846f04440258731096a13ec2b980770427083c18a8d4c82ff0e7c025831b0af20a446a684fb03d612b401e412b900a0224025839f0292036405d887102563b442ad85510df21d0c27a846317562d8c5c685e5234904ae044882d039e012c1cf814901a221c4346817925b2012c044882d039e21c40954179841205fc008412b8b8e1a32093d063164104461cf80d501f7075466040f7804e2e02044c0f701121d0c01380f9900a2e02044c0f70256012c07c809501fe073c404808901f600646bc40fb82560e7c07c81cf198203dc07e804b066a438207cc0f7025603841cf804b022233046d9880903b607543ff80fb1bae12cc256854f1b4613f400a80f9100a4384129820f052201dc18d84851bc503ee0958db301ee0e7c025830f1a9a0a44104823d098e03ec25785c1008d044607b812b073e012c06c80d101aa049c11b9219042613e425684af1bae04441878178846f006410488091a1e00446d184b31aa5084e90c847b07ba01dc18a8dce81ef04ac1cf804b0e62381407b8dd7096a36cc27d80d10aa6338466f811081ef1cc41cf804b22aa04ac07b81ad039e023466084b101aa13ec27c853107ba0e6c03b412b8256025470183e11a9504ae025839f04261cc4702812b0262181c30886170c36375c25a823707ba384c6fd83369c270f743988e051bae12d44048d190222005c402849108a613dc2bc8858846f084c398804b046e3762702c23f061e0a42701c12b04261cc41cf804b22aa04c419b8dc91bae03dc0d6808d089212c46fdc26b0de9376625a84d98ae613da11bc12b04261cc41cf804b22aa04c430b861b08f6136401d8bd7100a352c19b8dc91bae05a4377826b0f5a4a6a109c39f0256202430386110c2e186c070823704260cdc1f08de28427038430d86170c22181c11b8213100a378a11bc131073e012c18d874119b635340f58dcf07ba082410986070c22185c30d80e11bb200ec402847b1bc6012c3a0857f046e13da6ecc2130c0e184430b861b01c20e7c02580f9100a378c3a0857f046e37626f1cbb116e62d8c5c68bab20f6267469188449bb3082410984f71a3a14e429b88051bb20c6c3f8829105e6094a6eccba51c122e026e7cdc9052211241a782529b93025c049830f0522297c2244db3873e012c66084fb09f207542988d3187ba454403b4237873e012c11b80fb096612bc07f803b1a62375a11bc39f009608dc1488d4d03d6131c69480f9047a375c2568da2898f094c04b8093098d08de24a80e10ffe0c6c402880917622eac5b98dc5046d368e01d81111ae7082411c828e9aab1ec45d24d4f9a3a14e48228ba49a970f2c59344c7898e31b600b811097af03dc0e78ebe817b0de405e832c905718342cd4669846a23344688867010a19a425085b28d13420c195409b974a200404d44dba03217945ae42838322063c1a1424586da205204dcba3174a0914141809b17422e444018bb1082a199c51b8b5d13fe29245468b8716122e646f985e51936267c4d2899d198a31d47138c0518d62f8c8b383fd09b63c547db8fbd10d22f5a141cba1048a19f433d86790cce2e44401884f0e1a2d745848b6d233a1d242e9899d1a462c8493983d10806076c1db82e3089d026e1228803174220ac04d86830d0a2d745c38b210e9235c41e88403134a358414184b70d111f6e61f8ad285070a0c24a868989ce0eda04dc4150cce2eb4408899f133a269c63a8c6b1a4625943ed8b5d170e2c245c88b6d14ae0bec12780f10136136e4028aee813731ec4ff83631d1e026c3b28bf7058a22ec7af409b81360b141008da6848b09144008ba4848b2e8c1228ba1174a2ec433384db0cf2200c5c88f5d136e32f45038bc5102241ec128836915fd136e5d886671006136c5818afd23c63d7226dcbb10cce3d744db8cbd140e47c46b88b30848b09145d24251965a174c595424590022e845d28b91048a1c345d1424597222e8c8c482450cfa19ec33c86910db6199c5ae8a49151a2c2459b84f123be31b45b6919d0e921e543ce879f0ba6267c4ce89a918ea2f9c691862110ee42142da85b301e212541a08893044a233c569823508e2079c6228b4a848b2c844028d4b0df2158430084db096e1a3434481ab03621ee412282509a97199c5ae8b8717462c2459b84f11722477c6368aef0bca) (ReplayFast.packedGroup 6 0x1c0c3a146ff8fba29ac0088013001e1bfc00d86fb10c51bfe37f901d0b9a0044009800f007e00e437c88950ffa354a44ac6ff203a17340088013001e00fc37c803909f6160c2ef84f90fba375c24480a9137e1a2c2e785c922151bfe3ee8a6b0dfe218e3fd820c8fbb003c38b8011002600fc37c86f48e872214106901d09f213ec2448583137e17942ef4383902a0e0c2fd89b28707204437c835b0026004400780390e2e0e0c5358bc10e162214649894c87071be41ad80130022003c01c8dd70e2e0e0c4a68c49051e006c4948f7106c6358c4d74383802600440078ef106d63dc41c189ae8bf7004c008800f102a2f0c1be8373134226ba28dc0710546418a024c6910d1a003c0088013007e01242fd800b126501260098011001e254c4d98d9307ea199c7b3836923e626fc792899d18d6210c412866706d23c944ce8c6b0e922f9c6cf899f18ea179476d83f51086307c4d3896518de26a443b8ccd198a0044009800f135a244c483802f110a146c4028f712192220c5fb89871182237c3618da900ca30fc11a830900921e846bb8f2a8e5f004c008800f11291bb61e8844510711b661fa8343108603843338cad092a172236ac49f1ff228421f5c3eb1719186e2ff84b70b91176e50989c30511167e1b48f2489cb17040d7824289bb170c3008243035e171a26cceeb20b61bd2245cd451e9203fc88c4169978e12f4120872502d22f4475e85a91cba395c66c445d9cfe062429b845d091601da263c59f166d12168558dd687d72dcc55d8b3d0bb62c3a1f0c7f917010e860d4840e8693116c82a4335877a0edc0d490888667294c5b242b396a211cc5cb42ad8b0236aa136cb0107ea2cba135c76b0efa2e9212bc3a1190d08de4228b16842b40946c283b884272c8c58e8a11163d08468398b3915e24254585420f9446376c6b742098ec635020f6c241189505e622b84a682731b143e580650566095c88a41299dfa0d541a986810cfe297a093c2150a2d036643689250b6a16cc4318003095103567ea8fca807b012c1cf8e0501aa173430886070c2e00f206ac4fb07ce12c4886403d81b2012c1cf8e05001203540888717039e00f418a8d4d059a114a01ec00901aa086c6a6842b00960e7c70281110e2e101415681ad039e050c05d81a903620364681824107de0224093803d030e12c437789ab09ee1e5431984631daa2dfc09c8c75108626dc65e88150b364b22093c1a9036201dc06e80170252049c40641298dda26ac27b8539191620e43198b8082230a441478315043503567ea817f009604441cf8e0503da429c202808d02f2035403b848702521b620f6cfd502fe012c088839f1c0a07b427b848700ee00f4147817910023a8201ec71701aa00f20f6c17f073e012c3768c3105220a3c202831502f105fe6708bc7081230c20bcc0d900960444044839f1c0a002420981cf035a050c04680cf00ee20041f5845304d61b548a58279208a142c5c04139936a210a094cbdf16410366044804b073e3814004843908760a446a6871707ce06b4202861b0c2e18440a181ed10b20364400821a822312c407bc47f09ed0366038821101ba416427b86ed024d0226025839f1c0a0c6c6248d4d0e2e073c04482cf05820b34136845307ce213406c86ed09ba1b4206ccf0d17490226025800906360e7c6248d4d047602240e78d191c0a01dc10d80d5116e12c423f84f701b204a422981ad030a050a06cc7dd22a503561cf80cf17ad022603980750afe086c243877f09ca13da004c39f0096022406a80f70e6238148aa811100ee002418d8c491a9a04e438b81cf0286034406c84b1116d04e62bf8dd90f5a14e43f84009809603dc398839f1c0a00240688bd7001e12d44028d550ddd002640280d5022201dc07b839f00961cc48aa8139001212c44d6413988f626b2004c80501ee0e7c025873122aa26b4004804b01ee1cc43088617101226ac40d411181ee1cc410940f7900a0354044839f022202ec6988ebf00ea073c0bc80f717022e94866916a81ef044405d839f011200242e6861b0c2e184430388091d7e06d407b813903e62ec45cb8bab16c62e348df89a71e7646544b285950d3905e6004861b01ee02241cf811101763afc0e780d51a62012c09c820902f20a4418789ad08f605fc009417981120e7c08880bb1d7e073c06a8d31009600f423d817914be05fe25684d882f3002430d861701120e7c08880bb027209ac6a580d51a62327c225812b10b20bcc2bf87f10ede2e9209cc089073e3afc19b843f1a99044600486070c22185c30d85cd073e044424a880902f20c6c66d821f175604e45cf86fd172d04e609c881082f32ec45b18bab16e62e346b8899d1a4646542d941399aca2e7a088c8090012083c09c80d101aa05fc08880970c22185c30d85cd073e012c07b8179052204ac6a681eb0666036442c8d90841f03540bf8111012e002430886170c361734044839f0096202469880f702f201d42b982910256353427b90fd03d6353a06ac089073e03540ea8ebe82ff2024044804b073e073c0a180930012184430b861b0b9a03dc0bc8d4d02560ccc204849282f303dc17c831b17622d8c5d58b8d1ae22e7c4d291a51c4e118c27b8ba90ac64a743e6412b873e012c60882908223002430386110c2e186c1cf804b0222034400788091a62)) (q (ReplayFast.packedGroup 6 0x1d9492f90d2837f01a45338a6a82830e8c7b3839d102901a60098011001e375c38b827f135e11a4009800f002209fc4d783a31ece00bc6fe806913660df4385839d1032267463586db1bae1d244d68923126606fc8858ecf0c0a27d433388430f2a1e5c442876d0fae1d54402850b0c5a0eb486b83bd028204f41519288837f0e8c7b3802f1bfa01a44d9837d0e160e7440c899d1a46269460280130022003c8f989bf037e3d8441d8cd2837f0044009800f0b5a00bc6fe83a31ece1c2c03489b306fa0e7440c8933124626b44ce8c6b0e9240740df85df0d1a19ac421879505090e0e40e8596850b146c97f41bf8db60e8c00780110026248c0138933135a00bc03487490c8e06fc3b6884b0b0620e41ec8daa837f0044009800f135a248c1d18f67005e37f403489b306fa1c2c1ce8819133a31ac3a486db00361eec0df427f87463d9c0178dfd00d226cc1be870b073a20644ce8be7121901a60178dfd07463d9c385839d0026004400789ad100a3dc41bb8817134a26746028be700d2364c6f7883d181901a600780110026248c3a489ad12661b6c3f3922280931c9437a402f9af60044007801300d2006c37f899d18d601242ef8039005e1d2449181bf8022004c007803f0e2e1bdc5358797072d00be008800f002601a401789af0dfe267463580490bbe00e46eb87170f2a1ee43dd80591266199c2d4892306b2358c3239061050a09fc6858829241a43da034c02f0dfe267463580490bbe00e46eb801300221c5c007884b093201a41c187950f7a01640df89330cce248c3238d0a893326bc234c3ef06b10e0e02485df0dfe26a443b83a31ece00e44d980690e921db44028f7106e611a2017c6ff135221dc4ce8be718d6269460280490bbe0e8c7b3803913660ce41b483f508220e0c5358749005e22143b681bf0f2a11a6772884b0c8e009c41c87ef078234b20dfc0130022003c0df402f93660fd41d18f6706d2004c008800f122600bc3cb870300b20d0c0cd8cad0dc2151c2d8823111310e0e01c86ff133a31ac02485df00d20e0c53343978026004400780591266199c28d91fe87070ce420880130022003c3ca87b9037f01644998667124643c48ff40698022004c007803f0e2e11a43a4404987463d9c1ce8383133a2f9c034883d007226cc1d18f67072e0da41a083390e92003c0088013124606fc691839d007e1c5c412888508d229ac39786dd009216cc45b43978e92003c0088013124601a441e83a3007226cc0df8d7b135221dc4d389650f2a0e7401f8717135e1bdc53580270f2e22143b688d906b60e4464281c3084a126434f41bf907601a601c889507463d9c4d9839d00b226dc65e85fa80b326cc6eb801300221c5c0078843008f0fbc1fa8359135d00e626c83a31ece004c008800f1ee200e41b18863135d00e60098011001e24cc01c83d11af500e6009800f002201642ef83a31ece0e7440a899d18d6218c6c980391266248c4d38965134a389c01f871700d21d241cb8469008e442c0748e76808f004400780130036218c6c980590bbe105412a839d1226241c38b8c4b008e16a480e86670df21c94677856d05f6254c0df92710f9a3c54434439787463d9c1ce8815133a31ac4cf8ccd00260044007802711aa210c4d6866725fe0c54401839691ab004c008800f07de26b486087e78a161de432887e71c112256333866b0c0a442a1cbc397137d01a63a48013001e004449989230f2a004c008800f135a23546ba87e680733dc41d18f67073a20544318d93001e0044009899f199a00e46eb8717190a01a41cf83c106520cac0f980bb051210fc0a148638026004400790f3250101a60088013001e26b4642839f1ee2248c02c83a300721c5c44a887512660edc1dc8f4d10c6278415780771002275408880270e6201a42c592e4912b003c0088013124601642ef83a31ece0e7440a89a712ca26745f38c6b07de2254338828310861a743a486390fce2356412801a912b0fbc0078011002601642ef83a31ece0e7440a899d18d6225442186670cd622de023910a912b0e8c7b3839d102a26745f38341190a0e7c00780110026248c691899f199a244c01c802f0e2e20ec60f88b7010a22544c685b30dba20943d248b78026004400780390e2e1e843ce8a6b1892221244acc1f06820d0c12a8ee11126000405788cf065a08d40f986db004e0a3a431c31505820a2202cc0130022003c4d689230e9224cc42783d100b234523ffc5830e8213ea3eec89d0e73269c6cb472d86361d0473c44698e5611a237fc3a31ece0e741c143978026004400780390e2e0a44146835b072e0e7c0f98f711be23212372ce4b0dc913664028d7a874b185444a43a38ff235ea1cec7dd0ffa1f742e680110026003c01c89bf10c6442c2ea8c85073a1ffc506439d8022003c0098039007e17343ee89bf10c6442c2e785df0ba2407444a801b0baa321437f835b07460e541ce83a51366364c7b88dfd060a136439c872d12a629ac0ff822904c623546628ccd1bd113663ee80110026003c4df8863221617546428395074a00e401f85cd0ba240746a984d901523b9244ac73d2059218e00985cd001e00444fa47dd8022003c00985cd13ea3d9c88580110026003c2e98d8a8e87160c27a46ff8b9a0044009800f007e00e437c87dd14d61bfc7b386fd0e12) (ReplayFast.packedGroup 6 0x17bc6774b958b9e2e524b7c96f1769179e2f39172861b1bec7db41618df62f8a0aac1af061902360aa808c82b7056c0464107820e0232067c0cf0119034e069808c81a3034404640dd82c20232056c0ad0119005e00b80dc82cb005c0b24015802a059266bc5ed24cd2f360258bcc99ab02ec8d24cb7817603840a44c878f2e37ba5efc45319ae11325dcc203130124ce84c89328eef279c6b58d3320f5055e0ab808c8eeb2f0438189a51c4e32da3b5c5c50b9617fc26147078ba634ac851443381721dcc59340b98ff610cc5dc867d0cf62f7c0ac87772132003c31a851305521d3c3c08a5f0eea23e486d83c122de231433c88090ee61dac3338ba915ea2eac5878b3d177a335405c808d230207cc1058707190d33565b980e11fda201c5b14c73a546447c61a4bb990121dcc3b5843317be1dd435f8ba9171a2eac5dc8f8716c52ee654c8a5515ea282c33381670bca31cc5dc8b0f06c620544cf899d134e26a46668c6b17ce259443b82fb19fe18e431d8cd507ea0f0c8268cf91e1233c45e94cd59532282c0b38b3d19aa0ae48524cd595ea2c3c1b18f8b065a02ec66a4cff8d3a1a6c14185651f520f0c15c8f7915352ee60ac8c73078222543338bb898e7199c0ac8c7319fe2c3c5dcd1271a062cf4652830106e62dcc31c81871fda33f46fa80e108c62d4405c8bb899ff179454c8a551416059c1b18cff2122205459e8abb133e26744d38ccd18d62f9c4b2832b05f602ec66a86390d3a1a6c14185651535340e0ac88c5001e10f42068189077e1d4436e4cff86e63c944d48877133a2f9c635899f199a0fd450782fb190233e421090c903ce06ec7944c73a5462254155911f0362436c3af8b3d0aae0dcc792846514be46044cf8b0f03e631ca219cbdf02b210cc44a81890c6110ce5ef8159192e1ddc3b988b719fe023473f843299ff22dc288863702fa058403b8501011933f62e98e1d2145338e0ed86170d69260600787b111ad0e5e2ff8d5a816f100446a89c907a23da4225844d1d460e5c15f807719c6029405b808d055e39ac3bc898101c922e61fd8c1f108506fe2ec85b31c9e06fc34d8bff038a150445c8cd9923a12a266bc2e7220533560ea8e90825304040944cb180fe02043d24c9f83821a7a649c5a90de5324625e86ee990f0fd466a4c858f3e49c2034d1c71e0e165c0348ab0989308ec6254c19954637c456e4c1190062d525ebc65913c92f1e18991c48fbf348c829466180ea01c433087de9787025404987bc96c302e4046410395ee33f458a403b820600ea553cf0d164113962af84e494cf076c42b8452944f243c0808d29144d01b6049806c891f2af476c8ed714ce2b2c5608ad907a227240ac816115a643c44f089d51d4a03942474a6b9bfe335c6774a6788022b02529c83908560f7a4fac1db138b185c35e406980d22aa20dcc69d03721a6a4dfc84f107126d63358ae4935f1efc2408937138926b62af868c863f113422982e7063d26862ad898d835e003a4a9c391226d25363d487ab001d24ce76e8f948e031c044438f39208102f62f68d47133e3334064870d0eca4694064837900521b0405e833102ea4102494c6fb0f3238cc3e44141812a0502235c86708d62fda357c7570ab21d72297c7b10d5d14563ab875f0a5e1452491c1b1001d231620588c492430c1438882629227025404b840e82731bec7db8765027124361de83b703521042483ccc518ea4052008c56d002123663b68b7a91ab0f441db48b790623064046489585560ef2103c857040d0dd6190809306e9221625e88638b8619fc272c5c709ca170a300cc912459090e30082428bd744c455c8b610bd62d3a397c72f16ed20960d78e288fff1ec43f3c7b3001d1f5e202800e8123024440847af80862c8213dc27b08a51dbe03b8661062a3f4a3a4c5cb0b8a12dc312472f8e1a2df22c3c84f03a63ecc226408fa23a4442046c08d011d02462b08586811f0244047800e8dff1e9c3b787f10a521d5236ec1530c6918b63b785810fd917ee86d8405089d17c60ed86171059177e120872b200516a63d787ad001d136642789e50899126625a8eb688d32c4458e8d5915810eae2da85b301e6020425443a396b21c345af439d92420eaa1cbc2bf063d0af61c38ef2850b185c02587fe83c7012c77e81011bbe06940f1416997a205a41208bc7186206b41aa427f8e261f62106c033006a0d145104205873e32c20dfc5d90d39050604b841080d311cc553402f90861e5c5be401b93aa2dea008c1c30be21a82007cd7b001e004c008801b100a3dc40178dfd1002254c0ff83a31ece1c541ce8ef1133e333466283771226241c023403f80d229ac0088013001e00fc3d38ec680b30cb41948171057a4292023cc990d8a3cec1968171057a081200dc01b1002083200dc749001e1c5c00880131bae01a4535804707463d9c0178dfd06fa05044d48877133a31ac4d28e27133e31d420a839d1226241c38a81bf203a200c4df827f00b2199c44a89230bbe186c88590850ce60a143d3801b1b7e408467f8fa51f9d0a1602c8895072e177a13fc0110026003c0348a6b007e1e5476341bf801e0044009909f07463d9c0178dfd0e2a1d241be8141133a31ac4d28e27133e31d420a806914d60e740098011001e244c4838473037e1e543d38059003636f444a8dbf0ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c84234880f082a0fd4421879510ce212c3b68839100603941e08e51162a1d5c8d782c300ee24cc0bd818523962d8407180e11fda2c5a433c3f510861e5420a8b2708d20ce459191bd10022c745e2899f133a331463a8be71b3e087c40180590de22c5456087311626225c6de446986c607de4028adc81d331ac17d8cc50d7e0ce458c895101d20da423440e98bb22c74757899d12ce269c4b28d23134a389c38689db14d216cc0fb8e550a82152c34d8f1524e205bc5fb88bb01d107de19c85d9163a3abc4ce899f198a269c4b28c6b05f6259c4d28b2712a2132469185b3092a16d407781f71642301438689db14d228945e98893187a219c22b84a31e762c7c4798913100a40ec8cc87b308e1219e25488670f2e3ad24a8cb1d0e1a17645348a25162638047cd8117112e13bc49e89510c81259e691866c83ef1d842ec8b1d1d5e26746358b2105f6269c4b28d23134a389c4cf8cc50e1a276c5348a25164e259c4ea811302ce07dc589856d1c02045c5da87cf153613bc5f741f782ce1764757899f198a26746918c6b05f6269c4b289a5180a389c38689db14d228942648803162a1c1c7f68c7b03ee152c67b41f78e1a224c61e86c303ee46ca4b3cdc11545244e57b85d91032267463582fb134e25944ed8a25031a244c31c864d13c236b434e8b1505621d1c0b58fa892273e5457b85ad0d22203c3df880300b22c545608707092a1cc44f940e9933a31ac6e3904d01d2071216dc56d1b3a1f3c08c82db1279225e593889711871fe45924897962617a458e870f08e6497c3618b1d0ec61d945898a6913b6434c2f1856d17ee21f45938b1d0e1e11cc6b889a51ac2135c61b880515ba07fc66b80448c3720545e4861b163d1df64878c65047a2ff2380c00910161c0201cc31b0b061d0439687f70eda1df43c289e913da081c0ec855f1436113c17a80388e034b545898af7102220543898363163a202456e461b94023f145008679163111a61b186cb1622002456e440f8d0203fc30d438f8d7e10545e28b23102611a437c86fd109212dc58f436581762d82132c76504022f9211bc68520750266392817f108d00fe58d8af7164e200c40087f9100a2c5458e8b2515ba179404c803f1582466438a8377102e267c63a8edb1f7a0ddc38a8817133e36a466689db14d242dc4c3403f96462c9c4018b1516361fe459285e5100a2b744008b1d046e0b641b98b110636448c58f8d97133a2c646918027007e099483b8b16846f2c9c3fc8b2516362c8c4018b150bca20544ce8d23046e0e2c426831b22462c64013803f162e099483b83530896114408483e503bd099642684070812003c590876d0fc500fe4018b1516320e2c42280e1164229ec1a9876d081237e401f4237964e1fe45928803162a2c6c2f28815134e32fc4cf8ccd18ea09544028add10022c744ed8a69162208dc58b826507222a8c4e684732061099659387f9164a200c58a85e5102a2674691884501c219ac4cf8c75100a2b744008b1d1f7a31ac4d28c05199a33145348a251ac62c7c37e8c4f1c9a0d9211bc99f18ea1fe45928b1b10062c542f2880515ba200458e82370e2611cc2cb8cd70c722a8c58c8391020241dc1aa891325a508de58889a7197e267c6668c7504aa2c6c4ed8a6916262734551822d8722080e30381e281332c9c58d8af70132080c58d809915822bdc3fc8b25100a2b741b98b1105b20d6c4018b1510022c743868d71133a348c4d28c05045a03840808236845b44a41aa8fa3163d080e5938803162a200458e87f9164a1c346b8899f18ea201456e85e51f7a3b6c56089a7197e26946028ccd198a32f43df89db14d22894116820110d623fc13280c3184602d41e38d49082a27345898aa31642080c4b38b1f162e1e5c3358fbe84cb29a45938803162a200458e87f9164a1c346b8899f18ea201456e85e51f7a276c76d89a5180a08b4100888303f2331451288652082165c59086c319ae18e43b08aa316320e448758265163e358c73080fd235a40ea132c79719ca45f410f8265162d08b66668cc5164e200458e87f9164a1c344028add10062c544ed8a69144a369c363820908da230c14c8865005208b46f0429981860cb2116cb2710022c744018b150ff22c946228b130722369c3b2876116423334662870d0f7e201456e89db14d2011c20a8203163e08b414c8897043e0d441aa91ad01fa103a101c04b07221cc4101838e8133200c58a8801163a1fe4592870d1ae2267469189a5194e267c6668c75198a17944028add15ee276c5348a2506ee3ef45158a87162e026433580c307572a3c1bb81ff0e1a30fc62286c70eca08242368701114a24741d54a87963a1c346b889a5180a267c6668cc50f7e28ac551896721762c4a515c3771afd259e08086071e6a171c110c49504250166593880515ba1fe4592837704aa20048cc8b1d1456267c6628be5164e201456e8803162a095440091990ff22c941bb8a2b133e333419680c3150e33c40b88b1d198a2a3c4d28ca713b629a451280590eca259c11090410d8d33c640088052332226c56e446b8d8a1b0c0fc846a99df2c143868b0a90c717fc4314c658c063bf21b2cc651c0d08961b2822499434c2477646fb8ba6328209cc06102710a0637d828097c71bec8834a6b8bde29aa048c80f01210d2600c8348976b) (ReplayFast.packedGroup 6 0x7600e803f16264a845928237164e201456e8801163a0804622401d944a29a44ed803f16264a8459282370bd20074593880515ba200458e871308e620444cf8cc5134a358470f8cd7234a030c0948d49112e261a094c0610a4e147c2358f110bad03a63018128803b0e749508b25007e2c4c00e871301d1007600e80e981d22c7200ed2a1046e00fc589847301962c942f4801d25422c9401f8b130bee08da234c60317950eae3d0849c80b30e3453340518f4e400c3b88a76807f00fc0288b1f0e522c8c3988ac100b20eaa1ced01315b908de8d48b1480a34a8401f86db004e2c6201fc237162e014458f92a1164a276c5348a25164e02c4402880110062c6c01f8add163a2c5423486fb214626746358be70cd622e211bc051163e4a8459289db14d228940588b1b007e11a411b841501d22c7437e8813133e331463a8ccd164e20144018add162a280485c84cd008e3ef444581f3233224041e391af0656181c6a6839f009602ec0618c7d029a065431c8447087e1d8441c423781d2014458f80b1007e0ce49208b111636132458e82370bf2181c58a8aa320264a8459286fd23e2269c65f899f199a31d44ed8a6915ba48244e64237a5422c940288b1f016200fc5888b1d0dfa47c44ce8c6b16422c645f38339248211a436c87950f2e2c8c59388050eda2b743ab8df91902036c9048a13043e0384560839d0b8a0b8c11b461b83b6215c1024129871a04a22c8c391025113964068e7b1ef911a69508b2506d211a4588405180a2164466f84b709ca2f6a2c8c689164601442c8803f19be12dc37a82f3043e4a8459285f90c0e2a8c1b6861b133a2f9c5908b19068a26040708c9c8d1301448348b208b2312dc431446986724a84592836306da1b2c56e800915450146058805084b742342cb8f5b208501461d5825b162e4a845928b1b0bb219ac0748b1d00a22c8c234899d1a4616cc24a8aa688d30ce49508b251b1e2054560836306da2b743808aa281d320045934051962e2c6c9508b250bb23abc4cf899d134e259459392a1164a2c5c33585d912ce348c19c880301d2014212dcb17067246a458a92a1164a2c441b490a3133a31ac5f380b1163649046cf866b04b6210a1d5c0b1007d0bde2cb8c7512be36b216cc67122d90886387856d17de464c3e7879f04410b0e3878d230ada178c33581170b66107434f849b0f3e06ec110c93d041107de07085ba82bb076c1c6845081632c9c59080b116321fe459281f723522c54402880102ba2b7458e83ab11c907de0588b190c8e1fe459281f7162229a451288051072200456e83c110062c741b98b150d121a8c611881305b22c5c4cf8679044231f20fbc0b1109e2c643239279107227941f1850b1266496481d40b18eda1dec4ea877913e202c442781d9100a200c3fc8add162a2c940fb8af706c62c6493c86a3162e19e462b41f781621fe4592877b13e2213c4028add13aa07643b98b1d0ec22c6493c8933187e40ec79e8ac08163230c58882c316321dcc58e868923522c5416c81f706e602c469f8b1721be2a8a161c9d502ce1dcc58e876d0ec21a4457b87f9164a1a242348b2316222f144cf8cc50d8626a443b899d17ce31ac4d28e271b4e2bdc5348a25248246a416191c120de2c540cd811908ea3b9a16cc8f305b21aa458b8591100a2c6456e867905ed23ce34484ef18262c644d28811102641ec2e685ed08d22c5c5518ff315ed1aa634489db14d21a4447985e9188a204492f899f198a1aa2479c2d9162e18e458981f70b1e1a2466b8aa311e6213c58883730756088417b48f38bfe2c6433c8fd1198e18c40eb86d685b31a244ed8a690d22174c83d899f198a0b6492f86c70d531b0c15d90d285b318e42398b13100a2b74351837706c60dcc16c8ac115ee2c4430b81db109e17c435b86bd1e7a06bc2bb88808d472c9c2e990a3133e31d4666838f198a276c534869116322c844008b1d0d12133405890d3040241ac79d40b18ba6428c4cf8b21199a191c4008b1d0d1231d41c78a69144a42347938e1f18fa18341e08da90ec220e41d588e50161133627784cc8d131be438686fd0e262c8c58f8b1310961db4693438f81961a2217bcb2710022c7417b85ff0c062c4c551871308e6335a17bcb211632239459386470c620bdc36b81770d6e20a405842f7998e2c62110c41516322c8459386471062203c58a85cd0bda4b542e98aa3162e3f1486f88e5163e009c57b92411002482458e849115820e3c02589a509fa13e460285830441057658c8b27100a2b743fc8b25162a213c4258b1116460dcc4008b1d0e1a2f144ce8c6b17ce0eac05885cd0bda4b542e98aa3162e3f1486f8b1f15ee02d63cb86d881632c9c58c86470ff22c944028add1642213c588837310022c741d5863110962c8c5e2899f199a3c6c6628265133a31ac4d28c0518ea1c3493c80e50d22276c5348a2501621d8c05a820921a6030c0648dbd1c3e41045518b1303ca185c0ab815d1332171403b903b162e0a7416a87570f2a1ecc41182f7163d0eae593884f16220dcc4258b23178a267c6668f1b198a09944ce8d2318d626946538c750e1a1a444ed8a69144a2c6433386a90cf21a8c1618b1715ee174c7f680b101c21d8c05a90d31ec603246de8aa307562c4c5e68ac090cf174c58b42c3a0262c6c5938b190c8e)) (q (ReplayFast.packedGroup 6 0x29b41b48a6500fa01ec03c805700a601541d08203152d0e860288a5d00fa01ec03c805700a601542ef82c484071c845408c5f14da027c051820314f219ac34f8961197a0dcc5308d970ee1080e62f8a6d06e629841b48a6506fe2964390835b00a2297403e807b00f2015c0298055121e090454b83a10e12080c53843a180a2297462f8a6d06d229941bf8a5906e62984487835b10be08f415e87211502027c0518a8d1022269c4b2869f0fa229f43338639116e0e84318496398be29b41b98a6106d229941bf8a5900a2297403e807b00f2015c029805519fe258c53c890f04822f0454b496398be29b41b98a6106d229943908a81013e028c335869f12c628cc6814cff8e422a0462f8a6d013e028c4d389650d3e26941b48a6506fe29640288a5d1a0619ac3818a790bee2a2262fca9918be29941b1826698bf317c52c837904cd317e62f8a91183a1c84540809f0146305c68a8a790bb21a7c4b089631256389c67f4d158e422a0460b8c5f1522027c68a8efd0c0e29ac5384d1580a229740808a7b0d4629f262fc72115021c7c530837914b20d8c5328a99182e343c0288a5d06360d6c03e807b00f2015c04f80530146015434f8961197a317c538804b150e2a5c6cb872298bf2a0413f8722982f01f403d807900ae014c05180550cce19ac60b8a7914ea040477e88010b96181c10e849514e2392462f827e9a1f014452e85ef1a1e1d045384d0f80a229742ec85ef14f220345384c178cce19ac7d547218e4229941b18c168e431c8452c8379182d33de3d6808e8e431c8438f8a6106e629b467b8d0b9522307440889a51a07389c6b08cff8f121e540288a5d013a028c3cb8a8904821bdc67084950e6213545384c1d80a229743868703183933de38f8a6106e629b40288a5d0c3633c62008a6898ab014452e86f90e4a31544084a338e1a1dc64048a848e430d6c0288a5d0ee229b41bf836906e629645328a610efa1c8453c47718b9a014452e8ca314f21dc453885f50bd2296453a8a3314ca0d8c4058a608ee3014452e877114ca0d8c1b68a61001229623b8cca314f2014452e877114b2012c7eb477186f217b43b88a609947174c62eca751883200c54c4a9593ca2a62390c5d30ee101463908a9500a20ddc60bca610e3f201454c40519532099c3908a9500f201ec02a807d00a6015c0288a970e16200410e81ff0e3d014603e807b00f2015c029805500a20b12477c63910711fbe1fa822680a3014454c4771901629d2028c0510e472004542471f90263174797405180a21c463fc8a9480a301441bb8267900a2982028c05115221c4435f825510262694653880511dd014638f82550ff22a5438a8051109a29b41be871f0142027440989a5194e099c10f900280a31e9c3b687570eaa1fbc3f6877105c61534294831d001e279403b883902fa305c028471f8df21c7c3908a9515322014530837719463f62390c7f915311c7e62087230e3e2a443908a950df2028404e880914c20ddc6788817134a389c6538267043e26c43c44cf194e22a54050809d0b9a17742f78a791502170c2e386812236204c37b89a5043e444a663c6f722360d52620c72314e21c8437c8c4110122982620c495152a0ddc62085e9100e29d2620c09d0146310426a482190421a7264ec51301ca0d2c84c4c93862a01da640c31b10ae057239bc7371e61315e3958f3098ab317c1114c1d950a026454443138626215c0ed8a6708a239fc8904217866e202410b4bdb8bca35c44cf8c751eb6387c7de9040979b03741de49a381be005c909835290a3057c60b48278e56009a3fdc43d03651dfe4088c610f9d1cf62ca832a8dbb07fc38d837712a2198e4458887120221fc4d183c68c2b06240c286dd0a262d822e7c64302be4b3a248c2cd030a01da14ec7ab0eae0a748b544878afa121c27e43a59c9e173c231869b18aa16ca19ac0a906690e564ee889486933b243dd413f876e0cd448682f10de102a61db840d0816003a026c73d10a2160c331804d00ea14e46d5404d8cc61ff402686150e7a21444138583015240a4359813f03a2075c76883a5001e116c6a8877f092102a633187fd0c2a1cf44288827009a0e543fc87fb24960d2405446638ffa013430a873d10a2209c2c187f91c4a40d409f86bd0d76156c3fd8bcd17b6095c88b800f0f4e19f43318071207236aa5edc7fd0ff202a25e6c0750a7636aa431c09701261a3a026c58310a21cf430a804d074a13f422d88630ff61ff42484ac181a22d82553caa711f218c431a8557001d2a9e0af8c1c951f348c8034a878e623432519c101112e3bfc53d867f001d28ae3988ce093e74a8c502848302be1f9a4c0c7051d29257e24f8b2892a31d945f2477d90be1df2499c2f5241d244e55680c916a923ce0258d730b06185c42484fd08b60344909814891cb18e435a48c38cfe44fa44bc6811465218e03985810a6e406a406c607009624446f281cf1dfa3b4400747e390ae0c6c380c5831f911bee2bc800e8db319fc340800e8d971cac12086f28d93103464946a999161aca351c6850d06003a344c7ef0fc61ef22fbc3910a3d175e2e385c301fe090a2c2c5330b09147e0808d62893b46345d14165880e102400740a981522e0200ac165034e00520b2c999034e05921cec3171f9108de441820904021b2201fc731004d) (ReplayFast.packedGroup 6 0x3dfc5e44223934a080e6029308839b277415583e8824b049452a41578142294452a81250b5a2d9c4018a30824b1bf44008a4081470dcc50e40a18ff2295204fc8071461027657e85d315fd02360ab8b6080fb475c5a085e916a501ee4da8ae880f30aac151815b02a2142403b406b81260254054890c80a7014c426876d00ae20e432982b5053a003c4288fc280af1fe41e88b2480ab1d0479840538ff22dfa028cd210a9e1fd2024d28d0e7d007e01c801f0062224201cca990e2200e4540805500ae01e403d807d00a6099c10e80490dfa2a243898a710406027404f822714f212dc0288a750bca205449389a70cce32fc2e185cb0c0e217a028c05500ae01e403d807d00a6099c10e80490e2629c437e8a8900722a041138a79096e1be46be85f90cce175c6c4892680732a6402a805700f201ec03e805304ce0874024871314e21c3454885830072014452e86fd151208ec11f86f90d9e212c546806b0fda1db43c18ebb011a04fc534408da1ae29a2035c05500ae01e403d807d00a6099c10e80490e1a2a4437e8a890f4e0b12024c05500ae01e403d807d00a60b1453482030072087c3678813133a2f9c532804900aa015c03c807b00fa014c133821d040600e410f806b152e457c3ca86cf140a361c129406b81422a441018813135221dc046806b14d90236534805114ba1cac18d86ff1e1a1e9c01c823b047e0c2c86d807701462a041138a791922443c0468405039a3d543fd40a390ae07643fa85fb0ca90286101805500ae01e403d807d00a6099c10e8813133a2f9c378883d04061b3c5328d39007101261f7834080733104050803914e2080c0288a5d013a01f403d807900ae014c051805514ea17a41d08815150a269439280491ac2125426a87190249028601c8a7100fa01ec03c805700a6015454b870901422fa401c8a71044617d452c85e914ea173403c807b00aa01f40298057152e1e2424f8a808cab15ec007449f80a229741cf81db0fa22a4418d8a67152a19547ff40a1807229c411185f514b201e403d805500fa014c02b8a970e121e2454086cf14ca080c05080a3093e1c84548449f87de014452e861b07ea29b2111c07900f6015403e805300ae2a5c01c8a710e12080c40c89a51ac2269c65f822314f21e24540849f04461c8a37acc2f1085127e33c8a7c844700e453885dd0b5a080c0288a5d013a01f403d807900ae014c0518055093e08743898815134a358411184d5092a1bd43958a9113621bc224fc03914e217742d68203013a01f403d807900ae014c0518055102a31544d28d61093e13543848719151204960928a90893f014452e8495093e01245444789844e00e453885ef124e199c1018815134a35844d38cbf0e471c8c53c803914e2080c04e809f01461c4c1d084d514ea12542e185fd10be172a113c5d9146500e61138a9100721e54378872384ce2a12378c2030e1a2f14630878884cf200454c403980a2297401c8a890e621bc2113c05500fa015c03d805300f2014452e803915121cc4092d003058900e601c8a6d0d9e299454c83f5044e1bf4391406b8d9e299410187ee8073080c05080a312c629a4101805114ba027404f8a6114b22a641e8884d100600e453a806b102a269c65f81250192099a530c31b14c12fa61138a6c951b1f8c01c878313c9089e3678a650406089a530c39f19b51f4610180a101461f42113d1f11976089a390c7970e41258e54887d18f2e1c0c390cc6317911c7e04680768d9f080c050809f0e4229b44b18815134e26a465f8877084a0fbc367805114ba027404f835106b20e4442f46cf8d9e298454846cf80f201ec02a807d00a6015c0288a5d04822a5c10f871f0406258c54c86cf101e200c4008a75043a457c3ca8a8d0fa213963a0858309c9298603c807b00aa01f4029805700a229741208a970406258c40a89a50e06340a4b1ca6112c5042e120810a94c3298452c85ed18b9298636790df14f91b3e390805114ba2a0436785cd0be617bc2ec8a5914e229e41c881e28d9f1c84536871f14c2080c0288a5d0142027404f8815124e269c4d4866b197e21dc53c842507de2a6483b86ce946719ac493c2031f05121e0ed838b0c2e1cec2f8804b19823f5407e848700ee06140c38dc9001e15dc7688ce290bf038449347219532200439047d1874229c2390c05500ae01e403d807d00a608740288a5d07161c8454087d119e2217c4b1cca314f1217e0288a5d20ee0d4c1a880a514b2042411e8bfd0bda2fa453a47d180aa015c03c807b00fa014c10e820300a229743e888171e3e30743898a89152229c41208847215605923e8c05500ae01e403d807d00a608743908a8119e2269c65f8a990e3e29841018d0b00a2297404e809f19021b3e3678a588e43080c3e888150fa2080c04e809f0146269c65f89650e4203840918a59020235b453c47218fa22a640288a5d071601f403d807900ae014c02a8d63152e1bf44d389a51a061c8454847d180a229742ec85ef0bca29e45388a751b12040483b8c431dfe1dc62ad81648e43259404f80a30e42296460b8d0f0d3d1c8665f871f14c2080c04e809f0be61b3e09280c9100629d21d0c203013a028c23987130d9e205a101c05114ba0d6c3908a8118be29b41bf836914b2299410185cd0bb217bc53c81e314e1080e4b18a9118be))) (q (q (ReplayFast.packedGroup 6 0x3342cd8bff020a24f454d8917126a220c34f847903fa25442b8410590a214fc72a800f036a027a051c0310072227c451893d117a3d7a050c415101200e40188815134e25944ce8d23133e31d480c85971baa465456c8b7314162e5c5ff869d0e0e259c0fa816b037d02664028b81100a2c9c0ed80990c2e02840048035101600dc1ee88050146003c2bb86b5213218e41cc8809024a02ec082862b02ae12d46aa906482af432c5b1874716e50416214810501a1049619b814708ce45841de40a387ba214459340a1813220141cc81db0c2e00dc1ee809b813e2c9a04cc399101e19ec33e800f0132026c4028b270796100c450409f88060edc17184488133185c0ed8583062634da01ac03506d6023e4028b0e806f15f432286b4806b00244028ad880671c646ce40318062200c52a40318142294404f8a451462080c50c8037142a17b40478a2906fe028c40a8a3d134a26744d38d611a4632fc11381e3143a00cc510824110120e148849111148204240188a2d096e3f148808cc70cfe16a413c4033814229440478a29146200dc50a85ed06fe20544ce8be7006a00cc14e408f811e0494520408f811e293451880a114a200dc50a85ed0406286404f8a45006a00cc386881116ce26944ce8d6117ce00c451681ed1d862882047ca310142294401b8a150bda080c50c809f148a04945208099147a055c87d881504fe28741b68a2d14420904855808e82af027c5228125148228c44d2899d1ac2348c0188227044628b2092c203143228c404f8a45024a26745f38d2302fe089c1c58168824b28c40508a51006e285487d8124813328c40508a51006e28542f682031432027c5228a41013243ec4088815143a1c4c1b68a2d144233dc396409984062864518809f148a26944ce8d611a4600c41138a2d1f8a1cb434085a8806f02641018a1914620284528809f148a00d4019899d17ce348c11380370bee0e845144037946226946b0809f148a080c50c899d1a46089c0ae8a2d006229045f3839f02d205fa018c0a114a217a4018803702ad05fe5108253041902661018a1914620284528809f148a05fc5269075145a057451a8b6721461c34520823b145202641298a208477028411f8a5082ff080c50c8a310142294411d8a2d0bd220544088713148205fc514823f86e604920bfc09f148a0284528817f047e28820bfc72b04820b840bf89530b51094e0508a51047f0d8c092423b813e29141018a190e5628c40508a5102ba012c51a90a3047628a4004831b143a346411f423b813e291439580a114a20dcc1b48a1d14420904884891121564a62111d0691491080e11d8a151462028452885ed04061c5452082231012287466881e28477080c0508a510e3a28b438a8a410e362934111809f148a28c40198037091628d42e990a8844f02845288a350ba616da111c0a114a20ddc0924203946202845288b670142294404f8a4504060dac1c0837706fa288450a8a1d1452289c51c42038142294440989a5194e0fa450e82671fb5078e0508a51006200cc2f68fea82bb1cc425b86070bad055e3898f4a824b202450e409f8142027c52840a3806200cc2f981c31d2e205204fc0a31442027c526823b044e30141b1836906d60db44d28a1d1452286450a8009145a202c83a8a30813f028c510809f142a0db42c88a41100e20245188a1d0bda142204fc0a3144200d401b8125147a027c1b1836906d628745148a19001220245168a410e4e1b8c633827e813f00d40518a2100660d1401b80351ace290447d89a9013e2052092c0a3144204941298203134a2894409835b06c60da41b58a1d145228641e58bce8147055c5168709014600d401b897482af055c51a849f02ba127c0ab8a350c0e2f2c259822314320e4483b816503c5088e051849f02ae28d4111835b06fa3bcc0b28a288147028c2708a3d013f179404f44e1893e055c51a815da1be28e2051c5cd02ae28d424f8035006e29040518a2d0bde17a451e8a311dfe225c33f815d1acd028e01b80350dfa1b8c60289a50b9a127c0ab8a350b220d6c2708a3d1ae228c477f8d1709663bcc0d880a289c30d6c0ab8a350202094c1cb815d03a21a040a586bb09c217220aec157146a0404129800f01460af44b7914305ca0572051c16514be28a448780a28b2300dc01a8d66893f00d401b8a15093e28641c082230bda28c44038d671481088e3858223102d127e50a8035006e127c50e83791ace142452085ed013d14261bc8035006200cc01b8d671a8e29044d38cbf0242032404f449f8a12127c0ab8a35006a00dc2f985f50bda28f45168a311012230c520911d1ace0dfc5144509870a055c51a8353220a0294084800f020e12e42c8849f8a12269424f4509806a00dc60285090dc5127e6cb849e8b2317342f985c30cfe28f2284c6fd093f2024520425384a628741f4c80514a90e86510829d87ea2fd2129c0a114a2055c51a829d180a2694129881310220d6c1b9837906c617345148a1514423bcc77e87711795094e14e8c05134a25fc47d80a114a2055c51a86f90e061c2438586fd149a28b450c8a411002201c51890fb04a6285442b85ff14520dcc2c8820c853b028452881252611099e4008a5484a7294487d8a15147a2174792880d047f0d8c510423b806a00dc381909c844f00d401b87030f2e) (ReplayFast.packedGroup 6 0x14840b4440f82ba2de21c3c3e116fe1c5437e8acb0bbe2de215ec3e116fe040448782bd070e1df41cb8acb14be1c2c2078b7890d33f145a14119933a348c4d28e270a960464729902290cb03c41a1819d1fd9217e2cd925f019921761cf80cf0285214610587251df50fce154800e848b2eac587824515750fc611883f106810a0e4d48877133a2f9c1f982830841197e32f8bc889c705a4271482f873e25ea415cf4513e1206637e8fa520de36a23b8c7710eb502be0578342855b01d4156480f8eae3c2c3f9480d83a203f40a547fb802e038a3fcc1ff1ef11fbe43f817e8fcf06d40a347d182b60ee23c4c23901811dc6288800e8e8705b439fc56f00c624e2005c00b07c11cd629b852b0c5d1cb634b842682f705ec00a42238186032c111405186361cac02886ee895f2f9c257472796720da45854723925e135a390c2dd0332172207dc4b91ce9035e06b80fa8e3b0ddc38e47118e22176480c40fb873e03ea38ec71503fe320a0d3c19f034e052a388c80f175a200c5b942c7851e0b1c14846a99da2086434681a50295121e37e8b68825b0e44660404d96aa01345bf80e102022d942e9848710ae2cbc0968acb07221d044248711092a2b9c1b990a8825b01345bf8b5516ca174c07085830c2e1c741be8b77102a3fb48548735133e199c24a8c7509e613ec231812d11ca165a243c04d16fe2d540808b650ba603842c186170d522ddc2438acb0e4227d43598b2f0cce0df47f6472196aa01345bf810116ca174c3548b77090e2b2c39a85830c721c841bb880915cd1c8607086171fda33f433384630d7604b427e44878e6a04045b2804d16fe160c30b8391090e012c42489110e222cbc27e89a115ce0dcc23186b30c7233f2354c1010d7e1c7456585830c2e012c3a08849122213f44d0845b0d511c765b280e1009a2dfc38a8b551b1e37144cf899d092a31d469185b50cce1c744258b808e3b160c30b86bb0d6604b431c874308c6165a388c74111e51bfe3ce82168de310144a646dd88be12e495246cf841a233c11946cd83a23c5c0a246b193ca26fa352c9e5230906860d083528c1306c476645cf837e45da1a6c34d16c1169e1018fde8b43153c2e543eb83860dfc46e8e2c8753025c1c5816512b907c65d18aef06c62c220aac1f10032057c0498155075210145ec86a50c110ea64018155101607c400c815f059a06c464b8ba4859b057c04990250772182430a83ec83e3173c0af91890d6218c48cd864d204a0a8c0d181ad081a101403583d3059a1ff42d385a116c217140f883eb04eb051c0a2827507511ac68c481b1035e1a969238f950cd3057c1dc90250a164a8c30a80768c1f19ec307862f0a9a1ad2331c79b22b5195606e863485830b045f882cd01522f3428892368c8b3b5c56b86a5161918365bc8d43168517ee1e284428447088c0ab40398406055a018c03100722f6a2fcc0391dbd17d601c86dc8baf00e43314129806200e40944237807208da12dc0390062096a16dc03100720b6a110c03100720882161c03900620b0a235c039006211aa2e4c0310072241209cc039027102f601880390179082601c82088b6f00c401c8906837300c40dc40478072011a06cc031007203622c8c031007241022bfc031007219a22b8c039006220aa284c03917c5001e0188039000d089601c80310449139e01c803118f9126e01c8031093513860188bec896b00e445944af80722fea24fc03913050a0601c828088f300c401c919288cf00e46504429807221a21f4c039006245c21eec039130d0f2e01880391f7d0f2601c88ac874300e48d84399806200e45f743818072434a0cac039006206521b5c03913990cde01c92ee863f00e40188898862700e401888fc85c700e40188ee6854b00e41e4429d806200e4306429b807200c44e04279807231a2133c0391e11094e01880391e51092e01c80311e5508fe0188a9a847700c47d44227806200e477042238062219210bc03100722f4a106c0310072224a101c039006224f20fac031007221b20f7c03100722222042c031007202120f1c03910d506fe01c888a80c700e4031417f8072221a0b4c03917ed055e01c8882826b00e4623412580723082086c94d13f904169418b30809b1ac482e804c8147157c34740a18fe6448418e409f8e8213ca04dc09b09ce07ba04dc75f0aae1a2c28a80930032092a04cc731177100de29787e6806b00d404c880503b6181c07c8679006e0f74050810c813303e401a8607100a026404f83dd0142028c1cc81050136003a082c6070d06170a051c0ff0d0a1722050c035164e2144050409f813220144078009073201d404f88591a960c7a04fc075006a181c1cc880f123615fc59383cb10a2027c05086a309e614dc9214099900a026401a880f12362c9c0e780a1020a1a8c0514105879600241cc840311f20edc14d82a9054a1b3410b80dd026a455a050c3cb095e12cc007840311f20edc15280dc8133073c01a88050732203c42c80a1014612cc8098099001d028e30385c2814300d43518805101e21641cc8b2701330f2c7b4408f905e2dba01ac80b01f20264047803500120e6408988051a962d8c0188039099210544078bad102a269c4b2899d1a462f9c635899f18ea331419180a116e635ac80c8b27232a2b6452d863b0c7a259c45c80ef0146)) (q (ReplayFast.packedGroup 6 0x12ac580422580362cbc02c82ed170208945be42ed87c22dfc1b4837d06e62c04565911115cd089636d83e116fe006c59781d916ca028c333869105da267c4d2899d135231d46538c6b17ce21dc4018b550ba61c1c7f6849505e22c0413682fb209a1884078908f210a08340f78d9f119e22fc10f8225038e1bcc5658235084a1c940f387c31b4e2dda178c6f71002201410f824116ee2b9c56581ff12410bb61f08b7f16ca428c60841d98db201640518b191b0e2dea02cc0a30cce006c59783e116fe0fbc0d881d9012e0bc417685d70d1e01642ba8b0106d238ac0178b7b16f244ac28a45d783b22e045bd876d235915d62058b1883b306c41f780a300363b9420885570ab607645be8b7b20922e022a6c3e116fe1c5437e8acb0d962de20ecc01b165e0f845bf80a30cce1efc28e81d90e361cbc3818acb17a22de228ec01b165e0f845bf8373092f0afc5c041d98f7e0f845bf89ef1026267c4d2899d135233147138ca718d621dc0178b7b17022de437b821f04821d54565876113aa1dcc7228ef502ce2ddc24b86c3187e147415240a38abe07643ca80a315962e042a68b7d02f60f845bf871b00362cbc1be89ef2012267c4d28805198a33347138ca715ce09948108dbf10061c740ff852116aa03240658c370bae0ca22a6cacb1702006c59783e116fe0df43ca866713de10fc4008b77201226944ce8b7b100a301463588030f4e1eac4a68ae710862d545bc86d9031a1c741fb8fbb0dbe2d940618278887f2b2c1f08b7f0e2a05ee4008b7681472c6400d8b2f07c22dfc3ca866702f62c041368369108626dc65e843f16f62e0440080a316ee1e9c445443f87c22dfc00d91f1165d05ee5c083e116fe157c3ca843116f620040bd886d16ee003c5bc915f035e42ba218c01b165e0f845bf83e386e60afe4028ae681470f845bf843f1025006e15f801b0762028c4278b8083b30bd449140a3857e006c0ec80a303562c6465a8b8083b3076400d82bf0db20ba42278b1907a22e020ecc2bf0036157c0e9800f05de2c6446a8b8080b32df41f08b7f0e361c643818acb1686312c5bc401b9702213c00d82bf16320f4441c89f116f643c41a585590805006e02c8b7d07c22dfc07c8ae71702213c00d854d06ee0de45658aad03b610c43c886b716aa185c83a8b4280372e041f181d9003515365c0805907c22dfc40988150e5e173466e878687c71d845c0884f00b22df41f08b7f057e1e544d28e2707c61ae42b187c9087f200439743e38cb6006a02cc2bf00b22e043e987d510ae1e0c4f489e50cb6076422786b907630bd40d8855f001d01665c088570a9a0f845bf80f915ce0ec45a187e315960ddc2c18857057e18e432b89f116aa0f8c18c87f70df21ca45bc8059102e17b42e98aad16ca076c97a843f089d016607c8ae707c22dfc15f8795134a301469f8def155a016458043b181f22b9c1f08b7f11322ddc3898b810cb20ec456581ff0aea195c5aa8c37184a370a2bacb8110ae15321d8c89917022ddc2ba8b7910ae0ec42a6c54d10710ec607c8ae707c22dfc31c865708622d5455684730761196642b80f915ce0f845bf836306ee0de45808acb155a32040ed843102ca294c2824575857e1e9c5bd450590ae2654358443f85ea1b6215fc2bf170110ae1db8ea50eaa10dc1dc42bf88560afc5be843f10ae153428285750d4e1f9422745058a9a0afc5be8857112110fe42b850513ca19642c087830d7210fc3f9450590ae14142ba89e90fca39b22bac58110ae386c35887eb24b9141642b882b1072081c4f442bf96f62c641f08b7f1702213c4018b55057e1efc21583d11b0e146c1dc89f1107215d44ea86670db207647518b65089e0d6c7f68a4b07160e7c199443785520a8c03c800f0a0a3c0438f42bf970210ac15f854d109e10dc22781d90d5601dc41c877b16f50afe3df85630ede0f845bf80f915ce2c041b1884f1126200415f4893912627923b7c84f0ac61efc21583e116fe03e4573876f155a0de458c83d1100210dc15f844f16f60764878807689b3213c4f284d90896076464948938a6a14a43ebc75516f51dbe427842b071a076c2a6844c88570f845bf80f915ce10ac1b18897160110c642786570cb627c432c83e30edd10ae5c0842b08621f5c5be88d923551f5e21883ef07c22dfc3df854d01622dec400840108062ddc5808bc50a3626744f88c6b17ce15d41a08667043e00bc4cb8b788aeb213c41c86b903b227522a6c3d1163110c6215843108062c6221bc6590a6a20e2201c4030fad10c642783e116fe15ec2bb854d0a9e15d45a189e516f620044018b7716aa287c3aa85e908e601dc3b086e903b22de482b8452885722642188563085610e415f87eb0fca386c5c042bf85f20f845bf8b7d0e5e204c4d28e270f9e1d845bd8b8110721d5c15f89f0886310dc215843105ce10e41f783e116fe224c44c872f17020f845bf8813133a31ac5bd8a4b062a27c435c85870cce003c017855b16f21bdc13986ee913320045c0489788022c62449c42b08722e04448c82b11b220e2445c6fd16f122262be89f4910f01941a040b58e0602d2441c77d0f9a1b7c2a0821690d70ce45658913072241dc7308b6516f21e5c3708f6b10d505ee17782f3118a0edc0bd835890db157c12087b3131a0d62435c1e70d9d1df63e687cb0576) (ReplayFast.packedGroup 6 0x16434889ef0f2e31945568d3f19ae18e429186b50702158c93841b787c22dfc00d8b2f01f22b9c0438135014504b607c8ae7010e028c00d8b2f07c22dfc096813586e6204c4cf8ccd1e3504b65c080a307c22dfc5a1801b165e013407c8ae7010e1a444f7817b02530dcc40989a51ac2267c66282650251045604383e116fe006c597804d01f22b9c1b98813133a2f9c63589a5180a00b42d687bf0d220ce41fa834301c204545bc813507e200bc2ff819b16860eac18f4115970200b402c8fc5022a2d0a094c5e908e6335c8d28e21018604a41c04115810e0f845bf80a301f22b9c0168059100217145bb860308e6335c5564087805a013402c83e116fe1c0c38c886916f100b65c082bf170205ec08a802d1602006c59783e116fe0dcc0518087009a2d942e990a3133e31d44d48877210a26746918c6b134a329c6668cc50b1e1a444f78265070233f48469027053611cc05d891306522d0c2fa86171596423c1c8812d009605240da80e1084a3fdc33a8398822b006c59783e116fe0dcc051804d16ca174c851899f198a1efc44c8b770e5e1332016c01b165e0f845bf83730146021c0268b650ba6428c4cf8c75135221dc842899d17ce33346628b810d2242540e480ef219204540e3802d036e22ea0e3c3e116fe006c597804d170204540518b6506e6428c4cf8ccd135221dc04390c9133a2f9c84a80ef1f22174c63a908518d633148d1908f042e06de40087bf07c22dfc4f78b770e5e1d8c235411581460f845bf801b165e01345b283732146267c66689a910ee021c864899d17ce07247c885d318ea4214635869113de05a445d81c7084a423c1cc4087822a01343df83e10036021c42d419d833206747fb408790022014573801b165e0fe41fb83f501460f845bf804d16ca1474851899d1a46267c6668c75198a174c3df869113de2ddc397808704ca1d8c0e881690702229c10b90271e4e3d62043c80515ce006c59783f907ee09b41f08b7f009a14741f787bf16ee1cbc04341158a3a06dc08a8b8101460f845bf801b165e01345b290a3133e333463a8cc507de174c3df869113de09b41fb83f9163220041eb90d716ee1cbc5738519010e07440ec822509ce42320e8d25f01961b04196408787c22dfc051801b165e01345b290a3133e33344d28c0518ea174c2c789ef0232021c10181d0836f2e0405183e116fe006c597804d16ca428c4d28c05133e333463a83ef0ba61efc2c789ef036e20e43b0826d07ee0fe44008b770e5e0464402820315ce021c0e8c1ff10d607420dbc1b7170104565c08115036f27c41f78b1921e22dea08acb6507c22dfc00d8b2f009a028c08a8cfd082e0f045c090a30ba61efc34888390ec20fdc1fc880116ee1cbc23984750232169c3bf411587822e0431c88390ec2006c597841701460f845bf8b65009a428c4cf8c750ba6420c6668cc50f7e1a444f783f707f220045bb872f02321dfc4028203210e2b9c1128236809b006c1f08b7d022a2c04051858f00b22cbc3488b7f13de2e04218804d133e2dec4028cc5199a20045738b771e360e1c13c8b6518ca2ab448985ed1a7e06dc266838084f3333478d8c75198a174c26681d9044a423414d84e71b520f0c1ee42258b2a06dc1c041d99c3e1b1c100838083a3174c84681b70b36148c78d8156809b04545808b7d1096006c1f08b7f0146163c02c8b2f2146436440a8ddd10262d945a185cd155a1be421f858312221aec02682bd0722012c0e88397141905ae08485ca822b125c1f08b7f00362cbc1b48b7d01461a444f78b191702212c4008b7707ea05ac5a185e911b21c4c23990d9133e26a46668877219204544778e1e82d7006c5978b1907ea20045bb884b07c22dfc1b48339014601644f7858302d620544cf899d135231d46668be710ee425486480e119962d9419986170d6618e44f8883304b60e748678aca82d7160c42580a300b20f845bf85cd0ba617b463b86b316ca2ab40eb81d1106e40cc2e28605002a23e208ac99d17ce42544d48877133e33341e090d708420cac1418519022a05ac271413587c22dfc5978b0106d22f244ce8be718d61c0c1368797148e32b41a180b50b622d92051c2f116a9016600d8b2f07c22dfc5c083e3070a09e45808b8100362cbc1f08b7f026a1efc0ec8b6500b2028c33389ef044a267c4d2899d198a31d46668ca71ac2348c4008803100a2ddc5aa8ae70e0e3fb424a80e10a9a0d6410f84e51686183423982ed1eca497c8d2903115963d8c0ff825f1e2204a419b44e5826a0f8400d88051006200442581d910c6028c2c18b7b0eda1394407438597020f845bf81d9070a2d9213ccb8107c22dfc0ec8b6504f20e162e98c1084f3006c59783f507c22dfc1b481d916ca028c3338225133a31ac5f38d230b660d0424a86f5043e1bdc5bc422587c220545bf413596fa199c00d8b2f07c22dfc1128b790f2e1c0c5238b0106720f845bf822516f207645b2866716fa1e5c4c0870300362cbc02c869105e22d5483d85d3133e26944ce8be11b8e31d46668e27180a31ac69184a501c21b84726882303ea087c28e893906ae04d40008f630d9e37542cd90210a4615ba09ac4a509460ce44f7849f04f204d40f38acb1be20e1457342f190062e02176c2ed07c22dfc85187071fda267424a80e117ce1bbc37b8f53043e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc421854b0f42103c5b241c796f62e0407c8ae701362674635801b002a2cbc0e38b010bbe08b45bc8ed51c99071e5c080f915ce026c4ce8be718d60f845bf8015165e0dcc00d88b907e2103c76a406795961d043df8b8101f22b9c04d89a910ee26745f3899f199a0f845bf8015165e0dcc00d8b750652019c0f981c3155a012c0e3841f05f20c2414988e107222c020e3c015165e006c5ba81c3155a06ec5bd8b8101f22b9c04d89a5180a09b41fb85df070e08b41018b791ed62d920b2c3c50bf60cac41f8fb082b72e0407c8ae7013626946b0899f18ea33141f08b7f00362dd44f7812d182104f618b82d2825b1c4c7de8edb1a9211cc6228dbd0576335c0ff826707ba21f42b68fe8822b07fc61f871d065205c410440cd82d23842014c6fd06e600a40fc806521723ec479d852507b902be0808efd0b9612f48978ef306b2397409e834d02b628fa053c5e51821026e1f08b7f002a2cbc1b9801b16ea3c94608407980f2227c05780cd02e2110a03cc8a504063ebc16f8346806f17946ea40338966003a016c5e518de065200acb81003600b400a80971d3900564008b7b00662df400a8b79005a1e9c3b690490aae3b9458c840507a210aa019c01516f200b401b8b6500361efc0198b1907a22dec0e3868b097e157c2ab899714961d5404d89d5080227240bb8829089d00ce5bb801516f200b401b8b65025a0f845bf80f915ce00cc3ca8b7b02ca2c041b18bc5134e259458c83d100f23a940e48095034a045405341c9802a2de43df801b16ea0f845bf868b221e026412189971686415c1398ea9176900ce1f08b7f002a2de4016803716ca03e45738b7b02ca2c041b18bc5134a071c7138032838f00b458c83d1087905f631c865d00622d5208ac4bd0dee324413b926c8067006c5ba83e116fe1a2c04c855f0aae2d0c3aa8761006500de016801b0b5a1a1a016c01516f20f845bf80f915ce0454016837702fa2b2a016c3e116fe03e4573801516f200b440a899f199a331408a841513de00dc5be8b1900862b2c38d880116ee06de0ff8046806f30441f08b7f006e2d940968707092a2dec08a801516f21e9c3b690491b4a1d5c58c84371391045601b8b65002a2de4016812d07c22dfc07c8ae716020d8c40a8b19133a2f9c0db8803022a2d541f784050e0e0d042d48f98836f2df4401812d07c22dfc07c8ae7002a2de40168363102a26746358be71172269c4b2803716ca006c5ba89671a46267c63a841513de2d5463d824f1d1e067c0bd8363102a267c6668cc50e1a0804023419f847617e434f4115802a2de458c83d111aa0ee45bd8ea5086e0c9a01bc03707c22dfc07c8ae7033e2b2c58c90e30229067e00a8b7902fb010c58c403796022c6401b8b7a825b2dec0968b18805b006c5ba83e116fe17940168b5482cb09042978165108d04b600a8b7900362dd4769866701f22b9c1f08b7f006e2c0402190e315960456401880112261c745bb403787a200545bc83e116fe03e4573836300f200dc25f84bd014d00de1b185c30b9617340708815133a2f9c1a2821f0dee39a401b40a79d4a0ee41db815b05523b9203cc3ef08061ec425f852f0dde087c37c8f74802b0f845bf80f915ce006c5ba89ef17022c641788b550bca01e400a83ef0802100c580853f06c6482440a8acb133e26746628c75199a31ac5f380db06822dec070822f0462029c3388fbd04a642e40bd40a788060fbc421802f0f2a213418d876d238a0f7c2d0401585e22d5400d8b7507c22dfc00a8b7d1be6267463589a5180a389c4cf8c75198a1c0c5c080790bca2c6407c8ae7082a27bc3cb80a7005e1b847de82dd10022ddc1868f15037e24041e39091155a438c58083fd1bde226c2148882814f2df40bd80a38cce1e5c5aa801b16ea0f845bf8df3134e32fc4d28c051c4e267c6668c750e0617944f7808714222d0c24a85c30b96181c0708aad12260de408f86950d2e419c3e44015802a2e041f08b7f00362dd41788b550bca365c0bd401580f22e0458c884d07a20f845bf89a5180a2dec3b688011d4a20e45bb83b9076e05f437e8437002a1d543ca894d0dbe10f4683407980f20f845bf801b16323b545b282f116aa03e457389ef07de10042018b010a7e0d8c8518707133a128c257407997022c6405183d100f20ee41db8b7b1d4a253421b904880f32e0458c83d1077201e400d8b811632028c1788661109a0f440cf8151089e11344f480770dda14b43eb407987c22dfc00d8b7517022c640518ed5109a0bc45b28b550bca0f4436d879517861db44008ea510722ddc1dc83b70c721bf403c815b1f72309c71b40a385e22d5400d8b7507c22dfc5be8df3133a31ac0518ed5005d028e5b282f116aa006c5ba83e116fe37cc4d28c050e0610544ce8d23033a1e5c8be8b9513de211437082dd024a1722043c4730bde1bf43e2856d188a1ba44cf89a503fe08046b080a709ae02f4133914c80b349c4183404d933a31ac4d28c050f2e00bc6e383ef01c23a7a016c01b16ea0f845bf85ef0e2235f45a1401b810e0f845bf801b165e028c07c8ae706e6204c4d38cbf005a163c02c8115160204b40db8b79009a319466581b5155a244c07092f8836f04b401680591f8901360db802d025a17fc08a8b01010e0f845bf801b165e013405180f915ce0dcc40989a51c4e) (ReplayFast.packedGroup 6 0x60c086810e8307057c0ac85130172262c92c80770a02003a087c00b1752144c5938bab172e1304408899f134a3314602810f1446118c29b86c300ee1d841a5410f892a12f45088b9e814f002c0708b2701ba144c0ac8bab116e0394333876104e210cc5cb84c1014e20444cf899d198a348c36185b508c62dcc2e08460814f002c593815901ba039413884330ec222dc289815f1756027c5b180a716e631b46fb91ef0bba202c93c918f16a21ab4154803f047a012c1c8875f02220dd2053c00b0a262eac94985c1171a288c2f7847d16a1027e0058bab0b1e17941539293203100d6593809f006a029c0044035860218d4201850b242100260058b6301c22c9c5d58639030607a42018401080a14446528009161e043c31b8b731752199c33d8fed171a0d8c6fa8af5006a2d420f4c00b164e03845d58bdd07720efc9088af507820aa429690910c6e2aec33386a324262dcc58783631fd9060e5938513192e08940d784030486004a04fcb2703d2029c0c1800b017618e45938bab16c607f42cc8dd5194a31d4201899f17ba027c408418383062d82121c2a924b214ec6e54183964e07a41128403192e060c1df82a90d45060e00581e916e62d8c5938bab16c2144c64b8667044a100c1dc8bdd08ba060c230889d092a269c383809f237d089664b80090cf643a421990f483fb2c9c0c380d1192e005c5ee8403076219ec33240d180162d8c5d58b730176423463a899f054e2c9c6ea91bf013e034455d824506fe2cf42008bdc813f002c5938bab15ea0dcc7788363167a123c5878043013e2e7c3818ba883d3002c5938bab0c6a142c2898b61154e02ec1e090db1d822cf457a83731919060e33385b3092a288c5b0400980162e045938ba50f7e2eac50580970a7e1ea470c851104860c040048b970c6e18e47968ad90cce19ec5c687111022267c4d38cc512ca1a6c15a8df913f2059c3b08b631b52352426681fd019900260058ba5013e2c3c5c08bab164e025c12185110c6e19ec5c680950cce2dcc70c8b9706020ad46fc83cf13f206243b08b632182060c65c80e1021e21147f6894706c6331457a8d4900122d420c1c00b16c62e045d28301056a060c0c381891bf2027c5878827012e144431b8639164e090c5b98e19175643045b08cb91d660c6c231836f123233f421a836d1d7e2aea04fcb81164e04ec4a681e9001e1444129809f0cf618da04fc00b164e2e0409d894d03d2003c2888c3504a60c041218b731756177c5cf8e19172e1bf43889195044a365c24a85a3133e26742bc8cc51a461e342da80e11bf227e43b08e81013d094e0ac82b484871a8c78e422580162eac5b98711232a1f742d9413b8016177c5cf8bab012610340aa815f0a1a2d8c1dc92a3204a199c33e81af0d461c44334861516e63e5413880770a6e14cc04f87070b660d6c4a58357180a087c3aa87950dcd027e0058827092a168c511809f09ee2d8409d861e83d30aa420588c88397002c37c8b3b0e162b0c48889b3002a386459b41c98096201c48888090392089411c81e91f4e052c0a481cb134507a607e81e8844b012c147835712a6082c0f4c9b31ce2484a0e4c91100960f9c4d98fa70af229bc1a784fb08b60a3c105921282fb2a4c11d417b874e2cca005c00b2541056e13d8bde80171ff4005413da05e005207cc0dd0029029e325909321b6028e15183bc813706241f6406b83760fe421040638042008c198402f87320d7421391a3078600e200dc3d9054604f200ac3e116fe006c5ba8b81014e2e040bd801b16ea005459783e116fe03e457383731702026c4cf8ccd134e25944d4887702ca2dec63a8cc5197a2c644f786bf02b62d0c033806316fa218439781c903fe2b2c0be802f182207e41b98edb006218e441c83c107b6277439e87950d860fa4349869909a100be00a801b16fa2dec5c080f915ce026c4ce8c6b163227441db880307de01ac04c8b79005e028c76a417d81f22b9c0fc83e116fe1afc397801516fa2cbc5c0809b133e33340338b7b134a30146628b1905560a8c0be81e90ec21d4440186c316aa118c14e80ad08c2206c24a8a1116f107a65bd8015165e0f845bf801b16ea03e45738b19055621845c0809b133a348c4cf8ccd06e627bc41c88030782435c1d98b550656146411180bb122611545b080e101c621145b2417d87c22dfc00a8b2f01f22b9c5c0809b133e3334033801b16ea27bc0be41c987c22dfc35f872f002a006c4308b7d165e03e45738b810136267c666806716862dec4d28ca7198a2dd458c837313de0ca41968be507821d843b188390c72200c5aa8913019200c42fa8acb0096071c14a89c3142607a410f85db051a0e443988b01045e2de20e3d1410eba1d5c48685590151018e1f08b7f002a2cbc07c8ae71702026c4cf8ccd00ce31d400d8b7500c63b6c608406786e621e2031c7bf02b62d0c00d8b75002a2cbc1f08b7f01f22b9c1b98b810136267c66689a712ca26a443b8165197e26746918c7513de0f740ab81bf00c630fc471893912ae2b2c0338225155a071c0e483f904da1064101822d1caa2d92112c1c306d6190441041c980362dd400a8b2f07c22dfc07c8ae706e62e0404d899f199a269c4b289a910ee05944f781570f7e2d0c0e381c9019a0b6410141c9970203e4573809b133a348c635801b16ea)) (q (ReplayFast.packedGroup 6 0xb1c8738e60850f319436c823d04ed0a0e38487d884fb2bd40098373167909ee2e5854f1876130a13bc10107220d5213ac13b03f6034c86a811a83e31c0c37040e38902024201ac0e30069002e00581f084e7002c42a427180161912136c00b10dd09860059186807f002c01f425d80161d2212cc00b14fd094e0058c0a848b002c2f5424380161802112c00b1a7508660058a42842b002c2b0420f80162452013c00b004d07f6005924483d3002c5de41cd801647ea0d7c00b235d069600591468347002c7e34189801628ea0c2c00b0c39060e00583ac82ab002c56b414780162cea0a2c00b10c104ee0058ba6823b002c42c411b80162d3a087c00b16e104360058bac81cb002c31240df80162bca06ec00b1571034e0058b9c81a3002c3a240c180161d3205cc00b0e95029e0058bb0813f20546cb837315d5026e1bf8f7a811b1d04458406f8e620e4a004c009174900ee3ab84370ea900d60678b60803307d44c7400d86d22fac8f8400997022c9c004815f001a037415580190ebe1e0414b8c010a22100c232841080330024593800d01ba057c0ac808d006a02e400c403580120234593815f129a2ea4009800d01ba05645cb84c100321d843a7862f223e157c4f98ea506920f0416881f300ee2f946d4853912e6173401d88f10b56202c05d832f15e900664e790eb00ee003c7318ec88027002c5d5400d80162c9c0048183172e144c00c815f02b22eac04688b701ca1d841388ba9098200d44cf89a5198a3014361846308c23acc24a801314220aa40068b9e806b002c593800903062eac0ac808d01ca09c42608019116e029c0af8811102600d41ad80751ade157c1d88cab26220d5c92d403b813e2d8a01ac00b0a262c9c004815f02b201dc01a862f17e63ccc39a853b079e2eb4230894d097a1b7201ac00b164e00240ac80770b9a060c289801902be18a407287610a723acc00982a9001a1d7c0138bab076232ac174809f16c6202c2d583b7129e086c3568f89073e0a2a004c0d300162c9c037803511f20ee41de889505462a9c84c90930076003c6528bad001100ee0d881ad0c6e1ccc5b04035801601bc5938bab006a2cf404d837f06e60da455d8af5161e030401d8ac08137002c01a8bab00de2c9c04d83d31d820f542859051039a19545b18639021e18dc0048dd5035e0d9201ac06f164e0f3486d850b186a19540878034813701bc593809b118a030401d8b61030a08544a783af081a1dc201dc00b164e01bc06088c51756484c01d81071576003c5b983010bc20022060cc3525461444232409b80162cf419f8af517560f040378b270f6a2c3c04d80c1039a0a5c03881890ec210cc3c986ad172e209c06881f303d6226c37e9003173d034659392a32372306a060c00b01822eac5b080e1212a23d447b88fb199a242c4d48a0f083e108440a881304c206d42e6811d0df22b6455d8f1701c62dcc15391ef0bba201c321860f16a213042d5809920562122060c00b17562c9c611832b11ce33345f38909133e0d0406d841f0842205410f80e104ba06d408d85cd15b22aec0a3814504fa03045b0409b830a08544a783af0ead01be593810d0a1614443a9874f077e0ef48d6840312660ec41e08ec1001e05540d1840d0c6218e40c48bbb013612340378b6101be034430185c480df2c9c04592b70016087c42a8bab167a2bd45b18b0f1b3e424447d8abb135201bc13a410d8c6e2c9c086855f18e6195431c909921260ec41df82a90d4608640688b60821b0a8c1de82d10eb9034e5938513192e18d4086810f01a635ba087c00b175642648498b8d0bca2d8a069c55f05460d2c16883bb20be0bd4009408d964e0564315808d01ba060c06989fd0c15034e593808d01ba18ac0af80d300260bd492c853b1cfe4302069c00b164e023406e81831756057c4a684c117521e545cb862b02b21ec42ae8b9f004e288c231853700ee0d2c16582cf0ec21b0c4b48c13198a30e44d289910dc2204c3e5821f06b609641458ad8811b002c3158b2702be05645d582ab186a1d743ca894d0ec214ec73f8433175201dc8608b9709820b3c95b8c31043e297c2418553173e009c6728977180a25e466289a513261b0c40887c908c6173426584f316a100260868b27001203743158c348013002c593810d0c722eac0698073031219240c3864f11f2430444a8b8d011a00240078141167a329490991951ba22aea069cb2701a60aac1ca40d38016043431c8bab006a2cf40878511194a18dc5b986670cf62e346e88abb01a62d8407092130b6a2c3c44e8369199d034e06980d0821f2c9c00782a913ba23e2086cb270a2604ec0ac815f021a002c593813b030618a408785130c722eac2608811134a30140d290990c862d8c70f84630566083c40d8b9e834b002c5d584c1102226746918ba916e62e348ca8df50b662d4424a8a2308fa36ba09dc00b021e2dcc28980190c722c9c5d58035192e2cf433381e902aa06c433e81a5035e2d8c5c68dd107720b3455d8e7f08ba1d542308795092a16cc6928707050e227405d835b06fa2c3c4d3814315b204ec404804b012107a664b8019164e07a46b789f92132089434641e9935a42648c78c9d05460b4417a83ba821f144c00c8b27021e00d464b86850d460aa446292590ebe39fc84483ba821f144c593815902be) (ReplayFast.packedGroup 6 0xe563298014872718ac00a415382a600521c3c629002905660ac801482bf057c00a43858c9a00521bac50700290dbe328801486db1a1400a435f8cfa00521aac67b00290d4e33c8014869f191c00a434d8a2200521a4c68300290d1e2818014867f144c00a43378a160052199c7bf014d0cc63cb83ca827319ac25a405b80b604e2194c4e712850c9e011877c80d3163c0344321935e3a2a01ec73100790c5e4a2813a8613281c74543018eb24312178cc5b0939088e03a86a48043008411142ed8f2e260206ac73b01a902263988088804b00942c842e98c2e3422173c4071e05035e30880d685b7213c54642d38f5a1262167c73b1fa90b362ff903285970aac21b42c7991e33ea160c7270275027604e8a62857f33bc53142bd8eee33ea15ac3a31d150a9e3f480de852b301c087425184a2051a141ca011f8509f645a80d284ef13c424e4239a596046a0f0d21f2189072e9648e8a83934b547e141c5a1da12720d9cbb714c503f6247815481ef2014004409f9ad633ea026c47f2015009e1398ed915be0de4552823d009600fc1ad835105ce0a440138014807f2b7c1bc8aa500363b64139835b007e0134594403f8096185c406803e809b0d6c1398ed915be0de4552804d01fa358a026c2731db22b7c59b835b06f22a9428f84c904822c447308d8d1ac6331c4408e591fc212ec61a9212807f090402582a680373b64139835b007e0dcc1bc8b31154a006c59a804d1672024c59485ef0f8a2674691851f020a147c5968241166e358c07080fd223634f42dc409380961cc414a404d84e63b6401f837300362cd42ef8b36803700fc1b9801b009a2cb401f837306f22a9404f8ed8809b03dc01f8373166201340e48b28803700fc1b9804d0db60de45528ed904e60d6c476801b0ab613145888d8d20ee0af413b401b812600fc1b98ed904e62cf45888b370eda3b1400a88b713c20b0400d40f78012013436d8667007e0dcc082827306f22a940808ed90b9623b424a809316622ca42f78709102226946028b37002a1db4013862f13c2194418b8ee91b761fc2049c03f06e62cc40268b290bde1c2440889a712ca26946b08e270db60de45528ed904aa09cc59c856d0126040407b86671dfe172c595849511da37ac26784d508de011443d887d10fe236c45e81b30d42064c0e282db00ba1da20d9c639034f18bc00a40f784e600fc1b98379154a01345948b3901260404598856d0bde1c2440889a712ca26946b086db1db20d6c5da8e01036a18e407b849511da13540208ddf028617f42de81819cca05de319801481ef00fc1b9804d16522ce476c837901262a9404fc273056a09da049cb310bde1c2440889a712ca26946028b2d020a396c6698f9b176a1e6c3cc818f047d013636d803f06e60de45528ed904e60d6c1168711165a041404986f9004e1d0459c804d1021024e76c8273007e0dcc1bc8aa5045a027c10f823d0472024c07080fd1bae484c2568711009603dc2bc84f7034e11fc44e87391665024e04f821f007e0dcc76c827306f22a94116871101ee024c01f8ed904e615e41b98379154a08b4596804b06b602547d38611165604143888b310366267c4ce8c751a4616cc588849509ee118c727859b0c7202ec00a814303c205dc0c08aa6836708b43888d971022072c5994093813e3b64139823d0e2e087c01f837306f22a941168711012603de59c8bc1134a301459c87030db63c8c3704093807e024c004409f807e0dcc1bc8aa506b609cc76c8355013e2444025828f045a1c4407080fd1bae15e40d3889d134e03dc6cb8b3281ef012c1059213095a03da0d3c1050b6a2cb204fc04b058e0a441168105165a1c4459c832121ce2f0485f8a8f133900fe76c827306b62b7c1bf8a9f05061c44572807b0366069c13e8ae100960a9c45a809f15e22efc5e0896b009a038401f8add170a0d5a153c7311ac60a541af848484fb0a0c57281b304f90a0e56f837f153e2ba476c8273045a2b841538ed904e6087c1ad8adf06fe2a7c0808d63116a1c2415a84951aca0a0a15ec1b10ab61c5a15aced904e608f408085cb05671a8c00a42a784e63b6456f837f04ee2a7a13ecae90bde2b7c76c82730b5a01ec0d381c915da09f44ce827f0f8a2bac57885a917a109f676c827306b6348c2da80e11ac5072614187df133906ce76c8273043e090445a81b315c21c2474d41b39db209cc12088b5043e2b7c1bf8a9f0b5a1c4404f8af1177e2f044d28c051ea21b820d3c27306e60dfc54f80fd06b60d5c1b98273081a2b720c4c6370029024e139837306f22a9407e809306b6005458882a7166d02363a0891100960624598822d0e22072459686a9020a2ccc6cb899d134e348c4b2808d0ac615e434f800f036a03f41f381a7036502360258741011a13ec04a84951c1a3e9a0c4c7411222012c40685831092212c0c4800e813f09cc76c87411222012c45a835b04fa0acc04f880d0b0621244258f71031315742ad87ed1dee1b44359876d13d9027e56f835b04e63b6413e88b50566012c3a08ae9045a06244da8ae50d52200404f899f133a269c63a8d2312ca2bbc217858f0b660e9400a84950c7220c46a942b395de181c5728adf0c2e01ec2e682731db21d04488835b15ba200404f899d002a348c2da80e1054f1db46fc800f081a0d4a14ac241150e))) (q (q (ReplayFast.packedGroup 6 0x2c0c0258711052a4a3440381431b6a38da04ac0d7031e298c4298017160609c4025827306b61cc40ae8295012a0b3c06a8851100e01dc6ec88010286047401e844c812b298c429801704e20574388818f175e0784757899d1a46025424a8048812b298c429827102ba1cc40c7801700960d6c0cc86111c5202548e1419994c6214c00b827102ba1c440c78baf16060784757899d1a460afc14a873100960d6c0e581430416211206bca63031e2ebc4298017160609c4025827306b6035c0e585e503d6078415f8eaf133a348c0cc873102ba0a540248143108a1254105c4f701c2118c66a8ebe8333298c4298017160609cc13880d7039617940c78baf03c23abc4d38965133a31ac4d28c051c4e267c66282bf02ce012c56d837913ae10541ad8b07161e1e5c1868a1119ca0e5478a849504160a54946896b1086066416e819e8417181c0a68e65002a34746db84f483d7200458741ad869a1d520c7ca6310a609c40c7827304d6022439b884d161d063e139827114c6214c1ad874114c2012c18d829303d641e4604818e811329843a0831b05e604ac3d68088831f2c3c530804b06361d0414981eb0f7e10547c2887508a601544cd81cf0b51056e70282ec802f09c41398a6302b60d6c0c780170afa1364587415b90a6063c00b827104e60d6c30b81db02b60c5458781ab909e27c435e415b88a2213c58740178c2e0d6c138804b04e6076c0a68871035a38a40d5820b09ea005c33f86d9161e297c187884f22ba056a105c27104e60d6c2be8577001e0c3c52f815b85220a242488b0f109e056a00bc6170096338c27d84f5030e169439d8017191506ae138804b0c2e0d6c13981db10e206b471484b30b82003c52f830f0522137c587884f0d75063e429827104e6082c97a82850c1229820c2c84d063636043c189e913ca20ba0c0c85304e21a4400d841502262ebc0e585d91022269c4b2814904722674691800b133e31d43cb854b0f3e03640c6866d0133026458340d98b6616d406c820d06c603bc4518c3d2366217a0a4cc7b0cd617647f887190ada3e6c53589a5133a0af47138d23022e16d40c785f9190a08fa0a1c8530d22006c0a181cf04e202542c5804b1b6e16242998149035600520a4c8530b5a05248b0817682930d6c0c041438d2236dc2b18baf10a60d6c2d683cf029215440a181850472163429981771cca19ac3f38a6a828705242a881cb0ac61a446db8baf079e09c442985d900960bac4b08cbd1be6204438681e10286207c57642eb86b619ac6d6869f0c7206d40c0cb8b02ed05262b186911b6e0f3c138885300360d6c2d685890b16003c34680750a66012c18782eb1c8613b40c0814885d71a4400d8271001e0c3c429858b009640346db835b0e760a4417982eb0eb6002a0a1c6911b6e158c13888530096006c1ad8851079e0ddc0a143cf8bb216b434880e122c20f541b1928d079d0f562d6916101c226d41e7c5b51292258434d863900290dde025847f079e03520a1c04b10a21cec70286911b6e0b3c40d83cf00ee15cc3488db7001e16240e785330286399400a435186460ddc07e431d88060ee2172c34f034d060e07c8396825f212c2c1912103061c043f982f3025d060e425858322420c44172812f8b06212c402835906a2060c09789c48593003c2d48f8c82e705cc1c04097812e15ec3d687f30fda0b24395831c840f15ec103436186c203721e9c45f1f3d049e0c483970a5a049a1e7c1d510b90f2e159839687770e541d842f78a42149c29282f6876710041db90d11ed2112c659847687630dbc03b4387909a20141e883a711aa0ee41ca836f1426057c1c38077207a472418c800f01f2112c22784b903be04bc2e543af909a0c6c6978688875b2a0c205824903060d421d5c15f077102ce0648371016637c21d3c84d25e10e962c781fb01ba0e8e12e80e109a50e76084825c8383213462b4039838206ec01c433182da08246cd42ed9bb2003a105c8530c3609c2046c21f03e101363e585210f9900fe3898a8a804f2b7c00d82731db20de4552804d003609cc76c803f166a2b7c1bc8aa5004e0d6c1058b290c2e023459e420b80362b7c1bc8aa5004e09cc5d981a3007e2cd476c820b0e123fbc4d2899d180a348c2ee87091a86385c607819b0dc625c43678001093d082e24a8469050a257c596402795be0de45528ed904e6006c013804d850e2cb2013c03f166a009c59482ed1671009e56f8379154a3b64139803f00360d6c026802704162cb436c8c648417185c025880d001e2cd459c87030b5a0cc4231820b091209445958dc5196e4692105c39d06aa082a1cec34d166d0cc62d6857709ea13f425685551d4e1cec105cb35166616b459c8703142230144d2881104a23fec0d3404d809a200c004404d967209cc00d8adf06f22a9430b835b1db2012c01f8b350e061254234825110222694602899f198a2cac026800916222cdc79186e1043e02a423191a501760c940a486c724262ccc10587888153185c02584f5201615f42bb85db21ae02a2026c01b04e63b6401f8b3515be0de45528b390c2e12542348703009a2ccc1988251165620444cf8cc50d22277c2668b37067e1184231925f03b10cc64018b3c8587264c161405d8cd60cc202dc05d00b504d638c813480770a5c01d40158c6a00521cbc6310029) (ReplayFast.packedGroup 6 0x23547e14163826e058a0adc6070096374c0ad412b900209cc02b80030276034c3cb807500e609c406a818b007606b4025835b0666390c21c8441088e04ac401810f021a38dc7e18495093a0ee4752915701f1015e1b78056836733ac3ae8a77051d015e00182730316015c41c41ad909e02245eb89f50afa27920c3c2a30696100c1c98dca8077000c01d8187031609cc00581819f8604461e8814b0c261ec420183ab001d00ee0c38003023604ec0c5827301a6044442781fb1f860f4440181cb0302431c36a849d021e450415981a7072e0d343dd803a8303178c3828003031609c41398639093a0e541b780770546060411181e103e62aca0c8c63d0c760f1c0f188fe8223000c0c3827300ae000c7e180030276046c139827101aa062c0c3808903f615b441c863901a61e5c382835b100620040e580d1044a178c24e819108061abc09b82ab14260a2c08882f900821c8c13a41918276046c0fd856d089a112c0da82f90d42223c13a41878006004a0c0c315079a0a8c313414b8c260a5c3aa834d067e0cdc201800f21b61f4204cc79f0dfd02363d881ac802f005c3aa408b892a271a044c84f1fa620e418a89f080b31d541858017866e01da001c003002e0d8c81b404581120152001c271002e0d8c0c580d504e60d6c0e58191175e2bd40019075047202346b8881120f62ba42e6829503b617c4660808b030e01cc3584003802e0d8c57a8191175e072c13880d5134a3584001804515d201643ca8f51011a06040ae86ef092a20044e34059802e0d8c57a8191011a016400b836315ea09cc1388add07a203541ad81810132052c1ca80cf0015052e0a5807681330f441b786d3077211240af830f001e0acc04c414b84e6005c1b1827115ba0f441ad86d30735016600b836315ea064402c808d802e0d8c40082a680b309cc1ad827101aa062c00b836303222bd40228ae9039617945d78add07a201642238003134a30146b08181029620040f0808d1c8608e40208d04829709cc1ad827101aa062c00b836307a2016421d90f100150236025815d05220234576405990721b4c226844b03aa0c541d84045802e0d8c57a818b04e62b741e881988007005c1b18af50322072c37c81810b5a2ebc00b8363031609cc56e83d103322ba40228f51002e0d8c0228aed0bca1be44ce8c6b134a3014713899f18ea09c406a811304aa09cc20a814b19f2210c33881f10dbe08c41068085114630f44718059094e000c22b885e80b315b402c90d4808b179437c89a51ac2267c63a8cc504e2005c1b189d301aa044c12a87250e62078411c84731db635242b684d724be1d943f780448297005c1b189d304e20354089827306b60cec0f88aed0e4a1cc40f0814b047106064ce8d2318d6005c1b18af50322072c0c5827315ca2b741e8819915d201ec4228181067a210a0ccc84f069e20e20c8c271002e0d8c139835b0322002436988748323005c1b182731f262bd206bc31b13d2213406b418b8316035600b885306c2037a015c1db109e2754015882f1066337418786d901a904760ed811d0f15062e139818b001212747e189d50056063e0ea8395019d062e004818b00150476427811d0f1e14d40d5418b802e0d8c13989d5005607541ca8add019f056444a818b019e0cfc00a416f81fe056e303882c823b0c541688fd281af0f944174099868e069a00bc0091002005a04ac34d06aa069a00bca6310a609cc08e81db01ae2ebc04a801704720784389827106b600244278fd305f20c5418789f1013220e43b0877f0ac6161c35c814d86aa003a08ec11d0011052e1f7814a823b298c00b823901ae2ebc56d8b0303c2298c3e289a51ac2267c63a8cc50bde275c096811c82971f144d38965134a389c2b685ef0e26105441f8df5176a06d40b7819108920be43bf87cd0eca1d8c3cf819e81af298c429835b012a09cc138831b01ae33b40044143866e069a06bc1e114c6005c11c885306b6025413982710636299c581827f133e31d45318639002e08e400483851b7a072a06ac14b104a1ada04cc5cd03661b6435b4017802e02561398b0f07a22bda00bca63031e2ebc4298017160609c40258095036a02640ae8607160e1c0c3cb8b0f01aa118c0a181cb0bca385424a80d709e9050e4018b0e81ab2c3c06a811d90062bf206aca6310a609c404c815d160e005c581818f175e09cc04a81cf03aa1e5c06a81e10e062b6c2f28f3b064a469206bc8530c0e2ebc2b18803039617946f989a712ca34042e140d58e06214c3038271009609cc1ad873b01aa402c5378495001e201c18781cb05223e046f9409984e6298c429809503aa073c138804b06b60264167873b01aa01dc0ad811c8133298c4298017251a0a543888273012a073c0da818f175e2c0c138841503c20afc75789a5133a269c6028c6b12ca1a7c00585650132298c3cb8ce5029a25aa04aca63031e2ebc429801704e6105404a8b070e061e5c0a181e101ae1c4414a928d178225ac4d2899d180a31ac6728f6b029b1c8442140d7961e035c531885304e2012c139835b0c0e20b40a688030117022c3fd412b8c0e20b407f804b1b9204ac007831514de12cc03b853109f5050e04a80d714c6214c138804b04e60d6c39d80d51b920474303882d14de453a08ec2710e76298c0c78baf160e1e5c3818853002e)) (q (ReplayFast.packedGroup 6 0xf042fa8ad30e62024c02582e9027e01bc27c87b911ae12c43664219882e2f52102c49d16da2e845c8870d057a2d7457785d320f605dc4cf8cc518ea333413284cd071e36a4361817387020a6a094c9350471045e4008173022e04a47e181cb83960d3c09a822506a60e5c095833f07b20a8c0af800f01f20edc17a923c83971dec11241739006045c745811b021e17448628219027633ec34881cb01a61e5c7b78e3112ee1d943b18c750b2e05cc2cd41cb82520726058815b869e0814138835f06aa146c00b800f07b6056447c4117822e2ca4400880316562ce43488b33004741d44cf8c75198a17a438c8022822f20040ad81cb02521a444018259022e088c58a8b1d16260724139899f198a31d4011422387de045c8788224822f09641fa83f707f20fbc401807d0122267c4d2899d18ea389c602883d044609ac58e8b1713b6045c589426b933a348c4d28c051c4e267c6668c75198a200c03e869104d60a1c4f18b4716820d3c1388b49189e201457081771e3613341184287933a267c6628c75134a389c1358c0500fa43c44f8828f060209c63d987b104e2082a135c28704d62bea143c07d04d60a1a147c69100450a36101839904121f2a143cb0515fe275c08bc473022e497c142c20304eb0824270422390062cfc5ac8b53162a3dbc1118b5b040a1ecc3d8827186be003a111c2711629056e40081cb0252056c1118275168e41d44d2899d180a31ac4218b1d0cce0d3c1028285060109d609481cb02b6088c12c880304ea09cc4ce8c6b108602c4333834f050b04d41cb812b066e0cfc165815901f2435c4ea8335052d09d6348807d242e267c4d2899d1352331463a8e2718d621dc266802313c62d048478823046242141b9880515c108c627083990eca052e39f87cc804713342398dbd1a92311492f863f0eca008c0a5422384b2200c5ac8223046226dc65e91f104ea2bf2118c803162a210c333834f026a0e5c0958337059605640af90d7076e27548d6800e8447200c59f807d16a637fc4d2899d180a31ac7b78b1510862d6c3338205869e082c28d820484171ecc3d881d7801e057c1cb415b8396200c094822303ae056c3ca82311639056e3ca815b041602c2139c259012241d48f88d59048a2b141438afa82b71e54142815a847308242b783990f9d056e04c86910472056c12c827316250a2e402800284e72f144cf8c75198a232c2f4827283af04a40e582591006088c0eb8795050b09ac05841d790061a440eb828b050a2c72145caf706d203c458b4285a42e267c63a8cc500fa02641428b1283af485c4ce8be70f2a0a2c5b48b050a360d3c00b83db06ce075c558428b8f2a0a2c0c6851b040a005c1aa83db02b21edc00740f18cea03c47f6428ba42e26a443b899f18ea331403e879f0f3a1a4404c8203050a278c57d8369210a13341374285919609ce2398dbd099a497c31f4223844609cc58a427596b202446ac8245050e2b1a139c79504e309ac57e426f841205a48378da6802f275400b426b8a3608141af8355001e0aa411fc40b0f01088e12c91f1133a088c58a82398f2a08c628d822586a60812111cbe70f2e2d6c3ca8b53162a0d3c28d820506be0d541b3800f15520aa4309906313a2075e0eb80ce840b0d3c1728337067e435c03b818302b222520e5cb2310062d7c5a68129040a0fbc1fc907307ee088c87890d9133a348c4008b4d16be1a4412c8b9308e6072c5af8b9308e60d4c6328b5f156e201466b8af083972d7c2f48b6f181e3d9492f81ef12aa18fc28c90d7039601da102c80310020814111c373041b20145784205969a2d7c86c89a910ee267c63a8cc50bd209645c984731b7a497c102420b831a0d4c1a78135072e04ac19b8159001e27548a28076840b2e4c12c8b4d1406311418b84ef20de0f720f5c865183e006600c87a4825304a424e413586a60b92094c12910022e42094c80316ba2e845a58719166e27fc348880515de04d409440e781ce03720f1c15d15a5078640a89a712ca26745f389a51c4e267c66281190d86207417141d5878a08220e5c159077106ce7a78ade829f1a747c7814e83630cdc00a80d581aa057c4a641a9804e0dfc7fe418b83e630b2049c3910125060659b8aef06e6308a0bbc373004d050603b90d7053e0edc1a981410a2e069a0b7c94d13fa418c287826e826f034409b828c82b70da457b414f8c82052e0f1895482570d340d340d582b201cc50480f880271e5409d849d0f2e052c069400b839e0c6c3fb8d99040a14cc0d881a902ed000e13980130006002c029800880e70cfc3aa4057880a124a01ec84d085a47dc20988390b0a448201dc1cf02dd004e001801301aa09c401d804b0006062c139835b00ae2794039803d1072002c0c0815b1f86033c03b839b05461abc201403d84e609c402b839500ee0c5403989e501aa062c01d81ad0096000c1ad800b054200f47e1816300eb1abc0c3403d80961cc4702808d029e003c01e849280e7000c861405781aa00ec138805704e6062c398804b06b6002c03a8111066e06ca02bc36f00ae199c0d383370015015e001836f04e6015c06a82710076012c0c5835b02561cec0e5807308f614ac274815b093a38a44168fc31d8a3c5a0e5c49d066e0e220adc273000609c41ad81ca80e701cc025880302b6072e21d844702c6) (ReplayFast.packedGroup 6 0x20045908803100a2cdc0b68003027e267c662800502521efc348817f21962e4468d8b5d16da09e4577417f800a1d042c1884b069e052c527817706aa003c1888cf30fea435c17783b6827f04fc18441778d661ae4976839682db02c409480050e52160c42582d304ae003c0a5c34f02be0d7c1cb413f9026428c2438b988253200c4028b370006001408bc7bf0d2201f440a899f199a2bbc62c8b4b16ba2e445b6871304f100164008004821705dc57740e7839602c2037c3530b8500160588005039601ba054c425195e108202fc5410a861c1a002c0050161009e398810a800b01bc08b800519f6051c09d90c5021e009c40280df00be26dc4dc89bd12da23dc4bc8e2710ee052c05380d30dbe33948be8f6b092a087c1e48a6301ce037c862814710060d6c1b881a301ba055402580a90bb6118c68e86c30ec21d72073ccfb021e25e4069917d028e037c47b8f6b0792298c09d8ce5043e1b7c24a896d061a252447588031d16132434881291e36036c09f82f9060a05540738391009602a40c5828881cf043c0e680e68297056c037412987ee0bf40b687cb0eca04fa02fc0df10063a2c862813b028e33ec037811702b6029c069812906b60dc40f481a301ba055430b804b101a017c29f86731ed61294107800f12fa42fc44e81f680bf045c037835b03d2185c025880d0296068c0ad80a7069e1324348880300be25dc36f8ce5092a087c0548d1d05ca04f41aa89d52549017e4118cc5199a017a0a5c34f05aa052c726405f861a0d741ad80850406036c468893500be0f14065856f065e07cc0fc823319ca25e44c987cd05f2106c1448843047a052e333812b001d04a60ad80d3104633ec34881290ce6423c7b584a5209a25dc4be89791c6e331463a8ccd113a264c2ea830d0b7605fc78d81690702229c079829901860cac2ce84170d821f2a094ccfb02b6034c2648691029623d4484897713221b7c672917d079204a41fb82fd13b205b41e1813e8253208c2648691040604a442183ef21e2064c4b988f11e3608242df87cb04321b3a0c9c203126a0d3c2648691061a036c02f81670ade275403b87cd0afa0cdc29e830508c61b3c0f386c68253080c41f85af032604a413a80611282304c06d41939e3631e4842414b9046331463a8ccd061a3c6c06d82fd1c9a04fc4c989790dbe45f42d7814b02ff11d43b186c282970e047ad8466827f01340a540db842e080c0b4820908ea383a05fc3f705fa3a340b6804d0549009e002813b00de1e5c0ad80d2800b01bc3488803000a277c5958b3916662cb4128870d20f6267c6628c75199a056c4028b35004e2b7c1868047071e13340fc838104b50016037813f03b20754402800513ee2da457585d302ee20544cf89a5133a31d46668e27180a31ac411815b014e2e3c1c78f6b09c201fc2e783c30576326203fc5252009001640281d503b204fc037811709921a443868225133e26944ce89a9198a33347138c0518d62f9c43b817f13d62b940bb8f1b02b62dac36f915f000a020c49485470a820824523884320421f34460841719d100168af8c050e1a1b7c43b80bf00fe0fe442181970336064c06d888d084a06541828209118224741198005094d02fe8af81a91c9a02fc33b8959041106a63868115063e291a0bfcd2318d6333463a8cc50e1a045c26486911006174c15e882302b613340bf835b035209f40018ed90dbe3dac67284950462087c92f8463015105fe0ad834f10061c3415e85d3022e1324348817f15da3dac1188167210a497c4ea83ef08c643c403b857d066e14f20bfc5d30e1a099478d817f04620e0445486731eae34fc7ad8a4701e507560ec813f00de045c26486911006279c15a8b5916a620145718177178a267c4d2899d135233147138c0518d62f9c43b82651046056c5ad915f1ed645f41e4811507ee0bf43e6804d0e8504565e2899f199a331410181150d9e01940ea8bd483b304fc03781170f2e201411181d902b62e3a0ecc79d0f2e1324348870d044a267c4d48cc518ea21dc41d883d02b62dac4fd8f5104fa174c84282650e0e13340ec817f08da426a112c70d20f62f141b98ae48447200c0ad8b5a83cb2b1c8008920827f01bc348880314062d7c5c98b6f0ba620145788177102a267c0ad80a704f101be0378b20816b024c15f406f822e01bc2ff8803100a04fc05381e5093a2cdc5ae8aef02ee204c4cf89a5133a31d46668c0518d62f9c5d08b911732284405a8495161202cc2348ab4816717b405941e59006045c0378805027e17fc2648ba1093a074412a8a37014e16b45ae8b3717222e64577817720fa369c8af899f134a26740fc8cc51c4e301405f8c6b17ce1b0c5088929016a11b4253823311a6249209fc5ff096e04fc136849d166e2bbc6288ed9133e26946628e27194e2e845c88ad3060a07fc4908269043e010437b87952042158c61684f483a312745c887db15dd04fe25b85ff1f8a312439886810db222142e384711332041c1779089077d01be5b6880510061a4408b8205093a2bbc0bb8b5d166e13242e990a3133e26944ce8c75199a389c6028c6b013e2e845c8870d0ec601bc0e88b99146e3dac411823080df1274851899f18ea027c4d28ca7199a33142e9811709921a4438687650ec60744059838103b22ad412d87470652118c30b81e50176)))) (q (q (q (ReplayFast.packedGroup 6 0x21dc04d8481167e24dc00882d90eca1d8c3e182210072327c350884102ea108a04dc1ed1e822b1c10f837d013500464d38965134a35843ca856d0bde24b416c8ac7013209042fb88cb0dee2aa424a81c3002215a45358641108205d41f540c39006001402f80b300c21e7c3ce879513ce1b6c1fa836923e2267c4d2899d134e26a46628e27194e2f9c4b288770186120459f893705b2080c19887c3110e01fa061c803096e3d046af821f013720140f2407f86d21e7c3ce856d0bde24b416c808511a208d46cf40618f3e1e743ca89e70e222d4c408866b133e269c6628965162a018457e807f167e28ac56380f715c64004132809b01831d8c3e080b580721a7a04dc37d1b4d01fe3ca851b0cd637b45358639036a070c00b8aa907b6033a030c7950cd62c5428d8811135221dc4ce879f0f3a279c1fa836912ce005c04c820302ce09bc104806103c1018e059800510062d7c03189b7197a026c6b8859f01c62adc05a826c80c702cc4018b5f0bca2e4c501805f000a01fc0608063100a267c4d2899d15e2331463a8d6117ce03e4061812d1699030e25b80c30f661ec4159816b001d03e657885e5140641cc108884301c204b43338f43169903065af85e5140646445b7884301ee0fbc839801b15e23c947f68c89133e038463a8ccd06b23b6c033824107ba30fc56a407f8166200c5af85e51726280c02f879500fe018c4cf89a5198a31d46b080c101862d34402812d15e1030e7a08cdf096e092412382b30b964684084810701f6003a060c80301662d7c2f28063135221dc4d38965133a2f9c4d28d61133e1e545c98a030db641cc16080c3043e0b7c37b8f41092a2d3472485450182159c00c8fa50ce231bc1ee40c3961612ac10640c1998a24ea03fc7950166200c5af85e514061b6c002919116de030c079807f018226944ce89a705ee329c6918965100a16cc637801b092a0f7437b82bb056e087c120826315a903ce37c8ce104d903063ca8b5f0bca2e4c50186db00fe267c4d2899d134e331463a8ca71a46259476d85b30a9631bc24a86f70dde087c1208ad501820df4264825f02d2247c60a84a881872c2c160859f0e0e26742a48be703d502ce002901880bf017c24e409398de055c31d8f9c80bf200402f406b800a2e1a02fc05f000a200c0358092812f2cac2f28b308127029c5c38d7116b901fe5c48d7116bd01ae59b800500be2e840358a37134a30145cc81f1043e01fc00d8277121e071203fc00500be28dc053899f198a346c5d0806b0b5a2e1c4ce8c6b037a17945c889a51c4e2e6460281f100b6385478a89a910ee333463a8cbd100a2bbc78d80870502247c03f83f907ee20fc11d841c80ff459c67c8671073205e421286950b2d01ae002805f1742029c4cf8cc51a36269c4b28cbd0e2206f45c38b6d17222e643358c6f00b9018e40a80911bba0b0479a8ab680bf200402f80051006201400d8b5d00d62e1c57780630c722e442f28b371e4a26a443b89a712ca26946b08ca7133e333463a8cc517421d8c4ff80b3156a05940968329169617d40f140639006001402f814500fe20140358b5d00362e1c577883907822e4459b8f25133e333403189a51ac231d466285e501662ad464c812d03fe078c5a5407f80be00144018761100a01ae0e88b5d00d6090c0ae848080d7006c40a8b9115de2cdc4d38cbf134a35844cf8ccd18ea331412a8ba10e1a330c5c3812d06d62d2c0ae8ab480bf20040de8005100601ac31c839506de01dc158880517221c4400d8815134e25944cf8c7515de1b6c0498b8716da01fc7278dad013e3a3c335847308da017c0ab8cd90e0d024e0498b3680d706f400281451006025c402883907822e44388801b102a26746358b3715de267c6668063135221dc6918be718ea1b6c0498b8716da01ac4228e8f01f2042c5d0870d0412060445280c301e5042e3358063141e12ac45c80ef03fe07e42bf4097837a00144018761100a2cdc5c8809380362bbc3888815134e259465f89a51ac2389c4cf8ccd18ea331408581d104aa025c26482050126272c1b58ab4812f09645b68cc3012d042e3888aef00062cdc40a899f134a26746628c751c4e2f9c5c88b6d040a2e8476d8e8f04ca1c3408c8b0912ce0b8a04bc711170e09645a58ba11db63a3c6f5866b0935001604b8fc3000a05b404b849c81f3032480785711b41025e0028097017305b40584097900203e4002884b069e025c1a9839718ca4bac35c858116420d3c42581291689025e590834f000a201404b80f91096200c094883921ae045c05c810b166d02e605c82ac822f0d3c42581291072435c2c0814b02ee0d54097800e8217160409f810b022d04fe3a0870102ee1fb418883550f79025e07c8005012e2c82050cadd16262a8c064803e812f20144258803069e052c2d482e1025220e41ec90d7012e35a42c082ad255e0b2405086eb1b6206941ba853c8253052c1a789e9106a056447c814d072d03e600280f9025205b47e14129893a03e600281290282001409f8b21000a04a407c814190960d3c1a98135072e4b9c476806f0b96180c53940f982520014425834f06a6052c1cb84eb02b203e40a085810d661ae430181dc825302c4002812902db1db4425834f03622d1209fc0b10f4e1db44258613061627c441c90d70b0218b4395880e8253) (ReplayFast.packedGroup 6 0x5e4850401196be204c4ce8c6b134a30148c88b6f1c9a3dac00840639006001402f800d100a006c80c80a70f2a3db40318797171e01fc0248b1e80c72014002800d1ea2200c7b6879500be006c80c80a71026267c6628d1b17262e6c3d087a30022012459140118bca204c4d38965133a348c4cf8ccd18ea33148c88b6f20a631bc76d90b9019a02d2006c80101660014401800d13be2cac59c8b330bca1c346b8899f134a331463a8ccd1ac20044031880500362b7c045812d008e2ca40ff81ed1585022e3868d71133a348c635899f199a33142f289df020a2cb44218845008e0fbc07081ff1aba2b0a031c00d00be1e54031800d167200143ca80110166200c5958b330e1a35c44ce8d23133e333466285e513be041459685b3092a1bdc1208ac301ee006c0db8ade802302cc0028803001a2cac59c8b3300be2be400888051622006c56f808b00921ecc3d8800f0566057c105818906de1d3c3a990d7038d022e3868d71134a389c78a89a712ca2674635899f199a31d466285e513be041459682fb096a259c74780470402067a008c00d15f2017c3ca801100c72c44024c51b002e0e541ed8159072e23e41594011801a2ce4002879f0f3a02cc4018b2b16661c346b889a712ca2674691899f199a31d466285e513be1b6c0828b2d12ce093c4228c7b04060524077880501b22b7c7478047053a08da006c0b3000a200c031800d136e32f407180111ae23c9407c826d06b6009a008cb59056a2f146ac91f106b62b1c0138afc801b018c059805f000a200c008800d00920264402801b1e4a26745f3808b042a09b40f68c4b1bce2c12045cf25134e32fc5758b1d011603ec15982a90f6608fa07dc0af07462ac2045cf25134a389c4fb85e5160a0fd4826808b0c763ed470f40998092003405980110bca018c00288030e1a35c44cf89a5134e32f44028cc51c4e259478a80fb19ea0264083c843083a31bc1fc83f70aca0a3204cc70d1ae226947138f15003626a443b89a7197e267c63a85e5107e19c433780990ce219bc3338add015e2a7c0d9825d084a038489a839881f71c346b889a712ca267c6628cbd0bca00bc07d904d108610746378adb07f20fdc132823a81f71c346b889a51c4e3c5400d883f011719c433786671ae226a443b899d17ce26946b08e27133e31d42f2808b01333ef404c408b95b60d0c070825d0b9635140454049800a003405980110bca018c024806113ee2da48bf8823108620141f783f700362bac7928fed1912267c65e80e1199a0d64120826d159e05f420e40618bca00143868d71197a201400d80610e1a35c44d28e271e2a267c63a809b134e25942f280fb108631bc1fc83f7051903ee3868d71134a389c78a899f18ea026c4d48877134e259466685e50ce226d4079c165107e02661cc8eac8093001407c899f134a269c4d48cbd18ea389c4b2887700922c148bf904c80931794002870d100a006c02480618cde159420e40499e2a026c024884318de0fe41fb8284809319c494689b507ea0182006c0b300221794031805f000a05143ca800d01e635c44d389a912ca21dc07b801b01f601244fb8aeb10762c7404c809306060f0c20f842707de05ec3c080af05520aca04cc79f0f3a080c41e81bb1c8e0b62024cd71134e25944cf8cc50f3e1e742f280490eca1d8c3e082d9013233d404f40499ae2267c6628cc3009103ee3ca80f300fe2c74060c51b002e0e541ed8159027a4af441c407f9ae2267c63a809b134e25943cf879d0bca20ec03f8765018101fe6b8899f18ea026c024c83b107a35c44d48877134e25944cf8cc50f3e1e742f284cd1b4e41bc03f400d80c61e7c3ce8795016600442f280f9133e26944ce89a7135201246668d6117ce259443b800d160a0fd41b4880515d612ac86485fb043e3d0437b8259168e12542b684cf09aa0b64237801e801b3314002879f0f3a02cc2f2870d001a275c402801b15b6099441d883d099a01fe01c8d10801b1e7c3ce85e507ea0da4402800d0eca1d8c3e18425007200be16389d2801b0da41fa870d198a1e7c3ce87950bca1b6c661888700fe20ec63784cd001a369c3618343043e41bc0128f41007203ac0178ae081f335c42cf82be8093018c3cf879d016600442f2899f133a269c4d48c75199a259443b8049160a2da41fa836912ce31ec8428805043a43245754049933e31d404d89a712ca1e7c3ce80b30bca01243b287630f820b6404c809f8072099c350409b813e27aa024c70d134e25944ce8d23133e331465e80050f3a02cc2f286db1986026c57f8049251a31ec63782c3100a2b6c13280930d862474771409b933e33143868cc3135221dc4d38965133a2f9c3cf879d0bca0fd41b48887107631bc6d386c3068641bc012809301d6080a008c0630166017c002880316b20ad40088b1501862bf4067880500362f144d28e2701361d84309808d0566003c057839c813740fc04d8320819f279c3888b53102219ac411899f134a269c4d48cbd108633146668e2712ca21dc20e80f707ee3c542b2801b15c6085c132816502d1030e4f383f506d2291c8f88cf90ce226944d480f71c4e21dc5718f1500c317ec01783991865004640182b516b2018c059805f000a01840618afd0022038c6ac809b83da2b1a008c79f0f3a1e544f389a5134e26a47138ca712ca)) (q (ReplayFast.packedGroup 6 0x26946b0899f199a31d4662800d0f7e200c04d8b6d1642295c2d980e11db612544028aef025a019c5a583dd0e5230fc56982410d92357201bc5e5001a00dc026827f0b3e18642458afa809b00dc2f2800d0f7e267c4d2899d134e331463a8ccd1ac231ac5f3896518de27fc13b91df1612210c402879515de3b6c0338d9f025a0f7410f8b4b187e440456940378db600343df803704ee3c9201bc5e5133a31ac5f38d2316da09dc8ef8b090b66210c2a481ea802b2cdc5c88803000a00343df806b009a005400d8b5d1e4a26a443b89a712ca26946b0899f0cd620ec4ff8aef17321bf403f4015972201ac3378671009a200c0028667002a2d7400687bf006e018441f85e5064627fc5cc86fd1b2e38544cf89a5134e26a424a8cc5180a32fc43b85cb00ba03840e28ab5098e133408f88190842031c1524061801a1efc8ef8b910bca016c4cf899d135231d45f3887713fe09dc5848b991032344c1f88edb00bf021401cc03911c602a202dc5e51b2e167c58340378bca0c8c338866f0cce27fc5c88841006e2e643d186fd1b2e085c4d289a9180a21dc02e81c500b62064133405d921e040410f8cc90b95016e2f28d97135221dc40c89a712ca267c63a81f512722ad42638a170842208416281711c7d00de42085e50ce219bc335827716122e6479287a3133a26a410b8be710ee2064133805b022601e401b405b8bca3c944d48877103219bc33881f5127202144c289a712ca2ad42638a1710421d9c69a404d972200540358667001a00144018805003606f42f28f25133e26944ce8cc518ea35845f3804d005e2bbc8ef8b09068604b40708b4b09160972026cb21004b02bc12e83ad021216a40078f49097e03942e14015985201aa006c801004a00347e1801500be00140a2804900b6435c0268395027a1d3c41c405b8ef20cdc01483492549013686b805f13aa016a014c36f02850096006801501a64314053804d10063a2c09d800503f6051c67d805f028a043408782611c6e201425184a501be322402e8fc312da0c340148e93004a26e44dd89bd1c4e259443b806107f20fdc06d4061827643144018e8b19f6051c02e897919ca087c4a4884501c2037c47b83c914c61b5408d806101ba018c1ad81a306ae0554107804b069a04ac2ed83951899018e02e8949108a24fc76d896d061a25e403181bb05b203b421287c70329018e1cc8467084a1f3434c8f5a80c30dec1d040259046393406d40159002017c401800d1d1604ec00281fb028e0514862880500c2037c4db88af125600a43d987ff013200140068cfb028e07ec09d804d218a01844db89491372389c02f814500521ffc0c68803021a043c74589bb12ca027c637893f1db602d47e1884501c2018c0fe88eb137a21dc40280df00064324049891d14c603bc47b84ab0b66057c36d8015010608ac4ec84a9004a0f0422a859b112a0d9200ac005013e00340a381fb0276200c74580611376259467d810d00be3f0c0a28029136e2524087806303fa23ac4de8877100a037c00190c9012623dc53184ab0b66431449f8edb18de1ffc0af818d0f6608ec101869b094218e4003820b002a2f5465c87531ccd02d63878c0f08f1026615980990749018e3ff87b102be083c031409f80c226dc49588af001a201406f90c500be200c745813b000a07ec0a381450cce09841d280990ffe00a204cc0ff18fe172c517811a80c3003402f804d000a0514030884307de3f0c01487b30f62003c0af806387720efc86b875306de0052030c05f001a00140a2866700523f0c105839506de275486b805b80ee0a8c0e3404d800a051402f800d0f2a00a60608fc280234af409e400d900200340028803014e00444ef8b2b16622ce45998f23166a17946b8899f134a26744028cc518ea33347138c0518d6006c56f8ce5061a007c421804705ba3ef428481f903fe233446f830704661f341fe823a803f35c44cf8cc5061a26946028ce51c4e333463a85e50cde19c40238fbd03f2036c01882d724f9004600680a7000a200c402801b1026267c4d2899d197a331463a8e2718d6346c80c80630022007c2f28029171e2bac7de804d1086107472683f900c2159410b823b07320c9c1e1865e809b204c4cf8c75199a17947de89a910ee2694713866f0ce220fc864805b05fa198c02685ce80b7085c02d82671f6a165a030c63b0ad641fa02dc21d073249c41e1872c8053200c002800d100a006c80c80a700c6004400f85e51026267c6628d1b134e25944ce8c6b134a389c65e8f1500c216b40838813134a389c78a85e5133e331468d89a910ee269c4b28ccd0cde19c407986710cde204c4d28e271e2a17944cf8cc51a3626a443b89a712ca3014576915f1422016c05f80db042e07d404f89250ada05e492f401f8036204c4cf8cc51a3626a443b89a7197e267463589a5180a389c65e8b5916b62b8c06780c31e2a09948af8a1115fa087c24a801f1c9a210c1f783f9022a0d642b281010486107200fc6670cde19c42e5825301c2040455481c31b06048c1cc919f003d004680c80a71026267c6628d1b135221dc4d38965133a31ac4d28d61199a2d7c5c98b9b15e217948af80110b5a01fc6378e4d108600a426683f5217206fc1ee88d1011730fc119407f8bca38546668c75198a19bc266812d02ca42e40b483dd123e) (ReplayFast.packedGroup 6 0x2d740118d1b146e3314386800115de2e643708b21043e100405b90e319ce0d6c1da8ab515a6375405e8e82804720145ae835318ca3f141da803f169500565c88803002a029c5d08b5d146e001c3488b991c2a125401183531d0e2d2a00acb910162200c4028003102a2d744cf8cc5000e00041e8835303323f143b080119a922d2a003c001002a001c401884f0022009400e4035869e0252012c00107a210044e480b711aa3a941c6838b0552093417f40118002009458e834f07a206644ea8159002100960008805004a029c0018817133e331468d89a5180a105401a8b5315fe2b945b58161099a1e5c1868b171bde0f440cc876113aa1dd40b38428806b00044028025014e000c40b899f198a346c01a804d18ea33140008691099a00741e881990ec2275436186c502ce08040b9404d95fa2d6c7b68c9b00732c540628ac6806b029c0018817133e331468d899d1a462f9c4d28c0515da3d4456d8ce5189e45f40928f190b6900960538003102e267c6628d1b199a31d4348800116be2e4c5788b9b217202c41c783d103321d8436185b708ea0e0200ac007014e00545d088111722000442789a5180a00045cc8b2119ca10044e480b7043e0e3417f4015800e200c4028ba115de2e440018b09014e205c4cf8cc51a3626946028ccd18ea2d745cc8b6d071e0c347b5816101e2036a003c001109e001c00a835b016e02c200ac0151722056c58e4015839200543868805102a267c6628ccd19ea001c5778001082a02c4023804322f1001e1a781c9002a20144018001109e2e445848003005e2c843868815133a348c5f3899f199a31d46628001082a0f4441c876116ba2db457780f1099a011c1c786c303f208042368006802b00545d0401980020f442028839077205444ea401582b62c8a006c43d0d1900064008015001a000401280191f8500960008fc3001a00543b68025002a00343b680d5006a00e48d68cb88073435c1dc40358eda035486b80a3000900060068015000200b600e80198eda035400c802586de06c200cc8c521ae0ee41de840d0546003c03b834d072a04f2002c029072e0e5403b4001800a200c00080970506200c002800100360fd400c401b95fa17945814019800a000400c85e520310066002800d002a201400d876d01aa200c0008481021a41a412187bf13ce2d5c5ac8afd16b60c24571899f133a33146668c6b17ce0fc41a18c0d217200e4421879500e60a5c01a8058800300343df800510062014026800124822c54588801b102a26a443b899d1a462f9c635899f18ea3314017901915ee2c7456e8b1f00320d041a18c0d0dfa206476d8fbd07e208bc01283dd0062210c85081950b2a1e84075824a800301344018005100a006c40a899f199a31d4662802f001a1efc0008b2b16622ccc56f8b350dfa42e402384cd1f7a07e41ee80312142064439e4001809a200c0028805003620544d38965133e333463a8cc5005e00343df8bf9000220f441f92b107ee0fd48598afd160a3ef485c802d0dfa457c0b483dd00ca23340454001800a2fe400a800d0eda03540268805003620544d48877133e333463a8cc5005e1efc02d800100ba2c1456d86fd1db620647de83dd214216dc39e863907823f8c1cb8cb90771017600a800d0eda035440a89a910ee26746918be718d61efc00c8c0d06860fc4070802510861e54039829716c202ec6ea8639030606c486b83b911f230aa012c66f0ce207bc04288ab11c602a40e186951f5e3752000c815135221dc4ce8d2317ce31ac4cf8ccd18ea00bc5c78b0715da3b6c00c834106863ef4864816907ba229c4668989187e009402e8843117232c4000823480bb199c33883971f5e42b202dc00517f20054006876d01aa01344018805003620544d48877134e25944ce8d2317ce31ac01787bf16b22bf45ad8ae3192a303440c83f10bf600e40a786f5108606ec0e185b30f2a1e841138073052e02b201cc6fd135221dc4cf8cc50cce19bc3358671007207bc28c84ef142e22ac86b80f50312225419f80ac809b200c0028805003620544ce8d2317ce31ac4d28d61133e31d4662800d002a013458a9241005e1efc80c8af7163a2b7400c812d162e41a4589404d802a00343b687a70eaa0cdc03980d50c260a5c02c90d7077232e41ca8182807319bc338805e806f0ef41ca836f261900b631d8382803319ac07888430e0e152c60f86f50031000600080f4802b200400a849c804b269c65f899f199a31d42f280c9007e0daa00acb37004a00144018b5d002a2e1c6b88b990dfa2e4200acb911006001400a802516ba2e1c2f289a712ca31bc65f89a51ac2267c6668c75198a00343df803713fe2e6437e802d099a2014577812d00ce2d2c1ee8e8315a60dac1168ab4805b00144ce8c6b002a0094401800d0f7e2d745c38b991c9a1bf44ff85e5134e25946378d23133e333463a8cc516da295c5ca8edb100a2bbc03383dd058a03b4016403796ba00dc5c3805b0b3e2c1201bc99f133a269c4d48c7518d62f9c4b2887716422fe42f28c6f13fe2e4413b91df16122e6476d8843103222e43d09209037e00e2012cb37172206f40598005004a3c94402801a804b005405981bd006e00340028803009a2c84402802506da0acc2d4824908160d642e08f8c809b179400a8005134e2594637899d1a46))) (q (q (ReplayFast.packedGroup 6 0x9e58a81130bee009c58b8149162500ae00680212351008e0039018802300340088b1d1722008601080008023001c40182430e1a20444cf8cc5199a00440158023003500ae0038011001a2c8400fc00107160f4420089c91cde23541d4839b014a0aba008c0071006090c3868811133e333400680010022007c010c401139243c446a82a90596057c0ac800f13aa01dc3aa855f0051007e011919918322c52008c0071006090c3868811133e31d4662800d0002105480c80111a3600140d78aa315ba2c5458f8f07061a0642008c38b0486010c01380a11629003600e800d174220140068b93000e2e245018001082a000c5788803000a2d7c136918b15aa17944cf81ff198a3334023400d80222e440088007001a201438680032316267c6628ccd170e200c5ae85e5003733d4000841515de45e4023400d900a004400680031612001c5e2899f198a26945c380010e1a333467a8803018a17944d389651ac231d41cf8113082a2bbc266812d1f7a011c5a581f90402012c01886390322308c39e802100b617940038bc5133e31d47de81571262267463589a5180a3314386800109fe116424a801b146e2e6401f802a80371cc46af8e051356474c0d34011900a006c008826d001a462c4d28c05002e0064020401b851600443868007000210545e2899f198a33344028cf5003e2afc56d81ff1006006c023401f800e00340089019178a269c4b2899f199a31d4662870d0226000420a8cf51006005c00c804d0bca133401780471f7a007c100805b8102020c337819e805f00bc55e401f8bca2f144ce8c6b134a30144cf8ccd18ea33143868001082a011c7de81ff04022b443cb801f0057058406d83fd108500664ea81110001005e00083d1031d0036006800704da005c4028ecb000210548c5899f16362c744ed8add1546382c6628ccd0be6011a00bc805002e2c24006826d2316005c4018b5d17222bbc4cf8ccd15a61fe455a4017900a003413680071006090c408899f199a016c006880300ba0064003800d100609b41218811133e333400b866b005601ec8bf8b5315921fe45554019801a09b40038803048620444cf8ccd100a006402dcb9316162b545af8af10ff22ada00cc0071006090c0068ecb04da20444d38cbf13962674691899f199a3314000841500ba0064015805f00b62ac202fc24f15922b943fc8b6880bb2c1457e8adb15422afc064871c8057001c006880304da090c408899f199a005c76589a7197e272c4d28c0518ea3314000841500320054020802b00b72a7c0db8a9c80832e3c3cb92de805700ac3fc802f9ea2326c576402b800210545688abd2172188c0c88f06803320444d38cbf1396267c6668cc5000210545ac8ae32002011a00bcb8316062d5c5578ae90ff22b32006c805002e2c8400b8803000e090c0018815134e25944ce8be718d6267c6668001018a2e1c00c866b17422db400388030486000c40a899f199a26746358be7134e259400b8001018a2e1c00c8667001a32fc0178aef10762e44015870d007f000420a8b91003e2e62015c00304861cc425b825d01c229cc0c489ab00822ad41da812080332e840178003000210545848ab515de22e48488df10bce0ae40c881b8802f004440180070486000c40a899f199a31d4662802f0002105458d8b1d16462b7458a8aa302061c340238f0705720642008c007000b00041e8802b0032450400882b3087a26b4002851b002d004609581d6801b20140068b210002001c401800d048602444cf8cc515de00bc5c38c7501ca1054062806100ba017c577803f0022199c02d4061848602445c389a712ca26746918dcd16962db4584866b049e052202ec007048602444cf8aef170e31d402e805f8c7201a202ec2430122267c6628aef005e2e1c008805b0cce0e5c539825c80b72d2c5d08df5172202f455a401180222e42006c805001901662e185c511da29cc0c4400d800e013c006801c807f069c1cb88ed2441003600083d10056006441c8111001a10d421c840302c61aba006c0d100020f4475290f111aa086c8708445026d001600083d100e2056409e8005069a003200cc02b000220a44ea8d2f003204f41a6800e805700041ca836f13aa01dc1518074802b000400a839506de20cc03b808d030d00560008111105200643ff8048800f200400a8007000200fc401802b01d209141668039003900ae0038001109e07341c680b710ce2c52012c00105ce1b62011d2c501f9005602d8023004a016c0538a37002a20149634015800e1734000802b002a0f44058402b800e200c000802b018a17b455a402b96ba17b4551402380b6029c003800100b22014401802b000602740478813134a301401185d316d6321c564405b807e039c0008803000e173403e81cd03b6007400080390f6215dc28d81aa807f001c02c85cd007d0166003880300fa0734590800107a2076c427834f033222244fa878f0aee100c68f40398002213c20190f111aa27c401c402b8002200c2e6807d039a012c0d6839f005500fe000884f069e04d41a9806f0d6614a41e940158002047404440079002001c0738014807300641f940258002213c1a7813506a600d41cb8337067e3f94539876a80472bf45ad8f6d1bde00e200acb91002a001c4018001109e2e843868811133e26946628c05100a) (ReplayFast.packedGroup 5 0x1fcc02a8f3720910096000838b07a2100443a402380020034029849c801b001c24e8007001a001c00fc03500723f0a005c8051002200c0148b5d004a0004011884d003e035c013802b001600a401890e3164100c62408b871722256c0018817133e331468d89a51ac231d4577812d169500ae014849c804f009c02240298046002c012801f006200041cf80d706362134002802b056600a44f28ced105e114c43a83bb039e00f40b7894d020209ec8e2401f8046002c012801f006200ec4f48785000221341dd8b210002056469783ca8077000418d8741109a33cc4f280550d1220e45e182f5118d00c6000831b0e82213467989e50eda01546c0894d1806286c61d401f804a03940058023006200ec000884d0716007c03682b30b8a170c47681a703120e5436b403b801600940008023109a01641598d2f164100c601280e50016008c01582b30b8a170c02c810911da2534824402b8eda00043d592591e6e2f1a012c0310046000416d800b0636213401d838b004a00ac1a78135072e23b42e582e7007e1b5c103800e807f00041e883b28077002c0a080228063008c0058141005f00043b6831b109a0e2c173802b129a003c2bd91c48057074c20484508017200c01880230e56000418d884d0016057425b8cf313ca00ac2d487f508e21bea015cc0314360972005c0310002008c395884d0056035c0c281c11e6e002c2d4402b80020c6c395802f01ca00ac3958a8309ba0acc25e825d14e6049a018c0230e562a0c65486d90062003a019c00107a2100c22740318002074c1a783970a0a054c4f4402f871617dc0278d0c8057000442687a70eda315a011c007093a001c00680e70043001c24e40119002004400ac0070041004600380df0022055486281ff03f604ec67d8001082a000c53188031d1600540698229062633944bb897d12fe3314666896511f60c343fc832d181a0d1406585930b2a20fc6294015800e00547e1402180423f0a008c007001b00147e140079002001c5d08007001a00845914007900a008c5c8870d004600440068007000200ac59090e30e2220444cf8cc5199a2bbc1a8801a8057008c000800d0f5e2c84011870d00220034003800121c61c4440889a5133a301469188031732295c67280e1043e3652011c023163a00840064027820200bc01d8a7b0065008e0158007001a00443868023004200041c6841513b62b7458a82831ae2267c6628ccd004e0d448cc8046804f1c3458a8d71134e25944ce8d2318d62694602899f18ea331414189db0672009c1098b1f092a1e5c0438ce516260a04481802f24fe2c5c421819d05ba0ffa017c6071795)) (q (ReplayFast.packedGroup 4 0x6400980d3045202ac67286e507f60ff44bb84a50a12085a006c49d000720044018007000600743b6800107a2035401b83a68007002c0068b91000a000c38a8ad28007000c3888815133e3334662800500350036003800d09b60054141400d800e003400e8015800201243788014801b002c0038001109a00741e8800d002a100c1a484bf19520b4c2e185cb01ca04c4099845306321f841dd83a6802b00041e88387077205644f4400d800620544cf8ccd198a0014865801b1721002e00a800b001a007200ac02d00150036000884d07a210044e4803f02b2057c1c689e903be0e9c22783190775002e003801509390016400800d00160014007c00107a204a40cc4005800a2c82005c00d004e0014000831b109a002c5908d2f00462dac00787ad05a60142007c00107a200cc20188e9001d008e000800d1006002c0118025000a20140138b21018a0f44001871106362e643958bf915de31c43358b9116121c1c25a8495156a1bbc02b85a8804f001436d802300161c44012800d100a200c0018815133a348c59080290e82009c5b6402980020f4418d884d075e27a4419813d02b221cc18e40278db62e1c33582f0800b003405c800500390096006802516420034000838b06362134013894d081206842284027805e1db4000831b109a) (ReplayFast.packedGroup 2 0x1200140018007003e0002002c0210007000405c8001001e2c82000c805100600140868003000200340298010800b200400190c51d16037c0fd800502aa002c5318cfb000200340298011027609b408782611f8604e406e801713aa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,(R Z3930 u53 53),Z863,Z863⟩,Z1561,Z2255⟩,⟨⟨(R u7 Z296 7),Z3355,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3999,Z993,Z993⟩,Z1724,Z2415⟩,⟨⟨Z510,Z3603,Z510,Z510⟩,⟨Z1176,(R Z4068 u45 45),Z1176,Z1176⟩,Z1879,Z2651⟩,⟨⟨(R u70 Z673 70),Z3810,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,(R (R Z4138 u45 45) u62 62),Z1395,Z1395⟩,Z2051,Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3949,Z900,Z900⟩,(R Z1610 u64 64),Z2273⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4017,Z1037,Z1037⟩,Z1757,(R Z2461 u64 64)⟩,⟨⟨Z551,Z3645,Z551,Z551⟩,⟨Z1213,(R (R Z4085 u29 29) u53 53),Z1213,Z1213⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1419,(R Z4158 u53 53),Z1419,Z1419⟩,(R u122 Z2155 122),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z141,(R u63 Z3231 63),Z141,Z141⟩,⟨Z933,Z3965,Z933,Z933⟩,Z1628,(R (R Z2354 u45 45) u62 62)⟩,⟨⟨Z428,Z3477,Z428,Z428⟩,⟨(R u70 Z1089 70),(R Z4034 u29 29),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2560⟩,⟨⟨Z572,Z3712,Z572,Z572⟩,⟨(R (R Z1344 u25 25) u59 59),Z4103,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2692⟩,⟨⟨Z755,Z3897,Z755,Z755⟩,Z1481,Z2214,Z2862⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3315 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z964,Z3983,Z964,Z964⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1832,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z625,Z3760,Z625,Z625⟩,⟨Z1378,Z4120,Z1378,Z1378⟩,Z2005,Z2753⟩,⟨⟨Z789,Z3914,Z789,Z789⟩,Z1520,Z2233,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3934,Z873,Z873⟩,Z1566,Z2259⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4003,Z998,Z998⟩,Z1733,(R Z2431 u127 127)⟩,⟨⟨Z519,Z3615,Z519,Z519⟩,⟨Z1186,(R Z4072 u53 53),Z1186,Z1186⟩,Z1884,Z2655⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,Z4143,Z1405,Z1405⟩,Z2061,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3195 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3953,Z907,Z907⟩,Z1614,Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,Z1769,Z2471⟩,⟨⟨Z556,Z3653,Z556,Z556⟩,⟨(R (R Z1291 u25 25) u58 58),Z4090,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1423,(R Z4163 u62 62),Z1423,Z1423⟩,(R u122 Z2163 122),Z2835⟩⟩,⟨⟨⟨Z164,Z3303,Z164,Z164⟩,⟨Z942,(R Z3969 u53 53),Z942,Z942⟩,Z1634,Z2359⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4038,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,(R Z2567 u58 58)⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨Z1353,Z4107,Z1353,Z1353⟩,(R u7 Z1977 7),Z2696⟩,⟨⟨Z763,Z3902,Z763,Z763⟩,(R (R Z1506 u29 29) u62 62),(R Z2221 u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,(R Z3987 u29 29),Z977,Z977⟩,Z1698,Z2387⟩,⟨⟨Z484,Z3564,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2626⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1382,Z4125,Z1382,Z1382⟩,Z2023,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3918,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1531,Z2237,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3941,Z884,Z884⟩,(R Z1585 u127 127),Z2264⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4007,Z1002,Z1002⟩,Z1744,Z2435⟩,⟨⟨Z526,Z3620,Z526,Z526⟩,⟨Z1196,(R Z4077 u29 29),Z1196,Z1196⟩,Z1892,Z2660⟩,⟨⟨(R u7 Z694 7),Z3827,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1409,(R Z4148 u53 53),Z1409,Z1409⟩,Z2128,Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3957,Z916,Z916⟩,Z1618,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3437,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,Z1775,Z2481⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,⟨(R Z1295 u58 58),Z4094,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2683⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2188,Z2844⟩⟩,⟨⟨⟨Z190,Z3307,Z190,Z190⟩,⟨Z949,Z3973,Z949,Z949⟩,Z1638,Z2363⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4042,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1821,Z2583⟩,⟨⟨Z609,Z3742,Z609,Z609⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4111 u62 62),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2736⟩,⟨⟨Z772,Z3906,Z772,Z772⟩,Z1511,Z2225,Z2886⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3991,Z982,Z982⟩,Z1705,(R u63 Z2392 63)⟩,⟨⟨Z493,Z3570,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1845,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3782,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,Z4129,Z1387,Z1387⟩,Z2034,Z2783⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3922 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1539,Z2241,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3078 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3945,Z895,Z895⟩,Z1590,Z2268⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R (R Z1028 u5 5) u29 29) u53 53),(R Z4011 u62 62),(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,Z1749,Z2450⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,⟨Z1204,(R (R Z4081 u29 29) u45 45),Z1204,Z1204⟩,Z1905,Z2664⟩,⟨⟨(R u7 Z703 7),Z3831,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,(R Z4153 u53 53),Z1413,Z1413⟩,(R (R Z2140 u41 41) u58 58),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z3961 u45 45),Z926,Z926⟩,Z1622,Z2329⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3469,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,Z2485⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,⟨Z1322,Z4098,Z1322,Z1322⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨Z746,Z3884,Z746,Z746⟩,(R (R Z1477 u89 89) u125 125),(R Z2195 u59 59),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3311 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z956,Z3979,Z956,Z956⟩,(R (R Z1661 u41 41) u49 49),Z2369⟩,⟨⟨Z463,Z3515,Z463,Z463⟩,⟨(R u7 Z1118 7),(R Z4046 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3750,Z616,Z616⟩,⟨(R (R Z1374 u89 89) u123 123),Z4116,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2000 71),(R Z2749 u113 113)⟩,⟨⟨Z781,Z3910,Z781,Z781⟩,Z1516,Z2229,Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3341,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3995,Z987,Z987⟩,Z1716,Z2409⟩,⟨⟨Z503,Z3578,Z503,Z503⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,Z1849,Z2647⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,(R Z4134 u45 45),Z1391,Z1391⟩,Z2043,Z2787⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,(R u63 Z1544 63),Z2251,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3931,Z866,Z866⟩,Z1562,Z2256⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z4000,Z994,Z994⟩,Z1725,Z2419⟩,⟨⟨Z512,Z3608,Z512,Z512⟩,⟨Z1178,Z4069,Z1178,Z1178⟩,Z1880,Z2652⟩,⟨⟨(R u70 Z674 70),Z3811,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,Z4140,Z1402,Z1402⟩,Z2054,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3950,Z902,Z902⟩,(R Z1611 u64 64),Z2274⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4018 u29 29),Z1039,Z1039⟩,Z1760,Z2467⟩,⟨⟨Z552,Z3647,Z552,Z552⟩,⟨Z1269,(R Z4086 u29 29),Z1269,Z1269⟩,(R u6 Z1923 6),Z2676⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,(R Z4159 u53 53),Z1420,Z1420⟩,(R u122 Z2160 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z161,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z161,Z161⟩,⟨Z935,Z3966,Z935,Z935⟩,Z1629,Z2356⟩,⟨⟨Z431,Z3479,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4035,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4104 u45 45),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨Z758,Z3898,Z758,Z758⟩,Z1492,(R (R Z2217 u105 105) u123 123),Z2863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3984,Z973,Z973⟩,Z1693,Z2380⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1833,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3761,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,(R Z4121 u62 62),Z1379,Z1379⟩,Z2011,Z2765⟩,⟨⟨Z790,Z3915,Z790,Z790⟩,Z1522,Z2234,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R Z3935 u62 62),Z875,Z875⟩,Z1571,Z2260⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4004,Z999,Z999⟩,Z1741,(R Z2432 u127 127)⟩,⟨⟨Z521,Z3616,Z521,Z521⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,Z1886,Z2656⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,⟨Z1406,Z4144,Z1406,Z1406⟩,Z2062,Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3196 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3954,Z909,Z909⟩,Z1615,Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4022,Z1048,Z1048⟩,Z1772,Z2476⟩,⟨⟨Z557,Z3654,Z557,Z557⟩,⟨(R (R Z1292 u25 25) u58 58),Z4091,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1424,(R Z4165 u62 62),Z1424,Z1424⟩,(R Z2165 u105 105),Z2836⟩⟩,⟨⟨⟨Z187,Z3304,Z187,Z187⟩,⟨Z945,(R Z3970 u53 53),Z945,Z945⟩,Z1635,Z2360⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨(R u70 Z1099 70),(R Z4039 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1810,(R u122 Z2578 122)⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,⟨Z1354,(R Z4108 u53 53),Z1354,Z1354⟩,(R u7 Z1978 7),Z2697⟩,⟨⟨Z766,Z3903,Z766,Z766⟩,Z1508,(R (R Z2222 u105 105) u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,(R Z3988 u29 29),Z978,Z978⟩,Z1699,(R u63 Z2388 63)⟩,⟨⟨Z486,Z3566,Z486,Z486⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,Z2630⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4126,Z1384,Z1384⟩,Z2025,Z2780⟩,⟨⟨(R u65 Z821 65),Z3919,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2238,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3942,Z886,Z886⟩,(R Z1586 u127 127),Z2265⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4008,Z1003,Z1003⟩,Z1745,Z2437⟩,⟨⟨Z527,Z3623,Z527,Z527⟩,⟨Z1198,(R Z4078 u29 29),Z1198,Z1198⟩,Z1895,Z2661⟩,⟨⟨(R u7 Z695 7),Z3828,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4149,Z1410,Z1410⟩,Z2132,Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3201 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3958,Z919,Z919⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3439,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4026,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2482⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,⟨Z1312,Z4095,Z1312,Z1312⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,Z1462,(R (R Z2191 u41 41) u59 59),Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3308,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z3974,Z950,Z950⟩,Z1639,Z2365⟩,⟨⟨Z451,Z3506,Z451,Z451⟩,⟨Z1105,(R Z4043 u53 53),Z1105,Z1105⟩,Z1823,(R u122 Z2584 122)⟩,⟨⟨Z610,Z3743,Z610,Z610⟩,⟨(R (R Z1371 u89 89) u123 123),Z4113,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2742⟩,⟨⟨Z775,Z3907,Z775,Z775⟩,Z1512,Z2226,Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3992,Z984,Z984⟩,Z1707,(R u63 Z2399 63)⟩,⟨⟨Z495,Z3572,Z495,Z495⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3783,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1388,(R Z4130 u62 62),Z1388,Z1388⟩,Z2038,Z2784⟩,⟨⟨Z845,Z3923,Z845,Z845⟩,Z1540,Z2242,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3089 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3946,Z896,Z896⟩,Z1592,Z2269⟩,⟨⟨Z315,Z3403,Z315,Z315⟩,⟨Z1032,(R Z4012 u62 62),Z1032,Z1032⟩,Z1751,(R Z2456 u64 64)⟩,⟨⟨Z534,Z3641,Z534,Z534⟩,⟨Z1207,(R Z4082 u29 29),Z1207,Z1207⟩,(R u6 Z1915 6),Z2665⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,Z4154,Z1415,Z1415⟩,(R (R Z2141 u41 41) u58 58),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 (R u61 Z3225 61) 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R Z3962 u45 45),Z928,Z928⟩,Z1623,Z2340⟩,⟨⟨Z421,Z3470,Z421,Z421⟩,⟨(R u6 Z1076 6),(R Z4030 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2486⟩,⟨⟨Z568,Z3707,Z568,Z568⟩,⟨Z1327,Z4099,Z1327,Z1327⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z749,Z3885,Z749,Z749⟩,(R Z1478 u125 125),(R (R Z2196 u41 41) u59 59),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3312 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4048,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2594⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z784,(R Z3911 u29 29),Z784,Z784⟩,Z1517,Z2230,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3351,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z3996,Z990,Z990⟩,Z1720,Z2410⟩,⟨⟨Z504,Z3579,Z504,Z504⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,Z1850,Z2648⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,(R (R Z4135 u45 45) u53 53),Z1392,Z1392⟩,Z2045,Z2788⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,(R u63 Z1552 63),Z2252,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3932,Z868,Z868⟩,Z1563,Z2257⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4001,Z995,Z995⟩,Z1730,Z2421⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,⟨Z1181,Z4070,Z1181,Z1181⟩,Z1881,Z2653⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4141,Z1403,Z1403⟩,Z2059,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3098,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,(R Z3951 u29 29),Z903,Z903⟩,(R Z1612 u64 64),Z2275⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4019,Z1041,Z1041⟩,Z1763,Z2469⟩,⟨⟨Z553,Z3651,Z553,Z553⟩,⟨Z1283,(R Z4087 u29 29),Z1283,Z1283⟩,(R u6 Z1924 6),Z2677⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,(R (R Z4160 u53 53) u62 62),Z1421,Z1421⟩,Z2161,(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z162,Z3301,Z162,Z162⟩,⟨Z937,Z3967,Z937,Z937⟩,Z1631,Z2357⟩,⟨⟨Z433,Z3483,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4036,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1797,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,⟨(R (R Z1346 u25 25) u59 59),Z4105,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨Z760,Z3900,Z760,Z760⟩,Z1493,(R (R Z2219 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3985,Z975,Z975⟩,Z1695,Z2381⟩,⟨⟨Z480,Z3551,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1835,(R Z2619 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3762,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,(R Z4123 u45 45),Z1380,Z1380⟩,Z2019,Z2766⟩,⟨⟨Z792,Z3916,Z792,Z792⟩,Z1523,Z2235,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z2998 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z3936 u62 62),Z878,Z878⟩,Z1572,Z2261⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,(R Z4005 u53 53),Z1000,Z1000⟩,Z1742,(R Z2433 u127 127)⟩,⟨⟨Z522,Z3618,Z522,Z522⟩,⟨Z1191,Z4074,Z1191,Z1191⟩,Z1889,Z2658⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,⟨Z1407,(R Z4145 u62 62),Z1407,Z1407⟩,Z2063,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3197 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3955,Z911,Z911⟩,Z1616,Z2317⟩,⟨⟨Z368,Z3433,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4023 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,Z2477⟩,⟨⟨Z558,Z3656,Z558,Z558⟩,⟨(R (R Z1293 u25 25) u58 58),Z4092,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,Z2170,Z2838⟩⟩,⟨⟨⟨Z188,Z3305,Z188,Z188⟩,⟨Z947,Z3971,Z947,Z947⟩,Z1636,Z2361⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4040,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,(R u122 Z2581 122)⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,⟨Z1356,Z4109,Z1356,Z1356⟩,(R u71 Z1988 71),Z2699⟩,⟨⟨Z768,Z3904,Z768,Z768⟩,Z1509,Z2223,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3328,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3989,Z979,Z979⟩,Z1701,Z2389⟩,⟨⟨Z487,Z3568,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,Z2639⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,(R Z4127 u53 53),Z1385,Z1385⟩,Z2028,Z2781⟩,⟨⟨(R u65 Z824 65),Z3920,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2239,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3943,Z892,Z892⟩,Z1587,Z2266⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4009,Z1004,Z1004⟩,Z1746,Z2439⟩,⟨⟨Z528,Z3629,Z528,Z528⟩,⟨Z1200,(R Z4079 u29 29),Z1200,Z1200⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u7 Z700 7),Z3829,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1411,Z4150,Z1411,Z1411⟩,Z2135,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3202 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3959,Z921,Z921⟩,Z1620,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),(R Z4027 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,Z2483⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,⟨(R u122 Z1315 122),Z4096,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,Z1468,(R (R Z2193 u41 41) u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3309,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,(R Z3975 u62 62),Z951,Z951⟩,Z1640,Z2366⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨Z1110,Z4044,Z1110,Z1110⟩,Z1824,(R u122 Z2585 122)⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4114 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1997 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z777,Z3908,Z777,Z777⟩,Z1513,Z2227,Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3337,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3993,Z985,Z985⟩,Z1710,(R u63 Z2401 63)⟩,⟨⟨Z496,Z3574,Z496,Z496⟩,⟨(R u71 Z1156 71),(R Z4061 u62 62),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3784,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,(R Z4132 u45 45),Z1389,Z1389⟩,Z2039,Z2785⟩,⟨⟨Z849,Z3924,Z849,Z849⟩,(R u63 Z1541 63),Z2243,Z2910⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 Z3092 122),Z35,Z35⟩,⟨Z897,Z3947,Z897,Z897⟩,Z1595,Z2270⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,Z1752,(R Z2458 u64 64)⟩,⟨⟨Z540,Z3642,Z540,Z540⟩,⟨Z1210,(R Z4083 u29 29),Z1210,Z1210⟩,(R u6 Z1918 6),Z2667⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1417,Z4155,Z1417,Z1417⟩,(R (R Z2142 u41 41) u58 58),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 (R u61 Z3226 61) 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3963,Z929,Z929⟩,Z1626,Z2342⟩,⟨⟨Z424,Z3471,Z424,Z424⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,Z2487⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,⟨Z1328,(R Z4100 u62 62),Z1328,Z1328⟩,Z1952,Z2690⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,(R (R Z1479 u89 89) u125 125),Z2201,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3313 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z3981,Z958,Z958⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,⟨(R u7 Z1127 7),(R Z4049 u29 29),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2613⟩,⟨⟨Z619,Z3757,Z619,Z619⟩,⟨Z1376,(R Z4118 u53 53),Z1376,Z1376⟩,(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z786,(R Z3912 u29 29),Z786,Z786⟩,Z1518,Z2231,Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3352,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z991,(R Z3997 u45 45),Z991,Z991⟩,Z1721,Z2412⟩,⟨⟨Z506,Z3598,Z506,Z506⟩,⟨Z1172,Z4066,Z1172,Z1172⟩,Z1851,Z2649⟩,⟨⟨(R u70 Z668 70),Z3791,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1393,(R Z4136 u45 45),Z1393,Z1393⟩,Z2048,Z2790⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,(R u63 Z1553 63),Z2253,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2980 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3933,Z872,Z872⟩,Z1565,Z2258⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z4002,Z996,Z996⟩,Z1731,(R Z2429 u127 127)⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,⟨Z1184,Z4071,Z1184,Z1184⟩,Z1883,Z2654⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,(R Z4142 u53 53),Z1404,Z1404⟩,Z2060,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,(R Z3952 u29 29),Z905,Z905⟩,(R Z1613 u64 64),Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4020,Z1043,Z1043⟩,Z1768,Z2470⟩,⟨⟨Z554,Z3652,Z554,Z554⟩,⟨Z1286,(R (R Z4088 u29 29) u62 62),Z1286,Z1286⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1422,Z4162,Z1422,Z1422⟩,(R u122 Z2162 122),Z2833⟩⟩,⟨⟨⟨Z163,Z3302,Z163,Z163⟩,⟨Z939,Z3968,Z939,Z939⟩,Z1633,Z2358⟩,⟨⟨Z434,Z3489,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4037,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨(R Z1347 u59 59),Z4106,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2695⟩,⟨⟨Z761,Z3901,Z761,Z761⟩,(R (R Z1505 u29 29) u62 62),(R (R Z2220 u105 105) u123 123),Z2875⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3986,Z976,Z976⟩,Z1696,Z2382⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,⟨(R u71 Z1144 71),(R Z4054 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨Z1381,Z4124,Z1381,Z1381⟩,Z2022,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u1 Z795 1),Z3917,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,Z2236,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3940,Z882,Z882⟩,(R Z1584 u127 127),Z2262⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,(R Z4006 u53 53),Z1001,Z1001⟩,Z1743,(R Z2434 u127 127)⟩,⟨⟨Z525,Z3619,Z525,Z525⟩,⟨Z1194,(R Z4075 u62 62),Z1194,Z1194⟩,Z1890,Z2659⟩,⟨⟨(R u7 Z691 7),Z3825,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1408,Z4147,Z1408,Z1408⟩,Z2117,Z2802⟩⟩,⟨⟨⟨Z88,Z3198,Z88,Z88⟩,⟨Z913,Z3956,Z913,Z913⟩,Z1617,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3434,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4024,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,Z2479⟩,⟨⟨Z559,Z3658,Z559,Z559⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4093 u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2175,Z2839⟩⟩,⟨⟨⟨Z189,Z3306,Z189,Z189⟩,⟨Z948,Z3972,Z948,Z948⟩,Z1637,Z2362⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4041,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1820,(R u122 Z2582 122)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3724,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1365,Z4110,Z1365,Z1365⟩,(R u71 Z1991 71),Z2729⟩,⟨⟨Z771,Z3905,Z771,Z771⟩,Z1510,Z2224,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3331,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3990,Z981,Z981⟩,Z1704,(R u63 Z2390 63)⟩,⟨⟨Z490,Z3569,Z490,Z490⟩,⟨(R u71 Z1152 71),(R Z4058 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1844,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,Z4128,Z1386,Z1386⟩,Z2033,Z2782⟩,⟨⟨(R u65 Z830 65),(R Z3921 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2240,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3076 u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3944,Z894,Z894⟩,Z1589,Z2267⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z4010,Z1005,Z1005⟩,Z1748,Z2444⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨Z1202,(R Z4080 u29 29),Z1202,Z1202⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨(R u7 Z701 7),Z3830,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1412,(R Z4151 u62 62),Z1412,Z1412⟩,(R (R Z2138 u41 41) u58 58),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3203 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3960,Z925,Z925⟩,Z1621,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3446,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,Z2484⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,⟨(R Z1316 u89 89),(R Z4097 u53 53),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨Z745,Z3883,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u41 41) u59 59),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3310,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,(R Z3976 u62 62),Z952,Z952⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4045,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1825,(R u122 Z2587 122)⟩,⟨⟨Z613,Z3749,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4115,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z778,Z3909,Z778,Z778⟩,Z1514,Z2228,Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3339,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3994,Z986,Z986⟩,Z1715,(R Z2404 u45 45)⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,⟨Z1158,(R Z4063 u29 29),Z1158,Z1158⟩,Z1848,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,(R Z4133 u45 45),Z1390,Z1390⟩,Z2042,Z2786⟩,⟨⟨Z852,Z3925,Z852,Z852⟩,(R u63 Z1543 63),Z2250,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3948,Z898,Z898⟩,(R Z1609 u64 64),Z2272⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,Z1754,(R Z2460 u64 64)⟩,⟨⟨Z550,Z3644,Z550,Z550⟩,⟨Z1212,(R Z4084 u29 29),Z1212,Z1212⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,(R Z4156 u62 62),Z1418,Z1418⟩,(R Z2143 u58 58),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 (R u61 Z3227 61) 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3964,Z931,Z931⟩,Z1627,(R (R Z2353 u45 45) u62 62)⟩,⟨⟨Z425,Z3472,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4033,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2541⟩,⟨⟨Z570,Z3710,Z570,Z570⟩,⟨Z1339,Z4102,Z1339,Z1339⟩,Z1958,Z2691⟩,⟨⟨Z752,Z3896,Z752,Z752⟩,(R (R Z1480 u89 89) u125 125),Z2203,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3314 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,Z3982,Z963,Z963⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z473,Z3546,Z473,Z473⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1831,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,⟨Z1377,Z4119,Z1377,Z1377⟩,(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z787,Z3913,Z787,Z787⟩,Z1519,Z2232,Z2896⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3353,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,(R Z3998 u45 45),Z992,Z992⟩,Z1722,Z2413⟩,⟨⟨Z507,Z3602,Z507,Z507⟩,⟨Z1174,Z4067,Z1174,Z1174⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),Z2650⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,(R Z4137 u45 45),Z1394,Z1394⟩,Z2049,Z2791⟩,⟨⟨Z860,(R Z3929 u53 53),Z860,Z860⟩,(R Z1555 u29 29),Z2254,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
