import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2477940 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 4169459615997977296944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 52233044189211)) (node (node (lf 1695903) (lf 8255266907) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 125356540198966) (lf 129205167022243) (lf 129205167022243)) (lf 6778593349) (lf 53332690051105)) (node (node (lf 48932092846103) (lf 3227927) (lf 48932092846103) (lf 48932092846103)) (node (lf 3959873587) (lf 16644882534) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 132506252353741) (lf 7315742797))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 92369177608216) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 6510321741)) (node (node (lf 5570224147) (lf 141304358887647) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 141302345474257)) (node (node (lf 6789122479188201341064) (lf 3277113) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148056213) (lf 5167996997) (lf 62129454227497)) (node (node (lf 53330676293657) (lf 10200743943) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 50583038361620) (lf 132507057823917))) (node (node (node (lf 79791760605864921497911300) (lf 1007667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 100066832859176) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 141303956250849) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 7181492323)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 1695823) (lf 132506789388457)) (node (node (lf 8265006124671624741008) (lf 14630469639) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575925) (lf 122060287959238) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 17249018073) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 109963242962996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 140202833862871)) (node (node (lf 87421443301523) (lf 3211529) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013063) (lf 15638241445)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 55528894308389) (lf 10200743953) (lf 55528894308389) (lf 55528894308389)) (lf 864795044384964764) (lf 123709622509769) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 132507192107241) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117051) (lf 122610245001371)) (node (node (lf 270353) (lf 8188166204) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 16644489270) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 436900846807679008)) (node (node (lf 3246879176145877778440) (lf 3211553) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 8855446076609906966672) (lf 62129722662957))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 105563317338136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 6510321693)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 141302345441441)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638441930775) (lf 7315497029) (lf 132506789404901)) (node (node (lf 88521357631641) (lf 12080021511) (lf 88521357631641) (lf 88521357631641)) (lf 103366643761306) (lf 52232641470535) (lf 1067481769849749676))) (node (node (node (lf 7379454313395251101828) (lf 549504032302579762) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 117659019165736) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 52232909938767)) (node (node (lf 810733704834072708) (lf 1157564758855909600) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 7181459491)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 6375989319) (lf 136905372803273)) (node (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 4094074909) (lf 122060220711062) (lf 69826438291503))) (node (node (node (lf 253969) (lf 16711884985) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3244301) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 126458870415456) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 12214255621) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 62128917192777) (lf 131407546245291)) (node (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 119311441666201) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 132507192074449) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 15704342545) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 120960977551514)) (node (node (lf 1319057) (lf 7248511036) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 141302345490653)) (node (node (lf 119307817394327) (lf 3162407) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286613) (lf 129207314784459) (lf 1908841)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 680003) (lf 7315693613))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260897) (lf 123709890977949)) (node (node (lf 1677893651) (lf 1153061708313116862) (lf 1677893651) (lf 1677893651)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 4353683833214512447510) (lf 15906480331) (lf 136905372803303)) (node (node (lf 123708011454623) (lf 12482723847) (lf 123708011454623) (lf 123708011454623)) (lf 4362575931) (lf 4353854988144777773078) (lf 69826572574827))) (node (node (node (lf 630813) (lf 16644866228) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 126455112319016) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728433) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 1157561459784024256) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 128657222615126) (lf 16040583343) (lf 16040583343)) (lf 48933703852101) (lf 486445941139456068)) (node (node (lf 981886983952629915) (lf 1105925) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558569) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 5973401625) (lf 132507192090831))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 16644472884) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 140202699612319)) (node (node (lf 118209782145171) (lf 3162383) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 139653010145376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455598217) (lf 61029808365639)) (node (node (lf 14832607389) (lf 12885426181) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 114912858317001) (lf 130857723322538)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 136904298930329) (lf 8855513644349823500462)))) (node (node (node (node (lf 73733) (lf 132507191877809) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 2031633) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 6510321755)) (node (node (lf 1543675923) (lf 572024230804963390) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 141302345490593)) (node (node (lf 101715094446217) (lf 3178801) (lf 101715094446217) (lf 101715094446217)) (lf 270245118056103956) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 4501284809600976371738) (lf 6241689621) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 974931) (lf 1122313) (lf 1122313)) (node (lf 3837138962656239321096) (lf 131951596797976) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421873) (lf 123160135041180)) (node (node (lf 1946361877) (lf 141304358969537) (lf 1946361877) (lf 1946361877)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3318163) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091735) (lf 14832738501) (lf 136904835915945)) (node (node (lf 123708011454617) (lf 13422362631) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 122610110881991) (lf 69826572574799))) (node (node (node (lf 1679505) (lf 7986798679) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 139649252048936) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 123159932829786) (lf 62126769446953) (lf 62126769446953)) (lf 3837319128084159954952) (lf 486445941139210276)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 16040714443) (lf 9150666052578913616040)) (node (node (lf 29139809902627) (lf 2031623) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 6510288969) (lf 132507192058031))) (node (node (node (lf 1302663) (lf 1007675) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 109963377180726) (lf 129205167038635) (lf 129205167038635)) (lf 5167947843) (lf 9371954918371161129118)) (node (node (lf 7896026205551489900678) (lf 3293455) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 16644866148) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769540) (lf 4353900032388126785574)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 132505178595529) (lf 1941613)) (node (node (lf 8412490009117514285188) (lf 13422362641) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 1117015867454570648) (lf 1974385))))) (node (node (node (node (node (lf 1204357) (lf 508967238280806448) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 14630920282) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 122610379350219)) (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 126456051843126) (lf 837765199746654370) (lf 837765199746654370)) (lf 6778626117) (lf 436900847076180048)) (node (node (lf 2066179465188917542920) (lf 3277079) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 3691405347) (lf 139653412798566) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 132506252353737) (lf 7315742765))) (node (node (node (lf 1220741) (lf 141303419314353) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 794717)) (node (node (lf 3025491222364862709779) (lf 141304358887615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 109964048269376) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 123709890896033)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 5436448837) (lf 57731139051561)) (node (node (lf 87045020344130017658339344) (lf 10201653272) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 50583441014804) (lf 1080994218402152652))) (node (node (node (lf 110512261243017) (lf 811091) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744825) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 141303956250817) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 6913024067)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 101167352037526) (lf 5436465223) (lf 136904835899593)) (node (node (lf 8265006124671490523280) (lf 14630838362) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362575917) (lf 122060287959190) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 17249018041) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 123710025162911)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 16644784218) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 1712209) (lf 4501501009324950700106)) (node (node (lf 55528894341157) (lf 10201735192) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 136904298930391) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 141303419363565) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372719) (lf 122060556427466)) (node (node (lf 401425) (lf 8188035132) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 436899747296051232)) (node (node (lf 3246879176145877762056) (lf 3277089) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 1482805) (lf 16644964464) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 8855446076609906933904) (lf 7584194637))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 109961363914776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 761933)) (node (node (lf 84672462880915) (lf 140754603065534) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 141302345375905)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772698647) (lf 14027432139) (lf 136904835916005)) (node (node (lf 123705863954589) (lf 12080701492) (lf 123705863954589) (lf 123705863954589)) (lf 104466155389082) (lf 47834326425623) (lf 1080994217999302828))) (node (node (node (lf 237585) (lf 2040037) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 119858042454056) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171361) (lf 69825364451415)) (node (node (lf 810733705035423876) (lf 1157564758855909568) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 1876069)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 7449862223) (lf 136905372803241)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 1777753) (lf 110620845065368920025317422))) (node (node (node (lf 385041) (lf 141303956185305) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 118209782161559) (lf 3260685) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 128657893703776) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147913) (lf 1892455)) (node (node (lf 14832378013) (lf 12214902838) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 101553310987325458780586000) (lf 130307900137643)) (node (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 136903762043033) (lf 140203773452463)))) (node (node (node (node (lf 1597603) (lf 132507192074417) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 1026930679425286276) (lf 123710025179297)) (node (node (lf 101715094462601) (lf 3227943) (lf 101715094462601) (lf 101715094462601)) (lf 270246767524986916) (lf 120410416439491) (lf 62129454243941)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 4501284810151336230954) (lf 679955) (lf 110016382146554406048989228))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 125354526933016) (lf 31338833174565) (lf 31338833174565)) (lf 292768064666533936) (lf 123160135155916)) (node (node (lf 1946329107) (lf 140203706269886) (lf 1946329107) (lf 1946329107)) (node (lf 3154468903) (lf 16644571200) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 4353710855362368028694) (lf 14027432133) (lf 132506789404873)) (node (node (lf 106113677893785) (lf 12483354682) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 4353827965996922093590) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 8523800679) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 131955757547606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 3837319128084159971396) (lf 486445941139456036)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 16040730831) (lf 8855486620552901755048)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 53332287348809) (lf 132507192090799))) (node (node (node (lf 1302673) (lf 1040507) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 139650057355316) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 140202699579599)) (node (node (lf 118209782210711) (lf 3211535) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 126459138850916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 61029808365607)) (node (node (lf 8117414157133615939732) (lf 12885991488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 123709085573325) (lf 1071986469458493610)) (node (node (lf 125905692598437) (lf 12483436602) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148527) (lf 136903761928345) (lf 9372026984762365821102)))) (node (node (node (node (lf 172037) (lf 141303419347177) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 2031761) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 761947)) (node (node (lf 1812111379) (lf 572024230268092478) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 123709890961617)) (node (node (lf 119307280490633) (lf 3211569) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524872212) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 50583441129540) (lf 130307900350669))) (node (node (node (lf 40134926082057) (lf 974899) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174991453258285064) (lf 16644243480) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 1826911)) (node (node (lf 3556974613) (lf 141304358904033) (lf 3556974613) (lf 3556974613)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 7181475939)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 15906480325) (lf 128108608430249)) (node (node (lf 7084274890716363292816) (lf 13422878792) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4094124061) (lf 122610110881943) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 7986798647) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 100067638165556) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545776) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3227907) (lf 47832447049751) (lf 47832447049751)) (node (lf 91880723694654925561987088) (lf 125358956118106) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614661) (lf 15906709733)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 14966972615) (lf 1925227)) (node (node (lf 55528894275619) (lf 2031751) (lf 55528894275619) (lf 55528894275619)) (lf 864795044787683500) (lf 6510288921) (lf 140203907735759))) (node (node (node (lf 1433735) (lf 8523833451) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (lf 6778560579) (lf 9371954918370892693662)) (node (node (lf 7896026205551422750854) (lf 3326223) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 4353927054535982366758)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 8412526037914533249156) (lf 13422960712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 1117012018962432152) (lf 62129722695761))))) (node (node (node (node (node (lf 1335429) (lf 508967238012370992) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 15033171985) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 7315628093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 436900847076180000)) (node (node (lf 3246879176145877778452) (lf 3277083) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 131407143297191)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 8265082710607389065360) (lf 7584194661))) (node (node (node (lf 1351813) (lf 132506789224625) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 6510321693)) (node (node (lf 10134659219) (lf 141304358756543) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 117660629778496) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 7969822190145161576596) (lf 3211583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 6241787981) (lf 62129453998121)) (node (node (lf 87046200935750735069642768) (lf 11274616839) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637210) (lf 1761367) (lf 1080994218402152620))) (node (node (node (lf 6198790635083801870468) (lf 811059) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 141303956119745) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 16644636744) (lf 16040468655) (lf 16040468655)) (lf 8486466157489772093574) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 6376005711) (lf 136904835899561)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 118761685827734) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 16712016089) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 140202833862863)) (node (node (lf 118207768879251) (lf 3178765) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 139652607492186) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614601) (lf 15906676933)) (node (node (lf 14832345243) (lf 12080021509) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 62127843418185) (lf 4501501009324950700074)) (node (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 123709622509721) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 132507192107217) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372703) (lf 999920078253801626)) (node (node (lf 663569) (lf 67077457805372) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 105565599039546) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 123710025212121)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 712787) (lf 7584194605))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 761885)) (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (lf 4353710855362368127014) (lf 13758980293) (lf 128108608659657)) (node (node (lf 106113677910169) (lf 12214255623) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 4353854988144777773126) (lf 1957999))) (node (node (node (lf 368657) (lf 2039989) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 69825364451407)) (node (node (lf 1237015) (lf 1157564758855778496) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 57729259987013) (lf 59930430971973)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 14027448523) (lf 132506789159081)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 6510288983) (lf 132507192090855))) (node (node (node (lf 647185) (lf 141303956185273) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 128654940913716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 3293453) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 131956428636256) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013061) (lf 61029942616163)) (node (node (lf 12684861589) (lf 12482723845) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 101553901283135817486237712) (lf 131407411765419)) (node (node (lf 99517413499043) (lf 12214255633) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 136904298930377) (lf 9372026984762366017742)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 1810525)) (node (node (lf 1712273) (lf 572024230805094494) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 141302345490641)) (node (node (lf 88520954912905) (lf 3309863) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524986900) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 12819095703) (lf 2031621) (lf 12819095703) (lf 12819095703)) (lf 4501284810151336230938) (lf 6107619411) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 1007735) (lf 1368199) (lf 1368199)) (node (lf 2066251531580122365960) (lf 126454038577176) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 123160135155868)) (node (node (lf 3556941843) (lf 141304358969585) (lf 3556941843) (lf 3556941843)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 4353710854812276670486) (lf 14832771277) (lf 132506789404841)) (node (node (lf 123705863938201) (lf 12885426183) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504349) (lf 4353854988144777674774) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 8523800663) (lf 1286289) (lf 1286289)) (node (lf 101716168319113) (lf 131952670539816) (lf 101716168319113) (lf 101716168319113)) (lf 106115288670369) (lf 105784551419033653416149022)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 16644751446) (lf 1450033) (lf 1450033)) (lf 3837319124235667931144) (lf 468429893160960036)) (node (node (lf 4093878299) (lf 1106053) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 93469629776035) (lf 16107044871) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 53332287348761) (lf 140203907735783))) (node (node (node (lf 1433745) (lf 1007723) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (lf 4899512387) (lf 140202699579551)) (node (node (lf 6715326495144419672198) (lf 3244303) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 128658162139236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668971721) (lf 4353927054535982596166)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 132505178595533) (lf 129758144315562)) (node (node (lf 125906229469349) (lf 12885426193) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148511) (lf 1117015867454570696) (lf 9372026984762097385646)))) (node (node (node (node (lf 303109) (lf 132507057856721) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 6241869901)) (node (node (lf 1812127763) (lf 572022031244836926) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 141302345474265)) (node (node (lf 119309428007061) (lf 3309873) (lf 119309428007061) (lf 119309428007061)) (lf 12685090997) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 50583441129492) (lf 130307900350637))) (node (node (node (lf 79790579942186610048679940) (lf 1007715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750325256) (lf 139648178307096) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 3557007381) (lf 141304358904001) (lf 3557007381) (lf 3557007381)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 127008023109831) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3260777) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 15906611405) (lf 136905372803301)) (node (node (lf 8264866511433774596240) (lf 14362001415) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977645) (lf 119311441649815) (lf 69826438324327))) (node (node (node (lf 1417349) (lf 7986667575) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 126458467762266) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 16040714439) (lf 61030211084387)) (node (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (lf 864795044787683484) (lf 5973286937) (lf 140203907735727))) (node (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 5167980613) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 4353927053985891008550)) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 123709085556937) (lf 7584194667)) (node (node (lf 8412526040113556504708) (lf 14362001425) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 1117015867454455960) (lf 508967238281003088))))) (node (node (node (node (node (lf 1597573) (lf 508966138500743216) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 15033573472) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 121510733373595)) (node (node (lf 139273) (lf 8188166236) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 131953610063926) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 112713432342723) (lf 436900847076114464)) (node (node (lf 3246879172297385738248) (lf 3178785) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3959840803) (lf 16644915306) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 8855378520966094717072) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 141303419117745) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 6510321741)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 119859653066816) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930791) (lf 7315529805) (lf 13282160193960214593576)) (node (node (lf 87046201075363972919820304) (lf 11275395112) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855787295844155546) (lf 52232775720983) (lf 1080994218401956012))) (node (node (node (lf 7379382255801213173892) (lf 679987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 109962437656616) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 69825498701855)) (node (node (lf 702645114753925252) (lf 141303419248833) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 7181459523)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 7449747535) (lf 128108474212521)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 4094074925) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 16712016057) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 123157382692916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 140202833862815)) (node (node (lf 100615985504407) (lf 3195149) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 125359358771296) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 62128917192781) (lf 131407546245323)) (node (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 136903762043081) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 141303419363561) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117047) (lf 122060556427418)) (node (node (lf 1187977) (lf 67077457805372) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 918844288368394372) (lf 123710025212113)) (node (node (lf 119307280507029) (lf 3227941) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286629) (lf 17047683198) (lf 33538930286629) (lf 33538930286629)) (lf 129206375243971) (lf 130857387475110)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 9150449853405299277976) (lf 745555) (lf 7315693645))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 123709890977997)) (node (node (lf 29138736029715) (lf 1153061708313116862) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 32437539397651) (lf 3342663) (lf 32437539397651) (lf 32437539397651)) (lf 4353710855362368126998) (lf 14832738507) (lf 128108608659625)) (node (node (lf 123705863954585) (lf 12214919222) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 3468384250458863616022) (lf 62129856929895))) (node (node (node (lf 630801) (lf 1876149) (lf 630801) (lf 630801)) (node (lf 101716705222821) (lf 125355600674856) (lf 101716705222821) (lf 101716705222821)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 30238247673875) (lf 1157564758318907584) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 126458199326806) (lf 16040452263) (lf 16040452263)) (lf 48933703852103) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 14027448519) (lf 136904835670185)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 5973401673) (lf 140203907735787))) (node (node (node (lf 647215) (lf 141303956054201) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 131953475846196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3326221) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 16644833376) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 61029942616135)) (node (node (lf 14832345237) (lf 12483338298) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 101553901350691461298487312) (lf 130857723322570)) (node (node (lf 125905692565667) (lf 12215001142) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 123709622395033) (lf 9372026984762366017710)))) (node (node (node (node (lf 1089541) (lf 141303419363505) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 6510321755)) (node (node (lf 1204243) (lf 572024230805094462) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 1026932878649892996) (lf 123710025113761)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (lf 252230719546621972) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 14966579351) (lf 2031749) (lf 14966579351) (lf 14966579351)) (lf 4501275802401721630746) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 974947) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750325284) (lf 128653061865496) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292766964886405152) (lf 121510666272924)) (node (node (lf 29139004497941) (lf 141304358969569) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 117661166649416) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 10404368998033204142098) (lf 3211615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 15906513101) (lf 136904835915977)) (node (node (lf 123708011454621) (lf 12886007872) (lf 123708011454621) (lf 123708011454621)) (lf 4094124085) (lf 4353854987594686316566) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 8523800631) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 16644374568) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 123710025195735)) (node (node (lf 47832447000599) (lf 3195139) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159971336) (lf 486444291670442020)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 1351717) (lf 16107233392) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 48934106505241) (lf 132507192058063))) (node (node (node (lf 1695889) (lf 1007707) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 8265145767599913156766)) (node (node (lf 7895918115861830975622) (lf 3260687) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 131956697071716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035209) (lf 4353927054535982596134)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 123709085573321) (lf 130857655943338)) (node (node (lf 6641602578041397330052) (lf 12886089792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 1008925627905540248) (lf 9372022478413690945710)))) (node (node (node (node (lf 565253) (lf 132507057856689) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 6241869853)) (node (node (lf 3422740499) (lf 4686022498755334094910) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 16644522042) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 123709890961569)) (node (node (lf 101715631349897) (lf 3211577) (lf 101715631349897) (lf 101715631349897)) (lf 12685058213) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 53330676293661) (lf 1187975) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 48384015106068) (lf 132507057823949))) (node (node (node (lf 79791760533807327459983364) (lf 1007699) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750308872) (lf 98967321215016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389105) (lf 69825498701915)) (node (node (lf 83417800140907063963435012) (lf 141304358772929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 8265006124671624773776) (lf 14362402902) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977629) (lf 122609976533143) (lf 61030076833871))) (node (node (node (lf 1679493) (lf 17249018089) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3178761) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 128657491050586) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 15638241477)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 11511056563710617518104) (lf 16040845519) (lf 61030211084331)) (node (node (lf 55528357437477) (lf 17046757502) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 53332287234073) (lf 140203773485287))) (node (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 1843297)) (node (node (lf 18143619768341) (lf 3211543) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 132505178579145) (lf 7315742821)) (node (node (lf 8412526040113757855876) (lf 14362484822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672799) (lf 1794139) (lf 508967238281003056))))))
set_option maxRecDepth 524288 in
private def p2477940 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x251a64bc3e71135325641d8c93817607841ad831699231aec647c77f0da10f76236852d09290f6e1ee806107b53236439888a984316046104c8b86d2322610d8264990f1f6410f8708990b0da419f4c83915222b42098b7e987f12f461f4c818a7a1ea263fc539091d31f625d8c7d0e0e17243ec87d701e6021263ec01309761c1c38687d9044931ee57385e3159931e663c8abb0bc62ada63cc5e70bda2b2a63bc539092931ae6358c77148e1c8455e4c778e4a1c7c5274c758fb220c2639cacd0e262b3a638c05700b202543d4883298df2b1c3918afa98d731ac57b4c6d86b600ec0854c6b95861c8c52a4c6998ce2afc3918a5098cf1c5438b8a4698cb170c27085c898c706240ca845e98c315642a6883098bf10443ee88b098bb1f6c2bc883098b7103c4564c598702315e0dc812898ab17bc35a4c5389661c1a628c65f0d59313e3998708989b21f45f74c4b90660b144144c4983d2311e1088262988b084c1a14c4390fe2262620c4b10b8d30fe3eb8706987b1eb444a4c3b84020cb261cc3f7181930de4c6877f130930d61f6889698670fb41964c318f9e2df25f7c85717dd30be1f68c0c982f128c37c4bef87da2262493c071080223dc4a2892697bf06740854bcb89461bd2080c1011329151e2a28546977f0dd45f1493b86ea2efa47dc93b11bb01c446e88fa973b0edc1ca49578ad21a22080c95702022f7a4bcc2fb176525a61f1889892af25e408080cd173a2f2c1a48957182e25a25cec97902022f2c5ce4bcd908e167a5e5c5e3179a26025cec979019a2e744b88bef179625a2616c46b098130964298c24973b25e408080cd185a2e744c04c2d803600640d0810a820317440804c2b82960eaa080c101132930a63cf8066984f0b2c1d14c258f8e22525f7c36d12ad25863d98894820325e4066810112d22fbc4b0898897df172c2e284b517dd25862e5895706e2258442589850e2e2ea2080c1011795308e1e08434982f0d3c60b4ba9803e00745d44c218f3e20ca60fc40f178930763d98c1b8d721bd260cc6b90df1305e4268964982b190444c4c1388060d02608c21b0e11303e20c83a4981b1904605c855113130263398c078fd222a2602c4b50e0d300e3e48896976b086c5da495792ae25442e185c506860d040cc855b18030b340424bff8cc222b22a3c54711292ff631d8894973b2e744be8bfb8cae170a5fcc6190d0d2f2e4268bcb12c92fde3d9889697eb12d42e34bf38f7a1bf25f8c30106592fbe2ee897497db18ec44c4beb9132152c44b4be98cd6183a5f3c44d07492f963dc889497c70bbc2304be18c9622625efc01f00362f6a5eec57b105d2f6e2c6859e97b30d9c1a04bd78762222a5eac6690a2e184a5e6c01f00362f325e9c7d511552f4625d85c8979f086c1a14b9d803e006c5ce4bcd8c46168a5e5c01d00360be418b4bc988122cca5e3c63b0b852f161b083409787160c35a4bc18cda17225dfc2ef08c52ef63d68708977714643094bb9803a006c18d4bb787060bbc1324bb586c60d0a5d9c01d00360c5a5d8c49909a92ebe33585c8975b18644454bab89421bd25d4c6b90da92e9e2bd86b29227252c4894ba5894e16b42a586f4974712642d64ba1909626125cfc4b50e19192642c85950c92129c2d64b9d8b1e167a5cdc36706852e6625a87370e192e5e17d83b706252e5617c834d062d2e4e24086d497231ae43694b8f91022e362c7884896ff15745bf4b8b8fd615740424b8985021dda5c3c2150e721c325c2c7cd0eed2e0e35d877f0ec52e063bf8b2c96ff0b440424b7d916a22a25bdc7af15d12de6298861096ef081c37b4b49969221d45754b7581b603645b74b738b3a2dc651880bb14cd2dbe104820b163f2c7c0004b5f82760e925a8c41d0cea22ca5a4cb4916a209fc1408279140e271c4c1887310ee2bc456c85190a2e144400a808500ce2d7c0a5841d02e20e925afcb4916a209fc1408a07138e260c439887715e22b6428c8b5f002a2db60a5860e96d7120438f86d096d307845264b6781ae0cba5a7c20706592d3606b85b096932d3c5a68b5104fe09e450389c7130621dc56c814902862d7c5a480670c162d8629e876e969b2d843098b4c96cb10741d24b638b9617045884b6196a209fc5a68a07138e2d3c5afc6710cde02125aec7cf11552d6e2408b578b9e166a59dc00103c62cea5a8c9c7140e21cc5788b5716921ddc5a8887715b2145c0428b5988360eaa5abc87315e22d4420e83aa96a3281c4e3898316a2058c5a6814916a62d245a74b538ee21ddc153853100cd2d465a8814b16992d464c189c7140e0e8c0c88b510ee21ddc2988b53002a2d340a1851700ce02141528b55859a07525a9ca07138e146428a8ad9010a21f420d8af096a3064450389c705a202143f28b4f90e62bc25a6c87715b12d2e3f3877096931f9c3f2808491e723cc473c05311b323644734b478f5e1bda5a2c8d300012d0e28c8774968302d459fc0bd167b000459dc05311a625344724b3985360e8a59bc517166b19bc3054b33879a0e92598c85707ee225a597c785165b0f044444b2b896a1702594c48115752c9e42c86f4964b12ac591c51308e12c861d0860e963f01c446b894f11e52c76479807096370c044244b1988da1dba58bc0eb0b892c5610d870c96272be4580871316152c4656a85cd15dd) (ReplayFast.packedGroup 6 0x385e2b487af0e321df43fe4e158b9a33f2709c40d01ce0d02708c85b1c1f1b044244e0d95360ec45574e0b8a6e1612704c6b91931381e36086f69c0b120455c4e038602380642d8b4e9bff12046fec03b09a937ee64c8abe9bf3163c6534c01806a30026fbc7dd083622aa6fac85b109137ce17287dd106137c62ec858f1a0537be21088ac9bdb02ec0854deb85f60be453a4de9884219d44564de793b602126f2c7150da1378e0ca85c89bc316544244ddf8d721aec57e4cc790ba331a6eec1e10da523c64a688f09bb70bec4244dd988da14726ebc4a30c7a34226eac7d5142d374e5a28a1a9b9f01c406e88f7128a240a6e6c2fb0625372606685b29b2b10641a34d0990b216b2682c2070df5336e17c8b66995b21d46564cab90e6336a60ec873110d2d166cd8b45141e21643468095011e015402c8615109618e45058d05143e32ac34e885f1182285c3898c1d0932128c6844cab909a27ac04a80910d6a172c2f88caa9a0b212c505858d012a024445b8d050d692d1602a8059168a18e2654c58d0b9a32a25a2cdc9012a023c4ad8059168a27ec2f685010a0612bc4258494968b366c3468b451b2a373450f88731b92169404a809300ae267c03b80590c2a13246e787cd142e35746e8c84b1415373e38384bf0a321dbc42587ab118220c26e6c8b71b5d37266cd86150e561cdc50589fb0b1a2d6a6dac5d31a292d165a2805500b236d46e488c10c7134f62ea8d3c9b6b1a3404a809100aa01646da4dcb876222326e4ca13142e371e3be88751b8b18544434dc38c821ec443d8855112937063d787629b7f0d3c1974dbd834210d26ddc87f166136e62b485d90902134a5cac1e11729366e6cd8a1b13fe015402c85e30c71366e3468a1b012a024402a80590c2a18e435a88b7118a287c4fb8873109a366a6dbc8731941351635c87171a8936d635a863899c300440548ce09b6721ec44b4db1802212ec07a85c89b5f1f7c4544dad8d7236ae3c28c989b530e0422c4da781520e926d2c5951a41335e16c8cd69a6f174c69b4da3812a024c3bc877f105a1f345094d5f9182357a6d0c2150e11367e3d688969b3b0f8c19f4d9b994227aa6ccc56909a5365e1f388969b2b016402a86369b270bec18a4d918e7e20ca6c7c6bb0da523d647a80709163103c4584d8d8b2a16c26c5c7bd112936261fb88989b0f165431e85b09b0b00440a58ce09b070f044484d8190ea326a6bfc875111535f60eb86d29af721dc4454d798f0a22426bbc877110d35d645c80930122103c6b9c36d08c135c643c8cb29adf21e45eb4d6d90f222326b5c8791ad30edc4474d6794261f3c4174d6583a60a126b1c779111d35860f0823a9abf285c6aec785110d356e3fa876e9ab325a42304d57880627ca6aac091011e03ac1b981289aa71ce44f34d518f5e353e36086f49a9b0be41894d4b840e08da6a4c7ad115510c621886849a8f07845c84d4583c21b526a1c731106133de43d8cf69a83025404784b50e6e179c2804d3f8bb634f60d086849a7702ec18b4d398bb234de2b486829a6b02ec699c5dd0902168a698c2f9109134be2408d2d8bba166a695c1e1062534a616c84329a4f2fbc4f74d2589021b62691c1e10db1348635c88489a3f03ac1b581289a3b02b42d0468d8d1a016402a86390cae18da346c07700e63474346867a9a3b016402a86390cb618da651c859194534562c68d02995311cc2cd469190b21634651468d8d1a286c4ff808f0d22024468a812913c6174430a884d195227aa68dcb4d13dd345634889ff0c2a02440478349109a27ac68b89e302460e1c1c280ad13ce34544fb4d1983c20c5a68bc84d1a1627aa68ac84b14160f040f0831a969b21745a64d1385b208f2688c84d13d5343e2e68ca88d23016402a8639143618543488d0d13d627fc6878d0b13c5343e4f58091011e01544ad8d0f01c60dcc064812a9a1f03344ff8091011e01cc4cf89ef01f6217417c800f014a02a40958349070e0e144f389f700ea015c198832f040e0f8c1f683e5141e287c4f988ab07561f7c1424d0d909a286a685c5d11951342628089fa9a0f0b643ff4d058b96025404888b70bda1acc4fd86151a0712042cd4d018f5a20b267fc77f0da533f62c6859a99f71eb437a4cf98126023c1b88c8899ef1ec444a4cf58d761dec3694cf38f5a22a2678c371068533be311888699db16342ce4ceb860233a62c6884899cf08843874ce584421c324abc1a112ad338e28e860a99c314743094cdf8a3a184266ec7bd0de9336e320889499b31634311859c99af15a44034cd58f7a1bda669c36108c5333643a8ccc99a311fc3684ccf87ca0cba666c77f1111332e10386f8999316442c98b3c998f220c58d48d7929e235a479c8f300e1331624c85b29987035c1984cc18ad21ff265fc2f9065d32f605b831497b702ec5ed4cbb8e761c1a472c8e500a532e60f08b92968b2d1465bc84b143532d61d6888a99670edc4454cb1881e32be10d8c84995b1dfc4434cab93c632a62c68ca7817616725a2ca1314161dfc5a28a070c46329643a8886968b2d144308a1a96d70f8c1d14b459426024c50d8865109617b46388b6b1415235646a8b449947128c2d64ca18782222a64fc0bb062932763bf8c9899371df44434b6b8efe1aec50b8b6b13f5326624086d0928f01c43e588f91272)) (q (ReplayFast.packedGroup 6 0xcc2776c76f13be1eaa775ca89133e074c19f49d383a2274a774c1e1172d3b9e54083731465272e4e58d7715253b5617d8e6d86ae34aa5f9c3e506a210ca5a7c51908e1277e3b7829b0eed276e42d89ce93af06841ae843693a70a5c0fb49cf86020f941a88b4e93972a5430c8a92938f17545a649c383be2e424dfc5cd19b126de2e786909367214c5f94015932600524d7c97b136d26ae4b989b2934f25ac4d749a3930626aa4cfc997134d26764cd89a292ff263c4cf495b92ee26724a8c96712a1253e4af894e929b262c4a6494b930e252a4a2c963128924fe4b7893e927b25fc49e408592b6021249cc95b127124a64ac8928806300840184917802e245a4ddc0251cd9255615f8ed480930084024404580420112023c021008d00fe043803e807b021c01e4041810e010201fc029007d00f6014803c808300a4020408592aa0212006c00d0109002e005808480130024042401593ae00524dbc9bf002926ce4db8014935f26bc00a49ab938e00524d3c9db0029268e4ef8014933f274c00a499d937600524a8c9ab0029253e4d18014929b273c00a494b939600524a2c9a7002924fe4d98014927b270c00a4939933e0052494c99d002901ee03d801480f301e400a4037806e005201ac035002900c60188014922f254400a407d80fa0052019c0330029014e494805280e324e403848eb928a23aa46dc94511b524464a2893c8003252c000490f9296243a480c94b120123f64a588fc91c7252c47148f9929e24fa47bc94f122d23be4a6891080e323e403848eb91ee01c2029c8ef00a523a6474805291b723ac029400191b60002772c85b0df53b8e35d8b8e9c77216471d4e098e2a382263ec00d18f92e9642c8ba496eb00ac5ba4b6f805a2dba70ec0371c3936b638c8dac9b6300346d84c83806e320a770c8751701234e00e88d29d1f215c7474e2590ae389276fc85d1c4132ae42a8caa992f21fc64b4c71812631c261cc87f18712fce3608bf29ce70e1c7394e358e2638d270dc0371c35398e1c38e629dbb0dac7094d478e2e351a76dc8bd18bd2e2e01b8b8a81bf00ac06f42dd81160b720d1c0890345069e04481a6834b02240d242db81160b6a0f2c01d03c9037601580dc841f00b4107420d805a0832254c02f0951121600f84848ad702342b5403f803200fa01ec019007915be046856e8adb02342b640418032010205fc01b017d3b664398b2c970721d45c14e6d852e39b276ac0931da9382e04a8e0a9aab17ac6aa4c2d806e30b263fc02718fd33e639c8cf898ef009c63b458b812a162a263c037098d12fe01b84be898700dc26144c5806e1312260c0370981124e0138492809300c40244585812a16122c4c0950b11161e04a8586818f008c06340c980460322179c09305e50bc604982f085ef024c17b41bb812206ea0e0c091038101160188044838702440e140478062011a0dec09103792dfe01b8b7e81eb00cc07a40f7806603da07cc03301f108ae01a822a844b00d411240fb806603ea247c027091d032e01180ca85eb024c17a41ff804a07fa0dfc091037d08a601a8228845b00d41164227806a089a24ac027092912460138490892f009c24b41fd804a07f20fcc02503f107ee01281fa83ef00940fb4e478122391a737c0231cdd37662968dd887bb009c1ee4ed78bc61702469c6b90d861b1400081e511a625344864ed5852a0bd2769c1a106b210d2768c1710c723b3e03283e09d9b010c0944ecb8a2e182a764c57109f53b1e1f188969d8b12f43874ec38d661ab40dc85fa9d83128c32585951a113afe28b876e9d7b06cc2314ebb8abe15444184eb99056154c4194eb787c63aba75ac5170fc21dba759c0430a013ac628b85609d5f21cc44b4ead896a1722755c04302553aa60f982669d4f192c44a4ea582be1172751c48908e13a860c983a49d3f1e5c3cc80669d3b09e41d148f191e201c274dc66511593a6614d82849d2f128c6a74e958c523a4e1e4888a9d230af415d832c9d1f0ffc746c64711313a2e05b83c9062905760ae831491db014c49c88ec9d13192c743c5950b593a160b786ae9d0721d4740c77d11111a9e35388329cff20ac29b88309cfb06342304e6585f2217406b8e649cf712642e04e798f0a1ff273bc8731111235e46b8000923718646c048d985b6014c46c891a9ceb09fc1d14e738e9e39c62f988709cdf029c0b080c89cdb07440fe4e6b80860482734c1d30745399e17c8e65869e0cc2731c0430be604a2730c8771cbf18644434e5d8662075c100825e9cb70eb44444e598fbe22ca72bc7ad0e0d395610083309ca7216c10486c50ded39463a785e710e1393e14083a29c9b12b42e24e4b83ae0c4a724c66b1165391e0c3815f037938ee71d86f49c8b1e144444e438f0a1ffa720c8c51c7f1d3c4384e3d8a2a11c271dc8430b6538e64638583106138de10080cd068930a61d583a302c62d4a3d2c7a118511e8e3d180650f4938d635c88530f661bda719c21b067d38c63908d069c5f0c041fb839496632cc444b8e2d87ce29da715ce2b10ae217456b4e2b94f621545454e2994ea21745484e2796062154567442784420d1a212c42700fe1092712c3ff1c47194c44c4e2181ae175c2d94e1f87ce10ca70ec4bf0a9e15744164e1b882e2dfa12ac25704aa140a21ec44d087a0cfa70cc1990851) (ReplayFast.packedGroup 6 0x40d6066832ea067064c3085031834623ac485502f84461c3a816c21d067d057617d815ca0571cb4602415d876a0572810c4471f1d32f617d83b51979407e04680890d15404e2e58b111efb3e5451d49cb87f60fe458e42b7856e0e4478b89cb14e5270e3c889c29e0b0c047be49cba02629c45328a670c7e188c4f489a912ca0e446c4889914b60f8c1fd83f907ce297c42589cb11163c1414990210776288c47385db1fa62c72782c36d13d226a44b283911396222c782829320420eb41dd8a6f08ba116c47382e7035a2c742a09024a027299c538901f20262262814c8290ede409e29585849b7b0ec46de502593d60024006800b12a1404e533864114c619143238623110e1de444583bb077227a44d489652042239c58e88970f5a1f243e287bb14d629b453787312025408e1808bc6a03f0f9c52f83f714b60db41fc83fb07c6188c4f489a912ca222c44383ad07720eec22e819d203e176c81088e7163a191434250218f1e212c534501f87ce297c1fb8a5b0c4627ac5118feb14c619042e68684a0271dbc4148c3f180a404a15bc2b71ff62b640bec61b1ae104de30c8d70813b05f404e8136a03b1ae438b86d4a037002c4a240dd8016267a050c5b50b5a028406e50198f0a2e4280bc7bd1601405630a8d70a02714442c2501181d6049a6e6cdcd03ba076459e409b85f6077418a88db0136241409b42b7856e403e7fd8af0a00705e434242b787223c5c8018ffb056e226417d83b702ff05fc1ca42b7a01e225c17d83b7056e0e4a807caef138a260450283b717d623c46b888890c5618b44728791201b212c573500b97d623c46b8862b0c5a07744725009817a0c62803c5eb1f2940162c980b50b39400e1f183fb07ee0fe41f38ffd1ff6281c5268a7f1552400c1ad8a311fd629fc1db83911e2e212c5738d710c2a18ac3168a3115520db45038983140a26044e28889199a1e4457588e511e215041a0833f1dba038c33d860b0a3200cc10e800aa00729344258ee915cd40063288c249fff1e443c78b3c9fcf212c5194d559f8e35547ff884b159a3f9c5404fff909621c42f58acc9ffb2bbc7fdc6231ae13f4e3228fd288f323c423c8b1c9ff329b43d88a6e9fef081c52d4ff58e66301223cc8e508f2235a7f9caed0f622baa7f8c3e71da53fbe7d58f9b0b22164c46b4fed83a60a0a5e3c32f113203345e34feb870a17ac7f388709fd303342d84fe79dba03ac2e185c506820d0c33487030816002c1134fe5956a3b4e1d78ed29fc7163456b4fe1956a0f945454fdf81d63f6a7eec6411f7d3f6e2f484b50b893f6611084bd1f713f5e7df8ad49fab2bcc5cf8abc847f021c045823e88f3164423c859a9fa7151c3414fd18bb2340a6aac9ef13c635544ff4fcf833a1a127e6c7b315593f2e57b87b115e93f2655787b115613f1e1c2836d14490ece1008cd483bb0ecc0ee8dcc9f8b179c2814fc38b221b1c4244fc184ee1dc27dfc58d0b613ef617d83b51f7702f418a4fb9801a002401a4fb7807613627dacaf519ee2bda7d9c5571bb13ec63e687069f5f1ec46dd4fad9552276c53f4fab8c4a18844734fa986da3e3a7d3c7b31b753e9606681049f4702ec68c4fa18c2e163c7cd4f9f8b22164c46a4f9d8ad2177c3414f9b8bb6329a7ccca0d139a23ca7cbc55b1dba19e27cac0eb0b853e4e1028203163d3e461b58f8f81d60d024ebc2d913ad3e361b68aa89f17081c66a4f899516276c55a4f87960a15a45604f858ac61a0a7c1c58d0b593e062e685cf15753dfe16c835708653df61fb832e9ef7157425f4f798e561c1a7bbc54f0b093dd61fd83f911e53dce06683409ee304d459e48ff91ae23fc06e4689811a02243444f6f8d7621227b6cae7159a18f456d4a0394060034004800b12793dae44c8b0e9ed32bec42a8acc9ecf068c7b2c8db12153d8e241859a9ec3299431e8a629ebf0ebc76a4f5d90fe21f45494f5b90fe38b2792cf251eb62b643258aca9eb718fc3208ac89e4b2bc456b863d15c938b67168f249eb32bbc30c8ae29eaf19cc33a800c9eab15442ad85009ea729143908ab09ea30a0461444ed89da13cc4164f4f950a1dfc5404f4d95e23d2e30c8ae49e930b2c16781d49e8f087c3874f4585023a7c3b84f439d3e1dba7a0c0830aae1ddc4ef82829e7f1ccc3834f3d90f221d454d4f3b806e00cc2e240f9832e03e279cc55b098d3cde43b887515bd3356360885319a93cd6575861915bd3cce07a85c49e630f9c1fb8a769c5b22646c48e2c9e4f3c9c797cb090efe2bea796cd891e572a1c67b8a849e53064c0a64f2796123c8457d4c8f9bbe323a792ca8d17de29d2791c97f12963c8635d86d09e173c2c582877f15ed362642b8d8899972bec52c8b0315161ae442d8cca9e3f157c3fa8f1d80fe19ea78dc07d00f219ea78cc80f10361dba78bc87910e62a8278ac19701ed3c4e0cb80fa96f72dec5754f118e422be2787c08f00913c367868a4106a62882786c35d06a22892785c77d0f0a2bd2782cef91e0a1e14573861915b53c265408ee914b53c0e51780d714f9272e78089cb1e06221a783c0f106813c1677c8f0391120edc533861914c93c0643b887915253bfe17982a11dfb0a543b84efb927a18644d14ef990f235c477bc8871deb1e145344ef395de2b542ea8a3a9de3018c0a64eef806e00d438745ab8b56))) (q (q (ReplayFast.packedGroup 6 0x429e64185c0a14b0edc18a50a38ce61fa445950a1917e2ffa84fc18f01e942762a49091830a2c722cbc32f05720cc224dc597093616ca847c21b06e2098a057c3c106b20c6c18980b7015e211417e86d30daa1e3c3c884771679411e3a3804309fd2d1e3608b4680930574050904700920e441ed88c707ee0f8c4cb8a1b1512414451d85ef0bca06e41b58f0f08c20a7c17383df02e205b409080e701c635c430d8ae3211a15ec32c8ec2a11b002c0068032809305740508391208e0f6c463868d07ee0f8c8288a89009228ea83dc1b9025541ce3268c24a08f0f9c1fb83e302ba02848288ab3118e411a831c48f0dd1414e3e68708a08f2a248398a3a98a315ec628500b83c2120480e4f7d8bba31b2722c44918412ece046808709b227e25d0c64d112925e63258acc809306e41b58461053e0f7c0b8816d0d6e04ac2c1804892bb160435b494188d6123a476c2ed08bd0776176882e82bb026c1db887f14ae29544258e45149d026e17d80a102ba423c0ee88ed013617c42f1894112ba0d6c5d9494185f60edc848894106b626845168ba10ca6402a4a0c2fb076e42441db82fb209a268451686531ef9026e1db82fb208e026c403c08d0116425c0bfc7210f0a201a04dc3b710fe391404d8357069a42541ad863b10fe35c483390530c5618b4473817f0ca6194483d417f9fce25048318aa481373ba484b8d710c5a21fc4bc862b076e186c17d817f01360e520bfc87f02fd35563d9907691db077484783b705f623b42f885e3212235541ad89a112ba2e848464d5585f60edc8488bb31742355284dc0bb020d35561db82fb209a26848464ba18ca2413451648eda11e23b40ee49419fce23146aa884b15b523b61db887f11121e141fb9097212a2e841f1863b072235c484686150c36194447683e710962aaa476c8c50d6206c40db884b15022b6c566836d0c1e3c1c0a641dda11e27544c88a1511da17c451c835b03b923b650a899113aa18ec0ee835706b62ac451c88c50372405435841dd876e21fc6b888890c5618b40ee88ed1282426c7748792a13721fc17d8fc3062a426605a8dcca12341344f0508f90fe2264848887f076e22243c290971742425484750979096282284ac84b1391424643f889907c60fdc1f38a8715620db4462884b067e2bdc774835b147206e4230845d05820a7c179415d81424244585899513b228640ae909506b628ec2f28ad50ca619448055095a12a28644ec8995076e0bec8268f7d1476194c2f28ad4a12b28644ec8995076e0bec84686512129422e8268a3a82bb0574585834d15120d6c51d863b1f2a2b543298651143227644ca900b876e21fc6b8888920ce1e2c31688e720f505760ae900aa0a70edc43f9052a0172c2c50c89d9132a0edc43f82fb02fe3df643f907520150576585815d06b628ec43f8d7120ce0fdc5448a1913b2265431d908b0ca23e5456a415d961607741fb8a89143227644ca863b076e21fc17d8d71111205743c58f750ca22b548268f7ca12b413456a85e51475424643f8b0b113226544ec8a192121424e7228af8a12321fc847c8950f72423643f8d7120ce422e316862b1ee942261ac8c9ea10f15342c3508589be11ac248507b90fe41ea841c3f717ed23ee47d8654a10311bc2aa84be99eb078467a507f912a33dc3d98afca0fb198c32f8fb8a0f72c744e59068a0f31dec3fe4d61805200b46b089c8a0ef02340458804a0eb21fc1fc9068847f08fc0f08a08a0e706e41b5845c82ef05dc0d3506f88fa134a346d06f0122025434686b6a0e306e42f28d1e99bb1b0466e506f8122025435a506d805e00ac2d9500980a624d21dac2fb076a4022835c4830f0e348a831cf9514ed41061ab8ab2a07b02ec2cf42b78bc22caa050c2b7207a299c83180a11186297c7d4c6231add028681e8a7310fe27a44d4896514ce29bc05086470c8a41047d490698f76225a820c6450c8e21fc4f489a912ca0fe47d4c8f120ce11fc47286270f16221a23fc6290776222a050d03d14e621fc44c903d14e621fc44a903d14e60fdc52d83e3147e299c83182b7119e29bc82080a114c63ea451185df08fd02862e983f907f626a44f487b911ea24043d98a6b0f5a0fdc43f896520ce11fc05084991ef23be4313906888ff21fc83387b314d61ee43d685690e4a27a44d4896500763edc26b84991ef229a477c847f20d318a47ba5067877241963c68888a08321fc5309041113103fe7df80ff19d9410643f83e307ee296c1b6889513d6259c3d687b314d61cdc38487070442088c25784b3208200d211ec23d04760a3416e5063a07a29c2830c20717e1417e36282030ded4176236852d092140f615b839120ae296478b83b7161e417c1ab8ab511862c3482e8e4515f54086810903ca0bf296482e8ee915f541764258b0ea0b7128c26948e391c623a282cc58f0b35415e15b8ffd1ff6293482b88c315523d7c80650579ff63ff457683b710fe222482ac7852019414e6b882fb0c020e52828c3b7209f0bec826c35b193d412e25086faa093165c2d650478036007418c504587ce310a821c737180941067dc80ed068140fe49684a8a07b03ac2f58128a077179c5954cbd86b632f40ee88e6a0730f9c7bfc3af1efd40de2a78588a067155428e4f65a066182a2b3cb070d762be20d1c6850d0605dc0d185671ec9) (ReplayFast.packedGroup 6 0x6bc0748122a27325ac17c88db12e60d2c0018005000e456c4af90ef135e40d41e085e50046008489c519391b625cc0018005000e0f048ad895f21de26bc2f2896b05f20d2c011802110ae0fb419780cd227146461638770a31f17942e1518d9226083a8c5c27f0eed45e6168842a96b309fc5ac50ef91b625cc1e0917b000e0014001915b12be16942f89179070e25144b582f90696212c8775139a272048a8c4c61b1b6d461e1e08432a30b0a141d451838cca22ec454449f8ca2127c2d65181859602143f28284a2ff1ec46d9517d92d621742d282f911b625cc1a58007000a000c06680fb031e0cbc0ca83e5074a24fa8bdc007000a000c4cf513f804e00843a6913ea2f3008c0108003024e04ac0c480faa2ef22645f588faa2eb0f841d2517390ee32828b8c3c1193d456e46d8973078225ac17c834b193d447e003800500061d2439b91169fff178c2e14cc38c8243d246dd15b000a000c0038997109a254446d899b10e625ac661895f070a017c4bb8fff12c645bc00a8d5d0c46260c88dc5f1223d3ffe24082f912b2254c00b834d03c21c8c5c98d191a461afc35e80bd016a3ffa02fc385000e001400185f3223e44dc00a805f0ad6446a89bc8c30e9221c2661c96b000a000c0038997109a254446d899b22e2262c6618b951289330e1a7887305f2215c0108007000a000c01283830e72098c89b8201002a1e1444386231306231443885e3198625ea8b8c56b13262e544b1838322df1d2c89b4b9581762e528b6c2250e1145ae112870e8f871f0c478516590ae0ffc1978183113141961e3906481a7215c1ff80d3065d45563a086e8a29f0fdc18090e8a23f0e144e3507b800e001400185e30be217b44bd911f129d3dbe3158886938f008c010907a931f17c483d48db92d6001c0028003138e236c8a784090822104c04286730cde24f44bd859510ba00144b7887906023d044c7899710963dbc4c3514f8006001400389c722ca22aa801ccb50749236e4e388da9247110435846438c86400a46dc0050006001c8b288a88797236c49183ca938f25ac00380050006453c8aa89c7133d459e0a486130eda0eaa4e3c413000e001400188b9115a18ec3338675032e06344c1897b22ce271c4a751698e4233d28b3c02300420e14090515d817642928aad14f22aa104c8b3515ba2c2261a8aac007000a000c338867522b9453e4b59155059610443f587e7131e453c43a915b12d6001c00280031c2225328a7d167000e0014001858f0b1a453a8b3c007000a000c45691659172267a8aac96b00ba001404287db0abe15643f487e5050a45540038005000625344c7915b22c71b0443a8df4a2c3212c4cb515b800e0014001830122b6102449f515790ea21228aac98f000e0014001801522aa22fc8ab8d80a2ab016c0019154a2bf1024456515d927a16544bd5155915a4554204814ca2b7001c002800306020be449f896722b30f341d15157800e001400186150c163bea8aac007000a000c309858f1279454e16282f29d1b21fc1fd8e8c8a4b148c2928cfca2a317a42e1514f935e19ac49e4be58ca22f928a6c2e305a5421e0dc86b10d6617bc843514b8cb622b28a4c63d1a6d451e3f58084a28b085c2058344a28709fc3b84d9790fe365a8a0c7cd1fe9363e0f08d8ea26f00840129136a27f160c281513d8cce021289dd011135d44e60ce8434a26f0bbc13351358c2a222a899c7dd0fb60212701c3551c0544c6383870d0fb20892891c85b06592f1e42b8bc6a0d707844ac8953002e41ac8918b92a25f1af435f88d4a25b0174010802504c6099c16082f4a257081c42d86f6a253001c00280030e621d2c4a68d451289449e4398d5ca023008c0109010a22f445c00a512587820c52891c6bd0d7e2cf2890c3c11a55447e4bb911d890240f287cc73d21f2261a5f9c2d917e5446e39b898aa233217469051178ad62532872c4a30d82439288ac58d222717445a6511183c21c8485c50378256049c0c481be80bf009c010805f09fe40dc281510f8e121c3c886c737097d442e45c89aaa213068434551078812441645c88aca2071c54880c6b9164f128c59350ff8f5a32aa87ec1910c2543ee3c28014a1f3001c00280030e9634ac4a250f7890611ec59e50f58b9a43ce2c68b4ca1e3008c01081ad01ce0482877cd2b130d43b60c88422a1d70d4c874c85d16cd439e0c681bea1cb1ebc59350e38f220f0c44850e18f3a1e6c03350df80c601843d450dd90b216ca86ac85921a9436e3a48502a1b3128c76f50d7894a129c58f50d58946434e38e86f8a1a31e54414503d8b1a174481e50cf8b061402866c46b098d432e2c186b6a1930f0418950c782ca0ea2862c3a505320eaa861c1870d5d43061d283a905923a6285fc3c106ae078485c50bd8e423c8285dc32f0b2e0fac47850b98da642de4228312a16b06340dd50b388320e8a858c87916922a52857ca07001600244d150ad8c1e184c0b8852f00cd42ae35f82fd10912cee0ed8b3aa153214c71a88971b3b08046ce509d878e1e44444456b8d721c4c42987b30ad61bd283bc367067d24be017909c8ad721cc3d98853112a1524855802f112e42a40c287130d721e1483b87fd11e22374498892f0da215242338523095219042b5509d91ce4272855c7b30e261ae43c287fd09961b42854c2b91c69)) (q (ReplayFast.packedGroup 6 0x1c00280032322017c4cf5191800e0014001894f12ee008c00380050006265c426913712a217b42f3898312f644a63118d0a92ef001c002800312ee267a88dc2cf232141ae2ca91d492ef446c4bb8023004a00140018007109a25448ed894522c2261c2408711000e001400191291a32348c00a80bd016a1e248354d1983c234644228b92a23725dc0119161130e001c0028003132e21344a891ab118621c424091df1306446c2f1894f17b625ea8efd161130e008c2408003000a001c8ed8945004a188c2cd9161130e00140018007109a2544423858d1f4626bc042895ea357000c0028007004645844c3884d12a2476c4a2802511b6017400a91ab13163ba449f840318260cfc11182f300b622e4462899b1306477643991af8c46357202dc05b000621c42308189235d46ae0038005000625148b08987109a254446d86eb20223ba42b5893f1336100c45591ab067d476e8b08987000e001400191cd22de25346d6801488ef11dc35e86d492a7254c00b82ff05fa2352011c007000a000c011899ea3af08041314827904e099a8eac64b0b6143e62bd8828a0f7068408249938a8e15ba4b7c8df0079008e0118983000a000c003884d12a225cc012896f1336264c4609035a06a00524c9c02512e6008c4c1896f133645844c38007000a000c4c9895b0bda447c4384993804a25cc011898312de266c0028003000e21344a89161130e41ec8b08987090200140018007109a254443890352252264a81ac87322c22cbc4c3496f800a000c003884d12a20f048b08987116e3e944b782fb10f241ec43890f9165e00527d2c8db083222ac19f88ad059e40d2011d161130e19fc7d2895f010a008c2f9897b12ee470624090378c4638527d2d1c1133600140018007109a254446d8973004a02ec0d090371f4a0d028a3c623228d474e78a88aca06f236c1f184191da625ba011c05b0046008481b51c1800a000c003884d12a2473c4b95147a2e2211c7cd5105883222aa854c3f111e52f8643e8be0a02345844c388b90ad6266a042d01111b500961a49161130e236c00380050006265c4268951010a266c012894f06b60d644b189ab239a45bc4a680151c6a1ecc10090a9067e21fc201893e804b02144cd89970692236c0038005000644141f180250806446c4b7898310fe30344d790118bd64042012c0050006001c1a4884d12a2236c02d8023004225cc1ab896323ae0092882c0050006001c1a4884d12a2236c8b0898706820cfc06680eb040225ec7ee8983223625cc1ab8963239a25348e98e350e96264a042c0050006001c1a48997109a2544042897306ae0d644b1895f239a25348e09105228e1d3c4ad51c191b6016c01180210842009419e812123aa049a012c05d0042009412e82630e9647028a3c8db06820334075897b0b1a43c625190dc810b0d244cb88db081e22e41a080cd010a43c4075897b23a23efc42c898b228e22aa042c8db0692103c19f8341117200140018007109a254402d894f06b6258c10b9105049611840c480f7037a02143398ed70aba22ba899c8db21e2103c1a088b900ba21c408888ab08c244cc8a951d98c4633f28ebc33d0242049c0c591d58be206fa8e9c58d10a6009c0108007000a000c7ee85b313061264251895b0bda13fa882c007000600141a488db1c6625341a080cd220a25ec8d4885923a23efa8d4c8b52351441646d8349067e085c1a080050006001c426895101d603cc4a7808506b219cc88289aaa3a318ec4564fdd90aa3f728e7c6231b6d473646d8021004a423e39c908ea39716342d951c98c16471e2af876e82f71f9433788b282f305e40bd8898a38b1c142e451c38e1e0cf42e451c185860bd28dfc3b7111146f6459880f115946ee1b580eb182546e607585e517f546de42980a0a36b0b3411351b385b21c6c3ff51b18bba426a8d7c11101ee178c0de51ad8ef23b628d5c2cf044d46a645c912ca34f0dac0dc8458a34b08041a351a390f222228bec227068d45ee45e915b881e22aa156c2b9055944f60e681c706250ab61568432967b11d459e48db800e0014001899f11b621344b350ef8b1a436281ac665227935ee30d8d7a9877163c30d859c92d70be41a58c3a91b7236c18590ef0006001c0029035127e45ec8d1915b12be008c010896b024621a4090496b92d625ec18588db00ba016c1f0917ca347017402d81bf0316061c8ba51a188360e8a8cac3bd06260a361468432a06b43bc7fd898292d7456c4af8007000a000c8ca88db22b6257c877896b01d2016c01080232069460643e863f17dd40d609190e70b8525ae8ad91a111b625cc4b5918113360fb4877885700b606fc8ad895f05f20d2c0118021206a048a8d0c95f000e00140019194a303236c87791810006001c002866b127a260c4b9919f8c2e45ca8cec2f923370d2c667519984fe0eaa8c9c5490de9460646d90ef00b606fc8ad895f06160174003800500060f848c09193232b17ac4cf5193a2b6257c01180210246033446d897321de260c4b582f90696188c6508835065d44e63118ca0a1df017402d830b11b60f848c9899b0006001c00290ef135e19848ad895f232a46044b5913910b6265c4c588b71152451e3f49146a303236c4b9896b00ba001c002800307c60f9449f83a3230222ca8cbc661231d46562f280230042) (ReplayFast.packedGroup 6 0x357c04a8093012221544398d1b142e374c359863b112a1eb44188a1b1abe278c2e885ed0e7a1d2c39889fb1416279c6ff8a0e9a37286c3fc88731abe215491d868d13c602540498091168a17b4359863b12c2283c6e889f71a360de46ac4d1b90aa16342e88d1b00ee01d403990251126024c0488cf906da05746ab84609ba3278c42a887313f618ec4b08a0f00ee01cc03a884d204a0d6405d923d13de33e44f389531ba148f61a982f916cd48ee50d88c513ee22dc50f807300ea01dc68690251db2230450b87851ba1482e05d831a9b37035432985b09abf0254048807500e601dc4ff8d9b1436178c35786571406186c6e8920b116e287c4398d5ea47321e491bc3b1111148d62a2854b0ff92d9e1f68b66a4671464305523185061dda58ac72f1629241e48381a4a45f0784812428f851e10ca126c347049a0d02916c14b075148ae24089faa4531e1450b4933926615b2913c07500e601dc311861b140e196c50152258c46326a911c61b110d48863de8caaa43f1de4704521d9c1227ea90dc8531b2d48663c286d0a3c71c7c8f1521787da227290ac7792427188c60e521182961842907c6231b01359e04a80930ef21dfc6b3520d9a8e279a905c5e30d19482607c80aaa40f39a4112520589323ec2901c12b0252029407d52018a02433428151ff8f36122c3b7855d08e147f620191fd02c22cca8fec84f00c2100c1b08323067e0e8c1d281d302be07e41208458a3f70bbc41551f98ef61d8a2d5c85d108e16aa8dac343236a0d028fbc8531b6547d600880c6a3e70a043ba51f187a60f540334b558ece0a945aa8c28a3df106c3f388b2855f0abc83451ed910e222c3c583bb11c947ae1be837f008947a62fb804509f9479e168842d01021fca8f2c5d71945478e3bd8c98a3c314f40b88066a3bf057c0a651dba16e1b528eac73523a708643844cd18f1e33428e6c413106a22ac45686750ce2199c53d8a7d14fe216430c8a830fbe1f545428c9b150d4586257870ca27f19d489dc413115944b63f5911f882222aa88cc9ef0016002400689a6a1cb160c46386b6a15b1c248568706a1c312bc01b50ad895e088401b494380a6250c3c9509193c6002c0068009129d423617c9118a0fb0be41a5832ca0931ebc536446788ce4122001c003215940d6001907ca03b000c8464fef800643827ecc0031fb13ee60018fb89e8b000c7a24f5180063d4203dc00300f53c6e0018f1a9e87000c7a14079800601e2019c003006501f6001807c806b000c01a4f3b80063cea01bc003006d3bbe0018eee8f4b000c3d24c29800630a274fc0031d3d019e001806696a7000c5a943bd8176068417e83bd02163fbc4708040a02305c40b283a69baf16546eb4fa58e324392753c87d1d4d3906296851a9677058c0a649c7852e0a0a4c1c0031305266e0b3845e932f05ac0de49878a8a42424c1c7ad0f663bbc4a641cb8396083a4bdc65307e222724b9c6410d05259e241847b1675258e2c1873309f9257e1b484031c65236e001803500660be417d89a71b2a24fa17ec1db05fa0c5a1dfc40f010b0da41a240238176254a010c5ed226d005e0798340800f1d2c4384005881e4282001c01712ce001c0028003109a267a00bc0170b96001c002800300420d244cb808512be0efc011895b1306271c4b9835712c644fc3a7912c810b02142e8897a810b265c1a485cb000e00140018085129e0efc011835b06b2256c4c189631c8226aa010c007000a000c4cf80170b96236c00380050006008c4c1802112c647341b8894d077e256c89f874f002a44b480888708047236c00380050006176c2e6895f135e0dcc0424021a2c2261c00b85cb000e00140018021004621c41df895b223e266c7748fa5127d0efe2e588db000e001400185dd0b9e44ec4af4023800e001400188c5116e23044b99035133500868b0898703c2005c46d8007000a000c1b9836d129e25cc2ee85d10176256c4d78021129a1c5c1df901c802f236c00380050006008c00b895f06e6267a8d5c7e32285005e46d8023000e0014001801712ce0d9c4cf51a98fbe22aa8c8c18f01ed34663258cf692b3203435940278e4242fa012c7351821005e01188db000e0014001801713560db44cf4017817645844c38025077a009405d9191004e005c2cf49538e463462013d161130e07844238316802f009405d9161130e46440f0848308f6005c18b40218e6e009c01084b50bce13fa00bc959002e211c4a9859d0c5a23928c8c963000e001400188db00460dc44cf43bfa2c2261c1de8b9106360efc18b43bd877a078c18d516f8cda170a899c4c10b91445e06683469bff1c5c2518dfe92ef160c86d43bf877e25da4c5c69d0c1d25de8b0898712b2005c294847b12a6239202fc0f3068d016e1e480b70635008e0118007000a000c4bb805b1336017c4cf800511b6103c19f88b913161cdc11382cf1155262e45c88db081e0d04001913310e2179c8e9405f91b6008c02d899b081e0d044bb8003132e1d3c8d48e731ca2474a02dc023000e0014001805b133e45844c38007000a000c8e6916f222d01762b5801480b721cc8b0898712ee008c01288db00ba001c0028003128a017c00a87850ad6262c4cb884d223e2544774893f0806304c19f822305e6016c4628cef1305446e88d822680bf45844c389770046)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c7f64fab8aaa3eaa4e3c1d1138d3ee6054909e9cdb216468988351cda1f942af87db15fa22b457f88b7244a2ba27d1c47309f139b642c884d14d6212c5798d131ba720d46b3c8ab1aa722e445a8d531559344e426885910ba344c5418a6b0842107c20c8a991a9a359c6e98aff16fa19946eacffb15d1374e42c8d1310ba2a0c4268a6b081e2ab44258af3106a2cba6d3c473008635d627f854f0a05359e210841f1a9a2134535840f155a212c57988350fb6354e5978afe9a9b01540058009001a2532689c84d1096217441a8d131502296c6a687e90fd61f544519119150e47345978a769a9b213442e8d1314b6212c54083e30b4a35346a98413083a062c0cc819514ee38a445488b710c6218453f8ed3137e289405681249aa720ec67c8c0108221c2453b8739078239b45204d4d90ba212c54088351ace2a1c6a988a9116e35326a9c85d106a19946a6d1af14fd344e1f18421081e107c20c8d131aea353467c8d67109a212c6a98a6f14d229746d1c785247135d602a841f08421fa468a80091802219c80e83429aa7212c67c8d671aa6293c54b8f7f15ed359e5be87310ab61c1a6a9c84b106e354c6b387070ab612cc5be8a4718d636ac52a4d67906e1c44398873714aa36ac5234d53878220ec7364d4d909620dc5558d1b0fd23534383855b09662df46358aa31b562ac26a6c7e910962aac41c885f0e6e22a455186650902173c5548d418c46166a68dc0550016002400689aa98a7314c67c4d1580aa1fa45c58c010e19344e02a821b0e7230445c5870c9a2302a48c84d0d88320e941a3818f1b4e03da67cc055001200340058eee99eb295c10d8b00980301546004cb780163ee2505c3c106b2482a02ac055196e282a662c1d708e61ba2638c3f717e130be88b85b297e70f045f4c34b1a992ef6103907c943f0f046bd4a1b840e1b0486a4a178c7e281e30c868293ff106419f49fb81d60d941a149f790e630ba4f1c879110d1a3605d834f062916ae1d88bf2812b1914612407787da41f203ac5ab169901ce1008bbc80af1ecc6554055943627ec03b807500e63434812809500ae278c3468a0700aa188c1c28d8313ed27ee50d805713c61a3450385cb0bd617cc31189ff1a2a27ea04ac0951436487450f88b52451284e0e881f8941f21e48df49f385021dc24f7c21b01d60d0a4f5c213067d279e00780c8812b487450f87851ace285a049c7cf117a023e20488aa80af023c50b8057141e1ae490e8a1f143622d46b380930e221d2491586d08127487450f86cb012a024c41887cf18e1023e02b8a0f0e2640640eb87850126023c03a807300ee38244fd89eb1436213443489e7204a099c90649eb80ae283c38987850d7238244fd86d108e6406404a808f0a06286c4f3c07500e601dc3a7884d245e279a49cc74f0a05015e02b8a1a8123004c24a40579a22015c4fd8cc5143635044ff809113ce33e44f7925124a6035c02c4091a43a287c50d8d1b142e368c1ad81e10e4234ec42286d280b30be41984057998a1b2c6e9921d143e015c02c84c91aa6375450b8a1b012227dc4f589e70e721eac49c8a130d7636aa49cc07500ae01dc02c87df0ee21dbc384870708de08547f684bf1272146c0a58be893d70d7401d8d128123286c6ea8a171aa602446d189ea812341e44f3921d143e22e4049809100ea01cc03b91a908c2284c1bc8cf5204927ae50d907913ce487450f8d7513de494c45c8093012210244f988791f4627ac1bc8e5b08c541e63658093011e015c39c8383244e49241334dd5a43a287c68d8a1a9aa7487450f871f1436285c68dc8b51a35331690e8a1f040233144fd8d530e221c7c6ea87089aa7080483c87091aa61cc450d4d539aa6285a0e3c6bf038e1b4a6a9c68d140e33144fd8569040241e438784990e12177c26b803b1aa6286a83cd21d143e33144fd868d140e1eb43ea87df142e284c2b49078a487004c25f4fa385f63e8a662c201198a27bc50d921d143e313c50b8d7519f21cdc4fb89e70e120b6439087ad0fbe284c3bd87fe998b331406b9242a4a70d3c68689ea998b4944100868d140e176c50d8d410e6e27fc386858d1989494642e924393fe350450d4c4f8faa313a90eca1b0d1a281c90e8a0f1b46484a90ed21d10a6490c4fb807500e601dc2b58a17118649441a4837906da0e0c1c2902513de279c4f182f91f454946439809301223b1c230521da48627dc04a80930f5a1ecc50b88c3105e20c43bc87492439493e3988706a49b2154925c6411f05433686d90cd0a01492642681fca487490c50d52478d721bda922c1ff03a9451e1ac9146a4871a34503807500e601dc42691cf2049368e3c28a170e62368a7eec5cd1fb949060e781f8a47f215c35c871716ed48ee3d88e30a44f024c0478267039e09927d5c46f098123867d588e09c771df46834dd187820be418a4d43894638ea68bc00f02991a3668b8d430d19357e44c8b45830216c2346cb4513ee1a344628a1a9aaf0f14693c62d111511f6315847d0b352d1650d8d57143e345c04a8091168a17c4357863b109a349a6acc8731131349e439805506e6349a02ac091011e01540958129014a03226abcd57116e286a6abcd170d1a350e2f88a1a9a37025404987d51a85345e6af89e3012a024491d8d1b143e286c5a286b3244e345a68dd23b0d1a) (ReplayFast.packedGroup 6 0x4a0602a85c310be22e4425884d24ee49f4309860b031e02a40b286151da218e40a6853d250a4a0c28184b1095a4a0480e528380aa22e4425884d25062bcc5738af7157a385c57a876f23e647bc2ae800d12954a0e9418aff250f3824561528580aa3c2c91791f323de15740068f3aa5071e149418a6b1b062ab2941c7851b5a29846c18aa2a50300c420d927f84f60e8a93ed2790c26182c0b2927b8a6a18e293cc54d0a5616226ccc713094612046cc527787ba184c305816524eb14e431c5273842e0cfa83dc0bb06b241ea938c1bf0382059c0218126a4df015413f8c28a4db05b41f0526b8ab615442ab84f91dda14ec3b752698b1a4232933c3710756074c11352658d7233a2931c41f24b94986339925f8fca22a292ec7e71155496e1c2845ca4b31734348525785a21fc2929c673249312c42e05229869e43a2905c5cf0b59429e2638dd389fe14042998494992b22dc9058bfe98e73254689883b109621346398dd30ce6429c42d9229241622a43f287db0aba3c2c2e085eb0bce492478592531c122bdc92ace1715e9494e53c8a611456103c8b88aa2a493212c5738e0918f148a6339884b109a22e445a88a310c217042aa84b1245e48a47048a6915562a048b88f95146548be3bc876f1e1548a65518a7914c245c47ca8a2aa14f31cc6e98673106e212c57990a7116a218457f85c112ce12c455f50a7a14e2ab44268a6b18e6374c339883b115215748b885c10bd628d2853c05510962bcc6398dd30ce620dc45c90a71152179c3ed8abf12ce2bfa6e9cc73192a374c9148aad082610446a65229909632546398dd315e62134535883b106e0f0491488b5114a217c431886115fe170c8b887852222259c0ca8a3514a22afc6008d4d00860b0c1325229909a32546398dd314d620d4905913915d1482e02a85e30cc2170c45485c11f4706545bf4dd39b4e20ec426885b14b6374c88c82d1083629d47d18a7f0cc247fe45b88a89f4721347fd8a5a9ba7104c0ca867514ee170c2f591fe9b4f0154210841f1802002c00680091e764074434834298e7015464a8d13159e216c53d8421083e31cc005800d001226ba639cc951a262b3c42d8a7b081e2a944268a6310962b3441a8c730fb62cbc5694c7390763254689884d14c62b3c42d8a7b081e2a9420c8a911ba6212c566883711522df442f886115a6494c639896722e2486455b8da71459374e3328d679ff62b2a64ac8371096359c64a8d53159a3e8c2ad855f0aa222ac45a885f10c22b4c63989671ba53e8e6b38c951aa6212c5668837115a22cc45b88b510be21843d6855d0aa6482c5658ad323ee31cc6e9cab71f4648626a9c673115a22cc430855d0b81325602a884d1096354c6b38dd3116e22e445a885f10c6492491488b310c220dc9178341032e32dc10e821724aa32545318a6f14d23e3c2df871312ce011490c8a6108e613fa64ac84b24a63e3c92b8a45145232545555257906a2cb292ac77922363c2a929cacd15a642f4524522f90b648ba928c04304cd492642d833f245f2a0452d8a7f150e29dc915c6230f0a360a914cdd310c2218c42f88b51172216c41d8837109621343d688a11f1a489419f8a8114b62a1c88c8a770e261e144b38d07058a45c453c8a41144a489e0218264a44b0b3c65b521d81e6170a7c6cf8d0b8603cc0748a5b241b29dc8ffd17114493e3653d8a63154a0d0407391711459374e42d884b109a22ac4568dd3159a29ec53191ff059e32dc0cb8f8d068132de02a8cb6a4171dfc3c28ad10f9e2b4a8ffc84d1ba6298c42d8a7b10962b3419f8f8d86e20dcc5248c951459374e456885b1f1a22ac16787dd10b6212c4268dd315ee29bc543833f06e20dcc52a91f9992a28e27c6c0550cea3d5c0058009223200d401983469ba71fe45ff88ab10b620d4425884d0fce0b3c7858cef14fe2b9c533833f165e3e326a9cd67106a212c5678dd31aa62ffc4568ae90cea188c6a687e70fba39b678588869aa7212c579884d14d620d46a94dd390962bcc4268dd314d5359e41a884b109a21645358af31ace217442c8a83109a29ac736883b23f222b48ff8aff0fba35340cb834106e60db451a9171155947fe41d88591cda217454191f9115a1eb44258af30f0a47fc57486671a9a0b3c19f837106da29447188aaca3ff1e1441a8ceea3f3213453588b910c62ab419f834122e20b3c51a80e71a9942f63c28d4680930c2c024409b845e026a82bc77b21790576449815ca0330c2c82b4cdd90a6478a5b3c35316cd323e3ad8c8e99b70d3c66d47ef8e2640623f6c85319b918d63f680830fdd18ce31980630c69068e34481a2809308bc02451f78e3e3302888c3572221026e449809a92cf1c7c6d5401d803a259a86bc02f21ad429617d90a481ff174407f415d8616057282bc89320ad404e2ed9012a3c721ec6c54f93805a3e4a796c87f1e59475628391fe96cf21545b34dff8ba237fa818c2fb22b93e660449030931326247cc4f5b87223d6a598c87f1661473635d91f89b3721546cd4c3390ae30ca66dc85d19b545c61ac9170893f215424f447f90f211fa833c87920cd3d062af8f4093871c5c4e151bf8d76478a8c8c7bd23ed45163ec91d497c321545f0511790aa41aa4c3c08d130d41ce43e90729b1321fc6c44e2f90fe38ba84fc7df0e1d41e61b491449fdb)) (q (ReplayFast.packedGroup 6 0x4bbc979c84d192a443c53149bf909a26fc9798a72937f26fc42692f70e0e126497e8a612086298c8878a6725ff173492652fd909621348df8a68a5f71c7c90c52f79096213453486bb25ed4be6533861b221e299432b8a62a5e726fc425884d14d21aec97988ab25ea4bde38887371b56298297ac1990e121c1c2ad8c00a5e7212c4268a6925e322dc977ca6725db188c65649bf909a212c53486bb25da29cc45488b3116e22e442f886310c2299c52f870712ce26fc53052ed909a4bae4258a690f622e0c2828cad25d3213430a861b0c162992973c1cf229a07fa972c0550296050c0a485170a221464812806712a209f496b877105a23d24971c2a307454b86426884b14d232b43ad92e10c2a443c426861b14ca182c282884b170629a2970c84d221e22a45398a6d0b4a1ec43de8a6f14d61cc438392dd0c2a186c532860b0aaa11bc28e84bf0afe17b435652dd909a4b320c0c653113206042db52db8f7a306a965c84d221e22a45398873259622641f192d4a5af015428c85110286052c0338b5500f54b5602a884d24de29746c4904514b6297c1b6833f058e0b0422d846102d22d4a966c84b195a29a2905c87312d1443e42692cd221e29cc45b86650cce196c455902514ca106c208861b14ba35bc52f510f8c7621344258a69221e29ac2b58a6f24161d244db8a60a41718ec9668855109a443c535884b14d215ac53788c125ae482c96d88290ef24b5496e9024a5ab196496a52dd909a1de432e92d4a5b721344258a690ad629bc17382c314be4b6c414877925ba49bc96fd23914b94b7642688731b1629b296dc84d109629a42b58a6f05ca28fc16082bf0586219c40f833f0ee2296c53692d98f7a48fa905c58d10621d2490552d78b1a160c905ca610b9e328a887c855259a18ec426858d221e230439887090e0e12642ad92d70cba409416088310b06482c53052d7909a224c2d2884b14d2299433e861b0332064c96b8cad14d94b5e30d8c1d1af61de41d6882b0ee20e9414a8feca21f213442a92cd0b4a212c5348a6f0f0a4b4c536910f25ab2994904c61b1839443e439884d0cb21974812884b14d229bc3c28889075a4b543bb87710c12144428c83a90f56297403082a5054248e452f92d712a2443c462884d1802088c22f81b90196482296bc21f03a94b5642682c704fe0b2415f870914ba217c433923908b6297a969c63b19ed4b3631d884d0f5a4b349698a7310aa4b3a969c55f0cce1fac81252cd8abe18ec42692d314e6199c32d92cd204a299453787e70c364ac2969c84d14d62164968c7ad259f21cc44a52cd8abe199c3ee9024a597213442a8a731a2622aa962ca650c3633f2961c85d0b594b0628c84be98af0e1462b52b39096213453492bf14c2173c43988550f5a4acc96392c10ac62064962884b109a29a495f8a6109021f6481281b108c20e141c18a23147e1c8c7db52c180aa2154426884b14d24afc53084810b9e4b0c43285f110d2011c96581b125821aca965ca61258e1eb481292250fb20b141328a6b18d24b262518c1aa58f1eb43eb92c5a57a29aa961c4810b9e1ab4960c61519f94afe02a87490b0617b489b86ad070a0e0c02292b9a1b614042358c76a56721344258a6905a24afc8128191081a101c52d8a5d06024acc530858325714ace3d6884d0b1a212c53485cf09024acc53687cd1a4229aa959c84d109629a45c1859b0a0a186c95952bf8f5a1f5c2a98a6b2572298495ec4a325771c5460d52b98bda44dc22086b4a56f1d242f684f8a56b0b44426884b14d230c43ea87db1bbe29b48128875083a108452e8b1b14b54ace3098a64a563360453652af94ba0c0452d52ad8a5e1472955ce6114c94aa65958da6a54f173431e8682937f21342178709096612d41668cb714c606540c5841d084226fc056812525354a96426858d0b1e298c53285e70cd6369a951caa9253b2ac48d78aaaa5332a7454b8a43217a2a62945ca9703c2290a784cf0914814a0e0ca8422a503184c3058165029939761ee927909f211bc2634da7909621342e085c3253e217c94e927724fa4a042aa8fab08de140c72e88b3032a30046d3928f05920b0c94180e500863cec0ea81ff00ca0a9494c851ca50701542e0846f0aaa170c94f886310be212c4269283008a3ee4007825f0c1e07f42978ef580c218e26b6ca6f14be299c5348a5d07621e143118d6c9cbb015442585c10b864a7c94e927710be49f49408fab0a0600e4237855510c622e406684990b4a31cc42687ad11464a8c03f80f301d2063c3f880450c1e14443b686150c720eac03082f51cba4a2c77a8a6ea517212c6b88f8d953a1e1454b4e5da516397452f8a5b1446176c0d08353021139766f58f8d1cba283c5464e5d87820d2c72e8be8a5474a3c3f382cb0a3a018c032852f07c2183c1d192a18152053294fc055115a3e8c454529da512212c42688b9252d4a6e52f8a5b144629741a983e51b794a664598771032a0b249475297a51a4a5c3c28a69155645cc56d529794de4a56558917315c136e638f8db8a5271c543898ac2a52329bc5358dad14c14a3e02a800920394a36443887714ca360c553514794d62ba4556914714694126537904914d54a2e5748ae715da1ae438986f4a513188c30d8ad8a507015480e8f3b250603d2942c0e5019204aa941cda72059) (ReplayFast.packedGroup 6 0x29cc64a92a91def38245304daba08636ac77b5043a08621348438a630ff235b44258a6914d615ac5398c95115221846d35043909a421c53187f91ada26fc53690431dee185430d92e923be2994972860ea3bf35b442689bf14da1854311861b25d2299c53285170a2214648ef5087909a212c53487f91ada26fc53685a50b1a3bdc30a86230c364ba45338a650a2e144428c860f25ca4bec539856b10aa29ac98287370bda36ac383849925be297c46292f9210e288c2e885b2a5bf21344258a690f0a3bdc6b686150c3629944df8a6d25d2183c97292de9b57213497d8a731ada4ba430d8a65137e29b430a860f25ca297428b884b14d21eb496e9303204a36ac6dd8a5aa60b183c25f8587256a1c348ef9225030e1acc43086aea5f721343118a671ada22dc454930311593bde3fc8ef7109a26fc536884b10f221cc43b8a5d14e6299497d841d083640943f28b370a2e1dbc29e8eeca5f7213443b8a6510e629cc43c8a5d1ada26fc536884b14d222cc8b3817b25ba409277bc84d10963bda97cc8c510e20db41c28a5b01ae288a19ac3f706020cd2977c0e100f1477e3078587256a1c1c25f85e317f61abc0c780a923bd4ad6432885f0d59443e2c386ac9b5735b442689bf14da185430d92e914ca183c28c818f028e109c03c4d6d909a26fc536884b14d24bbc6b6855f25ba443c8128a671b5629bc3c28c1d256a29ca979c36d24d536ae4268d6d137e29b43d6863b0f9e1f345398a6b10e636aa96ec7e30fce1f4c5358a73255715ac537526b832e06641a04dab90a622526b6c84d137e29b44258a6924d61de43c2876f0ee24b7453785571b5640940cb92ab1ada296c1a0886706da0dc441592d5852a0bc26b6c84d1ada29cc31d92d525c3362452e52d5909a26fc536926b0ef21dbc2ab8dab204a064c96e8d6d14e621cc9779002a55721344df8a6d24d61de43b785571b5640940cb884b14d21e1453792dd1ada29cc439863b10c6230c1a08a5f17de296a6d5c84d109626fc536926b0ef21dc44dd8a690f0a29bc6b68dab058e0afc13f8a5d255602843a5882b10c6097a955c84d109629a4935878514de1de496e8d6d14e636ac31d89bf14da230496a528d80aa1a5c0db8e9f105d49ae4268d6d14e621cc9778886a3d3085c6424d6da5de21344df8a6d1ada22d445581992556298496e87790f2e49ac8f4928d204a37dc4f18a5ca51b2134977866f251903fe07f8684a3d301543a48199116a4bcc42689bf14da212c2048411204a156c2a88ebb1e8210fc177801310e212542f991e8a5bb066442689bf14da1dbc3b8855705924092955c84d1ada22d44558e5d14d6066431d89bf14da212c53489b714c619cc81282c9254b487c3b84e5d8e624bd26b6c84d25e6299c977863b14de35b469c8a609adb21349798a67109629a453787851cba06646b6866f255535b6426884b204a106c2088d6ca52f21a4132526ba5de21343358d7714c93976426884b25e64bbc45588b910be218496e92a51cba19ac94b4e5d9096213453589bf14da49ac533863b14c639742e6876f1dda14dc29d84f90932342296ec84d1156217c9798a671b5618ec821870714c61264966c58d0b9a16b26d5d2ef109a212c53488351b564b3453988ab116a357453752cd90724bbc426884b14d2214c42a8a6b14c6410c5308481259a29bc97c910f14ce17642cd52cd906e4bea6d5c837109a212c53492cd14e6214c42a8a6b14c64bd482187110e6229846d58a6ea59b20dc426884b14d231cc97a87310e6e29bc4b38a60a56b19c495552b384d21d924dfc84d137e4bbc96649bf909a26fc53792b3116a2df445687d50fb61f746399025256a06540c8858d0b1e298c53285c30b92184c963c5e71f554ace426884b14d229cc959931114cd4ace42689bf14de4c249594bc391822f0a959c84d109629a43bf86bb14c212049598de514d54ace4268a612626299c42689bf14de23044258a69260a4b74539931514c6215497092b3258e1eb452f9025262e299498c81491b2e297298cd3010c254c5e30d8caca62b21344df8a6f11821cc44258a69260a4b7461f85e3204a170c0c493070d614c4e426884b14d229cc988c77f24254c3e10a8262a61b03bc0a380aaa60b2134539884b14d21dfc982930ba426299a982d2dd109a29cc4df8a6f109629a498287ad0fb229ac429930b14c24aec24c84a31dae298a985c84d137e29bc984c8c125ba212c53485830bda1ab4983c61519594c1642689bf14de230496e8a73109629a43ad92f925c2298c2f185c109324c1453587bd257629842c186ad0e9220c441482e119014c1642689bf14de212c534877f0d7645147fa8a3f14c24bae24092fca21f213488792eb14c6197c81252fd8e461b4297cc84d10a6215c5358a5b0e624bde1118708a5bb4bbc96e52f187ee227a977c84d0c464be2975c84d221e198c53149bf8eb621343fc89bf25d6157c97786350fe64bdc03f82cf25fa1c3453084b514c6443c33d52efa5d6213497992f114cd4bae4df884d109629a497792eb116e22b4656930385a2213430a861b25d229942ac860f03224092975c84d25d629ca980c50517054bbe425884d25de29a2954c5e725514bc6426884b25da29a24dfc84b109a29a44df8a6b0ad629cc98092f111514c064df884d109629a4535856b14e6))) (q (q (ReplayFast.packedGroup 6 0x47ea486c779247123be477890c9bfb06e435a4dab897a470a6b6c7db11512e8e3a68832937f192c44f43f98e4637f20d5c84d1b5629bc1fc8731137e29b43e687091f6235b46188a73174606ac43088c114ce19045318c3f0976170c7fb87790ee20b1c0e99025204703bc03c4ff7909a36ac53789bf14da35b46188a730356230498541ab909a36ac53783f90e6226fc53687cd0e1235b46188a73204620a44188779058206ac8128ff7183906ae02a884d1b5629bc4df8a6d07f21f34398902310523a7c3bc8ba31ada30c453981ab14ca04f496f41ab8c9618fc5318a670bc606ac35a5023909a36ac53789bf14da35b46188a7320521de48118055109a26fc5368dab14de1e5c74f83f90e623ec42a78d6d08de146c866860f027a05048128c8712a143364268dab14de26fc53687791ada30c494d8a72a05301544268dab14de0fe439889bf14da3ec42a787cd0e1235b43b78771105611bc29582c703a60a547f6851b204a01e403392e50c1e000c0b783a5178706540554ba3909a36ac53783f90e6226fc53687cd1746298c61f8ff51786178c4309029109a36ac53789bf14da35b46188a731746298c5e185e3242a299a821c7790ac620a25e1c055178621345d18a631b5629bc4df8a6d07f21f343988fb1097635b46188a730b8603cc077819514b63cec7a892e097870fe44268dab14de1cc45d18a63187e26fc53687cd0e1235b46188a7318024094937822314ba362452d4ba3909a36ac53783f90e6226fc5368fb10f9a35b45d185cb0ba217342e78a2314ce298446092cb0966160c81281af0d692e8e42689bf14da35b46d58a6f186229cc42a858d07f21cc45d18fb087f321344df8a6d1ada36ac5378c3114e621cc4f489a914d62f0c53183f90c4619042e689b7181a32ac80087c912e6190c46e89350a4a15b27c2cf8510610fe602a8bc3109a36ac5378d6d137e29b44258a6914ce23041fc8a610e9217b42c188710d5a1ad40b58e9f105220cc96e87d1204a06bc77bd0cd19f7015412c804487f321345338a6b109629a477b9043204a05d4704884d1786298c2e7884b14d212043bc8cfb07f24b1267dc84d1786298c53584a3109629a438a89bf14da35b46d58a6f186229cc42986b919f50fe6425884d14d21e443c78a6b137e29b46b68dab14de30c453988731786298c429900113d225944d48cfd0c2a18b430788e525ca23c452e83f91805410e4268bc314c629ac4df8a6d1ada36ac5378c3114e6212c53487d1136e382432587791d7e29927fbcd6d109a26fc536861b25d2145c5324ef7909a29ac4df8a6d1ada36ac5378c3114e621cc5e18a63200223044f4884b14d226a415587d32596192c32988f1254a01544268a65137e29b46d58a6f0fa629ac4f48965109629a41398e090ef21e3c3c8876f11ca14440a98066978721344df8a6d1ada36ac5378c3114e629ac77b85e70b8617042588ff71786477c8124bc380aa179c4268dab14de1d246b685c1096212b47fb9043137e29b43e987710eee1e643cb851b17862974972800307512f0e42689bf14da179c6d58a6f0e9235b42e084b1095a3fdc82187d30eee1dc43cb851b186229cc4298bc325bf183c94dc61518392f0e02a884d1ada36ac53789bf14da30c42f387d30ee23a7c3bb85c1096212b43cb851b17861e642e1884b01523ee479d821d03aa07fc1b891372472297a5e1c84d2536183c737815f210e2f0c050529b8c6205ac0b780a1210f0e1c75550439ada21344df8a6d1b5629bc6188a7310a6212c4dd904325be409413f82c7057e2974843876b1056218c460929aa5bf35b42e1884d137e29b46d58a6f186229cc8efc18f183a185430d860f14c9421e42689bf14da35b46d58a6f1862408c53950439ada21344df8a6d1b5629bc6188a730eda408e9748c1c9fef35b42f385c1095a12c42e1884d137e29b46d58a6f186229cc4258a690ef23fdc3b787750f5a4b7481280f301de296c79d828123bd3fde3bc8d6d0bce170425684b1109a36ac5378749137e29b46188a7310a6212c82187711fee26ec811913710e223045339087204a09fc16382bf14ba4a6e12f80a0a10f21346b685c3137e29b407980ef1e760a0494d50439ada179c2e084b10b8621344df8a6d1b5629bc6188a73109629a43d692dd25bd408e6b685e70b8212b425885c3109a26fc53680e901ca409413e8f3a9fef015442689bf14da1de43b88d6d0bce170425684b10b8636ac5378749186229cc42988730692218c414882b0afe0afc14a851b00ce409409e80f3032a000c52d83a514ba0fdc8114ef780aa21345358dab14de35b44258a6914c21c5477b8779210e410c432886110d217ac0238ff71f56172497c92fb9052409e2a69026a5f321344258a69137e29b46b68dab14de30c453987ad25ba1f4496fc76d204a03cc0c7819514b60eac8efcdbb14b93fde42689bf14da35b46d58a6f186229cc429884b14d21ae43b787750f5a4b743e889bb204a1bd492384990402172413180f31fee28fa821c84d14c229ac4258a690e2a26fc5368d6d1b5629bc6188a7310a61ae48215087909a29ac4258a6914c21c544df8a6d1ada36ac5378c3114e6214c35c85e32087170424c8fab19f733ec3b74ef7909a29ac4258ef714d136ae6b6884d109629a43fc8785210e298c6d58a6b0ad6) (ReplayFast.packedGroup 6 0x12541ee84930a66137c39b8c0b288d51464298e269bbf377c57a86c115e5302e32c866923e6302aa26caf10b9a2b5a605c63b07c6513c605944d20fe512ea258ad6a89f21cc43a8b08a89b5124a1a543b8dbe50eaa1fd43f1615512e81b8af0a89321647135447a3e618d42b0544595aa1904577543ba84a0f74a1d54438c822b9aa1dd1f30c161964a1d54418c462b9a605cb0d2632302c569543b9e1650eca1fcaef287b188c6c08b06a8772c349098aeca86f50dca1cc5cd0ba228c2a1bcacb0bb628b2a1acacb15a6483c5685433a866217442d8acea86729ec42c8a82a84b1b7ca12543195aa50be2518d50a85b29bc9078a6ca8572cb4a14c8870c462aa2a13ca8910ba2b52a12c66f28470f7430554218a66123aa0fc14302da0ea202ec05d1295507629c8470a837019c2888f42a8331dc43cb8e9f23e24b2aa0bc195031e0eaaa0ac2cd0855504e0c780a901f50cd642b8334a823186c56e540f80c601941ef423b83c20d5c11d540d918e37f21f9c3f307ea2c72a05c1f506ea0c8aa04c2050f821bda9d1c00b27452576463895ca80f14cc29c86b6a80b0b8ca01c40b08c15006177873504c94ffe3e887d3251d4ff667e859b0b1e2b229fdc48709fa4fe62958470a7ef07a49874c558b0631529fac77d24454fce056812aa76708549d953f18e0e1c3c397822481df03bc2e453ef83e20c8a9f6c5c10b8612f4074928ea7d71e1473053e98e5e1c227b8c1311ee14f9e33088a8a6eb12d49ba53e587ba13f29f0c67527c14f8e41c8d02a7c319cc65b4ddd906e37729efc4210cce22ca14cc19307563a8414c8284a773088c1a393b90b7e3d1a9eec33d0e1d4f6e07585e50b8e2ffc454842116fd4f6641a8ca0a7af03ac9eac36b06894f4e41a8bad87822eb29e8c04704b94f3e20f842100194f1e1b793c6a79b0b8c12e53cb9da628d29a1c7e926854f2610d8b9ea78f10849e2c0e706894f0e28c876ea7831df450753bf8176429454653bd897600da9ddc0f31ead4ee602f834725f23d5c9d7803280bf108402f53b7897a386c20a841719f14ed6912870ca7671cbc38653b181e610341a35399897a10342059398a75f12ec38753ad88060e929d5c21b06d21cd49d5417782ee041a9d5cfa3195d4ea601d8106a74f0b0c41753a58ef638c29d1c009001a26729d0c55f03320b44005539f81e217229cec40d18020d84205939ba51e0d0a9ccc00b27154e5e3f187e1251d4e563eb87d9251d4e4e418882905420bc28e2c67501e647129c8c7d5117a22ba9c7c519262d4e361b18e32a71712ec25e8009006d4e260068009001626ba9c3c2231fb21722283c5070ac214cc238538584ca098c14e82f4a7071f94459538186c649ca9bfc06302ce4df62c386aea6f74a2444553798e12088c62953779ade2a429bac73b0e154dce1d88e80a6e3153c25f536f85e238729b6c223083e0cfa7abc7e90fd64a3a354cf570b9117d6787812702421aa42fa536b883222ca981c65d26054da6172882ca6cf163442a8848a6cb0b04179506f8706116c22e82e902d6019a3e1c7c50f851496292906ea6c70dac6095361882622aa9afcdf711561f6c94748239046206c154519587b20f5c03348ef8c1e182c0a1851100cd08c61e082ad08660c4c8ca8231041e23bc0f246f390e60fb442b86f3112d4d764ef8feca6b70dcc1b88044a16b1adc85a86aca54f185c9534f7b8e123dec386427d84fa002a9acc7eb11554d5e11082130ead4d5641086b0a6a70f441e78066a6a31cb4629534f87823a02148c403067d0a3e149828e851b0a44146534d84ea0e8a9a5c7d10fa600225aac5ff1e022eb202ac05516a9478602a91e0a3d701548f5400380aa000a81ac0552069407602a901c9fdf01547f74feb80aa3faa7ecc0551fb13d1602a8f449ea301547a84f4380aa3d0a005c0550015002602a8008801b01540064f5780aa3d5a3d2c0550f49386e02a8e1a985301546144e9f80aa3a7a63ec05518f9320e02a8c82971701545c5404580aa0112023c055008d2dfe02a8b7e80cf01540334b5380aa2d4a9a4c1ab14e2213c57c534780aa0e8c1d282790286019a9a2c7330fae4d0e259870aa683015465b8009001a002c01b870a99ff1aec67f533f854607f206ec055001a03726f3c0550cde19c46f3533d8efe382299dc8ab244a0d1a99ccb0d07da2ac207cc5bf01f14cde53f820715d14cd635886b50a6a161a8f8c05523e14cce15382a506454cc602a873709fa13e42f98044a65f188c44549598b8217242f480f49017202c4ac501b80aa003480d4fa380aa0d0c3868fa30e114cb64278b12a6571df491c53298ab2184c5d7860b264f059496f532588360e8c16588b29d4306647505323859e0892990c011001e125403281fca63f174c651531d90a6227298dc87310ee2b9298cc87316194c5e3ba876f05960a0a98ac05500160024006893ea6270b2414150d3840e434a003c3831186001a985c55508de146a984c6310c1d4c16009851505094c0e02a851100ce04be318813d0c1d02ce39c87088147239c46b80b3025e028a5cfc73b173d4be60788346a5d307ac7a452e580fe020c25f801101ed4b863f588b2a5bf063c95052dd8e521c22965c14307514b1613c8770a54b06ac538529b8cbe49228efc7bd14d943363a69226a05306443074ff7918e)) (q (ReplayFast.packedGroup 6 0x48645855521981614e424b8c772986137c1ee861507c63cf4a909523033254940068f6b0e9239b2a92c61529be1d247858f3d110d529652894a515e5537e16682d129bd548e60583dd18ee0044a73d4e70c25548679e801129ce18543098199114a229c337800d058620bc73654e782ca06440a64c0b8dbe302a5f6c87317d93bc6a2a8b0c9817302c77883dd0eea0e8430854998e921cdc3fa4c0b8dbe302a765cecb0011302e7788c0b2931531e57c8b0f298e2c02a4cc3dd2932547ca738f410c15539e1ee94e6aa3f0b443b74ef18dbe3bc2a8ec7bd1c7552be42d94aea9fb2db4a7e860aaa3700242ab9210846344f411853c1953e4f04583551996122b1c5868b031c2e2bc2a8bc5c90b8217ac7dc5503954229cca818a0eaa0b54145835515a7422c3aa89c7f319f1528654f8b0f2942295a7fccff914e5248e2218922aa2314b4236848ea7832c2c9e08a70aa1f4b7c306550d95da2ba45758a7f295e2932a85ca9f14e20bec1ca5509952205745315507958e173c56b5505958a2bbc5808e171615540e584877d161954065528aa3155a3e9455854ff8106108aa7ecdd908da01f2a7dd28b14b9477e8ef8a6aa9f32bec56b8ac725922c0aa7bc35b1dd153d6334800d29e7002479d54eb896e00daa6ec46b097d527605480f6a8eb2a7c5078a70a8e33e945664027804e2a32a1ac1fb05514a6679d8f1a9de351d477883dd2932302c1f184730e225374a759471284618eca1a949d001a19a494c516b8e7245aaa4ec63b08e61c44a4e8492a9df002400a5435a9ba53aca11863b289e0f74a4c83e308e61c44a77800d0cd21964a1a8f26a9e3176456554ef87ba124c39b874f29db18440a58867006646d2a38cc0b28ea53aca6e83dd293211cc38887490e961cc4249800d0c1619a4a3854eba9ba0f74a4c83e3289e508c7b594e980120372a6ec3dd293211cc3888b35001a00244bf894b0efe3c8aa57c207168d51d677883dd07c60b44166841b082a51d430554ad95120d2c559547589be11cc388947529ba1cdca575475a89e18ec38794bb299d4a6671594ac9de34a641ee949907c63cf4a749475298a3bc430586690cb23dac3a487370e9e51244269494a9d30f7459a94e78c223bc600680091de21252a1ac89910aa50d2a72cafb16122b1c8df8b0ca9c70bec9b34f6b8c7619a47b554e1a9c221fc43d8a9aa9c32a844418b089ed73daca6bd4e3161d4f2e5808853161d4a6603f83dd0c225314305863b07c611cc38894d725324f2c20594e1293b1cdca4e54e1859a0b44a705493814e524a9e5c3dd0c22182c94c807f298a13cc31d82cd05a2137c1f184730e22538439b874f1e4e4f2c32b94491e7a22629e5c42500fe020c1f1867b109a1714075949510a64f2aa71c85515a9538626f94df87c653763879462a53301fca62865b287e1cdc3a79298a9b72b34a6cd0e914654a6678581ab141e4a62a6bc07f298a0b0c16894c3105e1ccc3a494d6a9ab02a4a6a8fb8a9af0f8c4529462a9ab524c09554d3958e2c0c4db8ad6a9a30eb4a6654cf91325322a66cf0b1111532e41d885314a22bcc5358c931469532657d8ac716063cbc70454c78ad62c2aa62c493092e004477854c389de14cc24b54c18a6620ba26fc4df08d6124aa5fcaab078229a2a5ecafb14e629645818f2f1a8d52eea4f8a8b10b62c0aa5cc1ed055152de2dc84bea8ef0b6455553a190ae2a22605cc0b002651dc9d086e3296252d40058149033218346ec85110502123c3b8872d0e7e1fd2a5ac2cd296709ec0ea54b18836107400553a1a8ee302c00983e308e61c441ee849323e6137c30581992742002c20d84151e8e52be31d949da95a513ca4e54ada89e226479354ab95aa2a2488a8a3aa9530f8ca3154a795e6464457a54a595fe415c57e54778dbe51daa51c2d105921dc2a50c09b14e151de009849507ba018ca3b549da93a527e42988571505527641d883916062c247088a8aa8c3377ca30549b918e20baa31d463161d518636a944928c22beaa3bd477293306640c8860ca8ef003ca3b54978842107c005549581422a8454b8a990ad62a72a49c16102995246a2487110e8a02845478aa115222a64a338a9aa91f521c537548d958a2b542e98aeea917512456b8b03182e2b1aa44c2fb1739521e5358a6314da3e945304c0b8dbe302aa42cb0114ae2acc58382d90f5e1df43ff5483824e04a40b380c8a7972ba454c8aad279629aaa3cd47915a9520654e8ab114de2bb47698a38a8ff16345695337a66e2932a3ec58d152151ee27984df0b8151e642c8b009817302c04083dd001e004c24a806328ef0534308547587ba1842a39cb09191e2beaa38c84d28df3c9ca36d46928d7377ca32546995ea2b345798abd28cf128c3f654658daa323c53681e114a55126a24945115ad518e58391911601518644b9017a02e2c1a98ecaf50f7a2bca605cc0b00264c74a2fc7490e7a124a98ec6df1816004c1ee84930e664c72a2eccd516014c768f9860b0c7619bc1f18b0f16024c743de8b06a8b70bc4466882ea0ff513c96d8f2728a241fa96dcb0d15fe2c1457b8ad3284a514496d5459a8ae15aca21d4431599515e5748641159d515652c8afb1606514e85e8a72a8772c34569864115d9302ea1d884b1815511e2518ad0a84b2bfc2518ac2981750eca12801308e6) (q (ReplayFast.packedGroup 6 0x276c54054f185ee0aa226fc8130922452c23986df092a124c26f806300ca13cc3a4874f2ac253c445c884d115a22aca07867122a6116c22f8385037953c68a594f1109a586454a8e151521586643c960ca9e3452caf6884d0c462b9c5268a671ebe2aa28eccf81152a47645484f819f0253c455b4fad9f5a2932b0bc62315d9452e45b914a89231b7c2485615939e2a22b09caef161e303456a56119e2e222ab07cf17111654cc5508a5d1b6e2a32b06c88b2a662974b05cca115195826a9995d114b9581e54f96058c2a580e6b78ab2ac03039c9474e0d9116221c706877d153a35bc55855ff9b2e2acaafec6570c153f3643f90451f9a2252a45cb091606296454582070d82522aafdc82508c157e654783e7154557de54f8a5728c6012453855e5996e4a3c1a24f2d9e5a579454d547b8cae51eaafac1b725be183aaf9ca9d02ba29baaf8ca9b02ba29b2af7c0a900653f867f08aa0abdb188c54a55eb95320f9c55655e7832e579aaf4d445161d579e0c7860c9d030eb474055c5ab8a2252af2ccf71539578e54f8dbb1511472628b91c884e709ccaf0c2df0551577e13e81d4abbb00cc01a8084a38f145c8e34fcd9f9a2ac29e8c3690012085c83c82e301c64f42a9cc517288f19643054f878ee24894a9c87f489a72bf45608f87288e134aaedc60f0c2219bc6ec55d9959e2d3451a55d78d863732aeacacb14ce2f6c518439795aa174451d426f872e0e5415a826eab2b21e4aca55d39ace2a42adbc009028256daae8c3c115193a960b18ea4ab9f0e2c09055cd94f2328c54155c7843a0d1aaccc6c11635266e0b6899aaadf01840a0807b05051a263448a04aadb188c5655477953e295c5808ab313b62a22a11d477149d4c5e1808a88a18733e47a38eee814b029401944ef8c462ba2248d59918ee4c5c32e84910c1e13cc27790c2a62f55b4ab795992b8e508c32c931700ba0f74ae5c76f05961dd298bd3172add572654b8dbb1501571e63b865b166e1244305860f09e613bc28886af030e057cabf95b7ab6e019aaccd56f2b3249daae2d5c30f662a1c6c48a9cab872a646c48a8280bb00246a6800b00ba4e8aae0c2732b8201eaacccc77092a0f7403180652b31570610881d4ab7f079c0ea55bd80fe1fd2addc891111621e47c655b9953a35c453755b78fce56d61398770ab67051c03c55b18f0a283a98bceb518ee12541ee80650eea3d9413e9316a03b4074ad7c217067e0d1c1b7949caadf55b4ab755ad8cae1702ad5ca810ad62a1aad4c56b1561569ea568a70ab4b302c44a55a387ba182c32d943eab432a341f68a74ab3f06c48725595876e0e5aabcc27d0ee155b663b95792b2a55b43a6806300ca14b424895998c223ca40079316ab2b5654abc88132b361cccacc83dd1ec9565e09e81472b2e019aaccd5990f5a1f4c9a587d1244a4ffc9d1800b203635344a583472b3b48fc88c55918c165644308559ba0ba1d543e6876eab330f743b755979f8201e2acac8132af21f3c45583dd1e314abe6f592aeab270d0419f8033043a4a3aac8c1932925563e3ec82e7293556366c48a88a9f31eb444a94f8ab17088c1a3501d8012407465b8346ab132bbc2ed8a3aab0f13cc27786ac99232be46488b06a84731dca115585952e0f9c5554491a0ba124429c860aab072a7c55983e728c55606173882eaaff00240a6557d98ee1ab2abcd5792af71c442399528aaf31ccc249555f87ca2aaaa8fd52f111632b470648138dbe204aa30caff15862b4c543947f21b228e27a0c8971817302c3d987b115f9302e57f87bd1609204e7a0955f2a3e549c2368813181614e430a84970e921d3ca309574aaef19642b05575a89e39b2a30c01308361024a3082f70c2605941d0839d00ce0aa442681faaae7360c55748138dbe204aab8c2c905860aa28c2c4152309204e7a0955f1026547e236877529462c641d086130332547a409c8132adf11cc388952595f22c1c35d9524a9bf3c2c3688af8a8c3106c337800c9ed709e43ba4813981614e424b87331e82557c236846b298655bc27983e308e61c447b592770c2618c40a483a1073a019c5a1944f0b82204c0eb94609027208c15493a7102615840064f6b9e82557c236846b298655bc0cc8f6b29462c643e8800c9ed706641f1944f1ed6537c006556f88361074006866f0fb61582ab6c7410e9a1242a93c1992a4d55ae00594f4aad32c1cab3cd8116155596335956116fe22a2ab1c8751941558633585c0aabf302caaec6df18ed556ea5182792ab31dc43ba85170fe9555e0ca928eaaab0e3423155538f5e341a7a0c6df1e815546a848ad6aa9f180c3b7855f0fe9553654f8d7114e1552e9c48cdb2121539e008851929cd552652c8a73209a28f2aa3c0a1154155165788a731f3628f2aa1c63100cd550655b8acb15a22b3c70b8ad2aa7f1a6c2b052b19ae24ac4537553d8176168aa95c0812a5554ee6c08a9a88870b4445444418882110c35a553983aa01ea6fec8bf1bf9548e54483011c21548652b8b0b1c762acaa8fc55f00193d06a908c0b2a46180ca8f819918ee004c7a0800caa6f2be458086b92a4954d60ca8191015601e2a99c3b70762297aa98c6b9243154be54b952d9ade2aaa830ca9f14ae2c048308a88a74f0b449d3552b810610b2a94caf9191e2c1aa93c08103223764309552595f2) (ReplayFast.packedGroup 6 0x1b8c7da873928bd3ed637184730e223c9c37194c31e16231431d801108e61c4443281ab0d6e06e4a7c8f152b1638ac7da8f211a46294aad1c3a3057e116aac3cac114a629b40118a36a9f31b8c239871128bd1b8e371848b28e74d4cad18066a8df0b9c22f505d863e11b482e96750e921cf4008849700c63ca4308505dacea1cf43a4849700ca0c7c2368f652d0618440a194f9102651bca398669001a217c426905d2cfd51ce3a5867b0106217ca39546facea1cc43a4873d063e11b47d98f652d0653243a594c3289e18ec40984730e22230c426946f0cd200341738867105e1eb4912833f2b0d5a0e3379465001953e618f967529f211b432e87490e7a5316a628610ad03173c2e88a2aacfb2af42ee8a32a9f30c7c32e8659001a59d4460846d0c22050c82e88132296572c398873d0cae1d2431d87112cfa1a5c24b806529f22134b3fc3e1074553e6a27944911820b9ca7c882eacfb230439e94c310ca1adab3dc77f247159e6177836908b14d569aa86aeabef4f2cafb5677969a28c2aafd55f152d59d618f846d1f66324636f8473192159ce031849699231c446485671953e59be5598fa915dd59ae4db8ad4accf1dec3d891f6acc30a14b2fc2c705961c3ab2ec2c10551596638884730dbe5492b22c271074558861e795a2abc322648858cf72c81568e13895e0a9fb2a241f68ab2a9db2aac5f78a80a983078467f5473801a0bc48e4505d857e4172a2cc295074547262a8855f105d442e5578bef1509417613882cb2982019a7d9cf652392572c0064f2395da2b4c54390f51471232e171965e863f0c7ca2c860a892351a457d431f89223c8c4658fb31eca0eb4b2e831f1026442c82e866f0016519436f962110be591415184930e9e07faa32c8b51bed4176b2e88cb2c4218ec239871120ba1b7ca2fd44f28e6302c44a885315fa323c579534d950a2b4488a8a36a2173ecc908897f00fa21d49a6866b135e568c88594cca69b3ecca76945e9e47232cb2e8491063e204c79194fd269a5962791c4731f6648447b294650cde19ac791927f00153c8e388897f135e568c00a877d1e46442e4bf80150efa01ec388872b0e8a25343f889450f5e22ac683910aab471c4439e87490e6222d44a5895b2b462532a32cfb31eca18ec2398711289e5984a2f8e69074609ec005855b0abe19a432c870f2cce3c2c83f8ddf0e9e221ca329440accf5124a2787432ccb5694a8c545f9f664844239871112fe00543be8f2324222674388872b0e8a517ab30cfb31eca11cc388873d0e921d2c39894ed074609ec005866928dd53b6398874b24221c444bf899d28bf25344a294ed1f16269a465c8cb09225164b32505da8be5972465c4911026232cb35860a9197204c2488e4f2cba11cc82e914b0cd65984465505da0ba204c2488e4f2cba1b7cb3392112c4258a282ec8130922393cb2e873d09221d2482e921112961d2c4a28731129a11cc18f8d4512a159b68f986092c6959ae2969346acc759943049635075609e413f806702da267cb31951aacd358acb33c60907495996308839f0ee9598e0cb80aaacc319c40a58b592a35597e10882d2acbb1b7c18f885084af084c19f825703a9596e3ee88bd2b015176583945d161d5966305860f0a5a050c0335657950a0fb45575655960e3a0c585565382920eaaacdc7330e6a566ab28d4d10745593e2ad855f0e1d5936a59821f0015592e13a81d4ac932a1c8b48a40ac8f40f451a5645915a22ac3378f490fe1590e03d807d00f2544ab20d339150d58fe4638ec2ac7b2ab41f68a82ac7709d4033563585020eaaad1c8591156128c3d68c1aa94f2a0455583ed294d561ea5d8894aa532aac3bf8aae863f5574426831ea88f377c78586d11e162bcc57b8a4f1556554c57a48cb934640dc4d7431f8dbe124c2489459242254a4399831f133e47cca1f431f8dbe124ca948733092a0194248881328b24844b1996352b460c7c1e683a3119601ec14248cb879a0e8cb198e6903a2511ca59431f8e761ccc23988cb2b0e196418f894512fe252c82b8014863f002c10f827b29660c7c1d15635892251649089634ac73002ca598f49058220bab1bc00b043a52caa94c6df0922516438884732422267c8f99528ac6b47cc4cf563382921974306563195fe2bf42778d80a96752cc005562fa3e601f4b15562d9816513c44a562b8ede572c3fa54598dbe0f727d6cfad1529009e0138a5ca5b7579c07b4f1d81063c7283fcf2725b6516483f562980f601f403c805cac4715ac54b551dac4651ee111833ea8a70fdc87444dfa8a62962248c6df09be1244239871109261d243a787372c5651ecb149495106e214c57f921915e551eeb1584910dbe124c39b874f0e92125403183dd18ee137c40984730e225474a3d94492c5a58a4b13d6272c3958b61b6962caa3b58ac24886df09261cdc3a7874909e6125403183dd298631dc26f88131ab61c44a8e96232c5b0d0496f8610ac572134248562995f62c0ca988b0cac4f05745378a6b1f4e296aa8ed4bb1f125474b12c15d14d628fc52f89db14b554765218a9915422a74546951d1535356eae591c91ab53e265508b031f122962b11c86d06e642d2a87d50f0b85588639587370925587e5798a51155a3d7c535561d952e53ec54c87ef1539586e52a8ab11ebe29bab0cca4f1556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bd284dc81321362c4439f94a996022b1456a95e90d21426e409873f2136182c7d5944f279617242e085fd01d62c3c5808b0715662a243de8c34a137213c30a944f1e3f2acc648cca114e1204e409873f0e823c7c84d963f0b02183c0a18c9100cd426e78f88130e7e1d04a54884f2bfa3eac2e485c1019a172c52b8ac514e228ec1ad803b2135537e1a682f91a7552a62f281b926a951760ee80669e3f1cfca2e87111e3d517642788130c1e052439f95fd1f562db43a087110b9217042f2838f01ea1b84a2e8201067e0e8420a81d5251e144c019549d85460f82409c62f0c62019c3a0881329be324642794a905da231c9a9950108be469c0d890c50746527413a829719220d1aa6fc84f0c5e18c4033873f0e82537c2e08fab294a1b848a954df8c5e18c403382ed118e4d4cb18869f0bca100caaa48138e221cfc4098f1f95aa3c7c58084a31589204e4278711289e204c24c8f1ea94b184c0a5827504e200dc25b94c49e3f134c58748138c5e18c40338741063e17042e4869d0d3617944098195274e10ac94780f1067a1b84b258b230065204e1c78615218a052c3038fb9067e11c40198cb51cd1134e58087ed160d0c7e18f853909e63c7c40984f309a6529472c91bd2cb1531600681490c255296279831f0c2a1b7ca52959b161e2c2c8938af8a94b14e42398711092e1ccca925085a88653b278cc5c10bca36c2279c6df09a6204c78c84f3229649da279d085063e14e436f84971e32531424a801109e6530c1ee84d30c2a49dc3098631029a02040c3962b0d6a5384462951ea10b0c7c29c86df092e3c643a794c5092a530c1ee908509a6204c239871124ee184c3188ed70292019ca248f6b0c6a158400682710c6a3c2c6ef8f271816529437b820105a60b5436887ff15ed3c6636f831f0a721254008849709e6530c1ee84d308e61c4493b86130c623c64abd814d030e1ad445d95369e330c7c29c86df092a134c93b863107ba184c008849709e6530c239957b029a02040c386b529be3c64b1554df8e22377ca6f87111e4e231cac1557b863e14e436f83dd09a649dc31880671ed655eab39cab3078229c2648cc91044d59767988fe0ab9f3c3cae756318c621a7c34e88ed00cd57c65248acf15a229ec1038e06abb72c0442d8a88aac32ffc34e9560aabb1a8c22f5541961229b46db8aaeaa03231c176935308be116c0dc838ca9f3381c37d84a31581517e3bf8aaaa88f00dc01985c6a2a70bb49a982a89e3f1cac39b849689a7134c18f86030c7611cc38894f91e3e19ac33491530e861cdcb15945ea2a70c7c29c86df092d3ed69a983a69d2f216474b4f1f9e3e19c4337881309a6452ca7c831f0c0614e423987110c7201840b581710dbe125c24a874f0e6e00348a995cb288d3c7ea7c84d3063e18ec29c88130dbe540478e8495092e18e4009874f0e6e018478f954f050a40447da550988be21b422c55018dbe53e4269831f0c0618ec29c84730e2231dc37184972b961cdcb418f26a9f3134c18f8539298b1cf43a48496a0ef2a3c5238abf14f2273c551505d8cde19c49ac800c99230b1cb2e44d39922134c18f86031632471cae587ad20fe003433894d70c763ca69678b0e89a7557418fc31f08da134c3054b3b86e64b6a269d05d063e11b47d996750022204c239871109a641dcaed86711e522cec030815f0dbe53143a78737288e454e45c845f22a622aaa62d5db2ce63ca283bc4d320ba18ec18f846d1f6659d440984730e2241dc36f94c50e6e517aa62c07f298952466ef967ea0ef3cf431d86e3169241fc83b8fb50e9e1ce4a7c94e49f6b1c4483b8473109a3ed283fc6690cda003283bc0130e8a1cac11384892d0a41dca484fb59e163ed4aa380a12a1257c4af98dc315293ed641b86d11ed12d262af87f28dc7196432e800c89a73ed418f846d1eca41747d99675102611cc38886e320fe19bc335800d0dbe54043a7873903563e04a8e8b4910ea134aa8ecf0b2855540636f84730e2254743a994d190be4d62a67d501155d41fe3718fb5063e11b430881431eca417431d8fb32cea204c83f86df29a21d3c39c94cf06e249caa67d44f29ca3c2ca5d94cf2c8258f42b59688a9a3020c33d90e708d60044239871129a2547639b9446a9a3125c787806510ca219c42685c501920f8409583a301ea51ce163833ea0ff11b47b284730e22003433486df28e61d3c83f54738c7611b47b2800d0abe19a4308814321ce004c008968510ca219c4268341067e032496d822702561cdc78746e39f6a0c7c236861102863d9482e863b1f6659d440984730e225344337866b11720034a8e93590dc651cc3a78f812a821634b188d0909462af46478ac0a8e71b8c00981fb0ea6121ca3954d19f6a0c7c236861102863d9482e8fb32cea204cb4386e3289e217c43394d12b455a2e3118aeaad13510460e56878c7611cc388800d0abe19a4b43874f0e8a41fe39c907ead0f513c009968506da0cfc36f82270e6e125c03282852ca15a16235801308e61c448b596832a321d0c7935683a89e53e2a8ec3cd06f2568a7dac31f08da3d9432c800d1f66204cb3a914b0cae18440a1905d1f6a5472b3fc6d128d154762368f650cb200348a5944f0cae18440a1863b08e61c4436f94c310ca3c9ca7c951d1c565782a7cd4492b493ed631d84730e22) (ReplayFast.packedGroup 6 0x575c57795e90c46191432396b309523b1cb5acd6f153d3b1e43996af1d8e28644ec89950f5a1f2458e88e702a6019c31c8fc116da267aaebc63b138628644ca80dd153e5ad4316862b11ce0f9c31d8873143227645f588970f922c7432989cf15aa575c54456b5953e0ec4b0840dda3e25ad45b692330c16267c28b82812b060ea40a480dcad6b550c13c8b43245a0ea44cf860723e552e613b94b8ad671464b3f56638286598ab58d353268d5abe8f89346a037002480d45438a861bd2378c6f10b595ab66128f7511315aae23f8f74ad5324c42b6545ba8b620bc15f8772a8bb3a7ca2e56a78fa60b9c202928d08bd5a963cb831f2d2d5a863c883c31ced575e2c185e117f603cc9ff96a10f32206caeb56a386c212c4256939d1e0e564ab50c5c10b8612c425680f12af2511ab4fc8730c8a191c58e88e70c520f14445569d840a1f24923569b8b06231c27a879903b913d603381b709e95a6613c8066ad2f1e5c288862f0a7d42a6017802d0df1349e1e48d2694270a5c50945a99aae42a2254c4830f1e1b42234c5490b5211a42545695918e5a4e0dc8c54ad23061caffc15f0375578e2c185e10d59575eaa186aca7a3293c5bb8a80a6af03c4845c4ad006d1b869ce83408c07160403345258cba183a12bc257161d13ce316862b11c9095e42795e30e8e2c049e584f30a4a180c54f8b0b0f66575cb488a712bfe095c78b88971b2e22541f18ab30c7657a4b4987792d0a1b8419f824d26ae422caee851701da4f42b49c3b71ced57fe1b495fe84af575caf19691064a2c042928b0b0f66180c54f8f1709e64f2c44b8d97112a0f8c559863b1e0e5a4c77582572bb95a4e28c96852466184c0b28feead231494301884f2781578e2928603153e1b2c9e5815d2691575e580852516161ecc30195e2aab3038c01952a18d861bd2845d62b1ab6184c04086312541418688d9691043a5562273c5c909ce170a292cb0f109e149271bc355066124d60a0860e8a4b180c78b8e370f2a52a439f874127961c445628a9f0a4a0282291c8dd126a148a292ca71153e0bec1db8a5716024f2c024906121162b54292834906b6410451d88970f5a1dc4b48833f1dba528ca74452589460bec1db8a1913b2265418a8fbd0b9e163429280b52bae2122845d1b92115418652b8a89069a4182b48c1d3223515be1db82fb0725148e26a84d70a4615baafbc653113d38de42795f68dbb0f8c71b44f38dba13caafbc6030e8257dc5874c8d876e3232301c6db0c055a1e9a993acacc74d4cae7c6110ed60ea2a8dc87311322254b2087b32c794b6e1a3833f06d64b6aa7ec3cf167152ae46484629faf53f45874b218a3a48422fac73f0e82180cb3186e1109e17d420d8419083a08acb4480dd2d0e19bc59081d48beb0c7c8de866f0ce217d47eb800b296637dc13d8e69117a0eac984c14307c13f5e337866b098a19c4b488fd7117a37dca8d93089faf196c335948d28f219bc31d83e100c6050c0b6816907561844142851d058e0044a558347019a3f5aa55c63b1e26573ca55569187460e94142814b2c731824238807a8beb196c335866f098a19c431d8065218a16140a58e6f0c1211c44cf96132c6e58e41c58f130bea52aab47c62315755a26a8d8b6cad0f0374a80d5011669598e30186150dc2213cb319687117a4a94583956315655a1eaa18df72d1a5a1c7688409237a181433883ab00160a12b43d68d2d0e1074a589688ad1b19bc6b656899bee0a1491683a9133e18146b6800cad0f0e9430291bcacc7019477a865b117646f44548df7083a20443ed96391b0a4c26006899ea38f1f6c4574e81882e1054005481387560b4c0a4800a8c070c7c4098e812cc64c248e386032cd3528c0cc94e8acc747cc14096830a22145c3b881ef00ce1fd40a194a32c694c26b429309133d180e8e3962b0a32180c28896632cd14c260a5967516da184caad94a30a22145c033930900115a1628c84710ede1574b155683a3e60a040ea85170ee20b3c3fa4e819d022c3ab3fc4ad08e13a064098c0b289e4f2c7638e80a567183c30581430a1a019a740cb01160e1b044098b0b0efa302ca2792b31d020e8ab3ac14b16da43141d286132a8605c42978638ac9705248a9d0c522a513d6aa184f4ac270f3c734964aab371ab422986aea2a7000c1d244f58d6613d43584b25964a01f2409cb0f1026560ca54915329d221cc32e8aef1d420eb4997515390261cfc3a08873109e454a984c1952ce9454ea54958329d229c4984959b2952560ca7481490c261444307861522a6000c981934707c6584a8a9c27922a63284559559b8292274c3ba967f0a225a0c4775309a952560ca7481490c263eacacd8de326115a0e4e9967f00ce05c41d4567f85460ea2b3ac16f01555966a518e74aa8718bcaa156318bca5032acdd4a92b0644cc0a486131f5617042e480e90bf9560ea519524aaf74b8c0fb55559f561722984d525226605248b39309218a506aa92c7d324dd44ce006928f226552a628b87d10edd204e4098b0ea7ab100c9ea53d7880a51ba409c8130c76513c9e58b011b162c1a84dc7c911e10b76478891905b9204e39f881321362c44a54509b961e426c409873f0e821c445808a57160e3e2c5448403160e2c042698cd5093208042e093d70bf95406289807ca9c3144c0064ef580ca)) (q (ReplayFast.packedGroup 6 0x2bec58196c99a8e2962b63cac709023c9ab61c7972cc55aee13a81ed10455aae6a38b00a5974b2c0a196a585920e92b35c7791a8d58462c686b910923c845d28d9b19aa0c2423d8f92a51b0b9c3e9928cab1b0d84305855929364ccca49860ea15f0034857545da6a6101422f5445801e031a9e1c37503e209729a5d4452cd5487e6cb8aaa9ffb41145524ec790fe376a6c5c36913d63c1caee426d95220bec531412f952a0bec53340dda79604bc06e826c99a7362c560481d995a2bf226bc08d010e27f425184d681bb04bc12b80dd0e9a4f2c5808af910e6487c538889511321eb41f1881d153e41146c48ab315123ff41b482ef0e9a334c463846108b606dc0d881b900ce517402382a30af6097410b8cb6903b0f8c562881d15de176470486910ef22b54ac093c2903b0f8c562881d0d222b54ac086571d8e4f0a40ec3e30b9617742e78a3b15aa46e4ac086571fae4f0c40e940ca43f21cc3a68ac5243e2a7c9a58691113241146c48ad507c62acc544824d190a4e040798e09196e1de4a54534b8e9a2b142ee85d90b9e28ec5778ad52372563290fc8730e9a2b14082889511321eb41f196af0f2e487c9e186912b022b5290fc5d90b9e2bbc56a86571b393346668884308f9426eb6296aa9f830bbc1ba88c7232a116a669c5812d4904be12b80dd0e9a1c44562812f160e2be449ac481191d134e3bc8a0e84e7189c3c78c1c825f21cc12b8af9160203743a68ac527961c44269812f14e242744398a9f076e120435c96110c561b5450c8d27132a239417d86b913b2076c7cf8848825f134c54f80dd0e9a2b1412b8af9160228644ec89950c764f2c388893515de3b1c38893cb01ba095c4ca89d914322c0457c874d158a134c54f893515de18ec139938f025d24d635c84a91c121e4423f412f863e550c097427389a618ec06e874d00c209ccaf48ef50c1e182c96f955484e7037431d93cb03e20bac0308a9f10e65aec919827315664d2c4cf8fc10f5a365a269c25715f22c0450c89d9132a18ec9e58711126a29c46698aef09a63b1e40d881d0f325b0c74f44d389a63672669c6b90c8a191c2548873213a349c47288f10f92491c15c889689a7516c53880dd10e60bac26983cf1566334c6504cc98b46166c05e8cc899a7516c30a862316da2bbc4cf8fc12d82203c40881490d66062c862493581ba1d34562825715f22c0490f80dd0e9a2b1412b8af916021ae49e58711095238243c88cd2820b1e64082447f90e61914323847f2d56239484d889689a709e49169669133d04be2698067025e24d44cf4cd38c76516c6698aef0c8a191c76385112d6f5adc30956bb8c2a32d46b796bb15655b163c883b91ced5b0eaa186b302be183a097c12f2d8352a4b5fd6bf00154e3e009938ead7f1f4cabc56bd918e24eab5dc375118e24ecb5c83232d76031ab34c1e704ee0aa2139c1f105d601840328375118e4654b3496b904e60c8c76580c6a697183ca9c814700124d2cada56bb83621a8c9a5949aad730e040dc8462ad3714644ef5697a88e03942e15669918e06c449d56638a2247caaebc51102de019aae7c62313452f0eb3a8bc30011516e28c94a92b065312855c16f0645404e0a1861299a704146ce44d38b025a5a082c3d305d609e40f882a881bb4f2c08290ab04ae0374404881f10361de457c8b010eaa4f2c74f879728b6404c54f92391566295c58081b709a62a7c1ec8cd32b19516e52b8a9f0d7228644ec89950e22573c57786450c8e12a44e1945aab9f18ec54f969b28c748e455950aba796041406e87991d3e1e5c3bc90132796095c5808af914ae050c38895431b3a195ca31966314e207844e19673208242aaa31d1f12b9d404e9098aee9b3b550c47740dda7960374082c10504db2c048f18b06820b095c57c8b070efe295c58087550e220414559826d09a7351c538426d96022c1c7c58a8906c233546ce9190820b2c1c58087bd2796365c54f8b0104ae2be458387bd247e2a244e1863b0d7228644ca93cb0e220e441368ad52bae139c57780cd01d612a480984d32812464451d892f03420d7405c810484db2c0457c8b070f7a270c43986b9143227649e586510ca6518c1f78b1d11ee59a482f826cacd31dfc3b255d78bc2170424c84d2a7873d449e1899eab03052cb3a8bd5075619b413f800881bb037412b8850a1571ae450c89d9132a2b542c684a910e61ae48ed90ab10920c6c23d82ff167d3ac68f98e4f0a224d4a2d4c3ef0b5113d63e384a70de9037612b831f15f22c0435c8a570eaa4f2c38880dd09ea3ac454f958110e630944e186b915de12a44398a1913b22654b558898ab032c0412b8af914ae4f2c3aa86b901ba13d457789c3063e3ac454f8711095228644ec89950c8a191ca2dd69d163a11fc4734eb1879a3ac490596af16660e8c28896b7029209fca54800c9d6318ecaf496b31d62516cb578b330a225adaa2dc405080e53a2758c7d10af212c475844f58b06231c27a865d0cb253a43e9958089eb160cb529195118e1c4427a969b05da1eb43e887d329d206c46698b771511037652b8ab32bae03748228a9e81bb21cc06e920b2d5e0194288857f187a2334a2d40dd8b065a94b5780dd0cb259a2aebc31f0c76575c288857f0a7e5a9430a95e92d66184cb5a96b7a3e6052c4cf55d78c76270c18f86b90e22) (ReplayFast.packedGroup 6 0x2b0456395b72a860bb40ee82a708c606e4515884d14c257c630a8d0aab6f1dfc54789f912ea1ab42e585f12c2228aaac6c5f52a5615ec040873d0e961d24388858d29e2548c2e784811a06185435981b7088a019cac6946aa3bf477c539552395821ef456354f1a63a2bea8dec62f0a12182a4d1d5b70bea22d445487dd115a5a34b7e874b0e7a1d2438895f129e246f42109497279e4c540048fa9134553c63d695232a76377ca7855f1882654ec0058009001a256c4a5933d12fd56de2fa88b511521f743d6968d2dfa22b439e87490e225214adb8421292e4f3c6a6938900122164b7f55b78e7a1eb46ef874b0e921c44a9194f12a7555a61808a81259229e2a9dcddf23df47bc57e5523a8661eb4af854f1a8662f2c83b5485ae46104ca198d4d2712002c004800d12b64af44a554638fca5ceaa18c29d0546117a051c3010d721634368848308f61bd437b8e53094e082c5ba80a31639495e4549257115947be5798c9d157d46f662d9615237a5a342108d1a9d8716043178ec29b8316048ca4757ae4a5ba23a8c34d14e117d606e87110bea1d448f78b0b160e1d5c3a38ac528622c2c583877d2a0a37044548bff24af4ca492b4dc1953e22fca3147578bea2c2c8f78b070efa2a7c4418b0101ba1c443ab948509ce3704993c60b264e184aa42cb0b15aa2c1c3be8b01153e220ca42858d29e25cf271bc0d71c6d53c6b919522a91b07cc1545431960251e4a18530185f65cd28f7c75101ba47bca468b3726021f9ca74884f2e3e2bbc311954ca91b18543a8884f2a994c063a891ef01ba54ec980948d29d14c0606e8411116547be3a885f501ba4c043f287e729d2581c919860f0c16051c09e85110ece1db44cf806703de213c1ed91ef29e14c065598a9f01ba581c9198b370c1e182c28892390ef256da3a8cb010bea4c04b9b80dd2ad21f943f394e915f217d43a88a9f161621e43c297392466183c3058147027a14443b3899f00ce0ba472d9668ae6f2acc57c85f5153e368c58555698bea5cdc580930195f22c2c58387af2ad21854980860a9b8314146e0573f81b20cbaadbd5972b6e53a2b9eccef15dd5cde57c85f516161e1454f80dd11665cdc59b860f032248e4a74841115655cdeb9b8af8ae77104420994e8ae732be42fa973796161e1454f88791b895cd6a3c973399d22b52b98ca5f1a7628a2b97c5590a3953fe04094feae5b107c459572b81020044289814d0c2547be09e814700ce47bc03c572994fe296c7cd8a24ae4f15742ac847100f95c96040807f0fe15c8e45f8c5aae43179407a571f917e44eab8ed7172e37550c3054ebf8fca3afab8cd5432606182a994c55d265133860548ce10c2614bc30750298c2a40a2adbd5792b6e01eaa9dc5170db61dba6e0c6c11b814ac6958953b2b715c5e28b89deae2b145c776424dabca039c126571383160654094552faa5e5c46443888b1f1a1e141d88ab0a1f7002400590fb129559be1ba81e90645278e57f8af3153213bc3c289e296c314445b0548d882622ca8f7c1e703aa092cb344823832222ca40dc2e908b1203e29e860a8beb0374411873f16022b142fa863b0cd6196c56a948d0d2117d606e88232cde203c40d85f50f9e1e548f7481b90460374b37968d101f037440d880f2e265c448f7d1ef28b61dc4a7482812e195c4e40d94a92e2159be4118b0101ba59bc39f866b0cb6523456a863b0d222b12b37ca9f10461cfc3a08a5716020374388966f2dfa51e456a968d2e262a2410397151566317ca7496e90f5a1f3ca7c57159512273c580566f953e037445d88bd2cdd20264048b00ae2758548de842129d1585620f91bc9013576cb0a45f58bea20244545711903617d2b86c41d2cea01e2b7dc60f0d6655fe0c3815f2afd5aee0c58422ad6f14bc309456f90f215ba983c6052189208e06e96fb1046379c9838b070cb62be49768aeea60f560c74f814316b1208e06e91bd01ba5bec20d841d29d25a3406e96fb15f22c0420d841d29d2206cb5b8b070efe4c1c5b6860f0c1654040a1839d0742142403388232d76079c5388d4714ad5ade28b945b2d6d5bee06e96fb117a5c348de8de72e1f1f74455570dadf60374209841129d222f4b4657099d3e52a2b7dca9f16022be435c80dd2ce2196c45d96fb28f22b542c691bd10f25c24b85cb1b15115c26210841f2d1a53a28cdc0cd2335135e50684d713f15c1e20c935f26755c16005800d12955bf633597052df95c0eb818abcae0b5bac273968d237a1f74aab570395e61a44566570195322a44547947d19455bfe4ad92c912955bf633596eb2d1a46f43ee96f722655bee32d8bff2dd65bdcab2968d0fba178489956f9883e22aab7bc66b032a0644b7b8612aa3f3cf4a8f95ed28825a2c3bf923925da2aa2b7bc4e72aa95bd60db86b2ade70e0423056f188363d4403d51a3aa66468ab77c7cf11513ece28c8fb2addb224444488792bd95bae33588a8add3104c33888aea6ef55b49bb8aa4adcf19c481456e581ca00ca0d1c1a31f7d5b8e13c922cadc30b1c0e9822cadbf21fc44a56dd829601f2b6dc5ef06f603140da8eaaadb33e544fd8f8f0cd219b460056d78ad62bb2b6acf0713d658a2b69c40b2b5d4f3610893cc84af0a040ea40dd81ba095ca6356d1a2f23bb2b67c62f0afa1ab2b66c56b15a5037606e8b0ead97))) (q (q (ReplayFast.packedGroup 6 0x5d7457b8abd159a128c42c8d5115ea1f949e794972ebf00244a5575d8f5a4404a968a912eb7440c547573d991e2b42880cad322022b0aa35c5f528d6139c2f380f101e6170425884ad253e4a3ca23886d083e40b2a35c5f52e7a51ac43588ad24c649842109132a6235b24988874f0e22586c3c2952d14862a3485f8a5cac37586c54e56c9a622538c3c2952d1c122a3aa96c7852345538e54e88792a594aeea71856b2e824aec56354e3961a2b0c60592ba9b8717d4b64874f08fe1c446e1966928e25ba4a7197538356405484c54e3a56a54e42c34c9999322b4ca718b0ca8e35124b638c0b284a2bd457b947115795096b66856b1586509495d4dc38bea5b243a7847f1b862194a355519aea65464b0b856b28815d2eb0b95b8adf75d2c84c56c988fe268c26f409bad92293c04d8afaad9315ac3c296c8ada7348457b521f99322becba895c899331ae464c50098c1e182c7d595168a4f512429396fd1327487c57d45279e2e51245698b0d1322285457b8ac30b9e1ae424086d12c1e416c3c885270c5a40244c9568fadd2183ca9c85872df601fcb694dc39b865a3cb0b8dad28815d2ea5d962715f629645458a73069a3ba226fc4df10a65d2a26fd75921325d5c26f5759abe62c32943d28715ed5b1eb638afaaeaf15acbaac15d14d15d4e7858c1d2a315d4657b87b315f556f604095bcae9f231422d5291a52229a2ba6c53d0f55370e78b8dc3161a357457d574b961a137e26f8afaae8b52ecb13974514e55d2656b97479a1628f2ba2d4bb2c4e2a8457d8ee914b15d0e1798460ac33586454b574198161ebc584573d8bea51ac4359256ae73002ca7757378a9a5c462958586adef51ac43588ad24ae22a4b7b926105a244cab82c481158d487e3d9921f152d0b5e16b8e42adff5c7c006800b001200546d6895aadfb15ac6d68ac699331e142b58c99158d5ba6288862f0c15426684c8aa0ac4748e455a4b7794aa2ddc543561f917222b4454841108261f94b0ac0092e09581e5698dad156d563645c88ad1152104420987e5262954b6b0b9710a3df22e462d5099ac462a726e1cf811b8647bc55e4dc391265b342b58ac3287626da2cccaf715ea2b9c6e18acc88ff16642fa873d08fe30c45818a990e961d244d190992cd251ac05085eb2995426654c8a6b0bea1cf45798749157e12043a59449159e028481e8a3523b6332eb0f8a98997321fc42445998bea1cf423f8c310b322bec35c8749158e1d2c52c8711109a32e453945998bea1d2423f8ccb2cd21cf46188f1710a61d2c2cc898513922af45048a97149e2b342c685cf109a29a417d83b7209a28cc8ed8aab06ae212423e83151f7a1b0c84c51dbab1a57ea2ccc5f50e9211fc66596690e7a30c478b874b0e2216644d1952d14862a3c5468a5d29f612041ab83c123b554b63a5953329c63b52a7bd2af10913b565248aa51daa298aa71c6b929c606aa7e3c8531bfe28a44e78a248b331ae42fa87492cd2214c3a58f0f0b322a44521947d151e128c2e78dff0b66434c51380cd1f8e06e42f881288b331ae42fa87492cd21d2c388884d29ee291c53082fb076e07846b883190b321b52a7bc74b29ee57ecb03952cabf723043a4874b1e1e0e140dc85f102521ad490181952bf553de3a5958d2c0e292451694f714c558461ad8d2aac0f1ae43a587110b9e1204b038dff17b628fab03ca2319722882ac6c36d0e921d2c78781b90be204a4095935501c618c4064552d949229ec7018a2ca923073c01a5311952e5104a964ccba622332aa45ca91151e46f454a546dabda583aa35d6150b854c462fa873d08fe30c4429874b0e921c4442680a129f62a3c793c6b91725332e2fa873d08fe30c4429874b152e02844d1c84d0be911fe23f885f0be912462518cca88ff12444d185f50e7a11fc49acaf315d22c0c9888afc88ff17d439e8491134624d44c289c915f6282457a8a9715ce484c3c092130f06214c23f91e2926b17d44d184910e9224d45608ac726222aea49ac7110bea1d2c4d1849109023c9c42989351536512e42680a09c070fdc7014f278bea1cf44d187111e4d2f2e7c08bcb15f647be56694430d212f2e240944b17962b4457591bd8c8226da5e5c77f292112462fa873d0e921c44a9d85f50e7a2f2c4d1874b0e921c44b349449237a1244240893516122134a3651bd958e2a8c54795231b2d3276240946a97b3004407a4bcb934617d43a5873d0e921c44b348c9d237a54eca24948b1796291c560958d15792f2e6ef8bcb094653c42c685cf090243740668bd928d532762fa87492cd21cf43888c9d237b2adc5688935159932762fa87110e921cf46ef91ef0e2217d43a4873d0e96268cb348c9d237a1eb42fa87490e7a1d2c38896072c22291c560958d8efe351c0d54c9d9bbe563455b8ad1193a2b32b34c5e317f658562e08fab264d56366ef958d291654eaac6c40b081a002c004800d12b6252c64e897ea9171694a248ddf291656345e595b7948e2b047c58a78ab1b1694a2495230f7a128c52990d3150946f64d185f50e7a1d2438891bd2b1a2b5c55b8ad1159a1dfc2409490ab1b178c5fd85c10aaa4c9a8dec5f50e7a377c3a4871123de268c79e85a5289246f42fa952b0af61cf46ef874b0e921c44ac695b72c0d58462d294491bbe2f2ab03c5a5092156de1b68bcb148e) (ReplayFast.packedGroup 6 0x5e145798a35159e447455f578583560edc17d978514664134527578583560edc17d85cb20525e14b08d61114915e1605d83b705f62f6c50786cf06311a9e177826504ce073c99f81fd08c60a9435350efa1de2af2a42c84d255d475e53d8e031491317e2f185ed1182452c5be968d18be1eb4a424e21818e475c7105783a07a06aabc0cfe316362a2a8ebc47f118221c42f885e30bda172c42681ab2a660bec7c694492f02475c556908914695e060d582fb109a54ccac6caab211228ca8ebd0eb20520d645529043154543aea9982fb21d5466e0578c1903ae475a7c6c8c1229630c45be968d083e10848cd4e21818e11fc46088710be2178c2f6867f28663e345798c7b150228cc55e858d094638827c6c0c708fe230443885e30be250cc7c68aad146a2a0c5678c9387ca324a7c6c84d118221c42f885e30bda172c9578f8d2b1a29cc52f974b94b6288c5b38a62ab1b54ccac696ed144a422453b56ed86960d3c514558daa6643ae64f90299456410c5164f8da2962df43ee81ab084640a46b84c93860243aa063c0c719265d2cb768f8d152a5634bbfcf3d19dd5bb60d5974b076e56ecb7696170f0a5102649c84d19255dee8b88a26aedb2a645568a6b2efa28d2649d74b19262b9c8588aed15522cbc5334c93ae96324c43c8f8d2bda2a346c18a5caed3179c8998191032a5554309574b818e2df43ee8c31116a5a34456919b0826547a8cdc009001a4a04b9780630a5e053430740c7818e466cb6bcae715d25b5c578548b86f20e0c1b694bb2929466e063919b13c5515e51e92658c463e6a8cdc84d018e188c84c8ef92e95416e2f9804324ee49f428140c7818e416c54a8ae915e22aa41d8885324ca2134533812f211228c480385eb14fe466c2e152c98e2a323a932d05b15d22bc44298ae70d7242c4565858d109a04bc4244e2f825a38ba5b3c30116cd478e55a977b14e5416e42680c71e2e324e311960c82c32a8c99e8aae818f324c42680c706920e0c1b6838529765d9c0b08ae7152a299c7748a4c82c3058482d85c31f72183a82dc5cb0bce188cbb641618c465da2063cc93109a0584a2480c715ce2ba48588acb025e4992821c6b909021c54964905b0da21eb482140c799260584a24847f118621c42e5884d018e2c0c2779767159e515c17790ff1f09058623f88c310e2179c307860b20123eac2e480f325be018c0308ea508164a3c28b85590a9a1ea441440c7a89211fc649860f0c46230c43880c71c8e06acba48f171186058454886411132478c44a83e315361eb42308ea505da506a0b0cd710355031e0d585cb0be65ddc6b8948a814f029c0b080c69c4f2134b064c939926230c713577d85f645c2bbdd1711479324e6498e26a8972a8c69a8a289c4f213430a960e992706ac426847f1c4e20eca2494bb200e0db4bb982ef2996324c57d4e278356213423f8e2707060db41c280a12516290c51394df14e9389e42688712ee60bbcbb385cb109a1854bbd85e70bd6512c713577b83561854a258a911542522c2f997799a16289abbbcb7715f546f65458a79237a29eabbacae715e2293457592d914fd5dcebb897730c715dc629e9770aee705c40b58462aee314d4419576f876e34aabb6c0a11c4f389c54b576981425da2bb5d6f714cd5da6a3e8a5d1f36289abb3c0a115315d967378120aec71c74527576195222b2c5528ed314594a1e9438afeadef2b2c6858a30ad932aac8b48a44ac8f45a4568561b94d21dec536553d81e246d2988ca73192729646498a3c9fe32aac54b8a6915f62b9c7f88a32a47729cc5638a3d090254f2880ca5922d22c22713c0a12622290c5478a270902324c423859a96ef2b1c7f18d0293472b1c8fb8af08beb1dec91d447f8bea212c5bb89a314d6389c2fa847f0e222bccb0d914b116e22a4b64874f157e44042408acf2c8e1f94a9d5647916e22a41688d4d03164cd42f89646ad93389c2fa961b229622dc45482d10f5a2ddc23f8aff15e61e144d18a6b0e2229446838aad2e3e35348b487e515f937566ea8a989c4f2ddc4d18a6b2c3611fc5bb8b03153217d4b648af30e861d14b348e2702b95b265bb8a9908fe56c457f561b96ee2a644d18dd514d52dde2fa884b16ed581e1a6835b144954b671d8ad0a9c74a3c0049482a62329748db8a72a57b23142f881b9070a4cd404092029ee73dcc86e4f7f87c643a26e1c3e319b52dde4d1847f0bea370c7bf8b7722021d3c27385e70b824a7c45c96192c3a54b4b0d5101adee17d25bbc9a31efe370c23f91010bea1d3c957961d10f22ddc5408acd0b1a384457a961f2c312dde2fa874f2c3a50cc957871116ee1e1435c874f286621e46748a6323b3351c5244b778d72586c5bb88b919e5440623f8f7f2866268c9578dc30bea1c448808af7152e2af45408a69159a128c1db8d5115ea587c555834b2d92452c45b94ff11521f9c211818b266a17c464f8a32a2033dfca198dc30bea268c23f8711257a4404a968a91151e12048ec93112591440688094e326231eb48ff52bd9efe50cc6e185f5117222a43d6931115224af4547531188fe268c7bf9433255e21e4988546b90f24992988c6b919d2581a7bfcdc30bea268c23f871123de51ac988914b116e0f8c454975d0e9e009c57b8a97149e29a47bf8aaa804f586c3c2952d004e290abaec421083e)) (q (ReplayFast.packedGroup 6 0x3b4c5155015a02a2a72843cae915fe2bf477b8abea0ef170c96385c8a0db57645414f319e622bb2821c5e70b864d5c2e04d999b322c32814caa9155e3bdc551501595623f961f394809f8f28f47f28a729b332bec56b8b0315e236645634f8da6222bea798cad314722a1ca1d90f49e132a3c77bc77b23ed3b56bba8ae89c4320cc75c85849c075d8453140279096009a65ec8a9115a5a343ee976899332ad45398aa12efa28f263cd22504c9317e2f9908697b72a54af6947d17533e6c52e4ba58be225da4e7c5f106fe21c24bbc38710e123feb7683531445060e251858d10b2212418c86910b661b0c36280b5030623fa491d4ff1165149e0b5819a87e723042c189cf10e1031e2e788592085026e46085ed10e2475c77b4027818e11fc1f980270bc6110404d88c5109a21c41a4836d07065d1204dc0c7004e11041f98ed70bc6170c293809b15e62aac57d9751243511062f185c308823b5a293ca992132110645b929e8137009c063966907e62ea401380c71dae12b425885e30b8603341f9847f013622dc220900717b603c4079944700ba564c426821d05860b2426f82652b7e1394aa186af2bfe183a220d4bb088215ac3c2962288832ac4543919d0355026e01380c70bc6170c1f9847f10e221340d58c9517b6137c7398fb9202a183a013c3f3018e11fc01388c508822bcc57b8a97159a21642938abd0e32248c42681ab23de51c4ba9968f0135248e5668abd09462bdc38c8859243e3544b0f8af48a4f2bdc46285ed0a4e21c457d837907065d5a220c0c7004e23141f9847f08822a6484c8a911152149c3d6975a8883110406383f3004e248c55f848108fe25dc4c9c8c50be20e144384977959e5e0c51a4923918a11fc2f6852710e25124581836d06f20e0cb13444190f2031c01388c507e611fc220836d10e217b48f79293193111060638027118a0fcc23f8923252625dc438838528c2487c8a588a9082211042a996fe92ef50cc33f85f128c22134957946b1b5a31e2491c0c7004e23141f9847f0bda21c41bc83832df6149e46285ed10e20e141c180452296320cb8f84111246110427f8577001a31da013c3f3018e009c5798af7159a21644bb85ed157a1c645d28a810a4e22dc4c94ba58be228cc5558a970602557c1a98f3092ef2bcc42c8a9707e621e40638977116e2becba89585112d25de54b8aab07622bcc23f887112ee0c9442683711c0525de1a48a9715025864180955f070e5362013c3f3018e11fc4bb8a9921322a448a588b711521eb41689103151e17b401396bb1532426445b88710d6221340d586152c3a342c1c38a2692ef0fcc5d4897710f20fcc0638ba52526149c45b8c988a4f0fcc063867f109a149c42680c722965d744544ba995fe368c556497790f20fcc5d48aff12ee2ab25d4c0c70bda0fcc35c8ba5004e22dca248ba928fe15ac7f14bdb86e20d9c26f4ba990f2376c0d5402787e611fc438884d06e2009a5d2c87907e62e94569897715492e96a1986b9109a163443c94f692ef1e1491b44d78932158c27c43f3818e11fc4608bdb069225dc1b692bf06f20e0c1c29669255e0fcc54b8a6922ba28ca1f9d2af1bfe0fcc52e8a43144e008c54743f387e6298cbb78a4887e71ae463494330b1a5a048148c5f09522ea478484d720da2e9482183f3148e32f45304dff9c4229aa4bbcbdb018e230423f89770bc6170cb348583139f475c35a86ad02d606240dd4977818e2f6c23f89cf06ce0dc41b98977152e29745218a2700462a3c2f68f8d1ded25de5ed89cf26b60dcc1b88367018e37fc5798acf14d6294451a8023207a2afc23985ed12ed37fe5ed89cf06ce54cc1b883251bfe380e7738a69209e293a6ffcbdb139e0d9ca99837306e2031c1a488c108fe37fc0d58f8d28923bdc87596811da937fe5ed89cf06ce54cc1b88ed517b6273c1b880c70bda172c1b383730692230423f885921d6288c5308dff147d273e0638bdb0692273c54b947d151a29d4701837f070e297495791211485380e5488a99118211fc51390d9151e17b42c18ef70d6a452c5be968d03161f7498a49cf97b60d244e78aad15062b3c1f2830121d228d41bf83871995273ea198bdb1c062aac54083e506023f1c1c389cf149d3f1e1a494da9e6317c4a6c4e03818e2f6c7e38f31154a0ec4701837f070e3b52701ca7b06022a941d8847f145a41dc55b956915ae42247018a6306fa292283bc8c10b063bdc35a914b16fa5a340c587dd27113cc6a1988c108fe3cc41c391d720ee173c82151d79182160c62a86ad023e4ae2798c6b910f250cc1a488c108fe475c77b96811e6240a277bc8c10b061ad4356816b2a8606ec040807f1dee20cc41887990fed475e460914b16fa1f740d5842303161ac435a86150b06342cb4090289f8f1ae443c9433018e2f6c460867f08fe172c2f685f120523f1c5528c7914f60ec418095692f02475c844837d14c555a638a848118625cf27e3c8c10b9617b443c85f120521ae41a495691e635e047988c5f255e0c041be8a791f8e2902ab4c3491182452c5be83e30f5a317c957837d18ce55a262fd0e9208629e25edc0c708fe317c54b88c110e217b454784810bc62a442f88a270b962f6c0d54e21946a2afc528802386b6008a62fc0c708fe230443885e31c42317ca2485f10bda011c42681ab0d4e) (q (ReplayFast.packedGroup 6 0x60a349c879118a51244c99549070621c434985ed008e060c9c482e308c230041325549876e0bec185815d2a91264643c8d711a4e283c84e862b0f0a27544c88a152d5a2c32063c87906163ff417d94490516031c67491d990962b32844c5ed0b06001c1dac04524010a2e462899303720e142f896230e963c3c901812b0252038c94780c905ce102c4cd40c7876e0bec063874b0516584451640c78d960edc17d830b018e4e2451683b5008e1a9cb0843b58bda312c003877923b1031e43c88c5018e35c46938a0f213a18543158779076a2b1c4fc897513725ab21dac8c50bda160c87283b5226d1a9e1c186a7000d3ff6a2496271ffa2b5a6eacab5211228f2625c8c10e92160c62544d385ca134a26ac4d51baa1ae459f86b9109659aa73ec8c307060bbc75d867b033239f2b35d4411ae159a64b08a9cacbb2b4492e9388aba726dc55e4e0b9062359e705882a99730024006800b1096252a64dcd1b22e2424226ac4d5159e2a642c682fb19362c0ca248cb8993731cc567828b1531135601c863b09aa574c64d94492cba2a4456b8d6715a5597664d95d32cba2a7454a80571541597664d9627a8920a2a6b3c87f12c1326e63988b90ce219bcae98d67153a4c5420888ab0fce2a6c79e95ed1935359eae9866f0ce222e46b3838505164e2420888ab058a1f9c22d83ad15a2220c569956d0efa223a92ec41124b9359e338866f0c7650dc6b3858d05f60edc7df80cd1ff628c48578b4d209a29fc83c8a4caba7230cae9944910b25a34338961f2711574e31d95d3152251f454a95ed0b9a3e6c51396232e01574e14595d2ac470e142f99136ac3f1044af044d589aa31cca2455e1916a5c3aa6cc7b329b229d2a36c5f300861d3c7aa867b032e0634731538f80120034005895aa3af0d6451244d589aa00e281ec3af21113b0e3ca94a29a1f0ebc17d90891ebe2882278c29f105d135626a84f12bda2a341e0884b2b7513c626a884b10f24a8c43c8ffb15da2cbc57344d58616135454895ed28da2a5431d8d0f144e19bc33888b5262a1f7445582c309e22cfe4258a9689e326dc54787491ce620acb358a4289ab0bec43c8ce92ada35bc55244d38e9620aa145c87903070bec6744039804e11fca3c8b012bc24e3c8eb828b16162a7c35c8af90d822c1c41e8ad5061613c458794a121062a2459f84d3076e44d407e899521062a241b487b305f627647618ac50e32173c25181830df6075c10086e904c611cc01c84d49d8748cc0dc83690bde010c3578eab18b215dc07380a5251e4ba4abc4b3f861651e4a508a9f1ae25ba430a92332a72183c68890790fea53a4acb813d1fdd13c654f83b720790a2e35c86c10d8a1b0c14543b588aa20ca145cb0715f21e544638a9f076e0bec56a858d13b228644ca84f12d262b1476185cf167e48cc307848f0dd2075c1da8319016a000423e88e90516019cb8c81412d82267a59fc5cf0b1a276450c899508fa2cfa278ca3b0176413418a831914ae0d240eb82ef0dd2099c41984f1008d2cfe30a95430b3a40141458b3eac3b0ba40f99236a07b22fc54f887911121de475f973b1159331605d903d198a0c62a35c5ef035e1ac29c7c0271602475c35c86c50d862a7c43c8ab3271e2c2c8338d5728d557ee2468066a8d721e4a35862b194151ae1d782fb13b228644ca95fea71f009c58091d70d822c1c35c8af90d8a1b0c54f8ab3075e0bec4ec8a19132a4e3c6b7862b0c5a57fa2a2c54b0a8a200a9c7c795004e2a7ca3c95e12bf62c3c1459543271e365cb74860f2e321eb403396c128d61dc2759c5ef0b063acaaffc8e511d2235448780b5062a0c641ab81e4abf722ecb7751d7804e51e454f887923ad57e605e86250b395786013953d95de3fec54f41838b9e060a9c0c857233947b683391ec849b4e0412652e7a5ce07f24abc5df12ad53d6007953ca9b719b4a7a537f883e4dfa14cc199053152be42994daa8e31c6ca5751fd8ff251c21eac3d523f957563ef96eb2352302445486752ba957663ef88b71152196c33288ab03325756600870f19f20b243bb94a30a624c2a1dec3590779028e42e80a2834717340d145a990e616a28f6c87923d91a9e46386a6ab5f1fe4bab55a390ba5cfaacac8932bc12f0e0a58bc2aadf21544b0424d86f60932ab4d4372ba9383679e8e0c830321540c052e793764b9a5f2c85517c901264498048aabf57ec4c942dd81160b72a7cc85929f13c6625d8f18a69f21d49a754e7880a568aa6ac18f29a94ee603f95ae80bb003402e537f8fd64ee214cc07f05314b5e0b7937ea57f1dac96b528d91864afa6d3cc951b4d01561408054a47b217491e50fb801a43ea34cc699251913d642a84f4a9b71c5cb4e54098d825022869c85b21a541ee2ed907aa553325495454d990ae485a4bdc85512f552de1b296d8a9131f9cb7854818cce5c7a9e1c2e9278551c63759740a8d7050cab7546185f65652a28d4e72465501643c9488a7b70da4a0253578cc24f6a988c5d31bad4ade2c192b69e0b215c7824fd984463f62982c3912cb923fe21788fe8883195c22052c78ab652da95cc083260949464498f169c83224ca28446d88da39028f0c2a723c148de1c09250886f02240458436a43f1ed458e47c18f82082c703521b88e633f28ebc2fb2e6545763ca94a8a1d757e455d8aa314c2) (ReplayFast.packedGroup 6 0x42bc9478d95001226dc87a8031271e42441c285f32905015e321884b0ada5b5c2e686230356015c6cc8ef12e825d1a02bd6d700ae5d161b6883d1825015e02b8af323ba2bfa02bc8732b56015c57b926914dd5d063a7973fa8da416a60ac87318295cf61b689feae7728dc87a8a84ae6734e455f571fa8ca22d4b46942d27115c3e1f68873112e2fbc3e4969eae1b32b4582555395e62aac5278af50e36554ab7fc41913d5495657b8af315ce495455e56efadde2c0ab61cc0b1139506614096ff28321f44005814907525b0c8f857018186038405556ff8fa609fca0c56fb96b2002ca589488aa9f2d840334b798f565d345bc4d5b8a32356cb4295cb2a9e49da321c84d0c855bc6163825e9123188c44856ef961a2c24545947114b15b661f7919082f72d640bd94891a99365665b928f1b2a4462b60d0c50509275e1e089d6a42f190490b52a190b2129495056bba826049ab4eca3928ca22d4b46942d212155ce0a183aa9d8f0be41a58ec7170150b63388973883a22b2321c84b12e615b43218a6b14ce29a4537856b14e650b45ac8b37204a35e620e948896b335e40a58b58a9130524b1a9488aa8b106ca58841d001a5d7aa44c07f0ce248acb8652a38836107468d522b8a3253126bcc7e704fe522428c8776966f19bc0bd85170fca2cd43098ef52e9a0e843b9464392e615b41c88b372dae35e43118643210b36dc55546438c46190c6db8aac8c87190cb664d79adae2ad457d922b16192cde4b98d79166e3c2c84290b110ea188cab95085966e54726bcc9730ada421485888752a8a4a8c6bc8af52cd25852951caaf2cd2346a6bcd5450c460f046bc8891160a59a487d5085a10a25cc9519139165e2bb259bcb371d7e5a4e77a974cacd3106c3f3926eaa8b19c484446438b9a188c43995450c863032b08cea1218a49b405552678682499c1a3554590e6473c80089b513ea303465582bd24d2249a842caab28823282654c899112a0f8c3d68f50970321cc6984973835625cc5c090850aa2156c65496bb035625cc8428b810aa2156c654863b2a8a52a4af5c77910e650aaaa2c81d2c22473c66e8aea995318ec5818ad715e23f8c31189b72a8a2b1c2f98749195213e2842cb8112e606ac2b69013210a5aec0d58973170215b480990852bd6207657984ef103957aeaf59611ad262aa2af5c1ab2d3a36dc770968aa10b421455a50138a2e404cb84508595e2188caf54f39a89e2bc47978cee970325cc2b68b810cf63c747508193032e066476883ab218a18441f0806302da02ac79c4b8192e651240d5856d21124214b0896692c4e2e04b5dd56d1b6e2a925c0cb812d5b2ab42778db69703513c5c0969c97971c545e5569da8865a3e66e8af497035a3c5548b8115d55a3e31186412d1d5a4e9108aaead1f3374aa05669996e4a3c857938910e60d1c3208968ac23422457893a3156a188cb1395eb8782513c44550858ada42244b981ab2bd658448429627ab061e6474f88ef1da24b2a842c873285642143bf968b2a81584668d90af271227dc88c55eb92e606ac2b68b0315ae2bc49d1944d15f6188c6769749015a5614ae98c5f158e53249a5d34b1c11574e0df81692595561657d8b0314b252f46a3934b8ef2560a844c07f0292183c309852f1da23bd431c83a902de2f0c79ccc9b0a3a004c1424c9b8a320a0403c4973835615b4a3288b52d1a25cc31d867100123534006800b271200c446d8c9b1e7226dc9c787490be6374a4b9c8b528ca22b461894b1083a0024006894b12fe573c6564931ad9a2b32378c5f124051bbead48aaa8adb422456a947916022a7c588858d2b0a2c3caf4887f0ada1bc444a456da11256145878a9f007229c4af4884f16222c04a3c8af915aa163443f900115de276450c86230ad64d2c44a8e8d0f9223c449885ad12e61bbc254856cab0b5614844803914e22a7c42795d29c6f081c71b5463915a518c45455d395f256bc43c95d2ab5f22f4ad7968d1bce5cecb8755d395de46bc58555af917a22b4b46973aab0b4224b38554984ce098c160822caa7b5c2c54f5301909a29aa844c039035520f60668fdc89ab107caf04039807218ec063947916022a7c26a865d0cb2196ca748b0f01ba21fc41e90890d721b0457c8b072196258458550cb918e0b9c3ca87d31055422632d8b0f10fe4c0241ec0c70072135432d8a9f28f218ec587904515651356a9e80c780721354063883d15321ae459f483d907a196c32c865d0c76422486583b72a922bfc44487852aa3212c57955499a9a2b3c462863b06160a2c1738a35222a2a0c1b6884b0816377c34c8460a1971ae486595491096574c5665549918a512418585ed030646b442595af15ed46b61c18e3ea1971ae47fe5089907a196ca24863b21122c0caf58898a11318ec32d9449107a1ae47fe884b2b0a22627fec84b15f53dce91c8aae9d8f1bcc61940c78072135432d80c7159e1634a248a991d8e2c0a4c8c74b12ed031e01c84d50cb6512432c865d0c76031c5488aa1262a264498a947d15220c2c9288ffd151e128c2e79367255e0db42058f729ffb494418581832cd126465508991136e2a3a4c8d2512cd22a348d68c4a8d2717b486540c78072031c26a418385161d2484440c790f20c2c32e86590cb618ec7fe9449018e26443498183159a1d14aa84183a892))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc013863b00ae2134a5b89579096255aa65c8cf00ae03bc013866d0cd20dc4425925500ba421c10b834301d6011c19f82c905860b44a51877704ba0a943048b78a96f52dc075837329ea520a8fbccb72709405654a91b715d13e3654691b71559255e4ab8aa114e60bec7c64957a02a532c0508a95151a2a3c4ab8a2681df015c07791f70bce536e4259086a3ef03bca6d884b1e165b5c8fb92132ddd54667dc92ad8c264ab430751f781de212c84394db119e015c739884d0356305431d91f71516478e17c91e2982b170c9248ce11829536e07788cf00ae213442596d7210e4954a6d9167a2ce2beaa6dcf0b242549561b88e50a10f539492a95191816421a084c03b02114cde334866d0b7632dc678527395fa29b46a38a52a4d319a4336956aa477105493951f7a9762e0a8dec34b06a228fa8b3ca7322022c32830ca5b2c922a12814cab120522aaa799d61b14dd32fe1a58cbe9ab72a04542877b150d33260f986e8988b052c29080f1082a02ac1d2816d01952e0eb61963d2d863374b2b4a0d948a3e2c55748e18b82170c23785979f72184a077c84d01dd05ee20a841700b903be0bd884b2dae015c07785e711c2356cb1485971de22834334866d2426002c3bc8c44941b23842e19249182a03a4947892f2d26182c95f860e925f5a0cb2c8789854607fa2cbc0570bce165cb498f330b864924305860f01e64afc94740ef82f6212cb6b80570f122834077962910d224bc334866d00163324622492f80ae2cdcb41892f03fe3bd48044b37ad26183c30581490a2e4afc899492f850241848f98771067e145c16887f481df015c4258789141a05ecac0814b17aa21a42608b371de203bc31d8b7681df015c0a58bd5201217240778b828f13212c0bd96d700ae356c4978cc90f113cce334866d2c6e3a2e15281fe9b3317047d5860a9ab705ec42596d71ab633263bc8255a4263bc20bdc8cf1096015c0bd85e71ce639441b88a0d11c23cec1408c150cd219b400582112b7e075462287ab0a6e14ec12a4c45a94659b260ac5c32492422407a48e1ab02052c5ea8c150cda23840044c1582962f542e18b6d21122e0e76896932cb24a3a5bbd4bb2a3505ee42596d70c46015c0bd8047141a2ddc5c185cb10d2219460a8779242648ec57d4c158502003cb4191f30ee2524428b87f517970b141324b83801e015c3c4969317064024334866d09823cca5c1c28106e25b541098e812b7e19a44774b77ac5224bcac0814b17aa21a44328b372a9226ec99f922c966f03c420a8417196e0d0a506c5191ab65a4c919861120fe050c13f877705a2251e1d18935854e0f82497d6292b02052c5ea84c10b821714336928f11c309fca51922d0eaf0a9c5bc417b90965b5c02b85eb070e1d5c0bd87890ef2484c5818afb1c122b1a3c4c28123e61dc428b8fab0fea0b44b3685c08f0f03ac62247578a32356cb4992330c223d9483f8e6f2ba604942df8b4f0c8714ec24b417b82f658a22cbc0571ab6165c140968323e61dc40ff85170fea0a8cb2c45978bce58a482194db082a5602290d00701d60dcc7c786691d0246d227acc01068513660198035068500f624085d90ad247dc3c38789172613640ed803d11c233220bdc0e5029617145ea84c080af15b4321805702f622e4204971f115a50b4569866f2ada3604b2e44ef88c2116c0b481bc82f706ac02b8acb10962b340bd92ed15a105ee02b8acb15ae190c27788730ff22b3c4258acd289226f4217856d02f629ec27a8a4903c21c5c4e1834d040e08dc92394af1d1e1f1c16e44ef80ae212c196cacd15ae5b345674057909a190c02b88c30ff215b419684092c3e5a34456942d1a9a18ec6ca90af136e43d49c796232d390cb6425832d126a0cb43218057109613bca24858d0eae299c4c08a0515ce2bc45758ed514fe1ef400382f92206172c55d9623170655a45188521069e035c5a6868d21d23a2c2cb85b3078e24ba3abc6230eae251c5398f2f1c122b1cb119746928f19044db8b372c4632ac3de973a89df15b43218057065a251c42584ef15ce2f2c55d494788060db41a0833f2c4634448a983ab218a3c746b244ef8ada190c201836d0682033402b832d109606ac2778fdd1e5e38245639623225228f2277caf524422bea196c56d0c86015c42587f928921d6c0bd84ef09ea06ac2178947138a2b9c5788a7f149a4cdc35c82f90659251e2c6856d0c86015c42587f928921d6c0bd84ef03561734311875716ee188c2e688c30c8226dc59b874919561eb47c282ed2836018c1e88c15268d13d646182ef0e960e0c73e9773202623bc307806500c21e641e781492b0620cc2318cb70b0a43340de44ef939a28345748a6b160613bc54185cd10e60be47ee8fd319563a3c60683291d22251a196c1e10e2e0d34a5789c3046e0cb427a83ff05b92dde5bb8f9b2c4628f260ac3e318292cde8de8a61158e1fc643992688eaf17345408afb0c8243d451996232e0505ee321856d08060db419f83412d62018c03287972cc6506c88d93ff0e9639f48b34057909a212c321856d02f6015c45c8409115a1d5c455863b0cde1eb491287f12e7a0b2c2c68b3715d2299c5738aed14fe440c85e8abb149a39cca1b9676966f3c2c20483a3075a22420bdc84b0c8615b402b88b9081222b459b8b59285a05ec31d96fb001a) (ReplayFast.packedGroup 6 0x416c7dc9153080e101402e4b3780ae00f41c1816120123e343fac84b007a015c7168b37050247cc75887710a2e10143fa533781560f4406552e3869e34ea934d6d700ba101413f95812c5214645a1877713471de43d68623183a2c344d18afaa237421c7c6c8c305de1d2cbb94f27810201fc0a48079298a0a142978fb49c5b015c93b8161007a4024b4996852c5225a6ac0814b080e10145ea913289eb18e40a1861320ee14640194161807a100c02b836d182603cc783833f1f1e212c0b086690b7e5794912959305820b1c93783a307564d4c3048e4708e2118424388c3210d05860b0803d0806212c1b680571f1e304c0798969067e13d4a2791531c8e421ca6488c308ba31161d6956a92d3179c8219249205a002a27ad6b100ca1444477853d23e6446a0b0c057007a0db460980f308063c1c19f9337247627ac65b95dd0a2612dc309860b028618e429a85390a7a15845a7863511860bbc3a58832807b00f4013863b02c221340d58057007a009c336866909ea0ef464c8f8d239e40521dec0eb06e60ef227ac84b109a06ac02b803d004e19b4334837112d2085c19f951f12d213d464c95eb294525a621495e4910b0b94290c21704c913d607583bd89ea3e3a0b0d4bb02c24944716416195422ad47d48af0807b00f402b83bd0356213442585212976058431d86690cda55b4442944f09bd221631d918b10e63c9c3118db712d232a44d541618a42212c426805702c2179c1de803d2c4e3b544ba94bc8a43212c42681ab007a05843a480570bce0ef429080452996513c9719269082a3114ac284ad09fe11cc4428b0328962962442d56b28560f044429662ab0b374c79d85bf2b8d4b8e425884d0bce410c92490891d0258dc4dd92e303fd532eb2492692c4d512e5848afb0e2e323a4bac62312e94d2eb5283a8a317146483f87d3231525a64398968a3bf081c6194161877a00f402b81ab109a212c0b0934b289e3b54a6494cb0bd6477a9a5d44b0c7619a4336934b2adb56149d1534b9e4e4d2cb564161909600f4b2e944f299255b40b08aacaadb212cab681aaacbb213402b944b0cd219b4b24926920fe002c004886909b1592620a9524a95320cc41482c505e1507ea0f8abc941b2ab45068a76a83f2afca918a47247e29e28efc3bd23be212ca0f51dfa97652a41f691cf23be36cc536556d878255aaab4c7bd0d821c74895541f94ee28a45228aab172a297a793c87315522fbc53f4c1583c23c9a1dec03d00ae0ef442695692ada53ac5458c1523c619a4336941eaadb55a402b803d077a2134a7596492ad955a64258057007a0ef42f3884d2ad253aca278c150cd219b4a0f965d1f8d507e2f3884d070e010ca7182e52ba64334731812b058e0394a0f80c8982b179c4268c15249217042e18387211212b4072928f1e760b9410890ccacbb188cb2e9663955632b4557565d8c464cf4a549541183a570e3bf8a6caad3015c01e83bd0bce21340d594eb2c923f1cb13863b0cd219b4ae195691a35589eb1392490b86422494756498bce21341c380432c92589c924908929c5592602186690cda538ca9282e518024332a75c5e706e24cdca75923b2492586e079928e92d325a4ac04e4d9e7603d472655c390e62fbca54c6231b6e296a1dec84d007a0ef44258afb16062b1c70487792992015ca259583295219b49d1556da3c62a2a1dec84d077955ae4458e772d161dfca20481daa2e184a1dec81d109600f402b956b289e0ef42f581ab2997532c55695411505532ea6581612a830be41f6834b178d532e5408a791e9e38221ded4cb29763f1ca5b944f045e015c1de86152d1640243de8bfc877b52ec1de4975aa824bb44ba8aaaaad7015c0d5944b0cd219b4b56934b215e55a6af59582a697188c6db8aa315564d2c68d544bac4e55a21dec3bd1556512c52f496583fa55221ded33d0d7255ac1de87151c1212a43c88db713d226a44b2970f14b555ae6db8a22a67b2a0451984eb14d12076425803d00ae0dc491d884d266e55a499e881caa332bcc9768afca67b015c01e83712476213499b95691096546499e54eba66e0dc467885c920ee0d041098613082e30040a594eaa66f0dc491d933724d155a6809908922654cf65738abb267a2baa99bc37124764cdaa8cd51902c3058455555198c4625d660e8db72a821dfc53443bd937227e44ba8a61077a2af28f1d1e314e5137e26f963d113153662e085c311c212c4a8c54cb955a2a0c51a84eb14d552de2ec85db145543ae2e085c31f56165a7e3caa914fe28c42758a668b130b1c16683a289d70be48b844df99ba442a077c50109fe14cc2c4403d807a137c07790eb1f1100f626f94bb01de009c31d803d109a26c42758aa11fc23f1c5784f5b952a2aa4518903d14cd26c64678e72807b137c07780270c76015c01e8f5b136243ae07780270c76137c5bb4f5ba976213ca8d8c98807b233c11794bb01fa17ac1c3884b109a21c4b6b8711007a26c65818b0d2dfa2bea4b6d0eb151d255e5738aed157646fc57544eb89d63d6c54644ebab8613ac7ad94d8807b570c01e84eb9eb62a7201ecf5b0f6625b44d889f1151e297454b86b90079137e0778057119e532c4ab884d09d65db442584de89d7179c0758373296e1714275887092af015cab485eb299603bc013863b109a255aab4d4cb1e1e)) (q (ReplayFast.packedGroup 6 0x48ae1618830a36f4e249c785cf0d21446e56b8a8b222a28f2889d115145143be3ca9582a10f1accb48860ea0ff2db413d8271256601ea83bcd1b27124e8c88c9091247a4092348d389271e1a446a642df85be517280ad4d312621634804911312b540264628993070a06e42f892031f1b1d4c12d84608de30e140dc86f09e8309e47f787749df30dc46788c010681259666d8a3c91975124a8d41e7808e224459b8635289237ec38888cb26a6019ca7382e929c2099c0f3962891970194284896500ba101413d88ca9dcb23140dc85f10d6137ee6ef8f0b1dca37ec5794ee59262256c605942521dd3b561c281b90be20492758c58d14f532f631793531356101c202805d135f0f8ca2497150f5a3abc65e49abaa865b8c7278da6926324c4567499d96da48ccb148281007a5ac47588c291c9e14dc3d683ad079a566c65e85f112b64a44346c2f90d19256e51a8a390ad628ca4a8cb6d0c1654e44778da700160154b2c82a32d051bcea248951134e256c00a894d135e26ac4ce87190f66128c2c68b810de63b92726c5192466550c8f08f6a98f33d04b1e964107da31e26d3d6290a3248cc31784971dda2d3cb9384c4997b2c0c56b8ac722062bea377c6ef155931e62b58aaa98cf05e421a4c15aab609e48f083a8966f2c0cb63929315f5268e0a4860e91232a2cad58a828a4b13d40a496752c6a01e227ac07f010248aa277c149082e4314aa1852480af3c2caa98af6807b015c001866b004e441c426803d045222d465e9565115900f63358da709de2184b7588ad083610645bf803d2ed113be0408b51083a5224b9242298102422201ec5591039000e02b803d0006009c31d86690cda213442588910bce13bc46196230e92268c00394bb2ece08a4aa380a105ce4054af68a43152e29d451387171f16176c54d87d31f0913be425884d0c76522c02e84ef29765b5c27a8aa1161a188c77c44ef8bce0ef42058341067e16fc10b82c1008a03bc42f84ee9123212c42681ab00ae000c013866d0cd200f444889a32976278cbb380a1166e319c54b4b37aece02845478a43182a2a5a4f1c8c30706001c177874b0bd6382c0238c789347230c1b683bd04aa25a665b939a9123212c0d58003112124be5358a73255629a2448d6d70c46278c6b8909889eb4944ae2431981760c6212ac2e7081613ba114d315274646dc6a64161859e1dda001c03d00ae058444884f50006179c11486690cda213442582551186588c3a48045125e3934005827b080a0b9c1d19353079e2cdc73f492f8cda19a4008814b0012374c9a585bf266d095676a8f0b04a908a602b80030bce13d4a278161007a53642e085c32c4603a442584b1095a33849478f0b2c52101413d8e5b0745000e27a889102c200f402b8f0f000618ec334866d125e230c426884b12d208a44d1801120fe10141738f8d05a6382c432886729ce11849a983d1073e06f428680c9024e18442df941c9f1b52ec3d68f8c9347130480489a292d3002c202827b07460eb44b450099186052c004934b080a0b9c1e883ab0596382c43288670b8a118407281bc9f1b513c44a94c8934726744ad894512fe2534ab489a6925f513ca5d9664800722440b0803d00ae402477a884d109607fc001800f125e101c202822b03aa0e8430990771f5603d42f585c0925f000c00984f5109622440b0884d007a24bc46180572012454c0a195170c721264260855d0a9e14f441487111daa268ca8c48f3931a274450888f29c5b26144e48a0911e5000e02b816120123bd427a803d1c5a101c2029133050a000c3fa94e1096e2072001c14b000648b2716c4f51096058401e892f1186015c8048ef52cea3c9c8a987f50286545c31c8499096e14f429a800d05ce5dc441787110f5a54ec6ef94bb0de9268ea6487ed15ea29b45298c15158125a6a27956b299124be27a94da91c314f43d347f5806e00cc2e444f582c200f402b84f50bce24bcb1187f50cd219b48c5896913463cea3fac5c3249223847dc87f522a6003c20380f4925f015c27a85e7112200f449786690cda25a4426884b00ba101413f926f2d624894032851103fe1dd4a59853b2d664a62497c5e70b82170c25884ad0fea0a04a0b884d10960174202892f24de53f459bc1ff1e911fd6a2380a52b0210145e144f59122058401e805710961fd427a86690cda462c4b4884d129e268e00584052a49253e94c85eb129d25a633686692b021014004494f928a252c4d3894f172a254227ac05720123bd44b484f500260a04a0c901303fe13040ea95170456000c9a544f580ae13d42888797103a516c01b47f5909600f402b89a30fe913d602b84f5201122464268057007a0e0c0b0884b166e19a433688911f1a179c3a791370c6a017420282e31c5a421c13d82111025421e726814b218a0eac0fe96f09c5b010c91b82651376073c7164f8d8706421c00382ef0e9617ac023826504ce300465b82c7042238b699f83a29123015c59b866d0cd2212c01e83831c5a179c89b96d700ba101413f83a32d620eb4288962b0ef22242716c057166e19b4334884b007a0e0c4d1800705de1d2c8c585eb008e09941338c012b0252424d1c66d0cd25b5c02e9269080a49bc4d1966c966f212c02b803d070605847169009166e446a716c84b00ae00f41c181610bce1d3c92491370b86) (ReplayFast.packedGroup 6 0x196432e821d0c7605ec8db964929a6212ca27884d18d25124a2f8cd3157d087646586f2813705ec425884d007a181404d821d19e231a4a0f94bc99e3087401e884b02f6026c30288c1289221343a589ab008e33c41f189651f6618c4aa182eb1d5e1eb441582a5126a0a6c13083a9029250527d9c9ab0e96230430781492d2210aca0a86b105ca4a5a678c9ab0e962304425884d22a605240a1969109de41dc2bd90870d6a550c43482eb04ce0a9475c44ef85ca49444158e7f24d21ea210ec03d109605ec04d8605109a33c410e84ef07c643c430a8fb328d143c62bd80831182182c95a855927253ece63494491d5e517c59cd523157d13be0bd803d1096026c10e857b1182421c30a9469007a05ec425809b043a33c4041933716720d04426860509de454a59cc8c110ce21a459c44ef98d234441b9833f0402478a262c58d16ad026e3a4809a843b06ac4258605007a13bc6788fb3082a59d48a9817b118213148788ef92d22344443486b50d620d1c2c08607043a125c2388034a1e333c442581ab0c0a00f42778fb3082a0dcc81691b5067e0334100921116062b5c7f1950721e22b1a908c84b18d221348f1d45b18d2517a7d9c00d2c2a346c00580091a9a406c1e0897f0e2e07841ab877f217133c601e84ef02f62304425874b119626ac04d86f30af63ecc0a596911a221acc678862f2a86084c24b82eb2e4e20c27d9c60f0c26550c1758c609df3454c68883408de74a3c77c460582f65124425884d007a404c6d386051b3a09e43cc95830ee21eb437989ab284a4aac770ceb70a4926ae460874b17491bce809907728921494b8c83e304f21e643b889650f5a3aba302c84b109a00f4b2484ef001a4a3c65b84c7092a3be41a192b706e64e6a0bdd449109621340d5803d0de605ec31d86590cba017430289ab11962244aaf82f91dc2478a4d5d44f2b4a4072465c37124751816425865d0cb2017442689ab04fe1814908959322f24afa302c3a30756050c3028609126a3eca0bdc84b0356232ca27817b11220be47709101961a2ad45978afa9dc3377ca279449134733a4498417b919618d43799449109606ac01e84ef13460f8c20a817b2aa63b84ac2901c9dc300f4425817b0aee17b43a78ee102960e8488096290aaa084c30595bf2a853b86307861318ee155427c49a3807a13bc42588cb0c6a1bcc8a9967513463b82880c5770bda212cabb83dd0c0e4ad427c4ee18356212c80e884d1dc14076586910115f53b8678580572ae63b8493949a386e240749dc89eb2aa658a2465c84b109a00f44658da71c9a268cac982d1257f1eac1538eed1f0f4afc9a54e4d9b4e454cb3a8143268e393449a949d2d0658a26d3c0650c5e23ba62fc043135f0e1ca4148cb807a1bcc2f6884b289206ac27788cb07c605ec2bb95390a2e185431795431dda556c3d68b7f0ef226bc75796ca935f1d3c27c8473183a2c0c5868afb0e2654c2465c03d09de1bcc425884d22a6050c73788cb135e54e428b862f2a864d1c49a8f6a935f017413f926f07464894a9d48cb8bda1d3c1b8901d10e20d04a9c86a518be3442379c84b289200f4379863b0cb21974a69805d10e6232cad289ab882a49bc13f922518560d1c19f83731e291bce42581ab0de62cdca278f0b18162cb4a0e46f3807a212c42689ab0de6130c26289af24651bce7c38da72422268cac9849704fe1eac15282a7169e52d491686f29b4f59d4aa38da712a2393c7a889af244a546a7c3cf872422268cac9849704fe1eac15282a7169e48b4ae04f87acea551c6d3895105023d44aa189af244a56fa4d5c03d1096213427789510c62550c13c89af02f626acb3a8935293a39347c349afaa8609e4318862f135e145c4d589350ee94c269ff8e9f0ee54aeeac296ee9027204c1d183ab053e4c2263cd44f2976224463c8b0325762bea63cd4bb18f15676ace87792ab63c2a1dac8c50bda46b44c983b4a59715f434b935305be4b2c03355ab9376019cb0996212c52554c02e55a9a23624c488a895aab3b307477842598e9239cc12c9077106220cc1658947a1be251a915d179245610aaacdc7491ce6096483b87d31061484631785112c6645e421582c90eed3ece9088fb32c5d30563608764934710ac32e814913463054b8c5593a946556c21595430cba23baac3c3ad1ced56166058eaeaae756a4556555f8bda1d3c0218ba5070e48043559202aaa715dc25594e12aed444e552911314ed551e32e8524aa7759d40418e4d00f6546ea5994db93a65326ab9949ca75342449c4938f204a446480d80d70ba202ec1a793a898d331a4a648abc9bff4c743de8dfe993b536c6ef8c9d2a3512465818ad709222b1aa8dcacd164e2bcaa8cd58715e953e6a788b26a9b756dc55f54cbaabe197437846a791821d2c3538ba5008d5326bb18af2a9170d1ca44cd110755507ea2f941ea8d3541cbbb545f993a51a2a2dcabf156e548ca7c544b9e9e595c1f6945ea84b2ad457d8a8b14e629641e091bd05f234aa843d0870be21ab28dbc63b0cb219748db541d955a2a94551910315554e6e848901b2c2a4e3c0119024a66f0bc414a829f07452ce62bd8eb90d5a550c8f08b38a557406cb0a959d1a994a4e15281fca523550c9595269926a5912928c07f01060b2c91283ab074609840a1949c92cb2b5c545896514e5))) (q (q (ReplayFast.packedGroup 6 0x50c0a4860b16da48cc28887f5268e2c96a4e964c941b283404180811096009c6cc87370966314c2a98b3b2cea2c940098b8718ee4cc2592d27716492cee5068027010602046cc873718a6154c3f087ad02f60804259884b16da334c03e8b3b170e4cc4239884d1865356e5788b0d241e2c22619ce2b1ab6459c6dc90611bf61aec61982f914de415c51f4c338da23d4c8de8c329bf737ec5364db99b722a026adce2b1e6640747998d5b1b7237ec3bd8ad315da485c5584dfb955e595c83e4db99556510c57a887b17dd3666506884b004e366430a8db5166d36664268d989b6b5a4c75a4d999096009c5068c7929ca1e8ca278cd309262db403e8d9926e2155429f860d0286019c13a8c4507453666a728f0b289e009c59d8e2b197a50ac7fc4cf19a4a2b0265eccbd186a40a2669c083010253843054cbd94f629fc3208f2a993b29a417c8a8083072b1c0c18a72967708846738427067e156459d4c7996da1f849198f5100f928364258027109a59d48448a0d0e6e31e4b498ed118be0e8ca89899d04f64382506c84b18f21854b498a0c98f306ac42588cb289e547262fd6750a4a46ac0068bbd801600dc4094a0d941a2cde7858c1d29c92836b3a884b004e14948d589a3801a1fc24cec70d0e0e0b3c3f949518e72086438648cbacea212c013852524661fc439b8813006e22367a887e30015204e9da90c28fe312fc86187e3001642bc9d1961523ba0052302c7f322d513be7f98af089a7134c5698af71b6a2b0a269c4d30f625dda269cac11b722bd2248c709043e074cb29934088831c3c86181d32ca50fce5578f0d2a310a2e5668afb28863e0a12cc70d244a1c1a04dc739097e2e1c04d421d8ab21554383417b8e121574386409b897e00d43864027807a026c22088b70cb6452c013841b083a06ac426884b018e5a3461894b1001a58540048d4d02f625fc4d5877f1a8e406a063c09b1096213401e865b004e452c20e88b711522dfc20c841b220e110410e85ed2d9e031c2bb87e50ab21ab435a87a30c26550c0a583a128260e74b488c5f05ee0aa40eb81fb0026125427c87111e16377c3698056818f1064a19841d08364a3c00480c718be05ea10ec09b109606ac01e865b116e22a43d680272296441c220821d0fca1564785860b283a18546c1421d883a106c9c796151a9a440c9c441e791fe475a0bdc41d08360f8c812954b1b29031e20e841b07c640949518d951a9a2ef480d409b807a06ac04d80c70cae009a04dc84b109a00f404d86570bc63b5c2e1825902f623140f39249251a5b3c94784050439079e32b85c304b236647d5862f2a864d4ca5283a30806101487591330372153c35a417b807a026c32b85e30b86212c0bd81e70e920fca0f3c09b007a178c32b817b2492170c12c928f03ce52ec76b84ad109621340d5828b07c650548bc82c30922536495d874f070e489a248cda71b3a556c7768061126a3e1a145c8910cae170c12c928f2cea39343fa8635289e09ec409821100ae5bbcaa0957284b305240ca915283cf213482194eb01e63a04b1b89d329b60e8a0bdc09b007a195c76b84990bc6170c425884d035636647d586150c5e18c4aa18613294a05240bd90eb03ce26ac9848c69289e52f444583c11419079e309814918f25b44726417b807a026c32b8ed71f56184c0a485e31b32550ca5286310c2a170c80381bb02f6230498486b5289e15ec8998415196a0e8a0c1cafb14b2008c51e417b807a026c32b8ed71f56184c0a485e31b32550c30a884b02f62dfc4ef957482f7195c76b8fab0bc63664aa194a50c2a212c42683a31c9a0eb4a278f0b1119026e425884d007a026c462817b03ce18ec32c865d04b217b40c1889100ba4b2c1da886729ce4d4c31786b7037256a212cc84b03560964202961527124e8c6a687f122310966425884d03560964353828b273654942484259a02a22420f3c09b007a2314425884d03ce17b48d6928d2d9e0874203840500ba15dc35686152b3a550a10ed35322a659d412c83a30292050c31a87a32b55079e04d817b109621340d5803d03ce3c3c10e94cb0922404c6ce879904b2560c20393a8892331a42488c9d1bfe294cb03951884b3369cb58421d9096026c0bd884d03ce31a47879449007a224495e8ef11bf632f410e84071339079e04d817b2892212c42681ab007a1a9c44882f903ce101c10e944f1bbe268c59b421d997a25420f3c03d0136212c42686a7070605ec46291532cea05240a1900903ce4d4c03382e92e9d079e3178da703ce182a0bdc03d118a100c1b68c13067e08740bd86590cba57920bdc36d080600f44628ef902f606e42f796cf26a6117210ec2c705820eac23081b91a2105ee1b68403007a2314425884d22a63be47378993037217c48ed8f8d0255026e425884d007a05ec460809b0cb2197410e84d30bda1d242c18871240248ac12c8389023e1a4c983954284b31d24915959b04b1134e10e803d0136197432c863b02f65124425884d0356134c8db956d10e6137c905952489a7087401e809b0cba196431d817b1182212c426874b1356011c83b82e50c0a13bc915941522f2160413084d3054a1ea2277c2e50e96212c426925109de437c2694605a89254941f18d5912c9087601e809b0cb205ec460821d0bda1d242c1887126b6480210ec03d0136) (ReplayFast.packedGroup 6 0x1c243d6884d075a5274506843f068e0cfc1b992e4941b0b14928825f070e011a49ac271109a513c160821910961e8c0fd8cb505511fc656187b11581134e7e58afa887f31ac7858e2b289e134cb2087ff1aba508a1cec229004e0e7421f87370fe2367442f8865266a062c005964d054a46aa269c4d31d5e29ca3f8c525111910fe1ce82810452009c6ce80610356212c21f83e31b72105c203814907520eb45a982a30f5a075410a87051dae38ac269443f8a4a317c152964c873b009c1ce87370e561ce438882291b4e3674426858700c210fc50680c90fe224d43f193971daa4e6a506cb6d2dc600248f091aa926b1fc43d687e31a36003480d90fb1a0e00523f8ceef0a323bb221fcd9d00c2213403f84f52a8e01e45e1818b0196217c2f886b4873b08a40138da71b3a2134030843f00fe13d4aa380791786065420380cb073a17ac5fd443f9b7259d462f8cd30f3a146400687e31dd90e7601382291b4e21346ce8061073a38ac13c807f09ea551c03c8bc307c606540c596e301960eb45a981ab10961eb421f870d097e398c269ceaf161a2ad452c8afb0f0a444221fc1ab1c5608047578a0d15690e761ce8db918be24d49a3439d882e551a13ac14b073a2db2114c02704521cc413a87f1001e004c64384d301021f5c61f817b18a61c1c10a822103a64dc4787842b01f621344618831088a10fc21c887107525d942fb4b438e0a20b259bc0631d9d1fc601382290e62134c3eb821d0e0e184c25c96dc89a708a413a80270e62134a3b1cef50c720a140b8922c8e0338aca728b372c2e45fcb4545058a2e3612114c275168608a4013927d0fe2212c7858d5b0e6e2194a7287010a0a15542e08599166e585cb4586bb0f621d8a380c0270e72212c67187030e0215826add27724fa009c0bd821d042a182c30a8d5b166d36163f08b8899c7213430586131dea0e849224cbd89023c82642c5590aaa339a5a1c229010609d40138b43080632142ac821d0aaa45aa642c229004e1fc430586131dea050c0a5806700fa321424584b908e11fc6013884b0fe12d0e01382750452213404180810856212c3f88c8502962db477a8ed123091fc675a85172d26182a1ced6b71b0908a613a8229073a101c202800a873b009c3f8872b0e7208a45a18013004e21341ce964d03fe019477a8ce29687009c3f8872b0e7208a4013884d073a002cb268e8b23551fc613a802709a736e4203839d909a4222114c275004e08a420384051b721fc4a894229804e08a439b872b0fe253943d182751b6a513c39c8f0f109a07ec5a181490286052c1ce8e6f2a2630040df9643082a55c4387886510ce4acc24c93bd025618547c08e2b1f8e134c65e4b43804e213413a82290fe236d4309860f0a5e3bd4768851d230a11bc4cb86048fe3009c39b872b04ea37ec0a4814b07421fc49199693168537ee01387370e5609d4309860f0a5e1464b498639294605bc5e180790fe31fd43f8422984ea009c6dc884d045136e612c8c0116fe1c226dac2d10fe5283683e8a8a8ec721ec3b14997859a1c3a13ac02704ea1cc45068c3f132d283613a9675004e1cc4506808101061f5c0bd821d18a61c1c25c854f00fa08540e98e690756050c6da88c326a6203c4144db58e624cdc70e884d126928360138731132f265c6da88c32cea009c3988a0d19a630cc77a8f2704b2003425782e70fb2382a4cbc0270e62265c6dacc872c96002a4cbd675004e1cc45068cd31866265c23794c50c261f640a187090c720b0429e85351059334e01a80370e1930ce305860f029209642378036941b59d462f87cd1d3e3bbc0a18bba932f3bd401387310e1a1c1c3ec9225050a052442688cb9da20e9a13ac027141a59d413a88cb010212f42e085c90bd603d41b6833f1096219411092772e4e1c1a465c027141a09d4426884b1196513c4cb91530292544cb26827b043e0e8c1d683cf03fe2e7cab594e4932f009c13a9675109630cc465d675004e36e4b49860b24661d9c7a887f484eb009c506967504ea3bd446580810106212c6da8c851bf605ec39c873705e6334ca848997070a37fe42f845a9bf7004c63b8e69042a4d4c29a8cd31ab712cc9984cd3a89e3114a724c85804e590c63cd277164712e459148cb84ea232c4258b3b9e16513c6e249a387060864171825e919709d40138a0d2cea1494465969318be46ac39b89a291971cac62f879b2d6109d6506802716da232c63c8cd3289e590c4258b3b0c1a050c13a873702f639a41d6956b1ab5124eb458c1c84eb1e8ca2794e50926311473483a304ea019c29f85530a9e1c3a59dc0830ab20874284855519ce1ce49a992070e1d232e5068b6d004e182c30785050292232ca2795131676590c28e884d2c9a087c032884b03fe4b9c642873901362e1c3d6905b093250dc7988dfb1612473457d4dfb9bf647342cc4dfb95d649345684b3ba0fe4acc1e783a2941b009c4258a0d167659d4b4992771bfe020425e8eb50b8217246fd85eb01ea21946724dff804e2834b3a884b24ee2cecb498db91bf621348448ed124fe544a6fdcef52c864ef4238852f0c7259848084db9acea14948d58d99801a002c3fa4b3b96da182c3078b3b097a334c2ac951719ce1fd259dcb6d0c1e21340a181491676544c83f83a3293a5934619d3bd0b8221944ce4b3b8c1e)) (q (ReplayFast.packedGroup 6 0x4e8c31190fb18390e7e39587570e72593c2ab855f1d6a5c5c11287771dfe2de4201836d073e37fa380cd071b72096433d84bb0b72560479d884b0eae002a304c027109a195c32c86090e721cac39b87571e1e32dc947939b27aa1bc2304c6591b72096444686591c3a37ea18fc027128e1cac39b8739289e09d4114884d063e217c43386090106593c32c866904425394622920707c61c02304d5132c9a1e24a73431f804e251c39587a3063e1cdc39c944f04ea08a466f94e50c12590c0a58e5b0cd2544c622934a9cb75394a27867b1e3a3114b2793ad044918260088b23001a18249de867a99bf009c4a387390e5621340fd87a30e6e09d411486570cb2544c202962119be590c25f965f1855337eaa18275004e08a432c9513128e1cac3d1831f00221824381846f04ea009c11486592a26101432b89470e561cdc39c8f0f0c764b6c0d586f11c56317c88d8cf726991826202965f08e218242868fb4928f009c1148d071b72544c1ce83a3289e0eb442594cc84eb08a401382750e62341c4a38013190e002c32e814903323a84b1a884d1da22cdc66f4947804e08a413a87311a0e21344a387cd1f622c94a0d81431cb619747864e8194f63ac42d64e5b9b7238749a04947804e08a413a894700fe05240cc8e4c928f1cc44268d071b72251c66980091b4f0e7461549478e62341c6dc8011001a3a2c3ec839d1b0a230442589471055341e2ad855f0e0d265e5868afb0e3e2b1a21fcad328fe16b213ac275045218ec013884d132e212c21f873910ce341c3368149033249acb1a8f2a9a0f009c1148275109a265c425843f0e6e1ce40d5863b0016593413d87570f120e8c7408f2729ca215c8308a80887f10fc03f8149033258d43f98490887f36e4005964d04f61d5ca64843e932f009c42682750452369c38887390e563c6c4cb87571a0e052477880790a323d94b49876f063e1bfc5a74d078012003468349979e36009c6d3872b0452513c78587a3063e0a6401387370e723c3c4268275045219eca8989970b724ef42df814b0156219cae9934b02da04a40654997804e09d4114965f132e30ac03d84710c12396a78dc0271b4e1cac39c871104ea08a478d8f310eaf46ac3f1827f0eee18243ab934a9e63197437180091a0f346c67c901b002a1eb487d8d069e3708a432e8657004e369c3958739109a09d431d95131e361c0c7958867082a0cfa795d44f1c565334a5f8f2714de29cc5368a5f0bea28fa793d44f1e162cb4aca8ab49e37369c013872b0f460c7c13a82292cbe265c61596391e35265e6da89969e373c2ca278e5b9cb60e9a745c67b277a09626d3cda704ea08a40138e8b1e3619ec12c8db92b024ef278dce8b1b4e009c426822902923c360cc8ef119a614647b28ef99da20e92778c1970332584276ac88b0f0a52fa767c67b27160962745cda704ea08a4013899d1d1601fc78e839d1b7230ac9de4e8b804e09d411482992a253936b6083aa9b4f009c13a82290cba09646dc8dfb1c3a212c6d34e1d8fc609fc3bb8c2b0a3200da6fdc65d0dc637160048cd29b4f009c13a82290cba36e4a89839d289e59426c2c2c505821c22302cafb237e2b1a1cec2c705961c2213ac0270452157c2ad8f792c9e020c04082750a0a0884215860484eb009c42682290ab6157c7bc87070aae1964041808110ca09d475a8eed2d2614ecb448b23253109d63348659010602043d1831f16463c6cb448ef51da20a1491642298452009c13a839d0e6223043eb857b043a20c441482a12e35356e5968fc88c0b39a41d68f0b0c0933fe08f804498bf2bdc51c8a5500462b0a59dce2b112d0e7613a822918be0e74305854d25690e7613a80270452212c1ce8b3a99e312f476b4ce3932623142f68501235a011262fc229004e09d41ce944f043a182c30a8c33909639b24b2d68119f91b5e36b830d10910e7628b87e12e3909d61148027073a1cc462f82750026321c0058149255909d61148027073a1cc462f827519a64a446198ce3298a11bc4b24ce38e6201fc1388db9074525966198027073a1cc41148c5f04ea2834426870704b21c343d687d902920e941f18417044a38ac4d58eaf12c930ce013839d0e6208a462f827518661854a278cb498bf1f346ce8b2584f21e643b844418026003c03f84070fe61102302d44f111110fe0e781d10e1236d41d1439d887e004c114839d289e009c426884b1e164ab40a4964d0c0a1ce439b81ff00ca161c6e292b4926b33fc678460580264ab40a4800b043e09ecb26884b109a26746dc8491058a0e8c30282a3118a264c0ff838304ca21c427480468c0b004c59b851d0c16184c3188149164910fe114839d004e10fc39587a30e72213413a81fb2c86283449a929100ca58841e7951302925a1c3024a0da77a3b5a49ac935087d181613a96430e721cac42681fb0f46184c307846f2a8618141389571074d24d662f8027109a1cdc39c8f0f073a08a442f886510ce4cd449a8a0d1cde5aecb484a0da2a64d2c0c59512926b24d4506915298bf009c39b8229109a2cdc2c383ad073a513c89a92b4941b0cfca3d8149196d24d66da8415031633e221fc39d0452009c4ce884d04ea4ef401b8c3308de12bc30a862f2a86531403f8db9126a212c3d1843f118a58849a9906f03f510fe114954304e218c430a83a3004e) (q (ReplayFast.packedGroup 6 0x3d425bad0eb19d64cb4675866b0ada106c5808ad516162c1ca3c8b110c762dd2675d0eb109e33aa758d4272e1533ae33590e7153e33aca1388d11d1533ae5838af90d762b542c68883162218ec6758a891fd23ac2878c4991f0543ae5838b0b14e24d3c5594b758b1a342425284a7143226547df8b75168d439e3f590e69e371cec78d50e78836234445550e199da2b2a86ec8bd115141de83b8612a1873ccc5388af92d56295a844c36f0086221211fc9e9047e2792843c78514dd41fe0f9825ea0ef155423792ac9d9b0e04766414d80c6143403c814ca0df41fc8d05007a00e2a62830c4af08e1417602284fca0b71cec12f505788221f9c4574d799af253a2821d2330c16183c288813d1d3e565a80ec3650681208eb9288229d530ba4754501585d607c41334d018ac63402808c7dd223d2dd6066820116ea0d1c544500985d6099c152882ca00f0edc5354ff3828e4ab27e5c4bd0e0d3f1e2098cf89f6722cc4918db89f1b22cc7c6841f04364d042aa870a9f1b3d4421142a98e3e2be2121c2e908b2090c1544f87917a44b27a8c7eb23a52c8e591800c9e8f08743054da9835a36a279dc58510593cce583877f15f13cc610c93e89e5712bc27c4f27a64e1474956806325bd3c6e10c870a9e1b22cc0c892ad0c263bc623787069da301fc4598191255a184c009846f22d5248e3f489229d9f1f545be4dff9bfe2ac2758c41f2b153a2e20f935885130a24a1a4e5b86ae288271dc615256138c633786710019387638c8d509bff2c14ab18a6e87d70fac86b90dc9bf71c8490c4bcba3ee48945e54dc59b06523a6d3c66f180d337e207836d06810fce39883f2994b22e4338913a990f341c10e861298f31f8c8e94c458fc25c52615c4bf04b12c8610d8371129f3e8c719493594ba2a3453a923d144d232e5468a9d148638ec54d486d951e2a743928a428ec7087423782588a0b1ce410d837101661c345bf8e3289231f8c3bb44418c26182c0b2972a837f08a40df8671083a592a0dfc229004e06fc39888b528ca5a341f9c7d5268106fe114802707e61d5c0df832508321414248801102961d8c1d2866f1b2a4db45ac83670881141620c842704423d5c4ff870910da22aa248c22907e606fc20c8325004e1244590866f1b2a4db4436935889230fcc0df83250452009c4a7866f1b2a1fac97b43f38452009c45c8409220e4d648a5905d235219bc857800b00120054907897e837f08a401385050cd619bc0df873709220fcc004841b29a11246009800b097e1fac7a343f38452141433580fb004e06fc39b87391e1e1cac388866f0c761d5c248841b16b24d64435886d109a520c79183f31e163a0ca5f91bf126a291c0f08a608923003465b9615271e005401b909f237e25fa0dfc2290a0a19bc0138491037e002420d8da68923002ca5887eb092106fe42581be90df106c9ac41bf8eae08a4282866b188a03ec337802718561fac20d8b5900f61c1c455846f0e120e7442682191e1e21bc0df8c7890df232c30841bf828639bc0df90e710dd31e678583f3035621d4a154c4584521414337802718561fac03d84af0e0d30ae0068cd28a0b1d5c114802713c61d8c2828b210016217c6034b79a67a2aaa590c0270e6e1cac3ab8763004e08a44f18b21001a42bc67c9615271e00543d687df1dee25fa590c02718f201f23b1c0270452278c007814b16da002430985170a121d8a4f1c41b25c11416425884d129e002c01382290fd21c1c25e80fb02f608546298505043a278c603486f90de04820dfc1431cde06fc09149e39e163c3c43088630c16520c30a8ca507e5253e114802719a6251c6dc92e10019251e3f484b90e0d1d5e11480272bb222dc32d914b1152301c20d87ad29624a8c006800912fe00543be87570e721cac80d8e312a891d5e114914b004e196c45b8c07083652c40068dc488832cdc7688b20863f259c54042758ef64442114c22908821974013831f0e6209d43368e7d0332052403f92f30eae1f34b1a916c8eaf009c13a831f088201fc114865d0cda05240cc87311cfa4bcc3ab8e2b1a0e18eca27888d09220eac3d681d30e1a12fcb1188952235223603f8e4c8eaf1cc400982250e121f347264441804e08a418f87311a0e1104304cc870015110613a8027063e1cc446182291a0e0964220867b0b7221c41b6884b096a278c25d8db9109a3b3c6d3894e8883341c220800b1bf511063ec82e718ea39fc34b945c863f08a418f81990292009c13a818d00fe110439c90c510be219cba14441909608a418f866d04ea4bcc71584410cba020431d8609111a12fc2378f650c2a3bd4ba6876f0f5a1d5a446c229063e197433686091f0209d49798e2b033205242209635004e065c31d87070f5a223403c8c2b01561db40568f650c2a4b3c6768ad6911b146423887011ec91826114831f0cda09d49798e2b0332052422096350cba065c31d860900f202acb5890c5015a14445bc8f650ede18543d692cf15ae51346764757a59e2b5c5788b0d1a6e2b1a380c539092d1826220851904520c7c013827503323d9425784710a725ac2220c229063e06640a4866d00fe09d40138e4d00fe02043f9801308824434248439f852a0a1218fc275063e08a401386090e021cac3ab839f0a0a002a1cfc027045209d418f86090e021cac3ab839f215e) (ReplayFast.packedGroup 6 0x2acc6228b0704ea22ec5858a9b16ca53a28d1c6151c19053613a865b0299461613a865b2e4619c468d4597975e17942cb510d8f021e0c474506f883222b27dec2750cb63ef2814c4bd214610646f7497f801a0024005897e9edf1e2c7b74b659d060eb45b24fbd88324dac2ac855d2ac257f2768c3af1f7a57fa54dc2750cb62a6c8148ef71f0e51e47688f3d160e2b545808a89153e1634acc5029883e22b27c3c44317fd3bde3f588a89da32a6c13a865b083622b254dc275117622fc5838b0b15661df4622827511762c2c54d8b069c0709d432d860f20ee1a742e04def84ea196c5d797210b81311691c8a9e953709d432d8d811d0618541d6906e94db06b4b7946718ce237ba491c7dd2df1203e8868ad285ef3e6c514427594da212c13a4289aef6297213aca6d04ea009c14487df115222e472c8ecf037e3e1c40790ed25060bdc30785c3124621ac38442f794da06fc7c38275004e0a2472c87df115222e4767880f21da0bdc39b87090c1e248e77a96931fda1dc2407cb350a2e3ad44078c4485ef29b413a802705121f7c45481bf1cb2514417b84bf10be1c1a144ca6d10960a2217bc1bf004e369c45c8922851329b401382750512380c17b87d520761eb465281bf1dee2a6a701ca6d004e3b4439b81bf0512329413a9029115a108445487d51e163e340c883e32a4e49f483b84fd26621c34021884d0402380c9578d13035641f49064ed1851209d481488ad03223b4430a860e9da329b40138275205222a43ea81bf1da2461289cce6f024940a653688b51e160a2465281bf2efe3de27c6cf3d28513c3623784be9def40a478592389da33cf489c42f79166108404080271da23c32144c28914da06fc0138f8704ea301c0a6c00d00160532144ca6d037e3e1c77b88b90846228c45a802704ea49dc59191a30c2a182c1448c85292d053600492ad029a4a02144c7a3037e183c305814d00fa14240a0806705ee21341ed828885ef06fc01387391f190a2617b8288829b00240a6851ca34729b40df8f3d116a468c7858a6d141e06aa8d1ca9d1aba2a5a77bca6d004e3e1c13a88ad116622d43d687e91dee0024006800b23431cdc66951859f022b2c5948cfca1d343a45524a6d95de188c5368a9f23464614577862314da2a7c43c91a0a34729b454f8aef0c4621e44278cb314e146865858d5d15f14616ad7960280bf471402f516d99424d223d0c7a1105945ae39487069c934ca4a7f8e48a2a303a48a84fad9f5a2ba2784c195032241dc5d74a9b952a2a6c54e8f09152d36660048d9889e7419c27991ec9f8f39643ef8fc699d7074c1124b359cb21f7c2108cf894db29b47c382751af21f9428b8b350c263bd40a1954e94db33ac5365153a46e073c11651399e1633ba86ec7d521b944d63118d7e9f1b22cc2108f8d16692d960a48b648c4318844725133852e0a12878c421292e4f3ca774b8b962a086c87393c71715439e10d93e8a03b039c80e50d1805e00ac8e589bc9def002477b4fe9842a05ea788cb0b1e22295a154cb0b05522b127d9cac509022be2594cb2915cd3bde857800d00164e3cb0a897f1dee00527c3cf87004e09d40df8fb29ef33de454a4fb380fe1fac97088a9083e104442f8fb29f0f09d45778f87082256bc4598b0b0fce50f27c3cab315de188c13a8f8708365ad27c3c8ad11661f744684959802225627bccaeb155259ec5734e31952a29fc1f28aa892b312b44ac4de783e6019a337d27927c909d6337867104ea38c465b8009001600dc6f3802707e6427c00a897f2b9e3602714c72b04b1379e13a8de68cd71f3c86842758cd609d45ac87e71f0e009c7f491a911723de47148f8121ce1cdc1ce8771109a1de48d14f79804e3fa48d487e70446217c3844e2984ea3e1c0138fe9235222e45ac866b26ee18ec335866f0ce209d45ac87e71f0e009c7f495e1235222e4714887922662aa45588a770c4621748788f791aba2aaa899d1332c2e35ba899c027223e3ea48994dcf8056373a899ca7f0b562932714ca95152257b471490f1153a096439b8d37151d447e39c8c789fd3009c3f386710cde19ac16682c91b72427c3bb873725813e1e13a8b590cd615b413a8fe916b23e1c5778b0b0c462a7c43c8d71110e416e3c293489fd309d45ac967084eb09d47f48027117244b27f4c27519d756bca1f4cc788b611849a99195054e05a41ef4b7586ea0b8c10c905a84eb09d43ee8a6d004e3974af04a6d960e2bbc5598875227229c442792ed15f1220e5a68a3a84eb19ac5ba8027037e212c663866b16ea009c4258883037e213413a8a6d15e909d67f4871119d61fac13a4f539ea62aaa7f4ca9719d61c84521488396ea212c0df80270cd6220c663d47f15a62c145588af7153a1aec88f8fe9198e2a1a88fcaf714de33ac7af8a54a21b2174543488396ea06fc013888315ea2134536ca9b155e1fac5368f5f1ea2294a441cb75037e009c335884d1105439e54a85cd1521220e3f590e70e6e447c6758275a5ee4abc88691351106298c5668a49075e09d2441c3e51106163442e91330d761c244b58a68a26b2a0452d8f5f148144ce42e8848a23f297454b86bb0ef633ac94586d2a1cf33ac873911194c22af45518a8f1ebe291a873d0e7237e59ac534510dad92297a873d1bf152d3fa61b3936c9ea308640594ceb8e72))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec1c0804327ee04442f785f3090e137429d85390066311407180a909da0c8c6cc928f02f61c1c12087d7295513b61ee873b075a0f346248265043210b423088c9272a13b2624c2ef0c2238725dfc1f50e76043c2f7838100722efc1919237075a0f34177884f1c392efe2f981f50e760e0402193f70bde31241718241177d312639d826504323124209819727223964a1f4c499eae314a5dfd343251e03848b0807883eb07d41c085f3021e04444278bbf18920c8c0eb8e82989322f449d4bbf83ea0e0442781110bde17cc62481d71c923a0c17788bd18ba43345df841318013a0e5808b0b0fde2be2724c0390e9a380e5858ae315f24fac5774c4983ea17cc2f78c490e9a380a70ed2892b75380e01c830b1bde416c5854def95c6371e7308aee98930e048ca81f50bd2010c91b826305c610e42288c4901ce038c10995e509b212ac9fd4c49845a003c78988ac83eb213c2f994c702220e0402182ef0e9a433491b81cf1b4e46540f481f50be6371c0198487298e010c3a6857f189213f26e3c1f50be60e0402180e3298e1d342bf8c4903d207d427e853b298e0bbc4168265059e08b26d3cd9904ca116419e822c9b33020c03f82e304ca300422c4d798702010c755850109fe06cc2998cf9a32a4fbc0334c498702010c67c80e5096212b4074803318924a3a67cc381008633e41329237039e329476e80e3042e4a3c2558ce8994b08b4041807f194933e642682ef109e531a674c03301f6333e0f4821304c53296263801101f5311607081ad1cd52d96719821b1f452d662a9855f0d692cd618581aa96370bc415f82c30745262e2c78ae4914303949de870e8d8f2bec5868ae52636186c6ae469d8b8603a46cc46718ce221c4114884b154206ac57d88790d3a23144608ab5165e2c3234ec1ab0452403c550467186fa29cc1b88a8b05f20e1c51e838322e22ad232dc3c11a5116e630d8d0a8b572284451819a8b2f00e433485b9133909d601c827485af3a8467c42758cd212d44ce414dae0a2bea01cc14d007209d432d88b7004e369c77b8ecf037e57648a582d70ce24614878897f26564c520a6c03904ea196c45b80271b4e3bdcaec81bf194a053223dca7714520c0487442d784ea00e40df865b004e57648a588b71dee43b476791a30c1d00e613a865b08f600e43f28b1b153e22a445f8b35156500e62cb82750cb611ec6d78b6515aa518c45488ad15661f9c3e794e9083a108454f803915120b5c538459784ea2d6454f88bf117611ec32d85970d3a1b1c01c8a71109e2acc1d8887921262c2a2cbc27516b22a7c45f8ab308f62a241808c4529d216acaed898b0b2e03340748ccf19270d4c51d498b84ea22ec5ac88bf0b56196c62294e9153e2a245598ad5007229c416b88b321da183c45f960485af05d458587ad109e2be458982d701472c045858a1913b2265457c8b130f0a028a2d5cc4504ea2d6445f847b0cb6396487692830b56262c5fd45ab84ea2d6454f88bf156622ec5858a8908f60f943ef85ab14ae311432d8e5921da5144a748ad5284e324c51d8ce90e12080410a907d1dde5c045384ce988f609d45ac865b1cb22a7c43c88bb16161cbc57c8d5d0c2a5b9a622c27516b22a7c45f8ab308f61f9c32d88b3121a528a5acc47b16b235e25d7c7991dfa20aa5b2c2750cb62ffc7c38d99032a06445fd8baf0c2617847d54b35a4721de475f4b1b8a2e1f9413a865b17123674309969b2db92a6e00697388d8f09d432d86c70d3a165c0798d988d8f1f9cb96469d9cb2107c59a459784ea196c5fd8baf0bc21a7491984c088f711ec5b285972d1a2c2a2cbcb6508f6369c04082750cb61fe43638bff1152495cab285590aba41bc2cb46c7960e11ec3be82750cb61b1cb91906f188a2aca363ca8915aa16345b2847b1b4e51e4583887516021b043638b1b153d1b1e23d82750cb61b1c8af8ab28d8f2c1c5b2847b1b4e51e456a8b010d8e0be45388303060a2d9423d87f9160e369ca3c8ad510ea2c0450c89d9132a33a223dcb65160e09d445d88bf16162acc3be847b15363ef46224a9b88f6380c583827511762c2c45f8b650102196c724814b1bde40a424c84b11602576c70e8ac488f72c1c13a88bb16161df445f8ab308f62c043d78a9b2366295a54dcdc7151209d458388bb16161df445f8ab316ca020454d934f1b0248e45388615153e0d8cb4496ff2a01371e4ca8a19160e09d445d8b0b117e2acc56a847b160251e436382f914e20c0c182887513b233a67418f6f1aae0f0c47288d5094a4cb46a846c78d8216348ab447b960e09d445d8b0b0efa22fc5598b650cb61fa4459847b0832311223dc47b16ca09d432d88bb16162c1c6e38f4688f7509c5448ad51e121b1c17c8305060609d445f8ab311762c2c5838875143227644ca8e831ede355c1e188e900024d24388877d08f63c82363cb0710ea33a436386c904ea22fc5598a8914ae0d44583887511762c2c5b28541143227644ca8e831ede355c1e188e911ca000406c90ba9e131c4413a8b0711762c2c3be872f0e762be47d98f2096cb2a6c13a865b29d22d948db8f0917fd46de54d94e916ca50b454f867115120c0479e942715aa163458391b71c1e2c028dbca9b29d22d94a168a9f1e7a2c1c13a865b115252043ea8ab326e62c2a5b2cb0704ea22ec585877d117e) (ReplayFast.packedGroup 6 0xc2f985e9049a17bc051838108ae02b44278e6b035a114c26380fb05de433421d80ab09da0544609858903e913b60a5856c81f7213c00185f301f6213c00185f30bde380a229c84f000617cc2f78453098f1d3406e8e0288a7028c1c08457015a39ac0d6824d19f2010c42780030be6131c0eb81e908a6099417782e3162612ac4a6894b00fa43ec5c844ab890e12ac006445381460e0422b80ad1cd606b41268cf9008600d42438453180212ae25584ec88a700d400185f30bde028c1c08457015a39ac0d684c7048210ec229824d19f217a45e2845b03ea23241678f1d01c215fc416846f0ef21e5c29e860b289e4a244434453800617a42f780a3183e07d404182cf059a02a4459443b88ae02b4263824101460e0473581ad049a33e442780030be617a42f7843b08a62f140fa8083059e02a473f87f4898f028c1c08e6b0646113c91b4457800617a42f785f30b962b5466c8aee849b028c1c080c5036639aa0fac3810086454c13240fb8072531a070c38100864054033838100860bbc2bf90cd09fa121c01a400381460e04021812718b2131c76680ad018606b407081f501f6093422b87a30ae200e400180dd09fd1e8e22b81f501463b340d6804307021cec4278ebf001a374a2b8c7a309ff480427f80ef0a66405403344578146010c1c081270186038476681ad03ea03ec12680ad098e316401b84af08de15c422b87a38e9e317222bc0a31d9a010c1c08127018607d40d680fb006e12bc006907908ad15c601c800301ba182c93d9200849b171c256944683eb03840518c410f46010c1c080a3024e030c2638c59049a00e400180dd03ea2d1c17480670ae2140c24694c6968f1e8c051804318b20e0409380390006037406184c704ca48dc0e7803503e212ac9fd80668f47131c021873b096614042b880670cef07c41749236849b0c2c0d580a300860e0409380ad18b231720fac38100860bbc2bc8265246e14040e784ab0069038602180e11eaa156c2a887110e8e1d3439d874f09f611cca9b410d8ad62b82070c0a31d9a06b40218381024e030c62c80a901f6422c02180a31d9a06b462c80e081f707a49e6800a81c31714054c677007219ea051c0e1021a028c07480e503ea03ec3a780dd0152131c0a780eb0702010c12687a305c60b3412e93c303d2019c01984870a1e59fa3d1d28f085a12c41e683a904f20a040338033090e3b22126c41124a64a3a086c0e1015203ec3a781f501461d1c07480e50e9a0e0402187a3021a093401945218ce61702086c0a9098e028c07581f501f61d3c06e87470086004c256810d09f6121c8ca806703e24f0cab8822c898f0e0406281b31d550436a6184710a56153428f40e1814603a407280a90702010c07084c7095a13ec9fc810c821f2c2c5808b47160d04360548381021a3aac0d98cf8821b0e04062810d021d131e01981e9279a4a3c25884fb0aa24922070c0a301d203940fa80fb0e9e1d343a380a90702010c263810d036603849478cf9090e00cc0f493cc89c74f0c03344c7814603ec3a3874f03ea03a43a680a90702010c75580c5021e121c052824d83d24f3494780e1a4a6531a051c3810146039c07080c5021a131c12685770afa4a3c205810e849b02a407d80a3098e1d3c3a6874703ea531c6fe840f0cca0932263c1f501f61d3ca3c80dd019a1482070c1f501f61d3ca3c80dd015203341c080e11d55028e0fa80fb0e9e51e406e80a9019a0e0402180a3240603860dc852081bb00e406e40a381f61d3c3a3874d03ea02a41c08043010201fc07081ad032e3aac05680c50146138c263846f194a33a46fe94c699d333a4a62863299d32c4430a847f177e1672652c1970d5e579c62ecb1118b9028e0ca810f0e9e51e406680a3014a121c27d857d0a6a14acaf385219622311a051c195021e065c3a7874728f21d3406680130a422c4405184fb24f214d4af38c47988e2bba62ecbbf25121672623cae31b0e2b52051c013032e0654a0983dd18ee579c05183ad079a3872051d4c703d2004c0ba8459049622cc1d281d50f5a2a7c56a8eeb1c3a0ee40514bbf8b1e163456445218afa13ec63b86ae81f707d4054804301f60204074884f0a42004c853452181520e0407d81ad1d5607d4073804308af0c84aa440fb83ea02a41c0804301f63aac6bc884f109a148494784b11eaa12ac2ae8ce9001e038c116826505de115c22287f5915e531a290c0a91af207d41c0804305c648dc13281e9042e329407284ad0b7e1fd207dc1f501520e0402180c3018a043462380a5177e13fc25584ad251e03ec1718520988f004c0f4884f188e002c67484b11ba52efe0528487232a019c1748da683eb02a41c080430e763afc0fa928f096635e428080c30aa6304460280fa83eb1cec1c0804327ee02a40708195035a01e475584af018a140427f8533021f465440d806681530e0402181f50e764fdc05480811c923a0c8ca40a980860e040fa873b1d7e2efc08781110bd217bc2f9928f096602a48ca8eef18ba0c8a777d1950e763afc94784b3109e322c07d8011092a118c27e8579119102a60fa873b008602a46244ebf84320b8c1324e8381c201e425793fa9c93043c0fa873b0702010c9fb81110646366494780e1032a01e422c84af18bb09043864c49896613b62b884fc8153043c0fa884f177e)) (q (ReplayFast.packedGroup 6 0x2c00680090d2200545de80271406185c43b8d5d197113661b6840f06890686005800d0012136483085eb21224a3c65b8b9b204a02ec2f190af0bce4e3c807836d06e2346c80d81a118d91a464b4869122324e24005800d001200dc0188b99271e424c8578cc30be62edc8484cc380160034004803700622e649c78749205125a65cc938f0e92002c0068009006e00c44b44bb799864e8c01c831914052e66005800d00122edc39880271406212c4a5858f17312ede005800d0012212c4a58481201e2edc501858f133d422e4269024976f002c0068009006e32dc386802697331204807899f8c36166a4b4c5e72051236e30d8d0290271d2c5db4691801a002c004869106da1362348c00b001a002446d896906e24a3c65b8b9b204a422c84880bb1a360d6401b80310d224e244098027133e424c2f386790b81267e80d928f196e2e6c812938f12a632e2409d01b204a4244005800d001202ec01b8cb7133e2e644a58953271d1a46005800d0012236c8459091251e32dc5cd9025006e1a4439888128d2316949d180271406192c34880bb201e33b2348c0271406002c0068009201e00dc0188617215e1a44849c5ed2125236e9478cb71736409468d908b212200340058009116a5c1c46d903d127d422e006800b00120dcc26c4dd1869637424bfd16912fd403ea7485cb00160034004803121164e242e89091201e2134a71500f801600240068031006e172ca74908b2712173485785cf271e424c00a85d12122403c1a4838506e60dfc1c38d1b2232409480d82d9214e1d0c39b894b1a9a352e0f08d4aa14f53a4005800d0012422c9c48031006e172c2e79029271d31363258c4ca1271d24867508b8b964186006800b29e5416e2c184faa01f53a4807938f0b96002c0068009006e00c438890299096374a807d00f1a9a1c5465c4bbd801a00245de500f801232dc005800d006e1c443864fff8f3a4b125fac5e117e93f8e0b886368a6714cc29c86b29b0f382c6c3939281cb03a407286090065359e5988d850fb2359a7f0c5bf032e09627dec5e71f3f12d439b8f878b82341c12c81970b893d1e05c859c9e3b18fc69c4f13a5124c6c6ae4f09a6461c3277ecfdb1fea03a49ca4eef962a12ec10d872f02f6439c97c8cd3084e4ba4b0d4eeba40202047aa81bb8d5a1ad40b581ba9d9315742804ebf918a17b48d64e83807229f45538ae115be1f3c8bd4e49940200e450e4e1d8c8218f4545803914f937562b491089b4f192cab74d878b0a01941784d79a5a21c1a6a0d30b0edd33a6568877f08a533462359130994b2ca427f859a992f16345654c8b9fc600e45df4c7589024ff2637c3a9074606448bc4c4587c60e8c6204b43897e4dc40418b4298833f8498295a0983f2b6c3bf8ade979b3c0c5644b918d764baa5a3ca7d07da2a9a5a1c7d727252d0679288949663361463a499fa2d61f5c71449998cc63ffa4cbc857112d253607381a9018a04823faca0f2ba222223d1d0c524da0e92363d5952216215c5438a7714ea1ec464b46779662568444b4621ac822ac45378cbf150d0c6606b885d0baa361a0f1c0cd0249076e58784c9029a2bec36387f50cee2bc418c81e103b6078c52c874b1a8228744ee89991fc6163c7cf8ae50ce217ac51e80bb1a661894310431995f613240a686c70cee2bc43d18b930e2231bc52c8d41108e3f8c2c78ae5037e19c455085eb147a0edc18c47a39086350233bc7f50992053457d830b0f4619dc55a8b030d4e1cc44c981828feb1b1c264814d15f628744ee8999161a265c66887850da21b6442186bf0d7a078c5a0859e8d8f13243fa89970d8d1fd62ee8a3d0bb22bc4264814d15f61e8c33b8ab516061cc44c946c78b9613240a68afb161a36b43c28b031a46296439c86710d8d1e8e1e084c9029a2bec21787a3135629641ab81e118de42dc5c947a3947a375405d85dd179919de37586b90e2a009c5c98ae503c2163c52c89ab147a162605d85dd0b3d15c639b8743160615b685e8afa894312742508b1e89ff52dc55d85dd146113b67ca83430682198c32f8c00888f2bfc2238a870b2a06ac43b908c888f18f42e68387088e0d0406684ec888f17341b9863d0cfe115c57f89b709da2b0c0668e730be6398c0c5844724e113b642c8fbe898f0eb46bd44578e722c82229ca9124722a9221dc21d0a3905867f68160852f065c054424dac3a57ea121c26504c60ba40fe40fb98222c542068b7e81c312bc24484fc8147010c1c08ebf00060bbca009237196e06b40518061054a0a5c15181f30486118cb8981950242032499080e10e0a138480440e189fa205479f40a38086000c1778381280248dc10a80a3035a322c75f806703fa0384a4884af091213f407d8a6d08c606540b6812081f720549f840e18702030462240a380c601942bf81fd091a1e945a184fc80070e0402180a3049a03ec39d8ebf27ee10ec033800305de500491b8453196e06b409080c301c212bca4844538afe31243eb853b1059000e126843b00ce010c07d873b07023afc22980c3188a00246248539000617bc259884f0cde17cc683860b1c05114e126843b00ce03ec1c080430e764fdc00185f308ae114c257899e88af121c4cf445381f60e04021873b27ee000c2f9899f0006010c07d873b0bde213c3379060887703ec39d867681f7) (ReplayFast.packedGroup 6 0x190c3b3876901860c842388079042a07520a8c407074501f61ba832300fa06b40a8824504a31f843f1800c82a301f40d681b906ea403c67c85311fde4cccba6966f02a2020c25c855b00f23b2c4268e0282a359bc1ba800d21161f8c1718219223e124413f845b119200e472c815101524ef445080aa80fb0dd48078cf90a620c8c7f793332e9a000c321902505c6094c12082510e121c340bd812102561eb43ef807b001a579c2de8e2b214e263c03e502586ea59bc22c9025109a418484580830fc21ddc98984092d12429e98d9090848b1c1c122870ea1232c2c57c8d951ab9422e81a8491001941860c89700a04b0dd422c83e32cde01e4426847109724ef403d9427206a1ddc3d68b7f080e1f7c78b9024a06b4c4c1649029880e0032812c897161d406e44a8b0e80fb4c6c5a0807ca01f018c03083d9018a502c3d5411588b2045412e424b8432092c6d4800c9feb3fd4807845b05c60904384817b0fe5403e0c5952b1b713fd6231845d0482479c3844fb78b92170c25a85fc9bc706646f14f4d8f622c2a69bc73505de097a03dd39d271901e603c807a80fb3c945868ac715e23d3469b8ad680f701f403d800c9f3b1d9c3834f978f9a1e5c416852b0edd3bee3cb858110513ad69a9840708bd38a60dc85ef1d99375610d873520a5374e1c285eb10e1369e2f580eb0b8a3e5c2e14d958c362b8a6a6c7d90fae003268dc6b30d62160c2fd4d0fa06a17224e5c9cb2bee2c72669cbd50a2e19a430581650fc23ad44ef97092e992e163eb88bd1b5e024c2ab964f26ba2e12661c4b31e7d32e601c8ac8996f1aec35c8a372bb228d2636ca2d14922adc0118acc98b31cd41124be395b61c845254bbd95c229bc8cf8aec976f22fc89642f3852a0bca5cdc3651f1d280e3ea8ff4935f22ec33088ae802b17bc0218014934f2ad401c8aa69307439c777821b162a2dfc0ca834292ff19d4339800c92d300ac016805913590af644a82bd1131252e398873902b925161c08be2927f0034332925e927b02ec61d49398c963422494c379122f2314438489d958628e47398a5491371084006486b90d61dec522486b875e343cac6477b86162aac0f097308eaf192c4db46f390921ae4b0c4691a9fe22ac2af88ac89b3120451543eb913a20d444d43e9808624e21dfca85237e2a02199cabd0ef62b02182c62b0f0230720e4c03b0a45017661287c70a921bea01bc403068d00c615082f4802b160c3a68500801b0024a74400b85de1d3471c4009835606849c4805d274621540058009001a1a4400a928f196e00c44d389831d6e0d1a018c0371a3606849c4805d27460fb40188be1140500c6004800b001a1a4443590af006200dc02e93a303424e2442a875702ba24fa018c6f322320c2c43590af001600240068031251e072484883870be2520a0e4c05d274600dc68d83ed0342336c9c4405d90d642bc01c8a0300ba17c484881c921150176006800b001201744a281ab001a002c0048031251e0c2c18289af21210c1601c8a03039306842dc938880bb00dc68d800b001200349478cb700ba269c6ca8b9b127e40947af8cb880bb002c004800d0d22005402e8d4d0e3606849c48859006e346c43590af116e24a448b82070392036406d884d204a41f41f183e911561eb418290d70d8a44aa182c8590df5072602e8d4d006e346c0058009001a1a4400a871b03424e2416c8039140616548078929122e081c1a88859046e0cc419981c9060a0fa41f5405d92d206aa01bc86b215e136402e884d204a00dc1df873912790efe4258d4d109a40940058009001a1a4400a894b077e3afc85e901a877f003400580091a9a213401b81a1271200e450185950d2200c49478cb7271e1d4c2518c59077e424476f9118806f2314005800d001200dc018899310e20e0c4258dd3273501760058009001a1a4402e8cd3109658a202ec4d910ce1a44006800b001200c4426884b00ba538c39b873927351366432886b215e17b42f8928f196e2edc26c897e976f003400580092746334c0d09389001600340048691002a35340138a03173321f46d3497f834200340058009006232dc42693a910960e0c121493d92d2406a435c86b271e19fc348800b001a002401b8031173203bc49e80391406002c006800910d64e3c30b85f3212206849c4863d0b2a403c9478cb712fd2e66435938f0e8624f401c867f0d220034005800914063bec43b90fb110d25fe8798f9b12fd24f6435938f001600240068691002a4e8c8d08d4d0f660024005800d10d64e3c8d08d4d03424e249d188550c821bac44a800d0016002443e8027127925fe4d38b9b204925a6006800b001200dc714894b0d22005465b909f12fd21ae0058009001a1a4400a856903424e24953893d007208a49d1893f0c8221544c196de8343002c004800d0d220054807803720c2179c2f585e3271e4244857856912d21c440d08e290e72252c80d84811f6d068683089690bc642bc0058009001a179c9c7900f004e280c2c78617034225143a28d031295068683085eb2122179c9c785e3215e002c0068009004e280c30b8691002a3e7400690610bc6002c00486911a9a179c8078015215e4e3c2b481a12232216c0138a03142e4e8c2f5909106aa185c6ea8d1b040e25a4435863b23a2457c1f18bf1127d25a683085e3215e))) (q (q (ReplayFast.packedGroup 6 0x3fe24a8c039004e026c14482750a0a38ac11487391e6e1eb44b6895104323614257804729ca09941c1867692db009c39c8ef1007208a437187f301024a02282c0270e7200e42828c11010201fc3f9428980261ce49de92c112a21c3410d8db084eb00e442682291e6e03d6a668f0b01ea0edc6778a6681eb2f6c513409b804e3c2c4268739007208a479b80791fd208545c387090fe60b146da807f04ea026c07a84b501ee109ca6683ad05120e0c22c8e4725590a269578f8d2a660a2207ac039004e1ce47f482150e121fcc162884d045253940238265070638347f28ff112da5a2a04dc02700f2085439c809b0bc62e7c5fd804701ea0dc4132409b804e1ce403c82150e121eb47f480390452026c07b8ebf0bda109c33886c798822cea13ac0270e7201e47f48039042a1c243f9807f1b6a08a479b863b04ea195c04d80f71d7e109c88d42758c76009c39c8fe90072085438487f300fe36d416282290cf609d47f094e5008e109c13283830d8d3bc601c850d1de14b2e6778af092db46fc4b64fe595622c347f28a9ca58b2a145408a8714fe599c53c52bf8902348a1dfc3bf14f118163028b0c8d8f3cdc363511b8d8e446a520c85714822a02778d2bf1de210ea960c4bb0e0d4afe2ac87f32e5e01fc3b14f379e6e00e4a274ef7915a301c77b8e11883a003241bca5f05f23842115c2cd04550c7e41b885714f20c7c543407d8cfe4a2403e4e119c222aba95ed28919414aee526802315cd290e5138a8f1486008c54b52b5a96e3e6c2cd84d914654ace04081b10cc64cd2958c61b2c1d4aae0c59334a547256c51e4e5ba54628a472d8a22a5474a8c1ad835914894a8e52f835d147d4a663398d6ca52f0bdc554529194524efc52f528f8fca1f9c006528b82760eaa941cf012c1949fe5178a6514fa537c52548ff91fe5bb452f527b9f4229ba83dc0cd20f549e610a8b9e9b6349e43f980811b61489e9138a92a4f34f845a45273956a21545525271859240bc78684908b13288424085889e2b0d0419f8f15001e089a709ce13001949b6837837308320d040cb935ea4d3008c517525f8c2e37c292bc58f15b549466a28ae8a49b29ec5248acf13b62a42520ca5b148228940118a78a48b29f4919cadb149629945ca8a2e98db31b4531477b94be291454682fb0ef548c6040807f0fed48b6514802314bd489e52e8fa1144d02ae055807888f711ec5465219801a02a43ee8b7c90d729a454b82fb10d5485e209845e81db05941d2403381da00ca665cacf0c962b724bcc97915b51bce95786f31995484616782c11055482e2f38737096a40ec903c55f1d9547de45c808ea21f4cd4031816b221d47b60dc88c708c5095603f8254a3cf248c8db51e3905a114441451dd94a61dfc527508b8a7a478484551dba33222aa8ebc45928b2474e9b2833ea39b1f6c9b551cb85ce500a8dbcc5b290246da8e2c1b90bde1ada784cf090e0d46de332800ca36749849318de99bd200327b0ca631ec2190401c8a72a3471eb433b51a1853a0bc28cfc2f11059466e26d9420a30b19948c251998abe02a28c2c667001945e62ad9161832e00324a7c21b0e6a253a8abc36f27893dee0098f7aa2a71c548cd514b8fa21f4c0065131a6063d923dac00f19ca42b42ae87f28a871c4c3da85430ff9083e35c86bf041d446676c8aa6a2171dc42ac87749d8b1f8476251098ee21ddc298851aa1f722a44558df703320032781c5ad0b6618f478150f386d2304a878c4152331259e04080830851092e421858f15c22ae44b38ada82374fac55e407d8496224c31f811b00f9092e449824b1a72433a186c84917260c342d050ed9f3628e2874d73315fd433e5618df115ed10ae1d483a3032210aa85dcfa1145942de5528a7721ea28a2857c41d08360032604cc09115a4d6433a800ca14f166c4258b28a123382463d508b874a53f40b2806696db0be49714b3da4662db403c47a39cde1e8a05cc58f0bba30ec2cd847d017202c459e4c9b85020ea25e1d15d0f2a43bc592876f0ee20034a0d8c9b16da05bc5e1506194fe362454a5025918e5bd280dc413082200325e5d38500fe2f2a807d6b51565087e10f8f490e113f1e25d8f9d8b82197c765c5c51fc2170271ecad51476175c562476b83121aba321d589072e190c2e585c10cae198416b85cb0c860e5c2e085c5032e1dac3b490a69c071e149044b4fa72e1dbc8d5850b00191dae39986fe8ed31cb437f4767854a07e237fcd0704b1190e1cb84b505af28ec2ee8ac484a7020c3f09230822b14c49858f9c80fb2bec573863f15b500d68078fef00fa030c01a8079109a08540f481d505361dac140974d2b220452125cadb02373c4c57041159e02424201ac07d064200d203dc197240500d601a84b900f611bc25d807d201e3fbc1ba81150f5a1f7c3f186ff0e0a38ac006826304be06b408d82e9109a1eacba685371eca092c31d86af1e49092e98d901a822b0dd401a84b908de004c03e900f1fde094c0598eed0eee277c29e9035022a0b8c006824b0505094e01a84b904320034237900f1fde2134776877713be14f47f6824b9eca0b5c7e390a6806b01f40618003201e3fbc321824b0fc21c3c10a8e3d0069092e03e80c30006403c7f7864304a61c1c38787390432085401a824b001a2d3c20990a684a701f4001900f1fde) (ReplayFast.packedGroup 6 0x1a941bf85968d4b19bc01c86a50daf17cc363c73710e11a965708aed0cf71864867466f80722b8445c88b715622bb443b8619109a165e6508a6e80fb3ef403e866f1096575457b8b05192a165a337c84d14de3ef403e803915c221dc45c88b715622eb4576407d909a14145438a6f0cde1a9452a834d10962c342b895f30cf60f8c5869319070a2b0c1148ae10c3601f457688c5037232d422e46a58e720bd44c98aec8cf717ac98c8505150e29bc17c8bc7161919be2828a8714de0be458685eb15624ce41a59319178d165e9768aec8ae32c2c586885310aa215c57f8ad3150e15c4282c3730bd63e5458b85971e0e14122cbc5eb162e12f47ca819907790cf69cc840d0e1a1bfc19e93868ae32c2c426857116162c340718a6f10ae2a1c4298aff08ae317a2b8c84b161514169de85bf084d11ee0cc8db881c7038c23d8b0c81c72c2c63980e316161cdc22b8147101d038e585873714aa212c0d5814715ee2b4c4078d1323f21cdc1b9834101c6039c7ab90ac88f72c2c429885515fe3ef456942f585ea2c3433f838710962bdc2238ae110fa163c23d874f136239440219021028e2a1ca5d8aff05f2348223dc44715c2185c229c84b219d111e425802704ea02cc669911f00190bd6185867f1472585c7d08ae1045256e2131c44715a500c6133826312aa0b0417a803100ca1dd4985866e85cb1d3c586892f0ae22962145c0b30ea50a267bd8242850f3534385424f9b3e1c220fed29303fa0194710424191fe289452d835914ed079e13282631ef60bac0fe417b94be0fb453940f594fe387453d40b3804e026c07a80b30f5a3d440f340b3804e1ce404d80f5028e00e42f9867108ae02cc1148f3702f6093a0f3c739028e00e462987090e0e085425780790a0a1974a3640f5804e1ce40f38f51182200e411480270e72026c0598287001a0a2407a81e71e6e00e461f824085131ce41c385f1174a196410e8c870c164c9ca4986a502490a1e04d8387004e1ce401c8081050e17c44d581af0cba21344ce9077031e44e2143c039004e026c13a81e701661ce41148f37007209067c0870709323ce47158c411ef20a2c6068ce883cf02cc04d8027007208a479b87ad03ce26ac6a68241049e09d62f580e922dd093e71586771e7109061c380e7179d079e01384570166026c0138739007208a407a85f10ce205ee01c8f370d8e195c7e38bfb19e23c9a07ac03904523cdc07a40b38136009c39c80390452264c05985eb109a19c40038457028e4b140bd863b0b82170c22984bb1e4d05ee42b8f2c828f482c60240b3804e1ce404d8993007202ccb9f809b0166009c39c8993004e3cdc01c822908ae03d6a728f0b258a33bc2778dbb152902ce013873913260e1c01c822911860bbcbb98e7d0c16183c8a28c612afe00340c889448137009c39c8039109a026c059838311860bbc8a280f5028e3afc73e97730c1e182c7238c6108c206440064147800e1a9c2fb40f5804e451422b82ef11860e0c00387390bc6179c61f9773008e003470588130cda1c14a8b860e8167026c01380f503ce02cc81d93750cda3532059c02701ea115c04d8739028e0b940bd8147008e02cc127809b05ca00e411482eb050e079c0ea4147808e079c01380f501361ce4132814700263fa4304866d037b00e411488691e4e170a0a3c027028e178c32b8bfb037a28320f3c02701ea115c04d8739042a08640bd40b3804e03d422b809b0e720b940598263042a05ee0138039045205ec61f93bd03ce3b2a059c09b007208a401380f50e720904059881710e2079e2f1951e81eb21340138739007208a479b80f5008e079c1b8821b211e32247bd829d03f9079e0f38a5f14e65d2c52e41e7988238ac957827503ce45c451b8a2b146628b489286bb0efe12042c686d684eb29dcb76847a81eb213407a809b004e1ce401c82291e6e547c2f688c10b0621c422b8e2b23461c24123883081eb00e41148c988137213401c82291e6e03d404d8f0b0fea297c7fc8a7314ba298c42a8d96813703d404d8027028e178c32b8bfb037b33c46704147807208a4a8f40f58136003c42680270e7200e4114838301ea0a2413a8147037a099c4d18047001a19b481d41bd8706003c42680270e724cfc0fe806101964c346dc81bd08b10a261c18739118a3afc02384570512099a0a3c09b109a009c39c8669097a4e7c22940f585c6051c462809b109a009c39c803904523cdc22b817b01e9114e01c8027045212f410e95171c7618320bdc00f02f600349c58d070cf505ee3368504828f0b8c1c1809b004e1ce401c8f3710e2115c0a385970bee53341d6845324ee49f4282800d096605ec12484fc8b2f003c2cb8505001a4e2c33dc21d1039141600880811fe5114e683867b0332063422e414787061ce4438801100723afc2f181471a0e4b1c4ce414785d2550c75f80110e7225b4307821d028e30aa144d33f1fe9026e01c82290136009c4a880b304320a2413a86e31e6e141439c8707095e53942358b231de23c2c4268453126a1b1c46281b112da43f42304935909a3c2c013873901363bc401c828904ea004c282895101663cdc1148707095e539410c86e308a6011c7fc893504ce356c4b6c2e92e3524d67fc87391e6e4cfc5968fc9118a3fd2229c0391c5608a479b83831882114c49a8897141e)) (q (ReplayFast.packedGroup 6 0x212c0d5883d2c153b1e78b884b152e06ac5978a9c907b3c5c54b883d1aa7357454e483d952e588c5ad8a8e888329d454f84412bda06ac54a88391aa62a4441e867924ca289a6a9c1ab10aa21645508a990072344c54993d3151a22e48f7836d11564bcc7ab834088832a7caf681ab152a29d42208039107a354c744c8b923de103c45592f32331354e78095ed2c1520f601c8f01035620f4207960a907b21346a9883d068221a443185c30cea4cea41ec03901d6489a220ca9f2bda06ac4268a9514ea2a8478b883d152219e48e78a8d06da3a241a0833f244e03cc013822304424c54078866929c21102744c3e3113218ec31f8a93004e0cf49cc88650b8119e61b985050bd603ac7c780270b8a3e542ad81990cf120f65508f17181a0f8c73e8a2706e620f41a04e7d9a1606aa72dc72f01f632ba18bc92322f60da42078c5b0fb645841a042ff85fe02d418b4e3ba30a22b270ec5e11f3936565858d951b01133e2f28f948997132c267859a9c1b0bec768486b9cb621aa3bdce5b0ef5376e42d8ec685bb141416e49cb90aa272a4bac89312e92dde4498b769baf21ccab54b238b4a2c8a2a1c6b90a85372e449962c9707527c5c144dfa93e137a32dc3570cb533460098cd09047064c4114db1825e3d6a145c2f92b45037614580dc9b3f215468c4671807219c243cc8791b95356e3ef8c52911b051444647c190aa3a9a0a5c85b0f8104fe3ef876e80f304fc03c4139827201e20a2c14500f103c607880788183030403c40c3818601e2064c14b00f1025e04b807880230044064414f8022053a007c00f029d03de00780f699d310846004ce18c36292a669c61b154d326625885e90b8d32260ce86ae990f15dc25884f8985722fc93191b695af2b249048ad682d305a40af8c9a97ef01f451c4be981762f6e2ee8c3a82f705ec52d4bbd80fa29bc51c8a8709d62ac24b9c27f05a500264bf897300112eb645c925d174a498433a8008974b22e492e88a9115a1f94209800896772ef45584b23a86641b4ae685b11946035c515493fa4c6108449f4a0d916e27dc20e841b127d27de45b88ad11561f9c8c249b19e02221a4d1c64b14f60fb4552496d97ee504460e49558c462bc24a9cc7904c5254678389eb00f1252eaa191308283050403c49358b8617242f084c0903b122479544ed837217bc3574263801a1f8462942378a7a117422d816b0542019a071c5a50cfe18f411b943a818f4ecc9f8407d80fa2bfc0718ac3018e2b8413185cb0bd617c45698dd715d9098e0718ac304c62b4c2e7807d018e2b8430d858f1096340c57b44538c363282131c263192a01f40638ae10c36038c2298aec85bb03ac1b98f0f29ea2134a41426380fa031c57080e315862bfc16e8263103a2b4c6d380eb070a13b247fc0eb09d9207658685710946173c7444263950e15c4131807d018e2b842c78aff109a29bc17c884b2da50b760d58ab1161a01f4063881c84c721dc98c823780722b82114c6191839038e03e822900fa2bfc1318a8701c606aa02ec717040e08dc8b294af00ba0b72071c2f901c6212c57b86b90cdf21dc5c642638cde205c13181aa902f0e1445c840f067e22b44558edd0abe4892131c84b00fa098c18585f30cde0e140718b0d102e23fca4a8c13019a2bb47ee8ad291ff01f42f980e30cde212c1858263102e2b4c1c28af715fe23140dc88ff2132100c8eb833f08c20f3c9b248ff8b2a21dc35c8dda902f0e140758c1309da5252131c84b15ee19bc03e8e731d7e22e457682f504c519be0d5866f102e4a5244ecca11561205e03e80c68cdf01f430d82288c430d4440b45a79af62b822cbc9ff083222dc45688ab0cce19949124229818e2b820f1c84d14dd01f63378ab103c6165c586857100fa2b4c0d5830b0452115cb2086210b4e3562114c30b161a15c4bac8229103b4624570466f83c619bc03e8ad3118a173457641e3835619bc0f1807d0b2e2314a1d8aed070a2c342b88ad32c2e40dc6768473015a212c57b8481158617cc39b8fdd1f06033424c81250e0e13e40d6855304b1078e0f1884b15ed203e2b895f28d5707845f441e395620c2c3378597161a15c40f1847309022b0c2f988cf23122b8411495f3070e115c1f48043150e1aac9f98dd083c701f4569858d0b36167c05686150d962ac4185866f0b2e2c342b8861b119e2b842f88229153a57cc4a583870166115c63c9539150e2a6c9c081af03c519be2cb8b0d0ae201f4569866f06e6212c36b947f15ee2b0c2e78481109a115c2cd861b15c208a4af9466f950e19bc558884b15ee203c1a4838706fe2954537881785f24482407c07d150e19bc5588597161a2b4c40785f113ee2bb2407ca870cde212c57b8ab1109a21c4537873905f20d2c8908a548cdf01f4569838510962bdc36b8ac3090219bc426899314de1ce452a8f0f069a263c05689528cdf40dc576459780722b8443b866f00fa165caec884d10963c2c53786a5165a2ac2371c80f1a622a1a352c5f1070a264c0dc87370e7244b4a408f0f236e480a2cbc66f00722b8457686190b2e2ac44258af70d4a103c8d4970c8d4b2bb403e8ad30b2e2ac42e6866f070a00e457086190c7a165407e8a870d0a06740d5884b15ee1a94681889c8d4b0be41a681e1172e0c4c54e83ad081211722cbc84b15da00e4570861910ee) (q (ReplayFast.packedGroup 6 0x80e78588b504061c447388c688407009c57991dd1ef6305c10082030936172c2f885eb0be63f9224dc9ff049e3c2c45a8af50f021e0c50489851392205c426887115563e34639874906863fac06680eb1f4638342e7849a982f3c2c45a802724ae2bcc6ef8ca3109a21c47c68c730e9249b47f5824f1ff62b9c64a8c171f4544ae799802724ae2bcc6ef91dd1ef63c2c7a7820722563cbc45a91311947172c2f885eb0be63db47d18ca31fd544c642d884d10e23274388912307c635249e8512b95e63d3c7998ddf23ba3c2c98e94a72c4631a4895512d99563fca890c039109a06fc05980a1049d43e63208f6d00723cba84cc8c71a9a43e484c41bd837a3c2c4638779109a264c7c68f5d22423fac75f928d0042160c87e88330882112475051219e1621347c68fa309921a9c87e8441037e16e460f50fda0a247720decf0b118e1de485690fd097a12ec84c81b1223603a40ca85bd1eba1ad435885811e6621344388f8d069206f405d86371fc642940768440a2372664799510f88264e4287ec7791e1642b476b8f32a19f353496080f0a15b231c32f86632133353400682e71055423e25d84bd01e6182407849ef86de27ba83bc5c50b8203a437f506da28a0032072c4bb097a039281dcd4d10593fce7f98ae6a0431e0c3bf8e2c9feb16943208ff49ef73dec7994ff5a8863fce3bf8aea9fe317bc8724d5f8ca6357a7d1cad10efe2b327bdcb3523ba3e8c7bd8f0b0ef23e341a68f4f1e66230c7f887311dba353441492f70e0e153c0064ff19ef63e8c78591dd1f1a3ccc461834d1e9e588c7f58f0f1b4e009c60f8bbf0c362d5c5668af30b9e128c49c88171e5d2d5e3bf848116ae2b427f5cac10efe2af27f2cf6d2e05369e8388feb102e369a7f0c40b081a00327d1d1dd1f462aac1ab93489f4747743bf8aaf06ae3de27bdcf5d1ef647727c6d5c314d13dee1ad8f7983563cca7aeca370efe28ca7adc8c7232a117422d81b71e730bb40334f2da30a22ba795c7330af220a2047c8bd0faa023a778c3d506c2100c6098b331dcb3b940c7800e9dcb57bc0c7814e9cab12f42e04e278362485a70ed40d2cb64612612cc250f8e464a5d4cfa3067d2a3e2f28a8e967f093c54f4b2b8f8e2eaa590c7cd152f414c5d78fec95271cd417791fb105a231c8134a918c9e0fc444c49458372231c4a24a8f86d623fa546cc05096a481c5954a75896a387252ec40b28f5289e2c188c7166235346294917843632bc1b48fa291970db448b424f90962a5c2208a9d0a96093c6ae44418882232c5464441951e1104398884d1186001c52e8871109653ec1c2836d144e2db453a4a8f849e2a3c2f685f30bce2a54513947d109a2ea2547ca8f152617c42f58a91167e470454a4a93944e2a3c4268a5d0176093c6998b3e9197152c127842f1c4d21a60ca80f68d8f073c0fb424f849e19fcaf6424f909a2a542a586150882297412787310e561ce439b8a9d152e3c3c4348a430d8e21b62f888c51dca06e41c286a502521adc77881970aa219f2434c441049e1cdc3958a970e622a7454a86150bc621a4462861b1526195c67886ad221e161c295950e90d329742a586c7965e2a32127ca5d152a18542208f2b049e2a442f18c951f8e2a8430d8a930cae2fec67880cd0c922a343638a751882215c65f46c7888203c407982210c122c84384886d0f5a4e5c46546498cae178c46295f50d61093e795824f0be21924546861b152600e455088551eb6297451380470b4a110453a92af069e035c4258869148639541444649849e17c45138a5d0c362a4c01c86c71541093e7958a5d0a96110430d8a9300722a8442a8f2d1eba3ce4620824f0c913d765468a5d144e1b1e91e86c69e5b264c462887110960e0c5214f2b94ba11042f6861b15263d445488f2d151a264c75f8a2710963cac3634f2d888217b430d8a931ea22a442a58f2d1eb70c943634f51896a56b279cc32523721b1c5484f2d8c362a4c01c8aa1085e29742208a751882215c83e824f8402093a220c84b08813c9ea0485d69e3b17ac16e4f078c2e3c7254cc93f13ed192653a8a8d188241f22ebc5d70946165442c85b30c920354291444195323cb42204a999e5a29d47938f0715323d4479c884d14ba290c35390989ea3009c7838a93109a4ac279cc36d00424262796c02715263c1c5508f5d152e21341928a9910a6163c35c94f69e5753ec5b64f27804e3c1c5508a930b1e2a5c7938a9910a61ae44268b8114b93c9e79385eb14ea0dcc53a88ff08813c9e7838aa11532009c4298a930b1e2a5c35c8a9103562e043634f07804e2a4c2c78a99152e1ae40d58c730a963c1c64a8a911a621b1a783c54b035634c42204ed183720dac230454b9e2e00e478042b18a960ac44784ec786d2116a711c66301d22fd26a9c3f11c452df63dd83ef112d1b1e2208a7510962a5c3638039116e2a4c780861b1aa613548c288ad16fa10843ed9314907b22dc1b691b7081e5be4167833e8d8f06ac425844114ea20f430a861b1526009c22b8ed11d8e2a341b688c51de2290c2f686c69de3231401385f11dca1b5c0dc86591e1e04ac35b97112b213b4653a861b1526009c22b8615088223043988ed106e617c44384ed18e6223040d5884b008a290c84985ed0b061a4c25986ad1662063498a483d83565de478b85a528fa) (ReplayFast.packedGroup 6 0xdfc0138c1f0c363c2cb1184531fd52e8e8ee8f33037a0dfc78588c30ef23d7402280231fd61d242c18c4b0bda4a344148f550fed25d67858f3306fe18ec4ba8f2f004e307c31f861b1fe606f4946884d1fd63e34353845323ba008c7ae49759e163ccc31d88c322be11044ba8f5d0072307c30d858f17463fcc0de928d1a5e3faa5d1cf0b1e6618ec461915f219d25d601c8c1f1e663c2c1bf962304063fac30d884d08a63c6c7c6496b8bd2010c8448d1f035a3e547aa800c8aa3231c17785831745126e1bf849a88a71204b1183850b1e26ac7878d1d131d0686b0f9299227e06821bfc37f08a63d3c78585510faa3cbc3d68f331b76177e0df824e86ff307c2ef952912d63d74799884d1f1a114c7a7834f05f20dfc05d861b0b1e34ec36785a092d73ccc7858731183e177ca9488c30aa21f5479787ad1ba61f047d145df88a63d3c78585510faa3cbc42b87ad1e6e30d22a8cf331e16177c4608ff311861544797884d12e9177e2298f4f0aa23cbc42b8f0b1e661cc43bc88290ac63f94127896b1fe6177c4268f8d2242307c384820121f221c41c28e0d2a5143e679985eb254e3e8a2efcf2f1eba3fcc79990fb1fd6177c50b90f8a1f73fcc2298f4f1e663ef47d18ff521e925ae7998fe5049e3c2c3988779105221342c181bf1f1a3fac60f896b17d32fa47ae496b9e663c2c4268f8d08a63d3c2a88f2f10ae1cc44c99529289625aa7f2cf0b1e661cc42298f4f0aa23cbc42b83f71fca3fcc4268f8d21f63d744c9952912d725ac38450fb9e6621347c684531e9e423e1a790309fcb3dec7994d87909a3e322a8cf0b1e661cc43bc88b51052361c7f98551219d3dee7fd81aa8aa322d477b855121f5361e7858f330e621de445a882b1b0a290a52ec8bb1bee290e8c288a88bef199c88744e59a9a1c1c25e906c88a73ccc7bd836d14ba3dec6c38a4309ca13247858779109a1cc41b688c3105221c4383854f001a114c76e85f69ef73ccc8478f7b1fca3cbca948d871f4621545218f0b0ef221343988f8d21fa11041f380a1118220ac16a9186a1fb43f47858731148613942648d87211e44a497b800d00261de489651318176186c67645d38ba63a1a896c4170e624bdc99b8e4d1056063c895c863068144a639884bf0e0d43f67858731148643f4383511b8c3236da87ecf0b109a1cc48478d871f463f94797885509ca132424c84b9168623047f98ff50142174c743824f21f306fc60f508f948600947854fe59e161de41f98f329b0f3f9487e908f01e60d1c10d8703068201fc25e8a4309ca13247858f3306da26644318d86a11f43f47f28f0b1fb20d1c87c908ea1fb43f47f29399097a44a40068421082e290c27284c91e1644ac10d911b1fe6361c86788cca23703cc88d512b94861c22894ca4304461c2487ecf0b21f31cc479950cf909a11047fd8f8c8e17339c96080f10e153f967858a43249e3cca521cf331e1635345218fa301e61f54797884d1f1a26647f98ffb049e105c1a0836d239e54a2521ca431e161f5479787ad2259290e7858f33109a3e343ea8f2f10aa16946a687ad09ca115c2648f0f1486039c2f88373035e04a2229cf0b0e62114c35389930efe3deca8c4a43a3ba13247ae802321fa290c0df8bcf92f24b3a385c70b0446343a272cf0b1fd613942d7c7d7198513967f58bcf1f46139478587330b5e12bc38387ad0faa3cbc799912d21263f940224f1b9ff63fca2d7cfeb1e163c6c2d78f331fcb23041b986d68b5f16bc78587331fe63ccc42683731f1a0d047fd8db9082e093a78dcfeb1eba3c6c7998bcf1f463fcc42691291f193c6e27280451e161de42c18f1b1e66312c2f688c1001a436c0c6940709293c6e78584e5008a3ccc2c185ed1182433a2d7cbcf09ca3c2c39987791e36126425984af1fca3d740228d111e6616bc62585ed0b0623048bc90cfaafa436a2d7c0cd1f463fcc14b85d5255a307c31e85950b5d3f9607386092ab13c6e5e784e51e161ccc78d80e7008a1c1c3ea8f5d019a3e8c7858fe521263cca7f2cf2f10aa3fcc2ea9117183e44847994f1b9e16353479f4bcf9e161ccc25a8ce5179e03cc8674bcf896a17142f38f3289cb3c2c3bc84e506e23cca272c21b268a1ccc7198bcf032a00346a682c3110a3c6c272882c9ce305bc31c4c178cda19a4006491790563ae43fb449b95e61dfc57e43f38e6222d474587d51d9e2f4c41484210aa20fca229c07f1e161cc44268f8d06fe0db420689171dba0d0419f8f5d01e6344411090fd1c9a11021bfc4531eba0e141bf4453837a3fcc426845328823e6c7c644539072448492b41bd9e161de42298731037a4262229cf0b04063d740138c1f24ae186c4268f8d017630ec2d085cb2cfa11cc0038583008a436a181c849060602e21bfcf4f04060dfc2e585f10bd617cc7f98fa31fd643e442e858d28823fcc7c184cb0d050dfe785884d1f1a1cc443888b51182230c79794412109080e785849b04063d3c1bf8007135626445558ff3116a009c7979181183d080e60b849b004e114c1b9849b1e1622d44c8820288a73cbca7892cf0c763e544bc437fa3ba3ccc60b8af315ea21d47a7912b040e0e141bf8aab1f1a39c4797803908a6307a738caab1e9e3836a25907c994726ac4c888b50cf1305e579885318e63cba24dc5cb0be217ac2f980271fc9))))) (q (q (q (ReplayFast.packedGroup 6 0x22b45ff8b570c7646145668af309aa479455e805706e238fa02bc8b701322a6402b4597916e10642cb906f11562ffc1b98667230a19941658c7a813302643488ba314ba1f6caa2469181322a04426803915b609b45348203116e32543bd8691159a21742dc8a3313221bcc3988bd308f63b3a136cf37141a152a04cc84d155600e456d8877297e0264aec94cc81332bdc136824f109a29a4540834b20ce00e456d8877193a2724579885b13b61dec6fa83150626467404c88d28ef700e492b426d80722b6c43b8a0d2999080e426826d040622dc3bd841f08424614603800c8ef71dec10185ed0bc6172c42581ab11b625d44cf834f10d5236e4498c8b007229e453e88db1501267e44985e3191617b42f885cb007228bc51984d9133d21ae9578f7e84db1dec12785e30be221ac516826d14f621348478a6284db178c101877b049e21ac2f88a2d081e2a944268a6304da40f2435c203142e107c210800d230a22dc54c840f0ef6178c2f68f37049e212c6b68039299e0ec4435941118cd21ae1d8886b157a3334560486b90d62bd47d28af6942f212c50b4a398c3635ba50bc5e31126322c2f685f1142e2af45798a8121b228ca50bc5e304060f8c2f685f10b96285c4498c8b007228e45158a7919b606aa51cd433094616cc61b8bcc942f224c6458039157e5044681477b8406107420d800d116e461445487db0832283443783e30bda17c42f1877b15a628e45438cdb109a523a3bdc5ed10de178c1018409083a106c00688b7230a22a43ed8a0d299e1eb401c8a17156e2b443bd877d109a371250bc5ed10de178c101841b116e46144548a0d007217c44498c8b08321eb4591877b1b02285c57e4b238bda283479b803915824fd455c477ba822186c38c8ac91d2e2b7a101c8930bc6322c2f685f10b9622dc4fb82030ef621bc4558ba3115a5c9431d91850cca0b2c5918c7ba9124cea3bdc20313ee3cdc44985e3191617b42f885cb00721dec4268b5718f65044803884b18cd31eea43885919c231ec515861b194d31ee42c8d1f0946354463d4ce19572338468fc71f0e325542670cadd285e2b7a667d60714460d5452d4a3f947e40c45104ca3a5ee3cb261bc61b18e9285e5608a3721b22a1205cc61b01711dee45b877b186e285c57f4c378bda2b0c10188b7115a18ec4db477b93ee17b461b877b15fa2b0463dc84b10d62bd23bdc77b186e17c4101803915ba30d49804c678936223a61bc8b717a530d62dc8a3497d302ec517477b8406178c4fb8f3717d21dec61a486b86fe38223bdc22f049e17c4426884b035620f43bd8f5f10d530d610185ed0be2011c45b8039186a30dc3a588851c7530de5108ce11cf930d61b38371147e292c2dc8a2097d31b0442c889319165214424420393ee178c2f6867f156e2d5c567884b04052e8e45b94651c752d5e45b8a17a6b238ea4bac5e300722b242f68ab70b9619fc30d884b18ea31ea101c203212121be45b8ef710de461249cc6f9049e24e4ad881aa816313cc368859f016244ba49cc8931ed25d52407c73918211be6449880e83cf21341b8821b03cd1b5670888ac8d9f00ec79345d395462cb453044539d921fda220c7490b0617b4419887119f63baa1bfcf3306fe009c60f861b1e6e1104a948ca11ef10c0e0218ccf0b0617bc759850308d6030caac812685bb198c90e42bb8df20aec37a420587e2319a004c8b528ca4a64004420388a6307c30d849b05ba3d3c42d8f37186e163c1018f5d1a5e28241bf8ddf13922bd43c183028407361c1bf820305ba3d3c2209529040a1b3c5f94205888254a424d837f04061c541028fa30bd60b747a78453183e377c78586d503c247744d589911fe622d48c08f2e85bb174c16e45d780c6160429c90b48ba7114c1028fa31e6e1104a9485e3257a361a16ec2051f46132478585d319460b722e9c84d1f1a114c5f48c1e840b081460f845386fe009a102c2051e9e126c251837f1bbe114c86991dc88a7114c7f98595040a3d3c24d84a31e1626ac76f8f5c88a74c4424d42058356173c24d837f040a114c38a82031eba02cc8988c1e88a7081424d84a310b2114c2eb8ff312723cbc7fa80b30ba6307a49ccffb049e126c25188591e1600e445a8419183e47442e945d78efe28444e8820506e23c2c3a5849b0946216426484412a5230dc4d58f5d008e454a229c20506e2173c24d84a30b4a1104a94837f04063d741ac8b571fe6009c5df80bb183e429449c824f0b2e3cba102c49b09920dfc78587f923ba31a4229802d040a25d47ae803b142e2bd45048b5728ce3cbc01c85d7183d2d5e24d837f1bbe4c4460f803929f1285e2209529186e1dfc0f08a11015d25d61bf85a504060dfc0138bbf16ae186c60f445386fe1324634849b094621646ef86f888833ccc4268f3306fe009c60f861b1e163e342298f2f12ea3fcc50b8d710881285e4619465230a457a4bacf3308a63cbc7c6837f004e307c2c78f0b11863cdc24d8ddf0cfe3fec12791f728ca10248af87db034248647d18297032621649338d311e9d114e799837f004e307c2c7861b12ea126c785889308a63fcc50b87491fd61764681968e942f126c4298f3306fe009c60f89751e16230c79b8779112a1eb44148563142e172c2ed8871070a3d72229cf8d1e663c2c2298ba31d7e1a9a229cf33037a) (ReplayFast.packedGroup 6 0xefc2698a170072015c3f887ad23ee2134506824e90db3cdc67747f196f63cd430c87af15b91ec6650934f1e69134e1df87ad1e6e2c3401c805715c22bb430c884d14de1ec4269889c8f630efc586884d0f5a29bc01c8ae100ae2bb430c8bf7150e0d3c6ff8bf723ee40c412744d39172456a1dfc7b117ee224c4268ff90176302c1df8a8710da06fc269861b1a162b4c7de8bdb0fe121b65fb908f049d0efe3d88893109a15c460583bf08ae57ca1dfc86d06da302c4af8c1308060cfca3d8221112621347fc87b1181602c43d6884b077e39340c78c5290db1ec45fb8893109a3fe47e4977d07822a740df8d7b09a51ec642687b111263fe4436861b15be06fc127884b1e16283a436cf3718651d0e822824e89a72b843d88ade877f01f462f4333909a412208dcab1155e1ebc55640dd95862b045238abd0666363c53040b181ba1cac08d89db01621ec43a18ac301ba046c01c872b09a63c2c3888cbc81630374395811b0072134c78587430e723c3c3888f37160a27dc57581bf049e02c451b83bf1aba18544368f72877f00e458491b9150a21341df40b1837e093c560848114a628444c689d1007617740588ad10cae2ec476b40b18bba12042c680b093ef03743958f0b0cfe5a2c79b8886823703743958f3702362c1457a89f700ae3cd46ae49f795be2c245828e0315e9078e1ff8be082370374395873903c6015c08d8a551496293c9f58a4c8237078c02b80dd0e563c2c08d86bb15b63984573411b83c6015c06e872b0e8627dc5618ab902362aea4fbc1e301ba1cac785872b15362b3c4fb8ada959f246c395805715ce45a44268a6695374bac57b41e381ba1cac39c871109a62a6c3d88a552982078a54dc0dd0e561ce452c84d3161a45a44268ff895332cbc0d54a8390aa354a50bd1fd1605037642580dc941b35c482440dd8e86283460580dd15062c0c50b8af295071ebc8fe805716f62bd49f58ade941b1d0c6058b0d141a08bc4258752941b015c576803915c2186479b8a550e8a39b23a1c7370e861d3c7858a0d15ee295457f8d4703c528363a1873718162a0c5848af50072015c5068ade95071d0c39b8c0b0f5e2c0c5798039142f015c56e8a0da7d62dea4fbd1690355276e01c8b0d23fa2c0c39b94e4934f2ab43108a82933f178c944884d0bd6026c0df824f0c4628c4526812f14ce212c1ad83b71a56510246dc8570141026e944803d0c2a026c46d49758e72447c3e68c3f182e410c006409b8e72212c8a28c3f0136305c00687cd2085236e94481bf049e585c42581ab2b625102469c7cd0ee122de04182112965229e207836b03723b4422e829f23a521be54888f10f862e82435c63d0c82269a136c30b112649cc42b8a7708ae29142828fbd04d920f61ce92d510591ede7ed85e901d21da42e0441b915222ac20d897e8dc7461436a459795c249ec5fb44fb961a2ad46d18afa877f4a9442b815c840752ec12796251f11015e425805681331edc90f4057909a13ec04c8203116e015c3ea87eb0fd22d5c8c2886b0019015e04c81ab18e6015c8c287e70fba377c79b8893192a322c27d884905f60be41278597077e1b8a02bc893192a322c63981ab09f602643d68057040622dc45682d1107a21ac00687e51e6e377c1bf9287165e50748af8c5b29ed21ae04092aa907b026416887db1862003479b8ddf08421074a7b44fb813213ec8c287e71e6e0b2c3ee88a703563c2c41bc8890ef70eb41db83a3049d13ee04c877b116e080c8d68039115a520464182d1001a15dc5ac86ad1bfa06dc02286370a7213ea3bdcc950132015c10188b711261dec168884d0356322c41e886f141a106420e8f37001a15dc3ed81bb00fa2cbc556883714ed20f641e8f370356213404c877b05a2015c10188b700720dfcb04888f0c2a334c35886ad165e062c2bb8583153520f60d5824f11263254645884d116e00e454c95d928663c04b0486f31ce6090417d8893192a322c02b8849062a02ec65b477b916e22b20dec2d12aad026642688b70ef6015c01c8893013206f441e81ab192a31cc45588a919163c048c2841111a621ac35c8add159e30d473986f290d700e4780889310d5234e01c8f011126322c02b8d21157e50445ad8ace90d7322c424483d916e1a920dec8b70ef606f4957477b915622a420d9184837b165c0de824e8d4b22a4b7c9184813321bc1278099037b0bec0d54099813206f2136d22d154506f6aec8057116e00e464a88ab115246147458a7b14fa2a146898ee281330264aec8057116e00e464a88ab11524bd439c8a531492292c42e8ee28133576402b88b704da02640d58c95115239740de4099845e0c9445b85a5013246f4667834d0d4a297a04cc099035509b645b88aa837b591c569409980ae21bc774824e80af22dc04c88ab013227dc57a805700722b6c13688b7107a32544568b5715022b3430d81bd0c764614579961f058a2bdc88a9471111e28cc52783ad2d711a460d8800c8133015c4268a69040622dc1f184090822103c20992af230a2a04006809916b215740dc85c1146648a4566409980ae10448c291fe80af22dc04c8057083e4614454809900ae107c210800d230a22dc54c826d04061f6c2a986ad0c2a39b202bc8b71d3622dc4558099116e22b402b866706e6489419f4057946622dc04c82030ef6)) (q (ReplayFast.packedGroup 6 0xe0c46182ef0e96204c4268267039e07f25abc5e11ea12c8e09081250bde3c3a58fc1b923da2c262bd8eb910623aec8f0880a960b231c7684afd917e497457e4acf8cc222fc82b8ace960722fc3ef8a9c95fb22fc54e94810fca0032567c8bf24c252040064ac78c362b6a560c9d9132a2c7a557c82910561c24383857b0b0636149218224953b22ac4548411230917de2fb909895371f3c3b84a978e8247ea542cd0708f529661db8391141e375c3bc8a558f9a2a5c3b84a53a902452c92e8a42946f1cd48fd4a2785ce231c0dc91ed08c247849d34a1780ca018431b4a118646213c0fc4a0d88ae009a4e7d4310dd1268e06580112ab20d024c5d15d21de00342038ea10a4925b6b7280aa912351ecb0083408feb004c0b04599854605b403344939e1616646568492823f2a9408f91128adb15b444a47f192f228cc540911515991dd60df86768de725e42b58cca8cb71ecc96745d78ad62b722d3c5ed125115c65fb8ae10b722b4a2b6c89713462d1a26bc57d091a140a0edce150b9a11cc34184d71f0504664258afb109a29cc0ed811903062bc40138ae527d62c3457880271e9613ec6508ab51316588ca2b41db909a29cc08c81db156a255427bc4fb1941076e0c18fbd03062bec08c84f72c46076a27bc84d14e604645788a3d191649920edcb0d09f61e149654183909a29cc563884b03b505361278f171965046652c84f7161a23042b6814d0356212c57d81e10e6221c408c884d03060dcc4c98a8b17e62ad20a6c84d14e62c0c08c8a5910962bec0a68d448adb04642f8884d1096060a27bc4f71ff914f66bd8ae489ef29644268a7303c21e1408c8ac70e4a34921c4c0e913310b960d88eb4823313dc581884b0232230417281aa823304640d542e594b215b4586411990960c2c08c874909ee0b9208cc5ed023224a44c988cb071229ca27bc84b077e17b439b81ab09ee232c88084fb941a3c5a27bc1ab151613dc462884b156a29643108afa89ef1cdc52c884b02322bec4c981e116da28f21dfc7370bda044c2c196231096338c0228a27095e140c63b959e871328f45458a5910962e5457d429b93260e140dc846108ba503c14f806702e205b435b898f09ee3c3a0b0c7710eea156428d411f8c962a9a08cc161023215f42b185ed0226015c426884b05362a3408f81bf26361fc41c483bf0ae221547b48a490e4239e21dfc3bf15c23a9c56943bfa63606ac42583bf1ea62cbc5e743bf900a39e4a1143898f5a0efc6a08706853706ac42580272636440437783c10b4e0f045978d7b15b5058608c857d0bda21c408980570ef205841b9807d109606ac3d5829b054e31141c48a8d1c5613ec1d18c6f08560b343844389a976009cb65931b12d905863bc81190aee15f42f688710226015c426884b03560e243d5829b054e0584013931b0fea12561d18203882e105400641619096213408c8577022617b402b8a8d023e0e8c20b8db8823f3c5c49c87f0823317b408c811f0a7a0584022849482c3046408f853d0bda21c4089805706e60584546884b035638acba680610bae18da0b0c11300fa17b44388373139e015c4258891125e515443986ef165e0fb432d8a4e823f17b443886b719fe140c29d84d2823317b44388119023e1ad467f8494823f04642f688710226015c269804523d6047c35b935b04062a3442581ab1c5605842ebc1bf09f7093c0ae84fa82c3341c7f181608407044c02b85ed10e20d2410186592636212c448892f05f2440450886ee8407080c0138fe30c6e3a840b2934b0019134e2f684958a0614042358a16823317b4438811300ae046428184f9008a47ac9ad811f00fa1adc35a862f0c76156c59b816116ee212ca2a416180ae4c6c08985ed151a1fc40d58e2b0cfa0574750824e8233018c2f688710226015c29c852d280e1ab485a811f035e18ec7aa89cf06e60034ae58b3709a62e0c53a839d1c5631146ac41138e9223042c181190226019429d94a8822704642eb85ed0e922304438858302261a4c356811f035e06d47aa9093001a11ac62587a50929044e08c85ed0e92230443885d706e6273c2c18057109631dc668846b004e424c98d8fe30226047c2e286b50de6020c5ac93928233175c2f68749118221c42c192b721b6047c35b86b50ab6212c51b811916624e4c00687cd0cba18dc03090df295104663a488c10b0617b443885d721b6047c35b8a3710964adc35a855b022604641b989cf00ae009c98d930b1fc618dc0308165295207fc86f86f3095a198c055800d245658d40b095de8de752ec5df867d1d421bca51bc0650a7a52a22ebc58311821d242f680452126140c23585d7142f212c24a4a119422462456e4a11a3be46245254a0d837e4c6a436caa3230229e2302c3ed132d03564268a7281a303540688b1e89a72c24586877d1e6e221c30d8ae5037e2134a81411b877e046c02b84d31612181455a934f035518161df811b00ae2c2442686051d7e212c8b3460590961812277d2891b01046e08d80b10f5a2844506886d09de27445544a1189a63cdc426833310da28364258f0a93c7020c03f80a913c527de6ae8acc93b71df472f49d19172263645592f51151227638384bd0b8622cc0ca8db88fe3212c88081aa8667299c597900c82370ccc269889d077e285c01c80570fe2046c79b8ca0913b) (ReplayFast.packedGroup 6 0x447c4e8804f00ae01a45548319154901a603580570e721f7c3848201223e013c1a980691596035c42e884d00b2299a034c06b00ae1ce43ef880f0e0e126488f804f007201a430c8319109a3284531406b80ae1ce43ef89d1101e1c1c24c911f009e00e40348a29146228bc30c884d1942288a034c83f106a21dc8588ac9145e1754781404f8fbe25fcaea8861113901364bf93ec8063010c01840418c563d8a00cc04b0032238c020404b8096280450c808b004d012e0bf89fd011202340258a05086e2fe2025c06900d60134036804b009e022c4c4817f13fa286402b8a1d0c96021c2f689b713f1021e30d8a1900ae28740fb8a19010e2794388874b046907de50c8057143a01a4035804d00da012c027808b1312021c4f281f713da0dc442588711c5a230432441f783ee05fc4fe8a1900ae28746858be113d20fb449489f483ef01a4035804d00da012c027808b131205fc4fe88591432021c4f289e1004e28044698a1d0c9607dc50289ab0cb628520fbc17f03ed234e50c808b004e28040bf89fd011a015c4694235942a01a4035804d00da012c027808b1aaa26220bfc08713ca2864479837d13d20d2411a817f13e923ce50c808b004e28044798a050c2e08d44fa9173035523ce4798a1900d201ac026806d0096013c045898900ae230450e8a15109615ac71648f3943201a4035804d00da012c027808b1312021c4f28e51109627e471680271402497c50280570bc62874438874b0c9108d6034806b009a01b4025804f0116262450c808713ca0e0c11a8a1d00ae212c45c8a051c5a39444fc8715090217645d94235943201a4035804d00da012c027808b1312021c4f282350bc6212c0038e2d0c9315ac50a4235810e279450c8235142a1d2c00388c31ba6179c425804703f908d650c806900d60134036804b009e022c4c4856b212d022e50c808b109a27a2045c08713ca2864045845713d9022e32489f5046a27f4045808713ca286439c88f3140206fc4f883f719b630e44f08993140923ce11a89fd0c9227d404389e514321ce4046861b1a1627844c988d3a54e2812324c08b01120fb41a58c22846b022c50c808713ca08d450285e308ae27b442b884d13d2224c46986150c3628045fd81bf019a19246208cbf13e9234e50c808713ca1ce411a8a05109a27a422b89ed11a629d44f0898b13f1234e50c899311a627d211ac08b1126286433f823511e5262e50c806d00d601a4027804b009a212c0d58d351c5923ce50c808713ca23cc4fa8623011621cc036806b00d2013c025804d1096001c7168d5d142923ce04389e51432115c42689ed13d2234e1a5817e8117287450c808713ca1ce404581fb916a2002045ca151432287402b8a05010e279439c808b03f627e460281f683f7392450c8a1d00ae281430c8089011a1764345408b811601b40358069009e012c046804d0f5a1f7c0fd88f28f6f12d43db48078e9a160c6f991850016154417787db001a06c471391e10d651b8e45d8a5d1bee1f6c371472185de0e04866468980f2019a276c1b906d217bc3a38e2900863aacb0e80e709ae019c0b6816f1b3200342bb8f5509d910de31e86411c9108fe3a08c20810f28640438807142907fe05d8f7c810f01a4035804d00da012c0278087131208bc0ff89f5109606ac4268e2d0e2e10dc4fc962313c20d6c11f443780d201ac026806d0096013c043900b131107fe39081aa83f71df440141f783fe27f20bfc3c1086d042ea1881f6810f28640bf81fb13d20134036804f00d6012c03488f3010e0224344872113ea234c0858a0913161cc44618dd31f7a278427f8dec931705fc045808d131528264fe89e9021607fc502410b809a01b4027806b009601a40bf88f30d12234c39089f5045e022c046810b1317285408d880291a71c844fa834d06b627b44f0850513fa07fc502899315f6425a0ffc5cd03fd20063ea898c82171cc4043808913260efc4f089f901761774085472187820d5c21b468980da01ac034804f0096212c810423986fe221a11ac5cb140a2874344901f0c82267c4fe417f82fe28620ffc623203d05fe426817e83f7213450c417f811601b40358069009e012c046804d03f62854586817f1c5907ee0fd8a3d045e1f3411c81ff046a28243ca86e925ba3ec41ce876f1632074c296919b261620b441e898b05da0a0a152cea51dc907fe11c81fb13d228f4117806d00d601a4027804b009a0a940ff8e2c854b1f343ca86e91f622c648cd91e3107908e6026804f00d201ac036804b161e38b411ac9e903ff07fc10081e10116021c11a823906ae0d6c39189f514322784b1189f883ff28f482941fb845e01b40358069009e012c02689d3161a38b40fd81ff039e0a9439088d314291c8651e808b011a1e1439088010e112c3e3ca88d2961b212c50c4a3d80da01ac034804f0096013451e8e2d14322bee38881ab0e621cdc50a89f90f0a4afa400c7ad10012b960799396947b1cac50c425393be094a4aac1b10d46452ca4d481386ee47b2338c65d0cb2003229ec27f080a0e8a0c1c2790751046658780d5830604644098ebf156a03541e085ed0ce214f2409c119102619c45788ae512aa2c3442593eb15f519c601387390ce1255606a88130232255427d800719422ad2409c1830be628f42f38c8b15e221349328a7283fb))) (q (q (ReplayFast.packedGroup 6 0x277446188c1136a473c4e24267909a26a2131c84b139200e402b88b5138227149f589d484a7094c4e0859510b200ac01789d90b6e192c31e80d500ae2712129c9d90dd6009a121c5a50b9e434211ac733166105fe4b3842905a249c207ccf6114cd032e1408279028a04ec2878066813701fc0408495085501ae3a691fa809f00c406a911f0e72212c4268457009e01ac0bf8ebf04c6090c04d8861046a1eb43838709093212bc10a82670512032c07c928905ea0194129877904e90bd69858eec81f306fcad980ab01f24c9c30785110c710a26027817f0e7200c4425845700d6090c11a87ad0e0e018c03087ab04a5099e0d692ef1d9908d675f8e2b09f6035411a8ebf1c5613ec5a080d48137013c0bf8ebf0062115c0358e2b09f6035439c826701361c1a133c739009e0e0c438817f1ce63afc018845700d638ac27d80d509d2099c04dc7ad0135099e0bf849900d6013c75f803104861ce488f82630706213442580d50e120854034826705d2094c3bc974d0f5614c47b2928904eb2b5c97f976a84a71ce4384821502fe12bc0278ebf0062447c131808109f61dc481a8fed037e05149449002848705fc02783830e721f3489b88c31f620bbc270883082ff013c426884b0e7205fc3e688c31f620bbc3538e0b0a9e20c20bfc739009e0e0c12188c510e2172c4c980470062115c0358e2b09f621340d5884b223e05fc129867104e9094e2b882531592186c4fb425384a6186c68582839aba28ca129cbcd1f7d05fe027838300d61ce4426884b0486264c0238289040200c422b8e2b035603540bf81bf12f215c43c28ad70c962f3453e8e67145d05fe31d804f070601ac39c884d1096090c4c9804705120854462803108ae38ac06a911f04ea05fc3f0821d04a505fe0238289042a00340d882830f5a1c1c0bf84bf08de277a141c2f5281e0a0a17ac5870d663f8c141ceb708b909d614482152dd209d43f0800d0362252c1748463267e099a13ac7072e2a3c34776424380d606ac425803101aa090ca218f2528761e140df8265941e093a121c7390062035422b806b04861eb438384991f0238ac27d884b087e3a046c4824f037e4a247c189f6848738ac27d809b813608d60df824f03ef36ec07a8894813713ec5a0406b809e0e0c01884fb08ae212c06a911f0e72051c0358dd3132617ac4619077088e12f400680e9035a170c094863b08f6026c18f92ce81374a243d68709049232d46d4406b8e72051c0278457109a212c01880d5223e011c03584bb097a003412181f7037e19b411a826501361eb438482152b66184c30780ab0a2239c204dc13909f6212c04d8d5d2b910996018884b109a013c39c8147008e090c03584bd223e003406a845703ee19b40d581bf049e3ee430786151919092e1fb8eae846b06c411a42438d4e07f20fbc1f70362198c11ac5e3118a4cd20fbc1ab10960626944824b256a32920bfc24305061c143bb81150ee10536228826504ce085499f406b8e72051c22b81ab1096447c5c38fb10e0e1f840068ecb0b96178c035928904964ad4853413983560bd4576406b978219b47dc8bbb2045013e39c804f1f621c1c3f0806b1d96178c2f5813880d71ce402787070f5a115c01884fb02fe0352027c03108ae21340d5884b01aa1ce4027824100d638ac0a69053040206240df81f700ee28a45528cd31a1507de53d8a250b7229f20a6c24109f603545de814d0f5a1c241008189035306fc04641899c56093c6f58c712419053671584fb011101ae027911f0e7212ec25e8147001a011c03581390cc6178c4cc90230312085499a8863270904e622b8031109a2ef427d884b01aa04e4944808a827313ec0df96090136222a035d11f001a115c01887390f9a414c10a9023133201ac0df866d12ea56cc2128b610a4e18e2035d02313321f340a3884d09f606ac944806b0b8621840a681391e863a7c97d414d8156032c031858510521de4a15406b909a06ac97a819301561e8c0a6404f8932115c018911f0e720e1c02781a90e12080410a806b135607dc960938b0bd609d407485c3032606340558129018209247a18f97261507de06a8e2b1f0207dc552924b155107de0d5807701ea3a02035c84d01aa2ef40358e2b09f621340d5884b011a06fc1278c412b622aac83e8a8080d701ac9c541a989f603543d687cd0fc20034035817f9c560222046c08b19a62cbc563408b9daa3072044c7750ad901ae2f580e910e22664467404f870e1ce402184af0966013c3e687051795013e02183870be61ce488f82632e2639cc426884b00621c2410a92ef1cc6049c0d481af0f46233c7a18e9f07ba1dc41f489c7104d00c639c87df13a201ac018884b009d01a64dd92930ee1013e01c805725123c04a97403180d203f439c87df070e01ac5fb911f13a2203c3848215009e015c01c884b035621344c6886100623e0401c928901122b2443b89f68113224c645803925121f7c3838499011216b431d8f6d1cb21e1420e800d043a251c3bb83a1011602b46e480aa8117360c43590e0811320d442e80879aba2a02018c04304c600c4b8989bb185101ae45a898c80d301ac39c87df101e1c24100911f009e00e40348ac914fa3994036c84d14c901a603580570e721f7c4e8880f223e013c03480f514ee29fc53d86191a7901a603587390fbe) (ReplayFast.packedGroup 6 0x168c56c884b15b6043451785d11ce62ae424085d927f917462e88ae1116a03544618aa71b6e06aa2e8c84b15b61e142e88add0ad6035445c8aa71b0606aa2e8c5a310962b6c7898d5d00623cda2d1c10d145e26ac570805701aa17c44258adb0ad62b741d08457118a013c53e8b4702360e0e42b8eae821b04340d5431595c236b456e410d90962b6c05d83150bba17442ed8ab915922b6402b8ebf01aa2a9c6e88a7d24aa115c460810d15b90c5618a83c9142a0e0c05d884b15b6342c80285a31a662b2400e8ab90e9e051c7288ebf15ba22e446187ef02710c5650a8383062a0d3c53e888b1e6e4c6c2a58057117247dc88391b324d6466218ac0bb0629285605d8aa706b20f0418ac59d108e0c52504c88b07822a9a502c3fd20d1280642b907c93fb274cabd4109819a04224fccbe91ba127d620c88ab0abe1354b8381970326499a4e6d06f186227324f8c72b1b5e2a148d449cda4c622a44e688ac9227020c03f80a8841b234c489820c93db06bc977812293d30d5470049e5a39600324f0c08100fe1304009822c93bb1eb436649cd939a1f9420f49d981e246d24eaca130eed2736ade84289397020c3ed919e93931f843bb40e381c62b4a221c0a9001a110c456489b867602aa20fc41f1135271661f8d4d25ee00324e0c87b0f66214c91a8894937f170425e9334936b046c4da49b9937200324ded1f1269526e620b8e4c936b3d3458348b1917a22c24d6c7830f0220d24d4caef15aa57a431e803915c5269e48988d2934b3d64445475194ae1d4454449a184ee019a4c5c46105e60eaa4c4ce0315e5235646a8834930f2b1c32445d58baa2bca4c1d659085525e69a9845a8de70cb432586f315c1012e0258ac09287012c4a140d180963d9a014c029009603424bbc029009645da367c02900961b3a437c029009621ba04cc02900960262158c04b00520ac202ec02900b9249e014804b124d25d6025802913951286014804b094102e6014804b017125a6014804b21ed0726014804b039113ce02584f292a7012c886494b8096373a49fc029009657fa46cc04b11b124a6025802921350f2e02583ca91f7012c01488fa8b5300a402585a891eb012c014969e8a47012c014852291e700a40258f7091e300a489747c38052012c3e1401d8052012c00e48eb8052261a057c029009602ba474c04b21ad239e02580291b99239602580291ee9238e0148f9888f300a4025847891af00a446b40018052000246ac02911a92376014804b1639234e014804b11e92276025802911e121ae014804b11b921a6014804b11d501c6014804b00e1014e025805290bb012c474483f8096239a41ac04b11c9209e0258f92903f012c5b7480f955221ac552478790fa26fa3bac9ab2c46044a366c71d164d19c65308db7154519268428a688bab29ac4d38a508b6f06bc46085f1025221c440881970d69169e41793a705e115b62f7905c8a4f207c169450f868621a419f44e98f9e498c49f8f2c89c3064c8cc44bfa62e2a7a24dc74d09f111ee39d895288a318ec331865f1b962264006827f16d50ca60dc85e906524392121c1ad01d204920fcc8bd2532090a048c09103f110fe03380c5142110de06196e502490fa62f485c085e70afc179409d87260e640aa809c86fb1de47304331917e198435843298b06503451382678cbe198c0064263a22e0ca45f0425383723fc2121cedb001900a601489d884830da44c1423b9dba00be6a69378805b1cec015c4b50bd241da014c253139a090c4dc8737048226f4014802b005a26d40178ebf0b4e17b44c989a51352232c4d0960701761744083402f805a26d412989cd048626e44e2802f0072213445c89c113523e844d083850dad00be12089bd138a27743208855005e4b32016c241137a00b4015823b135a217442689a905f20d2c198423b885e094c4e68243137208ec02b89dd109a115c4d4811310963b644ea8785139108ee4e281ab048226f412989cd005a00a442589c908ae269411d8623206e1b346c14243848226f413189c500ae277442a824284c7212c4e48481048240dc4de4241909a098c4da8241134a094c4e68fbd1372212c4e4872306f9090613182671342094c4e68fbd137200a4015884d08ae26a412091b084c7094c4e6826310960fa439c8383009e21c424d80b30bc6270473089c487d3269412989cd1f7a26e442589c90e46099c4d0884d13520d6c6b0426784a627341318fbd1372212c4e485050bd621344d689a9074226941a6826687431ce44bb42678e463582131c8611096094c4e6826713aa22d4461884d13ba26d44d4887304c627041d089a5016625d430a8ca08743212c4e48253139a1cc41d08723151a26e21d0c8c3136a212c4e4884d06fb26a401680290475098e131911b1389099e13389b51172277442589c90f0a098c90989c484cf212c4e487850ff2098c4e2842f119e00e473089c084c7015c46088c513ba27544da887310962724597826684a71bac4ec825310a631cc4ee425393b2098c12989bd07420fa44e487150e2e26e44d292551ce6179c8d68e5106fa06ac120896887d3212c4ec43a193b242a435c909486a722ac45494a312fd0c661b5840f1f1d0bd633991c685130f348af94e712fd09d61b7878684c72764016884b1392098c4ee82751c6a275213ac26704c6)) (q (ReplayFast.packedGroup 6 0x18ec12783951e4a11fc398872b2876368c5734395901e093c1d890b10c7600e401085a3109a15ac533812f1676583430083950f62273471845a380721c4431d87310e721cac5768a4d1eda0b646798e428ad700e41d8863b18621cf45758ccd1ed9152e02780b28a7b0cac60c44f1882629b2270d0b1110d0de63a6857f0a050cb6091815f01550c0e11696e10fa61dc2144cacd15a60cb49f58cb8830f12cc2bc8500821b061c0c78128815f1d34181406d8e661f5411a9392804313c4570802100ae212c56d8785015e4a240368a65051226c2036c02100ae4a242788ae110962b6c036854b1ab901b60368021015e13c4570810d1496212c56d91f70fbe42f456e40af954e13c4570884b15b61e14057810d149642fc0d5406d8a7a01b2144c3791172015c5e4915f051213848fb453d89e22b7c2d18ae089e3212c4268a6509e22a9c29e8f37183e2cb229ec10d1496213453284f1154e212c56d81e1004222d43e788ab1ebe093c20c8bf314f913c64268a65004222d43fc842f09e228bc29e8ac90ad62b7c74187cf1b8622aa2b5c84d14ca0434525884b15b602bca60453d804222d40d044f1804222d40d0884b15b6588c55c80210902015c9448ad91c2a2b221d0c73113a102be425810d17c62b840108a4b15b622d4388871710022b72010c10d1096079c56c802117c617445704021815e093c0868a4b10962b6c0108aa7109a3d7c532402180da0e8457081e715b200842eb8adc804302bc12783a1076e0434525884b15b6078457081e715b21ae43cb8a7d06da00845c98ab8874321341d08a6488830fdc70043a1815e093c42595b115b502be0f38ad9263604344258adb0bba213453284410a7a2a9c1d08b2f15c223045968779015e105c20a914b001a15ec27885a6815f14f455381e715b24c6c4258adb109a29940868b2f15c22cb43bc88c10742110459b85dd0ad61884057806704f243145a987f51dca1f4c8be40af8a7a2a9c2ee810d1496212c56d81e715b24c6c4268a65165e2b8446085d1165a1de422083a10ad618840898ab903c225f40b1963521e2089c19f8373015e28ba2b5c29f266e0f840b190f08a7b11041d6810d1496212c56d884d14ca07840f38ad9118a0f3c29e8ae117c61e1485c834906b60d345178a7d0522100c9b28ed08a7b11041e8935303ce2b6446283ad109a29942ee810d1496212c56d853d0ad611242db8efb1e8a1cc43cb82e7044e0a4453e479783c20be41a683128b6f04340108f0f1572292c4258adb229616dc934456b8f2e1604462810d1496212c56d8a6503c2526c8a581b11ae611841c2927e8a7b4d4c3cb8407080a10e48a582e48883213453281e715b20434525884b15b615ac3f78a7d074211043bc8d4715ba1cc44c992328883213453287ef074217744cf853d0881267e4268a650fde0e840f38ad90ad623042ee914b0f9a101c0d88add08be0b544cf4441821a21342b58a650fde0e840f38ad911820b9416a899f15ba1cc42208aae933f2134532810d14961fbc53e834d03ce2b642b585d11096352c56d42e5a93615ec2c082e500191fbe0f38ad90ad623040868a4b109a29942ee931b054a2a9c1ab83c1165a1de43f783e3082e10548a5800d0af620bc16a84328fdf230472783a3074a09e413f8b1b0c42089c1a3818f22962f7400646218e621f34415456b909a29940f38ad92636212c56d8ae1165e2a9c462856b054b0db46098403054a4eb22b5c1e715b2212c56d931b109a29945708b2f154e15ac1f185e3109a043442592448bc723140dc925a8ad72134532810d1496035453e834d05f2079c56c931b0ad6178c5e3456b909a2994086884b15b603545708a7d03ce2b6498d8b2f154e23142b58add1592336c517899303720e1439b845d1e1e101c37845dd80da212c56f81e715b204345258adb0b462b842e894c08baf0434525884b15b60efc3988ab9132649a22e8c10d1496212c56d87230e2e2ae41df8adc8b47212c56d810d22d2292a1d0caa710962b6c0868a4b0c4229f218ac7b911b9079e06a884b15b619fc944831507422b2433f8f25251203540f38a7d10962b6c4268a651b6e43d45538a2f2c46381481b43a18cfe079c27d928901aa29f442b810d1496212c56d884d03560be40f0834d1b6e0c4c55383c707421fe4220805d15b91106461810d10961cc46e9924487434a2406a884b15b60c568938ae083cf19fc06a810d1496212c56d81e7251219e451785db0356008c50a8ab906da179c89b8ae11f3e175a0f3c0d51592215433f810d109a06ac94484fb0142093cba28a08821b04344258adb25120c5456e81e715c21e141d08ebf1572013c38f8cbd15bd0e860368aa703ce2b844258adb021a4a2402b84fb165d079e18a8add0e720434944805701aa212c42689ab14ca28bc1d0899f0bda2b2402381e70d4e29f491e8aa687430c5456e884d14ca043494489ab08ae001c53e89f9154d0c56086928900ae03544258adb0ad62b843a588c1135621345178a6501760e84564899f000e21c4553837106290e86086928900ae03544258adb0ad62b84460884d14ca26ac37585a507422ae475f84410ef244621d0c10d2512015c06a884b15b615ac57089ab145e213488e8a64862b374453e410d821a28bc2e88e731572212c56d85a30bd626441d083148b47) (q (ReplayFast.packedGroup 6 0x188c0978387008608e47158ca92a924cfc94989bb130501a627094bb0bce008c06a8447037e008431f81ab10961d3c26484fb112a22643d683e309be32a4034926f027208b43d993eb1fa901a606a84fb0c7e179ca5d84df112a1eb4185874f000e0bdc1c3804300d2552217bc58f0c46473c17b44df9b96001c26f44e18bce1d3c5464447849e0e867bd802286674fac53441fd950e4fac54041a18c7e288c69f8a5e825f13ec0118623007a328485b407794c6445452d402390962b9c011802700ed008e573802300ef4a2403b8aed0f0a138207cc03101f1008e0118fbd00ee00e406a81bf007a169c8304077804601dc2f38749109606ac5468ae7004e00842c7812f1462068453f868d07822aa45b688c3235a2da20d0c02300ee1d242f38a8d004e4a240d581a101aa07f446185dc83fb008c03b87490bce2a340139289035642c4438836d19422aa20d0c5e7116a494c26a8de8825f1d242f38a8d15d2212c57381ab2c462aa40978a7f06e619e445a8870825f0f0435c885b17021aac5788a4d116a264203bc0230e9201dc0139289025e2bc445a884b03562b9cb7b85f32c4639cc4388aa9149a0dcc1e086ab14fd04be03b8027251206acb7b80770356009c01080232c46177a03bcacb00461d2403b8021025e50e4426962314ce2aa40fd918901a904be0978aa900ee21343208a66825f01dc01080232c4621345b88c3a80ef325c01e8acb004600e40df80d5049e21540979623286e3efc7c180cd093201da097d045155101deb118a31169a29fc1b68f3f068210346a6402380ee07f4461884b16522b9c011812f0bd6374c00381ab0e624944526412f866603540fe812f15763e04565803d0342215439892051f050cce0fe812f00ee2aec5d687cf074206820fecaed0ba22bb4011833303fa2b2a199c1bf049e00e406a8027088e141442688db14fd07f60df824f007203544258ae70f0a2aec38f8b29216226042d288551aba00f45f2862d0c56226483088e5141a29340ef86d8825f212c09741a18c022ba2097c12f15d62b9c35d8ff316523e0455d81a101664bf452641a1a51231d2097caeb004601dc2f5884b15ce04bc46180071ba629347878da70e6229fc0d08ae925b20352097c84b12ad008e0d580770046212c0fe4023861613fc576830b14622aec85880d50b6e175c01081bf049e04bc1998a7f08ae2934011900c86670d3c8a783f701a6215c83a897683fb011c5188abb03fa4aea03bd0b115522134533863d109a0ccc57686810c4222d455d860100ee2ba2310c8b5016217ac4c88f1d0c411a0606a86810bd61c4c33c8a7e8e2721345338aa921625502340c84d14ce2aa4565803d10aa19040df87428c8342c495e463d9b6206fc95e462180123eb2300cacb007a26da199caa921620cca2efc61b0bbb36dc55445d7804e17462db802089ff13fc01c8ad90b1e4a245b945b790ee186c6ae900c83870eec472416782ce070a2c4c589148d0efe75f83be8b4f06fc506884d127115ae0a283a488ff2a4415e88dc834b11fc0d245479a6206aa2a1c7bb132d13be2a3889d2d5111fe434890a8887156c1a1819918010e565ab80268697216c3898c1b1ca6150c46b903e81f300e43ef87090e0e12cc257910901c70b1c67540b1916a01de3988800807b212c01e856b00ee02c407180d5007213ba03bc03d00ee224c79281bf109a093c07c83b71096375a03bc077118618ec06a80390b4e4a24127884d1ae203e2071c03d01c6510a01ec63b00ee2e9479280d5007a06fc127834b1186213439887cd20a603e45d78fed161e29621a5c84b00ee18ec5d280d51e4a06fc127884d01f202c4ad8944281c702c44498f250ad602cc1ca884d22d203e2058c0e315d901de03b80b110963db20fbc1631dc902c603b802110ee02c479288b5101e213459d8b2f01f103d605a80bd11a901de058880f0072233c06a8873037e093c1a580f51c56110c3a58027109a03e403b81f704021eb482993e901650d2e1a58443909a17421a5c457007902c631d844308fe15ac6188f250bbe11fc2b58443101e02c431d8c3101aa0f9c792884d01f20d2c1ca80a106ae21546118acb0d024f621a5cdd5004d02c640784430c7611fc2b58c3101aa3c9405880f51c56213407c834b004e414c1008c7088ff11fc0d585b70616174601c81bf01aa093c050885515963fec53145b78eb611fc42580b288ff21d43ad884b251208e21caca4d072a2922221c44308fe203c91c824e888711fc0df863b1e4a22b4454841d08861f942b585a309de2bb22d1ce61004115ae575839515a111fe23f905515d911fe071878523b20e56320863d01aa00e401040b1872a02c406a856b01c611fc3c2884b288511fe07180d50c823c94388880f0c76168c23f87390e6e292466b8ab68ad702c47928731004d02c61ca863b0072008443b861901621cf461882388163203c1ca856b049e00e401086190c7a18ec07188790efa1e145688f6d13e21d143888a49249a2734058952c8ad700e4010863d0c7622b4454841d08861f6c3f280e312362b421cac80f0c760e542b585a30b4f22b4454841d0fb6110a2d1c1bf1e4915ae576856b0b46212cb6b45a395962bb42b58ae910b21c4431d88ad115241bc20e84430fca2baca86874f1f4a2aea2b5d0b10e562a645734395901e) (ReplayFast.packedGroup 6 0x18ec88481e706fe174a077c0070072008443b80230c4606242f5804d010601fc3f582cd059236e49d7910901dd0626059884b00ba001c01c802110ee163c0118623007a062445a88a310be01f4383849902bd06260d580070046188c0c48739150a3bdc6b8824e831302cc7c0803d00ba001c01186231e1e062443388652e263f3c90141899096213401c802110ee2a144c68ecf1b5e1eb468a807d18d60dfc2098cc10ba502ce425805d000e00e4010887700461cdc07c80b282bf3e0404392c313ed03be395823881670dfc677405d80ba001c077814700be02cc08888b9115d051e9bf897e8167001c02e80ef109a00e4011805f26d602ca02fc7e90fd6017c00641119b56107a077cb350046188c003805d1d1203bc01c80211af62cec9f5884b297d03be01c802110ee221c3bc83f280bb057c430818910960d9c1a4800701de044474480230c46051c02e824f1ade4a420c4c00701de044474481890072008443b858f03b61064127884d109606acb0482fb1092451c35c958c83b7001c077817a8223057c00383730be6076c12a83ad04da2a8c20788b908ba044466f426d909a0f045304255800e00e40108877265e008a0edc15f0be6172c077803d03b6212cb8141e78c4634e20edc0070072008492f8022831331cc003415f9096213400380ef1d12057c0a3417b915a49ac8ed415f81de001c45a815f081e0db418b881704aa3c54456415f800e017412788b5109a212c07783250356057c3a4887106920dcc1b88a3f20624a447af8ee682bf001c42588b5007a00e4010858f0046188c7c09703256a37c44c89110828f001c01c80210046051c55893eb1555051e00380390042008c311812f90ee39844458ca1210e52fa077c12f1096001c01c80210b1e008c31181ab01de179c95a40ef8356001c01c814701de170494f88b525520622077c0ef000e06ac01c80210ce625fc20f833f058e1dec6bd40ef800e051c0d5803910c6219c9ad8339115a19cc4bf85bf09aa03bc0c441478b8619cc33a841f22564cea097c00706e617ac0758f951f1e0d0c3398ce88167188c941405d916a27d4837400780ba001c01180d50c4606ac1d080b3025e473c06a824f037e008431f858f0356212c55592971be219e45518aa50be61d240ed412f849e06fc01088c3098e0a92059c3a1049e06fc01081ab000e008c0598fa1025d02ce06a83a1049e06fc010858f0356212c02e80070046188c0a386791ed24f6413688c31fa202ca0a3c0d510aa0e8412781bf004206ac01190bb00ba1cc41d0824f037e00842c781ab1096008c3118147256904be06a88531c8219e451a405d8046017400340b381aa215433c837328921b5c55b405d81aa13ec42681ab1ff6093c0df859703563fec12781bf004218fc425862304721d6c44583c7075a3a5460e884d01164fac7b7836d1826100c9d682a50ef639bc772886102be11641798fa100ba3aac519406994c202ec51540079096001c01186230166008403494bb03420354011863f09f62254311812f0c7e43a43d9867a825f008c31180d50c7e13ec44a812f0eb63a3c15e858f0ff205ec55e8af30bb211f404a88dd11f239843c98293111505ee2c78df1157e1ae42a3412f967237c498e406980460354059802100d2001c27d862302f604ba0d0ca791be22a020bdc8c30e62307411c8779009e1f3482988292422409c11281d30ee504be42680d50c7e13ec18f8895057a19ec311888b183a0a4c3dc93eb1ede2a045348e8f1d2a38b2059c84d00d2001c0bd812f016505ee0df824f004e0354050831f1c56290439888c31ba504be01381bf049e04bc7fd8022825f035452d8857009e0282034c0070046188c097806903cd04be06a84fb0c4618fca768df110d901a627d888b037e2134b04405d957a261469c8942800f01744258023000e01a409780d5004e008431f84fb1af61fe4a5d80d5113253b4b1e834d03550176034802700ba008c003812f0e920354010863f297613ec311884d1186588c0509437049e225444c87ad07c63e1417682e71af60eb460e8779105215fc2bc806716be003202ec84b0046001c03480270042163c311817b00ba28cc4268f9b14d10176011800700d205ec01380210b1e188c02e8a351f3606aa02ec023000e01a40bd884d0bce008c0038069025e1fe406a80270042163ca5d84fb0c460684217913703560d24b94862305f2221c7cd879100ba28820d0c62305ee06820bdc12f0ff203540138021297613ecb11884d0baa261c31f889902f635ec1a6c3c1078e29dc52282f9069a01760f0805c827318fc967412f81aa009c010863f2976212c426892f025e01f432d8988825f163c3118f9b254501a639b814710961cdc00380d509f600f4715812f00d2213449c81bf1af212cc257889519521eb4384910904fe0892097ce2b10961cdc003802301aa13ec311884d0142093c0df812f093212cc25781390ef20dfc8d590530f9a08940e9910882734bfc56b412f9f6208e2003c02309f6188c4258007009e08e2034c0230c46124a003c0691c56008c06a8447037e008431f81ab10961d3c311812f000e24c4685895b0be6076a003c0691c56008c06a8447037e008431f874f09f6188c00382ef1186172c61e8f84825f01a401180d5088e06fc010863f03560c2c425874f09f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc14884030bc6263c11083d11345008e004807d003a06ac4258019000e015c27d80d5004e1d4c4c9808c803b001c425803d0042015c06a920910960dfc027803d0042186c0048007135601f41c385f10356006402b84fb01aa35c4445808b049e0eb446289930372539c2f196b9003a101c12d86f1001a197c5ac85c11f5648ba004c1ab10960064004803d0042163c30d8023146659f465340239096002401e8021000e015c06a80232412212c3c2803d0042186c2c781ab0032001c50f804d09022a8c3538ac2809b01343538d2d154501366968ac28047008c4258009007a008430d858f003213642d040239096002401e8021000e015c06a9209003201a424081ab016a02ec05e801b1096002401e80210c36163c003805709f603541bf87910f1e013c41a8a3511e2214c38a830c801306ac00c8023009a00842c7861b001216240f0805d01760d6c2d082fd06360bfc02d83c712d101760f08009145613643918d230b422e4c23b805c809b0134011405d8f221e3c35f80f4809b06fc12780270356212c003805701aa56c450786f90ef20dfc460873114a9008e0d5884b003228ccb3e8a4f017630ec01081bf20a2093a00ec1ab000e015c27d8d711116093c1d681bf0549006642580070bda015c06a80230eea23043a48871035600740898371003200f40109189023d00f62a580268033001c011801d072a0064010401d8e92160c3ba8ebf251a00f4022865f0cc600747e240238046093c003804d072a00840be81aa809b001c02b884d0046013406a824f09f600c4058802728921bcc7e6404d800e015c42680231d7e00c649c80d48047001c0df802300ba01dc06781ab01ba3afc46285ed119600c439b804c81bb001c02b802101aa15c470187f0819f001c03b8057004601740df802101aa264c03e873712622e644c440b181aa115c0278e2b0236022203bc00700ae0354011805d109a06fc010861b09f602c45378077156102ce003805701aa06fc010861b09f6022a058c61b011501de003805709ed01760df85ed0eea160c460884d007a017435686b50376285cb48816b031645d202ec5ed0eea23043a4887100ba21340df80570cfa3a840c68b371fc61a4a02ec583010206ec75d8cfb1ea900f63a48583077e4a34671855b0769008e0df8021000e17b401187750b0623043a4929b003246b494680450cc6436c00ec4d3001a14ec6254019800e230402b803d0bda1d24438834903561dd4426861b0b1e132406a867f022608bc8c48a7712e22aac51482f901761a341e383c90b425cc40698483003a20fc00c80cf1212069c081403d8bda1d24460887124aa0db40894023800e21340df80210c36015c06a803d1d7e3ef4011892e807b001c2f68f9f035606fc010861b000e015c27d80d5007a3284377403d800e17b494d81bf0042186c02b84fb118a00f402694bb196a01741c280771f72326c1d283a904f240d203bc00700ae13ec06a84510b85017646285ed00ae21c4a73805d1332003202ed4e72932003477f8c62809b0db420182a506820cfc1e88ee52c6a43c4113403d800e06fc010861b00ae13ec11c403186da100c1528341067e0f3c1e88ee507560b1c6b240239b6e1bba004c01f00361682003c84d1096008c0038039004206ac0048031117201dc311812f155500c600481ab007a017400380390042008c0268031016202cc55e8af71c2e2bd45d6926116f2079c2f5863b23a222a40de85c2816721dc31186b90b1e212417c81a0816300f40d58009000e00e401088770046188c954897f1ff6093cb34823880ef001c01c80210b1e008c31193eb00fa43b2018c0090062001c01c802100ee008a026c031000e00e40108023009a01de57993eb15fd0136003805d00720084011885b03f900260d5803d0062017400380230c4601dc0048c730099021e6fb929912fe1b52004c0091bd501de45a8039004221dc6ef8bad0f9e106c1a996091ac5013600380390cde008201ec03100ba001c01c8021004600f4a19804d01fa212c04387f905120ccc43b862319424fac4c28076810f212c026800700720084011862300fa021c0588acd154a588c6f88ab68163021c026807d1096017401880070072008443b8023035602c498886231be22bca058c0b1157e588c55640b1807200842c780b12c462aac8468a76816300e4010858f157a423453c40878356001c01c8a1f004101de2e6858f0c46167431180bd03460f1c6bd404d80ba00f40268077009a001c01c80211f42008a026ca23145a00c451a805d144a001c01c802110ee163c8468fe6806302cc018884b016200f4026805d000e00e4010802303f6057c7914031909a212c018804d016200f402e80070072008443b80230c461cc439b8f2318da021c87a8623050502c605880318046001c01880dc8163212c00380b1175a0dfc01180070072168a058c00700ba01347de80b10072008443b80230c46213442581ab253a317c6ae933c809b008c003804d0e6e017407c80dd8072008443b8623109608e2026c0ef00ba001c01c802100462134425804d007a062403e815f0e221ce442f91a91a920dfc66080dc831322d45e9415f90ee163c311815f09321c1c3ef8238809b212c42680ef000e00e40108877004617ac60490a3009a02c445c885f0fd64b841ce807d2582) (ReplayFast.packedGroup 6 0xe56003839500720e866ca8b068533089c3ea916b0e524dac2ad829926810e5637183ad069a093e01c937a83ef106401c824f03ee0e8a127c007049e106401c827b01060b2c16382bf26d644144ff8395074a10f41d08a5d122603c442785bf01d62cdc1c7851f0e8211c424486e51e750e8620c8395074a0eb40039654872b001c01c8419049e09ec165936b057e020caf78ee500c6147c1ca8913028e16fc23884890dca1b7c2c2882d2a090e561278039083209ec16389ff059644149b586e30cc222fc688836507290e160039521160d09ee726828500c23b92127c4190072093c13d8384849f505c1274385909e0e1437191852e460e5600390ea870b00e41c2936b072a03cc00687db000e2c1c7ac9566872b001c20c803905fe27fc1c2936b20de0e541c38389a8f20e221cac0070faa3d5c468818f17cd0e2606680070072311a1c3c00716210e16003803908320bfc4ff834d032e25fc07b836b06ca3d6478f424f8746093c1d543738dd2213c4fe40cb8ee2032c3b74371818202aa097c007115604bc459436d90d625221a6c34d10ee00821b3d69b2a9d0d4e0cc81950c26575c055434d807221cc08c4339982e404a17ac9af05ea0cce3ee800c866318648a4417b881e05ec4568331067e0b3c4bf433191525be44bf41118072008202fc14700be0444459431f87ee2f1a0e8c1d122650c6e38e8cd485fb0dfc17e411584fe46ac08a8490862f157c2a986ae861b05c41f042ff83a607dc73442fd9cc2222453383c115510bde040807f13710ae641f8932854b4e1c1a3411d81d63e542e484bb276e3e3c1a38427023a226c0a28fd8853712c400641cb8812396204ec1cb01390a4e10d8ec505133f8465742838572249a136c76f204e20b2132c7c31b7507e645e81f9202225fa0fcc8bd227607e212dc4bd050d09561b0833e849f058c007423f913a25bc291406d8b0622ec036423190561a54416422b892a07de0fb83aa841b0f0450082f9046107f61b5889082c35a640b041fb833210b20f3c2ef047d07862c1873f1051032e13f82790196003428592b90d11076e2029028837f22fc54e41bb85de0dd422d41ab8f1e20fa0d4cce727ba343a0d1c8bf176e520454e87e9001906867879070831741d444e84f28313391cb3c417d84ce133a0afc2ef23d900860108ae282b70364474412fa30a2342091c15b0795047e0fb83a2823722ec9ab4113889e1154191410d9a9a4b72081c40b08bd03e657789db160d03be0f5872f261d03763e6882c81ab065c3b540cf8d72306415d820c816b0bcc1d340b38f4a0772058d36d128e0032046c8871116355c14985291285022e2bd8581118e3f048ca893b031606dc60084e280ef178403b40898bca06e4198407d83720d941e6840308ba231c8eb4077896a1ccc6728fc701e21712034c7e712fd016e2088413001a22ec3ed8a9c80af15444a285fa809b506459e403d87023af2018c3610b0215ec7f08f5a804f0bbcb5c402387e2464200ec3ed140100664298a9120e62272004c21d1e19001e4268019000e015c27d884b035600242f8801d1e1e008c4608031009a009c398887106e6016c5578709007a1de416682c7106d016e00380570062002401188c10be2009c398887106e638ac00c884b003a3c3c02684fb01aa1eb4044403d8e121c1c11280131685009e00380191096002400e8f0f004600c402688c10be206ac02b84fb01aa009ca2480210c3600f41b9887100b608e4034914b010615ec03b8e9f036a04ac0b786b680ef1dc496a882e80d3016c33e800d00d206d43e98e9f294651cc3b8406982564d5435a8a1702de180a02dc1af01ce04a2026c8c10be2264c0dc83850252013402d9713032e1184412940c80b70e140dc88c113ca1bc2026c5f103720e14094898f118202042bd86f1281a1adc2ab855b0e0205bc23889e72ab100c600380231182006400e8f0f001206ac425805709f603541c48031004e008402680eb297600f41c2898f00b60176006857b0cbe58c202dc1b901d60b9c8f684610f1205b411582c903aa013e00896e4809b00c40138021000e00241c48019003a3c3c2f881ab1096015c27d80d50b86197c1de94bb18ae00f630d858f18d2175433886490d7212041864031800e00241c480231182006400e8f0f0be206ac3988c3f1a9a264c7ce8db9001a1c240728b312422170c34b877902461e8c1324023800e00240d5884b00ae13ec06a807d004600f4018838900ee0034026838510ce36e41ce877b00d20172026c007001200c41c4802300ee003400c801d1e1e17c40d5804d009e016c16382cb011622840938bfb0f4600840be824e8117001c00480310712008c03b800d00b60b1c00e89d300320134425964d2bbe58241bf805c80ef197c67840698ef20dfc3c2877115562a043d6860480b706ac027877b000e008c425805709f6016c02e87790ee20dfa02ec00700ae13ec444405b8fc65332027c0070032002400e80230062013401e884b00fa06ac02b84fb01aa06a4212404d9e1e17c446281b92566263c4df81291cde197c2df800d2cbe01340de8c010e1d013646285f107560a6a018c03d001201f400c801d1e1e001c2f8884b00ae00c405986f1118a06e41c29713021a262a01ec023001201f400c801d1e1e001c2f8884b00ae03541b988ff1272)) (q (ReplayFast.packedGroup 6 0xe408c863f004218ec31193cb22822b14003803927961f349f18af9161e1ca45e18b20810f188c043888b000e00e49e59141158a188c1e093e32691024e0038aef00720d34a6b8b111352021a046c2bd1295021e311803902322264218888a80731f3c046810f012607dc0438007162200e4944834d004226545778af91352032c08281151942438c42e8fa911fa2cfc4f98097000e26a45778c5d1a7e02fa065c0070ede1454009834d00720bf47ac80cb215e400a08ac19f0d0904163c78e60813f36342ca809f1091021e0038093010e00e40878f59069a001c6484087800e00e40878f5901265ad4003811503ee024c217810f0f9e00e44f98b51020a021c31d88b326d642bc0978ac5096215e44ac818d0b9218cc2b081c1014a57bc285806723e205ca097c0070072043c7ac808d15f22bbc6f88020810f001c3e7834d011a043c04980391eb2021c09788b3215e2be401087f91116221c87183c50f1e001c4ca854115de163c7e88ac5057212c45b18682831b12c41f4412f996a058208ac7cf022a04bc93782fe825f04540fb94a2822b0454049842f0f9e25fc459812f031a42bc20f800728ed0636003811503ee024c217808d0f9e12c42aa854f0eaa1dcc4168295139504be3e7897f116604bc0c690af03ee024c21787cf0ede2c94123418d8f9e25fc4598093085e06343e788b3021e024c11285c8848f15344e5422587c60922097c0070f9e25fc45983e3115204540fb810f012610bc04688210eaa04bc4f9877103a60894123824981d6001c52b8a3b06ba0b22123c8b3083e0f8c64c834306920b22112c97f116606366f18422825f001c3aa897f116610bc01c84e70b82378c2f481c1001a4a2431985610a2a03c4af780a508461454285834d11160eb4097411583ee1f3c01c82ff13e646ac0c68b5112fe4e2c08a936b18b2427a0c6c00703ee1f3c17f89f3019646ac09f810f069a00e40c6800921021cd484f8225181e0eb44d2418d800e07dc17f91ab0f9e27cc09f8093085e043c01c8cc3189e1ccc79f8d5b095e42bc236930b0ad622cc7cb8b370a56093c8bc818d0492091c1bc85f9018639aa004c0090e0d0bf600382fc85ff001c087809305fb00e454f8f591add0b260038aef153e36f451d42998072008491c8e61152907de0038779021e00e46f74115822a30fc006416192fe229473a409382c2001c0498ab282c3001c0468af91566058458086b9007200840fc8ad50b2a1f3c8bd9427069a54f20b0c1f9117a043c3e790dd170a4d84054410f8f9e22ec45586e3000e07dc3e788bb02c2043ca7f8b01007236bc0cc918518020b2484f849108de44220fbc7cf1176043c04681f7215e0a6215fc74d008617bc9004299a7ce001c01c8021069a509c25f8ad51b4a2be213dc0071512324c559422b800e2a244418ad483ef1f3c8c141619176294a046c08d11761f3c0b08ec31485058604688bb16b904be0b98160823f2d444f9827f001a25fc115408d800e1b2c04681f915660d3401c8f5922d90236003808d14762bbc365803900422b542ca8f591f364d22046c007132a1f3c3ca876f025e1b2c01c875b0ff2047c39f8f5903ee2c4413d866b069a22f4559808d27f909ee00387cf0f2a04bc3b7811f03ee2b5457780390042158c95341f78e7e00e40fc85e903ee14ac2a6930b08da411c374884f13a507de2f4882d057e0a5417880430a02140c258846c823f1f3c3ca876f023e001c5628aef0072008456a89a90b2a07dc98f8b0083ef45ac3948008823f001c09782690072047c0fc8a8915660d347ac81f712fe09fc54f84bf07ca0ec41c941f78f9e1e543b788b303ee3b0c59f841d13e60034115c5150aaa5b942e441f7800e07e4b014147869a222a097c7951535047e00381f915661f3c01c834d1eb2047c9b58bd7153d047e00391b3069a07e44528b9b1e3d043e45d84e881f3001c0fb8851000e00e420c810f01f2047c17f89ff03ee051c778836506c60c740978c0f1a1a063c9dd897f001a377c837855d0a4223442f08af914ae2c2c7d98dfa81f3043c20c8039010608ac16389ff01f209ec1b2831d1a1909ee00381f710a103e601c810f0832020c11582cb26d6051c33080f8828f001c08780390dc6051c778928904f61f749b5863b122603ac5778ab31a7e28ea13dc4190072047c17f89ff06ca0c746078d0d031e25fc8e6800c828f001c08781470dc607dc1a6827b05321f6c00680e701e63bcc1c4429980720d340fb86e3004245ec17e427b8dc600e4010827b117a0bf20a3c6e3083200e43ea936b032e051c48980a9023e0bfcb27410f800e10641a3810f043607dc79982991e220e549b5906f0f5a03e445f838481f3001c585803901f200821cac00703ee043c20c834704463ccc14c8b0b007200848c280f88533001c01c80210dc6371a087c00708320d041a381f7021e39a4109831d2185043e003839503ee10641a382011c9a089c8798299104604bc589800d0aba157c2e49479000e043a1cac00703ee10641a08347058e0e8c18e885084f701fc04184190072441499d82cb0455047e726827b023d0a6687986e308320d041b181f7007200841a682fc81f3001c1a680f8849f023c99b882c83ef001c1ca90b3083207dc1a382c71cd20d3442783a10dc60a648799673049d0e8601c80070741) (ReplayFast.packedGroup 6 0x164432388270dae46ec0878403063626cc2c8859305fa11a4496884f11ae4a9433c81d91a751c7e360887b10911c4e12386bb0cde0ff41ff8105057221ec17f82fd2692188c749887b135a025444e4701909e134a37cd1910571070e17f82b90f02041443d82fd012a188c6bf81c323211bce7d2818c8de32f840c646ef8822222a372c5dd05911b866cb8b3e8dab03241d5409f813e0b2435d82ff0c4617749a4467185f22cfc07c8246813f1aec065809f167e0bec30bc84f2549023641d884710820634259808d0b61027e35d86e10daa0bfc1b58403013e044408c86710681027e17f86170daa46ec1c384b3031a0c9407e883b108e211442080f90232027c7df82bd1fa616fc4a546e1848e0be49a446ab8e221ca435546df831a12cc88a46d58d76032c42786d48daf12cc66e46d5a54a043c423926505fd1b3e67b82248d771b2c1bf439f88060e8c14894e708b639a41cf43a987524d2c0e846ab9f160412353c5cb1f2a0e1a04dc07f03a2026a34ac11d01d6562c33d469382920e92344c2ff088e176477e819e8d0304542e0467da71a2ed439a821b12ce03cc0de8609275e03c233dc5fb0bce003233cc34906b63e3c087467786b6043a33ac87b171919ce6cb82c88c4b18947a34671819a03ac7ee818c8cdf0ae4336d19102090efe95283bf06720094186466b85f60f9c43d83eb0ebe0e4a252c4a51f0519a645d8f2c8caf4a9432b865d909e0dfa32cc2b90efa089232bd2a50072213c112878501951926394898c8c870dfc91c46418d821efc5d5463d8fb622c21a8c24706a20c3231bc38108c605b4092410d98020432319c733175118c61108ba884b71cd410d825a8c5f13ec00642cd93f60b345cd4621836a17b4357461390e6420a2eac8590ba916de20185b6818f3cc4063461186ca2532307c0611e8117fe2ff867c8c1b17fc31b400f8bfe003a0a7c5ff029d182e2ff86328a3717fc28d40218c220082303c60b0041181630780208c0356cc01040c9819200820a0c1410041144e28980208bfb181c010413d827a00820a1c143004105260a480208a1b143401045fb8cda00822fcc65d004117ce32c80208be3195c01045ed8c6200822f5c62f0041145e28b80208bcf19a401045098a12008228cc5190041144628880208bc70d3459745df869a3a522eec34d1941175e00984bb1e11113660993ad089a102487983470756074c1638227235203e22eac71d0d9d174e5dc88e688ff21f423f454387fa150a0a6c44d0299174643d886e8b8b214c61245bf90aa357a2dbc36b23ad130e5a184c28b4f020c6b345a384e624a20e1c3b90385006643e801882b7036c0ad45a1918e2c7a11dc7330475165e1b58e1281db05c4076456d90fe25d20a8c3e90ced03d642b8b808037006c07a409b82a2026a080c56d09f100a608080288b13214c595457f90fa2a422b8c8bf114d02be1b280ae8acf1d344b540c7a1ce031a126c7470499028e39d80a2803f007c4b44555881647a20fecfe103f9061e39981868a97215c6384547917a201a295c07f116d14961b086e08a471f5c7954237a3c208da290c72d1039147e2f08c868a2b22f48f3450b8e8e5872282c37519f1038639680e089ff179447f40fb8e5e03ea16fc06505bd13ee2f0929a89ef1f5496e44f588d6466a279c489208d13a66a6802489cf183401044e38c2600821a2c213068913866ce802089b3133c133821709b1137e2e4854f18ca130226cc0eb06de0d0a1b8d6e506e1001e003901680af001c02b44d5800e569a269c0070ea112fe0038f108967001c4d44493800e12fa248c0071f6d012e003804a8907001c2b34481800e403a23bc0071a3511b60038f288553001c1544457800e38f2228c0070c850b5e00382d6888f001cac4443d800e51d2218c0071d61108e0038fb2883b001c404441b800e5cd220cc0072bb5104e0038fd68823001cb3943f3800e58fa1f4c00727410f0e0039514877f001ca5643bd800e4f2a1dac007298d0e8600394d6872f001ca854395800e4f021c7c007072d0e36003954c8717001ca504389800e509a1b3c00728f10d4e0038cf48673001c8204049800e012218ec007071d0c360038a5685ff001c57742fd800e2652164c00715650ae60038b06849f001c1c54249800e0e32123c007151108960038b0a83ef001c46441c1800e21420cfc007158906360038ad4825f001c2fd4115800e17f2087c007147504160038b008197001c57c40bf800e1d62049c2610702011a043d07908162f14050404d800e10bc5778623201e001c0498aef010e1764562914100724f2cac48119085e0d34026800715de008431f918111322a241f18b9b239e29c2026c00715de188c1a68f1f283201348c580c9018625b2026d419021e01348a58ef50195021e003809315de188c01c8119085e23341a680870c7618fc01080bf020a1eb48a58ee1201d0416003834d15de024c0828086821f04bc0c68b3d022a043c77c418d93e63d141408b2502860ea48f088ee821f2cf408a8ef5061a043a097c04d28323bd408a86130a225abc8f8810e822b050c1b380c8821f2f549a58bbb06a60032082c00715de00e408c863f004218ec0498623132a0d346508d6f111629c459f83c3009a50645e18ef515f209cc47a82ab06720034065c525029213d41a940bf800e))) (q (q (ReplayFast.packedGroup 6 0x3214ac8c7052a003418d81b10492117214ac11105ce116c124914503b1079600e8075022204640a982b9078636ca05ed2a5118e091c269834f0e820bbc0878eb903b6251200ec37f048e197426a807502220ae408c83c30d964a9417c82c910f60bf43c18781082200746e88fc3227a02f449f4155852a0b8421540f5a7ae003203ac24700360ae43bc837f0cb2055408c80f5061a079446386ab00ea06dc0d89099020a081c66a89b30e3a12640cf85831066040417695fa834f02e40cf4075803619fc1cc81e5085e0ae43c082fd0f0620fc4848659048e04b41bf815502320f0c07a830d135a1aac3bc815300ea42640ba81a711021c040cf8713031a42b438f810f03fe185a395c14503351c7e20388c72c6217942c086b101da1832389c58f0c96173c44f849f07fa2272380c1e50036196415c8247025a0dfc0aa811901ea0c34355877902a601d484c877f0e02043c71187c103191c0630d934914ea14ce685818c80eb0ae41238119061a1aac46381050a66081c9a993d719aa26cc38e819f0e0207843fb855f16b25a542e585e1021e063432580748a67160415c8105118e0c3408c883310520b9c918800d0abe157429981012ad2067a35dc5831b2119be16b859c87330dfc07a82b90efe091c427934909a60be4132c3c91f75054e32c801b118e0dfc15c82fd0ef21eb40038729213220ac414817505da16043e1806702a626b20f2c1550786046415c888105fa0b2413281e504c3355c4d641e58f8a174207ac15502320dfc2c78247057207943ae884f01ea4a920f2c1e5031a19641bf874102aa0f0c08c812d003609848a28c3f001a082418dc741118e0bbc0d88c211d69098632c837f0e820554096801b0ef2099446382ef0aa2308448b935327ae09840db8de684cb0f0c08c820988263aba0f2c15503ca1f0408c41e582aa0f0c1bf858f05722204123875d109e34c495241558cb204b4371801a825b006c15c87791e7a124c0f2865906fe04b4088831b0b1e1aea096c2b90f021e0c2498b3f1e7a091c17e811907860fdc10483c302320dfc32c81e509262cfc79e824700360ae4096866f10921d843bc8729213205d417e83f707320e4c0aa8265135919be59f824702320fdc33746c98e821b22237d1950b0258c2096c01b048e04641e1837f0cb20794249877908de04b21d7c9e9021d04b62c6818d0be2231c09684e30c0a17ac2f68067075e0bb42e485c118c6179434d8bd92e5e0772096c247167e0fdc096861688df2cfc1fb846e8d931aac1864649869e043a237c58d031a17c4365884f2692503c09684e3075e0f962e085c90bca03346df810e875f11bc819412d967e04b4a0242098b1e3f0c42486c90ec223cc1cc41e58cb2197426a92a5048e2cfc16483e500360ae41bf86cb0daa22ec0f284190faa19220f2c7830d960ebc12383e505fa41f410084f7020a10741048d93017a07945f946d58592091c08c919104191aee08284191c1d07960f2890f12a519e686c81048cd7453c59f45f787c6117c22d81b90491098646380270e820bbc54b8047122e0b3c130431b8e5217da00dc01b0cb1070e7d092a4813f37840c6401b8036046435d82b9013e070c08880cb109e0c6c234c4111af50c6e088858f020a1b0444081f906ce21220e1c01b0232044435d80cb05fe4d2432c86190e52200445e86e480371aec00d934881f70bfc22385d9070e1edc0cf401b8cb2070c35d80cb0e520ae404f80fb08d22cfc3358c3f05fe006c2c781c50636076c23a81490bf610ee27186050a5e10ea23ac00d0c120e7436a41c58bae31f42fd89c48037032c394866b187e1de417f868906361e0c3c081db0c4649942cd859d021e11cc3db8373033e071423a801a8cd7224c43d818d09660e842c688950eba2122234c2ff0c461aec06581c308d21ca432c446981f611a40e18659112640641d083c3138a03cc2fd84911dba1b92234c2ff0c7e070c35d80cb08d21ca439682251a72067a234c2b905fe18fc23482c9112603ec80c83c307420c340e1833d1f2219e429ad031021d03ee07d865888d30ebc33540fb8d76032c44981c308d2021404f82ff057214d407d818d0b1a21ec424875d195503ee1f191450e5e30fc777800d048e0fdc59f80fb042a1bbe4468e4d0976063c0c985c881f71cbc5cf870d0976024c0f5888c81270bbc0498d36810b1cbc1d083c301f6086c04289c48a6b451443d85350b09021607980848b0b12cc44c453585de032c3bc872f10f630fc0068db30f5a1d74416902b25821c244248585042a163c29a86010cf61812234c1c30d76032c42792a50e5e0ae416486ef004a091c23487088ddf032c42792a510f6224c3d68d4d0fae19d416482ff04361bbc59f820322ae0d1c83d810e8ddf0f9c7698c0d021e27bc0c646758786104c6d94469840200720e1c6bb03860bfc15c80cb0c4621ec42786ee83b31d0448b882b05a2309a0e1c6bb0196027c0ec84690572041436b81c3109e4a9417f8675048e100c1b48341247627ac07980f10cf639340068513028612dc303927508e119d643d82fd2322025474783fd113a349c4d641c383862cfa234c2b9020a1b0444983bd0ce9076615c86bb05fe076418dc0cb109e104489a41d983860c3415c810511260ef404f86bb01961c4c38f8cdd167e164c17e82ff0c8a) (ReplayFast.packedGroup 6 0x43c952853303621ca4463807701e631f42138c7f02161ba2080c37f01ee02dc00d88c7003a1de4080819f021214540ee84551066245c351810288ab0bbc1768f0f08a641c408782d708a9077636587411e1e41c408782d703ba0bb4229893d269107763a0830d033e3c3c838810f00760b5c463861701760d6c0b88b3f08062f7c22f4171876e0a52084c2b9020a1b040c685cf02e204243a0830d13ba231c45881dd02323b04229c5eb0bda019a0b8c8c70b0215ec3518fe108be0bb440c8067116217b47608118821304140c682b90d82231c419882905de1eb4366830c82030dfc05b801b118e00743bc85830e7e0784b4a883305ce04240c6838f020214543fb41018ef215442c186150aba486c08041098e7e231c2c1883305ce1544b4a804503c214542f0845281ef02dc00d88c7003a1de407b810906fe05c42c1873f0bc220cc22786b482e305c41d983ad1e1e41c40878457079e0f5c59f82952549115e0b883b31e1e41c416b810f00ce17ac22ac84f087324f495243b3899e0da43a08551029e011c75480668213007407b80b70036231c3bc837f0766042403b89c5081a06c40798eef0d662f142138c7d0b02042c8314109876603dc05b801b118e00743bc851508720424267836905de112e2a88047110a245a21cc40b0872245a00bc017001904261bf80f7003a3e4403a810887670dfc36580f7075a006c00e87410e7e0c347879071021e01d459f904f26910a56827830c82132cfc087830d075a413c30b40f7816e006c3bc80f70af60a54084837e852b1de400d80b701ee020414a801d0c7a04640c6817105a60414003844b07660dfa225c57b118e3ae441482ef05da157403385eb0a72192c080842b936e067a1d9c7410e7e0c3417ac6cd033d0b4e00d857b118e1de43eb88290e520dfa14ac2b909061b0419d810484e306c46a640f7803a006c28a80f70cba4a92084c8c70d660fcc2278d9081ef04640c680b7003a006c07b8b3f26a6042408795f100e904262c088c703fa06e462a81050d66067c3ab85ea81ef0c2c0c683ad003a3f8405b801b118e1de41c882fb06fe03dc08781b906d63b448e582ed001a0f7c0738ea5033503de662904d0e820c3205bc37f0036231c3fc801d0cfe0ae405b87290e821cfc082830d033e03dc03f840b05ce2c14087810902220bd42ea818c8213006c00e80b70e7e1ca408280f708160b9c58282d7016e1c44394810502320ae41d9801d016e1cfc39481050e820c3407b8109003617c420582e7160a043c12a92a506b609c430a8df884e34a940f3c10f00ea054e8188b3e821304640a9819f05721b04366818c81ef067c31d801b04ce26dc0c640b78036231c00e82b90ef203dc08281e51fc202dc3d687bd046204641738668816f00743bc801b118e07947f082b901ee04143c08783069a18ec17e8109001a0b9c58288331056043c2c180310d1e1a5c3ee819f254a01d49ed91cb08be04641de8b3f061a0d241d6871d0c82227c47280b71b2507962bd855f1051042608288c7010201fc33385f90cc648c408c818d03c2067c760859708ad03de84c8a8500fe064c0cb8bc5084e4a949358e4d1dba0d2429a8b3e80eb006c463801d0ef2100c1bf80f702121a4c9d683a30286079403382ed04e20b94006855f00e90796201810907461a4c463858105a600342f981d38a12181a084c0f90806231c9a9858103a60eac0a481e71a2217c4084860703ca142400641e78b02231c1a083470892112c0f282950d65053e46381e681ef1de400e837f0036053c07c88c701ee396c3a082ef0aaa245a07bd3530b02213c95288c7021e03dc08481e504ce1ab42e5893c83cb0b9c167882e82134d4c2c08403118e0a441a3844b12ba16ec35940f7a6a6160407c8119118e043c0c685950c9603dc173958f1842041439f81e481ef213c952810f061a0d6c9a9858101f2231c21586b3033a06c4225844f021203dc609442ba6a6100c46382950892304c78a819706771ca484c42958b02308441791c90e521fda0e9d3530b020f3c20188c705a60a1414a81d30a1e0d1c22580f7032e1aca169c2e7059620ba14ac3cf050a099c0e986b308960a420a7c01b003a1de41bf8403118e043c15c93ad0746053c17682e7050a39a41cf834708aa063c688800d04ce2e9a0a7c403118e117c0db81b1001e100c463845b06d20c341a4845f036206dc0ce8109052a526c2c0806704e20e9c169814f04020cec34b882b0e521cfc082819f0d82435426f818c852b020c91282cb068e0e9c0a795ee82130c3420188c705ca00343eb85530abe3ae411386ad0e7e0d1c2e58109033d07968f2819e803b0dfc427801c825b17ac2f68f39052901d62ac8606803b007400d812d00ea0dfc32c88c7048e1de495282f9017a07942f585ed26a6019c17682950e521d04082830d040e17dc8914295918e3ae441981db2ab9079612392a500ea044408c801d003604b41bf8153057219643bc81e507c60a54215868d021d1aae0a485f90c0910ae46381b9073210ac00685f90d261acc2c093528857094c0cf81b9118e0b9ca2e858112ba3084ac785e50e22041474b818c873315ec2f986b2852b01d40888119048e07941ff83fd07c64a9400e801b025a0dfc32c88c705720bf43bc83ad079226b444e8541052a06e49eb831b8d26)) (q (ReplayFast.packedGroup 6 0x4643bc958709aa134c1238061254a0d3c08782cf02320f0c11283e103720d2440d840b1fde019c15c88e10a6e3ebc67b8b3f0c761a4c3578d9f0bca0632205c4d50692091c952834f021e06e42698061059e04641e1834d07c201fc20585e504ce0ecc96b8242883f1a4c59f440b831a102c1fb8b5f167d102e44c8be10c7617b41f5c13d0c090f863bc83db83b60f065078b3e876703a41a3c5e91d990b3e26a80612036134c1a482cf05de1e7c45e8cc6859f1354030901b0222091c952834f021e1de42698349059e0b1219dc7eb1e610b3e0dc88bf08c208dc171800d230a51ac35985370b0d01863bc824709a61354167806102224a941a7810f069a0ccc33281b9117e0cec30d8347115e10246b48b3e868f19943f2855311c21aca19dc2e9054e5ae2199c2c50221018608c921500c10b560218083005a12c42f481f50a020b542b1880285e3258408242d387c608dc303406580861d1c2bb85ef1d563d54742406185fe018408c82cf1fde26d41a684d5048e4a941a7810f03720f0c269834905a6019417482f1112d0b4e7f782b9059e135412392a5069e043c0dc82250786046403388e10ae614c496986af0bca08941e1818d1a32181a030c2cf0ef2018c03082d30f4d0c5e5cc86130bda17cc28b831685a70bfc08c920905290b3e12384d309aa0d2417787410f4a1e7c3ca82cf05a64a9417f834f0b42043a169c3c302320ae4269874109aa0bbc123834d06924a941a7810f03660bc41698c3f0cd90c5e2738143167d0bc61f183f708b24d4c59f42d38cfe1612167c779022222f43ed88310af60b1673082fe855722f417791fb1d720cca14ec5170edd0a5622982618a2e07ce2f98606839b1abc2c3854d062e1dca0d3c5e51f8d063e288860680f704a403d86b0809f279c02740f78e421d3417782cf03ea1f5c05140d58e9a0bbc0418579207607d205cc143004102de38d830c804b0ae411284b319ed008e0ed83a48037006c32c4017a8f6005a00ec5c9068e088c133401b803a006c012818f04c2008c45d80d48047009408c80070036007402b83bd031e0ae413081050cfe02e401182b9003a015c16480b7004a04141bf877900360d340c78261099e043c08c83bd0172150436582b90d82171438886071bb21ba40eb8a0b269102e608c8783069a03dc2c784cf021e1b0417e884901720b742e081cd001a12c40d340b98c360bf42e585e10172067a07bc11905920d3417e82ab01ee07ca130c105057218ec33081f399ba04620c7c01b003a00940c781f3023222ec491918483e7041431d8cdd0571063e01282b90036015c164818f117604140c68119232204641f883ef069a0bf40f089ad200222720f0c34d1aad063e01287790036007402b80b706fe063c59f81e101aa04620f0c367059207460038d96831f0d9c0c6810501f20464003818f0f820ae430281430c0e067c25195111a9e1c4438e86e9061a07cc0f580670a1a04220c7c119000e160c39f81e10d661ab441992310bde0b14b48800d0ab21f0427341098192181206ac8ad0d4a1f6c20f40258ef2006c00e805706fe1ca40848025031e213c0f980d500fe0744040830d254a0ce40eb8495172e2cfa0c7c1090ef2006c00e805706fe1ca4012807f03a20354164829d0faa04643d680810d964d2424a8b3f07ce365c1f583a10c76133cbbe810e804b353401292f7001a15ec8d0882c82130dfc3948057003a1de4374810900ee0b4c032826082130dfc3bc8057109e104439486e9003a0b2400d80811bb2063c9ef92dd22d60efc08c822109ea04244168b3f05aa387a0c7c37f109e4a9406a801d00ae0b2400d87ad0faa0a5438282f1167e105c1d2818f068d0bc608c83e71b2e0fac1d0863b01e6133c1a1810f069240c214ac0570faa04643d6877906fe1ca437480811bb201fc00e82c900361c346728109167e365c1d080f31a1d042603f80d5016e007475084170dde181c084818c81ab0dfc39480b700ae007400d8779052a213c37483db166e03e408c82d300fe105c17880d519ca1bbc726818d0212052206ac46b09ea1c14247834709ba0352178c729004a45ac99b84f510590b4e3948d4d22d64bdc6298940852b0dfc00e82a3052a353414ec02525ba213c3634295803a015c1bf82a300fe074442782948213186c084429581020f6c1f08203251509863948d4d004a45ac97b8c5329ba12e49b741e7801a353481741dd810602043eb872926a245ac873882d09720bc414e8c7f0dd107360e68e7b13650676685810e8047169408c82c908da3abc01183ef11f502e62c786c110f6212405c859b039a335426689b282130ae4440805702120b220b8c06500c21832084c85505fa192c6bf83c5135a0af42e840b7816e0dfa081c19f05ae340a080c4bb08e103de326864f113a098205bc0570c2a0ae46bf86cb05920f049a440778e52271202bc0b70036231c00e80f700ee015c35980310af64a947f0845d06920dac0f3405781ee1de400d88c700ee0dfc36580b7003a06c40dc810f00ea2cfc19d8057081e102c22289170e8205c49a440578d964d240dc810f036e231c1db81010d5a0a541d98056820306e408781b7033a231c2c18581033e019c0ff82ed1d8e0c3203bc61501ee02dc00d88c7003a1de41bf810105a61ca484c8fe1036259e422e836b06c2) (q (ReplayFast.packedGroup 6 0x6cc12680671aea1444b15431b88ba0f4416d42f18e8e142c02181b90bde135c2a6806717320194027818c829b08941f4834d00d2102c269814d005a0bc20a6c8930816134c0348043048e13541a4831b037217bc7149203032a065c198861528d61abc2be8333076a1cec0a6881b00ce186c6c480ef167d0cce034840b07d20894030824709a613541a480a5020a186c309854d167d0cc6034840b0636134c1a484d5044a0fa41a68c1d0f0a032c05282f086370bfc0c6834d254a0e1c2c686230b3a0c46188888a859f0b3c11242db8bd2010c9428346858b30e459f426f84f23dac0ed85fd1f69082e28691ab0fc204fe0ed831a81b3145c0ed40999b762cfa034c0d9044a135403480cb0f0a026457e83328133089403480cb01b2026426a8111033e0ae409f93eb05fd04fe20481a321421bcc082406981b2026426a8409033e0894030840b09a604fc082871900d20ae470b86c10f5e0bfc59390a1031901a62b1806883c7078c08840698222067c1128069031a082c19882fe8417051420488bf1c75051613f8b4a80d305144bf80692285051620490a10222457c4599383251e162c0d680e90b5604ec033955523e6051424581e38c1614fa09fc4d501b20264204806109a60cec39781e300361f7c09f8e5912fe00220f1c0d9022213540d182c48133036426a8099034f4a9459f83b702220e545aa8b0305fd02669528b3f01b204441a6819f044a091c17e80610832041438c843d00361e2c3c6877d0132069c3d6877104d251820d3cb3f076e0be47299461280a09bc15a832707ea23dc82588dc8263394c37b86f50416128204cc719026604c409a883f10ba026472980010d86127437a40d9844a091c95280610816134c26a8119099a0b6c3d689b50f6604141e481a70196078c2f283eb01b20f062f291ab08ad078e0cf82250f0a06340f1850d078115962f28456834f1cbc0d343c98e220aa40d3c76f2a221ba40f58c79034e002216dc3c302320d340cf822500c2091c26982db07921c4438c82a9020a225c1a683f7167e2ff430a861b0c0e1814a8881490dd207ac3b1810887930b6c266834d044a4a941e490650786046420584d5069a0bf4030824709a60d245028dbb167e18ac2b285730aef18b441f45658c560bf4117842f0aca187c3fe854d0035159646c880487930f0c08c8225048e4a9406587850ffa1e141a6819f05fa15942658889079220fc2b9ca05112a23ac44b44cb869a419216dc4cd069a067c11282db0996357406544cb8232089426587fb1839132e1128119078615dc12392a50816135403084d30692154c2b984cb064e3aba265c58f09961bea2b9c1050e5e15ca2a9c553044915de9528c8d167e102c26a806109a60d242a6855285b7091c95281190816135426683c3069a067c112806109a60d2416d87110e320aa42a98573820a323459f834d0a9a15dc2b988948aef07ac12bc21504ad069e2f28267034d15ce31d864b031a17940d3c1a72d2d0b6e6468b3f045e10bc443801b0f0a032c2a68a05112a193c32682da8ac70ba41e78279291915360dc84df03b615341e7881a8a9b06e422984e50a224d4c077806689cb572c00685f90c0d137e28b860f05290b6e443878d00e2247416d880480df01bc32a44cd878604641a68225048e4a9420584d505fe133426f86470c8a139450288dc89cb4a9417f834d044a0bf42a686290c4e13922a6d2a505fe0d3411282fd0a99154e6c082b88a9b221c3c5878d0bbe20fa29bd1ab0a1a1f840ed800d035a03a4299c149033514368d589f30ede145c28c851103b60034279d3530ad5137e112819f05fe15a41a682fd0bbe1a1c31384df09cb419441f44df844a0bfc26ec34d09b90c563dd831489bb281474783151129133617f85df05fe089407e842f099a191c32288e309a31eec1fe8eae899b0bfc1a6822501fa10bc247ca051d1e22543dc88e2853b1f8414e40d58e6a1392052c1b90bde0292051c0a30102035222cc76f164a1444033445784ce1a7222ac065009d111644a8d010d05102e12386492549018603081c087d7197c72a43e188461b421edc2ff061f0d348d740d9ab622cfa025c0db01b2012a0f1c34d044a0bf41a7861d0c3e42744448835061e1b640f186d301b223c20f1c83f07b61eec3dc81e311b90f6e73c84d1222d0d3e1a688868697067c11282ff09663e042b48a0685a708949f580ca859f132417e858d0b2616440c6802d06960412077c143193605cc0608519004102960218eab1d9a03bc05284af09e508a60729076809f17a40218347076604ac006804f02da3662030c061048e134c26a8349254a0d3c167811904521e94087877907b606cc1778779054f561c22c4229859e091c952834f021e01843bc84d309aa0d2420581f7045206b40d9800d1fde0b8c1a68889072a0eb40ed845a84530b3c20581f705fe0d3411283c30232091c95280610ef2134c26a8349054e0b8c00683e1046e11741f583f7167e0f449a98fef0a620ae467b82290c760b4a1f5c2ff22fe226415c863b0c7e0fac7f742a785fe0d34231846123c20a9c1f181db11320f7c31d863f02c61812205c2cf069a08941e18119048e4a941a7810f00c2134c26a83490372102c00682e308aa11641f1844488ab0b3c08c87792b0d111644b87ad0f663cc4082440b859e) (ReplayFast.packedGroup 6 0x763858ae500390fa625f93c90551057643e8325085e192c2df8be1057a0f8c4938caf02b90f96296851a879346fc0cf43c1961e45144e343b384024b721cdd25f033d0e5e3998a74872b15f4246833a86db0b241ac8339021e13641864283830a0a0a1a8c5f10b810cce19983510fc6099a1a8c33315ca2fd2199c4b5205e0cca1a3c73b16c90b3e0c6858d071e0b3a19dc5110a7d0cce13382b6866340e4952432b87d60f020d4c41504061f8425e81a91d890c9e0a18066863717e40064311801a052430242f1a71a2ed40ca817e85ab0db43e542cf9b36043a165d445014e4302161c6d705710aee288802100c301840a4914a855732144e441f38a2607ca151c5f5061909760f4821313d60d0c12e8195058610a2142c35105910a060c28b4484c70884287425f848e224c1e192f1167d08fe704819e8423006c5c841f59722067a0e1c5170c0d05a600d82b9033e2e44065414d8af63d145c4828102d20f442ab90c70d6504fe0098f451712018c28d41358026020c8ea828482671cb425a8f088263070c087411fa4260bfa051c5eb08a64654176879912aa118a04fc25d04be1d3402340899b6a1fcc165915880d70f341054069a35604fa030c143054e3d14064401189aa134c205806100d20bbc008818d00d6044408c808905fe027c7c080a30e9a1c840fa810504220c0c91082b8817b0fdc621409f80220224259806b022204641c484d309aa01a417780610816027c051874d0e4207d4108834d112a0c0c003409f80220224259806b022204641c492d1011201ac088811900d2135404f82b910f6015c67782fe813f01a403084d309aa027c044806b02221354034819f002212cc08c8389031a0184205824709a6128c08f87110e82032c29e85b4813f0414549876e811301ac008818d00d2018420584d309aa0d242a8815f033e022430a84530546173c67e847322aa108a044c4d500d2134c205806b022201842a8819f118e19fc08c8011071206343fc80fd048e08bc0448a371fee2a5c08287110196128c60c86b905760cac2c485cf047e194c2da408989aa01a41a484d30816057c0dc806b0222251404493532a560d341f1811900220e243d682d1113e003431d81910c09022646385eb281e0e640ed406b80220e2426984d500d20bbc12392a505f20184205887700d604640448b3f013e02f409880a30e9a1c840fa810504221b0418182b8826306347c08262817b01a4030840b09a613541a4815f128a02f41cd81db2216120a04fc247254a0be40088389013321dc04f40898022063426a84d30816018412392a505f201a41c4887700d604643258d8880d70bbc01c88bd09e20aac3a08483013d004626a806903f201ac26984d500d20bbc12392a505f20184205834902320f0c044834d013204140a6815f128a0eb41f18011019606f4a4d85810af64d4c09882a70be213041f24131833e1c5435c92a5167e0f8c2d282f901fa04d49528b3f0b120bf41cb856f026609a409887730f92146c46984651202207c06f8334826b04d45ce41bd8bca25140af82ef22961f440de8663080e090c2e39631281e16644f0881104bd00462f28945118e06e404c82ef0e822a5c86585a1229606f413382430b8e18dc00884c0829b0d2426a84d308160184034806b01120264082834d0786046495282fd048e0bfc0a6811f0e82032c04a82730bbe093474788dd213a20fa153c5190edd09361fe8c02823f0bbc08f882c829b0bfc3d6914b0fa236ec0d680e9167e076c0a6819b029218fc236414d8c7611b208fc2ef204e047c0318575029a2cfc6dd87ad1e85053617781db1e86452c40a8a6c823f409c71088150edd02661778735013203567d88f971eee0372044c3c3023201a4030840b09a613541a4808901320bfc08f80d5029a1eb46a687d9027203a4203867b0a6505361a484d509a6102c0348089023e035439a805702320bbc7e581db054d03560d680d4823f135403480570879026639a82ef128a3fdc2d08d4d037a198c8c740898232091c0038089013103de2118de481130464003810500d2135402b82b9078601ac0cf8061048e02240659213017a0bfa044c87b0e2a381c193889680d7134c26a806900c2102c1a48329014603dc390806b05fe5b8445e81190ee201ee02b9212809f1d3428580670366013a034d2a500c2102c26984d5069201a41a6814d0232044430d807b05fe02240b68ffb110e2cfc00d928f0ee2047c3b7416d835a0eca044c34909aa134c2058069029a046403d81110c360d349528387062230ea03dc111008606e42f788bf1d56022403d920302de1834333857d1bf902262f781b91d560b54044414d8816134c034816d029a120c06589b500360fa41a68247254a0be4167884882db05344da801b057208941f4840b09a601a412384d5069233dc3a3850b07d2010c126818d096634640dc85ef09ae0294755920300ce0414b89816d0c26107a126d20f05fe06e412642d582de0b6a126c2d5009d0536126814d0c460ccc17f414d849a18540a6863b1126102c269806909aa0ed4016818d0966192c71494130c090936112824d224e032a126c14d07d201a4030840b09a613541a4824d005a0294259424d8e8e142c1128893069a010c9528349020a1ecc6468b3f112e0f8c17882ff03ee12cc31f85e90636))))) (q (q (q (ReplayFast.packedGroup 6 0xc34100838120fd06f62f881c1254a2cfc0ec83b705f609b411e81c10f2a231c08285e51f2a06f4123426d8be20edc17d83f7048e133c11ecc9f021d06f6700830d0e8247ec1c081bc845b18540bc420585f60fdc6dd86831d221a920d2c3b70592161cbbe83e71b2e081421a86610f9206920ecc2fb020a03ec0ec82b90d82106a0ecc8c70e7e160c3ca803f0d7606c42fc82ed08a61aca07dc8c70be2578c07d85ed0f4905e62f882610c0e3eac28c85c901e65afc07840fb918e17c4af186bb05da114a03ac2ef029e231c9a981d90f4a06dc1cc849c807f1e542e34023a54a0bfc01f86190dca008c17f8119007e0f0c1d083bd03820214305807b009e46ec03a9208807f008c0e082ff254a00fc2da82c8807f0f0c1de83a100ee03cc2fd85c9096a170c76e811480474a9417f803f0c321b9401f8023038203ec0508b3f01bf013c06f40fb807e0bfc08c81c100461ca417780df0f2a03ec18140df80ae1ada03dc619071900fe17f92a50c461b9417f81190382008c01f80a1167e013c03d403f85fe070401f807a8027052417b80130875013e39487cd161e1e54286876f13a608743748b1907c900fe17787290f9a1e5406e803f0a1a0f0437484db197500fe39487cd04d9008e0e0804f01424a9408c82ff0c461b9417f8b3f007e01ec59f8795085e0bfc3118105012a020c123865d0b0e037c011818d0b0a0c4c65540df8c7e0af43428fa111c5008e030802307a24d4c22c85110fa617da011c0230459020e04a842f064a122c31f8d59057a249c0bc8684807f0bfc1c385db0bb2111c2e6859d2376091c0cf873f061a041403d865d012a081c21786230ff2380402c83fd113a21a446f8919120600fc06f823d0b26051c1d680830c7e4b3c376859081070aec011c02305ce19ea027d2a502320bfc02791cf0591013e17f92a50382013c041807b05de0bfc3a08795026a091c17c8303057612cc2c292cf06270f8c3d68188860718fc311844485771e5411683ad26a60c4c15d81d70a721ba2116c0610046326c2f3867b0606076c3e98972826b1e5417782ff0c461d0409a84b30889020e17f86230719013e17782ff0e82172c1c385d9088e067c1c08721246e010c2b381cf045a020c027848d06f1122e3ca840300c206241d587ad0eda184c967418980c258d43b8876f08b20a9c13f851707a217a209ac7950ac6100c36381891b16442c09a935288e31b1c0c48d8b26a6144c25b848b08e1062620191bb0311008e03084e30a2e008a136c79504d90a0e8c88cdd05063352379c615028d0b9604187d105c9079e2fc81e68ddf100c1d146d9abaa46cc20c466d803619b22d1c5a31ab1117e20191bb275a0e8c72382f308bd1b5e10c87e3080a09fc8a646cdab620892363d0f30aaa586a1a6c3ad028d0356177873501a901461a68050849b0d3412646b7869a488a247c34d091d097e1a6825e888b0d342224585869a1612277c34d09dd150e1a685428d4f0d346fa4239869a08e2352c34d12ed17161a685c4812b0d3404a45bf869a16fa351c34d15051a761a68b7c857b0d3415e4151869a054234cc34d1edd10c61a684308d2f0d3460a441b869a106a347c34d299906061a681808d1b0d34ab742af869a0aba341c34d22c905e61a681788ce30d345f2466d869a2cb2334c34d1f85199e1a690008cc30d345f5465d869a3a3a32ac34d1c4919261a68d5c8c8b0d346064641869a2fba31ec34d113d0e4e1a683928c530d343b24627869a222230bc34d111d06ae3c881aa8c2718ec27145fd80c20e949a581db0cf6145c27145f78cf6138a2e3c8c7229620a4415857b0b8d08a6114853e87db1aac23d40b9801202e2106c3ed041917463e685d08beb14643bb40d58ef203541bf45e98ad600322efc8c72d4e099a2e8c5d10ee117560db849c8ba3160c399883c8b8f0b9c00645bb8b061ccc4144205869a08122dac6230bb916ae1a6932f05fd168681b818c831306249d64567888e159c1c34573918e15ca2cec2fb05f22cfc8dd82468b370bbc00588c706d2118404f8217244a099c924459985f619c22c8c34d1091161e1a68d268afb03ac83c817c80c3050c74f80608aeb17c42f085832bc61abc30288c72d2115ce0dc91cb02f915be2f085832bc61adc34c826685430d349b3423591761f5401c87330bde160c11a8831105246141508c810d5914fe2f885c28a7b181c28c81088203146408045338be20ada24ec3d1093914b646387cd0e66160c71c8efb175e0b9c0338453036e40941cc831a89d3231c177836908c213a228dc1490a1f1aac86284528a1700a488b42c186d63b44160833e89e31f8cada44d583b600340d8845c89a70ae408286c1171d110e2e584470d4e2c5c075836b08863e42266d115021d130617f84b324b1128624183e187c2032a230c1b1081a118224ec1db08bd0fd62f083f4863f21fc18f447386ee06cc062812a88cb10a439d84b50bf61bfa028cfd30d061a14277805111c5115e7f0801684df09bc28b860e85370a6c155cfe111210a6e509910b05561d9a0b6c0eb08ae05b483c829a88af17a458b4311815a1412180c67b0621027643f8fa70a963c1418083f7013910a693c8ead08f63ee4811841f8a32138a188c1c30621102e0a4800c838f234c0e3918c87eb0b7431740a5870202921f5cfb91269) (ReplayFast.packedGroup 6 0x2cc417391452422160478787a5198e266c12485e501ca0cb2009c009254a004c50f82c88027041408c80370012008c0e08013031a192c21580db8c360634952819d0e7e160c46381050232094cb4a81b90452054c203819302160ae400d800724621b0441491e101b5042e203873f0f2a58d408586e9091a12242794153ad2a094c39f818d0232192c4638105007e17fc15c801b000e079436087a523c2059431e83e301b70e9c13486288027008c0828119254a00dc00481c10026036c0a8c10f05ae24f206dc013033e16748dd8229048e0c34700871d1f160f8c15c80db0f2a560c02e410d943e2ad2032c73f0b0617bc135801500860dbc2ae84d72012019c0da806481eb03cc20b834081b7198c0d888c70bca03a4b1886b1033616040b2860c8027026c39f88c70026036c07a8045065203749a984492ee103d600985e10e7e160c463850109ae12c4306800d05ce175206ec8c72d2a06e49eb826681b7004c2f088c7029e0bbc005860d036e2d642ea4037804619fc9528119020a2cfc0d28b3f254a041408c80370012008c06e819f01b61d5c0c640db8362231c17d81050232198c29a85e52c6203a406d86b10b020bbc31b860c81bb06c44638b3f254a0bec08280810136063430d8d0b021e094cb4a826b02e2065c0cc830d0882091c1b58b2308ba05bc1ef409b8362231c2c186630bc21ad201bc00905fa4a9408c8b3f05f60edc01b82c907ce41142bf8d97224a43246118433051a055c15888350c3a35c201bc1c100460024952809b033e0bec08281190eae063429a80db0e8200da06dc30d1e1e110483882468173006c30b409b85f6041408c867f0e7e069401bc03f09a5004e2f08583118e439435681b704ce1e9417386ba8013008c0e080370e524a9408c8009038a03d404d80b9031a0b2408785f9247a091c0e4801280134a940e080370046002430a8481167e0edc03a80570c2d002600480b3821e054c95240098382008c01b92a5001202cc0ba8b3f05f6046433f80fd04ca036c16483e7230e41140868d9681b7070439481d9035e17e459f88c7037a0fcc12385810a96080496e880d0c0a181c09e81912a22273c03340b3967e14cc0c680db0c2a342c08780b30901036e29985f901ba043cbbe82c9118e06c423b4009a54a2cfc0e080370e52008c06d80090c2a17b43d290990901043661182b1120d002601b8d4d023207043948023021a091c97b800d03821ca461f8008821b0ecc2a540db9a9a2cfc1db81190e521bac36587f9205606349bc824707ee453c782854b021e036c05982c902a21b5433082ad05a903762c18119016617bc16483e7208a308c31d8c888173026c3948d4d01ba02e42f684530f4a077414f800c817303746a680b9038a1ca4004c5f3001103766a680f50e52160c06e84530f420b8417593370b5e043206ec58301ba011407082b281bb41b49a285f303e60854084409b81ea071439482bf0bf2052406e86ab09c617b484095110f4a1ba4a4e8fb1013503760d781490bf2020439485830bde148431086af0f4a17ac22990c5082e055406e851d09c50afe3948d4d057e077400680b90bda114c3d2829f85c220ac350882c81733534394800d038a002405c87290f4a361411841dd81ea0714394857b0be600242f684530f4a1e840ee8155853e0552004c0090c0d0afe2c185ef0a420ace2d782b281eb03d415dc4070a3503d646387291a9a03d40db82ba81eb231c3948d4d01ea0aee3d288291056160479c40f5918e17b41e8839901e908a6463814f26a6009a0e2c7290be230fc11481c505660524355843b0bda1f343ca845885671ca4086847484531ca461f85f10a66451400681490d56138c2f684532a221e9466441d98bca08a20dec36b0372231c1cc82aa8167160c463969504a617e42f684531a9a02ca03ac8c70e522c845874037804607040de92a50232041401b82c900ea06342c68ddb048e19b40e4c79500c2137cac182030a1e003203ac03705924a940de8023038207643364037820a046495281bd0046070409682b9000e01d4360830d006e063417a830d006e06342c6812d05721b042c1873f0312043c02280fb048e09bc27e8499039109be246848926a65a1c37781432c7603220e4c40303120e3c2d986fd019a469207dc2f91c6d00de09682b901f607240cf82d7021e1c7405d803b020e3e2c66a80cd048e080401b426d8e3a1b047c58589050509ae2c182be83b31e5426f80610be2181427185ed08a6146422c82792296505c49a4189918e5a540dc82530be617e422982df001904b63ca84df03b606248a586ab0bd609bc2294075829e1d0403a93530bda1e9409641c98be2231c0dc96310bca1ac42c0857b08a64d4c0ed88ec837b0464011867f03820bf49528105167e0bec0d281d9033e06f40c6858d0b9e128c24f826503920ae402b80070d8226cc31482b304d615b423e883e839306342c692a5038207640cf85cf020a128c4db8653093e072211ec8c70e820bbc11e41c983821e5495281d9033e231c17d81050cfe1fe41368eaf0f5a1f2454b876f061a145c38e8e010392091c0878fe10582165a136c8c707ee0124123830d0e820bbc1b4823d88c200fa0ded2a5167e0edc17d8105038206f415c826d047a17c446381b90bca3e54358824708a638042a586c905da)) (q (ReplayFast.packedGroup 6 0x4401f82c9077e4a941ab83590faa35341868353021e04648ab89ef07c60e842c2403f8012008c00893ab061a4a941ad810f06920704394803f167e07f49b186310fae556425c916a807f0024011801127560c34952835b021e070401f801b141d00fe0118729001200449d587cd161e013c829879513a63fb437489df04765442011c0090022008c0888039254a00fc45d8049020a0b242cc82b906b21b04087935700cb0d9c04c4049807e008c0048515002100fe0048011004600e407c8111007e10445aa82fe807f00240088023117a0d240bd4023801200441a48077254a008c087835b06b20c3416482ef118e070411e814f0e82112c46387a5198e06dc7f08b0908c5008e011818d020a04649528077077a0024008834901fa00fc19c82c9061a0704032804900363b62024c58d033e173c33384a3064a1e540c087570b6607240668b3f1b2e1eb43e48343054e252c1098096807f008c0c680770382020c01f8105061a067c38e84a302320ef402487ed057101262c685cf0946002400883490106231c0dc91cb061a4a943ca8f830b661d5c31d80cd025a2c8c59f8e6f00923abc3d6876f0a2e00347f0819a807f0024008834900ee070495282530c2a021c59f83b701721cfcb4a926b007d021e03b81c100460ef406d8188810b100c4bc4083918e0bbc0048011128a009c0dc8fe116121d040e0407780464a9417f818d00ee043ca1b80bb19b101de03b8079882216aa03bc02309660634082842b0382008c17f810502324a941de8009002201dc0508b3f070e0b0c311808280ef132421786cb01fa0bfc08c83250ff208bc390835f070e0804490862312221c9c66a82b9026a35c459f4075874639349a9814909560322036cedd2295008e004801100464a941b692a5001200441a488c70ae6043c1ad830d05de11840e08741029e01b402382d7110a3aa405d8267001a019c61d857b08a64092036c5830bc2154402d859b0dce126a011c00900224a940e08023021e0d64164806d088624f2036c00900224a94087835b061a0d6416482ff00da3fec59f402383824a940048011004601d4164804d0cd901d617f91bb026e2cfa011c119077a0d2401182c9009a001c75783e31f1d008e08c83bd237601d459f8023203101d607591bb010e2cfa036c40308e1016e25684b11fc2362a011c27505de1d04075867b0b923e3c7f0855d096e153c41687a502820dc2004c1c10012044401c92a50046006c03a87d50e5213dc8b5805b071203e48738b3f00ee22ec651840f08420cdc03680b1098501de1db807880b70024042805b00ed02160e0807500121f548b5872901ca465c03bc0750382002439492a502220bfc30c86e5187e280c45e807680eb008c0048039083203e403a80b280f30bfc30c861680eb10641b3811b08320d9c18c82c9007203e400d829880b71b8c0594023801200e401184110036189a011c009254a070403a8023031a091c04281a302221654082805b021e19e407d819f0a8e0c3202dc10500720ae403c819f1436016c1864085831a044425980850faa45ac049c499070e3a1a042c11100720ae42cc81050d82026203fc7d5037d01e60dc88bd0b0617bc12996951c3a47843329185203651ba02dc05b128901de2d3901b12fe4e4203ac009254a00e408880f900362cfc02bc3b7006f186c30b402383f20022009c4ad1d4500260e08023001220e41d083c3077a4a9408c807701e6004c16484111af61ca417e86cb0ff2071429f81d9167e172c08783e70176161c507859f003614a4147875b1285004e011800907420ef40e083c300ee198c394808500f206c42068c7d021602ca004c009002600dc0868a72806f004c03a8008802700dc0048013254a043c2dc818c8027015c00480130046070411480de80af00240598057023201d606092a480af0704011801300ea01fc004803701260464957858f00ae4a940cf830d167e063412382b9076e0fdc2e7828b04ca19a423e85d280af094c30a92a5167e015c6b540938382008c00988c700fe4abc00480370e5202940138945075a0f8c0768a7315162a845f882011c96024a076c94507c61bc203fc07f08d20022070cc11162a0dbc70d8e3281834624164407f806e070400987290012008c46384e900f201fc0d8840d01c204bc06080f501da183484585810a721ad41b98197084d03d60d888c712ba11dc0c9968681c307040118013006e231c03c807f081a13a402287290b060384060804f111a109c3188d11275a3914b4340c1804607040098079016501fe3948d4d26f24bdc8b5812f001a12e42ad93710d5a1ad4414816b0f4901e627488c703720dac8e58079010207f203cc7291a9a0034384916b0af6088425c88292ab21e940608b22806f07040098023006e01e403f812702a60c7407a815482a7049c0e08023002600dc03c807f02a6055612392a5059213ac0874153882e3bba093c1c10046004c01b807900fe02ca03cc1c10e5230fc6a6800d00ee09646dc860920564b048a28d85073a3c3c12781270166054c3d280790755054e394882d09ea0dca093c7292582179407281270b8603043d28230806f07040098009004600dc04d807f021e0b5c21c410b81e6109c395407f80fe1ca461f8564806f231c3948c3f1a9a003403b82591b72182481592c10e12) (ReplayFast.packedGroup 6 0x1c667b865300e1021e17e80f4810733dc329865100e30bf407d406f804a003c0e08009023201644da80690572196433f8225254a1694299819f00e20c34392806f0a8633dc8bf83ff246a23ea037c5a5072219fc17e842f19ee45fc04c806e80e317c4397895f00e202047f4821d1e32032427140718e5e267425d843b0292032400681eb0a5501a6004811907162cfc6dd8e5b048d01660e0800f004a0164042935300e2137c0344071810a4d4c3ce8fef08a6046a02cc059031a07040078009023208941c58b3f045e020c83a867100e221a448a89051cb6027412340598382003c012867f0012046495285a501a60e2c59f8241040a091a007c00902320894082800f031a2e6400482250232003c0778b3f031a04141da802500b2067c05a818d033e089425187190f66008c1868085025a341412340858bd602da011c225031a1a3431d8087010a04bc22980b70046019c12381b7062e4df205bc79b0a22137c2724059a54a00241128119001e03bc0c68105076a00942178059057204cc08580b70ce20a0a099c1050d820be420d410b8572002432c818d044a04143d9842f048e13b433382cf1d5e249c15a869680b34a9400482250232003c0778b3f031a163408287b3076a009417e8127061a02dc085812d048e0be410385430d4e1b1402c815b0df504b69a9802304f21bba085c5eb0215049e042845302164d4c033811b82864d2c04b410b8f360e52077c18d05fa036604180778ce2062a007c1190012089408283b5004a4a940768077061a003c0cf80d90216091c8dd815081b30e4421780d304da0ae2007c009044a041403b80b7061a03b41c881190f660ed401292a5085e03640858247001e196415c92cf1d5e27043279409124d003e0048119044a04143d9846d0c76178416e85c30b8213ec1fa84ad04fe43c4078849502c6003a06cc3910012089421780d30cb20ae44e094710505034e08680d301b2183a069c10d079e3a7203bc0ed0722169408c8009044a04143d983b5004a19fc952842f00ee043c09686590572034c0cf8719241227049678eaf050613441ff88fa81a708bc2d281190f6619fc17e842f023603bc12382f90b0e049c31383c701a64b3c47d854511b218ac1a7412d821e02ec042810d0b1e186c33780ef82321ecc17e811b048e03bc326864f01ea049e1fe838282371d1c36384030a3e12246c5410d8be2138203bc0ed0b4a04640048225020a1ecc1da80250cfe4a942be80770b3a091c0cf87190216021c32c82b91382052c34188fb259d042e08c82fd01de193432780fb89a203d604c88dc81df196c08c40ed8232002411281050f664a941c58b3f1b76091c9678eaf06d218ec1f189511ae210f430a861b0cb2034628c8606816b3e9415c40858f3a158a012d2a505fe009441c83a10786021459f91bb24ca043a042cffb05fd009600981c1001207dc17f8119044a4a9417e80b5071603440c684b3004a32ac042824701321372042c4030c46002495287ad18520bcc0ce836b26c63b74042879b169d034600480b507160bfc00981c10232089406880c7075a03b417f862301de067c783834f0ef2082a077d02b026609442038e4e81a3002405a838b03ee0bfc06383ad08bd031e3118146816b0bfc31180130382002408c8225254a10bc063818d09660e1c05a82470dbe161c2478684818f004c0e0872f05fe188c00481f7023208941208247018e36ec59f80d1028e0eb4077819f022a3c1c7c384bd03b60e8c1d2839d081503be952800902321cbc17f902b24f22e7c10c80ef0fe62d2409c8081043a12444ac95ef09c503be087847b1f4217ec21440d1801204646dd8b3f044a00b40cf8f0701a203b632c921281a30e0436b83010cf614dc75b8236818f1cbc17f8009044a1eb44da902b1b423cc406392c1033e4e2c78390230bf61804248860509c60dc42888638816b43fc873401385fe002408c8225020a1ecc0688009077a004c1c58119044a04143d981f705fe03b431180ef064a09240a38383075a0f8c22e845b1c8e02d2077c2ff0c4607dc123834d08bd03b600483bd00260e2c112810502320bfc95282fd237603ba009c1190012089408287b305fe004c068ccab0319004e0e082ff254a188c068810f1ae22cfc07682471f42004a076d2a505fe188c0048147078e161c08c8225020a0ef417e8699107e03b2068c2ff0c4604640048225254a0bf421780fd0b0e03d40cf85691a7217641a786470f161e34068868a81eb0bf49528009044a046417f8105077a05b4077c247013203b632e84d1012a237206fc36b0372304c0fe85b705224d4c11085eb03e6556206dc2b7096a198c3b440c184823f7c0d040b98bc2016c2e040b1985603e2052c5f1099d028620490a08133132c34c8587107d01be0c28925126e01bc20040978d5609840064087870206e42a6879d1fde114c1e880ee80ef0e040dc80768107194c1fd8c4280ef1d1c22a82da80930da491d80f9081e1b1c4bf93828027100c3638d8b0bce144c25b80130d0100fe0a284091c9e25fc4599383251e06b407491510ad6066c3548fab0b1630b40f1813b0c1e019a011c3272d0d0026004801100461bac024803f254a0b241df833906b21eb43ea8d4d0fb20c341a9810f023205f48ab83a1082e1b82027c6772549012601186eb0012))) (q (q (ReplayFast.packedGroup 6 0xb74b5183508023028c0bc400f8a2e1582004c30b000b0014952801d06720c34008800f05920d640878009044a008c5c5801280474a94002801d06720c34008800f05920d6408789ef0232008c0e0401d803a0464088800508d1007600282c9003a224c00483a1044a4a940c682fd0d4619c434e80f48047003c0c6889307421cbc60887ad00462cfc070838f0b1a00da011c0050ce5007600282c9254a003c37580250012001400e8711044a0b24952800f0076008c1868725033e3f7c08789d714ea0bfa01dc00f00120fa200ec00505924a9400786eb003a009612381c10d96083200ec009044a001420882c9254a0704011830d00760b640128b3f230e0f8c00e40258012089400283310591008e00789ef004a02ca00ecd7b000a003c1868009044a0b249528023021e0c744eb801705fe12f414e86db003900ee0028009136a0e1201bd0e704362c5470d8499185d00968738b151c363bba011c11d0d2a105433d400f800a0b2400792a5143e0442009c5e30195003e0048005077a089408281190f66082401192a5000a004c1b6800e802704640048105076a0014952800f0cfe0ef40d28b3f0026008e00282c9020a00241128119031a1ecc95282fd077a026434e897b0ce22372009c00508220b2495280090c4e177450f86590c2a17c406885f1021a0c040848fff03de3d22007c079000b00240078011002600140118cb1061a15c40274023800a003c00881c10046013c72d830c80470704011818d074200240028013001e004472d838b00ea037a011c0050026003c00881c10182090401b40058026003c00892a5020a008c0888c2b057216643608065001e00440098005004707040828013001e00241128119077a0094087804f061a00ec0c6838f007e067c5cc8049167e008c05a40498e32199c3d98b270d861b146a19075005100fe0128013077a003c027830d00760e3c0c681050012089408c87b303820044192803f167e042c093864b08d900fe082818d0b1a199c17e85bf031500ee0078025009e0c3408781050012089408c87b3077a0704009801106924a9401d803f08061b1c4a8865f096e0b5c2e080bb187612dc32f80d303e6144c31a953e807f0ef4076403b801e0044009846d0c7602e2012c3bd001204640e081050026003c0088225037200940c6803b07162e642db83ad26a6021432c8e768077002411280fd001e004419292a505fa10bc117835f0132247a012c0090026003c008857d0075004e00780110012004c0e08025007e014c72d8049006d014e1a581108093004c012803f0382003c008872d009203e44f18edd1ab501260048025034e004a01fc00f00be004201dd1bb071500de027830c80270bfc0048225254a004c0888619006e1b2c01d836700a500ee007801100260c6417f8131022100de17f801302220024169400f801e00dc0d1800f0222002417f8049006e0704007811105fe186400482250fbe00fc01d81cb0c7634e40cf872d2056341c1c482970152064c226403f801e00dc3ef81c102220bfc30c8009044a00ec0e5863b1a72067c396902b0e0e024c0c64037801e00dc1b38419000a003c088800905fe00fc024c6591cc100fe17f800f006e106420783670db20c6406380b3075a01247278161264a4e0c11393b1001900de082800f02224a9401f8057031a165401b80b1048e0be402c9163057100de007811100124a9459f83b700b2196401b4059801e2bf401f40578222002495280a1159e2cfc32c8056807f0704365800f0222002411292a505fe186402c803f00a706348a48387096606342c782ff0c320bf481b95f91aee1e2c3c680531256119c24240598012154a01fc00f02220bfc09880090076003c08882ff03820df4263803e8077003c088807b05fd003e95280090232009400783a107860ef402c824101820c340878069017601bc32c8627075a4824201810f0a6617c40cf82d7275a00ec0a48107019a0a92037c0d3066601ba034c00f077a00941d083c300b203040878241061a19fc0048225254a0bf42178b3f0b0e02ec6b8843d0c3618ac3c68533107e067c16b8909007605dc0ff4059801e0ef41e18009044a4a94065878500b22cfc4af830d097e377202cc6cd0195003e0048119044a4a9417e800f038201640348073031a192c03a824700e24b3a03ac1190012089468c82b90c9616541c892a5085e0c94201846d0f5a1eec3dc926f17c2057449385cf02ea4d440cf407380b20704007802500120894952807302320bf403a82470a864b3c326864f01e901d606d806e80e704640048025001e070402c80db044a4a9417e806f048e01c617c868301320c52037c61b0b1e030408782d7194d01a602c81c1001e002408c838b167e01a40c6864b0f8202f43d690e7048d01a63978241048e36ec039854a80b3002408c8225254a016415c806f031a19c4038811900ea067c037818d001208943388083061a1c9400781c100b226d40348391057219642178cf70ca645fc49382af0ffd01d6041806f031a009400781c10012046402c89b500d20894952809d0ca6194403a82470a86021a03ac72d0806037c022807504460e74a45407584de100c39687b500ea3a641b9409d8012046402c86cf0571020e037818d001e0704004811900b226d403482b9044a4a944af8083048d) (ReplayFast.packedGroup 6 0x231c0518e9f002201c408382ef00a5016e7c58246801f046417f800f0c4608e403080ab027a05340c6403f9f160ae2007c10502320ef459f800f048e0bfc1fb8e8d012a3abc3e4889d019609cc17e80cb007e5b1441a400f85fa2cfc17f810501961ae408c83bd064a188c007830d1386016c0c68387096616342c886671d1a0af4184830708f21894046405b801e0bfc3118239028a016c05e8fe10fa605ec81682c70bea2762007c0cb020a003c0cf8e0906fe0344260818c81a3155405e805b8fa20342007c2ff0c460ef40018567021e003c0c684b301fd003e02d85550cf602f42bc800f047104de35187c2821b05441d283a302865a62035c10d026e060a01ec17900d6025c8458453007a076a0a5c8c702f204d4096814a830701840c1810c829b0f8c322413f829a04fa0c2c12f04ad042639a85f102161aac3b18d4d1b4204220c0c145016505260a48733268a0a1cb2684af0191052e0a582ef09aa06dc74f82e482f3101413f8178800b11cc002408981120012035c06b0009028e05180048013002432b4113822600120bec1bb0009022e045800482f7095400240318062001203ec07d000905e68ac800482ef10fc0024175902600120b9c437000905bea5c800482db3d6c002416b8a4a0012057c0af0009030e061800482cf2e6c0024003800600120b2c5050009058e308800482c32dd4002415fa02a00120aec0090795056eb5e800482af2ed40024155a32a00120a9d38d000905468f88004829f0f54002414b927600120a2c361000905061ec8004818b0314002413d9666001209dc323000904de1e98004826b0f34002413387ae0012098c1f1000904be0f48004825b0dd4002412986c60012093c365000904961bb800482470c84002410d88a60434002411d8ef217441bf410d80c2043208dc0050e6600bc20b901c822f1cd40ec410d8042025c28889bc821717c4303410186fe1ada055c005079a17f204ec09d000902a600285e501560d4422984bd03da087c2b2407b852a00f63f0851713bd00d62f88005000600d42f5818e806b00148ca8497006a040401e80a902de0594b37837080f3001439a96db00f23a7c03d40f1800a231c1778735000625140af91950b0239fcbb88d4d03320fca075c00501864bbc09240c78be6031a04ecf8f059a259c70c80eb17a2027205bc67d00090206002806500e6020420685251eb600cc24384af12c502ce00284570fae12f432f8ce7016e02cc07885071eb5041e8a58e9f105d027e35c809e81fb16c492386dd0c7903ee00291951eb618347f080c52216284c19140b5800a0b9c17680f508a602d46e083f280a7001407c804f118e0b9c17680f508a6019c23b8071089e003428484e700a6029c50840f9800a00c446381b9239603d435985eb08a64654176881281eb17cc18d40ef800a46547e096bd2a560b44348409f8dee08046be809e81b700140278fc101b617cc7f04091800a2a3c02285e101365a8c82d80ef02e214e48ca860d012242aa077c0050bc2026cb518a8f008a416c46395e318a2099c7f0902d1eb6121c4ec40ed800a17940dc894502be03b40cc842d232a1604513895c81db0014237815e81c300142aa80bd04ce2a3c02780df0c2a17ac1888d3281bf013c0e980db800a1414053860481a7001446380a304c1030627180c10c0d03462f380c78a2e138c0e180c182ca3d0a05ec0052c361492007c7d1001d005e00b8293017d02ee002836304362ed44f793af008e097407840b98f8636ca055c1b90be2179405586af2e6e139a02cc61f00b101a60028361178a51ec68886050bf201a205bc00506c20d0c5e285c9081a3f6205ac005118e0ddc40981b905ce0bb41cc845d001a06542fc812107e6031430140b3a732470a00bc00506c218c419e8bc5002e03c43f092c081630bc400240ab800a0ddc2f281b929aa015a01ec29d007a17c42b285e5037218140c787e30142073201ec005022207dc2c5833b232a02a401e81b3018a0b8c0b9813d001902a6002919500ce141417494b90185028615380a100ce56d413b860100190286153813d2af2050204ec005173627ec1108c01018654d204cc7350f9a1c1c96091451b424e2c33d90230c02170c0cd80ab0c0a045c34f8166812700148ca83770646030c06289a0810f00141b08083053a0aaa016c02d08c902160028363068d020e0028361053a3f84292825528f6005c6888221001a00cc0cb841e80f700142c185ef109e0dec02190150a0614ec3d44079800a160c39985ef06f6010c00a93f7030e12bc03c80c313d901e66a69369001901d63999053044200bc7d884af006601d42fc86010ba21814055816f1d3d01d6002821b06c618ca039c7331a9a426471c90df05ce0bb4033800d0a763122038c8c7036217e423b406f800a002c13896bc80d345e437f4065800a1ccc1b086311f6216bc01784af0066149202fc615047101661dd861680af00140dc83770bca04a2029c0810be6345c273404f800a231c1b08063036e17b47ad83991fc101264278004807f18b41dd8146807700246bd8123187500de00285f1118e06e41bb85e501461ac2008c00500260d840084025814a00942ba85ed1d3d00962f082dd06a214fc8a584b1095a55e40784023800a00c4463836108c200763bc837f229620ba009c0050bc2)) (q (ReplayFast.packedGroup 6 0x4c02780b3006203e49d5826300a60c340228461020e02040b4401982220464065800105fe006497682b9242a020a00cc2ff028a032c00093ab25da0ae40438e9f053603140a0813a802b0004094894e801f31340c64007a4722cfa000c0010072044430d801b069d0006024800f000e000408283bd031a04643e080cb02320b24b5087c70f9200641a78147078a005200cc2fd0c3e187441f818d0c9611fa00ac2fd031a06ac35188dc800f041408c8001001e0b24003801505720634351866700325b6446e4019803208e417e862b0aed006616496a101950056035804c801f000416481050196046400f800f061a0bf435c87170c3612a4a5789c3007e0062007c01f002a003c0038001020a0ef416480cb0232008c01d82470c82193c3268024807f0f140a3403b8bc204a416e923b0c5d008e30d858f0206032a00fc0150cfe169400380010592041406586b9023201ac00f82b907c6104c1f883ef19ba23ec2a485c513661c5c100830d02520cfa008c2c900220bfa007c2fd00020b2408280cb0d72046400a8023061a1c5c4e194af095200ec0078247247e1f1c01f8641023100fe32788dd03c220fa01dc015000e000408c80a50826007a011c015000e0004164810502320ef426c82470826007c011864f0c9a032c012c24d11ba482417e81e10355008e26c8641048d007e082806b0df1005617f800105920046065804d0c460042003c01f000e0c3400080150195007e003830d00020b2459f80230839006600c8834802b0b2459f848105fa041438b86b9023212a40c694af138618b441f80250ca6194446e400f824e13fa003cb3f00020b2408c8015021e003c123800716ce0632003c001001e008400f80070be2091c1648b3f02320ec47178604801f000400a8021003e0b2459f800f0046009431d80070252098430386050a32344401d800d042e0d0a01dc12903220d14300402582320ef48224023803e000401082c9167e003c01292391ade1de41164021859228e459f4015803e046400082c9167e041406586b9077a00540c6803b0b1a08bc0658325015e067c38a84a30cce41143298021060e033a010c0cb0d72164200ac01f00020b2459f83b10bca35ec2f88015000e17940858fab06a100562c1874d002a010c281846b07ba31dc303401f80020b2459f804d001f04641de81d0800f1854240400181960464082800f0042231c0008007061a1c5c00f803f0572008c02d403f831a192c4db819f118e008c12384cd006f05e42c18135118e04948e2969509aa05c42af8557027e3d0c0318176804704d40a2840300fa1bbc9d6845b08ba284c0538112803f003c06580210002001c1868119003e067c011802984220ae2011c58f0c36032c08181350bbe05e446381252c6215ec26a401f820a032c1868717026a0374022801f0572016c0a28090803f178404d8583026a231c0bc85df0ade003435a8171096206dc033853920b5001e09a88c702320ef4082814b02fa006c00383e303b608fc27d878703190006010800f020a032c35c8119167e00041868023031a192c4db819f003e00a401b803b8926106a014c119031a192c08280cb0e2e163c1de810f071e129401d8d09094e52bc835905f005100ee082818d0232192c1de80cb094a1ae43e387c908360c1c28540378b06231c8e280372d29007e08280cb0e2e0ef415c801b09a60c2418389c3191e016400f403780da051446380371d3e08dc8f080c51fc204ec2ab89d4806f051407d852f0edd008e000830d001e2cfc010810502320ef4011824707ee081c5f8834906aa0cd408780cd06523c3c02b40238196163c30d814501222a3c081400185fa003c2c7861b167e00844638105019604641de812d05de00dc0c6864b136e00ec0cf802308c202bc005838f229612942698309060e0004020861700b20ee442e4037806e00ee2c780cb0d72124c2c8403785de04b446380cb004611842aa862f047d008617e800f085e032c08c83bd020a1fe417f86190c7e00841c88027242609cc6bd879102ba00ec0ac8447070e1a1c8dd8247049a19742774027a4be032a010c00f02320bfc08283bd02722cfc31f87c701960bf42d14011995a0ae2007c10501960464007801100d60ae4009824700424b64186402180d6001c15c8135118e032c082812d05de056c013817d29ce06dc0ed80f500420634881819f0e9a154463082cb0c0e17ac0b24021820a032c27d819f08464b22009c06b026a231c0a2839e8023003c08280cb0d72046459f8011048e124c009830d004206342c686a6804304140658717007e0fdc01b83ae80270044249810501961ae420d801300360044007810501961ae401080f7033d00862f888c70016578c2f580ee80270044249800f020a032c35c841b118e04b405180ed0be2042c06986050a320faa008c2fd167e003c08280cb0d7204641de814501f2004415c801b000e00841868717002606341c7858d01fa194c3288cd52542209c184841a8027032c00981f48043051407c80cb05de01840c69103013e067c3888551011a036c298809520f234440104095918e0514177846101f203d406f800c811b154400588c7028a0bbc23080f90062013c2f5823723c205945bf815b23ea31dc34f84f880c3051407c810f0196004c070819e8023051407c8031009e) (q (ReplayFast.packedGroup 6 0x1afc02585b1066a194c0e3401b800a003c00c80cb02ae054c0ca830f04a20bfc00d80bb0161006e007807b05110066007808502320f0c00c8119001e0054909834f05fe18541f64019800a0064003c2c9000e032a00cc00f002a006401e811e8033003c0428247005a000c1178b3f092636ec002818d0b1a043c06b80cb0f761ee42c88335059e269c1074015800a1e1402480ca80271bac00740118d6e0442007c049000200141da800b8222002606587850d6d001e6d18b3e800b0894000c04900160b24008800700160b240048247000a04640078119000a186c60e80010026001430d837f22820052009c01100160b24009800780721b8c00d80068027002c00480050232104c3788119000a186c60e800108a2172c008877906fe0cac005802100090046008800b8002004c005807f0231002e00c80050c360054002800b031a192c00c80090b1e08ac00e84830026160c0008005001606344638009024a094c0b88a27054232042498523026a135200ec0050016063432580130012091c26688c700021f343998efb024a5a54542816c8033004c463800b031a002400280010b9611442e781250372067c87287332d2a08d40b8863b0232006464090990b7606643d6845d026a097a00cc00108a20494009800b031a173c0cf85830b9606e48728a27046a5a5439980f1118e002400287cd006e3bec0fd816c8027002400580050b1e00040098039011e120c2188b3e8027002c1c384b305fe00241c4818d085e091c002861b0b1e1fe408c8be1004e0a041fe911500a1002e002861b0002002c0098397002b108c82c4013800a032c17f801f0735002e00480050c36163c00085cb08a2002c1cb81f9084634740dc8001072e049409582431e1e01744a2840501d9002e34480008013005400582c9000a186c000837f00123754026811d033e108c00e801900250076002861b0002114482c4019824e059c0d4809c8017002c00ac6b70009002e000837f00ca108c0cf80050c36002c009c4c50319002e000837f00ca067c06580050302497c17f4005803a0634009810f002a091c002827b02220b2408c800b0196453c59f806b0572008c0154015802a0c3400c81690222046400282c9003a06341d086a300320ae40658029017200ae17e96a103c20c1441a402985fa0f8c0888119000a0b2400080150032190c59f801b0572032cb508627060a16a41d68541092a0e943498a130292088c0064019800a0b24005801d000201ac03a8b3f121a00043e6876f053a42040f38018803b000400580050592032c299819f003a0c3401485f100310076002801d00160004164802b003648e459f805f021100ae088800100d6109404c401d80160004299819f0be2044400282c90196006415c801b003a2e44186401d8002055c0a980b701e6096c101401980d62cfc1d8923900021f3406085110a2e1de43b880a10de61812009c00b0222001416480010026063400c8413003a1f340358b3f005609a4486877080570b2459f83b109260e4a00ec2c90232032c15c82390c5618b4b5082fd0055006600980190016001400e801502d20c3200ec001024e04443e68dd500d6031c787889102fe039c0d7816316460d0c74f8221054e030a00cc01302220e84005800505920464065800100f2047400c801d057208e40c681110c5618b417e82c90232008cb508834805720d4011c2c9023204dc33a401d859201ac003401980021ccc2f78127023618c40178b3f035e03ac6cb84af1cad004e00580050196000477e80a5022e17940cf8423061a0d4429f8723097a12ec07480e52dca159438180130572006c790401380023534088806b2af209f4212852680170044002c1110232004c0028019031a0074087800b008e008c186802b00d605a2015c24706aa19aa011c8c700021cd409682ef0116057c418845300e23532005c01d021e00640c680050026091c0888119000214b4005830d008a0d5403982bb167e124ca29400b800a0004296801d003201bc0058551026635346408070803b006400288c70196000409280f1061a008c0cf8f0f0e4602d40ba814102aa16042f583f30bf2007408384a0804704942c1969504a6289c07a4019800a00041cb819f00460c340658013084600a4011830d000200642288397033e17c43e680c10a2e14642888155004a181422982ed0f3213c40b7949b001a1a6c811853e804b043c7dc85c909320fe2011c001072e006402385f1118e1cd409682ef0116057c419883108a635340d8880a803317c4463812503721794b1886b10b02114c0aa82ed23d9001617f86230032108c002802312ca0632011c019000a045408782ff0222004c12381190196008c186835525da0ae40558b3f09260c7a002c2ff0032108c2d0812500320bfc065800100463c3c97682b90f9a009438793af005600c400281b30b7a0482018c0010f9a3a7c7a187710a22284c049402b80021f34062812301863d0c0ea85110125009600087cd024a004c07187770ee2144474f879902aa0314920813a80470bfc00c81110232000406a92128033004c1238019021e1b7c00fc00105fe188c8a082388033000439982ff0c4604441e18119024a000c015818d09660e1c2c68ced0b5a02b424c8019026a04ec38681cf1e1100661628246802700040a28019118e) (ReplayFast.packedGroup 5 0x92001c0808111002a04649048049000e0004004800b023226d433a8007000200540068483019610bc001830d097e12a436981df0012001c00082fd019632b4347862d02b9000e00a8009000a003459f811924260bfc06583c9001e00040038135000604c409783a908a603240f984af01120912001c00f000e04b4001873b026a058409d80f5014e138c09e843b0a26076a006c0050012002c1238faf0231002e0248015023248240048005001a0b2406581190546001c000800f00160e8408c89b51d6e054a005c00f000a002c00682c901960044186815702a6006c2f384bd27ba156400986068023000400380050012032c08c89b52749003600a81192412003c0038001028a002c14882210806053c09a895f0dde4eb41cf82f3142603240fb91a723ea04ea005c0150016482408c400b80922cfc005800505fa04640c683a101b1002e002800901960f240078009019614cc97682fe80130ae4003c049000a032c3c28011000a00240078005000e032c005830d003a00f4164800d07c6192430a801904060a1404b8d29075a005a00ec00507b6032a00bc00f0fc6003c00091ab04fe4d2c2fa87770192144402a87aa801b0004002800b061a0b6425f80cb001a1eb4721400d821a17ac614827f012d001e002811901961e149048001000a032c003830f05fe002c05f8b3f02321e14006818d0742192430a801f002e007200fc00500022cfc00584bf01961e141869075033e19c4123849307ee0f8435e86bf1a4a012c19a8233065d005e007814500f63f841558068801b0014065830f05fe002c59f830d001a0b241f383b11a520d24142835d09fe043a006c001001e0014065819f061e0bfc2f8800b017e3c3c211830d002e175c00682d7004a1814009c6150c91003600780010bca06e409280a902e5001e002811901961e1400392090019001e0038004801b2cfc08c8013031a0e84006824705fa001432a8076801b003c0a2801f00f63f84155816b28f6098c68880f5001a138c28c8032803f00140658785023d004e002800f01961e14299811e80170124002800b0092004c08c80152411004e002800f01960464009830f05fe00f400c801b0786104c0078005030a032c324861517da14f200dc00f0406054a00cc07b001d004e00c8119002a2cfc00d82470786092c009801da4720b22009c00f00020014096819f01960c3c17f842305520054009818d0be200d416b8d250da2075c42186490b3e1854056818f02aa04ea009c001000a004c3dc87bb0552067c0658015045e173c2c683e10d7a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477940 : (runProg 6 (evenMask 217) (s2477940,get4 s2477940 0) p2477940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h60 h62 h64 h106 h122 h173
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2477940 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2882 u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3997,Z898,Z898⟩,Z1555,Z2280⟩,⟨⟨(R u71 Z312 71),(R u57 Z3122 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4070,Z1048,Z1048⟩,(R u42 Z1707 42),Z2439⟩,⟨⟨Z537,Z3425,Z537,Z537⟩,⟨(R u57 Z1229 57),(R Z4155 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1850,Z2627⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,Z2051,(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z4015,Z939,Z939⟩,Z1579,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z383 1),Z3245,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2475⟩,⟨⟨Z574,Z3585,Z574,Z574⟩,(R u122 Z1315 122),(R u6 Z1912 6),Z2660⟩,⟨⟨Z758,Z3943,Z758,Z758⟩,Z1468,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨Z164,(R u57 Z2925 57),Z164,Z164⟩,⟨Z978,Z4033,Z978,Z978⟩,Z1619,Z2388⟩,⟨⟨Z448,Z3307,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,(R u57 Z2499 57)⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),Z1958,Z2686⟩,⟨⟨Z790,Z3961,Z790,Z790⟩,(R u62 Z1494 62),(R (R Z2217 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3090 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4051,Z1000,Z1000⟩,Z1638,Z2414⟩,⟨⟨Z501,Z3352,Z501,Z501⟩,⟨Z1193,Z4136,Z1193,Z1193⟩,Z1830,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,Z2005,Z2707⟩,⟨⟨Z860,Z3979,Z860,Z860⟩,(R Z1533 u126 126),Z2254,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4001,Z913,Z913⟩,Z1564,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4074 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z3470,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1422,Z2061,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z4019,Z948,Z948⟩,Z1584,(R u62 Z2345 62)⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4094,Z1105,Z1105⟩,Z1768,Z2480⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,Z1328,(R u6 Z1924 6),Z2674⟩,⟨⟨Z766,Z3947,Z766,Z766⟩,(R (R Z1479 u89 89) u125 125),Z2181,(R Z2804 u126 126)⟩⟩,⟨⟨⟨Z190,(R (R (R u57 Z2929 57) u58 58) u185 185),Z190,Z190⟩,⟨Z983,Z4038,Z983,Z983⟩,Z1624,Z2393⟩,⟨⟨(R Z472 u106 106),(R Z3311 u126 126),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1150 71),Z4123,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,Z1375,(R u7 Z1976 7),Z2690⟩,⟨⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u62 Z1500 62),(R (R Z2222 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3094 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z507,Z3375,Z507,Z507⟩,⟨Z1200,Z4141,Z1200,Z1200⟩,Z1834,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3909,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,Z2028,Z2730⟩,⟨⟨Z873,Z3983,Z873,Z873⟩,Z1539,Z2258,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2891,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4005,Z925,Z925⟩,Z1569,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4080,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2464⟩,⟨⟨Z560,Z3498,Z560,Z560⟩,Z1281,Z1886,Z2647⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u57 (R u42 Z2072 42) 57),(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4024,Z952,Z952⟩,Z1590,Z2359⟩,⟨⟨(R u42 Z425 42),(R Z3262 u123 123),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2484⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,(R Z1346 u155 155),(R u70 Z1941 70),Z2678⟩,⟨⟨Z775,Z3951,Z775,Z775⟩,(R u62 Z1485 62),(R Z2193 u171 171),Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z4042,Z989,Z989⟩,Z1628,Z2399⟩,⟨⟨Z478,(R Z3316 u126 126),Z478,Z478⟩,⟨(R u71 Z1156 71),Z4127,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1810,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z630 u69 69),Z3896,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1380,(R u71 Z1993 71),Z2695⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R u42 Z2227 42),Z2835⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,(R Z4060 u60 60),Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2424⟩,⟨⟨Z516,Z3382,Z516,Z516⟩,⟨Z1210,Z4146,Z1210,Z1210⟩,Z1838,Z2606⟩,⟨⟨(R u70 Z679 70),Z3913,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,Z2038,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,Z1544,Z2268,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,(R Z4009 u60 60),Z931,Z931⟩,Z1573,(R u62 Z2332 62)⟩,⟨⟨(R u1 Z370 1),(R (R Z3234 u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2471⟩,⟨⟨Z567,Z3545,Z567,Z567⟩,(R (R Z1294 u58 58) u154 154),Z1895,Z2653⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u157 157),(R u42 Z2135 42),Z2783⟩⟩,⟨⟨⟨Z141,(R u57 Z2921 57),Z141,Z141⟩,⟨(R Z974 u148 148),Z4028,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1615,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R u42 Z434 42),Z3297,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,Z1354,(R u70 Z1949 70),Z2682⟩,⟨⟨Z784,Z3955,Z784,Z784⟩,(R u62 Z1490 62),Z2201,Z2814⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3013 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,Z4047,Z994,Z994⟩,Z1634,Z2410⟩,⟨⟨Z490,Z3320,Z490,Z490⟩,⟨Z1181,Z4132,Z1181,Z1181⟩,(R Z1825 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u71 Z2000 71),Z2699⟩,⟨⟨Z847,(R Z3973 u60 60),Z847,Z847⟩,Z1519,(R u42 Z2234 42),Z2839⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u62 (R u57 Z3112 57) 62),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4065,Z1039,Z1039⟩,(R u42 Z1698 42),Z2432⟩,⟨⟨Z525,Z3388,Z525,Z525⟩,⟨(R u57 Z1220 57),(R Z4150 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1846,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,Z2043,Z2753⟩,⟨⟨Z894,Z3991,Z894,Z894⟩,Z1549,(R Z2272 u106 106),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2883 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3998,Z902,Z902⟩,Z1561,Z2304⟩,⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4071,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1710 42),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z548 u140 140),Z3427,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u57 Z1231 57),Z4157,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1851,Z2630⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2054,(R u62 Z2762 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z4016,Z942,Z942⟩,Z1581,(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨(R Z391 u137 137),Z3246,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z4090,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2476⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,(R Z1316 u89 89),(R u6 Z1918 6),Z2663⟩,⟨⟨Z760,Z3944,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),(R Z2800 u126 126)⟩⟩,⟨⟨⟨Z187,(R u57 Z2926 57),Z187,Z187⟩,⟨Z979,Z4034,Z979,Z979⟩,Z1620,Z2389⟩,⟨⟨Z450,Z3308,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,(R u57 Z2502 57)⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2687⟩,⟨⟨Z791,Z3962,Z791,Z791⟩,(R u62 Z1496 62),(R (R Z2219 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3091 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,Z1639,Z2415⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,⟨Z1194,(R Z4137 u60 60),Z1194,Z1194⟩,Z1831,Z2583⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2011,(R Z2721 u181 181)⟩,⟨⟨Z863,Z3980,Z863,Z863⟩,Z1534,Z2255,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2887,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4002,Z916,Z916⟩,Z1565,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4076,Z1057,Z1057⟩,Z1725,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3472,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1269,(R Z4162 u60 60),Z1269,Z1269⟩,Z1881,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,Z2062,(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z4020,Z949,Z949⟩,Z1585,(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3259 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4095,Z1110,Z1110⟩,Z1773,Z2481⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,Z1330,(R u70 Z1935 70),Z2675⟩,⟨⟨Z769,Z3948,Z769,Z769⟩,(R (R Z1480 u89 89) u125 125),Z2185,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z4039,Z984,Z984⟩,Z1625,Z2394⟩,⟨⟨(R Z473 u106 106),(R Z3312 u126 126),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1152 71),Z4124,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,Z2541⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,Z1376,(R u7 Z1978 7),Z2691⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2223,Z2829⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3095,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4057,Z1013,Z1013⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨Z510,Z3376,Z510,Z510⟩,⟨Z1202,Z4142,Z1202,Z1202⟩,Z1835,Z2594⟩,⟨⟨(R u70 Z674 70),Z3910,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2033,Z2736⟩,⟨⟨Z875,Z3984,Z875,Z875⟩,Z1540,Z2259,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2892,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4006,Z926,Z926⟩,Z1570,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1743 u106 106),Z2468⟩,⟨⟨Z561,Z3501,Z561,Z561⟩,(R (R Z1291 u58 58) u154 154),Z1889,Z2648⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u157 157),(R u57 (R u42 Z2074 42) 57),Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z4025,Z953,Z953⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨(R u42 Z428 42),(R (R Z3263 u123 123) u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1122 7),(R Z4099 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,Z2485⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,(R Z1347 u155 155),(R u70 Z1944 70),Z2679⟩,⟨⟨Z777,Z3952,Z777,Z777⟩,Z1486,(R Z2194 u171 171),Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3010 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4043,Z990,Z990⟩,Z1629,Z2401⟩,⟨⟨Z480,Z3317,Z480,Z480⟩,⟨Z1158,Z4128,Z1158,Z1158⟩,(R Z1820 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1381,(R u71 Z1994 71),Z2696⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2228,Z2836⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u62 (R u57 Z3106 57) 62),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4062,Z1034,Z1034⟩,Z1693,Z2425⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,⟨Z1212,Z4147,Z1212,Z1212⟩,Z1839,Z2607⟩,⟨⟨Z682,Z3914,Z682,Z682⟩,Z1411,Z2039,(R Z2750 u125 125)⟩,⟨⟨Z884,Z3988,Z884,Z884⟩,Z1545,Z2269,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,(R Z4010 u60 60),Z933,Z933⟩,Z1575,(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨(R u1 Z373 1),(R (R Z3235 u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2472⟩,⟨⟨Z568,Z3546,Z568,Z568⟩,(R (R Z1295 u58 58) u154 154),(R Z1900 u69 69),Z2654⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1456,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨Z161,(R u57 Z2922 57),Z161,Z161⟩,⟨(R Z975 u148 148),(R Z4029 u60 60),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2382⟩,⟨⟨(R u42 Z437 42),Z3298,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,(R u57 Z2493 57)⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,Z1356,(R u70 Z1950 70),Z2683⟩,⟨⟨Z786,Z3956,Z786,Z786⟩,(R u62 Z1491 62),Z2203,Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3014 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z4048,Z996,Z996⟩,Z1635,Z2411⟩,⟨⟨Z493,Z3321,Z493,Z493⟩,⟨Z1184,Z4133,Z1184,Z1184⟩,Z1826,(R u122 Z2578 122)⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u71 Z2002 71),Z2700⟩,⟨⟨Z854,(R Z3974 u60 60),Z854,Z854⟩,(R Z1529 u126 126),(R u42 Z2236 42),Z2840⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3116 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4067,Z1041,Z1041⟩,(R u42 Z1701 42),Z2433⟩,⟨⟨Z526,Z3390,Z526,Z526⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2045,Z2754⟩,⟨⟨Z895,Z3992,Z895,Z895⟩,Z1550,(R Z2273 u106 106),Z2871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2884 u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3999,Z905,Z905⟩,Z1562,Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u62 Z3178 62),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3446,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2639⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,Z2059,(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z4017,Z945,Z945⟩,Z1582,(R u42 Z2342 42)⟩,⟨⟨(R u65 Z396 65),Z3247,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4092,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2477⟩,⟨⟨Z576,Z3608,Z576,Z576⟩,Z1322,(R u6 Z1920 6),Z2666⟩,⟨⟨Z761,Z3945,Z761,Z761⟩,(R (R Z1477 u89 89) u125 125),Z2170,(R Z2801 u126 126)⟩⟩,⟨⟨⟨Z188,(R u57 Z2927 57),Z188,Z188⟩,⟨Z981,Z4035,Z981,Z981⟩,Z1621,Z2390⟩,⟨⟨Z459,Z3309,Z459,Z459⟩,⟨(R u71 Z1146 71),(R Z4110 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1797,(R u57 Z2503 57)⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2688⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,(R u62 Z1497 62),(R (R Z2220 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3092 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,Z1640,Z2416⟩,⟨⟨Z504,Z3372,Z504,Z504⟩,⟨Z1196,Z4139,Z1196,Z1196⟩,Z1832,(R u122 Z2584 122)⟩,⟨⟨(R u70 Z668 70),Z3907,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,Z2023,(R Z2722 u181 181)⟩,⟨⟨Z868,Z3981,Z868,Z868⟩,Z1535,Z2256,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2888,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4003,Z919,Z919⟩,Z1566,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u62 Z3182 62) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4077,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,Z2462⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,⟨Z1277,Z4164,Z1277,Z1277⟩,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1425,(R u57 (R u42 Z2067 42) 57),(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z4022,Z950,Z950⟩,Z1586,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2482⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,(R Z1344 u155 155),(R u70 Z1938 70),Z2676⟩,⟨⟨Z771,Z3949,Z771,Z771⟩,Z1481,(R Z2191 u171 171),Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4040,Z986,Z986⟩,Z1626,Z2396⟩,⟨⟨Z474,(R Z3313 u126 126),Z474,Z474⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1802,Z2553⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R u71 Z1988 71),Z2692⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R u42 Z2224 42),Z2833⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3096,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4058,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨Z512,Z3378,Z512,Z512⟩,⟨Z1204,Z4143,Z1204,Z1204⟩,Z1836,Z2595⟩,⟨⟨(R u70 Z676 70),Z3911,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,Z2034,Z2742⟩,⟨⟨Z876,Z3985,Z876,Z876⟩,Z1541,Z2266,Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2893,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4007,Z928,Z928⟩,Z1571,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3232 u64 64) u191 191),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u106 106),Z2469⟩,⟨⟨Z564,Z3505,Z564,Z564⟩,(R (R Z1292 u58 58) u154 154),Z1890,Z2650⟩,⟨⟨(R u71 Z729 71),(R Z3933 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u157 157),(R u57 Z2076 57),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2919 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z972 u148 148),Z4026,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨(R u42 Z431 42),Z3295,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1124 7),Z4101,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,Z2486⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,(R Z1348 u155 155),(R u70 Z1946 70),Z2680⟩,⟨⟨Z778,Z3953,Z778,Z778⟩,Z1487,(R Z2195 u171 171),Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3011 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z991,Z4044,Z991,Z991⟩,Z1630,Z2404⟩,⟨⟨Z481,Z3318,Z481,Z481⟩,⟨Z1163,(R Z4129 u60 60),Z1163,Z1163⟩,(R Z1823 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3898,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u71 Z1997 71),Z2697⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3971,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,Z2230,Z2837⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u62 (R u57 Z3110 57) 62),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4063,Z1035,Z1035⟩,(R u42 Z1695 42),Z2427⟩,⟨⟨Z521,Z3385,Z521,Z521⟩,⟨Z1213,Z4148,Z1213,Z1213⟩,Z1842,(R Z2615 u179 179)⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,Z1412,Z2040,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z886,Z3989,Z886,Z886⟩,Z1546,(R Z2270 u106 106),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4013,Z935,Z935⟩,Z1576,(R u62 Z2337 62)⟩,⟨⟨(R u1 Z379 1),(R (R Z3236 u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2473⟩,⟨⟨Z569,Z3550,Z569,Z569⟩,(R u122 Z1308 122),(R Z1901 u69 69),Z2657⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1457,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨Z162,(R u57 Z2923 57),Z162,Z162⟩,⟨(R Z976 u148 148),Z4031,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,Z2383⟩,⟨⟨(R u42 Z440 42),Z3299,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1130 7),Z4106,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1789,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3797,Z610,Z610⟩,Z1365,(R u70 Z1951 70),Z2684⟩,⟨⟨Z787,Z3959,Z787,Z787⟩,Z1492,Z2205,Z2817⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3015 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4049,Z998,Z998⟩,Z1636,Z2412⟩,⟨⟨Z495,Z3328,Z495,Z495⟩,⟨Z1187,Z4134,Z1187,Z1187⟩,Z1827,Z2579⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u71 Z2003 71),Z2701⟩,⟨⟨Z856,Z3977,Z856,Z856⟩,(R Z1530 u126 126),(R u42 Z2238 42),Z2841⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,(R u42 Z1704 42),Z2434⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,(R Z2620 u179 179)⟩,⟨⟨(R u7 Z697 7),Z3921,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2048,(R u62 Z2755 62)⟩,⟨⟨Z896,Z3995,Z896,Z896⟩,Z1552,(R Z2275 u106 106),(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2885 u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4000,Z907,Z907⟩,Z1563,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4073,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1720,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z551 u140 140),Z3469,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1234 57),(R Z4159 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2060,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2905,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1583,(R u62 Z2343 62)⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4093,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2479⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,Z1327,(R u6 Z1921 6),(R Z2673 u60 60)⟩,⟨⟨Z763,Z3946,Z763,Z763⟩,(R Z1478 u125 125),Z2177,(R Z2803 u126 126)⟩⟩,⟨⟨⟨Z189,(R u57 Z2928 57),Z189,Z189⟩,⟨Z982,Z4036,Z982,Z982⟩,Z1623,Z2392⟩,⟨⟨(R Z469 u106 106),Z3310,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,(R u57 Z2505 57)⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1968 7),Z2689⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1499 62),(R Z2221 u123 123),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3093 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4055,Z1003,Z1003⟩,(R u1 Z1644 1),Z2418⟩,⟨⟨Z506,Z3373,Z506,Z506⟩,⟨Z1198,Z4140,Z1198,Z1198⟩,Z1833,Z2586⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2025,Z2729⟩,⟨⟨Z872,Z3982,Z872,Z872⟩,Z1538,Z2257,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2890,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1567,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1741 u106 106),Z2463⟩,⟨⟨Z557,Z3491,Z557,Z557⟩,⟨Z1280,(R Z4166 u60 60),Z1280,Z1280⟩,Z1884,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1427,(R u57 (R u42 Z2070 42) 57),(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1587,Z2357⟩,⟨⟨Z424,(R Z3261 u125 125),Z424,Z424⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2483⟩,⟨⟨Z586,Z3651,Z586,Z586⟩,(R Z1345 u155 155),(R u70 Z1940 70),Z2677⟩,⟨⟨Z772,Z3950,Z772,Z772⟩,Z1482,(R Z2192 u171 171),Z2807⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z988,Z4041,Z988,Z988⟩,Z1627,Z2398⟩,⟨⟨Z477,(R Z3314 u126 126),Z477,Z477⟩,⟨(R u71 Z1155 71),Z4126,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1804,Z2560⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R u71 Z1991 71),Z2693⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R u42 Z2225 42),Z2834⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3097,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4059,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z513,Z3380,Z513,Z513⟩,⟨Z1207,(R Z4144 u60 60),Z1207,Z1207⟩,Z1837,Z2600⟩,⟨⟨(R u70 Z677 70),Z3912,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2035,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z878,Z3986,Z878,Z878⟩,Z1543,Z2267,Z2854⟩⟩⟩,⟨⟨⟨⟨Z35,Z2894,Z35,Z35⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1572,(R u42 Z2330 42)⟩,⟨⟨Z368,(R (R Z3233 u64 64) u191 191),Z368,Z368⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u106 106),Z2470⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,(R (R Z1293 u58 58) u154 154),Z1892,Z2651⟩,⟨⟨(R u71 Z730 71),(R Z3934 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u157 157),(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2920 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u148 148),Z4027,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z433,Z3296,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4103,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,Z2487⟩,⟨⟨(R Z602 u5 5),Z3752,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1353,(R u70 Z1947 70),Z2681⟩,⟨⟨Z781,Z3954,Z781,Z781⟩,(R u62 Z1488 62),(R Z2196 u171 171),Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3012 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,(R Z4045 u60 60),Z992,Z992⟩,Z1633,Z2409⟩,⟨⟨Z484,Z3319,Z484,Z484⟩,⟨Z1178,Z4131,Z1178,Z1178⟩,(R Z1824 u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u71 Z1999 71),Z2698⟩,⟨⟨Z845,Z3972,Z845,Z845⟩,Z1518,Z2232,Z2838⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u62 (R u57 Z3111 57) 62),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,Z1696,Z2430⟩,⟨⟨Z522,Z3386,Z522,Z522⟩,⟨Z1214,Z4149,Z1214,Z1214⟩,Z1844,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,Z2042,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z892,Z3990,Z892,Z892⟩,Z1547,(R Z2271 u106 106),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4014,Z937,Z937⟩,Z1578,(R u62 Z2339 62)⟩,⟨⟨(R u1 Z382 1),(R Z3237 u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),(R Z4087 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2474⟩,⟨⟨Z570,Z3582,Z570,Z570⟩,(R u122 Z1313 122),(R Z1902 u69 69),Z2659⟩,⟨⟨Z755,Z3942,Z755,Z755⟩,Z1462,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2791⟩⟩,⟨⟨⟨Z163,(R u57 Z2924 57),Z163,Z163⟩,⟨(R Z977 u148 148),Z4032,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1618,Z2385⟩,⟨⟨Z442,Z3300,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,(R u57 Z2497 57)⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),Z1952,Z2685⟩,⟨⟨Z789,Z3960,Z789,Z789⟩,Z1493,Z2214,Z2818⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3089 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4050,Z999,Z999⟩,Z1637,Z2413⟩,⟨⟨Z496,Z3351,Z496,Z496⟩,⟨Z1191,Z4135,Z1191,Z1191⟩,Z1828,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u60 60),(R u71 Z2004 71),Z2704⟩,⟨⟨Z858,Z3978,Z858,Z858⟩,(R Z1532 u126 126),Z2241,Z2843⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4069,Z1045,Z1045⟩,Z1705,Z2435⟩,⟨⟨Z528,Z3424,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2626⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2049,(R u62 Z2758 62)⟩,⟨⟨Z897,Z3996,Z897,Z897⟩,Z1553,Z2276,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477940 ok2477940)
