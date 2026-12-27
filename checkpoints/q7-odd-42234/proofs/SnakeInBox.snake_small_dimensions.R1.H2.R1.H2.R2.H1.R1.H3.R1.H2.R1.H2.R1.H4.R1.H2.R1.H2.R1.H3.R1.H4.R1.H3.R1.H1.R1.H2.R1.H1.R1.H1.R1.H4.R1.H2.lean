import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630838362) (lf 155653) (lf 155653)) (lf 58827831894059) (lf 14027432133) (lf 141303419363565)) (node (node (lf 401425) (lf 109962437656616) (lf 401425) (lf 401425)) (lf 1387141674337476644) (lf 1549291054346960920) (lf 3416479)) (node (node (lf 828750302635278472) (lf 123158724870216) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064504365) (lf 106390194929471084095537184) (lf 3522881)) (node (lf 11476967587) (lf 55531042021443) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 565253) (lf 12080021521) (lf 565253) (lf 565253)) (lf 11879686315) (lf 16040730831) (lf 140754200363192)) (node (node (lf 46732801155093) (lf 14362771508) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168982) (lf 53332555817037) (lf 3277077)) (node (node (lf 4093911069) (lf 14631485530) (lf 4093911069) (lf 4093911069)) (lf 139100905971869) (lf 1153045214430625952) (lf 3408207)) (node (lf 125906229436579) (lf 8412634141899923931268) (lf 1941613) (lf 12080021509))) (node (node (node (lf 6198790635083801870468) (lf 15301640209) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 101553901350691461298487312) (lf 16980353213)) (node (node (lf 1252013892092182534) (lf 15302312036) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 106115288719513) (lf 139103322218701) (lf 3408169)) (node (node (lf 12819112095) (lf 15436873824) (lf 12819112095) (lf 12819112095)) (lf 864796144299327662) (lf 131407277777095) (lf 3375457)) (node (lf 100617059377319) (lf 1646665) (lf 139104127590605) (lf 15033475168))) (node (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (lf 91882494649641645491191824) (lf 121510330671253) (lf 141304224686305)) (node (node (lf 48930482233367) (lf 16644522042) (lf 48930482233367) (lf 48930482233367)) (lf 9150449853405433495704) (lf 6376087631) (lf 3178809)) (node (node (lf 123705863954589) (lf 16913350762) (lf 123705863954589) (lf 123705863954589)) (lf 9445602264933595545776) (lf 128108608659657) (lf 3457387)) (node (lf 89464347826477860678565896) (lf 1663051) (lf 131407411994831) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 1884295) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 15906480325) (lf 141303419347177)) (node (node (lf 1450129) (lf 123156577386536) (lf 1450129) (lf 1450129)) (lf 101716973625493) (lf 51133398212635) (lf 3547567)) (node (node (lf 50029725442067) (lf 131954818023496) (lf 50029725442067) (lf 50029725442067)) (lf 11658617006051033448476) (lf 123710025212113) (lf 3342661)) (node (lf 55528088969251) (lf 55531042086981) (lf 9150666052579047833768) (lf 3473791))) (node (node (node (lf 1613957) (lf 12482723857) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 14966972615) (lf 2072811)) (node (node (lf 117108257235091) (lf 15436513332) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 53332555767885) (lf 3375385)) (node (node (lf 12684894365) (lf 15705227370) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 1603340847951945764) (lf 3391829)) (node (lf 125906229502117) (lf 1630279) (lf 59930565189709) (lf 12482723845))) (node (node (node (lf 368657) (lf 15704342545) (lf 368657) (lf 368657)) (lf 16040452263) (lf 132506252353741) (lf 1056879)) (node (node (lf 100615985504407) (lf 2031798) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297241) (lf 9298167940976811344076) (lf 3522857)) (node (node (lf 14966579355) (lf 16913268832) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 130857454854342) (lf 3490145)) (node (lf 127005338427555) (lf 99135754527523827993837576) (lf 8855504637150434525356) (lf 1884293))) (node (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 120960574849172) (lf 141303956250817)) (node (node (lf 84628054252196339615170568) (lf 14362869824) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 33539064422427) (lf 123710025195679) (lf 3440955)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 132506789404841) (lf 3375473)) (node (lf 101716168335497) (lf 12175328513094859710530) (lf 1080995317913600174) (lf 1490951)))) (node (node (node (node (lf 1335443) (lf 2031623) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 5436465227) (lf 9445818464107210014928)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 101167217803412) (lf 12765570287955624935450) (lf 3195149)) (node (node (lf 87421711769747) (lf 119860995244116) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021037) (lf 141302345490593) (lf 3342663)) (node (lf 55528894308389) (lf 117111747289283) (lf 61030211084331) (lf 1105925))) (node (node (node (lf 581639) (lf 13422362641) (lf 581639) (lf 581639)) (lf 15906349229) (lf 1712209) (lf 1925307)) (node (node (lf 117108525703317) (lf 16912908340) (lf 117108525703317) (lf 117108525703317)) (lf 35737953443865) (lf 139103322218715) (lf 3490073)) (node (node (lf 14832607389) (lf 123159932829786) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 130307766132933) (lf 3539285)) (node (lf 8412526040113556504708) (lf 118211393167559) (lf 13429734148748914294828) (lf 13422362629))) (node (node (node (lf 1417361) (lf 2031633) (lf 1417361) (lf 1417361)) (lf 35737416622121) (lf 8855446076609906966672) (lf 2105473)) (node (node (lf 118208171532435) (lf 116560715481146) (lf 118208171532435) (lf 118208171532435)) (lf 101716973658265) (lf 9298154428528259072156) (lf 3211569)) (node (node (lf 1318945) (lf 16644866148) (lf 1318945) (lf 1318945)) (lf 96718788228421268019740704) (lf 130857387475110) (lf 3391845)) (node (lf 8486285992611741450374) (lf 128106595147973) (lf 62129856929839) (lf 2031621))) (node (node (node (lf 1695879) (lf 128653061865496) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 14899929238) (lf 1157563658807279808)) (node (node (lf 101715094462613) (lf 15436611648) (lf 101715094462613) (lf 101715094462613)) (lf 11584834534455803985946) (lf 122610245099679) (lf 3277117)) (node (lf 8265006124671624773776) (lf 1450199766641705027) (lf 136905372803301) (lf 3482023)) (node (lf 6789194545579406164104) (lf 1053962173263995074) (lf 62129856946225) (lf 12886007872)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 46730922074131) (lf 102266661453876) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091735) (lf 14967070875) (lf 3326221)) (node (node (lf 120407194820755) (lf 128657088397396) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472885) (lf 1013431976714698912) (lf 3457353)) (node (lf 99517145063587) (lf 125907840344261) (lf 1630363545496281130) (lf 10200743941))) (node (node (node (lf 1630343) (lf 1753233) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 62127843418185) (lf 17249050845)) (node (node (lf 7822122132367603810436) (lf 14228570196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107974313) (lf 121510733455517) (lf 3227941)) (node (node (lf 4228112407) (lf 131956025983066) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 129757943210148) (lf 3440987)) (node (lf 1324083581831888902) (lf 127008023044291) (lf 132507057823949) (lf 1753093))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 12544200349672429617172) (lf 70926084087873)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184553) (lf 6510338139) (lf 3424565)) (node (node (lf 53328528777241) (lf 2031846) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744825) (lf 57731139051561) (lf 3539301)) (node (lf 89464347826477860678582308) (lf 8560226109437932765320) (lf 7449960495) (lf 1187847))) (node (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827363070096) (lf 53332287332425) (lf 3195139)) (node (node (lf 101715094446217) (lf 16913006656) (lf 101715094446217) (lf 101715094446217)) (lf 1548349) (lf 1843297) (lf 3408193)) (node (lf 2885984291) (lf 111063963566275) (lf 136904835899561) (lf 3449251)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 111225344864161882050265136) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 14832771277) (lf 132507192107217)) (node (node (lf 663569) (lf 116559507521576) (lf 663569) (lf 663569)) (lf 1387141674337476628) (lf 1549287205720621080) (lf 3449251)) (node (node (lf 828750302635262088) (lf 125357748158536) (lf 828750302635262088) (lf 828750302635262088)) (lf 33539064504349) (lf 106390194929471084095471648) (lf 3547567)) (node (lf 93469629776035) (lf 46734412161093) (lf 9150666052579048063176) (lf 3383707))) (node (node (node (lf 1122437) (lf 12080783412) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 13893198023) (lf 17181909176)) (node (node (lf 46732801187861) (lf 119858847760436) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 53332555816989) (lf 3162391)) (node (node (lf 6241361941) (lf 15034138720) (lf 6241361941) (lf 6241361941)) (lf 7084401006900703232156) (lf 1876069) (lf 3440975)) (node (lf 99517413531813) (lf 8412670170696942895236) (lf 62129722712165) (lf 12080685108))) (node (node (node (lf 7379382255801213173892) (lf 15302008932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 132505178595529) (lf 141304224653533)) (node (node (lf 1252017190627065862) (lf 1884342) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 136902151184567) (lf 139103322218653) (lf 3424553)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 864796144299327646) (lf 131407277777063) (lf 3408225)) (node (lf 127005338443943) (lf 48933703852041) (lf 139104127590573) (lf 15301640197))) (node (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 14765695172) (lf 141304224686273)) (node (node (lf 48932092846103) (lf 16912957498) (lf 48932092846103) (lf 48932092846103)) (lf 9150449853405299277976) (lf 6376087583) (lf 3277113)) (node (node (lf 123705863954585) (lf 16644964464) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595545760) (lf 128108608659625) (lf 3506539)) (node (lf 97318121824421) (lf 58829979623499) (lf 131407411994799) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 15704342535) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 15906611405) (lf 132507057856721)) (node (node (lf 1712273) (lf 125355600674856) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 52232909840411) (lf 3383707)) (node (node (lf 50031738724379) (lf 16644636744) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665325) (lf 141302345490653) (lf 3162439)) (node (lf 55528894275619) (lf 97926681115943859833552900) (lf 9150666052578913616040) (lf 3506559))) (node (node (node (lf 73735) (lf 12483436602) (lf 73735) (lf 73735)) (lf 15906250925) (lf 16040714439) (lf 2072795)) (node (node (lf 99516339626131) (lf 128654940913716) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542185) (lf 53332555767837) (lf 3408153)) (node (node (lf 14832378013) (lf 16107880560) (lf 14832378013) (lf 14832378013)) (lf 35738356244527) (lf 13134568226422339960868) (lf 3424597)) (node (lf 6641602578041397330052) (lf 43435608825923) (lf 59930565189677) (lf 12483338298))) (node (node (node (lf 630801) (lf 15704662122) (lf 630801) (lf 630801)) (lf 16040583343) (lf 132506252353737) (lf 909407)) (node (node (lf 118208171548823) (lf 2064566) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703145) (lf 8265136760400524181660) (lf 3457325)) (node (node (lf 12819095703) (lf 15436906596) (lf 12819095703) (lf 12819095703)) (lf 96718788228421268288241712) (lf 130857454854310) (lf 3514795)) (node (lf 127005875298467) (lf 99135754527527676485877768) (lf 9298240007368015970476) (lf 15704342533))) (node (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 120960574849172) (lf 141303956119745)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638576050203) (lf 123710025162959) (lf 3473723)) (node (lf 123708011454617) (lf 1597507) (lf 136904835915977) (lf 3408241)) (node (lf 128104447402121) (lf 120410416455883) (lf 1076488969238724782) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 2031751) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 5436465223) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 16644374568) (lf 10403111059) (lf 10403111059)) (lf 103366241058964) (lf 1558297154224209946) (lf 3244301)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 123709890896033) (lf 3375433)) (node (lf 55528894341157) (lf 125907840311491) (lf 59930564976683) (lf 139269))) (node (node (node (lf 1122439) (lf 13422960712) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 53331750412361) (lf 1794235)) (node (node (lf 117110136316053) (lf 12483739706) (lf 117110136316053) (lf 117110136316053)) (lf 1405154423310975000) (lf 123709890977949) (lf 3522841)) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 128108474179749) (lf 3178841)) (node (lf 8412526040113757855876) (lf 127007486189767) (lf 132507057873125) (lf 13422862408))) (node (node (node (lf 1679505) (lf 2031761) (lf 1679505) (lf 1679505)) (lf 62125695688745) (lf 8855446076609772716176) (lf 8657969249)) (node (node (lf 118209782145171) (lf 14362820666) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280873) (lf 9298167940976408625308) (lf 3309873)) (node (node (lf 53328528793625) (lf 16913301604) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228420168508112928) (lf 1908841) (lf 3424613)) (node (lf 8486322021408760414342) (lf 128106595147913) (lf 7584211023) (lf 2031749))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 14430027926) (lf 1157561459784024256)) (node (node (lf 101715631349911) (lf 128655746220096) (lf 101715631349911) (lf 101715631349911)) (lf 1414163272302936090) (lf 1008928926708908190) (lf 3162431)) (node (lf 8265006124671624741008) (lf 13356277955) (lf 132506789388489) (lf 3506545)) (node (lf 8560118009301034123428) (lf 1679437) (lf 62129856913457) (lf 13422362631)))) (node (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 7315234853) (lf 100949364644900102929465414) (lf 9445818463007429755056)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 999920078253801626) (lf 3162383)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 1153045214564941984) (lf 3490121)) (node (lf 125905424130211) (lf 125908377215173) (lf 1630363545428901930) (lf 10201636888))) (node (node (node (lf 40134926082057) (lf 14630920282) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 62128917192781) (lf 17249050813)) (node (node (lf 7822230220957683957892) (lf 1753270) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974297) (lf 123709890928845) (lf 3162407)) (node (node (lf 6375596055) (lf 16644784218) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 127558718357668) (lf 3490139)) (node (lf 96218610196643) (lf 127008023109831) (lf 132507057823917) (lf 1753221))) (node (node (node (lf 918828892453732484) (lf 98966247473176) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 1531274456747122708) (lf 141304224751857)) (node (node (lf 7896026205551489900678) (lf 15436562490) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184537) (lf 53332690034719) (lf 3473717)) (node (node (lf 53330676293661) (lf 2064614) (lf 53330676293661) (lf 53330676293661)) (lf 106115557171361) (lf 62129453998121) (lf 3359083)) (node (lf 89464347790445215167578120) (lf 1044945627757707400) (lf 132507192090855) (lf 1187975))) (node (node (node (lf 1187857) (lf 12215189544) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 53332287332377) (lf 3219847)) (node (node (lf 720660063086346376) (lf 116561655005256) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026805) (lf 70925010313297) (lf 3440961)) (node (lf 2886000675) (lf 1613893) (lf 136905372803273) (lf 3187075)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 111225898279995991998988336) (lf 1753095))))) (node (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 15906513101) (lf 132507192074417)) (node (node (lf 1187977) (lf 14362673192) (lf 1187977) (lf 1187977)) (lf 1387139475112755220) (lf 1794139) (lf 3482023)) (node (node (lf 1269787) (lf 15436677192) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 106390194929471083827036192) (lf 3424579)) (node (lf 1351717) (lf 55530505183301) (lf 9150666052579048063144) (lf 3408255))) (node (node (node (lf 1220741) (lf 1490961) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 14966972619) (lf 16712007864)) (node (node (lf 83418980732527781374738436) (lf 123157382692916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552431766) (lf 51133398294605) (lf 3227927)) (node (node (lf 10537361557) (lf 15302574180) (lf 10537361557) (lf 10537361557)) (lf 9298023808194401632412) (lf 59930162274341) (lf 3211601)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 62129722712141) (lf 1490949))) (node (node (node (lf 7379454313395251101828) (lf 1884177) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 132506252353743) (lf 141304224522429)) (node (node (lf 100615582834835) (lf 15704965226) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 139103053717709) (lf 3457321)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 864796144299262110) (lf 128108608413863) (lf 3440993)) (node (lf 127005875314855) (lf 99135754527527676485877828) (lf 9298240007368016167116) (lf 15301910628))) (node (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 14765695124) (lf 141304224555201)) (node (node (lf 84628054144109948558278664) (lf 109964048269376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1531963) (lf 123710025195735) (lf 3359035)) (node (node (lf 123708011454623) (lf 16913399920) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595480224) (lf 136905372803303) (lf 3342701)) (node (lf 101716168335525) (lf 58829979639883) (lf 1080995317913796814) (lf 12080021511)))) (node (node (node (node (lf 1335431) (lf 16107044871) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 8707854109071898132676) (lf 132507057856689)) (node (node (lf 1204243) (lf 15436415016) (lf 1204243) (lf 1204243)) (lf 103366442524836) (lf 1558297154291458122) (lf 3211529)) (node (node (lf 50031738740763) (lf 16913072200) (lf 50031738740763) (lf 50031738740763)) (lf 103916399665309) (lf 123710025212065) (lf 3211591)) (node (lf 29140078370853) (lf 117111478853827) (lf 1925227) (lf 3539327))) (node (node (node (lf 188423) (lf 12885426193) (lf 188423) (lf 188423)) (lf 12684992677) (lf 16040845519) (lf 2072763)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (lf 35737953542169) (lf 123709890978005) (lf 3424537)) (node (node (lf 12684861589) (lf 2031830) (lf 12684861589) (lf 12684861589)) (lf 4362592315) (lf 1603338648727093284) (lf 3473749)) (node (lf 8412490009117514285188) (lf 1468216364241534982) (lf 62129722662989) (lf 12885426181))) (node (node (node (lf 9887797121271134814212) (lf 16107044881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 7449862207)) (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 106115288703129) (lf 9298167940976811344028) (lf 3522861)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 96718788228421268288241696) (lf 127558852591782) (lf 3539297)) (node (lf 127005875364007) (lf 99135754527527676485861384) (lf 1957999) (lf 16107044869))) (node (node (node (lf 1302663) (lf 125354526933016) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 122609976533143) (lf 141303419248833)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414164371881812010) (lf 123710025162911) (lf 3506491)) (node (lf 7084274890716363292816) (lf 4765294659) (lf 136904835915945) (lf 3441009)) (node (lf 128104984289445) (lf 981897982156300482) (lf 1974385) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 2064391) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 84672462880915) (lf 16912810024) (lf 84672462880915) (lf 84672462880915)) (lf 846777897163456660) (lf 122610379350219) (lf 3260685)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 141302345474209) (lf 3408201)) (node (lf 88255274414894044026257412) (lf 125908377182403) (lf 61030076604459) (lf 1187845))) (node (node (node (lf 1237127) (lf 14227767313) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 62128917192783) (lf 138554170359994)) (node (node (lf 117110136348821) (lf 12886392896) (lf 117110136348821) (lf 117110136348821)) (lf 1405158271937216536) (lf 121510733455565) (lf 3277089)) (node (node (lf 2214846491) (lf 15436824666) (lf 2214846491) (lf 2214846491)) (lf 11732417495893935505438) (lf 130307497435301) (lf 3359067)) (node (lf 1368103) (lf 127008023060679) (lf 139104127639781) (lf 14227767301))) (node (node (node (lf 1417373) (lf 2064401) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 1744981) (lf 8657969217)) (node (node (lf 118209782210711) (lf 119859250413626) (lf 118209782210711) (lf 118209782210711)) (lf 136901614280857) (lf 1826911) (lf 3375413)) (node (node (lf 53330676293663) (lf 15705358442) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 62129454227529) (lf 3457381)) (node (lf 8486322024707295297670) (lf 128107132035269) (lf 7584210991) (lf 2064389))) (node (node (node (lf 1695903) (lf 16644243480) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 122060220711062) (lf 3162371)) (node (node (lf 101715094462601) (lf 131954281152576) (lf 101715094462601) (lf 101715094462601)) (lf 1414164371814563866) (lf 1008928926440472734) (lf 3350935)) (node (lf 1335331) (lf 13624713411) (lf 132506789388457) (lf 3539313)) (node (lf 8560081976655523119240) (lf 5167996997) (lf 111225898279995991999184976) (lf 13422878792)))) (node (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 7315365933) (lf 14027448519) (lf 141303956185273)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 1810525) (lf 3211535)) (node (node (lf 981871590655615122) (lf 16644735060) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 9445746397716005126304) (lf 3539273)) (node (lf 99517413499043) (lf 125908377247941) (lf 16040960235) (lf 11274616837))) (node (node (node (lf 79791760605864921497911300) (lf 15033171985) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 62128917192777) (lf 16980484317)) (node (node (lf 1237015) (lf 14631223386) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 139103322218709) (lf 3211559)) (node (node (lf 10805829787) (lf 16913219674) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 129757741613220) (lf 3539291)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 139104396091597) (lf 14630821978))) (node (node (node (lf 253969) (lf 12215058456) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 1531272257522401300) (lf 141304224751841)) (node (node (lf 7896026205551422750854) (lf 128655343566906) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614182553) (lf 6510338127) (lf 3506485)) (node (node (lf 53330676293657) (lf 131957099724906) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728417) (lf 132506789404901) (lf 3391851)) (node (lf 89464347826474012186542088) (lf 1044949476249747592) (lf 132507192058063) (lf 10200743943))) (node (node (node (lf 139273) (lf 102265856147496) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 48933972287513) (lf 3227907)) (node (node (lf 828750302635278484) (lf 14362935368) (lf 828750302635278484) (lf 828750302635278484)) (lf 35738222026797) (lf 53332555735073) (lf 3473729)) (node (lf 1306066984232058915) (lf 46734143692867) (lf 136905372803241) (lf 3219847)) (node (lf 1400875) (lf 7315628109) (lf 111225898279995991730552880) (lf 1753223))))) (node (node (node (node (node (lf 1335429) (lf 1884167) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 14832738501) (lf 141303419363537)) (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (lf 1387141674136010772) (lf 52233044189259) (lf 3514795)) (node (node (lf 50029859676187) (lf 128656283091016) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 106390194929469984315408416) (lf 3178821)) (node (lf 29139809902627) (lf 55531042054213) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 1351813) (lf 1491089) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 16040714443) (lf 140754200363192)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 104465886920854) (lf 51133398294557) (lf 3326231)) (node (node (lf 10805813397) (lf 1884374) (lf 10805813397) (lf 10805813397)) (lf 9298023808193998979228) (lf 1603340847951945796) (lf 3375445)) (node (lf 125906229469349) (lf 8412670172896167501956) (lf 62129722712109) (lf 1491077))) (node (node (node (lf 237585) (lf 1884305) (lf 237585) (lf 237585)) (lf 12819226791) (lf 132505178579145) (lf 1153060608667254972)) (node (node (lf 118207768879251) (lf 16107618416) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 139103053717661) (lf 3506473)) (node (node (lf 12819095707) (lf 16644833376) (lf 12819095707) (lf 12819095707)) (lf 860289795624386718) (lf 131407143297191) (lf 3473761)) (node (lf 100617059360931) (lf 99135754491495030974873608) (lf 9298240007368016167084) (lf 1884165))) (node (node (node (lf 1302673) (lf 14362542104) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 14295793812) (lf 141303956250849)) (node (node (lf 84628054252200188107210772) (lf 116561118134336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638710399019) (lf 123710025195727) (lf 3391803)) (node (node (lf 123705863938201) (lf 2064632) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933327044768) (lf 132506789404873) (lf 3285391)) (node (lf 128104447402149) (lf 58829979607107) (lf 1080995317913796782) (lf 12080701492)))) (node (node (node (node (lf 1597575) (lf 16107233392) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 1695823) (lf 132507057660081)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 103366442524820) (lf 1558297154291458074) (lf 3178765)) (node (node (lf 50031738707987) (lf 14363033684) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021045) (lf 141302345490641) (lf 3227975)) (node (lf 55528357437477) (lf 125907571876035) (lf 61030211084363) (lf 57349))) (node (node (node (lf 319495) (lf 12886089792) (lf 319495) (lf 319495)) (lf 15906218149) (lf 8781650092566125297862) (lf 1925339)) (node (node (lf 117110136283283) (lf 16644472884) (lf 117110136283283) (lf 117110136283283)) (lf 31339638497305) (lf 123709890977997) (lf 3473689)) (node (node (lf 14832345237) (lf 2064598) (lf 14832345237) (lf 14832345237)) (lf 4362592303) (lf 1603340847750348836) (lf 3490133)) (node (lf 8412526037914533249156) (lf 127007083520195) (lf 62129722662957) (lf 12885991488))) (node (node (node (lf 1286289) (lf 16107315312) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 8855378520966094717072) (lf 1720445433782452286)) (node (node (lf 100615985488019) (lf 109963645616186) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184565) (lf 9298167940976811278492) (lf 3178801)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 96718788228421268288176160) (lf 1071984270166769830) (lf 3375461)) (node (lf 6715398561535624495238) (lf 114912455614661) (lf 7584211051) (lf 16107217008))) (node (node (node (lf 1433735) (lf 15436283928) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 14899929286) (lf 1157563659344150720)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (lf 1414164371881811994) (lf 122610245099727) (lf 3522875)) (node (lf 8264866511433774596240) (lf 5033730115) (lf 128108608430249) (lf 3457393)) (node (lf 128105521160357) (lf 1053955576194228418) (lf 62129856946257) (lf 12885426183)))) (node (node (node (node (lf 873787397950718084) (lf 2064519) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 6375989323) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 12215287860) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 14967087323) (lf 3293453)) (node (node (lf 102815008776339) (lf 15436775508) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138589) (lf 1153045214564942032) (lf 3424585)) (node (lf 95119098552483) (lf 117111747322053) (lf 1630363545496281162) (lf 1187973))) (node (node (node (lf 1368199) (lf 14228267092) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 53331750395977) (lf 17249050861)) (node (node (lf 6641530511650192507012) (lf 13423263816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719541) (lf 139103053766869) (lf 3424547)) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (lf 106115691405495) (lf 129757943210180) (lf 3391835)) (node (lf 25841275035683) (lf 118211393151171) (lf 139104396091621) (lf 14228168788))) (node (node (node (lf 1679517) (lf 2064529) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 1531274456747122756) (lf 8657838145)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288604825) (lf 53332690034767) (lf 3391797)) (node (node (lf 35736342732825) (lf 16108011632) (lf 35736342732825) (lf 35736342732825)) (lf 106115691389089) (lf 62129454227497) (lf 3506533)) (node (lf 1384489) (lf 936859236700815496) (lf 7449960527) (lf 2064517))) (node (node (node (lf 1695919) (lf 16912678936) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 122060220711062) (lf 3187075)) (node (node (lf 101715631349909) (lf 16644571200) (lf 101715631349909) (lf 101715631349909)) (lf 855787295844155546) (lf 1004422578034032798) (lf 3375425)) (node (lf 2617548835) (lf 13624729795) (lf 136904835899593) (lf 3252619)) (node (lf 8560118005452542083208) (lf 7315497035) (lf 111225898279995991999184944) (lf 14227767303)))) (node (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 14966989007) (lf 17181909224)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 104465954168998) (lf 53332555817045) (lf 3244303)) (node (node (lf 1286173) (lf 16913170516) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 1153045214564843680) (lf 3195211)) (node (lf 125905692565667) (lf 7822338331541218279556) (lf 1071986469458493610) (lf 11275378728))) (node (node (node (lf 110512261243017) (lf 15033573472) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 101553901283135817486237712) (lf 16980484285)) (node (node (lf 17044108140563) (lf 15033876576) (lf 17044108140563) (lf 17044108140563)) (lf 106115288719529) (lf 123709890928797) (lf 3375401)) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 1062977070777794724) (lf 3318163)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 139104396091565) (lf 15033171973))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 141304224751809)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 6510338079) (lf 3522869)) (node (node (lf 87045020344130017658339344) (lf 16644915306) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7121298999747529801888) (lf 136904835916005) (lf 3441003)) (node (lf 89464347826477860678582280) (lf 1044949476249731208) (lf 132507192058031) (lf 10201653272))) (node (node (node (lf 270353) (lf 105564391079976) (lf 270353) (lf 270353)) (lf 11363464596172608667668) (lf 53332287234073) (lf 3252619)) (node (node (lf 828746454143238280) (lf 119860189937736) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738222026781) (lf 106390194929471084095537232) (lf 3506497)) (node (lf 11208532131) (lf 55530236715075) (lf 132506789159081) (lf 3416479)) (node (lf 58827831877675) (lf 13758980293) (lf 111225898279994892218925104) (lf 14630469639))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf41464a31887a17d2517c659087a17fa513c62b09ed289624e837b08d1287e04b8290943b18ac42b4a0d82b61a463488064813b02741414a018ade1522347c68f00992776050845a939b0e1c29346779382149a33ac6770ce9272e0508282935707fc101848f091a042c08783e707c625ca4d4c191130226964d7852893471954196864e930302840c882af05091ee61ba83ff07491ed60e281f88f5b0c744e647a1880a100429b479d8bbe07242a5479382d2130c28d4481877612023c8c407073d1e3e1dc878f0a9211dc2ef85dd01aa01e23c7c015077215242a685df039d1cce20383a48e331c6439988810aae240a399c55b0aaa222a30cc5df0c311c6638c894e8e53194c427471b855e00ec07647199212156444846e18c56136449d46d786320a3a351c3b30a911a1e3b88718890317742a442b38b4214da0edc1b50aa103862888100818306d42a540018fa2120439484810fa2000400c89a90556272c3ce401985521892000c7d113521ee43e8848105521e84312855301c21e6405e87950f22007c00d801900021e3c1a487a5018227bc4c486a3036a19dc37082b303ae1b5c3e6825d03b61b1c343871b144a1ec402281010e661efc28884708e671f3407087990042006c3ea87930f6a10f423c83cc8daf03843cc80bd0f2a1e4400c86670af6011408080ff024e05040b844818fa212044ee862289031f444c087a1017a1ee44ee84810042007c00e801b08e618941d48553144a1ec41e4871509071a0436b828489031f444ee8625090228943d884791355120607080010f1e120c24087330cee1a8c06044838fa227744c087a10c4a1ee405e87d108e2038423984290752154c010801b00021e3c3d280c10d4619dc399848313461b5c3408715078e1eb450649a393461ea44d282a093bb03843cc82c90f49273e16a8622934f0b54312499d84ba07824c0c7b901c21e6416a8625017a1e9451789888f5b15943e3479385aa188c059898108c9038607087d08aeb069c2ba8538865f0b2c4e740e18f7202f4070832f0e530aa431146c9943e1162352c7290efe1d0a197c32f135119fe50e8716865f1e543c882ad05621e943d0879d13de26240e0847308e210a40a7807881c302f407087b90cfe11cc1d4832e8d070dcc1df432f8c3e154c3118021003e007400d8a270f620f2438a86810dae0a1419787a48cff26a43dc80e1017a19fc3d889ab0ca2007400d815d01da1ab434187450faa196c3e68471087a1354282469f857a189233fc473076a1f1a197c2bd0f41038607087d0827316e402d40e38d121b22070c7b9017a03843d680e3133e1e92071c66b0f7e26743e340e18f72038c07080bd0f2600043c787a5134e27743df8a01065204e419780c30d4a19fc153869f00ca103c51a87950f2207345184a01940219543e6861f0aca28d2500c623058e1e7451a861f003e006c2a985650f9a09741a88a0103c11b0e3bc86c2946b27743df89f501be1e4400c8a270f6211f43da847108e613ac1df801306e6119c23184bf016d277623f8a270f61269e3d287b901c6038405e80010f1e277409c80c30d4a19fc34f87950f221e4c3c7832f065a01943d4840f134e1f1c4ce81cd0f7e28c64ec807893bb194400f801d14621e8414287c70dae27744ce86810f3a1efc37c866706a209743e64a33829e091c1a24a3193120af43128a2f8f8e15142394a0194021b0a4d5c9ab0f7d28b64e0898294570e6c29b4a078b7a281a514c1c50a95289e30f8a258ad61f1a511c3b50a9128861238078943f1cac2838a1d8d061d1250dc5710c3d28662b2861e942f283c37c4a15829e11c2509c2d90c4528461678622941f1dfc36b4a0d887a1f32505c4e508e128263bf8750940f16fc02d46b18e961ac24cec47f133928161da847494070e5c2314a018ef21bea4ffc581136126664cc83cc93fb0b0c335862293f70c6415b836293f30a2c29e49f78cba27d615e862293e70e7423149f1858e188a4f7c2bd054127b636d81dd0d8b1a1436249eb8722118a4f4c5c300b5279e2b689e585b218824f1c3b908ed27862af854893bf19ac30f49dd858e276e0e282a293b313b423849d78abe18924eac2cf0c41274e2b689b0935326a43d649d1856e0a824e7c27106d11b7e34486de939b0c6c02d49cb8ada1f1a4e4c6870e5d271e32f8622938b197431149c3875211ca4e0c45d137f1d543b8872c937b0a144ddc72f13731d2c36e49b78e2a26d63bf8728936726b438949b185a618924d7c9750db526b63c18780935719743ea49a98cbe1f52372c2c30c411a2e34586e4934f0a9c4d2c7950f220cfc19e80789347007c00e827f05f61f543d689a18cbe267e1618622933b1ec44cdc3b508e526664ca86c6932f157c30f49958d0e1c6a4c9c65b0c3d264616786690c41263e1da854c8e1f1ddc387498d875215324c5c31906d1262615e82a2930f15944c2c6670c3d260e1c3852c930302cc16a8645051d25fe29d8539081216ec02d497d8a7614e4204839e92ef10ac4bb497b8b4616624bcc1bf0ada15323adc7830eb525de12580788cf319e400149758d0a1d5234ec6810e52116a348c69d0cf7013433d86908ceb19d400149738006013433a877b0d1d25c61da846e8cf3019433c877d0d3925be34e806492db0334239496b838a15324b4c0b308cd) (ReplayFast.packedGroup 6 0xe2422b480f8e561ce23bdc2fb0ef5202649184d912411b8637089469003107c21483dc887710ec21a86908ffb02d418b828e8ff3091412481828feb07242a847f1885210941bc47ed807200d423947e7865a22d23f1c027004a0a423efc14d01b11f6e4a3887508fe242a3ebc38d07ad02162ab89508067021401947bd88ce04bc23147b381a60a823cbc0110f2d1eae02b811a844700e401b8550830306041114797815e1e0e148828f045a06b23bfc3a108c51df62b586248ef70aac0c882808ef3057415883528447088c0d540178f9e005a3bbc7bb0ef11dc63db87768ecf1ebc3b8474b8fae1d9a39dc7d30e951cde3d9873a8e6b1e8c39b47238f361cd2390c7c90e451c7e3cf87208e0b1eac38f46f58f7a1c1211cc7970de901e611c8a3e8067008c019404180460102021c023008500f603e802b0079003e0078078801b003403c400b801601e200bc80f002d1de63fe80168eef1fe400b47718fe2005a3b3c817002d1d2e40980168e771fd400b47378fce005a39ac7df002d1c8e40480168e431f8c00b471f8fda005a382c801002d1bd63ed801680df01bc00b406d80da005a01cc039002d00de01b801680e301c400b4035806a005a026c6f500991a9e37a86a68cfb1d9c33e40038eee000a35cc7770d711c0e3be871e8de71dec37946bb8ef61aea1b8c77906e105f63bc817c8ddf1dfc39b46e78efe1b9a366c7830e69087e381821e8d971c0c37746b38e061aca35bc74b0e751a563b8869488371c8420d46998e46106a1b8c70506e1087e366821e8d2b1b2c10f417d8d6e05f2026c69900991a4e349804c8cfb1a5402640038cfa000a22cc55908b11e3e007878e94ff00e453f44d1801e134253ec03914f927962bc89e48f2719943c942618102098212fc08104bd057e03f815e814b00740524195803e0652061c02d018506e601781b8875b00c41d6438b80420e2a220c083088110fe041843e807b006c01e4a958aee189251fc0891529262e32f898a8d0700e4341479180521e42399c56d147d0efe0148732877b00e41de43a380720efa022c029074500ce019804488a7022c229444d81161132228c08b08a1113e045844e816f009405b40b9804a02e205dc025017509d6044827484e702241394279811209e20b6c08702d905ce0438172808300cc02040438066010a0b7c08702dd25de01c897681af00d406b40d9806a036206dc03501b5073e01b81ce81bb00d406e439f80520e7a13bc08904ed06ce01381b282e3021c0b841d3806e074a0eac03703a9074601b81d0874b00a41d243a180520e821d3c029074d06c601381b0835b009c0d641af804e06ba0d5c02703552a260128a88943b0ffc50e47b980521ee254bc5790c492a56110827695270574156834c864f01641934a9187761542547c6130842186a546c3730a991d863b88760931b06d44c646d98ef21b623aec77f0eb91a6e1dd842e80cb1a6c032473f87960f341b6838a8d2f013439f86969517025c1414a898122049405d4a87880a0f5a2e3c3990a6d04e62dd81388b8b171402c85c68e171dec3854a85838a0a7a541c557148528560e582a68b93015c02a85c88687052c50a4341868601cc1a04a8181d2039c0ae88890076240253fc3bd083a10ac30a4a7d867e25da53dc4c7098a016a53cc4c10986016a53bc05700b20c8a53ac14f068929ce148828d025a02e24bec97d005214ea538c57d147529be0cd8538936f26dc1e44a21806e2882536c0250052119a535c4791481299e114832294bf052c23b469b8ef61a6a50ec37507dd1f6622b89bf0a591e5612e85fe8e571de439547538ef21d4a03dca1d00f51ab63bc86ac8e2f19a450c463d8ef21c5a268c0130772035c23b407b8786022c043804f00a601ec26584d114c2214a03dc07b10a517ae3b786fc80f7299c42b84bd107e297c421883b0fb201ec3ca849d09b218b4314863d0c3e20ac42585530bd6213c39485a30b9e211c2b58833087a17d43b5877f0e6e1d74534c9ab0b3117ae045808900d201ac50c85ea86cf02240438329147a0d9a533c63910ad297e52f885694cb157c2a54a5f90a6297c531c55f108d1dbe3b8876e94c3197428f4a5f8c72187a52ec8530b6e022c044865b0ae2186a4dcc1a70ac614ea397c72f13720a0a52dc5a30a51262e0448087059e262a52cc55d0a6d1d263a5874894af0a4c52ac1850a510f0e1e188568f031e043c1876894a702cc0814a51810e0214527c0cd059204021e1c3c300d6019c25b84bd09e5270e1e580bd1385293604b837b08cd0f0e029804f0786125c2654a4b811602143aac3b50ad60f723a8c47b0d0b0574280468181420a12269c479087a13fa1e1c4d3106e12742858853108e187c2a986230ad615942b6855f1066213c40f88430786168c525445983220a044d7898287870aa422c882f0caa09741e18191104627d441343c3870e14ac3a887550d021a14360876b0e5a07842ff83c308ad11661c382cf05b6208c40d8191014211f422c852a949718a44254a49819a0b040804a47819a0402269ca4700a6013c26984e509a1291e0358067092e13da522c25d03bd290e12e85f694830e1c22b4a3f8112021416387b48bd717ac30b4a3d8586209a51dc2d30c4128e60e58550946f072c2a64459937e1162380c65d10a51a263448700946b)) (q (ReplayFast.packedGroup 6 0x24003800500461cd43b3402388821f140048007000a0c1401187310dbe1dec38240238142008c22e4029870e27045d14023814211043e2871f060a06443e48349004e09ec06f81d705c600240028007070e1cdc2b584830ed61b04014802307be10c406087cf17561d2a060c4410f8a06443e4871f04ba155c2fe81d90b9a03024e2c56b0052008c1da83da8f3f197430f4305804e1e9c0048007000a1e7c163873a83270c140c9827e8fc7035427884708f77002400380050ee11ede164873a8f471e8c15e873a8e6b0b0c39d46f581aa0a9a013c009000e00143a58027138e1f4a1a8c37f0a59009e0048007000a1cec0048007000a009c3e080e7938a1d2a013c6230f76002400380050e96196c00b87e30e6a1e9c53687b70f5e1c7c01287230142057437a87450e9a1ab434480e7017a0a84194835104ba009a37ac7af0012001400380250e4605743a5865b002e2bb4002800700121d2c53687b7093e1bd2576c0290046002400380050a0e10c421e873707be15ac3904025804a1e9a38fc007000a002415487d30fc61cd438f87af0556009e013879e8e3f001c00280090fa61d2c003800500120aa43f187350cbe009c576871e96eb197c31040278012001400387210f4e008c013856d16e92b5e11e82768883002400280070fa6110439041d1848e0742220c029004e2b5a209c41308812eae32d8a189753097421e85fc81bb04fc06e4ba78ada18925d2c6230c3e15e416f47058e9618b438244fd814213f25d1c19115a92e862eb80648de319f4378477194da1dc25cfc51101f52e763358a10973715342ef81ce9733032c0b844fd832213f41424b9783ee07ec11d827695db0024003800505560abc5768766972b002400380050aca1c82585c2dd0c450096012802316152c2658482849727040c07f813f02e12e4635285008fb30e1c0c887d8971f1604312438987120e044b946f58c561bd25c6c14302e12e2e0c9852897130b545c3c0b3051d2e1618f832100b51cbe397845c9707069c29c4b818aae173c2938b7f95062df6504876a96f719544d1878115052de60a1816c96ef0af414f49bb850626ec22d4b75838a0b1c0fb4b73801a003c01a4b7188e610a43414b6f8c1614825b6c39d14b12d061bd8b4096d711242904b0f86e60e7a55bc08f016d1e660c28b0e803719ac35a4001803a006c0008ab716121e62052c10f021602924e5c2ad13952da6232846709762d9e1e88b6586e60e825b1c4ad08c9296e2ab8a5a96c3146c290841f089d296e0c88a5a96bf26ec22e4b5d89da13ac5724b5b810602042fe49e98b8227a25abc1270a410f0e5ab808701160f0c2904a4982d629225acc76b0be92d5e043808b0a3d098625e8464846f07840ee823704c12c0e1818b0296ab168c2934b53855623da5a8c4bd160d2d3e2b2862486db11fc1b64b4d84b217fa5a5c55f0a712d26158815d06a12d1e1ba83ff07410d36196834c968b15845154b43830a2bca5a0c09708d12cfe25b8464967b14e429e8577073d2cee15789ca87df11c4232808f07dd10ee041843a95d70ab45754b398592189259ac03b16692cde2b58a22966b2b8c1e5837d07592cce366874096630abc04e83010cf52cbe1968aa985f62aa21f7c46508c62c6405b83730936015c317842307dd2cb632f88ca965716cc29b4b298aba16dc29c4b2589462c92593c32d15270bec5494439887216942fa4b258216123a591c03b07912c860a4809487f314141fc8500963f07342a84b1d817a03a258dc1c7053d2c660928091016d2c5e37386f886db00ec1e5836d07992c562b08a229627127c49d409d860602721a6c15d06992c46411800b001e003439a4b0f8aa614e2219c4330a092c3604b84649617033407f4b098dba1ac40744b078736118a582c39508c52c0e0518286960322ac2e788ac95ff027c0764afd8ace288a57dc9450b9e250a254c4a913b913f636e86b113921b6c34380a108f600ec1c38a410e3613f41e64af993c20ee44be4aeb85f62baa57bc0cd13352bd60e583bb15c901f603e808103c12bce1bd853c94a3209c40d8a5110712bc64a785cf12992bbe47985cf11e92bb635a879a86030c040c6828095d702845498ae9942e0a0a573c62b12cd2b96007800b006d0fde2cc83f70b352b8e01d83cc95c3157429c4adf8bb61522254c4ab095219ea56eca6912692b6e06682c105412b6605089bd13b92b5e2af853a958f12a45634ad58ab2260a569c8ef0abe23c2568c43d08fe13fa4eec47b13b90db61b683ac959f10f42e785f4908b21144038690949b2824507852d149a0a12566c0cd08e12b2e17d828295931284563c43709fd2b164b8899b144610b40a684f2958714ec29b822f03552b063d0844c957f03341504abd83c2077c0bb81b8957709743bc4aa5957610f455288c69577239416188b69573257421e8906956f007400f8284956b258c2e7895e95671ba439c89ab05d92ac61bd81850a752abe24f845a955b1a243c64aab8aee187a554c25d05560d2a553c42b07792a9616188f4954710742264aa184a617f254fc33306621a4234ac18f05fa095c0ff8694953b18a44554a9b821e25ca54cc629118929a62b5861e947f0b24311483b9076003c005800d0de9205e366875b14d11a562d586948d6b0b6c311415f82be19f435a48138952) (q (ReplayFast.packedGroup 6 0x113a185c04f061529e6118822f052920e602782a30a9a20e42a54a73811e035a52ec249039d292e02784bb097e016a510c01113120af40478782941b013c1cd8b070a6e14ec3de840b045e016a004c2d90cd200224f6c42306ee0fb24f4c56d0a95263e2b7898e9373034c15349b783361fe2422c145108926ce093816c9317049c28c46b9876211ba0cac6b9032925fe2bf861a90af03440364853807626da427c1cd0a95212e21483c2908f23640c8887c908b024c08d4735809e002c39a4843819611c241fc47b02ba2e444ee483b83820a7a0b9c17102e6049c01f80fe8e97013c006800f00161d2a41cc14b12ed20de1248238905f03542384239809e08e2013c2af004d207e2d1882e8bcf157c40f45e58b562e2a266c5e500ee179a264c4c900ae1332419c47d166913f62aa897e804f156427e401f803e009a417c65517010d3632b834c903f2c5457c47c78f8e211240dc5b916d91ca632b8b268e3f11e456346a38d46088e027800b001e003411146bd829a0a9a2dac893038a25621e1c04f144108e6006871e809f013c41988531072292c42340898c6e265a03dc6b30e6101ae1648a9480d30b5454a406780220684254404f809e215a028ca8d073d013e028804f14ba210a028c853108e013c421898b0b6a0e54028808907820f0c034806700d601ec2af85390d7a19c4314862b0bd213cc4f0854b077a05fc37882388d7b1af4028807b0c8e215a35ec08907861af431d86708d7b013c4cb88428b6b0f0c41f8089105e213c32c843d131620dc23c837b10ae0f0c41f806900ce01ac315883b09b2127c27f83678e8a1cac22b405382aa2832028c85300a2014c2da85cb0c6e013c421898b0a62187a044c98b009e210c028805310a602244f685b50a62172c045c65f0c3d0226429804f1086022c04483670ae219a430d43679316214c1bd804f10860f0c41f806900ce01ac4278729087a1af442585cf10ae197c1b3862b13ca1ad441d881f103613642ad847f0c9e26cc571498b90a6211c027884313d214dc4f685b50a7601a4035898b137217a42a581e50c4926e602788430a6e27b42da853b00d201ac561817f0bd2152a4c5c05100a6013c42189e90a6e27b42da85cb109e168429d8185078620fc4dc898b103e20bc2ad825d145e1db43618a6d134e206a536c03b056207822dac04f108616d442b4a63819a0aec1514a51802202da4f6c04f108616dc42b49e9809e210c5318852905700ec4f686808eff156c56746f188ca023c23843098de20c22073c1bd053d021e00880ba809f214c4f48087106e01ec073882f0a46013c029877f08ca20ac51ec6b5142202da3bfc0130efd281e00980b693d3211c073882f14d220ae32f8856810f215c42380e7105e197c4f3881f00d601a4033898b162202240438a3d06d22dd417c856b106611641578a50904f156401d82b102ba097421e85050e8a1d1c361863d0ede07845718525145d1af6314885683731af40dc4823947e18a43384733843208741a9443389ba10ca073c853104e039c4238733103e155c4278bab10ad039e1a4806900ce214c42380e7140e0d12073c3c3107e209c5288839149620cc23f8733103e00ec158815d0cae148c0288a6d017a03ac35686fb140e20ac4f48b27069a0a6c0e5882305f2039a536c03b078620fc034806700d627bc1538b11036a064427e81dd106e29343604a078c5a215a4f4c3c3107e195c1a4806900ce20ac1a28b2716ee208a4e6c17f035916be2d7868e87870f0c42b473b84aa1cea4e2c2bf150926762ad870180760ac44ce42b386f60aca1e1c701078525ae2b1896a938309741a949a58522023c254443f8e4a10fa3d6c5550f5925fe21e83870bea2df42934973816611923f6c2710c251f4e2ac8191134a1dea3e7c2c70c411f262d1859683a30a8c0e882a08f8b04bc3c887c1802602e23dbcb1705d90c36148828d025a1eda185c30b061a016a3ddc291051a14e429d812d08121ede118805a8f5f092c1a380750bd11eb62d189cc8f4f102c098805a8a6b191c234853505251e8e22585168de7070c2a54335866a1bcc347479b92e2266c0a680d68ee3008400f852a83b717340ed415b82b612ac2804767825a02da39dc25b0d2100160028b848e6f00145ae4735800a2dca391c00513d11c860028af48e3f0014572406f800a01ba036c00500d900d6002803480e300140384037800a00da382c0050fd900e6002803884470014111468d800a29ea09cc0050271189e0028a78895300145394483800a281a220c0050f59104e002897e80b7001402d403d814205740c980ed09521a3401e433788120e820c5c22904ed00a618c835700510626095816e81cf06b41464029824e0a3a013c18f031225ca012c2bf066e2a12011c18b0509005e15f82a4800f028401440058f4e008c32880070fa6267c00287ae801315f43134007804619443e98b950c3d00160048007000a005c32a80238012001c002873b0f76008c01280270f8100963d38009000e001423d879b0eee0b240124027804e0024003800501cd009e3dd80230f4e0024003800505921c8c23e87370eee271439040238f4e00240038005004e008c3db879a80471e9c0138009000e001401187a2860b00ec57184130791008e0028009000e008c3b840c18ad228a2011c0270f4e) (ReplayFast.packedGroup 6 0x259c2328bf306f6230c6028c010aa615b4605874b8a4e23021bac3750fea1d2c4974499908e22621bac7f50932259c161809108ca28741ba8b4700e2160404781d089331fd44b3856b168e02421acc7f509320d641a387b909ca22ea24cc5830fea0d641a38077049608f424c86170cd2259a5f9c3d1071a11cc047806e86b30d642c1474b867213bc3a5435986b2259a1dbc47108de1cd406983b70071160e1d287f502360d141a080770496091c3dc8bf30b0613946088551124d30461e887aa8b0701dc33884f51822304c2c189f10b0d304e1e8838d08e6034c0374c1186f6259c2b68c0697e71fd41a287b9047a092c03b8bf309ca24ba5f9c4990c2e19bc5f6c56512b51fd603a8bf28f730e9403b8073143a024624d809108c91eae1b983bc89330f54200844c874b18cc1d2442f835e08ca1d2c62b0fea303c60687b917da051c24c8c11074a10bc573857b0ad613321d2c00f00161eac1d24bed8fea1ee408d849b029e0d1c1a289670586304c2b5858103a22fb439a4c138fea1ee424d814f008a2fae5f5800e86b319a44cf43578cc6185a092c35906ad024604881248feb091c1258c0d0aa22b9c60987f50672230a1abc3570a4130164b286531291300e3c3875318091fd61a08c0d048e092c2a8862b182a300c3fa4c05980a254a3fac07300ee1fd423984f4982b11bc4974c1395ce18ac60682470496154411e807300ee303c3dc811b0af615f430b83a7182219a4333861d00b20c9424d8341054606b427a828d019a245c446894b120a22a44a0802710dd304602283a700261eaa607c3d508020e9a192c05700b20c92606c3d106e6011208dc63302350fae4b2865511f1046e1f58bf3001a090c1e1811b0a66060a5f9c14f028e2fcc24d411b8c5e046a563c25d11dd1fd619c82990ce2188a08dc11b0b0b18ac4ad411b8496046c1e887f482370fac50e8247049601cc2c2801500220dec2a983a100ae0164563811b030a126c31587f5077a1394236846515ce15942b681b313120a243118651181a30066008952981b302c29588c0981728243b588b7118a22fc463877f10f5161631985849813082c0c14c0792a6258444a8965103e23e2602c527180325842d189648b0b0fac2c28533158e2fce3178a1c8b0b0fac5f983d507a200541d287b917de015c56380590022046c24d800d04961fd4461824b0fea18ac11e8339180218ac0cc85850af627d460186708b0b161430b866f180713944934c01836616044b34bf3802a01141cf853307fe2b1e5638bef829e051c24d4ac7801a0f0c121818287d718cc1f58bef07a201d403b834700ea00442328125158e2fc4277892697e311bc4934ac794722b1c213849a824b049408d4bef80ea18cc03b8347068a0fac5f78533073a2fec3158beb125e01d403b8347159a0fbe1f7846e97df01d4319801500220e8402b83ff17dd0fae00a8bf10a662fcc1f58b3d967a2b9a05dc0ff0202049c05d4bff9282236c47888a9152621ba5fbc8df11ea22b44a28aeb10e52fce5f8863300ee01d41a38bf315ce15c45fb84ef17fb18ac4974bfb862a2fe615b828c97ef01d400a80110c5e126c266811b00ae0e7c1e883d5085d2fd61e8846e97e714cc03b80150c5e15840e5839f030601641074bf18c6601d400a8011074a1ee402b8bef82362fb6315849b17d713bc49742cd859a2e1a5f4c923121e11ec4334be788020e7a5f2c191055607722b9c57314552dae3368b6a97c71004203852097c3034423b42b38ede1a1c2fa82b307892f7e0d1829497bb158c2a54a9b82162a6a5c2c3b517092f6e0c88528941b15845064b7f94b6168c5bf4bd9801607344dc4bd7893e27725eac0cd05820a925e9c4670f7a02da5e8c50b08c52f3e5258465171602da5e6c46d054d2f2e1dc803897930b145e3c03301f52f162a885dd0bbe00325e1c0d506760a9a5d9c3bb06760ce45d9470f8e1e1a4a5e0c3b90aa12efe29084eb089d2ef615f89da9773071415f856917712eee0698470963b2c741534bb9907227123ebc971083e1f5a5dbc23d0c2d2bfe216814f049600320abc15715fd2ed619d83c3056e0ce439a82a2976700345d54bb18bc6178439a4baf827218525d6c2b915092eae1dc83bb001600e25d1c12902d91dde007800b001a1dda5d0c2b913b52e560e6872108ed09de0fc81f7044e09da5c8c2b9107527ce4f9805a9717015c093844f0a3112a625480b900aa06b213ac22704e92e162b7854e9703292c2324b79936a2aba5b9c3b108e90c5e2ec8ba0862b0c5c18a805a96db02c402d4b5d8696285c1404b358b022c9e1638624962714845bc85169623073414f4af98cb209745a44af583320a32553c54b154e1532106c20d00190c4e0e581bd0b110c46189831100b529f61f186908f4f2c4c4a3404f809e1e9a3ddc04f0f75001602780048e6f013c39b4723809e1c8a390c04f0e410036027800c8017013c005400f809e003a346c04f0d1904e60278138948f013c53e4627809e189a3c7c04f0f1d120e02784828883013c2204413809e104a020c04f0081010e027804292ef013c4bb405b809e016a264c2c5148d12e628584c8896b013c25c84b500b52bb60948b8695cb0b1455f4acf845e0a4a563c429085a28e2546c04f0d1a172a186c04f034e2e0c29d8409061929ee28d851f0806)))) (q (q (ReplayFast.packedGroup 6 0x116a641c33f019e27ba640c0550352104a63fc57918bd31f621e873b0bf931ee0ac850082ab0554282403d8e561ab436c803c84ab09542fb41d583f607dc11d81d498f306d45bb4c778b02187a63ac8ef139621b2639ca170ef51f3e2c087ce98e318ac4714c6f85f6272c3bd8858880b101422844ab814612ac22d482788fe209a625c01118952cbe32a8b2e807b0ab401e482b855e20aa413c659104d2e2e0978b8a8eff194c3bf400788fa001a3ebc3b10fad2f265e480fc86af16fc1ab4a8d88162a32390c1cd0e4112be33184ae8f8b12dc2314353856e1b5a118c4610f89013e118804e80ff01fc040835298db097c1a74bf797ee237a626c32d189931ae47688f309fa23925fbc8f5065a2fda634c94f115a21cc4848027112113f62d184fc951f186c547844c989b3134450494d929a241c22c888e98cf2fac6214c65834e30a2631c1a10f753186203853698bf069c16987ba98bb089c30d4c5b857a188262cc13f02d9315e116805a98ab0b7431244038816100c30d4c4d91a6243c49188e9189a219a629c19116b931464a0865911e1313e46c887d113223345bf88dc97ef2fdc48d4c4d8cb22baa625c0d303a13126454894110de23c46168aea988f18bc51e4c4391c6247c4a4887711f222c460d8aea987f308c3c14a1f830a287a06ec0b305aa0372516c387051e0a3404b8185145930ee00980d6982b250c0ae8870981f068c6144bf591ea0bec45641018282052c0804ae782d2147253cc9531306247a063c0c70069211e116822903e11f7e53c84b48967049c094828e895f16fc18d8646888f004405c440d888e1032256c6610c8d04ee5da82a0818b031401a4137827604dc07543a7867e0cf40064347895e12ca08dc4ad08c5024608d8407068e0244573855f0fbe2d9c4234091868e024408d8407187e0e9c5fa8926980f244c21e88fa8123046c25b8347080e02445b38c1481230e540484bed807200d423a47df8abe15ac1d3438d9106246448a88e716fe227a1afc3650c3a0d7a1a3c4970237024431583470c662fb4048862f15ce046c1c687df07aa310c51ecc0518551f7e1c68c4b06f613943ef8a3d0b02311c6034a3d981e0e9c61d858700ae31223efc4e518790e3662584d506e60dec1ca838d0fbe28f4601c56d12b528f660285530b0e232c0e68b110aa20b0c2e68c031836193a3efcc4b00ee0e341c8844f072a01cc00984e508ca28f430e866b0fbe30ee2b689268fbf161c2728c3b01621f7c15088ba947b28f42904c4b925e13bc278800e988b10b42f44c2b980225944b0890d123e254c615894897db18ac5f68ae6947b004c2328623024e28f407b816c98830ae41474c3392c6195447b465791ee195c4a34c2b8b9e13f260cc89f0322220a60bc41f085a185a048c63301213026214842d0aa11ebe10381828e97157c2b5804489cf306444a43c78b9e2592111cc09001902463158c3f15ce046c622809112b615ac2b28b470742015c203822308ca0f1c46582c305420a7c0e58c22878f119433888cb147e02dc58c892f093613c42778bd8844715ac5a383a100ae101c2b2856d06f6154c2328973015e18bc60084e70f5e13c42778705044607245bb80d708e60ea442e874b0eae21ec45b88c7117e265421e803b078d139e23280af12e6139c4f788ca89d3173c46e44e798560362048cae7188a30fc08d8c17186615ac2b28b470742015c200862f0122310427384e90446312661d8c4793fa232a61dc8bb18762c42619cc45187e305c6198b47074210046208926988b30fc5738045188715ac4ad4c339866249a61fc62b187d31062728090987f0f545734c3d8abe249a61dc61d05922c4a3d7c7af08e130e64a5888d11e21dec4544c37853e03c41534c3588520e8a619c4e517e930c64d9851a8127024c01a4c2f932a1dca616c8db065a23c2615c14d028a126a614c2b90519309e2fe82190be9309643288831576239a4e0c8f113822232563cac71115308e0478034837706ec0c14c21832e060a60fc11900d930760d1828c8f2f11cc0478704827b251c43a847b12390376081879701ba03fa048c49b0a3204f40484c1b91c60cb447c4c19832222c260bc4ad077d304e4ab85cf12a9304626988e497e30b3c147453382961cd208dc11b092e14ca59ecb3d128a19544764b3d8ca6195c47a47f592c6194c4a344b38966016a299c7f50a660dcc573855f17e12c5e1e18550826304bc09882928a671fd408d8533096e0f5458b45338fea14cc08d84071679303648d89130cb2239a605c2bb05211fd631787f4828f052c0a3809500d91fd608d84970fe92ede1258bb697e715944934beb9292195c47c4b17896e259a3fac11b080e2d9c3fa884788de12dc49747f58c561fd2422c65f0d690d5e13783568feb046c20383a7077e0dec422814f0fea2faa422cc0d18291fd64b3857b0b02254c4b08965112a207c47c83391195046e317811a8f73157c46142238bd2088a3d7c8450935160e18a8292823718ac08d44f585de238208dc11b12ce0f562af895a874b02ac04a4375934a0a8a1acc2fb05dd0d1e1b98c14823718cc315811a824b238447b894710ea0bbc58b834c82370e943fa811b0b060d641ba83470f5e01dc12387b909ea139460889670cd6154431182d9024a0f542c344f58fea0dd41a3807709ea) (ReplayFast.packedGroup 6 0x22ec2f380b508c903462b2869f01a2036c1dc88ba81b7159467686f101b503462b280d10c3d0456122861881b72e6c67640d181a2159401b80db022a0e9406788ba822b036c03980750cb603442b2803718fe320409c805b0a6e0e641ff83bd15be15340e78c83023218d206dc0d10aca00dc63f8c811322044c08a80db0272016c29b83990f5629fc03b8272822b152c65285df0015044e67685dd19bd036e2b280370156015c32d80d118fe151c4eb82bd05aa073c06d807704820254089811507da18d42d9859e81a3159401b84810a7e0344213800b106e0ed412286670b6e1c8446546678c2a184c3338ac081a315942408c7f1902264403980d104e61c1c4ec83a5162a2b045d7453f8aca00dc2a5854d0bbe2eac06889d9074a04e429f43a582220e9229fc5650a7e2d3a3cdc07b01d91c1e0688547039e2f840a789ee8233033c08c89ef012a2fbc055840700b51bc65388601170514fe570848103420a2401b8419084e002c1da85df048a336220cc0d1164211c20f4c7070e1201940268419184d02de45f84d9117900e663b86390a7e00e462a8c770c4a0b1c32e8a9303d226c432f879b08c6119459f83730742015c05b86f109aa18b43148b8d0f1a1a243724b8d918a231c45a88b30b9e268a59fc47308de053459f464380ae016405b8011036114fe01c8c770a7e0e741ca864308ca2e340d2819b00b602b43824b8d8c6e14e2321c68d0c8632225c2cb8514e514fe01c8c7708c61a34321853e952700e431287c5858e230a372c8bf112e217445a8729116500e663b865d0cbe160430e856d0072230c0668acd12da2dc421487bd0f8a2e342798a4f068607ac152403998ee00e431c8462807315b463b861d0b0215e45b88c35152600e43468645183900e663b865f0b0218742b68b7101a6035401c846f0cba119405a86e5000a343660e805a8dcb10241c880910c5a1b9427980e700ee29d201cc3730d0600e403b80e70c5a0d12549c5810ada2dc42bc8c3501a62a4c2378b6700ae1314685c0b708c92a4e2b68c770cba197c328879b09aa18b43148c1311e221bc61689411152236c3278aad152531de63b861f0c462c2c2bc856d05a60b1c2d78c3516e32dc42384c35967e2e1603a814d0d0611ba59fca7301ae119400984c507411e6e2be89928b5f119c5e9808f002611c461a847283d31e6c4cd8971011e034459f84f3100210b40f48b848b5b16b42d74d09814211f422e4aa782fe2a9a683c1c5131d15ce2db857298f7128c63d47a78f4e2472682c93d1292127c48f4d0387a600ca680c675060e1a3a67fcb890166191467ec00508d70e5c2354cfb8ada331250fca1f08b92d2631489668b8f28a44b5833b12ed0f661d7838f07b10cae02d87230b8d0946128832b169133e62b0853699ef0b3c3fe4aed816a0b54576810297db11c40658bec99eb08bc02d47a38cc21e8a679c1a90a7133c62b18b82947715b451d4cef839628dc30e829e8b7716ec30a4ced8aba1522675c8f1120a2ea44464bed80162fb212dc25b0b4e17da3dbc2fb065608043db8aa8954317445504bdd838a2f7212cc5a704b217da674c15d10c5339e0df8ca48d230e0c3484ce592c60216042889299c72474670c90b070e254221cc43918f90bf617e867a99bf157c21346f38ada1bca66ec2c90ef928be5be8a2e980f296c477442f8ade10ba567cc071235013e0278ace99b7068429e4cd99582185266bc19f0a71335648589630aaa25424d7c77b135e296a217c1c30a9d084e109842e99a7259447c889512a6238c458825d19a30644667c2fb16b9321e1558858825705c4093812b08c908e611c8837190d1f7e4b980b305aa1f7c16a896901221892666cc3911b52d66504843d16b1332e2e2809099930e5456146f38bc61bca663c97d158606ac02c839e998b07141638cc390722a12211c8cf11be156c43e437788460ddc21349e98ada071416389e90a9a25dc54244a989521e0a660c95d11e532fe473888311f624544138864997b0b543be4cbb896605c23cec79d001932e6214842d0a91091611f823b0a95090612082450a9532de4a788731122001c48449199232246a65ac3bb08dd32ce48485cf120d32c61e78518864f015c1934caf884e0f0c4bb854a995b092c2f44037806e00e42a64cab8cbe279a5f6c00f001a2fb2654c54d0a9209242f44ca78ada070c2a64c6998d2251248cc5cf123131ae63588e6884f153441b85488847109c2118548994b152c215854c982b30544a94ca38452186a650c12706d114ee29d822f0a6d28f616e8a96909318ac51e480b81420a1a3e5c7cb101621243484c9f8f86201442086908b97102c2e54c85819a0b246428abe94f329e44864c9d8c36184411f82728e6b035439a4c9b993623ec23d8862993711e423f88649933057443b4c9787ba0f6c2008450992b18ac465491391ae244c476886b114a0bec4e54ab9957223ca648cc911311324e4678ba910f932461e189ee847308e413b4c8f92ae22342ad8904807b11ec01e4c1592c222c447c896516fe225255cc943182a2ae4282495d928625744838871104e223a41dc33d107532364ab888d1507168c5414c6b91ea31ac4774c8b918223142d188c68a7f069429f4c89834a14e2643c23f03f132161e182a28dcb00d401b82a28cd319a437249bf937e)) (q (ReplayFast.packedGroup 6 0x105e2d185570caa290c3b687530a5206143b5875d0f92207c1fa8769135a193c20b897b0ee21b9c5bf84e309b2122c573820105de0be459b8b3f146a20843f28b20967f21444088b20966f20943f48b2185fa25ba573c5a30aae1954521876d0ea614a40c2881f0eea1a2412e852315b22b9c31688e1116627dc46b4ae783ae259c465895b057a0a3434f82f90ad60d2c1a7803302320ac40a8891f14a621da56ccb7f11322dfc31688b091df11cc2c589530cba253c4ec88ef04c212f44d989fb88c62f8c5b348ef90da23bc15888c113ea18b445388d9165e1bec36c866684ff13ac65a4193854227ec09f83548047008c0c98d0104fd12b625e84ac899f133c2a447638d6e1d8a560c319152719943234a918ac232a2543c5770f3d29c62bb8c5e84570b4c0d38cf103f608ac0d38b968a0f141c2374a5f8aee1d541da8b150842325a52ecce911c9183618c84830c1a32841474a1b8cb6286a0bdc17b153528ee3308627193a191c2248004815702ac0364a338b8633ca1e7c3cf17cd27ce2ad8ba893cb0b544eb49d58cbe265a228c65f13c90ebe1ec83af08a210844f049bf8aee0caa4dbc6b70dd926c60e285691985264623f8ae283d70b2455f8a63146607aa4c6c65d147d25de0a0813f054d240e2f08a9090e30eec65c846e906f01d403b8344887709742ad87950b4210ea419cba70cba256a300c957120a18044a54813907e219a400c9dd136a1d0c41f8c10882b196421e8414896717142328b05015b02b40364355896605ba13bc66d15cd08e61aa8ba2832f09dc0398238801f065c0078c20841b002c0e4820d0bc609323fcc1c90ff2152a3f3c3b9061711bc27587b0840f0164103830b05ed1ec6239810908dd171652589f28b0713b4238813f0a310f5e29c853703520e7402d43bf816a12fc23242e18ff231142f4842b08dd041e2e78870811f04f43d5892d0f6211cc23784d5029a073c275808f0016035c3e18d07163e159c2e685e3195a2c4415b896312a2224c47b895f0b462dec470862d12cd023e3d581070ade01043d8892d08de11cc0a680130b06023c0698011039e21d448e847b128e0efc4b383d7187e0c6417043d78c8e30fc33282e0877f0efc28483d6820f1ec4496810708dd160e2b387c2811f24b43d884730f5611bc0a6808f039f15843e1408f811e24b43d8847308de05343d581cf0ade1f0a0e7c0d300220b840e7408f802224b43d8847308de05343d585c500821f0c2b087df011e1024543408f811e160a3efc22f03591f0e65c84268b8b004416580710f8617142b1830c8f8724b43d8847308de05345d885490aa215bc0e187370fb51ec649683b50f5721d448e847d12151cd62b68c5480e318dc03846d7979615443b383c280e30b2c03883190e6a07145d08bad06a630a4077883903da0da2038c2cb00e21b5c0478bbd0e6902e62a58ca50bd101c618c82cb051e18dc18c80710172049c31487ab065e158c2e447ab86320b2c314828f061a02e42e484b3065d1cd639a88c88eef22f424f88be8ecf053c52f47358ada197c4ea406f8ad209c40f9406d80da01ba038c07108171024205846280e30b2c3fe83151a1901be038806f00151c462ef85dd00151c3639b84768e0f254c2ab88948e0b0aec55f470399720422378c3a30d06004c5e9457596ae2c4a0b6c4b302d913262db857482e702cc130403f807e2b3406684c9028605ca353cbdd006e07144b5897702960a8a33bc55b0d8a1a1c522898d0791199e13d82fb0502199c6378c188ccf31d448a464d8d4a116a30cc2bd051d180623a84d28bdf0ed42b589710a0f200464b4495893e2b4423ac6a514d510ee5368b4315c510560ae847f0a0d07ae4d385e714c603340f58d0308e9088648185a3120d003e11081f4801b127c56c400b8eee003c005800d0e090fa6231849506f10e0e31186250afa19c20ecc40708c9056624180b504c10426236814d084d041e65c8427029a11ca072c4d9107d030e01d843d093e2b44246848f0e8a1d1c1f183e50d5a18f43b788330e1a1c4435381d90cf60564084809f020e030c07241d98b4e2d3200fc49f139e29a464d8a3b0bda1c6400f87c31082240c436888b087a194c26c803b15a21d143a187470e5618f4377876f15c60f2c246838306fa10541d6870d0e060fa43bf85a70cf6027c22d401f893e273c5348c9b0c0217b45348719093e273c64d88630f621fcc440865309b2007c28084ff18f6054c0ae88e5059e22dc0ec8329176610ec3c3872b08b6025c30c443b8ca6193c2e685d50bde28e421d8783031e025c4df852883b30b3c5bb89d10133072c0e7401f8fe620c424f87450e9a1cac361868908ae116c4098381012e027c04c801f03b2239445b861986a624320ecc25d05622be40ec88b7065231e2300c38708ae26d43a183a58ca61364269410385aa2bb405983a501fe040c32f8b988bcf0b545278abf028232ea2a3c43d0aae209c571871d0c7a1a243b68af90c9a2ea229fc3b50eaa2cdc2108ca8899f29742a6403792d60ee40e28563194a2f744dc8037142a26dc39a43ed897a09843b38646877b0b1c54b43a595da1f7c4b48973080e133a17ec2ff05f90e6626c893c839f1e0c04784a882631f9c4594119921a0e1c4a940db870e19da068ca1901a20684570856518c60af420981310c02) (q (ReplayFast.packedGroup 6 0x21cc23e81e10abe103e2a687c3075b0a745ca41e192c6255c4638cfb057a05b448d89e91212253c38c8a2d063225920bdc87313d224244ab88c712c633ec448803b057a01140b6891b08fa23d415883ad128a07840ae807700e607341258c9106ea02f40c280eb0d562994504817a875b231c4b1869113e907864ab88c71256258c67d889110e623d415889e9121200ec022816d123611f44a2815d12f20d1406a898903961d9c1dc8545028e316c04b867101da18ac3558b79127105ee4f48909129e1c644c14045808a05b4463892b12ae258c0bd81b308de11cc2af870282f7274c34f89f5057a157c3d98cef09510116463895712c6011434f854516ed0116439804512ae258c0d9855f02f506ce4b189e9115a05b448d88c712ae33ec65b417b92ae258c4cb85370c6e2592022c95712560ee40b689e912c60dec022874b12fa06140b6891b13d2242423e88c712ae258c4eb869f055222b40508b5f0d0105b6463892b12ae258c20c855f02f60784566846f0a8a05b45bb8bd316ce015c2038d0a82db24ac4ab896303c211bc1dd88c708e20354005841902f62f2c2a28acd05322ecc1218623030605b42318bd30c720674525867082db10644ab8963125607842378545118e05ec5e583bb08e203540058243030606145d988f5074e0a642b68891159a21cc1d680bd077215042af894f0aa627a4484837b16ce2d1c19b81b30a5a101c200859f012205b43ab84650c6a29843588097128a11fc54043ad85520ac414f8bb311e907864ab841902f6258c2af894f0ada22442a9892b118e27a4484884d0f9a13540f0807500ee103c2168c09077613ac21284ef147206d4239896d128a24e403680bd053a0a6c439847f06d60de41c8862300760dec3288497115a1e0c1aa8097016a016c10a83ad01d20ac447a831517f609d41af43ad88fe1abc35686870e8a0f2463d8ac90e1e0eb224bc191055e293436081dc83c310640bd896312ae157c2b6892b118e27a40f086d708e603544b1892b12ae10642af894f0ada224446389e902f6078400581cd16ee22b40c886d712da21cc157855317a60dec29687590dbe0a1404b8465092e13cc13089648daf2f2c2368a1483c3053c1e1800b0496090c2a886d7077211b46488183190a06cc5e9417b92c6255c2af894f0ada22442a9892b118e27a4484884d101a1f34069847108e610a42a28a2113720a8c45683291766053c15482c90322293447a800b10e61b0437c833d007607845f288df04ae1ca45fa877b128a1b6c36a84e512ea1a2c49c852d06a20d64176838502f51066495895712c6231c57f80d308e611c42148625058e22444f48909059221cc01d82c311ea0aa434f88ad0c3e2e4c5ec84ed08322514338809708fe05743168b3f01d92e4e0a78cae95ff24ac463895710e21ec45e581cb0a962e4c2388aff14292e4e4ab88c71256258c43887b11796072c2a583b90c4a0b2434f8bd3058e22444f4890910e600ec16188f5055222b430f80bd01aa11b45d882e10366067c5e789450ce211fc0ae862d01d62cfe46f86ad0df61ca20d9c3a100b206ca4f4c96312ae24ac4c7c56b03c925e63168964909300e424545e981662e4a245c61f0c4a0b64338423f90ba225c15688b48013002416e8ba70b0907962458a228013079400486330b0a2e640f2856d0c56261463341f98ca229a20f2cbfd047e07e40f2862b173217a42728bbb119517a63158633188508fe16c823f0cd607e45c78b96847f279c2c241f98b0a18ac32889e707d507962c281f903ca22ec2c2856d13d228a403a80730bd1079600a856d17962cfc653854d038a07920fcc5850ada01b467381bf12f2152c2f4823f195a01cc0fc8849076a2e6a0fcc58500da06fc2b68ba3131e282c02180d7058e07e25d1c58500da2e6e06c8a1511752e664e98584972f18ac6154b83967a2fda0c4c36906c205040c44b6f8abe28ca3f2c7e511812cfe1dc8548851704b4116828b064528be2ad825d0b4628bc52d46918cba2592274c4e9189d094e129869115c52cde5be852889a3127c2684ae791a2217c467887d000e236250dc877123e286c48648ab9156226c45688a3082e229a34ec157094e1a743554a9794fa2184643885a94fb29f415782ad10fd29f644d82b110f1286e4588895000e254a4f0c8e711da2774430465b977e146a268c4d91001065e1de8197118511460df898e832f18b40cb41e5988a17a403a84d0832f11440cb89e1194e18a432d419787da00e42bc879f18aa0ed41dc897d030a069c0f283bb14ca010c0cb82a9058e22e450d885d0d02225a50dca0f0df21b920f2c3b5007215e41dc897d03ca2a5a4c9c8d511a2217c5eb88988cb70fb4622846e8afb0f9453e43ed8cb62b9c4cf8ae70cb627d432d8ae7167e28fc59b89930af615942be8a1b0c5a245c43788f111b630e44548a0f0b5e1be45b8872901a603541f6894096af217c23f88d6969b21641c38d08901f203c2464b37932615ec59b856512092cde59b865b13ea2b9a59fcbf313252cde4c985651436252c32d8ae7147e264c2b2857d11522234003886e96430b3c18c828c87db12f413083ed13662dba573c9930aca230a3f2c89710f622e442e8007116d1dc63bd8a170e51033e475832d11a9025604a806c806b033c01a448b8ad60ed44b8842d0f61) (ReplayFast.packedGroup 6 0x36401c88d281b3036424c887d11b2036444c822f0eb2238c1f688df14b6253a117c8e301c61b1442f8209119a236c1f688df133a233c2b5879f0611082606c889911b6238c1f6865f0c52237c53489e711ba233c43e820911b2168c52d8a090ed622cc4fe877f11ad082646d89d511c507662af839b07b60f7c1d9840482e31cd465e80dc81b322cc4fa80d9146a18ec47140d991b60af410489f50ca21df45a789d3084621f434f80c906f6237c0a980d9045e024446a854d03b10366104817113ea194446d82bd0efa2d3c4e9842310fa275c34f8461016a03241bd88df02a6016c0d684090722036404888d503b2197419a863483b3217c46788d7083210f426c8ae30cfe2b420b8c8db04120af4148828f045a1df44e989d7035a00540ec83a081930af43be8735147e02cc2078b89006603fc1168aed14a6032402d835d02e2197419240d9857a072c06c420993ea118c31c88e2833b046c5258635033a08240c140d9853e26240a580d882a7054c459891b04f90cd634f855f0ad6118c5a38465057a27f403683a1066e072c200829f1312160c1a282431762167a13ec27d11c50b6639082a684fb236c0a988b319f627f4466898711be19744cb8629084213a212ccb9d08c60efc589815588021f320a9c3d911ae05540a984a1144105562518a2082a7236c0aa88cd11c6197c5348155119a17fc46888e30cbe1ad442f88d70c56127431488dd04fa21f42f688cf0846106421e815315c60dec23141538b9e235426c86530f5220a438986870c7a26b43a3876d0c9e141412c8aa102a60cd213ec155119a236c16c856d16ea238a0aac155119e09f4184887d166a22ca184c5ed11b6075c02085ef11a509f646d877d059222ca0f4c17f035505561e088d70bda236c0aa873508460f143a585cf11ba0d2441188b282ab0f142ff88d109ba235c1e085ed11b6217c20c869d087a0f0432985ed0f5220a43f5887d08461d2c3ca803b0baa09f43a6871d02aa0f2c2d681e90e7d09f6158803b04ba057435980e30d1203b44ce87790e6609f418443c58bfe234446b843d0782194c2f6849d11b61db43b9863d0e92174c362885f02ba141426a84d911aa234c23183ef08de0dec4e983a908460f12362c87311b5174e1e088db10e6106226ec3c10bda235c46d85d30d8a1374211874b11b21dcc3a488b313fe106416489d693ff22cc32988db0866234c0ae816d10bd137643e84dd11b6209c42f887391661cee0b688d28d8b17b446d869d8ada212446945ff8d8a127c510415589be05522d6c555087a1cec34e85ff0baa01942d646c591b6235c362856b10e51b164ff88d7173a236c46b86c511b227a62af88728d8b27fc46b88cf070e238c46d89d310fa23344c389e911bd19de158803b0d8a19dc558899c94431d9c471407b88ba01ec07449ff91b626e42b588cf0abe23641c3856511be15b444c89ff11c611544228ae693ff21f44f9c8cd11c627a640f894e9373238c3cf88d693070544527497981a62dc24b4c3df07b61074202c4051455258e469803911c5253e31488dc923727dc47148738f3e238a1ecc3d911c51d9e31588d4883f113c03a841f18611d560e282a68b3b27fc020850f94d21d542b583b50a0e143c237454d8cba238a25ac5630b8e271201fc2c5007d10ae1f688e28843238c470865507b30fb446f439581621c8c29b839d072a21cc02d41498a720f5c0d480b508ca131c25a8634810b258c0a48cd512b202144968d07119105262a989630856224c2ad89591216052448d4275876a0c2a0a4c92d11920ed45118af70a9a28dc124804102923114654847708420f640694149876a15345118249146e09d42ce80d50ece14e429b847705420a241c781490129246e49688c9076a288c2a68a3704922b0c1c780d308ee2d24622442b92b210ac4b588c888572d2421583b5125910ae215892c90e7335c054442b9192258c485855b1126256466a8553145221cc01b842b195924260a68bb0912300d4088c111012921ce4ac85530ab616d42a647cd889e10743d9c4eb08dd1e6e3cd845a8f47252421e896484a711f412944398cb210e234ec65918f902ee0b680ba803f115400f409f813e1a72333c3490ccd151e32985468e97196464944178b9e105a08ec65913e502be25e87a280db02bc0364111822201b208bc11700d9034e069806c815302a403640a7814e01b2046c08d00d9004e009811c8023004408e40d78022035a06cc01101b11c064b2889511f21c04486470f90e6218442c8aa910bd196e25f8465024e196a381c10310e51b5e0b48b608d23252464c88f88a2b035415044a99462290c47244978342060a212c86b09b221a20d9c36903660d8a20ccb57119d039e3d980e700d906ee055828e8337066c0dd42758016178435141b3847a09d2081c1b312ad02ee06682c90066312c2f380ba81bb02cc16a803315da25a408180dd073a2e1c62b82908207040c4e7440f8166302a0e9c17f03a506ce495816d118d040e16a897302061454529404592c6255c49588c7008a05b61648acd12da05b40bdc7b30dad05b64b683bb159a053c642404582da231c495895712c601140bd81b30abe07841d680d5067e27645c143ad995e329465c83ac83c32ecc19d840e82f7231c022817b067624ac4ab8bb312c605b448d89e91212))))) (q (q (q (ReplayFast.packedGroup 6 0xec2ad815d08fe10f435889950e9203b45718415012e289206dc0a101b5022e02285cf12c2173c60985cd118a0f640aa85cf0c56022c609879f15f6067410384d90082041c2f78928820f173c447810715f62bbc32a8c131966257423f8af104fa2ae20cec1550b9e189416488c48117022c0aac0450b9e05540ce8aef134223120cec19d0b9e0112104c0d308e506760ce8c130abe2bc42b5856d0c962314494801102da2572103c9390b9e24da0cec19d1231073e50489b5143e14b20e0c62d01850676609855f15e215ac2b681550c56011432586490b9e24a449b888f120e23140b68107000e125458089f71285064e0c980f306760d520aac3c712c1046e16a8aed0bd103ee2af853681e70c640d9828c81970e6c2bb8968818f266c1da83dd0536181c2a740918d1a0c7c34681a905261a340d484c70e46118429e408790f622dc08e88b480f3266c06581cf08dd003e02180d700ea1a0c2af89d705be06fc00740118036004404380790a1612ec25f847108de2adc5b2846680f30044043865d0cd6006c021846308ca025c58c809106e60e8402b80590c860c9c5288c2308e22dc44ec84d51756031c2b68cfb0de6070c11f81f515ae01e417b80c3171a1e1c36c88b1159623e2063c46301220dcc232801b00220e8402b8a5118462dc44ec8bab010e19ac54b89d90cba232c335865d0ca21c841538329067a334a048c01b0022119423180870cba19ac237847301e213ac276805700aa002c53983a1002a06c404887b112b5024604b865100861874048883b038207c445888770186093c47c82fb065a0ab41418a17069502460798586810f006c048846f08e613b4063808714e60822063c09108de13b4275800b0c3e188c00889fd058e161c06384bd07d603ce58f85cd0bc63052078ca0714a21e5a063c01b08c611944d9852117c61f32048c6230552187c008801b16d202444fe82c7078a161c4d983bb0a8a29ec005846d054e0ca419e89fb097a0fac66940918c46187c00d809106e608c45b3833700ae2f8c2008b1306b6191c465409188c612f446540118036004430f862304b227d416984bb149612f42c3808716ce0ee42a2846700da0a243d7819c810f11bc23984ed14e630ec1d0846680230efc00d8043002211bc23984eb09da142c5e8800b08ca29cc15e869f010e161c0e68b1107de1542043c1c1172208f40f881a30332016c1c880d28023004434f8086802319741df801b008618740488bd108ce046c23184711496004404383c501e2161c65a83b90a8a002c063806d067a0672078cc1d108e07040de83b6818f292c32e83b90a8a01b4103819c8123154c32e8651173a006c1bd8b6706e6016425d840108121194048806d018e135427584ed08da0e8c0058c910ada15042a2827901e218c41058223180209340c2832901e614ac3a789ad008a193c2e788c481e723bc44540f18682083431a40c7877e2e742388c590a31006e00d89cf0cba031c4f2895a818f031c00d89cf05aa269c4198586818f006c4e7816d010f1974465401b8036021c063865d131a188c58582a901e218b444b80c3116a0bec43d88c11172116445b40f18cba098425e80f70a42055423140c7818e300c06380870b0e03860b688ca818f1e7c59c88ca810f038430f8b3911860c2c3f383bb07be021c079850b149611c406580f1018d03ce31287e706160eec23280f3016202a427685c501e3002c0cf87f8810f03843128a3d1672230c3f3830b07760f7c078861f0f3e277c0198cc712fa06040cf817f04f229941a38583195e083431a80f30a2211b407d8087151204b417b40f388e203cc28c434792fa067c25c879108e2210c29b83ef041a172a078c4e5141603cc078851916c60d1c3c8853a81c328f401984070c3a038406687b881c3038423844078abe28fc461440580b6292c28b840108c50fbe125853287bf1e8422743db87da232a1ecc56d14510f2e27586b8878b13b441743b385762e1a1d7c0570892101c589436385920af42d740918122046a1aec44b12fd0cd614e8550822f045c17b430d857a2d3a104c4bb08c907e601d879a837711cc23780cb0f85051619c833b0015024e336831506c60d840b4826f00b5004e2b384430c21004600981450021004e04981450025014e27f850107f6014a0a9c839053d036647080c391c6236c06180e501b21d9a072c65d14d1036646b815301b2234446d88b30186337442f848501ca0aa415e82c7113212644c980a11379054e46d877d018503960fc80c3116610ac06c88d102a6236c035885f11c6082432e865f11ae06ec466889918e2039446a4209861a030a0fcc8db03f2030e46d80c313d2233c21588df11b20364468838711b622cc0618cfb10fa27f44f940c391b622cc67d88cf0186236446b820910f9030e21588df11ae194c46780d911a2236c45988d302da217c23e81530f5220a4192887d0846238c31488dd0c56235426c80c31666134a192c2c70d4d0c3653488da837701ac2af8b6f057a0c344df8c630082015c19083af0375082621588df0aae22cc06c88d102a6236c1c3843d08f2115c396868715c61cec42f40d98856236c06c855f1372237c3628963008221f446d80d90abe0824466885f02a613e40ec88cf08320c2620a827d8cee1d1a06cc0d911c508be26a897081b3) (ReplayFast.packedGroup 6 0x32c07c80408b07021c46342d181661a3432282d117bd15f603684648adf229c456889b10b621e444e88a309b2209a29fc0c3065a1ca4387440d8a7e21fa07cc0f901950e5e26285bd072e10322a7c4830c8e1a3413781888a9b11c45c58ab68a7f23942ad88f48a6b2404444855b1289104e02a85bb044e104a26ec6830a6d10e62408711109e002a1c5c3f507150fde0458ab4825702d4095412191221c82029c62d11c213e4370893b0bda02143e886e70eba14d42cc83f70b36242c2d383e509ba1e243c5876f0e92014c251848909d20bd2029c43d15a2140c090810d021610e4029412185e60bd409084e88a6b1d744bd8951136a256429a85a10b3114d627c8b4519f224743d3837b08ae24b403c813c89bb1d74377864f06660cc42cd8b250a650f6626e849482bf019424a401980320f62029c01902bd00ae015801900a514ce00c802b0af9094e00c802b04a50bf600c82fc804700640158022871300ac00c8388887300ac00c8438807b006401e45118056006454d43178056006418b45078056006440b450580322cc2274c01900562a7a272c01900562aca001c02b000513760158674898f00ac00c896e80cb00640158064897f006433e44bb80321a5a026c019009912e600c86928933006433d449580321a3a227c02b003226aa221c5cd0c9d0ebe2b382748743118c1d783a08793083432b41e5917e22d432c81bb87b6231a030c14f1085017627584ed001500c64418aaf110d00ae0158810805f2a3c323826f0d1900b62b783b5037500ae3fd8807005e00ac016803100ba20140308a690fe607943ee84430fde113c3f08559056212543fb847d070e0f2438e86b301c603ac5228803130e203224ac4430fde07943ee844f0fc20ac4403806114d21fcc02e88050ab200bc0158a19101a004452282231005113e40380610ada187a221c061133e1fa20f2c1e5100d018640a80610c561ffa030c80700c2263c3f94061900e01843ee81e582da1fa2030c81500c2200c26c865f0fde0fb4406865100ba201441384950fc200e43fb405d8886017440180618cba205202ec0610fd20b0c3f7880702da1f7419287e10abe07943f9802b005a11fc02e80ea8887265c403405d8d5e19dc02e406193ae201a02fc4eb1599017640683ed1029012e487849f124501260e28bad057220e2023c93907da24ea00cc05d00be01240308047009600643e344358b46036a00cc019103a21445d38019103a2144163882480f30ed403c442b8b6e1104256440388062a3a211c4bb16d504ae0488469073a0014149411b8b822b02044c31917f1006600c805d00be0124030804700961f1a041c62901150206019811b01ba197c4fa407f959a293c0a1812a80fb0af43dd401990a2108c024804b00ba017c03080470112327c03f8185003201f42ab849880fb0124030804b00be011c02e87cb0102020c03e86c30eda21541f6884d0116168c2fc401980920184025805f008e017421187cb0112327c03f81850102020c00c85530aca213404585a3166e17e21cdc7530a51022603f818508460e6c41888510abe0224426808b0ab610ac00c807c8857020404186c30eda17f432889968737075c044839b047e21421cdc0890ac2108c1cd8b450a762a345834089889e214203fc85100920184025805f008e017421187cb10aa0fb4426807f0b42168c5a5884080ff108c42a83ed0116213403f8821085602243cf883c811321541f6884d0ca60222215c04900c2012c02f804700ba108c3e580810106154c2af85f90856327a044c85507da2134211807f10420124030804b00be011c02e87cb08861db43a98a5b1082157c044853888572df452d407f90a210ac14882d500fd10ae21a807f9032215442884b908460fb4590884d105a110c15887750d1201fc21544b9889e213442a8b210caa20b224cc84d089f0fb442a444380920184025805f008e01743e585ed0116020404185fb16b616842d185530a72210221ac42310a20124030804b00be011c02e87cb0102020c16a877d01662d3c4188835109a022c2ad84350bfa1db43a987ad1082157c3dd44358ca2273a03fc2f9063201fc41643ff8b662cac2ed862f0b3e0ffc4f68ade83b70ea40ed442b946a2092211c62910a910861dc855108de2424239441980b6292c50144098cba1882203c8c912b20afc0e2806e87bb034c04a43d990221f4433c43c799722e4a1dbc62508ca0aa454543b18ad21fb21b4c43509ae13fa1a3c6470a6a02d43914341819a0a9c0e68327878a002a13ec22d025a016a13cc66b14d109662bb895b03ca24ba11fc0ab0aee08fc0f2895a847f02ac49741d38d3e232a055c62d0155044640988a0815702ac32f8aaa815701a4061862901560104543820d170603d452f8c49122d03d662688e8815701ac2bb88c3117603d454a40698aee01a4055853880d315dc034838f0a6e15dc055c6370c3d01a63168577146618a40d08211137e0c8403480ab17e2186413c879f068222ec02085770a0e297c1d881d3099a093400588570221088e08386c6841b2fac1f68b3c81d7057415880ea840f112425d8b1282df0cfc19e800a81eb0ed429f8ca901ea32e45b940f98aee0e6c31280f908cd00a632f82cf06320d841b48141005205ba0cec1070ee5055608386fe81b711f406d41078562)) (q (ReplayFast.packedGroup 6 0x31c011858511960c344b2800f123e04644a98895173a18bc47c881f12c1031e46580230b0a0c340078c4680eb01d44b240098c5e002203acc05123e25246828475037d008e4ad80d700ea003c4a9856501c2225402080230ab224343be8a691196031c49740e199f6232a011c0d7130e25242b2807510ee003c4a987d503ae01044658669061a23e434888b114fa139c497861f0c4a031c486847f01c20d44296837b070a119c3de8097140e294438d808d0d56283c01140e180ea21dc06b89871292232c49785650c4a075c020861f018e243423f803b061a003c4a9866911f21d5c3ac86b101c603ac11580bd036a11c41e382a681af003c4ad892f01ae15b4245898f0021035e497895b00ea010406b850f119623e44b2800f0e0e225403a887712a6243400889490ce2088c4fa84e681af24bc4ad88cb0586189406b8bb30a8a0a7a06bc00f00ea256c49788cb01c20b0c312899f10ee010406b890d0022252423f87a312ca1c1c4a9846f08e605340898cef01a6048400584f3039a0fa42108cca8243225401d8c090fe206d41bd89990455044e19c833502420512070c2c30082035c00885af01aa0d54070846f02260ce419a8bb502431784622411381aa03842378cf7058618944cf8b1119de002c06987f107222fec18a805b044e0d7a070cbb30e422dda06bc2790bdd034621482a3015b053c1e140759196256c0b6892e801f24bc007895b0e2e003c4ad857100ea232c3f1843880eb003c2b8898517d623e406b887712b603444588949073201d448f8d05107d01d6007895b0ae2120403a88cb0f6210e41dc80d50686044c50a82a7027202b409040d781c2256a03ac00f0ae22c9c465400f92b6003c19288ca801f01d42af800f0c4a265c16d8670801f232c4b2800f00ea225443b819b01ad06fe4a4891f1a0a0e64269419b8abe0b0c31240d78abe0964486891f129211e447c867706121bf46828af90c66306a03ac00f123e259412c890d003621dc23e895b0abe277c47c8075112a19dc35781d310ee0964486855f13be1f9c4be8075112a00ec4eb82a9123e11f44588cc705be02841e2817f075a2c7203ac3bd1195013e23e885308b9003e4ad800f13ae0b0c465400f801e19c44cb895a801f0f5412c801b07d623e44b286250c3e06fc00a800f078a0b1c15e88951162013c28584eb08ca082c0618c1b05f62aa437d86d9076d013e31282bd078a006c238846f0536013c1b186f1073a107403a8a4b00b6262c5c04075833e335c1128182809f32d42a5854d17620b840cf8b80801f06fc12c801b033611c423780d700ea04fc1ef8519149614ec66b800f08c2013a0cdc61f0c4a142c27584ed0382002c12081c9092e066c16f41bf84b2006c30f862500860cfc28584eb09da119458284b3001601b43cb80ad074609141e382d905be06940df81f4867f189423888cb058e0af466480d281d700ec075422b912a22c427382af03b907ee2dc8c6083ab016c18a812f051d069e04d80a307b1033e2548a311101031621e8a31185e0f32040c8c912b20ee44b6406992e20ed427887c2808f0b1406282a2804f172c06188bd004e228c49e89a1008e0bec4754027917a009c49881a713e9011e2e580cf11d6009c49881d5110e01a4499804707da263412e865510d20ac41a586fd0ede18a449b808b1505009e2e9893d0bda009c32f8629126e022c508865303aa221c03489331146170456e88fe804f009c48884f911d622f4040862d03f5088e12e822314d902060ea888705620aac43488a3147e33fc04041fb917a24d406780c303aa221c475825d0ca601a449981fb19a2228a0fdc0271222075444380c9057a21a43be8af902aa23fa014c4790fb1009e45e893d124213e4013862d005221140f54029857a0fb402384f903f623ac0148b7483f721a40ea888700d224cc05d88ff0b3a24d205dc47b070e151a013c9211146009c47f898f1269009e22a84f903aa221c03489330782009c43488450175075649a856d198a22f20e0c463072a11920d3c65d127906061c383670829045e32984d280d3175403488eb0cbe24f2035c06b077a00cc03f80ba80d301a449e41138ae228340688ae103020ffc31a81130b7a072c4388439074e1bd2089c0d115c206040d5822d044e044c19f8116822715c4089843914fd062e0d3857905a607dc0fd823b0456062c51a81d480d324841a481c10c5a033c06185d50cba011c0cb888700d223fc2ed8931023a1da43ba89ad0d1224d445e89a315f205b42124069832e0fb403441c18baa19744988047114624840cb88870bb6178c47f811d0eea1a2459781c08bc7065c1f680f9047d176e1f680828bab265c49a45d3808e24f22e5c62d127917062ad85a316b2296a2b9c95918a20fb44ab402f8ae600ba2decaa70a710ffe2ae83fe8a831104549410995fa25c44cd85670bba04220acc159095910ae551854106ad00be2db866310361574220842b005d16ee2de8646832708040ff853280530fb415e80890cbe00a40f68192872b2e145b841c39262105c4a141bf90e206fc0e187370016215c238433d8c720e5423242f78e0221da105c00b067a2c6416c80ad025a082c17b42d981e22adc16c83a28b67013438445af88e226244f784730b5b053c42541d181a607422cfccff139d03e601c83ed150e) (q (ReplayFast.packedGroup 6 0x9de08682f084b321fc60388f284ab13fc280843d14b90916473849f11d9090644d889d023a21e2115c3ed001108963148008844718ac004420b910a23f408e892a84130f9c1f183d883cb174412a412387f2140424a8123060e0a0a0ecc499087d029e0e5878313c6029a0e9c1c5120605144e241cf856e0a7a013c0271275046633681190c8e09dc241411b80b6189c08d41c993d615f20e0c033149106ee2fe85f704360fec24c41818012259a098c33906c9041e2b083b501aa034c1c7837706f1037602b865a815709c41b0832f0fda050438840879192008e01188c2807b003c1f680ca8047008c1ed88c7001e194c45f4023804600f45968a68807b008c1ed8087112e231c01e887b116e232c007865f0c5222fc462808b0b82265c460408780460b3c06e4023801e0f6c01e80230082021c28788ba810f02ac45c83db118e00f443d80871182155c46588bf116a008c42e88b7020e18a464540ab810e23041ed88cb117e22d4463803d10f6008c42e80ab017622da055c3db0c5200f443d88c10046074c44b859d1175021e1ed88cb117e22d44638023007a21ec42e855f0c56021c45c847b0eee0c2411f88b6810f00f446586290116231c011804103b222d4011885d117e00f443d88b7033a021a01ec8bb007a003c461865113ce079201ec1bb1186232c01e8cab116900f600788c30ada17b442488b91196065c46088bf0046217423d803d112e167445b81c9030100f600788bf004621740ae8349118615b42f688491172232c0cb88c108f6028401e88b7087a0e1c36487770c6622cc0988aea807b09ec1a488b91196065c460800f117e230c0eb802310ba1e941e083b5007a11bc37d874509aa1b943a886330eed008e0558023112e070445a81cf0c3a03764e388ca8047008c10480dd0b3e232a104c023015625cc16888ca838302ac0e7861d03822e9c46141c18156073c30e81c10412232a0e7c023039e1892104c87b041202ae465862d0155074e46388c501162dfa055c1d3116e2aac46089cf112e2c2c43d81910d6a22d430f857b118e097405586230552082a0e9c00f117e1ad44e78897161621ec45a861f11960fb446388c30abe23045178a98816f127434682150a66166c17584908157003c0f240238156188c46188b9119619440e980ab07da231c00788bf0efa22dc21e8479192a1ddc05b84ff0d4a008a0e9c0ab0383275c46140ab85520b5444b82dd10f622e446583ed001e0b6c0f28c95016e070445b80ab1182064446388b504ba082c44b887b11960fb405588c10c62074a105c8b5112e22cc0988cce839f232c0e782d5112e0b6c45a82dd10f6187c104c65107da230431481d3918e23141fb8b7e839f0cf430f41c1801e07040e4c62b0eed07061e083ed118e003c45f84d30e8e1dbc0418582820f10f408387730f2906fe2db8b290aba06a451d419b82e6195a09cc3b50ace28dc3f3820882430f8c252848c81270adc2248445028a024a08cc3570c4d044e0b584bd084612bc5b6846482030e1c2ac852681c323a44508b2f110900a62ac802881af26b43274075913a02844314023916e29ac46040118ede022c08e400f8012008c072800f002203aa00dc5750802107a008c011003601d4315802680eb1974311879f01860cb403a856d0f8901d64538879082e2a7200dc0110f3e157c45440118cba27d432e86230c5218ac01380c3065a0b4c462887b082e0384460400f81ca008c004800f07da00440228349003601d406b8c3d0f3d035e32a80c305f60cb43cf81970abe245c437888d1396285c554407584f6006c32e879f097a01d42af8463160a2e94232812d14a225e449340118046039406182fb0012003c32e83ed01d6035c3cf8011097a154c31484630c4611941bd82a9012e249414186db12ea2d5449440d781860bec1a4801b0cba035c48a8c75141e1be4597888b13e2230206bc0c3003618a408088c3120a21bc48b895501ae10d2080c3ed0116195413d834902020e342b6879e8203006c080879f04f615b43f2410185f609ec1a4801b19f62a5c33386dd129a27244d78b4d110103ae00483ed00890396316800881af0fb42a98719058e1022011c009001e008c06b89fd118227f4070c7b90f3d035e5ce852307da035c00889fd1175035e32e8a130a46006c4fe87e48047197401189f51169031e1f383e303fe0f62011c01b10c20fb447a88e5113618a447980230a4615542d180db11ce004447440758cba1e7c25e86470a62118a011cad30f3d006e1f6801b131a22ea007c0090f3e1604072888d001203941f689570c52003c0728955134227dc3cf85770c560fb401185cf0b1a22ac453889b065a195456c40238b9e26843cf857701ca23c44a5865516fd003e07288c2801324bc004898f12b5002646580090592035c019892f019a2afc4b68acd0546040442540098046232c0078009018e286a004c90d0046247c43b847d0012232c007811912a60af44ad830d19f601d438c80e1030a27f417b81cf0d810386465895b19f62254007830d0e32254c011890d001201d415e891f10ee046451a829106ea269404b812d088e073402783a90e1a24ba06bc8cb018f33ec4ad400991962434011891f001e254c2c280c71162002444a84e70ab229e43ac86df125e05b443b82af0d01031e2c288cb19f6) (ReplayFast.packedGroup 6 0x46194085800202120c9c00119a9023e000808e831b00043d5413d800204f20c5c00119c5061e0008ce082e3000427a4125800204920b6c0010fe905560008312822300042da410380022d4a07dc0010fb503d600086e081d7000417140e58002224a070c0010fa1037e00088f6819f000433940cb8002257a064c0010cdd030e000890a81770004496408b8002247203fc001115d01f6000887480eb00042c4406b80022542025c0010b1500f60fa82d7008500c60008946804700044ac401f80021f44470895f021e042c104401181220d1a007c1890c8d002659b8a3080030004007865f0011003e000899f00450006011822b003e0394061801100120004064800f166a178c02288a911e2252c4468c2d05f60aac12e8c52801f00040088279001200440cb82c7000208ac03e4001801e08340088031131e33ec0b6822b003e037c007800118d200f444d889d10f2229c05d885a807b0394061801f006200440b68cfb131e000454b803d10c221b442c886305f6116201ec00905aa003c00f822b006200440b68cfb131e000463484d101bd0006008816d003e33ec54b803108aa263c06f8c9b001208ac07280c30c56009c24f80010e0622b45fa8039814226ea000c0df093e08ac00484550c52022c2af8c9b003e000444d889d10f20c2442d400181be127c00f8a9708aa326c115800f01ca030c000803910c22784472887f081a028400688010e5a10f44dd818d09ae136c3b786870bfa0c0c129403988aa326c17d815513761db40508075023a2162018c0110456007c06f800f01ca030c0758031113e3034473891705f605b467d898f10ca326c54b8c25110623ec56786fb0dfa1b0c36c863d0ede10ec333403181d60044115800f01ca08340188c2d00722ce403582c9007a0b642c34039803e08ac00780e517fe1bec36c80090072010413c80cb199900c60048011045605b467d80410a1e003c106801f01be0394061862b0c52022c025855f132e275c4388ca9075218e431b84650a72025c0c2807f0062226a03fc0df004e136400f8a97001e0834115807f10c223942068aa508fe0acc36d828480ff003c106822b01be0394061853f155a268a025c02709b215bc067876d0ed21d4c4d689a304b100f6008800f167201fc1e9896c8023249c025822b001200f40818cfb0456007c06f80e5018623a4070888511fa1bf43148010807b00f4115801f001e039406180f51705012e0258223004d012e01e800f009600f44878cdd001e121400f80df01f61944404811111d103ee66e803d001e15ac07d87cf041a003c5f488e901be0394061801f152e08ac0aa86fb0a7d055617d872b0db2115c3338ab1050103ee00f88a0807b00f467d892681071444249403d924e08ac00f80df001e03941068083007a157c59c88a110ce23f447488851256055429f403d81ca030c115801f007a040c45088e9110a24946398b2e807b039400f80df007a030a041c01f01be03940618cdd141a00f6450886711d222143b88924806321e444e885b115a0674120401f803e00c4011401f8106007c01e82d302e208ac07d807d85b201f20b8c01f124d03ee04182d3007a010c2bc8c6303150326007820c810700f400f8279124d00f601e8a71010500f611580410106002401e823e8107007c461801f10de0af45c7801f1296002400f888d044a255447880df001e0fb42b9808b12ae32342f582c280fb161401380df00fa127c48b407d81be161401384d9001e083430089168063007c00780e503d6249a00fc0090bb6020c00483ed01be003c07280c3003e065c2af89a70b3a18ac01380c91936083426c80450046316c03e863b0c6e061430c80fb012e0dec01887450f0e09544d182448063326c39586c3006211744738865133a23ea064c55f01ca18a430f86370291007e00483ed008a020c00f816d0045007e064808300120fb42ce82250c56009c16d8171010600241f6859d003e037a0b8c62b004e0fb406f800f01ca030c3288c6b065a13643278781019d007e00f84d9197d0326004862901ca030c00481710ca2020c01c83ed0192167438c80df001e18ac01384d9019e1db43b4863d135a268c43f88e50c7210f4231837b13222182067c719019e088421e85fd158e168c660417193ea008a07cc5990326165a041c9d3110a23a406f800907da24ac00780e501860cb407c88670c562be440486f7135a020c4d140f993a600241f6892b11d2037c00780e5018603e43b489ad0c5218ac0458809134503e61f68cbd0106082a064c0c902e1037e007892305ba0b3c06f81c3001e229444488ed0456251412e82b10f7e0394061820d065a2cbc37d86f90dfa1b0c36c86e70ede1dec4898359001224fc07c862b120214d43148027007626744a1808b021629140c381bb0f6e06e20e1c1c3057a008a0e1c1c313ae0b420e1c00f1282003c5a78945127e039406188ed065a0b7444486230ce218ac31481c285bb003c4a082db99f6008a16cc00f00720e0a16ac62b004d0b460078940859f003c4a0800f10d6008c0b689228587039416780c284f308ac019800f01ca030c4788941111a255c0118279058622a42f3886f059f0cb457c42c3801e3144446894111e2039406182fb05562aec4e0898310dd09e6007822b12ae31444a08c8f0dfa1dbc67582250115)))) (q (q (ReplayFast.packedGroup 6 0x1f45eb87270e621cac4d686df09ca193c0bf898105f2194407286470ad2341c1388402814716ac01880e106620ccc16a849f021601f40518bd70a66203a051c49f01461ce459240a585520abc55f807c803b007419680df05ce0ca404380bb014a2b6c018807d0266202a00ec203010e16ac2d480310b4202ec00e82f905f6037c33180a50c8e1274087810b00fa260434080e5055209c40c4409b95ee030a00ec0bb05ca038400e810502e21ba43a986d902fe0d240528b030502202c14384bf00fa026c3718af700420ad406185590a59007605d815f02fe0294140880b050e0aa403e8097003a03341b582a3039602520bfc0310792037c575877b02fb01f40dd80e482bf00c4099c10f093e0b52087c6dd1392277403e810b83762bdc0728029018502960c28191033a0392051c0a30e561b6422f8525160500ae33183b0801f148c163802b0116060433185a10196008c05286470d1a09bc085807f059a003c15b80868217148c16381810056198c2d080cb00460294323849d011618b406c82d501ea16ac2d480e102160c0c24a810f0bae16440af831709d21cf408686cb05e9043e09980e10c5a0364181849504f6198c323868d04de127416a80f50196148c072819102fe043c37486eb0dda1d8435b859b07ca123c086801f00ca06dc0be417f8cc6191c346826f098a07f411981af02fe02ec043810917862a3c1158bc4821f032c08783e50401043e070849501b2032c29184e905ea043c0868065046a084c0ba82090403166c3b1848c8217198c2d086470d1a09bc24e862d01b20b5407a85ab0b52038409980e50322080414086d50d161b3424683e50b26042a100c2a9010e0d840c48145182e2b3405d41339772021a052c62d01b20b5407a85ab0b5200c407082f90c820c6403f80a50bae164408586ed0d6e04ca085c2f305da042c27441338b1e17642eb85ab0b5204ca052c08b0b5616a407080bb010e04245dc80c301ca15640c882d30dd21ce459282d70f0e126408680a509ca0bb432784fb0912080410184c701060eac34c40a5821a0cc405242d785e6164c24942d38ea61b642968b41050d029608582eb097e14cc350859b0ebe1b641408287055e0292015c18105aa0604045802b059f18b406c402b806213641e480df019616ac2d480e1065a00ac3c2864f0bae17642c8858f05a609de17682f505fa09da015c031019616ac2d480e10056097e37784d90bae17642c7813382be128c167402b8056148c0c086390eba1bbc06f832d05ca00c426c83c901960b1c2d585a90b460384327878d0d12097c2cd848d0402128c24984bb05d21b4c099897300fa0d340ae82b118d9097e2918181005618ec37380df065a032c163859304be122417a425f879200c426c80df065a1b9c043864f0f161d2417680bb00460bec084807f076601f407d868480570f2406f80cb0a460b1c0c085ab0b5200c407085a10c5a03d416a80d9065a097c323849d0d1a00ac37386ef02be193c3c68689091a164c2478b25010e043429982ed05f601fc60783b301ca094403e415f8bae17642c78491021a042c0af402b81be036419683c90b5600c407087430f0a021c32780bb004617342eb85d90b1e042424680c100561ce407280fb0db20ecc3bd807e84bf037c31680d9065a0b5407a83c90b5616a401880e105f21904099800504be1e1432785d70bb216442c782ed05a71bb435b8b25059f124c24c8277821a131a12fc32d0b5616a407086e705a2125413b825f0c9d09de2c88277062d097e3c686890f0e16ac07085a9065a0b4425d86d30eba168c16780c312e60e5c03e83e1069a05742cd82b1069e080412f42d18dde2c92167c6e70b5216ac24c82ed05de164c1008203021a1444263837f07560dc2099c0df01b20cb41e485ab0b52168c01880e100fe02ec16484a3097612543698133141e1b9c3bd82ed01ca08042c8825f0c9e1e3401180870d1226c4154834a8267037c06c832d079200c437c87850e52021c327807d00462b3418b896d02660eec14242c9865a0b243c2864f0b22163c17689b709190b2637386ef089e0bb2163c0cb008a168c03542c38d4a1d42068c0cd12da034456640f7865218b406c862901960b5404b80cd01c2037c41b82fb0586127425384a5093e00c44b68acd075213540568a750b5a039411a82a3020603dc14186d5141e1a2c37c835905da2cbc086848903fe011424a866100ca0c5c290843108350b0e31680d901be0bec31480cb05aa038456684d5015a139407286d902060a0a0a9c1cb02a5091e53182470e09014e3298052815715a4055422b8ace08aa040c08101750af624284f68567121431a4285890a13ca13cc4850995096624283f0804f307c0134255896e009a129c4f1004d09162588026848313bc013423f802a0ee426742398c5a0602029c62b00a508c6304860c81570b2c055401b8462006a115c059085501a60348ac4840f015c103422580ae1b5a0d3c7cd08a5007600e81a6804300841c4413b856e04ea009c5dd0025088e2b185c683770b140dd4221898a280a106c36f0715082e1b983ce83d7050411c41bb819a276a056cae5015a06ea0e1c49b004d06ee06682c50545066e30a861104d20322000c0010335020600080808373000467240538002014a0cec001080d00660008018832f) (q (ReplayFast.packedGroup 6 0x13b40c0862704c6047430b40b9817602e4043800f0b4203240c080230293022c3138661093a04e4061818b159a0f1403e818d00161c4422b82630e5a185c30986870862154c2b48ae301c904ce2ac8b22822f0ee41bc40c9810e003c193808700e602dc01140b98192003a05bc55d087102ae007866d0b4202e405b80b90156003c0c0811702ca144c08c811d8e22008a08bc00f0302189c1378087017202ac3368365028a111428f410f8a2a002a064c4bd030102e6055800f030219b422084490982145a055c00f010e16840c080bb0cda017419c826901721504323844901560a7c1ad8b6a817314343208364816f191c0c040ab84d2092430b407980fa022c061818d03f101862708064808f081c002401d8062037c1e48750802f12345998500801f003c035803101961684011801701ca011c03f801d03422b8429c804507ee15840c080c3010e02240aa80df092e04740fe80530ed5007600780cb00c2022c011804700fe08e406c80790b4201ac018801d00b206a4570853d0a7201141fb85610302030c1cf80f5022e0dac3a1813305a9007600780cb00c2022c011823901b201e4035806f0062038400e804502da0fdc0c085a70b4a03d416a80270e861e1426983690c9e030c2748561023e0caa013c2d501c21bbc2278052803b003c06580610116008c023807f047203642d0806b00de005c05b80bb0aba14dc2408a1d0566007405c80c9076a082c3c880ab04a6009c0e140c9899e109c06a813a8173157424085370192327410587b0816f01ac2d0855d0a6e0dec2f680790062038407a80bb09020b5422b87270e561b345928121009a0874043843901aa04ec06f832d09c901e605c803080df022c018813d08f202ec03c80c2808f011c087401d847e00743c74047802e0394007806b00460184045806f02da06041e480b70aba2ca40c280bb0062011c043406f80c2022c018806f0173127c05b406f816e032c007806b00c2008c00b80bb010e02e4045803109b201bc09087390dde1cac3a18bd70e3e026c03e40b984f6085410c821b043a169c0c080451652157421c81ab03d203540a98a1517860aa41948b5d01bd01be01884d900c2008c04580cb001e01ac070806f0aba158402283f7018611e408b87450e861d0439586ef135a12ac24680a58c9e0f94274406f81c2032c01884d900de037c00b8061010e02ec072800f00d6008c04585a10a720614023c1e115b60294006807c802f003c035802300c2022c01880cb01c21684678807f002e05b40c0804701be18b407a82d501b2127c037c2fb0591011e011800f02e201aa01ac1c50171005e007806b0046005c01a403d84e200f403740178ac602ec0438223038a10e406a8016806b008c007806b0b42158c0308035008e152c0f18b290301011e0358cf100fe022c2ee80870792037c018804701b205bc01b80ba808f0cb4575807d037602ea01ac3c901be1684007806b00c2008c678807f0ac6022c01881490e2229bc29b8087038a25ac1b98035008e0a9c03e8329148e2bac06c41498ac6185429b820b19d902de16a818080c301840c040ab8e22066c5d540618c5a0184065800f00d600c406c80b7004600bc506804507ee030c21e82d509b20214231837b0292057c07281330e2a02aa099c5a50b4e014c2c9813282bf003c035806102e2008a0a4c00f00d6032c03080b7004600bc1fb804508c60dec0b680d905aa0214018814902be03940b8c4b5010d057e0188a0d018610f4055c13500fa02ac571414987ce136438a87130dde014c4d6849305d6193a099c0e10dde052402940b781b20184007806b0b42057c03e80230062095426c868d012201fc24e80cb01c200bc5068133008a05b41fb80c301ca2b4421e82af0ab61d143a187470e821b64377875d0ede26b4550864f013a0ccc05b415f804604d604380bb058225b45668bb302f504ce2b18c8880c3008c099807d0302003c03580cb0c5a04d403f83c901be00c407080d905f6018424e825509b20b22030c2d5010e018405d41498406020a030c46512da2b340668b0501520eec50a8061050904d6059809108c904ce0c0800f00d6168409a807f0c5a024409980cf004615740a4413583020b3c065818101be00c41e48729065a0bec37c86f70dce26b4176859101ea193a099c011000a0e744fc8468825f0b0c22b410f84720362085c32d059d035e2d385a50929013602687650b6102ae09e8b0701f5003e0c0800f059d029e0858086803b029c2ef884e801f060407a85a1019616a42d5852303020b1c00782e508aa008c043801d00fe02ec01580ab175a2e842b481c5106e03541f7879d1782034a055c0df08aa0f2401482e50062038404c807d05aa127c3a887430e82097c06b40a784a6090400540a3893e19343a8409985761c141238a63019a29d4053402b8cc60c64044835305aa02ac323812f04f201640d689cd14c6111a014c329065a2eb438280df056e274404c81ce803b021c00e810f017617342d585a90b4600c42d080a3005205fc331802b01ca0644099874f15aa2bf406141338d160bb44c082f900fa191c24e810a805317642eb85cd01c21b5436e868b0e920bb417a864905f20bec18180df0932198c01584c70c8e039409a849d0a0600a40ec410f810e168405d80a305aa00c4070849f0216) (ReplayFast.packedGroup 6 0x21c06f80c7016601f402182b101ca039c346862d0191039e18f8c0e8193037c04380c7016601f415880e5016a0aa4064828d181e035e0cc81c900b5032606f8087018e02cc03e82b101ca0aa4002828b08c60e440e480e7037a0a8c0f8814b047a0d12063c2a905220a3c116868d08c902f617380d8813f163400180e10b2e031c2cc403d995a2c5a01cc0230116163403580030272062c04f80e5022215a40dd807d0086063422b872d12ea14bc0c2803d03ee037c15482b900fe0bec01c409f8316030c045858d00d6000c0eb8101006602f204ac58d0006127425e808b004618b406c8087012a01ac04f85690ace039401980c30316040405d80bd8eae272422f8457012e063452480cd01be03fc3e982bb00fd027e04a8087004612f431385bf013e025404380230c4e16fc25e86610c3618442ee80bb04c601740a4409f8a1211140a480ba812b008c25e86270b7e198452c80c90416142423780ba80f7136416a401f81b2032c001859701c203e400f82ff05dd01b657a806c80f318a4001406780ba2fb2007c5c501622e02001c5a1001e021c00982c70302000c045862d01b2008c027c0bb097a011413f8261078a002c2318b05012e07341ce854101be013c03f82fb00c203941558ae9165d01865ee8cad006d013e03683bf092e08142e240038176003c001804f0f6501660c180d280af127422d404f8776008a001c0cb002601142d285a7058e0604043800f0b42000c02c8057009e018426683a30d0601d400a853d03de07b40f381a50c5a0a9410880d5049a002a030c5530752148c02280370772151407282a7053e0d0423680d300c2037c075825d19b60dec0a0406180fa0aa422a8665056e29ec03f815106b60284323849d00f1013e06183a908aa137401b85390a6e03940c2837b0ab60d0403e818d1646018438e804f01c602844ce807f056e037a030cb11021d016600982c700b22a44011405980461684007808700260b1c0c08003019601141fb805900ce037c06180e50ab611541a0807d031a00ec1a0807d05620974070862d05aa025406c809f01aa035c00586bb046a2af435f86c7135a1ac44d1813700c1019e01980e5018611543328a4900fa063401d8067012a02f406a800b039a2c440e782a900fe028403d8b431611025623b82a7039a0172033c0e5018600ec022855b00ea14e429b818500ce04ec153807f036a20aa033c37b017a0354005806705520adc03d80a100fd019e58d829f03a208ec1c9844106c101664b580228007004c00780870302032c1638cad0006008c2a8833514722c7c3864003808a16942d385a10006015e1da8022800705140cb80df02de03641948455008a030c0118bdd0772039412e855b00060354066829d0532034c005807d00ce090c158807f03060bec0c2810280071154194814502de03640cb80450752030c0118bdd0772016409f80e50ab6037c12e80330a46000c1bd839f00ae02542a282a30282298c03f832301ee11c45cf864682830aa407280c301be1154070807d031a03ac01d8b2304f61c7435980e302ae29b40ef84b902ee065204acbdd01ca152c1e38caf03962b340a3807d012e013a001c0c3008a03942ad825d0752008c1dc845501c214f429b81850a8a0a8c154810305f60bfc03f84b905760684047828900fa023404a899d020a1b0436386e7132a0bd4591820306fa000a081c34b0df61b0c36c8a6d050201f4531807e80b3011406f80e504ba01641cf8102827f011406f80e504ba189c3c881038a7a06140d4807f05f6040c5ae412d89d6047a094c44b0c2e1844114857f04e5004e0098022823f1984323826108c604b408e86830832112c1e88ca2823b0984096866108e625b40238ab68027004c0c040fd89da146a055c55d0e2233b442786a3161d013640d8ae1045a09f45c04013801e1684026808b010e02ac00986610c8e02e431680c1817601ce0848463078a002c38880b70872073458f8bc107422d9c1238a76809b004c2d0800f0cc2191c17c808701560134116831f04522ca403f806b00a20394088835d0ad207cc0fa82c500850146081845901860ebc05d404d88aa1684009800f0cc202ac32380b9010e0be406f807308961124061805b0622001408f8129025a036403f832d01fa0134072810308b201ac2ae8b2914b207a4028404d80fe17b40268a8507de0302026c0c308aa0384154804c81fb01fc06f832d0892016c08f844b018611542f680e1027e03f415182a9023a0136162807d031a02844e589bb0daa1b741fe868b13920bb422e8217070e013207ec07f0222071414b81e901fa2ca403e800700d504fe15382a1038a04765e380ea80e71684009800f0cc2021c03986170c361c442a189770a3a053c35e40738b42003c05586610026191c05c808700e6099c005811d029e05343aa411d8a3a04fc0a0875480e7168400780ab0cc2004c32380b9010e3274139860500e62edc0e68517144e2f3458f40b980ee11142ee86170c2208a42b48272802702ac043800f0b4202e422281810cc212f412286270982130c01185dd023a004c30b806b018609b4114822701ca02ec045807700ba1a6c1dd82591782017c23b807d0f820a6c003829500fd047603b85dd0aba2f7430a841304e503262ae8c5d15c102e600780b90a12142c2d080bb00ba))) (q (ReplayFast.packedGroup 6 0x4043ab8759132a0c14392849905fa07fc0c78257043d011e06f82fb00a1010638282bb01a100fe2b48048806f063418580670416045201aca770b75004e26481be800b008c05d8013000a007e2b0827480370a340d18626802718a4002862d0176037c065804500d60364009807f135e03940438d070045004e002862d017601ac06f80d907ee011400180870046004c072822f16f5004e5d68013106e32b2009c3b5085e01744b840058c520012008c07d01420ab43974005819618b40028045032e173c05d80870046037c00180c301b2003c19680e50ab6290c3b587690dce1d744d68599134607fc10182d509c6007a007c56317ba00dc1258034800b18b40008193008a037c00180c301b2022c05d818700d60fdc40f852701ca1d3c3ab89ad0eb6272404389a30f92008c0dd818d1482121c16a40018c52004400786510002065c1e4862d0896001425e801b08c6119429080b101de02cc2418a6708e60f4430d4011801e065c1e480110046000400783c9032e18b425e80c30ca2037c03f806b000603643e980e5002612b404380b90181004e2b48483097a09842318127066e14841b986030a91003e009800f141a008a007c629004618b406c800100fe037c009800f01760b5401f82a9010e0aac35380e4807f00c426c832d00fe0bec061803f0082206c594855d030a1204226832d05f60a045ae86d5049e26b422186148083000c02283f70c9e1e1c3c486d90ede0a043cc8a30807f00c426c832d05f6170c2db868d07ee193c3c386d9161a0a0a009c62d0026003c00080df00fe01ac06c8031065a02ec16a84d900821e1c3c686d90d121dec39480e500fa00fc0434041810e193c01185cd002b266c4b883b515ee035451c8a01050a034c02087d6802718b405d800105aa037c03f806b0026021c15582ad01ca01f40dd80228027003c0618087002603ec4b680cd159a10a41428143029e2f240118081142a02a2009c001001e00c404380d900fe037c01180130f0e1e3436c86890ef61ca40be40138002003c06f80d90062021c01184d9065a01fc32785cd0c52000c00987d30aa628a407240138062136406f80d9065a0bec070800301961f4c07281bb00fa04940ae8729021a1bec37f83170ea61b643a485e50245003e04384bd001e198405d8261078a00540238013136616dc05b812d0a35005613084bd027200141e5811f0162120a009c4bd0176118c04383c504c2003c31686610c52000402383a11366010c00a8373140e148406f80c3002601fc03580d9023a01543e984ad03620394088860b0c1e07d2023c4bd08c60984316866112da017c05883730746120c03984ac80370b5433084bd015e112c290816702c6120c15e84ad00ee10b409440118b6e12b40268022800b198425e8004801f021c25e80bb04c20f14231801112da017c1b9800b0152071c61b82430036003c0cf81828037021c05d8011097a118c4b68373078a017c00582610152071c61b8acd015a006c01ecaf70045006e341804b195d004605d8261097a118c04383c5000226cc0088b5100361464314805d09d6008c0e6806101d60a8c14f846d0079004605d8261010e0f144d98001097a118c1bd80970c5a004402384d501be011403f806b00fa036415682fb065a0a0c36d86d5141e25d44d686f90c9e0d2c2f885f30a4d011e658846e8023000404380bb04c20f144d9862d097a118c1bd80970036064c28c84d501be011403f806b00fa036415682fb065a0a0c36d86d5141e25d44d686f90c9e0d2c2f88526800b112c5898521024e1192000c005032e001400083c90ca2004200dc401034d001631480df000a021c346831f003601140488c0f01ca01ac12a80cb0216105a00dc0bb00b6021c0018005093a12f412a868d063e024403583b3181e039401880df00fa057426c806500fa00c406180fb0076156428087450ea61ab4076809714ad00160028173000a021c06f807d008e013c18f83210832037c043800500fa011c027826108c618ec00d404f809e01ac02280cb04c202d4231837b103e039407380d71851013e1fb8045000631945a880e50186156c521876d0d8626740c2812b0e460f5c3168075009e0362023c0050cc200460238158800b25cc02d80df006201f4002806d000a0114001808701be033c1fb801100d618b407a808501b2268c5bd878701ca1d4c52a8c2880db0c3c06c82f9008a0fdc1a686f7135a01ec4d14005800a02ec032c10900450016065803101be01f40ae80e100b6030c07d806d05f20c3c00280d907e60cb41a686f90dee1bfc37389ad0e9210cc16a84d905a2193c09285d905da043403281ff092901b605d80c700d6021c07d80c3019600c406f807d02ba000c070805b0c5a036416a80f5065a032404b806d01ca00ec2ac80ed0d561abc35486ad14121b9c3778695135a1bec3a2864f04a20fe421982770a4e1654101837f010501b60eb82b902220a7c151806d106e0fbc5e08022819303ec061807d00063104234829301ca0dec0c2803b0ab214ac3a787570eb226b44ca80e30c9e04cc0ee81db0045031e2db8465016a0f5c2ae802281670f2425e86510c8e120c0cb405b81be021c063805b01ca0ac403e840f01660ecc11680050d1a11aa02dc2a9010e031c073868d019202d4110805a819333f414740c78176) (q (ReplayFast.packedGroup 6 0x1dfc3b587690dde1d740298027135a2c942cb81ff09420292000c0050002001c0438089030a02ec0118045001e01ac0dc800b002200c40b6862905aa03d400183f7001a002419480c3039e01a42a18014801700140008007010e0adc007801b0cca0064005401b800e0014043862d01b202ec011802902da03d4314800d800e003c0dc806b000a00040438089030a000c1fb801b0c9d002e0038005004602ec0008319010e0adc00781b900d6022c0478a2d01860ed4332801d01e614342374005800e011400780e501c2000403f800b0a46003422a8023026a2834002807d01f6030c018816d0c5218b4157855b087a00ec00180cb07ee03642fa80c50eda1dac36c875d013a0c042cb820d07ea16ca006c0230116002c0038045001e039404380bb001a007c01886290006032c00980c30efe1dcc3a482d5093e0e9200fc00f0002007c0e0400d811601fc03e80a1001e0394157800b000e011405d800d006204f431480030196004c061855b087a1dfc01d876d0d5a18f44e180e8802702ec0438007162a0ed42b08ca9146e10b40838a04801b02ec045807f00fa028400780e5055e002c00380e1003e18a4316818d05aa000c06583f701b20034009849d00ae26ec39383030eb6141c27180f8801b003c07280c300760b5403f80a1055e038400082f90636003459d89bb0356061436d84a702ea2c243b0809f017e03e2009c0010176007c33280070072191a006c07f0142003c07282af00160be431f8af30e5d002e011800b00fa01ac03f8007008a003c072808701760034018816d0c52032c1fb85c101350036043800b00fa02ec007800114922bdc019400b80460034045807f00d6003c07282af0176064400381b9008a002c018816d0c520fdc00180cb0b822f6c00d80c30e9e1d644b8875b0dbe13543168599050202f4327400b800e021c00580ba801b01fc00780e500d6001c0dc80791351001e0008663010e008c003831901120adc00685b70aba06a432381fb03a900360008087000e0adc01180bb00560cec3888037004a004a003c023000204d4000807d004201ac003802f0045001e03e802105aa01ac03f800f01ca0abc0038031011600340c28b2900450086167807f000218a4001800f01ca02ec0168bdb0eb21b7c0718757132a1d3c366875b00460424061800701ea0b540c88031019617b40708349164a008403185d701f1001e03f80010c52032c043800f01ca008c05d8035027202540458033018612bc524807d000e01ac594855d016e07a40f086f480730894391403780020c6401580930672017408c4035800212f43328035090618fc0b487930a4201743078130806b12f4000846308ca12bc08986650c8e150418e822108461014078835b03d613ac0bd8682805b15640118109018500ae00082b701120c64331800f039e0d8413789cc804b000418c8663059a1ff42a7401380020adc044800f005608c40094021855e00ec18082370d9e1b443858505086e0db200dc39b0f0d003e05d80230042006c000808703a6003a010c00104e2021c01185691a0e009200dc02100d60004011808703a6341c00581bb0036000c0c980c3011601f406d807e804b0afc0dd80430f69006e00082cb063201c400d8ac0804318a40108087001e008a010c06b0c52075c06583f7000605b401880450002021c0118111057e341c0dd802513b6030c0c98043001228c40c2876d0ed607c43a9875d04d609942938597041e0dec1f0811700b100160008665097a2d442318225073a001200ec0010cca0d4c04482b701e62b043ef8169088d00660b580f2802f0004332831901120adc0d481b302d2046a009c1530fbd004613084bd00022b0404480b5081633d2005c3c504c212f4000862904fe051400581cd039e2f540088221133615042e48ab68023000413f8145078a002c0e68bd5039e098433280dd156e0a9a002c7230a81000631480050002004c008806f00450046002800105aa0f2406f80110026008c0458031093e136406580e10b6e2964316837b01b2115c1968727135a1a2c366864f0242113c2ec85d704ed004e00280010062022c009813d017611e4061803d010d004e00280310002022c16a849f09b201ac06f83c9010e008c05d801300fe20fc053807c8027001401884d900220f24000801300fa06ec3168098802700c4045849f01be0574051801d025e005c04b874306f6062c1f086ef022e159c1da848f146e04141ee40118c52008c00283f70792004c00887890ede02ec0428003008a037c52180e5001e021a009c00501960fdc0018001008a037c1e4806b00221e1c3c287890f161d4c3b78749010a2a0c072875d0b2e0f842cc808b006213f406185270a52096c0f285f506f60e040bc84110176045c0168451011a04f400c802109be056a008c045000a0fdc06f862d01b203d44d140058c52008c00880050002022c04386610c5a036405d8139031a01040dd807f01ca011c03585b70aba296424080368023008c31680d9000a032c04a80010116021c330801304f600d405d801100d616dc5948a590156191c11680fd02c20c8a008c1390186037c17d8047070e03940dd8010802718b416a80d90196000c000808b01be038404380050bda13e403f801300d600fc07280bb0272026401c80c3030e01f425384a50ab2) (ReplayFast.packedGroup 1 0xc0800f01c203940038045000a008c0438001002e0b54018816d09b218a4316800301960fdc00980d90186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h59 h60 h62 h63 h108 h122 h123 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3962,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,(R u70 Z1944 70),Z2887⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4036,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2246 u43 43) u60 60),Z3331⟩,⟨⟨(R Z578 u108 108),Z4105,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1486,Z2458,Z3619⟩,⟨(R u65 Z824 65),Z1701,Z2693,Z3880⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3983,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z437,(R Z4053 u43 43),Z437,Z437⟩,(R (R Z1371 u89 89) u123 123),Z2331,Z3417⟩,⟨⟨(R u6 Z647 6),(R Z4123 u43 43),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1526,(R Z2487 u108 108),Z3682⟩,⟨Z880,Z1742,Z2753,Z3907⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,(R u71 Z1148 71),Z2035,(R u125 Z3194 125)⟩,⟨⟨(R (R Z498 u27 27) u43 43),(R Z4070 u27 27),(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,Z1407,Z2369,Z3509⟩,⟨⟨(R u71 Z720 71),(R Z4141 u51 51),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1582 u127 127),Z2626,Z3758⟩,⟨Z929,Z1799,Z2796,Z3924⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4019,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1187,Z2161,Z3304⟩,⟨⟨Z534,(R Z4087 u60 60),Z534,Z534⟩,Z1426,(R u63 Z2396 63),Z3581⟩,⟨⟨Z769,(R Z4160 u62 62),Z769,Z769⟩,Z1635,Z2676,Z3806⟩,⟨Z977,Z1852,Z2844,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3968 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,(R u70 Z1950 70),Z2896⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4040,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1309,Z2285,Z3339⟩,⟨⟨Z587,Z4109,Z587,Z587⟩,(R Z1506 u62 62),Z2463,Z3641⟩,⟨Z849,Z1710,Z2698,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3987,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u71 Z2002 71),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z451,(R Z4057 u51 51),Z451,Z451⟩,Z1375,Z2340,Z3432⟩,⟨⟨(R u70 Z673 70),(R Z4127 u43 43),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R (R Z2563 u49 49) u58 58),Z3708⟩,⟨Z889,Z1746,Z2759,Z3911⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4005,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),Z2051,(R u63 (R u59 Z3216 59) 63)⟩,⟨⟨Z506,(R (R Z4074 u27 27) u60 60),Z506,Z506⟩,Z1411,Z2376,Z3515⟩,⟨⟨(R u71 Z727 71),(R Z4145 u62 62),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1587,(R (R Z2641 u113 113) u123 123),Z3762⟩,⟨Z937,Z1823,Z2802,(R Z3928 u51 51)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4023,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,(R (R Z2168 u105 105) u122 122),Z3308⟩,⟨⟨Z551,(R Z4092 u43 43),Z551,Z551⟩,Z1436,Z2412,Z3593⟩,⟨Z781,Z1639,Z2680,Z3826⟩,⟨Z985,(R Z1875 u5 5),(R Z2856 u127 127),(R Z3949 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3973 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),(R u7 Z1962 7),Z2906⟩,⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u89 89) u122 122),(R Z2300 u61 61),Z3373⟩,⟨⟨Z607,Z4114,Z607,Z607⟩,Z1516,Z2471,Z3651⟩,⟨Z860,Z1724,Z2704,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z2011,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z460,(R Z4061 u62 62),Z460,Z460⟩,Z1392,Z2358,Z3437⟩,⟨⟨(R u70 Z679 70),Z4132,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u63 Z1549 63),Z2579,Z3715⟩,⟨Z896,Z1777,(R Z2779 u62 62),Z3915⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4009 u60 60),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1168,Z2061,Z3264⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,Z1415,Z2380,Z3546⟩,⟨⟨Z739,(R Z4150 u60 60),Z739,Z739⟩,Z1612,(R (R Z2646 u113 113) u123 123),Z3776⟩,⟨Z947,Z1828,Z2810,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4027,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3314 u127 127)⟩,⟨⟨Z556,(R Z4096 u51 51),Z556,Z556⟩,(R Z1452 u61 61),Z2421,Z3602⟩,⟨Z789,(R (R Z1661 u41 41) u49 49),Z2684,Z3830⟩,⟨Z998,(R Z1903 u69 69),Z2863,Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u6 Z1073 6),(R u7 Z1977 7),Z2910⟩,⟨⟨Z425,Z4049,Z425,Z425⟩,Z1354,(R u125 Z2318 125),Z3380⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,Z1520,(R Z2483 u108 108),Z3656⟩,⟨Z873,Z1731,(R (R Z2722 u49 49) u61 61),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3996 u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),Z2023,(R u125 Z3187 125)⟩,⟨⟨Z469,(R Z4066 u27 27),Z469,Z469⟩,Z1403,Z2362,Z3491⟩,⟨⟨(R u7 Z703 7),Z4136,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1565,(R (R Z2589 u113 113) u122 122),Z3737⟩,⟨(R (R Z924 u27 27) u51 51),Z1786,Z2791,(R Z3919 u43 43)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,(R Z2139 u41 41),Z3284⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,Z1419,(R u63 Z2385 63),Z3566⟩,⟨⟨Z752,(R (R Z4155 u51 51) u60 60),Z752,Z752⟩,Z1620,Z2663,Z3783⟩,⟨Z973,Z1848,(R u63 Z2821 63),Z3940⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4032,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1215,Z2234,Z3319⟩,⟨⟨Z567,(R Z4100 u62 62),Z567,Z567⟩,Z1481,Z2435,Z3615⟩,⟨(R u1 Z798 1),(R (R Z1687 u105 105) u113 113),Z2688,Z3861⟩,⟨Z1002,(R u6 Z1920 6),Z2882,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u70 Z1946 70),Z2888⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4037,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2247 u43 43) u60 60),Z3333⟩,⟨⟨(R Z579 u108 108),Z4106,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1487,Z2459,Z3620⟩,⟨(R (R Z840 u89 89) u113 113),Z1704,Z2694,Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u71 Z1997 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,(R (R Z1372 u89 89) u123 123),Z2333,Z3422⟩,⟨⟨(R u6 Z651 6),(R Z4124 u43 43),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1528,Z2541,Z3683⟩,⟨Z882,Z1743,Z2754,Z3908⟩⟩,⟨⟨⟨Z189,Z4002,Z189,Z189⟩,(R u71 Z1150 71),Z2043,Z3198⟩,⟨⟨(R (R Z500 u27 27) u43 43),(R (R Z4071 u27 27) u51 51),(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1408,Z2371,Z3510⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1583 u127 127),Z2627,Z3759⟩,⟨Z931,Z1817,Z2797,Z3925⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4020,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1193,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3305⟩,⟨⟨Z537,(R Z4088 u62 62),Z537,Z537⟩,Z1427,(R u63 Z2398 63),Z3585⟩,⟨⟨Z772,(R Z4162 u60 60),Z772,Z772⟩,Z1636,Z2677,Z3808⟩,⟨Z978,Z1860,Z2845,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u70 Z1951 70),Z2897⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4041,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,Z2291,Z3341⟩,⟨⟨Z590,(R Z4110 u60 60),Z590,Z590⟩,Z1512,Z2464,Z3642⟩,⟨Z854,Z1718,Z2699,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u71 Z2003 71),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,Z1386,Z2342,Z3433⟩,⟨⟨(R u70 Z674 70),(R Z4128 u43 43),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1536,(R Z2564 u49 49),Z3710⟩,⟨Z892,Z1747,Z2760,Z3912⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4006,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),Z2054,(R u63 (R u59 Z3228 59) 63)⟩,⟨⟨Z507,(R (R Z4075 u27 27) u62 62),Z507,Z507⟩,Z1412,Z2377,Z3531⟩,⟨⟨(R u71 Z729 71),(R Z4147 u51 51),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1609,(R (R Z2642 u113 113) u123 123),Z3763⟩,⟨Z939,Z1824,Z2803,Z3929⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4024,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R (R Z2169 u108 108) u122 122),Z3309⟩,⟨⟨Z552,Z4093,Z552,Z552⟩,Z1442,Z2413,Z3594⟩,⟨Z784,Z1640,Z2681,Z3827⟩,⟨Z987,Z1880,(R Z2858 u127 127),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3974 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),(R u7 Z1965 7),Z2907⟩,⟨⟨(R u65 Z405 65),(R Z4045 u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2302 u41 41) u61 61),Z3375⟩,⟨⟨Z612,Z4115,Z612,Z612⟩,Z1517,Z2476,Z3652⟩,⟨Z863,Z1725,Z2710,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z2016,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z463,(R Z4063 u27 27),Z463,Z463⟩,(R (R Z1399 u27 27) u60 60),Z2359,Z3439⟩,⟨⟨Z686,Z4133,Z686,Z686⟩,(R u63 Z1550 63),Z2583,Z3725⟩,⟨Z897,Z1778,Z2780,Z3916⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4010 u60 60),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1170,Z2063,(R u63 Z3272 63)⟩,⟨⟨Z516,(R Z4080 u43 43),Z516,Z516⟩,Z1416,Z2381,Z3550⟩,⟨⟨Z746,(R Z4151 u62 62),Z746,Z746⟩,Z1613,Z2647,Z3778⟩,⟨Z948,Z1835,(R u63 Z2814 63),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3315 u127 127)⟩,⟨⟨Z559,Z4097,Z559,Z559⟩,(R (R Z1453 u25 25) u61 61),(R Z2432 u127 127),Z3606⟩,⟨Z790,(R u65 Z1670 65),Z2685,Z3831⟩,⟨Z999,Z1905,Z2866,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),Z1979,Z2911⟩,⟨⟨Z431,Z4050,Z431,Z431⟩,Z1356,(R Z2324 u105 105),Z3382⟩,⟨⟨(R Z627 u69 69),Z4119,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1522,(R Z2484 u108 108),Z3658⟩,⟨Z875,Z1733,(R (R Z2726 u49 49) u61 61),Z3904⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u71 Z1142 71),Z2025,(R u125 Z3188 125)⟩,⟨⟨Z472,(R (R Z4067 u27 27) u43 43),Z472,Z472⟩,Z1404,Z2366,Z3498⟩,⟨⟨(R u7 Z704 7),(R Z4137 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1566,(R (R Z2591 u113 113) u122 122),Z3739⟩,⟨Z925,Z1789,Z2792,(R Z3920 u43 43)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4016,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,(R (R Z2140 u41 41) u58 58),Z3301⟩,⟨⟨Z525,(R Z4084 u51 51),Z525,Z525⟩,Z1420,Z2386,Z3568⟩,⟨⟨Z755,(R (R Z4156 u51 51) u62 62),Z755,Z755⟩,Z1625,Z2666,Z3801⟩,⟨Z974,(R Z1849 u108 108),Z2833,Z3942⟩⟩,⟨⟨⟨Z315,(R Z4033 u27 27),Z315,Z315⟩,Z1269,Z2236,Z3320⟩,⟨⟨(R Z575 u108 108),Z4102,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1482,Z2449,Z3616⟩,⟨(R u1 Z804 1),Z1693,Z2690,Z3866⟩,⟨Z1003,(R u6 Z1921 6),Z2883,(R Z3959 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1031,(R u70 Z1947 70),Z2892⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4038 u43 43),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2276,Z3335⟩,⟨⟨Z580,(R Z4107 u51 51),Z580,Z580⟩,Z1492,Z2460,Z3625⟩,⟨Z845,Z1705,Z2695,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3985 u27 27),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R u71 Z1999 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z443,Z4055,Z443,Z443⟩,(R Z1373 u123 123),Z2334,Z3425⟩,⟨⟨(R u70 Z664 70),(R Z4125 u43 43),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1531,Z2560,Z3690⟩,⟨Z884,Z1744,Z2756,(R Z3909 u27 27)⟩⟩,⟨⟨⟨Z190,(R Z4003 u51 51),Z190,Z190⟩,(R u71 Z1152 71),Z2045,Z3200⟩,⟨⟨Z503,(R Z4072 u27 27),Z503,Z503⟩,Z1409,Z2372,Z3512⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1584 u127 127),Z2630,Z3760⟩,⟨Z933,Z1820,Z2800,Z3926⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4021,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3306⟩,⟨⟨Z549,Z4090,Z549,Z549⟩,Z1428,Z2409,Z3589⟩,⟨⟨Z775,(R Z4163 u62 62),Z775,Z775⟩,Z1637,Z2678,Z3817⟩,⟨Z979,Z1866,(R Z2853 u127 127),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z1952,Z2898⟩,⟨⟨Z368,(R Z4042 u51 51),Z368,Z368⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2297 u41 41) u61 61),Z3352⟩,⟨⟨Z596,(R Z4111 u62 62),Z596,Z596⟩,Z1513,Z2465,Z3644⟩,⟨Z856,Z1721,Z2700,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u71 Z2004 71),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,Z1387,Z2356,Z3434⟩,⟨⟨(R u70 Z676 70),(R (R Z4129 u43 43) u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u63 Z1538 63),(R (R Z2565 u49 49) u58 58),Z3712⟩,⟨Z894,(R (R Z1772 u43 43) u51 51),Z2765,Z3913⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4007,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,Z2059,(R u63 Z3231 63)⟩,⟨⟨Z510,Z4077,Z510,Z510⟩,Z1413,Z2378,Z3534⟩,⟨⟨(R u71 Z730 71),Z4148,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1610,(R (R Z2644 u113 113) u123 123),Z3764⟩,⟨Z942,Z1825,Z2806,Z3931⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4025,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z2214,Z3310⟩,⟨⟨Z553,Z4094,Z553,Z553⟩,(R (R Z1450 u25 25) u61 61),Z2415,Z3595⟩,⟨Z786,(R u1 Z1644 1),Z2682,Z3828⟩,⟨Z990,(R Z1900 u69 69),Z2859,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3975 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u7 Z1971 7),Z2908⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4046 u62 62),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1321 u122 122),Z2304,Z3376⟩,⟨⟨Z613,Z4116,Z613,Z613⟩,Z1518,Z2477,Z3653⟩,⟨Z870,Z1727,Z2716,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,Z2019,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z466,(R Z4064 u27 27),Z466,Z466⟩,(R (R Z1400 u27 27) u60 60),Z2360,Z3472⟩,⟨⟨(R u7 Z688 7),(R Z4134 u51 51),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1555 u27 27),Z2586,Z3733⟩,⟨Z898,Z1780,Z2784,Z3917⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4011 u62 62),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z2117,(R u63 Z3273 63)⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,Z1417,Z2382,Z3563⟩,⟨⟨Z749,(R Z4153 u51 51),Z749,Z749⟩,Z1616,Z2659,Z3780⟩,⟨Z950,Z1837,(R u63 Z2815 63),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4029 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R (R Z2221 u108 108) u123 123),Z3317⟩,⟨⟨Z561,Z4098,Z561,Z561⟩,(R (R Z1454 u25 25) u61 61),(R Z2433 u127 127),Z3613⟩,⟨Z792,(R u65 Z1673 65),Z2686,Z3832⟩,⟨Z1000,(R u6 Z1912 6),Z2880,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u71 Z1991 71),Z3096⟩,⟨⟨Z433,Z4051,Z433,Z433⟩,Z1365,Z2329,Z3384⟩,⟨⟨(R Z628 u69 69),(R Z4120 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1523,Z2485,Z3660⟩,⟨Z876,Z1736,(R u125 Z2728 125),Z3905⟩⟩,⟨⟨⟨Z164,Z3999,Z164,Z164⟩,(R u71 Z1144 71),Z2028,(R u125 Z3192 125)⟩,⟨⟨Z474,(R Z4068 u27 27),Z474,Z474⟩,Z1405,Z2367,Z3500⟩,⟨⟨(R u71 Z714 71),(R Z4138 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,(R (R Z2592 u113 113) u122 122),Z3741⟩,⟨Z926,Z1794,Z2793,Z3922⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4017 u27 27),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,(R (R Z2141 u41 41) u58 58),Z3302⟩,⟨⟨Z526,Z4085,Z526,Z526⟩,Z1421,(R u63 Z2390 63),Z3569⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,Z1629,Z2674,Z3803⟩,⟨Z975,(R Z1850 u108 108),Z2838,Z3943⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4034,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,Z2238,Z3321⟩,⟨⟨(R Z576 u108 108),(R Z4103 u43 43),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1483,Z2450,Z3617⟩,⟨(R (R Z814 u25 25) u49 49),Z1695,Z2691,Z3868⟩,⟨Z1004,(R u6 Z1925 6),Z2884,(R Z3960 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3967 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u70 Z1949 70),Z2893⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4039,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2278,Z3337⟩,⟨⟨Z584,Z4108,Z584,Z584⟩,Z1493,Z2461,Z3632⟩,⟨Z847,Z1707,Z2696,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3986 u27 27),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R u71 Z2000 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,(R (R Z1374 u89 89) u123 123),Z2336,Z3430⟩,⟨⟨(R u70 Z670 70),(R (R Z4126 u43 43) u51 51),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1533,(R (R Z2562 u49 49) u58 58),Z3707⟩,⟨Z886,Z1745,Z2757,(R Z3910 u27 27)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4004 u51 51),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),Z2049,(R Z3210 u122 122)⟩,⟨⟨Z504,(R Z4073 u27 27),Z504,Z504⟩,Z1410,Z2374,Z3514⟩,⟨⟨(R u71 Z726 71),(R Z4144 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1586 u127 127),Z2639,Z3761⟩,⟨Z935,Z1822,Z2801,(R Z3927 u51 51)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4022 u43 43),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3307⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,Z1430,Z2410,Z3591⟩,⟨⟨Z778,(R (R Z4165 u60 60) u62 62),Z778,Z778⟩,Z1638,Z2679,Z3823⟩,⟨Z981,Z1869,(R Z2854 u127 127),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),Z1958,Z2901⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2299 u41 41) u61 61),Z3372⟩,⟨⟨Z599,(R Z4113 u43 43),Z599,Z599⟩,Z1514,Z2469,Z3645⟩,⟨Z858,Z1722,Z2703,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z2005,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z457,(R Z4060 u60 60),Z457,Z457⟩,Z1389,Z2357,Z3436⟩,⟨⟨(R u70 Z677 70),(R (R Z4130 u43 43) u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u63 Z1543 63),(R (R Z2566 u49 49) u58 58),Z3713⟩,⟨Z895,Z1775,Z2766,Z3914⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4008,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2060,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1414,Z2379,Z3545⟩,⟨⟨(R u71 Z732 71),Z4149,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1611,(R Z2645 u123 123),Z3775⟩,⟨Z945,Z1826,(R u63 Z2808 63),Z3932⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4026 u51 51),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3313 u127 127)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,(R (R Z1451 u25 25) u61 61),Z2419,Z3596⟩,⟨Z787,(R u1 Z1647 1),Z2683,Z3829⟩,⟨Z992,(R Z1901 u69 69),Z2862,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3976 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u7 Z1973 7),Z2909⟩,⟨⟨Z421,(R Z4048 u27 27),Z421,Z421⟩,Z1353,(R u125 Z2305 125),Z3378⟩,⟨⟨Z618,(R Z4117 u51 51),Z618,Z618⟩,Z1519,(R Z2482 u108 108),Z3654⟩,⟨Z872,Z1730,(R (R Z2721 u49 49) u61 61),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2022,(R u125 Z3186 125)⟩,⟨⟨Z468,(R Z4065 u27 27),Z468,Z468⟩,Z1402,Z2361,Z3481⟩,⟨⟨(R u7 Z695 7),Z4135,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1561,(R (R Z2588 u113 113) u122 122),Z3735⟩,⟨Z899,Z1783,Z2790,Z3918⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4012 u62 62),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,(R (R Z2138 u41 41) u58 58),(R u63 Z3274 63)⟩,⟨⟨Z521,Z4082,Z521,Z521⟩,Z1418,Z2384,Z3564⟩,⟨⟨Z751,(R Z4154 u51 51),Z751,Z751⟩,Z1619,Z2660,Z3782⟩,⟨Z951,(R Z1847 u108 108),(R u63 Z2820 63),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4030 u62 62),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨⟨Z565,(R Z4099 u60 60),Z565,Z565⟩,(R Z1475 u89 89),(R Z2434 u127 127),Z3614⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2687,Z3854⟩,⟨Z1001,(R u6 Z1915 6),Z2881,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,(R u71 Z1993 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z434,Z4052,Z434,Z434⟩,(R (R Z1370 u89 89) u123 123),Z2330,Z3385⟩,⟨⟨Z633,(R Z4121 u62 62),Z633,Z633⟩,Z1525,(R Z2486 u108 108),Z3663⟩,⟨Z878,Z1741,(R Z2749 u113 113),Z3906⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,(R u71 Z1146 71),Z2034,(R u125 Z3193 125)⟩,⟨⟨Z475,(R Z4069 u27 27),Z475,Z475⟩,Z1406,Z2368,Z3508⟩,⟨⟨(R u71 Z717 71),Z4140,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,(R Z2593 u122 122),Z3756⟩,⟨Z928,Z1795,Z2794,Z3923⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4018,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1186,(R (R Z2142 u41 41) u58 58),Z3303⟩,⟨⟨Z527,Z4086,Z527,Z527⟩,Z1422,(R u63 Z2392 63),Z3570⟩,⟨⟨Z760,(R Z4159 u60 60),Z760,Z760⟩,Z1634,Z2675,Z3805⟩,⟨Z976,(R Z1851 u108 108),Z2839,Z3944⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4035,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1290 u25 25),Z2241,Z3322⟩,⟨⟨(R Z577 u108 108),Z4104,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1484,Z2456,Z3618⟩,⟨(R u65 Z821 65),Z1696,Z2692,Z3875⟩,⟨Z1013,(R u70 Z1938 70),Z2885,Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
