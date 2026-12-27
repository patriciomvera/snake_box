import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1859795) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 12886007872) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 9298167940976811344028)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 16107864148) (lf 105015642841239) (lf 105015642841239)) (lf 7315529805) (lf 1876195)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 121510330785941) (lf 131407411765419))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 10201735192) (lf 12416524453) (lf 12416524453)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 1220629) (lf 9482770506747171700960) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1630279) (lf 123710025162959)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772715033) (lf 138553095848026) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 15369789637)) (node (node (lf 123708011454623) (lf 3391869) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504349) (lf 119311441649815) (lf 132507057873101))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 1966225) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 53332555817037)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (lf 12101460469257547055112) (lf 9371954918370892693662)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297269) (lf 16644964472) (lf 136901614297269) (lf 136901614297269)) (lf 12396576851988690042896) (lf 1974501)) (node (node (lf 12013838499) (lf 10201636888) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 66526963769431) (lf 9298240007367613317292))) (node (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 125354526933016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 138551351017536) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 141302345490649)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (lf 7084382990303170461848) (lf 14295916739) (lf 16712081577)) (node (node (lf 99517145063587) (lf 15704563818) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 119311441764553) (lf 16040943791)))) (node (node (node (node (lf 1597573) (lf 1040505) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 14362402902) (lf 11745419427) (lf 11745419427)) (lf 105015911309487) (lf 8265118743802991411352)) (node (node (lf 1812111379) (lf 141304358904001) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 1826911)) (node (node (lf 119309428007061) (lf 3522857) (lf 119309428007061) (lf 119309428007061)) (node (lf 855785096552530070) (lf 119861129461846) (lf 855785096552530070) (lf 855785096552530070)) (lf 13758980293) (lf 1925347)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 121510330671253) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 68726792364093) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 96718788228421268288241712) (lf 121510733373595)) (node (node (lf 29139004497941) (lf 9482761497348356702400) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 119858981978166) (lf 106114751766697) (lf 106114751766697)) (lf 13490512067) (lf 140202833862815)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 16107962464) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 15369543845)) (node (node (lf 123708011454617) (lf 3506557) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 122609976533143) (lf 130307900350637))) (node (node (node (lf 1417361) (lf 8658083951) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 51133398294557)) (node (node (lf 7822230218758660702340) (lf 3244301) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 16107651130) (lf 12550824083) (lf 12550824083)) (lf 13490512009) (lf 53332689952801)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 101717107875993) (lf 139654620758136) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743) (lf 2040049)) (node (node (lf 15235080355) (lf 12214902838) (lf 15235080355) (lf 15235080355)) (lf 106115557138589) (lf 66526426882073) (lf 1648378493627121710))) (node (node (node (lf 1433735) (lf 70927023841345) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 121510733455517)) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571348) (lf 119860189937736) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (lf 9150449853405299277976) (lf 14430134419) (lf 1925227)) (node (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 136904298930391) (lf 17114718383)))) (node (node (node (node (lf 1335443) (lf 1040439) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 15704580202) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 1794139)) (node (node (lf 12013707411) (lf 141304224751809) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 53332690001951)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 16107880534) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 15772442787)) (node (node (lf 35736342732825) (lf 3424633) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 972894631594852500) (lf 68726792478821))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228420168508112928) (lf 120410684874907)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7084346957107568115856) (lf 16107618358) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 16107995236) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 1859783)) (node (node (lf 8265006124671624741008) (lf 3408255) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570810925) (lf 999917878962077846) (lf 139104396091597))) (node (node (node (lf 1679493) (lf 141304358887647) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 100065759117336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 30238247673875) (lf 3162383) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387141674337476628) (lf 109964048269376) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7969930299079227113608) (lf 106390194929471084095537184)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 132506252353737) (lf 2039977)) (node (node (lf 1351717) (lf 14228168788) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 66526426865737) (lf 132507192090799))) (node (node (node (lf 1695919) (lf 70926889590881) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 139103322218709)) (node (node (lf 1253401) (lf 3522841) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 141302345441441)) (node (node (lf 86441664369572614550798358) (lf 3375461) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1414164371881812010) (lf 1744981) (lf 1630363545496281162)) (node (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 136903762043033) (lf 16175194321)))) (node (node (node (node (lf 1089541) (lf 8658034745) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 16644104312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9371810785588751548590) (lf 12765570287955624935450)) (node (node (lf 14161207443) (lf 141303956250849) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 123159932829786) (lf 66524279136309) (lf 66524279136309)) (lf 15906611405) (lf 195720318328868)) (node (node (lf 87045020344130017658339344) (lf 3539321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026805) (lf 122610110882003) (lf 68726792429613))) (node (node (node (lf 1630343) (lf 141304224522429) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 15033573472) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 990912328639266970)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 105565599039546) (lf 12282405043) (lf 12282405043)) (lf 7896134315035445444742) (lf 9371954918371161194702)) (node (node (lf 837756402579759250) (lf 3424579) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 16108044394) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 1630375)) (node (node (lf 2886000675) (lf 1106053) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 48934106603593) (lf 9298240007368016167116))) (node (node (node (lf 918828892453732484) (lf 140754603065566) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 118207768879251) (lf 3326223) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447603) (lf 125357211287616) (lf 103916265447603) (lf 103916265447603)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 8855446076609906933904) (lf 16175112361)) (node (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 53332287234073) (lf 140203907735759))) (node (node (node (lf 401425) (lf 141304359002361) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 84628054252200188107194376) (lf 3211553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 14966595743) (lf 3506533) (lf 14966595743) (lf 14966595743)) (lf 1414164371814563866) (lf 1531272257522401300) (lf 131407546245291)) (node (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 136903762026697) (lf 141303419347153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1859763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 13422878792) (lf 11745435815) (lf 11745435815)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 1712273) (lf 141304358969569) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 101715631349911) (lf 3408169) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (lf 7315497029) (lf 15772459235)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510599237829) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 16711884985) (lf 1122437) (lf 1122437)) (node (lf 11342749833) (lf 11275477032) (lf 11342749833) (lf 11342749833)) (lf 1581121) (lf 122610379350171)) (node (node (lf 29138736029715) (lf 9482770506747171569856) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (lf 43435608825923) (lf 140202833862871)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 139652607492186) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 130307497681093)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 122609976631495) (lf 132507057873069))) (node (node (node (lf 7379454313395251101828) (lf 139104060407996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (lf 12101460473106039095304) (lf 9371950412022486253726)) (node (node (lf 4093878299) (lf 3490121) (lf 4093878299) (lf 4093878299)) (node (lf 106115288719529) (lf 16913399932) (lf 106115288719529) (lf 106115288719529)) (lf 12396644407632502292496) (lf 2040037)) (node (node (lf 15235063971) (lf 11275378728) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 53332287348761) (lf 1957999))) (node (node (node (lf 1433745) (lf 2105473) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 16107372568) (lf 11879686315) (lf 11879686315)) (lf 14161584323) (lf 123709890977949)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 139650862661696) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 123710025179297)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433594024) (lf 14295916691) (lf 16174882985)) (node (node (lf 125905424130211) (lf 1966085) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 136903762043093) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 991319) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 14630838362) (lf 12282290339) (lf 12282290339)) (lf 105015911309471) (lf 9150562459341049888920)) (node (node (lf 1812127763) (lf 141304358772929) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 119309428007049) (lf 3309867) (lf 119309428007049) (lf 119309428007049)) (node (lf 828762948696850582) (lf 123159664394326) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738507) (lf 1859779)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 990910679573217476) (lf 1062978719843958954))) (node (node (node (lf 73735) (lf 1711438235534458972) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 12483436602) (lf 58826892337187) (lf 58826892337187)) (lf 96718788228421268288241696) (lf 122610245066955)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 123157516910646) (lf 132503030833321) (lf 132503030833321)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 136354475212896) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 130307497435301)) (node (node (lf 7084274890716363292816) (lf 3539325) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311925) (lf 999917878962176198) (lf 139104127639757))) (node (node (node (lf 1679505) (lf 8523735103) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 53332555767885)) (node (node (lf 7822230220957683957892) (lf 3260685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 136351925076026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027399365) (lf 53332555735073)) (node (node (lf 4093878293) (lf 3375445) (lf 4093878293) (lf 4093878293)) (node (lf 136901614297257) (lf 139654889193596) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 1974473)) (node (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 53332287332425) (lf 16175194347))) (node (node (node (lf 1695879) (lf 70927023808609) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 139103053766861)) (node (node (lf 7896026202252887867526) (lf 3424537) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 828761849185206420) (lf 123158724870216) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 123709890896033)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 14698569923) (lf 61030211084363)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 123709622509721) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597587) (lf 712759) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1966087) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833775) (lf 51133398212635)) (node (node (lf 14161191059) (lf 141304224686305) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 69825498701903)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 136353804124246) (lf 35737953558581) (lf 35737953558581)) (lf 15906513101) (lf 1876069)) (node (node (lf 53328528777241) (lf 3449251) (lf 53328528777241) (lf 53328528777241)) (lf 846779546229620890) (lf 990909030104334484) (lf 59930565189709))) (node (node (node (lf 1122439) (lf 14020102025498287898684) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 999920078253867210)) (node (node (lf 83418980840616371454885892) (lf 3227907) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855234388183685070992) (lf 136351656640566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893165251) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3506497) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953443865) (lf 136354743648356) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 1859751)) (node (node (lf 8265006124671490523280) (lf 3441023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570810909) (lf 999917328870719638) (lf 139104396091565))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 84023517546404981246148614) (lf 3211535) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387139475112755220) (lf 116561118134336) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1663051) (lf 106390194929471084095471648)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 8265082710607389065360) (lf 1646761)) (node (node (lf 24741763391523) (lf 14362001413) (lf 24741763391523) (lf 24741763391523)) (lf 139100905971869) (lf 48933972287513) (lf 17114734831))) (node (node (node (lf 927837191354318982) (lf 70926889590849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 123709890928797)) (node (node (lf 84628054252200188107210772) (lf 3277083) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015777091763) (lf 138551887888456) (lf 105015777091763) (lf 105015777091763)) (lf 1053962173398221003) (lf 141302345375905)) (node (node (lf 10805829787) (lf 3391845) (lf 10805829787) (lf 10805829787)) (lf 1414164371881811994) (lf 51132995510293) (lf 1630363545496281130)) (node (node (lf 8412490009117514285188) (lf 1187975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 123709622493385) (lf 16175194289)))) (node (node (node (node (lf 73733) (lf 1693423836756377656) (lf 73733) (lf 73733)) (node (lf 10920724719606218129416) (lf 16912539772) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371810785588751548574) (lf 1558296054712582170)) (node (node (lf 12013756563) (lf 141303956250817) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 50029859676187) (lf 3473717) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953558569) (lf 125358956118106) (lf 35737953558569) (lf 35737953558569)) (lf 8707854109071898132676) (lf 195719848296484)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026797) (lf 119311441748119) (lf 13429720636300764741676))) (node (node (node (lf 40134926082057) (lf 139104127525053) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 999919527894007962)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 109963645616186) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 136355146301546) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 15235342503)) (node (node (lf 1306066984232058915) (lf 1187845) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472891) (lf 66526426882133) (lf 9298240007368016167084))) (node (node (node (lf 385055) (lf 140754603065534) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995733) (lf 128655746220096) (lf 103915996995733) (lf 103915996995733)) (lf 12175328513094859710530) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 8855446076609772716176) (lf 16711983305)) (node (node (lf 55528357437477) (lf 15033475168) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 66526963769369) (lf 140203907735727))) (node (node (node (lf 663569) (lf 141304359002353) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 3391779) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 10671579287) (lf 3539301) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 1531274456545656852) (lf 130307900334251)) (node (node (lf 10846928735012479320070) (lf 12214255623) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691405471) (lf 119311307448473) (lf 17248952529))))) (node (node (node (node (node (lf 1204357) (lf 1728691) (lf 1204357) (lf 1204357)) (node (lf 12282306727) (lf 14228185172) (lf 12282306727) (lf 12282306727)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 1204243) (lf 141304358969537) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 88520954912905) (lf 3424553) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 138552693194836) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 15369789635)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 121510599237781) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 140754200232120) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 12080783412) (lf 12416524425) (lf 12416524425)) (lf 70922862583857) (lf 121510733439179)) (node (node (lf 46730922074131) (lf 9482770506746634698944) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (lf 12027664488512300269574) (lf 123710025162911)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136281) (lf 125359358771296) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 15906676933)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 122609976631447) (lf 139104127639781))) (node (node (node (lf 9887797121271134814212) (lf 1153060608667254972) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 106115557105825) (lf 53332555816989)) (node (node (lf 6641530511650192507012) (lf 3178765) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (lf 12101460473106039078920) (lf 1843297)) (node (node (lf 6241361947) (lf 3162443) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719513) (lf 17047617662) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573325) (lf 1876169)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 66526426882121) (lf 69826438324303))) (node (node (node (lf 1695889) (lf 70927023841401) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 136349643374616) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 121510733455565)) (node (node (lf 118209782210711) (lf 3227927) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 129207314784459) (lf 123710025113761)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 14698602707) (lf 16711753897)) (node (node (lf 99517413499043) (lf 1966213) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 119311441764505) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 991287) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 15033491552) (lf 12282355879) (lf 12282355879)) (lf 140200551866551) (lf 9150593986187843141784)) (node (node (lf 10134659219) (lf 141304224751857) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 6789122479188201341064) (lf 3457325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 125358687682646) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 1859747)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221098) (lf 8117540287063797563540) (lf 1071985919098699946))) (node (node (node (lf 188423) (lf 1711438235534458940) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 12886089792) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288176160) (lf 122610245066907)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 125356540198966) (lf 132504104607917) (lf 132504104607917)) (lf 13893181639) (lf 140202699612375)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638497305) (lf 138553498501216) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 1062975421309026468)) (node (node (lf 8264866511433774596240) (lf 3359103) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311917) (lf 999917878962176150) (lf 139104127639725))) (node (node (node (lf 1286277) (lf 8523604031) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 92369177608216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 68725987057749)) (node (node (lf 7822230220957885309060) (lf 3293453) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 14564270277) (lf 70925010214945)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 132505178579145) (lf 1974441)) (node (node (lf 15235113123) (lf 12885991488) (lf 15235113123) (lf 15235113123)) (lf 139101174472877) (lf 66526963769429) (lf 140203907735787))) (node (node (node (lf 1433759) (lf 70927023808577) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 100066832859176) (lf 12685025453) (lf 12685025453)) (lf 14161633475) (lf 139103053766813)) (node (node (lf 7896026205551489900678) (lf 3473689) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846776247694688404) (lf 128656283091016) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 141302345474209)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 14698569875) (lf 61030211084331)) (node (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956079) (lf 136903762043081) (lf 16175194349)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 1966215) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551833759) (lf 1558297154291458122)) (node (node (lf 10403111059) (lf 141304224686273) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (lf 14832738501) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3473785) (lf 53330676293661) (lf 53330676293661)) (lf 855786745484361882) (lf 990910679573102740) (lf 59930565189677))) (node (node (node (lf 1237127) (lf 141304224653533) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744829) (lf 999920078253867162)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 138550679928886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14430036163) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023593) (lf 138553766936676) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 1958087)) (node (node (lf 1335331) (lf 3506559) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 1777753) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 141304358756543) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 105563317338136) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387141674136010772) (lf 117660629778496) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 58829979623499) (lf 106390194929471083827036192)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 8855378520966094717072) (lf 16712081637)) (node (node (lf 55528088969251) (lf 14362386518) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 66526426865689) (lf 16175194319))) (node (node (node (lf 1187857) (lf 70926889394241) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 84628054252196339615170568) (lf 3522847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957927) (lf 139651399532616) (lf 101717107957927) (lf 101717107957927)) (lf 1053962173263995074) (lf 9445746397716005191888)) (node (node (lf 10805829783) (lf 3424613) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 1531274456747122756) (lf 1630363545428901930)) (node (node (lf 8412526037914533249156) (lf 10201653272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 136904298930389) (lf 17248952557)))) (node (node (node (node (lf 172037) (lf 17249018073) (lf 172037) (lf 172037)) (node (lf 11342766217) (lf 17046683655) (lf 11342766217) (lf 11342766217)) (lf 9371810785588751483038) (lf 1558297154224209946)) (node (node (lf 14161240211) (lf 141303956119745) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 139650057355316) (lf 35737416605737) (lf 35737416605737)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 32437539397651) (lf 3506485) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558553) (lf 16107913306) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 1603340847750348836)) (node (node (lf 106113677910169) (lf 3219847) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 122610110881991) (lf 132507057873125))) (node (node (node (lf 110512261243017) (lf 140754468831452) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 15704662122) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 1810525)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (lf 48933703852101) (lf 9371954918371161194654)) (node (node (lf 981886983952629915) (lf 3408201) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107974313) (lf 138554169589866) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 16040648871)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 48934106603545) (lf 8855504637150434525356))) (node (node (node (lf 647199) (lf 140754602934462) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 1450199766641705027) (lf 123709890978005)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 16107700288) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 14430150867) (lf 16711983273)) (node (node (lf 55528894308389) (lf 15301640197) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 66526426767385) (lf 17114718443))) (node (node (node (lf 1187977) (lf 141304359002337) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 16107503656) (lf 3288719399) (lf 3288719399)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 84122774184073) (lf 3506467) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 9445746397715736690848)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 12544200349672429617172) (lf 130307900137643)) (node (node (lf 100616656707747) (lf 12214919222) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 136903762026649) (lf 17248952497))))) (node (node (node (node (node (lf 1335429) (lf 15168323762) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 14362001415) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 9150593986187843240136)) (node (node (lf 1543675923) (lf 141304358904033) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 119307817394325) (lf 3457321) (lf 119307817394325) (lf 119307817394325)) (node (lf 855785096552530086) (lf 139652204838996) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432139) (lf 15369789603)) (node (node (lf 8191210140627843104918) (lf 3162479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 119311307415701) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 70922862469153) (lf 121510733439131)) (node (node (lf 46732801122323) (lf 9482770504547611443392) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 117659958689846) (lf 132504104607919) (lf 132504104607919)) (lf 118210990497987) (lf 140202833862863)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542185) (lf 128657893703776) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 15906676901)) (node (node (lf 123708011454621) (lf 3473789) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 118211661586583) (lf 130307900350669))) (node (node (node (lf 1286289) (lf 2089087) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 16912621692) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 3195149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (lf 13490512069) (lf 70925010329681)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184567) (lf 138555109113976) (lf 136902151184567) (lf 136902151184567)) (lf 123709085573321) (lf 1876137)) (node (node (lf 12013854883) (lf 12214255621) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 48934106505241) (lf 69826438324271))) (node (node (node (lf 1302663) (lf 70927023841377) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 6715326495144419672198) (lf 3277079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163571364) (lf 117661166649416) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 2214846491) (lf 3375457) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 14430134467) (lf 1117024664285675688)) (node (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 123709622509769) (lf 17114718415)))) (node (node (node (node (lf 1597575) (lf 1040471) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 9150593986187708924056)) (node (node (lf 10403094675) (lf 141304224751841) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 69825498701911)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 128657222615126) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027432133) (lf 15772442819)) (node (node (lf 53330676293663) (lf 3408249) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844221082) (lf 990910679573217428) (lf 1941613))) (node (node (node (lf 319495) (lf 1711438235534327868) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268019740704) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 128655075131446) (lf 132504104607913) (lf 132504104607913)) (lf 14430052551) (lf 122610245099679)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 1958115)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 972895731106496662) (lf 139104396091621))) (node (node (node (lf 1417349) (lf 14093889002892771967038) (lf 1417349) (lf 1417349)) (node (lf 1053944578930204834) (lf 98966247473176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 53332555767837)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476644) (lf 139650460008506) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 13490495625) (lf 106390194929471084095537232)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 132506252353741) (lf 2040009)) (node (node (lf 8338730055520019054755) (lf 13422862408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472861) (lf 53332287332377) (lf 132507192090831))) (node (node (node (lf 1695903) (lf 70927023611969) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 123709890928845)) (node (node (lf 7896026205551422750854) (lf 3490073) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163456660) (lf 16107765832) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 141302345441489)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 33539064422427) (lf 8043744303020015894674) (lf 59930564976683)) (node (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956063) (lf 119311441666201) (lf 17248952559)))) (node (node (node (node (lf 873787397950718084) (lf 8658034777) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 16643981319) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7084410014100092207262) (lf 1558297154291458074)) (node (node (lf 12013723795) (lf 141304224555201) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 16107601972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 139652339056726) (lf 31339772813337) (lf 31339772813337)) (lf 15906480325) (lf 195720318328900)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 1761367) (lf 68726792429645))) (node (node (node (lf 1368199) (lf 141304224653501) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497287824) (lf 139650191573046) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14430101703) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023577) (lf 139653278580836) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 1958055)) (node (node (lf 2617548835) (lf 3539327) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 53332287348821) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 140203773386943) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 68725718556701)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608667668) (lf 123158187999296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 106390194929469984315408416)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 8855446076609906966672) (lf 16175112393)) (node (node (lf 55528894275619) (lf 14630469637) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 66526963769417) (lf 16175194287))) (node (node (node (lf 270353) (lf 70926620958785) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 84628054252200188107210760) (lf 3178785) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107957911) (lf 117661971955796) (lf 101717107957911) (lf 101717107957911)) (lf 1053962173398212802) (lf 8302034753247350751392)) (node (node (lf 12819112095) (lf 3457381) (lf 12819112095) (lf 12819112095)) (lf 1414163272302936090) (lf 1531274456747122708) (lf 131407546245323)) (node (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405495) (lf 123709622493337) (lf 16175177905)))) (node (node (node (node (lf 303109) (lf 17249018041) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 17046757502) (lf 11879653541) (lf 11879653541)) (lf 9371810785588483047582) (lf 122610379350227)) (node (node (lf 7748434236364146507923) (lf 141303419248833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 102266795671606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 136354072559706) (lf 66524816023607) (lf 66524816023607)) (lf 5436465227) (lf 1603340847750348836)) (node (node (lf 123705863954585) (lf 3375485) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 122610110881943) (lf 139104396091627))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 1966097) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 53332555817045)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 139653681234026) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 130857051930790)) (node (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 53332287348809) (lf 9298226494919463764140))) (node (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 123155503644696) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 136352327729216) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3539291) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 14698586323) (lf 16712081609)) (node (node (lf 55528894341157) (lf 15301910628) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 123709622509781) (lf 16040943823))) (node (node (node (lf 1319057) (lf 141304359002305) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 101715094462613) (lf 3211559) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 128657088397396) (lf 105015642841255) (lf 105015642841255)) (lf 6241787981) (lf 9445746396616225063072)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 119311307530437) (lf 131407411962059)) (node (node (lf 11342766243) (lf 12483354682) (lf 11342766243) (lf 11342766243)) (lf 106115691372719) (lf 136904298930377) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f45188cf5198a0e5c51788310bce193451c4cfd8bde17945178cc5146133ce6788a45129a16d46798a210bde17945178a31090233f4050857899fb01fc03e810d01be3322679cce1144633c452281dd144a25cc4a681d10b6a28f419c8cf30bbe28e467e839707960f0467b8a2d145602840cb887705d6206c15c8991145222ec1f18931085533f61738cf98572332267bc397079633dc5164cf381e2077451281d503b607445188cf5072e0f2c5168cfb19f227cc4df80a119e60bac22b82bd057e005a67dc79309061c5a67cc5b519ee28e42f38a2f090215e267bc339032e21dc40d8991132e22ec45f893111de10c410980f899eb011c4df82e705de0afc0634cf393e226ec03a80a501562de2678c749148132de040807f0ca620ac418886310ea32da677c5ed0bc628bc2408a30933b000c47f88af933a22ba676c19511a7234c02f4ceb84b609642184cb9810201fc1958319197228b2674c0a905a1339e1cc842a99cb0cac1cc82ce99c721ec5204ce18e9a290266fca4b19bb290466dc7d30ffd3366462804499af32cc5224cd583ba2eea669c403199133462f08cba999f20bc666c9a5117624641684ccb911229025b1cb63132133264068a289933081464c4cc7815a15da662c4810e2d330e5228cc19012292c65fc887148132f64058a4496fb22b45be4cbb901628d265cccb1145132de1cb8455145932d64cb8bdf0aed32ce4048a4a9963100c2294caf875621cc4174cad815a0b42655c717195325dc2ba4c098aca3022653c22d0462185c30a811f0246136426a8b78994b2f4c38c4ca3815a077419682d2928b266c4a243d988c2142424e43d787b2014c1eb4ca1837a0bf41754c9f8abe18d25fec895193a2f8c3d88bfc993b210441f867b1899326e04b80e697c70f3c5f14c9986860c1a64acc95192f19d43da883c992b300c41e883f0cee2f8a649cba309dd324628c80590cee1efa647c515092d323628a849c991701fc0418a35147217a437e4c898fa62902642cc810f6a1edc6424c8799021ecc3d88c85970a0164641c3cf1081320641e883f079a2e1263fc32d007603e263ec5650c7618cc2d980950cda04e25c2c66d170931ee20287db10bd31e6201885c98ef180437e4c7587960ba25fac5e517e931ce35086f4984b057428c8c2498e30abc2264c6f83fa0c2a4a0c98b128131b6105830a98d7128439f4c6990362f544c74c678f9a2eb2632c359104915162a2851a98271c0c403434f869e304a631c2bb076a0b9a46cc34f055e112a45bc05f116e2362630c3a306e5317e4018786985715946154c5d929a268c4b44c5b826e0e5262cc3cb1081315e4cc82171213230448449059326241262ac18518a70a4420e4c51989220ba627cbdb177531363d88c249897100c5f94c4996c22462623cb61129d303e1fb8c0e988b0b04206838e98871c6c620cc27120530fe35a8c3d8fce216261dc3a3179d30e61028be0986f0a440394c35917625aa619c341104930c6616892e985f0d4c4124c2d9346245a615c6990b5930a649e8c27934625ca612c7b300b1308e4cb8c2192de23ba60fc4af0b613076247858a983722ec4c84c1985760e3a60bc2c107760e3a60ac3cb0676113a609c2af08a530461e0838e981f0b041844c0d892a0162605c2b906820c22483c39f105d22f645e890698131aac603c4eb0c753016244858a98071edc02c4c018fa6216a5ffc4b50b652ff633c883c97f7263c5fcc9a313412fde2f1882497eb15742d74bf385720cec1844bf186862fbe201830c97db15742ef86a30b592fae35785b297d3177c2d64be78abe197431a491f9182247a5f2c7d310b12f8e1e6805897c30ae419e830a97bf22fc4a94bdd912220925edc57912ef25dc4c5895097b30b4c4a98bd792de24725eac9a312992f4e5c6891a935b26bc4d64bd18d5a16ca5e7c643105d248616282c3002d230e4618920979b0cec1854bcb803e00741694bc9868e20925e3c4af1785250e45f8942978b1e9441f493b931a24ea5e1c55d0bc216ba5cbcb97122d2f061e58454977f0ae41a0830a977b0e8c1674bbb89021c6a5dcc8830c0620925dbc3c700b12e8e2858ba2976b15742f185ac975f14d45d74bb38fd214d40394bb1848e1e323b8c7910ee125f64cf89af12f92ebe14a8072975b220442c4bab8e1a005a5d4c3ab10d220b25d3c24107292e9628686389747143441e4ba1900a0e0431a4b9f846e0e425cec707100d2e6e3ec8b9990f621625cbc9a3131d2da65b48002972b02842bb4b9388221adc4304b9182c60e3a5c7c1370c692e3645e8976971716d42d58b4e97131c244034b87917225342bb4b778006077c5bb4b858cd601625c1c3c516e92e0616382c9002d2dfe3c3878d04ea143402c48d391a6231e02288b19162231a5bec8ab00052dee38784ed0f152de60018b77808a22ac4cd88c496eb1eb43d5805896e713ac358863296e30eac4164b6f895e16aa5b6c48115d52dae273847096d3017c457899d11a52d9e469805e96cb0464050809e96c720ac5b0c8bb13492d7e23284610f092d7606f85ae96b71cec1874b5983c20baa5abc0c10b212d565508b53866a29b25a8cb511616175c5734b518b8217145754b4f969e2d4457b85c115f52d462e685bb16152d3e5818b130b6e2caa5a6c025011e054c09c806100b1) (ReplayFast.packedGroup 6 0x1fc43f8cb09a670b041c64991814234da4b9c0bd05d922ee03f807d06220c7c19b8a291442037c2f281148e3b011c02586a30d5a1a0c38e8d3a9173037c5fa471d9a7e011c02586a30d5a1a0c43d8d131a6628e42ae86890c7a1e3c41d87af14761d24522871d101a28a43e9874b0e9a216c5178a230806175c51683351036263c4c888b9117625cc4b587190e2e1b440ee8473032e28942c880c114411c762da85e501a21c745104d3f808e012c35186ad0d0621ec51c8d3b107633d469ec08100fe203443b8a29145a100c2284d3b90f634e6041808119b534de23985909a6b077438c4d338096011c68d8d310d461ab433f4d31949634b66968a409a5f17c46324d2d901233d2695c5cf1a53065c3684d27815a0b4a692c1dd059e2f4c5dd4d2381be0d1408a4d218e121e1268fc08100fe0c4418f8bc11459347606f8114997b33c465e4d1b997633ba68cc9690da12eae4f989bf0e162eaa68bc07f00fa0c4419b8115144130d661a899085af077416b4d1585d22892689c08301021f343cf87fe9a2312042ba4cfd8c7a1bea66fc56d027117fe333863287cf03442da80a107ce28842ff8a3119fa181466f4cfd81a20f9c51085ff146202842da8cbd146a17bc66fca2f0902313a48bc397108517fe2fe85e5197629121f3c0d10b6a0f9c48b85ff19be33be6788a4499bf291c02580490e261efc041808119de218c4328cde99df32cc38ec08100fe1c644b988b9131e206c4068311066e28a45168403089517fe2ff8ce30e2603c41f385ff0e3a012c024883f10821ef42c287d30e96216436c860e8e3b012c0248879107e1d243de45ff81a2245c67e83e70bfe1c7467788409a1f203c5254d0d84161cfa684c80f146933be02580471a111c7606880f107ce245c67e85ff014216d403280610096011c4df88410c7a161451880c70026024c04784f10c761b046598a4519de1c744bb857c9a0b198442045ff949602842ff8d049a17224c5204d098b0a19fa67eccb319fa2912683c4f10c65245e1f38a3d0f1e1e445238a41118a292c48b888d1a0b20245224d0389e218ea48bc3e70f1e28f43c8883f148d231643d883e87cf028451e85b519e229141f3878f0f22291c520891705c623144c788b9129a20245258d010c7a16142bb8a309a0321ec41e4917947a0f9c3c88a470f1e33c4522839701e2028406885b5008e26fc51280cd0662161416b89171172263c40d886310790f9e6788a45072e028406885b507ce28941988ca505ad0f9e1cb82e305be1c644b98975117222ec4c789a5118a0f9c523863d106123161e588c5145933fe662848117b524d64db842b1183230449a4cfd911a290267cc64d19f215da2ffc5b50bfe17d45178a3109022f6c38e4cf9988e20c267bc71710622d865b0897481a329040688cf58e922912679ca4b117f204451440d18b6a034445c898f117e28b40e888c59012202c5258a35196e206c4068a2906220cd44628a22996f21dc5208a390fa627c635188ef90c62162462c08100fa081411348bf83a2020403f880b146a22fc51181dd144a20244068a4b1452100c625833b08a6037c4318a210672206a45fc08100fa203451482050686089a068ccf1148a202c06848ad88fe1c5a1f3c713147a020c040807f0096012452387bf116a218c438887310ca28e45168a4b14821bec22988570ffd05ae43988b481a333845118cf1148a07745128a3501a205ac16cc33f199105ae51a80d119e229146708a2303ba26844b981d1147a05ac51882d9148e1e446628a2f0bce28e4326887110550b660e8897319c2288c0ee81db03aa33c451a80d102d628c4512894d147a16d402389bf05b2028416f80c7010a0f9c51c85e7145e3314240878f0aea290431e88ab912621121f3ccfb13e226ec03a83e708f6000c45588ad118a0114327857687cf1c5c2ba878f0c7a210a16cc97319e2338451181d103ba28d4068816b146228944a682d907ce28e216cc7130b6a020c040807f00c601842f38a2f198a12043c78575148218f444986fb19ea1ffc2cf86a305b20f2c1e0841d06ce1cdc18743e7947a25cc6788a4519c2288c0e881dd03b628d4068816b146233ec5108311144a1c4c2da89f1137601d465b8991132e22ec45f893111de33cc67a8397079633dc1e08a2d06ce02940558a2b032e21dc1788045085610c446283e7042622b407b88e101a933d6025804905da0ae4420884306ce22543de4cf38b6a338451181dd144a33c452280d1196e0744679416b944228d45118a45144a16d42b885e10bbe28bc51c8cb71322265c45d88bf126225ac477816b1991236e38b863d08e6164a45ac791105905ae01d8311144a27c44dd807505e20cec15c8a2d032e21dc07c80f70142021c1768397085610c40b5829b01aa238447288ad116a236c46a80b300be053429e86d6996f0c4440d8877101a32da679c63d14420c445228991117624c44b58cf905da0e5c1e583c1107228b4515819710ee10ac36883e107d21a2442e8a4a996f28b419d8a2881a333845118cf1148a077451281d503b626844b981d1147a16d44f889bb00ea33cc52387910e2e11cc67e8a21067233d42f085df0aba28bc51c803b08fe11dc4388cb7103620ac4168045132e18f41cb88c5117e164c17388ad11de028415c88ab01ea28a4068800299eb)) (q (ReplayFast.packedGroup 6 0x10aa703c1630d0e381602b83de9c0713ac3194e0189d61e2a6ffc4b70e7d37f637d86f50352182a6fdc4eb0e121f7c3c24df989d614e26fbc03d022d1df63be86389233264c48c497f934625fa6fac151089d26864d0898e9be7055c1c74df182fe0e3a612c83f184a21026f7c7a10f4601626f6c23f071937ae25b853891a3234402f4de984d2092a6f3c6a310b9379632983b3105d378e0a682d0919b01144b288cc9bc3190c57c4ddf90262bda457c8af000522c602288b11221317e62f838c9bbb0e5c1c64ddb877620fa6ecc08f02a6032a6ebc1c7038a0e326eac643105526864d189a11059374e132838c9ba3152c37b4dcf985616b42b4813a9b9b091c1c64d59859235626e5c6ad10c137262b288069b8f05cc0a881ac9b8b0b046e147bb872a0e340aa8b7e8f731ee402b87ba9b8708141834dc19b8220444098b169b832a9c6dfc80f156d36f64058dbb901a2a9a6dcc20b061d36de02a80530f7936d62af86671082327c6d9c63304ea05545d18058883706040c28bb48833106c0368418828f26944b58653105e051c3684db188162eba6d7c28f049536b633d867900b136ae33a867700b136a62218435060d369e02a805707a936960c2841c95b70bac173815f018d2b1e563839f15b5368e43a8d629957172c655494d934625342ba4c298e2e30a42604c37806e30da6d0c7db081e216a6cfc1dd0b96365a6cec025005216426cdc5cb1a2136660ee8d978902352a6cac41510b9364e2ae85e30b1d361e0ee8d871a69364650c80729b1f06042d94d8d8c6a18dc23684f09b17055431c4c418e32310410b48d1933623426c4c1dd0e2e361e5e982ce9b0b11842784d83804a057c6264d79804a00a42c94d7790c221641fe88a8930f266c4c34d6799e2291440587809a3f1d2c5204cb190fe0c4468f8cb11451352e2ba89770e35322e206830e98fb21e442c4b818f2220aa4bacc470ae9253e4c9894e917f0b0440348bb932625d23c0c6e90e3a01844df89f3146a159445d8a450f022e042f888bf0b66322c4038c9b18fa20743a48d76991728d438e86e90aca22fc2d980650096352c5d548bf946a22fc3c04b818f0222ec5228b8110f21ba451a871d0aca2f9642c87350b552e063748a350aca1c742d585ad19e6038c5c08d8491d7264c4754b819af22484233863a917f2f9452047818f0222ec5228a35008e012c2f185e90d0d1e066458a351176291437485650e3a018c030804700ca012c2d687811ace025c5c08139059618ec00a84f1117e292c6b887dd110a105c4304d81910a20925c0c6e90e3a28d42b285ab137e27cc25a8b809acf1ba4645871d146a15942d68d6701b236126b3c5650b5a01844f980650096039c2b285ad100e352e3848d808f031ba46b388bb148a1c7451a85650b5a322c031806113e601940258d4b01ce326c04a88bf1496201c6c0863b0efe218442c88850f02105a6b3c71d11762914041807f008e012c6b38686991722ec522871d1b061b146b08c8a9b0728d445d8a450dd2159438e804700961a1c2f18bb50b56038c6c14d859756201a6c1c565096a2eac4908806927f264c49f48bb946a22ec6594d518bc235426beca390cba28c25e0c08100fe0c4418f8319145a289444a8bc097cb1ba42b2871d00c601244df89f300ca012c25a8731100e2e046be863b09e21e7c3e587870396092245dca410e3a355c5238be5147221c445d4be594821c744438be4917729043e988ba9b03004c04a8d0291771c745208a471472011c02586871176263c4d189a10c7a218442c8889145a241c515840d199122ee4068a290fa621842018a2d1176206c2da85d71aa228ba6bfc0df145135f603080471af7026c09c4921937e27cc4904d7980c2011c16082c5027131f62b285b301c60b041618c7d09da005a6bbc06300ca201c18183010e7e21743f54d758e0235ba6b9c013096a039c2d94d718fba21626b7c2b9100d35b61ad844a9ab302541c746e9948233c45228d590dd1330e16588068dd31c7404186e900fe011c02586830dfa35846614d6b9836206a6b4c90717f72fec40d4d679ac21bf26b2c5dd1035358e1d5882e9ac322645204d0f90fa1bf25ebc55d0b551ba638e8d0f0d8a1ba465e8c8b148a35846448cb292a7254c5eb82d09ac3291438e880910b2292a6afc011002a15ba68fc3111972347c51248d591aa017a6aec7d31ab7100c42f4d0f808e012c33f86830e3a356c52285e3146a343c43c8c8910b1356e5208d599012292c38e8d5790f62f926aacbab01c6332261ac19710ee1b4461a881a9aa721fc63c496d92de25b26a8c55d16dd1e063c0840d1452214c38e8a41175a353a665c013026e340a3c0c781110229023c0c7810e3a012c0238a45148221ec44386830d0e157c66587cd10c1332e665838d05823322665c0630092092c0e681cb100d25f64be8772997f20142768b7b071618ea3c0c049008e20e43c082bb19960f7a3c0ccbf10721c74032804b008e1a1c341855f10c2201c5d58013026e18ec1ca878109e1353e4068a449a9b1f4c4544d4b80fe01f41ac85fd1a61352617681d10e31351e1d1882e9a3728f43e687fe8e3b1c7468d4d458f1e1ffa6a1c9ab123e0b3a698c0c1022d1c7638e8d309a83242410d4d3f87561b444178bf912d134ee1a681148e3b1c745204cb18102) (q (ReplayFast.packedGroup 6 0x14bc6c24d8b8cce210441e82750abe35e46da8d8b02be01645d18639011e38aa6c5c2750abe199c6bc858f0b2617e428b849900b211846c54e9f8be22092327c7491651192e327864b118d3a76240894f0ae92f660568bd91d2d3a6e3a18ad89d33037c0884e978b9e331a74ac0df178d26466138c2d0e3626441694e938aba1794748c0df0b593a3e29d87fe9d1b17942c54e8b83a23392744c6411d0f14fc3674e8581be0c22741c1d9059d3a06492895b194e0dc273fc1630cfd39f673e8afb0b722baa73ec5b70b7e2b9273dc53d11a539e64098ab09cef1d045a24e758ac212342384e7387ea0fcc469426183b60e6c14e822d04c139c62fe8e6f869a2092736c12316f139a62fe8e6891bb23744644e6b8e922d0a732ce650cf619e45ba8be3107d28de51b800f001600344914e6986be2092733cb37101e2c32130c79504c1399641e8841079e2dd2731cba308e2145c28a883c9cc3192c24185749cbf1f745874e5d929e256a72dce5b066a0cac5354e5b94de0cbc5444e599cb20c8c1978a849cb329ac18c8a6c9caf0e644fe46979cae396458c869716153966346868f1611395e5978b170d162c8a11cc2390f1139565958643163d394e35a86b7001d3946719846b0b5d1eee12387ba9c9f25bc406898c9c9b030c1e482e89c972abc3c88aac9c9305fc09d4e47867200ec10d4e4582f206b2721c4950e5939061478293039d38fe104873e9c7b091c6f787869c7701c42978e398f1a27dc1244e378a6614bc2384e3580ce01ac35d4e33807200d42d74e31832e1b4a717ce29167e1e4459b4e2d90222ac2715c17f027138a638b8b369c4f0f9c51d4e258f221c5a711cb390f222cc25a6c0090e06280c5a64e2180da1b0270fc027004a0baa70ec7110d7b0af440346b98d7a01bc35c4e1b80d6019c3604e198fde1fd43c24e178ac21c3c4034e15830603a2709ce131c2a175c2ee8a5e9c2b2bac2ed8a569c272cac53285d915e1384624784d0943f121c2684a11943e2842707c18301dd382e15e880703860b9a6dcc2e905de0af40f9404380fa010a6d8cdb114da0c745264db186660c6c5284b4d8abe1c0c24684ed0b261e144fb86390f4e2d326b9c005000e0b2a50fca1f1616172452f4d3d802a072c277878c99f31c3c3888016999732e4341858a997316440b0858a992b0afc2b1880694071c743328a02982f038c1844a1f8b82176c52d4a1b931217044d14a199246190c4c44a1588c212245054a0180220afc5004a1196562c4c2e18a64941f015409c4a0d807200dc39f4a0b8f0a27dc3e049f3837e27ca504c1dd177928163c289f70f82145c28c85949407188433489f700b1280605e89ff85d60ba413881f293fb0c9c0ee82ce93f313b423849f78f0a09a43c649f5832e0ccc21849f384ca07c24f5c5b719f1276644b8c94937f159c65c401793ca005a4d1c9d51345266e4e8899a932727344c9498d939226324c5c9eb131526264ed898892df27a44b7496593de25924aec9e112b925664e7895892af27144ab4939938224e249bc9df126d24ae4e1892a9253272c494492393b2248a4dcc3f7182d01ce4df8072921b26fc4864033804600ca4d7c2831c15010e0118042807f008c01f404180460102039c9b900e5003e0078072801b0034039400b801601ca00bca15002d268e50480169337281400b49939402005a4c6c9fd002d262e50d80169313283400b496f9432005a4b2ca1f002d2576508801692b3280c00b495793f2005a49cc9f5002d24de5078016925727dc00b492993fe005a491ca0b002d24364f9801680d301a400b406780ce005a01cc039002d00de01b8016806700cc00b406b80d6005a01ac035002d0116495804480bf259402f48b3931222ca001c98d000523964c688e491bb263446e48e19336238222ec99308b9232e4d188ca91fb268c4ac48fb9346248a47ac9af12ad05c649b817091e324dc49448d7926e23c2467c96f12b909864c5826088bb24e422e4261921a09820ddc8fd0375232e47d81ba82e323d40b8405f91ae017a022c8cf0089232646480449167232c02240039166000a5d8c7111761309603f8c249973003c6b94ca18ada332a643c895190d31ee4318d3c98230b0c6504bb3807236c22a1c2c31b710a8615d8c10853f222463d41fb862232e2069c039176500b601680d280f301e4150419980f20a7a03bc0770331066e03b819a8163007405840b3803a02ca06ac02d01a900be01781fa894b00c4252407b80f6150a2a0c07b0a81376e4488dda9c1b0d4c6314e0b8102382a689c87b1a25323e0148c8e991b00a46464c9b806a326a2acc0830ab112e601c84b8893700a424d40438066010a2adc0830ab5154e04185528aaf020c2ab455581061552062c0250189032601280c8818f009406340cb804a032a159c08105650ac604082b0856f020415b41ab80fe06aa0d8c07f036100fe019803e836701fc0d94041806601020d6c07f03592ebe01c8bae81cf00d407340e9806a03a2076c03501d903ae01a80ea841f00dc10740ef806a03ba24bc029092d033601280cc856b020415a41f7804e07da0d7c07f035d1276014849c893300a424c449f8052127a0f9c02703e507d601381f483e3009c0f84dc780fe371a6ecc0251bb136162848d8487b300a41ec4e0b84c60ad2704c1970652) (ReplayFast.packedGroup 6 0x43c7ba85ac9fff09141ca4ffd90ee3fee4f28ff98e9227a2471c8c711c53fde14a841e9feb091420783949fe70eac43484289fe3092c1c94eab87523aaa7f7c88710b1339e18983e319cd3f260ba80ee939327240048007000a3df47e441b7836e2de27f6c3ab015a19342e78ec29f5f276c0048007000a3ebc50c4feb8bc63f42663c7cd002d254e05685bd12a6331a7f4c8250eba0d8275ac5d31d693f9e1cb883e9fcb077465282d28d9702b43654fe3809a00a401280510b223cf42af8682999b33344164fe1841e1cfa7efc7c511a13f763a080169fb71ebc00b4fd98a5a1cfa1adc35b1e7d3f5e01480251fab199c7e9c55f0b2531c644a8c709fa315746ce4f3f804a008c79f4faf8012001c002864d1f5e157c4cd4fcf848a01ca7cec87f1f393f361af8bb89f971aa442e4fc78012001c0028fc69e9f02b47a74fc9901a25ba7e3c889002d3f167e28009000a001c3ed80169f8b01cc0038009000a1f6400b4fc38012001c002863d0c6628626b9c009000e00146b980169f830a241594fbf90fa21621bfc37f04913ef643f883e9f771a7442e4fb9912e21027dbc4eb00e53ed612287869f5f002400380050c7a19346bc899a9ae735cc4318009000e00147be896f1012203440589ef131a268c443887b11120ae43e9874b13b6262c4e68957139e0cac2eb8faf10c21ab450c8bfb1ac53ebe0028009000e3df44b7880b134620344c6880913de201442a8413082a0c042d984b700e535ce0048007000a3df44b78d731f4b20244f74d739f4a30047d78d73000a00240038f7d12de1f6442c86b51f553ece0c2817f072135ce0398da1082635ca7d8c6a717353ebe20884151ae53eb6405896e9f57202c4ea4fa9901225ba7d3cf9b13453e960048007000a3df44b782b9101a27227d1c7db0fb201ca7d0c5e9113a30ba7cfc0dd035d1b2e0ee86cb05a53e7642d86b70d6a10140394f9b804a008c7674ea3971a3a8a766cecd05a5226600380050012209444c80169f33045c0898175035d3e5e0cb8cc718bb31743684f959f0225627c9c2ff0e7d3e4639f8f8f8e9e12e27c6c3fd110a21727c5c7d3002d3e263b080169f0f270c3b289589f0b120c23d8b789f0720140d781731eea18d27c0c75f002d3dfe29786389efb002400380051ef71d2400b4f79836606ac371817710b93dde0868f7582f206ba7b9c5df1e411ea60ef87188f4f1ea43d380589ee30d647b7c0c105d13db602a80530f7d3dae1e883d300b13da61e183c51b5a016428b883c9ecf362c3338841107a0f0c1e2851700b13d9631f8e969ec704bc31c4f6192a615e27afc38f04ce0e527aec591160d3d6e60c8393051a37a27acc1dd1e3d0ebe1d7819108613d5e0bc81aa9eab0d045df8307011a102c0744f53881a0e327a8ca39001a002c4c44b7783ae2dda1d8c3b10f3220b20b7c341060d00c601888c702dd3d3e1d186471d853d361a88c629e971ad47a4c7e710c13d1e4428e9e9e8b222c6f3452382f6039a0b7c52302de2d9a606c58f0b22058c6064bb79c9a2eda7a1c7270e52146a71cc8031c713d06006800f00693cfe0d481169e7b0094014859498e7152463945c78bba171c5894f3b8bea2f2279cc2ad0ffd3cde44988409e6b22747344f33913a2f2274cc1a91d3123c647889aa9d330d1474c4cad865232b2798c27507a93cbe263845f09313cb62af865d0b1d3cae233852d09713ca633b88409e4f1a943508ea89e4b01fc04187810df5300e3da8c029e3f22ec38c471d9e3e01fc041871d0dfd3c8e3388f218aba163a691c1a90bd6348a78fc07f01061bf278ec21b042e09f403c4f1b808a2522765c3a11d953a1e197832715bd2dbe2f38b6e828f25ac0a38e8719b13c6631e89169e2f0ccc0cb842e9e2b162c789c4611e23142424c4f0f9dce164a76fc3e91dbd3c367698d469e1715742f0858a9e1317942c74f078abe199c2c74f058e5a1d6c24b4f039892351a780c32d19593ac61948eb09dff044c08a8159035d34ee06f85f11a753bf62f68b6e9df738ac31c4ef99122223456e46d58daa18ca77bc56d058a201a776c6451dd93bd61f48ef387323822778c2c31ddf1c444034eed823e185a775c03b09811b560bf863889ff1b5427f86d09dd3083439f4ee782a6023c0624de391f624ba674c3a11bc50e961d08ce884af0e94416825706e13b961f48ee09dc7141c2a94ee1873e3b7e0cb842a9dbb2894005800f001a255a6f0c64d1bc1196632c88b312c13b6e007800b1db300344954ed7801a25ba76ac8fb06e5237646e80b09da726a44b686d09d0f19447434ed18a7a1b52767c0df02253b3648e8c2101e93b2e05782d49d93029c2bb4c7f815603e2045c08b01a91b2e48e8c2117be246c4a080ad0b9e00ec2408d1118fe1b2c2624ec7838a0922762ceb316ea3202758c3991d613b0e4a985769d830b0c16289649d7b037c75e4ebf8aca3aec10585b30d563aa275ec5ef095e16ba75dc20b096e3aa275cc1190c693ade240871e9d6b12042be4eb38cda320a74fc35f1d3d3ac60568e091d5f30c41684ead8e2208f43c34eab815e0b42754c00f001600da753c7030f521cb2752c03b09893a8e0ee871e92c701144b1865a9b67210441e8db30c6936d65ba883e9b17199c420883d04ea157c6bc8db51b161e943da805902aa057c31c85931d43)))) (q (q (ReplayFast.packedGroup 6 0x1c002807313920d044b7881b1332230419d87d320260ebe43d885a82d72d8c40d40198c3627146b98025004e32bc00280070012262c75a82b500e6272430d89c5068225bc7ee89df067a24ac40d8999118226544a0898f17f20cec4e689bd003240540b583af13ea20b43cb87150a42231c4e78f1b928e195e01d8ea5201e1302290c74b13c905ae0048007000a262c03989c90c36271415a834112de206c4c78bf913ca20b481b8009000e00144c580731392186c4e282b5068225bc7ee89df067a24ac40d9015042626544a087151d4a1304290865702d6266a32bcfdd13be1e5c75a82b50012001c00280731392186c4e2834112de206c4c78bf9137a00644178f450cae3c6c03d416b8012001c00280731392186c4e2833b139a0ad41a0896f1fba277c40d898f17f205ac4ae87091ae6201c2ae8faaa02b00240038005131601cc4e4861b138a0cec4e682b5068225bc7ee89df067a24ac40d898f17f205ac4ae8709132a22f46b9804f009a0094013882d0f1e27943e5874b139e00ec10b81f905da0f6c403878706f6405275ac2b50012001c00280731392186c4e2834112de3f744ef881b131e2fe419d89cd1d6a262c804c799075a20b275ac009000e00144e480730c36271419e892b0676273414e82b5068225bc7ee89df1036266446089952012272c75a826113ea10a44ae89db07c20fa44f787dd10fa216a814c63d10793f1e0bd80e88c3700140048007002e186c3a480f108460b34039874d06d13ef67ac892a90531d343a483688c37001400480071fba277c4e48073056a264c1a3834312de24ac0ee881b131e30b41678397056a0024003800500e627244c9834712de0d0c495881b131e309c30d898b10523e943c78fbc9f6f225441f48299fba34d44ef461b856a0024003800500e627241a3896f1fba277c1a1892b1036263c47e8c2d184e0774504892907ee1c640028009000e3f744ef8a0912520e5c6b9878f10521e444f2895d071e0e343e58709023209143c284d30c36248c09a8fb69f8b206c4c78c2d19452f6e2408bdb19a93ebe35785ac9f370a740ed82149e8b1b147d74eb5873227146b98025004e32be1cb82ec85cb0394187407380e627246b982e513de100c1848fc710b621740c18fc485cb00240038005002e0b940048007000a1d7c7d442e58012001c0028f7d12de3eac4e78caf13a20ad40048007000a3df44b7881b131e01cc4e490291f363e940048005000e24e44e48d7308060c240728f4513b60b944c5887f1f8a216a172cbf917aa3f744ef8d73004a00240038005004e19348168eb505ca02b44ab4f459392100c7a25029995e002400380051efa25bc03989c91ae640a418480df0c1e20247a289eea0530024003800512de40ac0394caf8012001c0028f7d12de01cc4e48caf20523f440048005000e25bc4e48d730612167c81f8fa49143113c22587fd114140fe4e48d73207a0c1a81dd03b139132be0048007000a3df4657503d8e6e218270fce1f138940ee2f28f9aa07311dc38d501ba036272281ac19701e527863c889e080e7009c6b9802500e60bac4e24073856a002400380051efa25bc40d898f184e01cc4e889e5206a1d344e150358012001c0029035206f1d2c4ac50359fba33544ef4fd7809a00940118f9880e73df40394d9d881a216a039c029004a01cc6ce855d1f87177c2c84d9d801200140038caf9f5625ba039c009000a001c4b79035127227344ed80731f56001c00280091c3e255c15a89c91ae632bc184407393b600240028007206a24e470f8957139a0ad440589a300e632be1f08caf13160eac7048d799ad624c2657c3e10aba0ad44e48009000e00147eb8d79124618f440d8c3513321a3446089ef1de6103449440739392001400480071c3e40d44ed880b134603942ae8939139a065c7e1899712da01cc4c58fd71b3a35e4491859f0c7a1b4434689ef13ca286643d885c80e7263c5fc8007000a00244ab89cd009e013441383df00e628646574fc3856a206a039c3ab0aba276c7ee89df1ae600240038005131e26645fc88c1116a38244ae903712520e34122807309d61aac7e18d62a06f0134002836b07d2241c09c89ef0c7a1ab464f5035a06a17947d5503593923e6c7d5503393922f244488fe2a06327240268025004639c42fe811702263cf40ba86ed1fc622440d74ffb939217c47cd42b5856a3fea817c4810c9a15d270fcd731c3d0ad618889c9009e008c01390312066270c1028227050e1d3481782b4a06740c44e48009000e001419a9029132540c64e483111ae6002400380051b860c2449583391382202c06f89a29f9f40947e7502f939235cc40489ef0806370a816c3970c9a20ba815c9c92053100c7d250278c6614dc3c250258fc61ac44305023860a16ca810c8610fde217280fc34501be303a80ec0df0bd630aa80dc413082a01ca80cc1ab0df93f760048007000a3f7280bcbf9125d40564e48d730e7e0c3c2d38faaa0270e5c4e689c9009e01341f0840d0826105421583db00e6065c7d889daa0232224201885a86b716d40048007000a275450d85c906b62702807c52100f5403623a8b7880a335cc02680510d06188c35986b11fea01ca805c6a710b140266b98025004e401e1e082eca00b191c4174e838c8e15da1d3c3a71d05400e12c8428a003) (ReplayFast.packedGroup 6 0x2632724c39502aa39227a0c55d0bc6162a79fc51902c6016279ec2bb1edd3cee3ea86a10a713c9e767867713d22764781c3c3107d3b3e420883d078a2762762c9c107a6210275fc5510be61bd2456c79711593aee35b8eb5880e2172754c87f1ccb1fa4728c40510b538f6514800d0016003c4c64e359c662b844368b4a9c6721944398ae29c3f154444f86fe8e3f008400f871e930b01144c2879a9c3702f4061813a9bdf157c7bf8c9e9b6b026470a4db394420034007800b127136b64028307061606040744dab82be03126b9c85d1c2a0c3a6aec4cd191d32be0248047080610341ea4005800a3d9a64ec0051ed12ede0028bb6992300147b54c87800a3c9a642c0051e81300e0028c028f4f00143d34c81800a36d2626c0051cc930360028c0c984b00146d94bfd800a3b125f1c00519012e160028eba970700147544b7f800a3afa5bcc0051c791eee00287ba80d300140344b77800a38d25bac0051c35280e0028a0280cf00140334035800a00d2035c00500d500de002803696c700147194039800a00e2506c00514192b6e0028e509437001461249ef800a36b24f4c0051b5527960028dee93c3001456d49df800a32724edc005192127660028c4c93ab00145fe49d1800a32124e7c00513b127360028be29393001464349c5800a2e1202cc00500b1270e0028b7e938300145ba4957800a2e0a1adc16302ae0e4216dc00506b6270c4e08957100a24344e28841139213342c98d8302be2dd416d49c99382271442089c312ae24344e480169397145c24c49c9900a1ec46c184990b2527164e2895686b700144ab890d06b6255c40289c10b1e057c42089c58fea005a4e1cfdb12ad0b6e13a88050f7a36dc247858b0b2617ec16d80c4938300144ab890d106a20ec64e801692af255c00b49bd800a20144de437f84ce0dfa4dec5e31c65255e4ab883d1a0226f24c4c1550271255e002890d1382001403586671132201403380350072255c4b286bf0b66203c4d14957800a19e4333890d1ed6255c31e889913122ff44c98805006a00e44e187490b6638cc5fa896f0d1216d449c832b1869270e0028e351aad270664e88c5137b22347d489649257094413b48998ce21726449883c8b8b0f2c0ae88408a4305740d6447b82ae04ea1adcc4d002d0ad617482ed06ae07ca0edc7090e7d01ce19e81f2809b21f441e4029890611ec5bb401983b607545bc40098eae005a003c34307ee3712002c0190012001c0028f7d1f59008e0568bda8033006443189c90012001c00289a30046276c4f2804d131621c443a886713d2264c4f78347080600a47d1885a809b001400480071346008c4ed8019009a3ff44e6404d800a002400389a313ca008c4ed801913923df44b7886b13de354c35b8fa31f39008e0048007000a008c00b4029939235cc20080e50611008e0048005000e3df44b78fa5000e002400280231326006443189c90d463572011c9c90032218c7ee89df0012001c0028023131621cc4f48feb0bd21d7c4e88c33139e255c1d58761125600961938d248047006401189ef10da3fe2011c01910c6379c7d8901a803327240048007000a00642da8023138a00941a0833f12de24e42ea85c913363f444d140259c3e008e00c85b50012001c00280290622008c4f4804d138240c44e88073056a25644ed8f3f139a0c9c012404d809a275401189e9139200240038005065216f42e189931336276c028c89d1e75013601189e90622002400380051fd63fec4e8893900e60cb47c340258eca270a011c3110b6a272401280230012001c002832b065e0cc44c989c313823b3c1ad4029803216d44e48029004a008c0048007000a0134028896f0ba217542e685bb12b227044ed89a301be043c25785b10dca134215ac9c90012001c00285cf0b6e27044d1834d1ff5014602680190012001c00280511f2a01ce2da89c90012001c00285d30b723e9c4e04051809a00644e48009000e00141a689390ba63e52026cfdd13be00642da89c90012001c002899b1e7a18f4039898b0a42013441589a500a227a444c834b1f7901460028007001200644cd8073131616d479e863d1fba277c026882b134a22ec69a89c3002e27240048007000a1d8c02889ce809b00640028009000e266c7ee89df1392279402681dd13861d8c4e7876112de01462e285dd134627041a4903a809b001400380090032266c039898b009a25742da8f3d00a20ad44f7452180e616d47f140738b6a3cf40048007000a19c47e88a1b13aa148403989e880a318f441389e500a2272c30dcf03177901463e689c9081a216c430888700a114862da8009000e001450d903313d10ad60048007000a202440789e91fd6268a039c5b51392276c2e189c1069a3f5a026c5b51e7a3f744ef89c90012001c0028791131627943388fd113b6275450d85c313d227044468e6e803327240048007000a01cc00c89c1069a25bc0268fa4809f1c243f08fb4809b001400480071fba277c4e480730032270419f8957069224ac0ee8345139a0d344b782b51036263c6168ce512522fe46b9804f009a10344f287d31802218443d898b07be0eac7a98c451c9205fc29089e1105914864e4840d1f9d009e3ee885a803301cc4e4861b138a00240038005068225bc7d289e50032186c4e28d73004a009c17682b50012)) (q (ReplayFast.packedGroup 6 0x11c1a28cc8808f020403f8049008e0f7422a4083948a020c520444383fa0c1a068c355175628e403f85b50b9a37dc0608a3081072eac51c8d2d14961d2c51785d70102020c3e987ff0f1e1d34511885b1a26359c42089bb131e309c38b8cc50e3211cc51880d10b16201422149bb975628e44dd8331145a21dc19a881a937732bc66449219a5a292c68d8a4088632eac51c806300c20194326864319ba28c213fc42b086209fc0cc46cd87fa216a198c87f18b1012e7eb8a41009601d63a68a2280971b344318d2d14961d245228889145a0cdc6b289971842265445e898f17f22f545d58a39032e21ec52387d30bb20cc401d8f9b01ee03e410b808703ba28944908a3100ea241c5c08a2b147a0aec0258b8880eb2eac51c8075137619443298b779166237c0594921975628e42ec902e8d9b34b45258749148a1f4c5d58a390bb20cc403e808301021ffc3a68a23067200ec366873f12422ddc66444439a5a292c5d5806100ca110c2ae855f0d7621625bbc081010634b452587d30e9a288c3ff878f1756082c38c8717198a07742398a31144a0ae4221855d0abe158c2b08b7710b124866968a4b175628e44bd8b8d1212265410b881b03ba21dc4388c7b144a28b41e58a468d9b00ec19c878f175628e42ec8331094220345148c290f1e11cc2408a31101628d42ae84b512423104221cd670b162e240684331866228a452087491a9d0cc66778d1f145e07e46b38d2d149603c45d58a3900fa018c030804700ca0cc46708443100a0ae449082c51dba03143658a310b26322422f873e888734b45258d7d145a100c68f8a2f19c200ec1988bab147217640fc807d061e033c22188e9127a263c07b881b0d9a290426187d318d5110e670806500c601846be8a2d03f234b45258403060e0cec76e83311ace03c46168e2714563a542218c0114813a566968a4b08060c3c03e8061008e0e3c6ac813b19ae03a2713c1dd1a5a292c50482cf148e0e5c43f88409afb347c5178ce1007634b45258331175628e42ec81f91ace065c43b8d65131e265c4cc8c2d1842230407b80cf1afa0c3c1f0840d085628ac1cb839f148e290443d88409afb018c030806505720b0476e8e57145533866708a2286630c4419c83370662288c5168a2508060ae46e14d61802603126aac64d105534e65d58a390b9a176c2eb8a3114423a545174d178d263b4268ac63f1a21342e0fb81ce9a130ca47f64cdd8abe28da0b7c2b902dd335e2b288be99831e4445a8719072e07441734cbd837a07ca65dc569100d24363cf883c916322c40cc404b80ca012c2af85630ac213bc5d8890c942b123450a4bab997a2eaa65bc41f038a0e52659cbbf083d32c62b58806971f15b45c74bab946a2eac5228d6119b92f060e88216975733046848cb28e3b0e7c41643e7818e0bb21d6c3ad085105ae276863280fb05ac5238cbb0e3a0f9c5188701147601f4517848119e229140b58a471ace32dc51c85cd14822eac40d898f184e1c5c3c78d0119652eae5208cbb175605ac5238cf1148a2f045148cb1145a345c19b80d7144132c66788a4502d6291c6588cb280fb32ec025870107ce3ea4041807d0e62134265dccd719e2291465d816b148e33c452285971012292c43e8d0899af1c043848e2707ce28c451d8cf1148a200403f807d00c601840328d0b1442290469c8d15021a20344058a29146a0d2419f8ebd14463b745178cd71a49345668a8baa9a732eac0b58a4719e2291403f807d06222f0408680d71451342e1f38cf101e2347c307471d9a161c72668c2eb011a27823c0c87d10810f9e40087011ace1e042c7804b07ce33d46788a45101628d45d5808d178d1e06025870107ce33d46788cd114890f9e3808d671002164c51d858b0e120f9a374c137072516ee37487810b8216ec6be47bf8f221c620b5ccf1148a32ec6788a4502d61efc4008d550b5934566788a4501b232ea3dfc7010e1228ec2da8cf1148a32dc4018a3d1c4e03443c88719171a26544d3881b116a0c441cb8cd71a2905ae6788a451966209c0b5804900961c2438087be99b702dc306416b99e2291465b8a411fae3ef466d8a390bae34e44448a2d0e121c043a68a3d1476288c3c8833502d5336e0418081110e336a7deccf1148a3ef465d4fd794823f463a58a2e9f9f251c2a04fbd80c6018403286ad0d4628dc3218a389f6b191c4154fad8ebe12627d5c6bf0b593ea6232849c9e4b04dc31c4d1b810602043c787911a35361e5c689a7105533d62328498996f32dc5204cf388ca272a65bccb719e933762f4871c996f32cc5208cdd148e218c041808100c6018403287010fa628ec6b3874d0ffe2104511878f072e202c51a8cb7145a32c462c8d871db93376431808301020124025882719e6292c38487010f7e3372684ca350d463c921eec45307fa0f72679c86310ca219c5228a390e3a17a46844cd780921c34380870900c6092c6b38397009633cc523884110861ef4446887b19ad33ce401839707560e8c5168a2b071a0ff41fb8cf29f4f375c1074fa580fe01f4031806100ca0454087835501423b741d58ccc9f47045c08a808d01dd3e76060858e9f2b0aec15c8aa1073e2a7a7c3c1dd194a395a7bfc3c105760e32788cb5f1e213df600980c69ed7091c3c54f6985760b9c7b3c3bd077e01627a2c2c70592) (q (ReplayFast.packedGroup 6 0x34e02380d2807f011c01f4041808e01025d7c047175d016602380589387011c4e149c1808e27024abc04712ad11ee1c9838d02fa11ea82fc2cf05a61c6c0a58503119134761a48d1ca0bb1e7c3c4505b808e19a43328058a0b315742f28590a0af20142b0856305d6078401a50558182056c0ae8f6f100a163a5dbc33f01822eda829c80d005d414602382270ea60102827c155027541364438de6a097011c648883f209309cc1764ed7808e003c76b4d91808e1ac43598d90a08f216c68f830ea08b200428b85190b25410e5a283eb15b9410637c86fd0a2215527b3c0471ecd2ede0238f6f05d62edc138903f82c60f6a80bc27504e60bba676cced202e1c7281dc64d17013b6e023885b10b230fc0c284131db540de02389c10f0d40d62d585b30bde039a6aac8671aa93b66023800f1db140ce29890318aca18ec5e88633205f055c73a502d968221c4594502b90e62b7280dc08d01cd37c60c28df0a02b011c337867300b1404e1628011177e0d0404689fe9ffb199431c42498f161e1414782489253011c006800b001e24a27fdc7850f121c447fcc28d04913b160238ec510793fb671a8b469fd714b423384ee9fc70054274824a9fbb038c1874fdb802603a27ebc7e910c139d60bd8e748ff31be43fc86f69e7712dc2a48f3a9fa304bc1c94fc7841601aa7dec0b701b204427d2c41508263b727cdc1a90df93e5e3538f958fb221627b5c181013d3b8e2928ee29eab155437a4f5384c60ac2791c0470dca069c4f287fe929b25344b44f21901e2a3a77ac5e90b553b961a383069dc313b425c4edf8a1613c2768c181082d3b1e31d863302ae04e274ac0530d0d39d604a81389a73011c42e8d3910b13786023800b19092c666f08afb0c8e2c622abc5570c7618cc0ab85110d0d155e29285070aad39a61ec863b0c66055c28a86869c7f03742d64e3b8b9e3e5a713c0ad065240d20d8c1af0362056401e81129bef057c1ef4d898306347a6bfc4131a9d35f635a8d678fc621626a7c7e510b5350e023800d001e002c4c54d3d8f1e1e147114d3983022eba696c8811621347e1498a3c9a3703942d64a3d808e28f2689c7911cbd33ce02386b71ca600340058e3d006e00d418746cb865a1b2a61ac5db18691ea63ca87a8982f0b1460b4681808e054c02c467d8cfa01543404019803e0062014c01f005133c61608f5499df21bc76f4ced90ea3b92671c8751dc128562328a1499c3200c69e4c35866e30d21d3c327074d33764378ef499a714dc71d4adb90022b6a666c8691ac533263868e3e995f1c447b54c898fba076a63dc5df1e4531ae1608f52811705a40454c378e0a39d2614c28b1d8d2eae3918cf286ff072c1bf4523812a148a5c1c047001a002c0078992949702547e34a47808e002c007800d141929161028a7e9483011c61b4a3d801a2e0a51dc9a51ac528e646b8954946b0eec4204a318676100c1834a2f872e02841744a2d8c9a2532515c01103d22782514c313059d289616388069447063c6764a218aba201a4d0c03b0666086a490c2c1081a0c1a023ca41008e1d0451d45c18572037c19f830a8b770044062457d9abe201a218c3a319990b66411810e83f703041aa82ea81a30eac6a14083874620b203fc1c7041d01f60508c2101f101d64428e68808f33c4023406588ce38e2024c3151b11011e6968a4b008e338c0244061837e07ca025c3c1108501260238a451a5a292c5208889145a01840248311066a0c7c4d08a228093012c5108a4500c216ec0238a41148e218c40d898f00ea29140238863009628842dd881b131e01f403f8791147a38643f787f50e262eac51c8083009218f4326843100ca28c478885fb0b1d012602388631a5a292c4448a2d00fe1e4451e807d0096288452285bb1036263c0418bf90fde1fd43c38713009220bc48383971456091c0f982d905dd020e5ea804b14422eac51c80a1018228c4326857680eb2fe45ea8c270096288452280610b7601f40238d2d1496291c520807f0f2228f470c87ef0fea222451688630e261d8c1aa8a2f1e2201944178907072e28ac79e8a31177612040e8857d01420bba032cbab147218f432684311462018e060859280c3011c5208a471a5a292c4448a2d148a018c03080651dba0cac1d5808301a2077403a40d1948a011c431881b131e30b41674083948229145d58a390bae3f42040c2470f0d01fe6968a4b008e22245168863148a012c510880d101628a451a8d390e9a288c19a89bb103628944c782b9067e30a2023ca45009628846968a4b010201fc0418a47008e03441a88cd308a503460258a210b762eac51c8871124228b40688a23066a206c4c7880d17f220b45148f95067e07ea2ddcbab147216d42e685c10b7628c451a80c11e41310606082ec97a315945e840d1809628841aa80d1063e268651482b9134130a65fc81fa9343012c510880b146a081406f830a81a3012c51080d1175628e443889a1103503465d58a390bae034451749a1809628841aa8bab147221c4490898f17f21c7451582bb03f7012c5108bab147220b441583970c9a3dbc5184047975628e45238871124234b4525806300c2019476e81fb008e28b41d589a1175628e443889bb1446012c510881b101616d44068a351afe3e924ddc3ab1eb20f764d2882c808f34b4525804b1442) (ReplayFast.packedGroup 6 0x1c2c2b385af0b6616d42f58e37165e11cc43b863f18d215d27bbc5c1067e0ae4742840b041a2e141fb820501be15a405a8ebd0b5e16cc04f80430bd604ac7bb509d867e0ae420689210612036c06b820d1b86082c51e80350fce1c2c84c885b0d621a9c297909d077a0ed41df83c1027622a41ca8e190495427619f8c6b188a04ec02980bf04960bbc3c2872703e5426e1888b1715063a1419a83f715c542662068860a12f1464448909708a211340ae835f00b209a41c8838d1b8e05cc16486610275425e28c826f00b2055c1ad838f05060b1c159879f04953f7e3e38fdea12b0d146075093880e216a848c2050615423e038806f00b204ec275908f056e1ee413b508f8ffa1fd413b508d87920f1c02c5089a11218d2845c55f193e4226319812f09ca0162840c5e317ad37b61e18dec8f0319c43c04325864a295418f8a50864b0cdc1928aa09eaf1bfc7ab86f49f97277c3b98e48987721d461d4e49907e20f433c8c909a5b2f4c50449af84ce093207ec3111b7639241858de10e7e12cc4d180e9060e100c42c80fd1a5a2c4a07ecad506220cac19a8a8f14ea1d340f081cf135e0bac07e82269c93200c16282c3148e1cfc25989a29b77104c7eb4c4d91223132652cbf9179d318e0f082e6954f210441e87738f623242103c55d1c921574588855d0ac615844d18c63162a1dcc8408dbb134a306c6528e5f0ee622242ae85630ac2268c40283111f962a9c2018c79060e0c2442d820703061f64006508190e22c2c6528b109f970c442ae85630ac2268c4028319064a0c8c5478a5b14ea03045ac4dbb8ee615746318b150abe2c242b1856113462c446528b0b179e0e5c6dd84031b7936ee444885d10b614dc3ed800d02f21fcc2284ca5911242043ed87d9001a101c7e547738aba36ec8328dbb0aba2b546528c63162a21cc3b98abf073e20542af8b09161622a45e789a51836397e40d874b16a136ee2ae8c63162a1dcc2b185611346157c4008dbb16122b544398abf073e2c2c5e7899f11ea230c3218e5f10ba216414a87e7001a10546de4e5f95aa2afc5848e5f0d7601c43f3853310b61cfc10584169cbf1a245198a0713a6060c0c2885b0a86397c5538ca707c60dc2652c55d0ac615844d1832b066a2a3c53a81e1194936ee2ae85630ac2268c588908910ba216414a87d91b760032844c6a70d5200343ed885b082636f26ddc4151b75421e121800ca10719c4026508190b2216c0c286a7080a0032631c55d18c62c42672c269107d32962ae88052105318e2ae90810f62276433d8c63151e3244420887b1c91318e2ae8c63161a42043cf87b30f1e275456a87730ac615844d18abf210e42240e88ca519c942264028801039e0934720828d075e3922840c55d0ac615844d18805100242044f78809162e23141338271039e421e1058dbca10b20140f283d105d942062ae9080a1070c4419b82eb0182296a840cd011c9141ee39f8745097141c63a08b10a0c71fa442d4ddd9bba0f441e990709bbb2014176907b0b02300c42147738ee61574588855d20c62c5c43185630ac2268c8408ddd162942064318da110e221cc5858ad507fa216c42e87d90d52003283fc7fb0df141f61c9817d027541ee40280c305d91dce2ae8773161a318e3a08c62a0f30ee41db8058a0ef0f141e18058a0eb210441e83c5180541ce26a88d2a0e3200402c8e439806390a837c80117621e1c4ab82750a1a1f023b9c55d1c9215743b98b1518c641ae43d8ddd9d9e277c689c3c313dd318e2ae8b108ee71dcc631898f17f215742b185611346157c588880520d61f643ed8d13001a20b42088ddca0d72c24402880120d62c3c3c387a117621e3c277852f1baa2164836c887161541ae45a8791072e37541c9838d161605f42078887201600323b9cc63131e25fc5fc855d0ac615844d1855f161208a41208247161e202458b906b162a1e446ea877316161f0c588888710b6216420886a7001941ae2ae8809162e158c2b089a3047627bc5888ecf90f63b3a793c8931e4d25f645a879112f939264048b169ae71f4c5884c6398c620542ae85630ac2268c2af8805103620246de8b17081a150c1058e4920d2378406d8d72a0d320043f388610a661cfa724c40d04823f5c7248c6aa0cf1a9c7a44d73881a28446b99065910e2c42631c55d18c62a9c18c9065151d318e188855d0ac615844d1880518c62a3c197832b14ea2b540fe905787ee0c1a631c3110aba158c2b089a3100a318c18583071b5a0fdc0608ad520ae0cd453a4c63862206f40fe8c6314ea0cd456a506586220c7c1928ad514b60ed479e50638aba21944368b151622275456a500384b6400a830c23b07193cfe595863f163d011e0238f3e9ed3011c7b44f27808e3c9a767c0471d9d00160238004993b011c64e4c91808e3242643c047190d32160238c849807011c60147a7808e1e9a640c047190131360238c4c981b011c6064c25808e30926c5c0471b152ff60238bfc97c7011c5f14b85808e2e125bfc04716fd2de60238b788f77011c3dd400d808e0032005c0470015003e023800e9ca7011c72949ef808e27ba5d9c047176527a602389e893cb011c4f24d83808e360a4efc04713bd276e02389da93b3011c4ec49d5808e27524e8c04713a1273e02389ce939b011c4e649c9808e27224e2c0471389))))) (q (q (q (ReplayFast.packedGroup 6 0x202c40a90651316296c56a8a1116162c447bb87d310b21a246b48b151f962bdc7e386b1161241b631f8c349f8f003c005800d134535a619b8d69157d3dde19b880b157e0f8442a8d57162a35a66bc8ce29317171c20981a31316214c42a8a37096e42742d988010ad23f1c39f4a37948e1cc440085b29317068c2e3841313163ddc42c498b83460ae42e38d6906160c444058c4b0826419420683e101fa1a2435a86ad1ca63d440058929170600346d98a37107230d400b898b0c7e3f2c4cd506590c632d47bb88590d6a394c7a8900f90ee2e0a7bbcbaf0fce1f4c84e8f4980163ae600680169ad330fc5204cb595aa21dc58545c78572068c18785c7041a419c51e45c78572068c1878c4b01fa202c65a8689041a28f43f386b50d62296c584885b0b8e2c2c56a8b151a1f190c61a4cb58572068c187820d1e9228f2652c20d170a16ca634c08701a9315e1e481ac9847241c1b9863d1d7120e61cf8ce3194a24ba2a3c161018d1316260900f0989068e0d180e31e8620e45e0873f096e16a42a34bc18e1a1c2c01a48398346038c182820d1e9632123fdc9e1018e014c0f946ef97f2375233ec3390076206c61180f484570ce401d8c571035068e0d1868901fa03a404c8095011a004c008880b14b60ae41158ad50dde104c17d88551bc235d435386b116162c2461a867d0c7a18fc58a89ff15ee20f43a989cb0b251bbe07e880b14b608ac56a81a301d2026404a808d1e860ae43778b150cfa2c2c832885a8cfb1a2461a863d0c8619345848af70d6218e42c98b891b09171e43d8b108457068c07e80e9011a202c7a18a5b057220542018c99067631d453a909b162a0ce46f086a70d6228445858b092146190c40d898f17f220bc1cb82e883a709ac15941a390163d0c0d18ad50806074a0d1c0fd01d2004c0d1822b0a5a171c25c422b90163d0c47780fd14b60cdc074808d00220ae41158ae71aca265445e867d0e7e07e417e820514ea00ec5e082ea8cfb0ae4380886105f627fc27dc74d162108ae7a182b904561c0443082fb0ea627fa115cf43057213ea0d1c80b1e86068c573822b0b8e14e42a345c7895a151e6dd8de08457202c7a1822a89f71cfc3a282fd040a27fa115c8590ff62c420ddc5270971068e07e880b14b63d0c47783371aca265c61088150b8e03a404680cf0572068c0dd82ea8347202c07e80e901320ae452d8f4311de0cdc6b289971842263c613808d03a208ac17481a315ee2eec6ba8b0c845720542e38337019e06ee19e82fb14ea217c01d80f71622065c83641a3901603f4074809905722e245878a5b1e8623bc19b8d65131e2fe461384bb011a205416e81a3162a216441c887d0c1a163a0d1ccc120e22c3207ec2b910160cfc63481a31eee151c06d80df1e86426c64281bb00d6082c38683070e7e100c25685270a6614b456a8ae701fa08ac27d8b0d11de19f48508af68cfb174440d898f184e2eec0e882ea89f707a4175422b90162afc05080bf0182040407d813915ee174411586fd1a1e1bdc4318b150c7a35a2115c80b15ee2c2c65a88771612206c31b898f0c7a2e1a0ddc54701b63ddc15c833f0346426c6428f43101631a406f8abf01e2115c38584b30cfa1cfc05080c103f20c141028a7503762b5419a88610d4e1ac465a8b088377202c21181bb03a7217c4448b108377202c57b851d140e28cc4e988150d121a9c3588b0b169e2c24851863f0aee252c5ea8bdf11ea25a430b8eed0c2a1b3c3688121024613ec03b88f711f225145be88c709b608ac0e981baa137083420983068cfb1c2c0d1854701b63d0c39f82050cf93d0e3f387e91bc119f6385854703461cfc182886105720cfc63481a30a8e036c06f870b0e7e0c141068f77190a426c00a852f0cfa30dc4ff467d8d621a9c2978529057231d400a867d05d60ba44ff8f432119428e431885aa137202c53a870b15aa4284430880b15ee0cd455f88150d4e1ac45858b4f161221dc31f881b131e2fe44838b150ddf0ebc58845479eee068c19f82b9101620541858309212208341058415006e290438584b30fce42742a390a10dde1a9c84d50a1840e201a84dc6f10e8a27fa379c8a910b11bc6021860702251bbe40a909b0de221622a3c1a31896202c19f82b9061608347bb820b006e0c2420a8a410966427456a909114ea0cd43f380a101824284236856b161232d435388590a721bcc2a386ef0086045265ac80b15ee20545858b4f10ee18fc65a881aa1430cfc15c830b1eee082c01b909f8e16201a84ece530ace16ca7bbc33f0572035c1858309034610545208413016a00444058815040a1f9c7bb909d040e27fc3a280430de2044c08688590dc6181a378c043022604343788606a13b02d406b82b9067e0c2c1028011057235d44ff509b8e962c427bbc569170a1ad42d941a398d20cfc15c880910162c5c5678e850b82037c10682050416006401b8569016a3af404f804302fa04345bf841d034604f200cc809040a2a0c106880b162e037c50e8a4908ae1c2c25a856717ea3af42d785b3160e16d42f58689030a2cbc5208b7f1c6e2c8c239863f0aea252c4a888f5171a185c7768123168a1d0459b849f0e3613e400c4c69867e0ae4404880b102a427458b8e850b82037c106820504160fdc2058a4116fe2e1484d8ae316462fd45838f7712ca) (ReplayFast.packedGroup 6 0x21dc2da81f906721a2439b8c35103626544cb88bd18421b6457a803b0456086407c80f704b2021e04387ec8db31c2c5e384cd160e38dc31f8a470d5e2c8a17cc80901fa062c4058b170116061436c8a41060a081417c81b7057216bc404880b162e1a8440a8733168a1d043a5860f140227fc4b285871c6d1b66404818b011606dc19b818507c21a244058b1701fa29a415c82cd0e7e2004385870112ca2cdc04280e3187216bc1858a8306220cec5718b450e961b6457a8d650076263c4ca8999184e22f4460825b0fda1a8436f828700151fb657a8a691aca265c4b68c210b6a29244f68815165e183c0cb8c350ae203e427f814d16ed098657185b515062cdc3448a4913da29a440a8af50ece00ec36c8d65131e26544cb8999184e0984610896d11821b7c59786bf0c1e065c6718c350c2215c407c84ff029a258a36fc5df0dc21b7c58387ff0f1e331236ccae310c638d443b8b2f0db220f43b98f36866f061429b829505c3002c0078964836f022c404818b10162c5c105870d036e30e40d185a904fb029439f41b79012062c386820b0116202c58b80fd14d20ae440a8a8302862bd42ee803b036e128425b859d0b52168c187830b030a003414681cf03a207a41708b3704fa25e44a184c108e612047ae427d8e362eec2398f5c836f1c3410582b90e7e14dc0528543030637842e38e4103d21d9a0a1c809031602ce3a58b44814b14dc0c282950019022e0c5880910162c5c3f884af15ea03f45348a33096e06dc0598a8300761c3410581b521522b8c19b85dd09421fb41f08a4913da0ae4406881b131e26544cc8c2711f622f44a088c1014a1304261825b019e13f429d830b11c205942058acf04fa073c114837906e2022c0a188e284fb177440d8995117a00ec0da8809143a29244058b1703a207a4115821b166e09f4829848112022c1c02f8be90a7a2cba470c47310121c344058b17095e2bd425b8815175e0034143828d039e07440f481e505c22cdc3b384810e322c1c3c7820717d2164c3ff89ef114502ce105833d187207840c08de1050e4142052c3370bba206c4cc88c1132e30844ca8941117a287452489ed162e0b3401d867d0982130c07b80a108e613f40c88197165e096c66c88b311be02cc0528b07040e3f0a059cb7d08ea02ca12dd003053a086a0dbc80901fa062c5348a3310162c5c3f884b721522b8c19b84af15ea177425a84a10fda0f844b280e30ad230e42d68a830076206c4ca899713322504610896d11821304261847309fa33f458384811aea2cda06ac19118fd01ee01d807b085208644d0825b036d01ee14e8cd9008a23844a480d500ba01ea67ec03b0ad2287452489ed0bbe02f45978593032e3c5c29e863d01ee03e4368842b053a0a6c0b6814b11a51fc651988090316202c58b90a70fe225942b390b08fe3202407e818b21462b8c3f68a3310162c5c105870d0e7e42b42d985b10aba39dc4048a69066e16d440d898f17aa2c1c14a8815166e2d143f7874b0faa1fc457a860f001a12040bb8cfd0ae942b6404818b1466202c8578b16a147202c404818b162e28cc15c833b0802428c5a250a781c615a42d947ed9012062c3f6908595062f363a68b448fdb20240c58e77042220240c5880b162e28cc853886301fa2f3485888010ad2159c4b2820b0e7e421441e87ed1689421640a82b9162e429c85888010ad2159c4b2820b0e7e00fc8568c8d21660c2c19d8ae310ee2cbc33b89e9018e4212859c2950302370c2cd8de10ece14ac26850b18b6642be0c08dc3168942b615c820717ae27bc2d9858507a20bec1744bcd8316202459b880b162e28cc853881710c603f453484b721562c1c5e68671165e21dc57190a9880242a25e6c80b0316202407e8a6910c6205c58b8a33214e2cdc8558b07040e12bc25a8bcd139639225e6c4b50572162c2c985a10bbe02f4597896510ee082c5e68ae2a15720244058b17095e2bd401d84a10902130449e8c2717aa33142ba878f20512fa61038be8a153290415c833b07fe378418550a7857238d419d840107fe2d1485184b7214b003483850a39b8616cc18585690ace3e2e10589649b87038c18285c71ae72f0439f4a339012062c4058b17057228cc6b980e31782201c0718bc101ca159c4b2820b13a7274c39f4d738a8616cc65dc5690ace2592519c2b9096a28cc18785430e7632ec4b24a338572038c2d38bc1100d281e3f087df1bc1274e5a285c78faa1f5c6f0418b8572062c20a85c701ca0c3c35b886113171adc072841500da150c39e909d0b6615a403345c78316105440585c7162a2c44477c7d3075d171e0c584151016171c56a8bf303062c443e9888910bd171e405818b082a03f452d881510e623bc2e3868902fe1aa43598a1116162c240cb86430da225a45fc8907105e2afc1cb8c1891df202c6b945c78316105443041a385720cf46e1418b81fa202c0d18c4b0b8e0f84206841313163e2c52d89d31466281c56a8abf1f8e0cdc28e87e70d4e23bc7df8b1503160cdc588874b1aca2b9a0c5c39f131e26645fc88fb1182241c38e825706e210a421581490a0a09ec0c588d29f17262c2e3841303461a8c7bb8f8b20e312d425b800b00713e2e84e85b3100215a47c58a0c9eef082c386800d0fce37fa6b4c15b0355262e2e38413081a0f840d18c4b01fa)) (q (ReplayFast.packedGroup 6 0x38d44388b2f043203240658ebd068a06a4691815f08aa0abc02142198142038c16282ff0e96086217fc3432121086657a8b07153a2a0c5ed821885f30fdc1c7427d9012062c58380190142206440b807b153a202c58b827d0c7a05842bb80cb019a255407182c5123e0b4c3a08b3703ba2a0c1a4909084fb20240c58b070032028440c886300f62a744058b1700fa2a0c13e8845072e057c16880cd12363af45c68af519aa08620c5c01901422064431807b10122a744058b1703162b8c71a8877168a2cbc2ef86711e4e162c567847307320b4448d8b8d05ea21143c787af1c510bd66c1883c831720240c58b2f10e22d144ea8b4a84fb1e3c3d78fe5166d097e2388e3709e50966185830701ca0ffc6e184b71bc1062e404880b162e062c06f8ebd17ea0d1469184b500863b04848418b9016202458b85df0032218c03d818b04b208141a1827d1d82097c64c830b002206041ff80c5001a05640b086a10df109f600984b5018a16ac02a815902c21a843a685550dfd097e760830b01c6259212cc80914d201ec4058b1710c600640c58af5150600ec2ef80a11032205c54e81b70e822cdc0ee82d31d9a264448d80cf120624f45c685af1c8e1c64250873505321e3c74784c2836f20245a2418b895e2f1c6a880e501c61a846f08bc11b56031410683ff0ea61cfc029815908a21d2c7e0414b978e038c5e0401990120064085ca8300fb20245e640199032205c03d8809153a202c58b82110032033c06f80e501c62f04534803f00fa07e418282fd041a082c51e8b8512ca042c0a1ce77166d042e22b8a1d149227b40ee810b184e30b438d8719059e0b4c239850304be052c051847119b213a45be8b3f119622fc1188ace8217218c4748903042e085401d829915ea022c58380ad01e60624213845315c5022e6a885e10a52287a03ec80910162c5c00c80df14d2038c5e080e5019e206440b8a1d00f62a744f68b450b8e1cfc3a584a1096e12d42d0874115ea37844b28b37007609e40da81dd00462c1c76680a31322240c49e82170982414c23b899c8033084440c881700f6202454e880b162e205400c8803058a0b0c1608ec1159e12d42d985af00fa1cfc19b830d02860da4085808a828714dc4318815068a29a40c586990d4a177c37185e71646003c58387d705123d3c3b3845116960f3c4e7407d9d8212d4161880310c60bd417f820d190e2cbc43b887115c62d145a58e63139a286c2274019842220244058b1700f6205403e801902862b8c1b4887706162cbc106820b190e2ffc4b241439012202c58b814304161c342a1840107fe003425b827d0b65050e404821100fa00644058b1712ca12d42d985af02860c3c1068c8703172d143a58809165e21c45a58b45102a275430740fd88e6123407e41439016202458b84b50e1629a440c807b153a205420083ff066e003c39f8e370d4214bc0fc8473099a183c57a8c37007603f659b81dd1886085a00cc80910162c5c75e8043011642541a28acf06120c2c00c8f8a8117218c5718e3510ee2d1459785eb0b5a16bc08786a10d4a12d40d286e512ca27642a1800d014a021e14387fe80fb0844404880b162e004404f807d1d7a010c0438ae310ee2cbc2f5901d0b5a16bc087817f20e20694106813d08123f72043c34501160c2a03ec0110422218c404880b162e01ec03e80fd1fba0c2c0be83f708660ffc0059071214e1a843558b2f027a21c40ab808681fb202403d880b162e0844008807d01fa1ce42d940fd841a004440a817f190e2e1459785af10e22d145a589d50e96183a045c20d10c60c24607817d16fe329409e8c8702ae05545978871010f21045a5407d902a2b8c1b4887706120c2c597817d041a321c652407b9012202c15c80fd031629a458b808b0d1206dc65d8087094212dc2ce85a9096a12bc5b18c3915ea2a0c2ee803b067201f41f08185215241c4571840902862cbc34c807b10c638d45a28259013e31ec09e8b0702ae055485588450f5e2cda12cc80910162c5c2578af50bba02f458390ab04331d0459b407b90122c8c5678339007617740428a1d149227b4406880b1aca263c4ca8997133223ec47e88bd1282308446084c10986096c27e8219013e028405e867d01f22c1c0c8847500f5086627e8119027a0de430e813f08b2147c66c894516fa08c426d41438bba21dc0cb8c351aca18f44ca89971282308426080f908e602842b9858d160d01f62d48c3915060ce42578af50076177425a8cbb0b3a2d8c15c830f17e608346438ae3170a2cbc43b819702fe359404f807d132d021e404818b10162c5c0db8cbb01161a2407e8a6905720b3417c81a31506050c4b280e31fba16bc5f981f9041a321c2da8ae3165e21dc0cb8087178e2c1c10c800b02fe1abc04f8b23014218fc62e857684331a24355906d1645050e0c5880910162c5c0db8cbb05f2068c541808b01fa0ae43858219019e060c0a18af504b23784350852f0a6e38dc39f82fd0db227fc5978a690bba028433e886310ee21c45718b4b182a05640d646d9986e1ca46684259841a274a059c80901650866404818b10162c5c0db8cbb05f2068c541808b01fa0ae4166830f0b5e2fcc1068ae3190e0862043ca69165e065c43b85b506722bd401d8d650456265c4cc8c21118203e407b8ceb010d08665348b2f032e) (q (ReplayFast.packedGroup 6 0x1c2c3a6801685a7104c83880c90fce042c42b800f0b6615744cd427d840a200c16282c303221cfc3f482c3058a201440182050e7e1f9c0858bf117a242742d985af1326248c033899b0d121a8c2f28db305b63d446878d4284ab003c258909c81671d4c059424390c6090c2098403082a32d47e387e72015090e4318c01162102ce059819a8457105406d830c8337202c27d40b3800602cc10282c300323ddc209870d0fd21cfc18781438b523f5a059c00301660b140a18191896a00e20a1c2c51006081439f874d0fd2042c84e8016821703947a140b3840a15c40018815003201f42099071019202cc39f874d0fce03f600780168193429c35a800a81671c2c4008205003201f4209907117822d8c18585b306921a8c307407d80320c3c7ee8f431782062c01a40298baa174452b4019882a0b92001c809021601ec4048a9d10162c5c0018cbb0416201400c830f0052086457185a3036e2b3c1cc84af15ea0c2c188855d160e34940a140299012202c58b80031976082c402801906160c4418781b50aca2c8c2ae8b0710022874524807b153a27b439f822b0b6216d40148a690bde0d141a485eb15ea2b8c5418b2f10ee18fc40d898f17aa30b42ba8ec9074e3aac23e900c805301f440a80f11016202458b8019000632ec1058805061e200439f822b0b621574059860f15ea01ec54e8b07015a16d414a830b062215945918a8306d22f6c12183f7087210ec59b800d159e14ac7a786fb169619dc4e740199012202c58b80031976082c07285a704fa2d12001c07b10122a744058b1700062b8c19580c90052037c07280e314d22f0400c81f9041a08141058b85147a2a0c4b285ab0d561a8471b868916462cbc61a80b30c7e2bd4583803b01f90066404880b162e006457a84af03350066014880910162c5c06f8a69019201ec54e800315c6006440a85dd0322066c25a8ec1060e2f341b4419b9012202c58b802901ca038c5e089d28323038c5e080e506560c0440d898f185a06442d5822b0e7d064625b84b504aa2592014c0c900f6202454e800315c60cac00c8a1d13da202c58b85af0b5a12dc25a84af1d822bd4014830b061e0f840c28191123624546168b8d118624bc4c7881b1aca17442eb8a69160e2cbc80e8b2305a602dc4b281b50e1a0034204828d159e073c1cc81d106e610ac5a2811f02ce048c3a0819b166e23dc81c8b7c85a709ec63d818916960eac21541919016202458b80c90b5a16bc25a8ec100520c3c0c283e1061612bc57a84b700f62a740018ae30656006412a907112ca10240c88acf124a23ec1cc8c1b125e0b4421580a1031209ec6b28a6884f70d24021810e84ab1c340068409051a2b3c74581ce83230f840058409159e0e641688b6506e500a6404880b162e03242d784af15ea12d476085ad00f62a740018ae30656006440a820d040a082c5c28c8712ca06140bf8b2f010a0c2404f85d710360da4050898f016e2f546168029160d032603d8809000600644058b170192064439c85b5153a2b8c1958a831036263c61684b51d8216742d0830f036e2b3c72b8142832320244058b17019212bc57a84b51d8216742d085b500f62a740018ae30656006452489ed04220814848830f06920f8453481b7159e0e6416984291de610ac59781910bbe2c1c05682d1122a24744618bdf06e215e412a827b08fa22c2169c32b1af106de25b8bb30812102c51b40c980f6202454e800315c600644058b170192033c06f859f14d242142da832b1016202458b81b715ea00ec40d867d132e02b46108b0701ee177c0cb8b2e836f16d4195880910162c5c6a885e7160e2cbc7138c21132e206a064c5b500f6202454e800315c60cac00c880b162e032459b81b715ea17bc5e38a69160e1d4c7e28a8284b32e5c40d41b79012032459b85b5036e4212115c0a5066d06de03d8809153a000c571832b0032206c4c78c2d184e202c58b88150422077472b81b717762b3c0fc8b0705822fd41b4830a8193202473b40038006032440341b780f6202454e81dd065e202c58b881b0456263c5348c2701be2fd45dd8b0681931ccc0644003901203241028a83003206dc001807b153a202c58b82c106062b3c2d785b5065e20243a0881b166e263c6138c2d03ba1c6450482cf0f1e2d2c1cb8fb6819300640db800300f6202454e880b162e2054064880305861cfc3a5874d0e821fcc3ea87d70f961fbc5418b3705c22cfc19780e5080216bc2d9830d0b6a1a940bc83451036183c228898f13aa0e5c5fc88b516950326001880910162c5c121827d04b20b841ff87d7019235cc18742599012000c4058b17048609f412c834514d20d0c541831100f62a743ea874b0e7e2bd43a0870b1aca2cdc035898f03ba3f748538c27086e10ec2948d450e3109f6386873f0faa1f5c006424381ca1004187400390122874524807b153a27b44058b17096e12d42578ec115ea086464c8a83065e1ce412c830f1fba0d1406780e5190a259453485c7054e06d42ee8d65052e1d0433e898f04862cdc0518c27185a2cfc0ee90390f521c64001905e843312dc20083ff2149053e49d88c88053287452485770af20b4c168814f0c7e00a45918b370e0237220c5c4b50e7d0066404801916890326162820d07fe3f7200cc18b0032205c431880910162c5c03d827d1696) (ReplayFast.packedGroup 6 0x1ac4470881707fa0b1c00889011bde157c1c4837d025e18cc40384dd0a62070c67a88590eca423a480c015102e23de3a7849a8b7b23dc2de8a590b862bea2dec5b70b7a297a47bcb0b15ee173c52d48e191c21374471d0771085238631b88dd86fa210a46dc7290e0e0b1c00a84970a12143c31b853907121ce40e748cba05a2d0a464cb7110562b4c3268ad6916b000c55988b190262c4a40cc6330abe127424d850f098e14e240bc003168120361e280588fe73d9c7e847f1830205ec1ca47ed82f6025407746e58cd2364a36fc1dd064e085a36cc89f1f3505ae2b5816a831b225c79489ce82db0634368816d01ed0b8600682e08d7b0ffc229467d87a21ecc41f46418576401a2ebc55f1bde361431c45d18ffe0a0c1318759056116867198adf10d22d22281c55118ed13ee3ee8860875f201c15e82bf00710cd640182ea865f17947ce40b38bca0964060858f0a2a27bc64881eb05dd000e406800301662ac212cc0c120b1081e39f87010ecd032608f8e6c816720244068003156e36f43e980b31542222461f885b2126101471e40b3901220340018ab70fa636f40598741066a081c06486890d461adc35a86ad04b22aac5208aa904060a2c1728a6d156a13ec3a5832f15460ebc6ea44fb8c86000c4068aad0e1216845578e4b170226ec4cf8a8511ea13ea064c207101220340018ab70fa61d34064870d0a0515ce148820e81931d34406800310122adc10387d30192140e107829110c10ebe2eb8bfa819320340018dbd10122adc3e9874b154603246ab8ab5040e0cd43a08aad016608240e381c5001a0cbc25b83af134a20ac42c8887155619345108aa4875f000c6de880d1176306c662881b154a16d45eb40c9800620343a68a6d10122adc6ab8ab5040e0cd43a08aad1b7a02cc3e9806d1726083c54f870d038a1d2c551832f13761c7454289a51176306c6628d65154a294406080c8865f1e3c3c38e4a84b31adc12c4207901a000c1d78a8510122adc10387d3065e2ad443d885b0b4236f46ab86b50d6e002c2078a9f07c21ab455486a315561a240428709155e0cd43a08aad0166140c40d85d70e962a8a281c3990a06203400189fb144e271c4c789991836309c61688c11d021ea41688ce91de6190446e4503901a000c4fd8a27138e18fc2e68d6b1d010cbe00182070e1220341d78a850e822ab46de8809156e02cc72583ab16e2269448c89fd065d081e4068003075e2a1419a8741155a36f44048ab701661f4c405874b0e9a1cfc5518a6d096a07742818aab0bae206c4c78c27185a2eec72b8aa5153e081c7a288068a072ab405986a3110e355c6b88ab51c9626ea1d7c809101a000c55b87d31b7a0ebc2b985030ba115ce0018dbd075e20244068ab70fa60cd43a080b30ae6174655586a31fdd15ce001880d0b4215cc39f45a18e1a1c2c4c64573800620345568dbd101612bc0c88aa30e1a0af42eb881b131e2f5468890a11549147e38686bc8a071f4c2818aa90d5a355c55a864d154a147c0c8870d057a288228fc73f17822f421d7c335101a000c6de8809156e02cc3a58aa3075e1a2435186ad15562aa42eb881b131e23f427d85038c7e190c5528ab509fb21ec7e544fb857e000c6de8569101a30d430b8a51023202d4261c0d9013d0ebe001880d0e822ab419a8dbd10122adc0598d57156a0ebc52885dd1aca263c6138bd517f2130c5528481198a15d47258d710c9a221c55544c3857e000c6de8569101a2ab405e8b89155e392c46d8b80875f000c6de8569101a03642d685b50bca17ac40d8aa51556263c2408a2c866b20340018335065f1d3453642598d6a28f2121c48112e902ce4398877156a2aac03dc6a31aad000e40583af0986000c3a08b0c8007202c03d83af151e000c26187d320222b540598a75048613ec12c885b10f62c541d58887065e27f4616898f1cbd0966197840d0826105455f8fc70d4e1d2c3a08b5104b22c3227dc80b075e000c26187d310c2104c20a8fc710b2221c585888915aa426455f8d57162a090c0598a7500f62a3c19784fb161a07744dd87910c361e3c58786431bf62c2227dc7410987202c1d78b1088fb035c1b44475858a0b0c16d445982fe0b041ca8df104ce092a1d7c0b3000601ec406880b075d10a6594864316390ebe12a86b70d6a0ebc42a885100fa33cc4018a4680fb1adc35a8427041a01f440182c303221cfa03ec20d061e01f42d48cc8884f0b14005820d1fb90ebe12a86b50d6e0ebc07182c50016104c82343af84aa1ad435b86a3075e216c76d840d0826100c7d282d3065e24a47bb8c85148e2e0c832870115b624dc2da825984b2395a1d7c2550d6e1fa43e98e531eee005a12ac42704aa0eba213c011214e109c209841520e1109e85382c510c21cf47ee425584aa21847eb810b0a8606442d9909d100a00dc1874255882610544298f7720e2109c035870b04aa0c1439f4427990a28da1d7cc3f10ba21641698413082a1f4c7bb83a78016005a19cc3a301060cde47883728657037c2f585b11bce216420a8bae85ff046462242e58fb60eba169c413082a003a13ec591197203120cdc5930202162a0a1c6a71f7d0326405820710361c5c2da8d368167000c059819b040a09f400c80c90e1a3ddc20987e90a86050c39f40c9840a09f400c807d082641c406482d30e7e)))) (q (q (ReplayFast.packedGroup 6 0x35ac0388ec91d9b1a646b24ec99c961b043ff88a31b263b065e085d69ad710e42af80711b0a18ca5f4c45f097128b608c87670e7e117c01c809518722d0c4ca8e230673000c56583391531012621c855f11b6175c0be8bc1145a1ac442b88550d3a1ab45208e4b0092003c0058be9027101260be8bc107c20a1c20984050ffe012422f8d6a9cdb2b7443a8b28809311cc034809b1cda163c411875113fe012454b4e6d813604644658ec1192a163c39884cd0c1a081c24c8c5d1cd93b0654b8ac916863a2e71183389cdb0d541744e4b8996143c2a94a2d8872175c0be8bc10abe18cc2848461145925760fa8276927b2d8c5ba443992ba10e446d8e8b127938de3a88fe0927b38dc7258e6d07b22f6c47b893d001d3aae2e58b0a9d1f15b400b4e6d87b239b2745c8db087225743a48e4b9c6e0f645ed8e4a9cef003c1d34e6d971e18cc2b580169c97392c7178e638016397e0018ed69c970f643198e478aca359271bc3d917b628742068e351c7a37845e88d4590263f1a4aec43907b2236c14a82911a1e18e409b806908ca287439f443b8d32370221cc3d917b6236c21d895d1a8a108420e8439141e389431986ab1aca224441e4c75857231d26a2c3d917b638d45078d450c6d25761ec8bdb12ba108420e843919d6283c712863319771d3c717443999760f6431c8637100a15ac2b2856d093600d45ba8037099a10e4185495d87b238d42398a0f12b938d635886331c4b15ac2b6806a92bb27ec31c8637001e002c6a185650d3a266c4d18f5112ba24dc2db864d19523892507c00f0016283c24e4e33800625ba717c6ab1ac938a644a87fe9af326244214d65800638a45a44d4590aa20f221dc3d911b6343c31c8d451ac910e621d84389783023c5e04d738b5e02546b94d6587b2343c31c86331aca01b46758291052a1d3c1ec863919d635e45a280031c53203c5894d79899a0f6431c8a1d0b5e025401a8d6b88ca1cfa6b2c06d19d6104c356874f11693516036874b19d534de04a80e91782045a687c56b0ada01a221cc4390dfd33f6711882c99e738bc5a54ceb8936127c0098a0e9977132c287849e98bb015402b83da943b131c22f849a91b7236c50e855f179b0b1c4cc48db91b6287464c800d051a0a542af8c5d0e0e124c3c38bcd1b0a32ec3194ce99562338e4098b109977003414a8015199232d62ce84b8993306140be8c9e979b157c0088bcd0bad32167168b4498ff27b463dc00318ef20445594c5d98ba1c4460d4c5d80da28742af80150022175c09c8bc117d30154516cb9d0931287646d8015145a2fa4383872918ba003409a81850c6e36142728a1c98bb0b1c1488c438482073a61bc40f082200325f4ca2d11b600541ec849b098e2fa40c280a5199200324b1c96316852fee7118b4297d318dc09a8be8932b26545a14a2d91b628b45fd875b0eae205a40dc81b1681306e14a828d0f0d2fee46d8a2d098e0f645ed8be897e3227c3ff4be9801a0a546644a2d802a126c24b87070e5201542848a2d17b706140be8636945b00440068a4102720a3431c8805039d286e20a84130019236e46d8a1b145a1334037855f002237bc5e6c58f1783054c09c4a2d91b628b450d8bcd17812d465a88af1162616fc5954bcd8abe01bc03884210e0e2f32524c865169229245a54bcd8586201a5e0c06f11b6286c00a80110932015409c8dee945b286c2af88db00e201bc00886b10c6637bc26e852d0a6204e40a98a2d173b13342c7404996722b245988b4314fa2ac43c883a3009128b62af801509321c1c2c78a2d173a2f0440e88589783201c1618b16838f1cfc0e38806973b1c1c40382c310b2222420b4a2d97a228842f282c31935286e00a8a1b0e0e1ca451684dd0a5a14bc7828497099a1d5c5ce4bb38dea10fc37b4b9d955e2d044058b10972f2d945804b77822604540ac80ca96cb2b2456e8a9716523ac45314b179b7a2d02379c4030de52abe2b285aa945b236c50d806f00e228b45578420962b4234587c33b05cd2abe16187290e0e01c400a8dfb0e8a082c24b81cf00ae0932524c871165d28b650d88db00de005400889fb0272015450ec745092d24ee49d8afc9437236c038806f07b2004400a849d00aa04e44fd84210936131c31b86390a6e200468649fb8d6218da46dc2c7145a157c5ce88db0e92236c3a68a2d1bde0df455788db14921aac34d85290a6e28744218071002a27ec02b8aa290cb219450d8b4690cb21944358b2c96130d447b74aaf91b628b42af80150c661374551c74b09312a7e2d08fec9493157c00a86b1103213742968499099a16ac519c40d116928b646d8741002a236c513c74b0935206635887d9103128761fb8dc09437219c59549fb8562228c3ff49ed80062d224e9c35718c5273e1ab82e6938f2d14588868f165126663868806932b2d144338b2892c72d144348adc91b70b1c4b1870711b623862af880691b7258c47088db0d5614cc29b87071331236e4b187450e521c1c1638015092e236c284863707121cdc0e7496391c226542af8def12c614b4317801509ba126426685ab12512676589868f1655258e4ca855f11c2258a4ccc9010e7d265e3268b28932b23841ec896313271594494498d901e2d124b1c633127b1aac494493b8c9a2c92494cb451247203c588490184163702470c8170e86) (q (ReplayFast.packedGroup 6 0x1454797898f0abe1974760900b030a414c82886c100e214dc210874f19ea3e4c4035051a0a6402c0c28009131e160c2af85151e5e1aac52085af1bc20a543a78f2f20a1414e76088171aca402c0c286ab148200244c785830abe14542e3cf2f0b5e1d2c2e3905199ea1cfa043c295010d402e805874f001214544c7901d8abe3c4c24c8013009140368068b2d10de2b82806c86910ce2b5a805c0090a2a3cbc4c7855f0b063b047f7c5ab1ac93e063a78d649d8300244c786670cba145431e8ec1030a215442b86b11c963fbc805800f001600347c08498a0170a1c20287ff08e6401e5a18bfb1cda20ac801c9a511761c5c5984ff9900e400c64a80971ff1400e03480ef057a3fe608783609fdf1ab47f28fed800636427f2c41311693b064c7855f00123b040098fbf88c20122760c98f0abe3c4400486670b06197428a8499098e3b047d2874f1f7d3f4616182c500d53efe5578fbf1f87100c45a46e197f61b827dfc4170e961f9c3794fa59e2236140058049809218ea788c06f02fa361431d4ec18012263c333865d052a101442c874f0e9622a272fc8911791380e4488e9e99770ab47144a0f95ba21b45a0498f8012145424f8fa9191a28741ec898f141e06146638cbb001d331e1488c99852a1cfa507c009134714541ec8a1d191a3ea424f84cd0e9e15ac2d58d65131f004c024856b0c76061446dc8570d62290439f4809931e1b865fc824990562d0a024c15702fa04e2004c8db009200244048721183609242468c990dc23ddc0358a0e8dc3157c64f838718250926404874504920614004804910121c8460d8d6b198e14dc50742498092202400488db02d62e3c370824892cb3d9c17648099cbe202464c80091c063f0c7bb855f0092236c76084cd090e3c444b289a29e233ddc5b14ec18abe3c4c31c83890e121e2a72fc809193200247018fc31eee012446d840d10ae1ab43588e3d16be204c4d14e039012157c004804911b605ac5c78633006a00e478984cd0b62268c7018965901e2592701c8db009200245c7816b007200dc64448098012012446d83d917b63c941248809198e14dc007849b00d61d3c72f4cc78f0a1e2440083890c71202614a8b5f00d10926319863710020e243c540098492002424688db193201243908c1b1012334c507c7431cc5202660d8c9f1c0604e40298ff90f0e283c4b288090e8625ba507ce03198d002602482490e42306c46d8ec1030a334c007800b0012283a760c04904921c8460d88db02d6283c3ab8b9d002e380e2b68e0300152e760be80670ada18d2507cd6b1f4a125a370c0091ad509267e188db0092283c64c855f1f8a0924009800b1bde14dc5e08b9d1e2109267e188db0092283c64c8fbf0abe092426684871d8201ac370896484933c4c31c813900aa014c67a82489f7f3f0c46d8049141e32642af8b731482003c005803919113c467888fbf09313f162af86330c6a3c4c5e08b9c9f8701243848c1a941f0f645ed8239141e38943198cd30a6e3ea47dfc0571ff5283e1ec8a0f001e18e424e88011f4b015c1244239852a08e47fd4f9b870e201a7c5cb8f04c218ca7bbc00b0a5e3c92658c2c119613c962b68f249ebb1ab445a4973857e25ca745c5b30b5617c4291404980921d0c7454ef38ab614e2764c7eb148d3a3e1ff86ab1cc53a2e21c80489bc7131c5574d6b8a12118424b4d4580062d1a668c373159502ee05e80bb07ae09dc02c4bb3857233441854acf8ad63a3a470c39906e510e63a088168833043c17d811685c301c420b404991b610e42af8c990092175c09b82610c6610641fc83f707fa370435582e1102238f220cc4390abe012446d85d7026e0984319838719321064567841f00d211944704acf8abe18cc2078e350d5a351471e44198812103420c869b0d320b84370c80f1f8d10662af8419100e11945ba85e316c510666b286ab1cbd09866c2846100d5012621c8c990abe0f8402488430bae20f41cb81191782055421a8f07027239d4266881d0026026c78984990c66369c42a86e1083a1064038829505220a1c36085e517c20c2c18882610673000c5658adf165629941b98de319dd09865678b3f04c22d22024c43911b6012419c8d6b176632126e1c1910b5d35ce15c82ea97672ecc64c892907fe157c7798ec09767157c6b98bb3099a370a5d9cc991d1636142928bb29ae726542af8d731aca1d3c6e14e8b8abe3d7431b4d7387fe32642af83e10962354483885e30ece3c4c2d983430c6e0c0473a81191c9a000c5658b471d162a626b5c049087232647648d73084210ec6b54f5d9782163a794c33b13fd3b2619c8049087232646b9842100e20a541438e4b0ffe226c63f4d738672012421c8c9911b60ffc6b98ec91de61d246b24ef387fe1aac2f18e629d93157c3a48d651d831aac8388de10b5d35ce2af8d730ebe370e78986329ae732642af8d6507fe35ca258c5ad17ae378407184b1007135ce8388dc30b650ce602484391932157c46d83e1083a106414a82911ad63b2419c86991aca17d4760858e945b131c5f4433980e21b044ca88a50672364c2f18825186602841888b431c4610c65648431152d0ce64ca8b431c4628b4266859d0b3e081c61c85d702320ce2516c55f0bae35cc263873114593b6e565843115313b263a484391932012420e8295050e) (ReplayFast.packedGroup 6 0x13ac81350a5854609da851c2b9067a0b9a850c1551af5427668f830ca12b18d431c86b11b090dde4308ff10c6d0a061bb8373050208ca6fac1551be9350e4388d42a127408440b508f900a3904687508595ba0f8c558506d948e33245065065811a00d21b3c36713fd417e3c2828f0f1541667e48068a0a313ec3848dfb004e1acc4288c890f0e0a2c52342038fd2080c39f492b92561cfa815c8611fe218ca805c1eb05cd3fe634c8bd69fe314c46c2424f849e205a507ca0f0bae163c3598bc09fd316bc0468b629f931c447e3d0870f0d093e1278b7f8e962dfa23ec30f060e11f401a4e478c663eb431c4b7f9e261f2c690424f849e391c5bf4fc5900a0c3c183833f1b693eb60bf8bc09f37201c399830e993308341874b7f9932093c004874b1e26126424d80551ffa38ac73a817f013631fc187820d16fe3592794cb2b14ca173c5814cf3822e28047e48112967f2cdc59f8b4b19e62d845c04aad90222ab2700cacb16662cec53f8b4715be2a643c88f869857177c6154c998e96289e78984990a2a18ca127c24f0abe289a617c00b0271283e3198fc500de3612127c0090e961f4c78984990936216c6e5886100aa015c7fe87fd0d661ac409c80110016093c14b892b841a22d2087d00b105e2e04563400992561d0c0878e01193215ac507846508be118449580091e52160c45f8c2f198e2a8c6e04f8185221cfa79cc35305d13ca649580090a2a3c463a7849e9c0324ac3a18e009e0b0b24747c2c7002d2a8e2af9081154616ba700c0090a2a24ac3a7849891e30aec4784df98eaa3eb2495c92b021e15ac64c8a0f08ca11846178cb1996231fa6f1c28d050e09da658c465196130be2b58c35185d357620482c11fe1326623284610ad61e2c60d8b5f071218ec0c28e00986b103c358800e985f3e6c31d4b83917e31fa58bc23f0f152abe6a88bc715471aac6f04a0f830a3c424d1c80705920b1c5b1492b9256205a4b2c721100d24ae3a080090a2a2a8a478c2c703e921ce4398b2d168e21dc570487390e62b7c43a8b2a90e721c44398ad691b71ab4557475985762592210c23b002d0bce0c08de0821f0024210872105e6306c3ac8743021d1d6600a804919a60614007410f821e391c3ac48578b0635723acc10f05e6108439080091e52162463f8c1b1bf637e4731410f85e610843908c1b0e52002428a863d10ae012446d87550eba1d6c78280430abe19a42c485830cce416c40387591256043c20389a3141d043e1f084171da20f5c15b817704ee043c1148fe910c62a5c5648b4320a623c2495c92b082e24e64428c2e8eb30b0c3ac48578c42215c3c248db80120bcc02488db08421c847c0855f127222d2507c2cb1af6301c00549d18e4237ec3a38b890fba28b403f873e9273306c20a88071fa20b147e3880b1dad01262b580489257201c70e82bf00cd236e17984210e42306c0048565100e012446d858320b616b40c08097134600d2024c01309da012246dcc8f1aba378a179c4210e860bca21bc89113a110d65a28b2910de2b721d7ca0f16890bce1d7842105e6117c21a872108323592219c66300b110660c286ab1482326400743af88420bcc22f8435030a1c8446d42f388421d0c1798d6508421d0417980091f02199c82d8435030a187c39487210d5629047648295051a0a1c39f8277075e0f5c7478c7e85e700247c0905b0b06162433484210926197421a81850c3e1ca4390863d0d5a215435888071c9610643ae882500860bcc2028433086e003449542f3900e0bcc0c28f751ff2105a20cc85710aa106458b8a1b0eb30b1400b4419830a1a243ac8f39010e010c7ba8417001a002c7a88ed71706106461a89389f7f0af415f8b62886b002421a80130ad63efa7d4c287044d3e9617682e7067e031a21ec16102c60bb221ac42100123e0421a87430879132e19e8d72887b31fc2c1855f0e4235942d68301100d10d60048f810842157c39084cb1f52157c788800920b6199c32e84210e521c843a18807205610147d28c3d087a10d413b81cb04a140ae4548417203b0a5442c4fa98e821082265c41309953e0621080091e531d146474b1585722c526a3ca971a8e2b22760cb4120562d0a4c7c33f1ae5132e7d28fd1100d10860048421099606143108239131e2d7c700c537001d263e21080090996188411c81851c02416c4d1865d131e145424c874b1d8237ec3604ec1830a1ac41d34e018a2a32347d4801519a6003a265c98f00123b042658f809bf33bc426749a3847a00343888e008eff0ae479444cf830205f403382c5013d132e00484211d82268c243905b0b12132c26784cd131e1454797901d0efe101c2028df90fc63d223bfd05b0abe414445a876520b20a5442984171da220940bb817d021e0d8431d8e1d0efe32540335059a0b6199c334865d0abe18f41f08ead10b2218c40f9059030205f4033809f1402200c3c3822916862a5c56483a311e3351c4788370a0b306bc20b8117183608e403480ed100618a404f505387460e7c5445051882a104c6fc87e314360e9a6fccdf91d5a0e9a80ec0090e963b0272dce5b1b622b7a805cac5120e2b62760c515203a127a4c7c42100121454797898f030a18843558239001e378424e8bc30931263e2b280090a2a3cbc4c784cd0b55263e2b28515093e160c2d544218012))) (q (ReplayFast.packedGroup 6 0x117c00a8e369c670884230856b0c7204bc36a846510da117c00a8a1d117e003c29b8e3699630aec1da8353196135e6110800910da15ac7dd86991a5b11943944a1d88ca117c246848900b21d4411b8807070223c413b828985122872658c38d05061132394c8bf1b81122e394848b18ef41e4658805897d70a9c2284b8380aa3bea5a5d00d16962cbc43a8ae292571d24436c22108c215ac436863291432fac6b246f7a0fe1bda436c22108c215ac0098b8310da18e436a8d7890df119422f86ab0d5e392c727800e90db205c43686b1044215ac23086d5001e1ab4232892a90db205c239800904422e0c2b584610daa11941bb8639002626247158151087221b4029845f0e9a3b344518e8f00e21f5c7258e3290db21b445083110e9a27b40018acb168e2cec5998a7f18ee1e4419d87171a5a2a62436c89f0d361144153800e90d721ac5a48adf10de2caa435d0d110da21ac56b50d1965e21dc57150a584964186145828f0e7d2e0e5c18816a07b080c3b34b83844215ac230846517061ab436a86b1001e24ae22f87db125540ae7b3838ca04f0edc658c23721492e0e658822087d72acc1f58ade96ab15ac5c1432396aa0c7c1918a6e9d1f003c15883d89c9f1f5c719c7ff143b0a1439f43d98a5214dc3ff43778ad61b54813905f001d08861bb824f07b228741108f8b174226624c9d00319f908861278a1d06ee0f647508639070208844cc89929c5f22046d049938e92264a50ec3d904420ddc12780091c5e3e2c50e82c720c138be75086d50e92264c1638dd7071a09040e68aaf001937e60e6880687b308841bb824f1c5e0f645c786330c6a42245d0813504e213ac1278e8f0a1237e400b43d99c9e00241278e3307b240ac110874f1e2540ae3a182209c5f08841bb8e2f0c661d3c3a18f129c5f393c004824f1b9a38bc1ec4e4f8e920882719ccaf0c5e10826e6c2c71b9938be31783e7071d2dfe1c1878a88430b1c2104a1d8c6618d4284812f00b1264e75083d99e4a005a110c24f001208846fd804f07b22dfc4c982c7048e00344e8c1350729264e110824f0e120ddc00b88198592201a1ecc3770442093c0278709117e0f6463f43e78592005a1ecc0090fba372c4e8422186ee393c12782210e96289c78986d507ce1d3479283d91c66126402b81f71c5d0f663a58f131e4a20643e986ad145a3fb466480688443393c1bb824f00120f642eb8135026e264c00b8a1d0ea6289c0ff870d058e2abc74782211b8a31fa557c5330a6e1cfa50ec70d058e175c09781350ece123c02c823b071a09c47c48209155e24a24c9d02b0d5a1ac451680170e1a00343f4906c87b3393c1bb824f07ce127424d83d9143a015c3a98f250daa18cc0fb8993002e38be7178f9b858e3a3e3868c43041200324c9c6b11d1e200c4c94e8f802e1c34621873720d9393e1bb824f0e421d047278e8f0bad3e2611d81ce9d1f04dc4c94e4f8e8a093c1bb87210e8235ac79289929bfb201c6e9c2c7191d264e747880686ef0ddc2af88f78e8623da1bbc4390abe126c3a583771325323e034806b00ce3b221bbc43907ce157c24e805709361d4c0fb874b143a0f642b6824f001241441bb801693f7227c6fe4377900a20041bb89fb1bae41a462149fb900a20044fd8395039e18b481e4421848e0e521f3c24f00120aec1f384210a2a162482d8f671ba61d62210c3e70abe093c15d8c8f0842393c266858710463c4c24c82eb100e3c9402b81c31f1207ca727c24f07ce157c64782bb0b1e02f43a48999002d323e12783e70abe0aec00490d1099a161c86f8f131e4a323c01a8f9b1c9d323e2af8c8ea1c30aec1da8b08a1bf1ca424a8758a1bb0aec40350d187ce157c2c7824f017a38cc647c2bb133132364d18d6488430aec4b243e7849e00241f38515191a323c7b38757183204dc21043e787ce126c3a790d095ff193457f4377826a1acc1bb50d7838a1cfa868c3e70936419e3a58816a087410c5584f4d826a1a7c31b43e78e860f9a4fdc38304820ddc4fd8f4c8923343c12543e78e521c84127800921a23c9402582bb0e821d1424b805507ce12446b28c7f0aca35ba621cc430019124640384911152216c42e9063159e1f9c7a6c6b300191246792869d20ce18dc7eb81351d710f9e15d83b51e9a0f9a210c729057612447b38759071a30642108680a1a30aec28483d91ece1ca41c68c190eb204dc340823f04760982127d0d12196093c86b874f0e923c4c24c851521b6178c49450db8abe391c2c750afa15e03a2710c0711c4143661068306a1af093c86888f6a1ab157c72385d71b0a434e0378bc0a1a31d0c12750cf903e0d347ab50cb849e00243a1874f1e26126424d80550a2a157c8298e47100e163c39790caa19b077430d50cb903a216a864cb610e2d431e15c83411ae6201c0e189fea18b16dc6a54eab9cda2d0a73ece7d15ce3aac57b50c39602265e4cb8b42a1830bb41738359018d414e40286390daa35ea7ddc8831f75093e21c824e9f7f20147df4ab9905e414c5618a871b462ae285fc0db1bc142f6564890715b942ee2b286990c6511d623a8806a1732aec1f48ad0a16f28f46f0830c86330c6454b50b5812a00d25f5c56517d542be0c190aea167099c0e7499d933a2d22858c17b0b6542be0bd8636a15b1a7c31b81730df542ae0a88d7aa04f) (q (ReplayFast.packedGroup 6 0x42a6163839285070a0c3ff4a298e362f4c5145093851a0e3a66fc63319be18da845c2370719360e33389df121a20f44ec8d8302aa41fe2eb8fd29ea3003c7a850518022031a815c55f0b1531c64e286210c460f0c11f8b1710060e4a1f8c3e107d20fc456f8ab3139a0d0c63844438586110a806c7a916c20ec2261c0b70985194632887971055401e1de81eb05760b9a7f7c06b09e13dae38784ed13ed088616482211ed6002a7d2c7f309ca1e2a3f9c2bb0fe60162787cc911081251e4a38f0e9e8b04d47af8d6a8f771c4416387ba9e470b241104f11881610245f54f0f96ce15040c786d29db3416c8454ed780163b622a6c54d0a35203676b8ded10193c1664888429df71f4415383f91e46114276bc38f071a04bc76b49f98e1e27e276bc23f00b13b364e29088875b0a741d6406184ca0182241c4830f2e1c5a74ac5510bce1bd22eec1dd0f7d00a60148a590bba2b92747d0a90611393e05e8fd29c97035c01a4b578abe2d5a722c1570c7538ce6b5905b1e1d38ae1d183709af341e417cc2c105f10fae1f58b489ad7416c64f496592ca38d2696c6b11f2934661c384e70c7533ae3ec885e991b0f0c4e24c778816102400646e985921ba2390c2bb026e1c845c749f38ad618d4319812f09c20162110c137171e3d7c1c7863b20b610cc0b1850b0d0d07c64f9822103e12fae0058ed697c715ac2b68066973f20141ca4b5585823d12219c65f08652cfe27587cf0f092c9e1fc8bea956b10240054aa38b16164c060860c93133d7c82d496589ce01aa450c4e7001d1d1602b8e948e4318ec2858f67054730641c9828d0495093e13883de844309c41c840098442145412787430546187c32e86670e9218f400484730e4213ec42e8885200d1c8612782210a2a187c3a182a31e5e42043a48928849f00241519093049d125e2b5800f026a18ea127c2210a2a093c79782a3092e157c2c18fee893b1c3400b4497849e088428a8f2f0546127c24e84cd0ad63fba127c2210e42125c2af8583091a323412744978e8a1c8415182210a2a35ac24b80130ad6117c31d815716aa39d44508138927b2b7c1d58a9891b720143138f5e91931d6415d82652055121601c80350b61098631d88c91ebe0b2413042a38442145424282a30c3f1d0c78843e7932a283c21a42a38546121411085150012199c32e88630e861d3c3a4849909162652151c4850e9e0a8c24282210a2a1d0c24f42a387ce1ab434c82210c46187c004858320b60a8c243824f1ebe2324164893c85470884333905b0b1219a42c1848507ce1ab434c88db0c46188430f85150c7a002423989651e5e33d455185af100e417c3a890611312207c4528aad114a0a8c0218b3f156a42342238117157f29f45a18b3115922a5c53181dd065a186a55ac44b1c8a037c7164aada0f20e424c4c82505ee38b459f43e7890a0884004898907ce271443c883f0786122c86543e7890a088428a83e71e2225963a1848487cf26243588a2d0012236c110863d08e60f9c8288bfb16621c5c5c689a704910f9e110905b0012188c30f8965091a093c46483e6941f22445f1498991b624a2495c451103e112a46dc7490909122e35886b3091521be5a08b2910ee2b7242bc7e91dd1171e1e18b9e890b205c1108515090a1d043a5849e890b205c1108583090a1234232845f0c3e145442b88db0d5e31fc2d788070606171a42bc22110ae1214232845f002a004c30f8d651fda1f6c403886f057222d2437cee90595215e40b80090442188c82d85150cba199c2c1848508be215c46d8abf046e0e4483c88a310dd215e00482210c46416c7af82c111691d5e7ac89a4890b0884004824f0a2a187c242849d092e25943ab8f04890b188c42b861f20b619744648f5f05921212464c2c704760e52242c0691fda24f2110c221002615ac23084650dc21214319486d869a42ba372c8c915351b8642186390daa201c1c08988890b0884230846506ee21b42b580130012121437086b10d66003c3a1874f212a38ac02a849f141e207483146e1890a24ac110846108ca0ddc43686e50dc211842b587430e9e01b467586388dcb11842b580130dc91b863708993156a2afc3a88743002a004c725874f08e62d0c5fd8995093e2ab402a8057057207cc7d28397200620b255fc6ab0d5e003a55ac45f154624a2556cbfb132a399c38b8b8d134e2d144078abf01062a3a551c6af143b178c55149938a6e1faa372c6391c8e38ac37289288dc31a6c34f800e890b24ac11084610ad6002436a8d79090a218c4ca86b109151216110856b1256121435686e091932bcc5828a81166a2cb43658a668dc3119445f8ce8890b12146bc822108c215ac31c812f125611941bb886d0dc228743a184650ad611cc5a28bfb117e201c15d8aad0e2e20445c68a85156a269c46446e18ad6118436a800f0d5634b2242c22108c215ac36a886d0012121435888850917418c00744859af20884230856b0c7204bc36a892b0d1211941bb886d001238cc4c980710d821d44245846508be004c45f880705760e0447880cb18ee12140218e4f103a207c2d78523022e06243704aff95fe2c9a370caef1602430c59485cb0dc23462727ce9f1b8e039c22788230b5d264e2b5800f0a6e00542398e4b058225945fd8b430e9e127c02b824b071a0e5c4c94e4b88ca) (ReplayFast.packedGroup 6 0x1b8442184e120ed45e613881f6a2ef09cc0fb517584ea0f7a5d2c275174931be06f8c6ea20b145c24f50e98d962ca27b1d0e9191937b6520830a98e300d401b830a906b159416382c916c613b463889c1106a3d8a638c37718e232fa645cc8b162d27ae4f58b42996701840f982710dd11df615d83c10efa438c6f6803700d2019c01a8cb28efb271402587ab0ef92e963e0913d174938f63599104991718a41c84a3d947a003c6f08e3d16aa322a8b9cf5f049545c61608306a2df1acc8b6c41110b9064e0c986d0991b20f4646883ea1e710448b64ff5a1e60b2409b8ff4a2db04d4210806d0d6644148b5c4ed092d43ce3f2824521e61c3c8b4c4ed0f1938d6358902509d61f8c5d88e251c6a18ec3a2913d07121e228b1c745227937c61648df11ebe37dc04f515f80da04d431a863b0a16381c3a2868707260584110915f09e20054125515f89da091c033515b8c063e8a88dcb411fbb222488d8d2d1b22449c7ee511b9112217469691268ee721ec33e89c50ee6340286ac4132011433e21a91629a9f10146a7506f90262ada4cdc00b001e266a804c8811fbb1f6c42d49598016003c0068958933700344cd42cb802600541654dd3904641ba6d6c5651b59325e1648dd280fb104c03e4459830a116241dc83b1bb51066434900886ab12d420c40b386aa02ca553c2c51fb921d63ee90ef0e12009c61f88590d6e21d244bc8930cfa27a4553418d912e063464b89cca12f1f7444188590d3a1c24353885b030a21d6520873f148e0a343c68c1b0a1a3faa3bec77d00b1088609b8220907321d441c506f868e433a676c86719d9374e4018dd285470aec1514d3782f634da258c55d096101f63f4807c838f1c340e34a379bc228da825c24720dd11660368458907720ec84b4f5b80ae412a753c2bb1eb539163818ea699631ac47224c4387f232c2464c05711912e762c490d488331c2c20c44ab830a2e7213dc2c71885008e2e98022811712ac045411184f60442059c55d0165389e2e78e26a0631ab481850f38fca43ca855c6a9223532ee3d98cba9ff3177c7fc4f779eee2e3a024c04902d530d60c28c3493a70af44e94d0d8e1a343274cc5eb1d310cae351832a9ffb157c7fe4fbd8bca3ef22e2c43f0b892e161068b8496f31c445bc50a18846457a847c69922b5079e38381e6a057199c8154fe39002423a63ac33b18e932d62998cb49b6b01c47f14381870242820b9c173215516962d28db4808f09d402346918d22063c36850b9882a340a216c19908592cfe3ce8b3e811302241404a8ba1722bac5688a8b1d62295a8b3d14f0c69459628687bca2c72d145648add07d22e5a8b0cb010d972cc454b8a6315de1b2c53e50a383da428a8afd155063a293a8aec2e110c1330e31a863b0a1613c457e8cc2a2b715942f485ad1dea220c69c5159941229f28abc0ad14c54556189831714a9454e1a58abea2a309c402c4dad857215b42b58dad225e27828a7c08f02a6031a5cacb9505d1254e53e8ac9152e2b7488f832712a52d96412810d0c112bf6009856d224a18ea56cc273107d2b16580904316c92a5656c8ac5152a2cdc57e8b2514c20fa4758514d8c0a39ba8a5c89117f9452654e8af51b322a0a856c88f0cc2341441e8c910a1a144c8569108a28f2f6c66f501784e6405c8a382e68ee71dcc42051478122031a8a2c89d0c0606a41af904100de3e8a8a1c71722832c0489fc48115dd44f628c87c092a72c44580895314c50cd60f78335202e1cb289dc2b9100e2a1423782d3205e302a89cc55f0cba17d42c54a2b857a28aa89bc0ed013d44d683289fe93d72c4458089eb165124de0058936a267221463c4cf381820d642fe8cf2a263180c7374c4f89020ba417380a103a2313a897c1bd006d44a64078a74a077432481d51218302443600980e690ef44045a0910110ee2b7489091290fca1f8c886487790ee2ca2896cb9b17d544ae18a8a98a05f18cc817863aa25321fc42e5127880a101c5f54337873e1c741f1833683cf1edc0f3872ca24b14c4278512383da132a661c0150e0a330a552cb2916022b7454b8e2714c50b8603782e0950b01bc00984e7027218ea528caab154a2a1474b8a50a24321fc42c511f95ba0e6454b511d8a6a14c4238806aa237222c75a5119801e3ae2819c53520653a9e334905b0f4e3a9c1328786a22f13ac4fb51158de62182889c4eb1415444616984151e91443e0bb818102294436203910b801e3d22124c9a5049116365e0858ca213015428c8cde9b0721ec6c1510788264082882c41100ce3c8e2b68f22967f1c0c59f51038a1618ea5dbc2b9176d327e64f8fd302fa2f0259ecb3d193d43fe16489889c8b13ac87f8e4516e53b662758ed8a20321ec87850ff93ca2cfa87ec60d0b212cf65e08fd2926f003400789369313188c4c44aff95fe2cf287dc06f00e21f6420b885e9a0730bc0078d02a1f3104c42d50f795b21c7456250f5834e1bea879c40f0f7601a2878c7cd10b10dde38784ed06ed43be356885893f315ac4fc50ed8cce157c420883d0782324428b850d21d7391c7e950e9938219b4873c957108143962c7902b1dce175a2edc397108917562ed85d515f5438e11f86e8a1bf04dc035477d825e1df43f94ed993ee3b62261c55f026e0b2426150d1a02e416a865c15902b60ba27c4c2c71f11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c27691630d0e306c0b0822100ce0b668c58eb8806f371401b424f852a1faa01bc0cb006e0b1c6e48928806f06cc12788050ad6343c01a8c8f006e019c8a58f63083e207c185424f8366201c45f83870c6a18ec336824f191e119c66387ac849f0e148a58cbf206e019c7fb41b38ada2062065c749019503ae07581b3030d032e065849b1e46469416c8565049e01bc25b85ab0b6617c466b80e6849f0b642b28bcd0196126c16c8f23234a1d0c1c185651cd22dfc127863487071594791880d22c618cc0b587770f76462a16cc0cb09363c8c8d282d9095a1d0c1c18559058e1d3c3f6838f0c4e201a3f6c99515e915668d28e25191e39a4259c4b316d512b625680cb09360b643a18bfb0c7a26543a78b43166228d441544ad85b2032c24d8f23232a1d0c8b1804f0e9e1fb224dc75110750b660658b8f184a156416c8a9d191e325c3a188f10c6e04bc24d84ad166d126e13087b9192e265424d8af51bae0e3411d80590a3614ac293873e95eb2d0c5988bfb072e24ec51ad141200523c6038853109ba14b4686875120f23e9c39f45598e9e032c1308a350e861ee4478856b171e156425c8b9e946b23c40658261171e4654512c56b234d23c60658b8f0c6a04d45128ec91bfa467413089f3076e1d441c6874311e21ee48134a258c6a04d45c791a884c3224451a40cb8e86032c2b28b6504c23c8c8b18e6915ea2e9c6fd8a24974f032c2b282611e462bd43a18e6916ca458c4068a25944a2dfe3a28c8f032211c42858687214a0d6a406cf230aca4654027855b801e00348c5426181962d942b287430cd641dc13084b70b5616cc2f68d5915ea156a130c66b0aca09843848ca115e909864e2866b0aca2dfc45f8dc919420b1c64b824f032209844064b658aca2e3c31a824f15eb1c2c386918a849f201c45f82c703223a2a065c0cb049e200c385870d00d604dc7918b8f1ebe2712127c74f01961d0c12783830ab63c8c5988af5096600e464b89990c4e0e3c1ca8e07038a05bc6e04af58e86156c1c1843516863c8c038806f15ea15ac4508e6908e12bd664b806b100e189c1c78395072e08a40e2873f0f8625f459c455b870601c4037866b138a127c46d8807058e0b2464b911d096622842ad43839bf62dfc8b1424f81961d0c5c782d9153a325c035849b07061ee41278b37037614b428d8f6715e9093e3a180cb05b21ee454e849b171e01ac64b8b37037614b428d8637025e016411d838d049e24047c44b3790da3702576ceb715d92a76038806f0ad62284319438381960b645c78743192e01ac24d8a9d037614b48bf863707060f0457ac9d313350e0e0378db7035e37643a8873900860e0c420881d103e045c645438387860e0c6854a9d81962e3c16c8c9700d621b46744a83960e2bd454e8a8314d2008c59b486d841634342a183070a6221b216ccb8f0fbe05ac3dd806a8197032c79191a50e9e1d0c06582d922c63c8c5b28ba71f0612e25d3cba71f0715ac3944ba7992e323c40389d10c4e2e9c3f54b659e46465402787ed801e3ae216cc74f05b212e4233856b0c650b662ac80cb0e8646ac3dc8f23114a2e7c2b589f3117e201c31a805305763e0c3f68dd90ea2010c64582d916c92e7e64b8c8f0936201c4e887eb173e46747f1812f0c620e3428d9150a3573c8c8ca91a982d6469e3a78eb89d9b1eec3f0800c9d7312e483687e11d71032e0658dc58e1230943358ca1234930965c791a481971d3c065480d938a236c5bf84710c52171c3d6c7eb1c6d032e0658743101a19ac83b899b0c7a2ca45808a97162229f45988aef03ba120486240cb8e9e1eb45c7880d0e86156406588050ad612e424d8c8f13a21fac5cf919d1fc618c48bf8f7f22ed274639f906d038a2742065c043171e22fc4038c250c6a0aec40e812f0fda207c0658113191743a45804b7f8cd641dc4e2866d138208fc645480d9b8a33a23d6c7ad100a20343d584e510862dfc31b47ad900e3b345d087ad108537161a58dc4a34b1c348d1c70b002d32fe4e08cbea343325c4034c5b8c7604dc1c38c5b100d45f62078c371ced422602b865f21113b7645d87169daf32b437482c700d136ce8be8cac98b71c14383806a892310cc278849098330b2462d449184820e0c248863894cf3d9c1be80470a1a18da4cdc2bb18320e34097813700c243024accb05166a2bcc54d8a810046299a49bcdb31dae24dc4ac899b00463b728cfc43313e52e7e8ce8b9f0c6946765c78241046e27cc034515b86be06a48ad46e382b21152142c89d1e660fdc1a386e308a645c414290b6a337223c7b15199886642228cbc313199d46567a681351e4610840334f4d80da01bc8b543c5911e19846828c8d146a0f1483b851317461bec37a8f4d0c0606aa8c9cac907462a5a8c8c0ad05a9463e02a80530f8146362f885aaa31700e401a85b2a31301bc036813500ce125c125850b155920ee448883b146937b606f834d1bda3a12849c803061d3bbe3838a24995b424c1c94aff81ca378249dc82f105a2bfc3c8893a95cb0b1c77745cf995a2b942e78a56995b172c2ec8a5895772b0c57d8ad714be2a4c1cc8cac95172a2c55d5187977e2904605518592da24728c1c24b07213b7e31d8edf0c69156e31985390cd6156a8c0c313063629aa8bfc8430a3641da8bec15f019945ee296863a8dc3) (ReplayFast.packedGroup 6 0x6cc1aa8015058e26646e4862d087601b40c284210fd63e3c4e84355870606cc01b83550ad61594647919b16e90d561c180cd006e22fc2568807006e0d548cd8f630d82207441a4355806e06cc4038c8f1d920e04360819106aa418430f85c70722271421990768c3f06cc311862f0dc211c42a2c5170c3d0e0644786611a0a41dc1c0843389c218e21c1c0cd006e0e0c402856b0aca18b4219843b00da06141ca8421038a1fac7c8443b801a09041ca82950e9e12e46644433959e0e0e5e690dd019a00dc3a183830866189c73b81350876019c27686d522c61e14004873513f110ce1c18743006e1ee45a280090866033401b86c11d9215142ce84b513451516066803720c2151460c806908e218bc1ca82c11c59189e02787e1048a1e3431784ed174a3b5a2a2c24f1f0112b63578dc08877060c0c28df088671abc1e2c4591b810e2e8b98394870722fc13bc43b006d033601b8aaf019a01c403788051c4a18b41058cb6819b00dc3558aaf120200dc299853700e222fc71b40378e9200dc13b87090e021c34385880310020e0c3a8838b078a01bc538806b026e3c8c5c78cb307ee198c706874f008645140669136870709dc384870d0e1620041c1838b8442005a1c1c037078a09dc38487010e1a1c2c037807100d63c8c5c7841f0c7a1d443a7873320260e0c54b42778e9200dc13b87ad00de0f144f9801516ca15941c587510e861d3c47b87b9008615141fb915b086612b42ac8e0d037e07943f94559966e2a5a219c2c70cbe10cc31390790ab115162a284ad20f218c22a2c8db08650e2e5b289f3058e005401b82770f5a01c403783c50ea21d0c47b87b916d60e2c2568f671336107c47883410c6e0b9c17481e50d0112b626e8544871700dc13b806f00e227cc5b28b6b0e9e1d0c2b282c70f5a0f14256820b11e218dc097886d0712073c0e88b4312c62a5c5fd8add07162dc2436c20b058e00448b8886d0a4e374a256c4ad16c918c6163838d071e08ec09786310a8a01625b5c2c70866189c11d88db0726107c138820b1f112d965e689f2966f2c0454ecb3114c629f40118aee94e312dc77a49f384ee389401b87ad078a1d0c3dc8009096646821c1cb3116022fec4b18b431056269445d8717070612040ee8a70903322fc10747ad944a13ac3ef91171c4a10cc31942778e9209da3d1c23f0f461e1a13bc037103209dc00a87ad0aca2a7444e87510e861d3c25c8aed001a3e6c621917913e52bb61638015002201b41fd87eb13a12a763d6856504ee0b1c00a88190e9e12e454e89f31f3601b409a87eb21ae0e4a4f9c2c7037a06fc4f9873e953b1eb42b28277002a1d3c25c8819153a3e6c03687eb1a1a370254ec3970e9e00dc1e288190e862fec4b181d116860e2c41649f3849e0e323d6cbcd04ed0e2e4d288bb07072c0459882898f7e2bb213bc819070600dc1e288190e861ee43a890dd044207d46478277233e015c81383b71d9204d46bc87ac84ef00dc1e289631032088464787510e8643740fa87b917f62a7440382c116861eb409a838b1d920a2431e8433105609dc4d5829911822d148218a9715ba29f4558831b1fe50a264f9863304ee119c14447ad8442323c3a8874321ba07d41e287b90c7618d423384330f5a08dc6f18390953b00dc1e2896310321d0c5fd874f072e201c5d0863d168620bc533c9a51176450c5984819806e20645e68565078a299c63b8dc094cf46547664819959e1d0c01b83c52112466440c8a67171e438c0058047009d299e51a87e101f928d650684ed141520667a6881900cd088609b8221171d00de3a4803685b3381c6c680cb80aa381201bc03700e20b64400870b0e1a1c240358137171e18ec28580cb132f1d14343824b02c61ba2065c03705b22004386870b00d604dc31d852d0e022e3c285863d0e12200c038806f019641dc3748de91bb6323420f90a70ea21d3c399881f20260c2c06b8e7d132e2c048ab8a96932f2c042bb8951171a2bbc54b8b311776077453e42d98196265c1fb84ad05b128962758a6685b32f3416c4997944a265416c803700e201bc065841f041623c43a887430e9e28d42b28e7d14ce2fec5808b431662265c41589a5129e44fc2ba4a678fbe2ec251ac2c721ba18cc31d87450712342a512c2d9058e201c51282610c4e2032512c0cb05b20b1c4038dc9006e01c4037841f04161d443a1874f11e228941c4837d0c4e073c4208843103e09cc0fb8b01166239f46278aee944b203431b48f18a6214b4686480d858e19ac4e290770ab308ec1c942d9819600dc71281b3100e34640354037806e200438491a5184a04dc110d103194100de0658221006e0fec1fc800c806f00dc3a187510196088463b8559095a0b1c00a90dd05b23e6c0fb80570e8a341a2acc74f0e861d4411082c7002a004401b80cb048e15642b28eb9026a0e4c8258737039e09c40fb8a671f49156616390dd05b200347cd9177009d12b62b28dc085b343748af422181960b641fd83f904423b2216cc22105b20e0e2b5856d191d0b6611080cb049e0b6409a81371d922904204873f0322370216cd0dd0196088412780370c7618d428587451c0e13c46ae84671f021eb2110c2210ad615b42b28067144908863a78743006e032c1108135026e0e2416c816b22c62dea110c74f0e8600dc065863b0c6a)) (q (ReplayFast.packedGroup 6 0x3ac35886b317d20b4c02a86651ffa436c617882112010b4e24c8cf510ae1eb2075cf13144e03ac169881f10b90946789855f12760bc445f870b19ea289c33286b10d663c940348a3c81770d041a5834d0abe24ec2e380bb10420a2448082510d661eb40058f7a84a32404144855f0fda217402b8053217102ee2af893b03ea40ac2c5859104fa199477382c5011a02ec35886b30016104c64c40bb802603f42af8edf15fa01c45d68251056e1ee405d45c786820d34178840d0582171c410828922de240451e45c78abe40ac2c5827d13123c8a2c1c7430abe206441a893b11b63c4c5ce85c70b06257431945c78e923c1c2e348db8abe206441a893b11b623dc4aec6b30d621d2440e8901074f1eb41d349018826418a47bcdbb1201236e2af859111ee236c35886b31c2a461c13e48198e86206249dc2c3133124de128895c906720cc76349018e922074144911110b923de2af8cb90b22236c13e82b92276266463848db858a3bdc046886d8e660c2a41ac40d117e0b0438683092136292c1c5481981fa157c2fe8e710c4e1d243a8886310f22fec3dc80090b1618f440c883515c22a0459a8acd1f0e2a6a41acd47134a246456e8ac916622a5c72b8a7c906722844788fee9033157c20688bf058226243978860901b0b044c447fb882621823f9c32714991fb62af8e328f5b1ac4359800e8dc30eac8cb46818abe1ac43f184eb1db218ec38790de8c6306bc0ac815d0b1d18be4408ce88c5b02dc2c846278bfa157c7ce80c106b243442fe800916ad187e78987891e262eac3c6454597560022002c0052055149e2af866721da21040028dab0b2512b62af90951fa503f644280fd05131ac461e40fd851203f44018749093e2214005840510ba216c3568d1f1dca33a2144c49f110a157c14486b11f1a1512144c88500ea127c3a48527095a446207ec49f110a157c40380fd00220b1c144800d0d62151642c85311d8d0a2644280fd0abe201c1618749095903f62af8807093e221407e809b0a8a0a243588def10b2199457e42898abe221424f80fd100e026c2a28ef700261d241448ede8b8f1ee400445459a9e002c3588c0681fb127c2af80fd0d6201ac2738f8d1d8d03f603a80fd0a4f127c442913308060d1c356885b1c2a427207ec749093e221407e84ad880a0a2442e449f910a1acc75a449b8fbe444a248c5450011122e25a918d137d0b663fd89fe84ef1f843c640eb8c7618cc0ab8a84806f00cc01b806f0d66104409a916f1f1a13ec7dd887911023c8c21982c713320e3c1ca8565072e0b640df81c5077e05bc075835905d602843a18276886704d420886b300da01bc71e838b0ad60aec31a82d90e8a460a01bc7490066122c01b8433081a150c1058f431242207c42d44338066122c01b840d05820bc421986b1147a426c40f9062891700cc44283fd1f1a418c24586b11e910e0e00a800d09721fa4664437d881e418a01bc033006e0a263568ce8806f00dc019828507061d443a1874f008610cc00a870d058e003447b87e7187a289463e886110c6207440f880717f61ee42b280ef06fa03b421d811516620a24580443ba19606ba144ca2500661f9c163870d13c207440de81bf03ca1cfc1c987f30a4e14b41cb851b168618f41448b61106503b602180ec86fb010c097837d035e04548a782e90ab110ce3a180370706468c01b838300660a1407e80330fce389403584b318fa39a21c1c033050a00442b68137171e002c31d87e709d6137463e8996850b103c7eb427797f627aa076cb770ab100de01988830d3a3eec61e917c806700dc019870b0e1a1c240768135030a0332076c74900661c24386870b100609dc07683f7068e43646388137071503b6076827700661c043848803006e1d3c6e086ab234a04dc00583f9195a126c3f640ed84ee00cc380870d1006200401b86990d360a143a8874f0086456c07691a5026e32cc005809f1c1a36ca13bc033006e1ccc8d28c8504ee1aac55a8aa684ef00cc380874f04ee46943a88733190a404c01b8e211cfa3ddc31e8b011cce248c8a44381938a381a13bc0330e661d4438087090e16200c01b869b04ee469409b800b195a04dc0059013070210240658c191ebe12421c0c88f0cc241dc1aacba31e4900ce3a48032819b01b403382c9071500ce01b8033026a0614066842117c600dc01986af0e51098e28a849e819b00dc01986af019a098c03780151f1e2bb2131c0cd006e00cc0c2849b02f21a7c03687430e9e1fb47d9892b04c6092a019c0cd006e0d541c0856b0ada15940198b75144a1b02019c62d0aca15b42b588050d360a1421d87510e861d3c687803322b624dc70683b500c20e4a1c0c0cd06aa452c01b87430c4e0e04512800c870300dc066835522961d0c3138e7722961d0c313875110322aba1aac0cd006e0d5424d826107ee0fe43118ec9132620342998e3686ab00dc3a1874f06aa20142b5856d0aca18b4647843b155e1a6c0e287ed07250d565e687430f7200245fd874f0ea2033401b8381132a2d0c1aa8c97191e04dc1c186ab1d9232b41cb8a6712750e0e4ca86c11c422bd455782f9041d0d5600984b3001e0d540c886c08703033401b869921ba1d0c3a787510086201c160915b0ab10d561fc906108e218bc2708aac819b1d2406641b38a863702066c037019a) (q (ReplayFast.packedGroup 6 0x17fa04dc03901221ab427d807f0092157c51386f30cba30ac5f385df0302163203fc7dd0e121ab41428ed9172628da01cc16b0e8202440b5807f0fce1fa406286ad0136199c05d80391196416c31e87010abe12b439a90310b6616ac314810b0b6a161466181ef066a1cb4188878f1012206a04dc7010abe201c31986351fe2070404d8b3d032242c2062c7010abe201c01c86ad1dde0b2415d8191231616cc246849709c2003c06e87ed0e8e031433381f080ff05ac380855f100e024401c86ad047a09e433486650cce1d1c03f42799b961ab4154423d80721ab405d8d770cce03120b5c0910d5a157c21887d31b9605ac036874d0d0105ae048816b08621f4c11e866521de22242af827904a31ab403884b704a2429c41942798cca09e4385873109e240c213ccdcb148219a4356855f0e7e12d476f8d7b144108f6218816b01221f4c6e586ad0abe18cc7898c9e82d710c404887d321de218c05d8d830d5a157c1428835172628dc25b85b30b561794291901b0c6a35ac31e86650b061d3407e40398d5a157c6158be71ff202540bd84b7096a034c01c8819186e372a062c55f0d5a18d431980bb050a2e3c09a88a123160b6c00687e71aed02462af82790122197434e8be716e605ac27d817d09722904644409184f21f7411e8091095a3912048c279018a0244392c4fb055312b464f409184f2157c5c487dd0e12031435886b314062d3425c906d095a02447e9423d84f21f7438480c50abe0aa427d88590092289c3798cb10972322452082910e9a1fd40be84150f0e35ac11e820e8de713ec64f85ff8fba216427d87090176416c33391170bfe22a42038a46855309e43ee87090d621acc10182a904ef1f74384827709da12e46448a410516009c3fa878684ef1c2413b8e19051a009a154c6b10d660e0c13c87090fba280c10180c50176157c81e84b90552004c2768b8314690aa625c845f055240aa348c887102d188e385870d00cd081e6ab881680ff02ec2ff855f10c21bcc340807f1a0635ec8bd820684f309e43a08430838300540e091250a1a1cb2256c725001109e613c80c50176157c21887d31b0640843a68859110e22243fe87f5001212b4334905b0cca188c3408d03082e20cc348801107ae24da348cbb7017a43f2340c06f02fa105476f863b002a1c2c2338fe08c47441c45a44ad8176360c25645ff8fd210167eb8859080a22a224ecbfb17f225fc5a18cfd158e1dc487b43a79fca3f5a13cc4310e8210c46c180bb0d3a1a2406283a70c7a416c1298fed16a209e424e85d70006279c50b8a4315e22c4c5958b33168e2b7c08789a5135222ec4b688ad0da21b3c34881951cf5175e4448e64874f0e9c2eb89cb0011175e05d869d0862360c3a680c5095b157c25643a781761a742188d830e9a1acc062855f00260e9c256caa30897000c225449d90c63994439444b9fba38021d3c0090bae3db409c42a98abe32d422f84671c8e3f52062c6810189080e35886b3148d03f600180fc818b031405d885683ff1c2c259800e818b031405d855f0d621acc1c181ff20b6188410182a91b2228f41788dbc8553103c87f806884071f4c3858c350f5a300411b82a50fea0a5c004873908e107fe35986b107061a7406280bb11ee3fb476780bb0abe368403488890fea0b2409b8f25001232b42788aa30195031605d855f04060a140ff87011dde1d1c40382c9018a416c33286670cba35dc3f3801703e3157c40382bb1dde02ec246800f22de104409a88a903e22ab4134872c818b157c40382bb05920a1405d8f8b0c6618d47e9858b12ca2e8409a812f070e031400784f1148e21742fb8109020e0b6c02b88a91f82112a0ffc2030abe07fc0048f130bfe1ee20ffc0bb0ece080c142855f055219745f38633171e04d4450849d1142005c1c181ff0fce3f62154c0bb0ece080c2af82a9095a199c6bb87e704423b7c09a83a6895b02ec101855f0c6618d45c7813505b635dc3f383a78706005a16dc2db100e1c343978fef10c2143446e42db858e0b6a154c203050a02ec2af8013002a1c2c2598497001e13848b78411026a18d41c58d6b0cce0aec454907905521d62101c2030e02157c05d88da84071ac405d8767074e28b400485451396080c3d643a78d661ac41c183a701761acc35883830d3a157c20790630c4623dc0348137095a336c2c548f78176157c38588db917e22d2311d05b0cca199c3118237155a22a242bc835116903f659d8b33168e29fc3188b8101fa269241ac28505e2426420682c10fce3d1451e47598eb2183413e4759833a35b2318cb3b16661e445a344318176205a180c003165503f645d87190006077454c40bb8e9e03f42af80bb211e1ab42f18bb5210212dc25a8d3910c621e4440875910321f745c484fb1f7e025c4de841b06023f2431880e70ea2207c3c78043022e02845a18add156246042184819a05e13c476f80551ce91d663569081096a12dc2f1855f179a1a041108b628d03157c5c487dd0e122b947fa82c90d0228343d6916a8b8f0654215458385761d641de826507250b4e036886102fa3b7c31d80150e16119c71b40bb8e9202ea128c7e722b902ee05d8ce881d71f4c5d640bb8abe24ec05d87090fba2e2477b88bf141a13b471c89f71afe435482d8879142a43aa05dc7430b06157c05d8f1304a2) (ReplayFast.packedGroup 6 0x221420b885311020314012812d100220142b5856d148e01ac10588f10ea2207440f8043061605443a2824d207e073c0fb8db9014218f473e8b010aee253c4d2810f1685054631b914702a234da096c039001e0a3406280251cd207fc4408557006e081c442841710a60f841288d0d025a1d1481f83831fa214e403584dd0c521a1c0b082b5013e035c5cb438380163b7c1c18ec6825b1ee401c80370c6a18cc5e0838300d6137409680590ea2431c1eb82b7856e24da1c1c00b027213c2128c039001e00dc0628881051a009473481ff040e221420b84b905b614b47e88bc11d8e18cc81780110e8a40fc15a825106161cec77b4251869a0d2c2ac4207801e0a34012885d10c222041d340c5801e009443c8c7d10ba1f741038725001e009443c885d018a081e007802510f230f46ab828d2215031620a8d5719d1003e2188025040e03141468003001e125c5f5825117a206041c144978aca00e403790250fc613ac6048b73092e04b43a2868722123fea1c1cdcb07031f345a04251818a000c59580391606081c5a3864d001e2b2c218802509f61f743848875096e12bc1f0912715e22b7c45485cb120e0e7c4d2899f129e230c1b882290f0e1e746888b32818b0314218800f070240c426e802500de000c2b284a904a10e0621884b7018b10c4012828d00062fac3928207095217fa007c003004a031484c800f0fb22d02007c025051a0314001858d0d02003a110c98b00310316001828d004a1d641c082210dd20312110c38100061d6421888171fba08843ec84e71b950e063ac800308620a3401c8381018a1f8c2758c09204a38d45d8812f026e0e242ea896e870300941468431000600e458187591666205c7ee82210e8e01bc2b28e6903fe0e0400890350705088600184310aca0a34012803904422faa3acc003051a00942c647478aca12dc25a8beb0e5f04d476f472180de159425b825109ba40c2374c7e3167e35da273c565004a316c77784e7070117564f28b7a87030a34012803900d62e3c3a2824b0e420e0437445cd8baa29642e68a5e8e4b15940c0817d05b62f422adc10b13162f442a18aa7032110ce005855a844304d421980151dbd003e2188025051a1594110800f1b9600e42ff8725026a3b7c31a80150e8a4622007c411186e003c8c547259bc2034c5e846f3838a083a378c4fb0fba1c2420a8a468d030bc42069025232a28f2218c003223610c2254c4a916810c6618c8ab089531f4c2544431804a0a3401c8b4f040e000c5958adf168e2c0c32685ff08622b2c48389a5129e15d445a841517d61f9c88a87410e960e6a2ffc8611a9a2172218c0250bfe1f4c21846078e1a27fa2ffc2071152009461e828d22de442a2ebc265049516365a0887b22de44b223ece6112ee33ea103c025040d0e9e3f3910a87372bc42408b32866b2bec5b68b24851b009401c839b006e3f5c3f4828d175a31f442c83a70aca0cd43848c1b0f1a1d0c40e91630a1a1f042d6863500a639d219ac39b004a0e9c2b2803900da1fa401b8fd705220cd442c80711032101640e85ac874f0e6c01283a6866f2d0c19b8ab0874f1fa47eb8bad082633a21cdc0032236000c56f8039074e2c0c5958b470c9a00941cd858d081e2b2c483899f11860e7c14a8405162621641f08373023211f42b2840f05220a540368071066a3b7a2c6c85d10c21f6c45443a7800600941d38b4088fb1c243fa8c1a88970e7c611431f863e2d4a1d3c7db17310e6e2cb8025074d0d8e1cd88c6866b004c385873f0ad6119c76340978e0241ea012c6b10d6600943d6800b001a3dec7f68025804a025c1b18277004e21e480487090fca3fd435986b10d5a3ba43a1874f103e12e477b909b09da3dac19a905f227a414a1b1c025012e09dc80486ad1622009404b8277201239e213bc7090fca1ac43568291051a32243c6874f1dc1025e35680250d661ac440b874b04ed00960128097110a399204bc6ad004a175c58880250bae202c5a04025804a1d240128741004a1d2c01280970ee600e41b1858d00060e0e5958af1168e18c4240903b1675025e012874b00721ab401286b30d620e0c687874d012e3d7420982e508950d8e0018b3281fb000c5654097881e0b9404b82c1041a22fc385847c812f16341b1809712b20c0432680fc812f010c3038fa3035e05440ac815b0de2025c1c7458d80062c0a012c8170e8600e401b86ad16022c4456e8b31159200942c68b3116222a5c3b28a7d1026077472b8ab1123624045c6887917f61c62012cb1115de1d4453e80250b1b161473c402595ba447c0128a968b0b0d0415c909a812f025c707407f908201fc41e44ad9afe22d2048c0911fb912a6444885885b70b6c31d4431a13222d201cc0390e9610c224bc06f09d63b1a19ac05500a6282c3e084ed20b10b6e29684671dbd04e602a84e100ce04e2154c40f211509e63808806847b464c5a141f19e0a324482441c1895211c20b5c70b0e1a01a2062d0f317d502ee3ed8e5081373644048cd431ea101fe6db8f3080933274420403981361d04048803910ea026c44487090abe32c4356910109f601fc02488630fba02ec51380c50c7a19a482d89e51d5a306c8c58a37192a10540bb874d06c63ef472d800316662d1c53f8acb219a2a62062cc9f09f5026e048803900fe1ab404d87250cba)))) (q (q (ReplayFast.packedGroup 6 0x300c3db8157087a07a415147fd910a353c6be87fb9d7604b236bc1970bb21b5a10ec5f10d82170406f821d092e16c201cc6a300711fb61e8883e8f830fdc3e0427790fa013413b883e8f832d5418747ad9382210a3b9c63f17b11dc6338890c825b04b473147658f0219c413a804c8eb3152c70847478ce2163a3a2c7af1a0118862c5862108e11cf650391688e4b164428a8d928e43179c60f46f18cde3742374c74915dd189e105808c8b6f0ae415e8c9b032216da08bc5e306b20adc06086270226045c4488f9e8d830d6415c8d3b1d0a05dc21d46bb87961ebc7db46b38dea1bf4358c15d03551ab62b0848d0b26011c39646278aba17f415b862704b23e7428a868287bb3c7c1ee469d8bea3cb2348c0530d050e7638490dc86c70e741b14587832e161a343ce9d12d502364ff808d05b11a0615c83411c4236940b78c0b041644d40098e14898b01144a484c4866b2bec19a849b0ae918be4098dbe8c5b120486446299d0615e457984811669188e52d8b0b1a522b522c3c94d0da115fe2bf8587099d17fe35186f48bab3d7c6fb838e809319c402445b7830616aa2b7c55d0b5e16ac0c1856e8b1b0e647578ce68adf406c073858f002619e424c455b89ce27b22abc5fd0ac618b229cc4b50931139e3a48b448993037c5bb44ad83de01620c9c645032512a679f8b02893f20142b3912f05cd127658c8b21165a18fc582449b8b9e2bac2e98a5e892f1324021447d907e20f41e189e883ab011c72441018ea211f45a186430e26075459c82b9069a1a2c36281010022005438884971ee239c406085fd072e218c175882f225e267c1838da911ea229430a885309a6281224bc7110572165c308857c82031c4c23e8b430c86075459c82b9069a1a2c4ff80a1018202d45808cf90b6e15dc4a58bd511ea25a430a84d3101e2d143ee8d3d020111f624b847d18c9125e3a881d516720ae41a685970c221c4c2fe8709100e357c4ff80b5017e15bc4e0846d0f0a1f744c641d583aa2f542198c6510c62fe415c834d184e33045a1847d90f226320eac2b9069a1a2c4f18a13147e203c5a2849710f239bc8a68e710b6a10cc5778b011296254431f848108fa313c47a8b8d218a0f0430a86170e2e1d4456484d90f2a29f40ea80c8892f203c5a289690ed21c4c5fd8b430ea204063a782b9069a1b143898043092e218c7368e6f1896100c080816f182227fa24bc74f15de16fc321868b1baa1b444d28189129e34442198d31160110ce2da86050bfa2bbc68a8b008863060c1eb44059006201423843d78d76002c36043a78a3219fa1c1c29b07ca3c5a1c0c83d0a261bfa19bc52b0a6e1bf2169c34120dd0ade06183590bfa415408b428d8796224441f4289911e20fc41e82778cea3242128c1dd1a9509362d680dd0865081e15d82e91ed2030c1398058840717945ae41ff8396200c67087870a1a1e320a8c781009a057c601409191263afa012c00b18fd003e1cd8b028017002c34e800f11063eec075802505124444005869d001e03ac8478ce8801f000c007800b0d3a02441c0885882670c74532410f8fca1fea048c00f0122000c6968b408123000c048800b0d3a2fac007810f0e4a379a087c00301222fac007810f1169026e206885c8123002c34e800f004900e680e8de6804b1fa442c400f8d22002e00788630016009401387dd0e12216413b8202804b002c0078863004a1f948778038804b002c0078863004a232c04d90f0804b002c007886310ee1ac43598bfd004900e60078863095a002e00788630072002c2b286ad10b2217414a8725086640cc696803707fa21ba005c00f10c6002c0488289026604b4359849f01d63aaa099c8631cca1d2475540918016003c43188cb10e622d408780ed1a5a024204dc00f0d621acc04d400b801e218c00b810f00160a24480812c8017005c099800b1aa504ce0078863021e21bc69680ed0049043e3598d9481db1f6c87c4017916a00363a48ce880171acc3588ea90f5a002c00689c9002d03163a68a7e804b2fac8078f50801f003c3a1800f004a00e407687dd10b2221427d80eb018a00dc146810f1da204cc2b28404826700e40078037051a009407680c501d633a4087c70909f61bc420a84eb1bf6442424d40ed801e1d0c0078025021e03b42b2872502a2156c01c800f004a043c076856502a21f4c062872510ba127c01b8ac9040e046416d881d0b5503b6087802501da217420a88590fa633a2076c00f0e9e003c440810f01da214c09988050ad615b40338ce9030f082c40f8306827310f4860413381da214c0078881021e127c03780c5007200dc14680251cd207fc09c863d0c6a1b540998467097104e601c80c5004a39a43e18e7d001e043c24f806f006e0a3412681331dbe18ec31a870b09a6138424e868711d205740c380cf01b635bc55241338f7205ec09981291816150c31183d700ce11c409c80590ea20ada126c00f021e00e40628037004a1cf416d816f02f60c341a69152840f2b745fd833683ff18bc00740ed801e2204087806f00720094430818102a22004402856b0ada1d4425c80430e7e44bc40e881f221e2784076415190c2105403782d2821f00e40078037051a00941038151110a214c0878721146d0546007828d004a30f4096c7492215043e007874f0072003c01b828d040e) (q (ReplayFast.packedGroup 6 0x2632543c3e1172d294e5608abd14a63d945434a8d89ae41ca530c709004e1f746b8818507ae07c466985331a1929365308a4d14aa395c5274a739cba185252ec2a71c511d1e3018c6485470a8c571456f8b5616bc2b781832036164217ac9df0ce20bd43a3483395522c6c5748a77152229744198af894b32a345698afb14e62af452c8a859cae30c466e4a81901e1cae3958a8e94eb3ec453a80ed0475027e04f806694eb0b945128a1894e3216c0c2885881c304b41eb87db175900d6070803494d322143664a6791061a8c42c87350b61291e820805502ba3d523fdce65187e1fea203c85d080e04b251ec1a9113e115251bc2b9061230540ba895c8fef03b43fb4a35895a216a35ec2a70d791fde63c90ab0fed18060d486010dfd22ae33888aa945f27ac45f43a790820e9c41f499387a6264a3fbc6a702590a267628207008e0a22371c3cb13b21ecc3fb86e31b7128b641e8e7f107d28ae15e82bf00cd06e60dc80c8944f02fc19f82e8944b1a9c51244ad8a6e0f5a159c4ad05cd05660ac844f08aa0a1c1594a258d5204b2506c8cf124d0b2616480668f9f1f3c3e8812c843b0ae41a68e850b82315410e4a05911e44c2457c88f107901ae037806a88f322bc23c88c694070aec1c94a018f0e14c43c549f98fbe37fa4fbc8010ace15944f9c7870f1a143427749ed8a5a1e324f5c5690ace019a4f0c4091ffd274e2fe83590182044a340c3411b5a35d403490c70d02459a4e8c06f00e210724e4d0170fd918a64b58969129e2fe43148a2f200926fe5778d9b1661107e1c9838d02fa107a4cdc8111689265e43c8dc0932736dc41f498d987e25cc4bbc411081e04b24b9cc3f10ba418c35b812c92df216442e829508221f9c09649659eca2a5a1edc2b9131e0ba44ff81e507b5257686581ac929b091c8544937913e43d2480c8871f2d23de0968209210e1f8414b45b7818619cc2c742798e0209e464a85b691bb27a437a8ec5107a144c3de45cd8b9a3ca2454d067005109ce13981f28b6f16dc45440298052299458185d315e10fee1fd838c91b70fec09648c983221cfc43b8a409153201415e8dc2914315b42b58066911b16cc2d684af0c1d21de0c28d8e90af200c15e82bf191d20d63a8874d102d18362ca85930aba1832094c1290c7120ce0ee83151a4e2f4c66a481b862a349240ccb030c8e2c7a3ebc7d70faa04b2405c6fb0df21544305477d990e16ca395ca5b14ea2b9c57b802316191ac63a6820e8d2f2c745888a9714c62ca45a185c30d16065c3218d3e8c830cfc74245ff8bfe2fb4351867301ca4062317c8870d46217a2c0c6b10de9125e06085f70e8d121619e900713de012a0d8c8f5133d00f601e8e9101be34740bc81b088f71adc35a812c8547203c56a4269825a1a9c6b3423b882a04b2103c8410cee32020f8c2e110b614dc42e416b86a62f7205cc5170b1501ae038841e80d305ac15d823b0ad2201c380823b057605ac2b4880704460044035888f00d20f0410381f1229e02e41c982690e120a8a134c05704d219fc02541f1844605ac008806b111e0aec1e082b500ae014c33f81f0840f081c0b58569044601ac43c8891111e0aec1e080bd12e6178c3a8841b218e018420f839300e202547d5423b80d6223411d8b1085a70d04174423b80d6223c43c82230d2e05ac431806905760f0477c880f165e2c8c53481970b8608ec583863f10261b4455b896b0682253c5ca423b817a0b4c174422382d6004c008806b10f22244019855f087a2e3c7928e4f0efa3a82103c16b00220aec1e082a1011e232415a416b80d6223443c806905760f0411d804b02d6081c11182e705d2031c8a78db707261dec123806100ce11ec45f8567040a33c223dc8070ace18bc5884223903e01aa103c2070476012c3db87a5078205ac0358069229e0a8c40f8a2a840f0f0415d822300d505ae11d804b00d60f040b58c030f6a030c103864110421cac2ca416b82d608ec025806b111a0aec1e0847b090a125c02c87bd0186091c15a449780d6145c815880b103e206a242c81d00d511ee035823b00960aec1e08f7f072605f440f82e9040e386c28b8265903a40aa0b5c23b009601ac43c889105760f0402b805304d2081c7bf8393092e0d0409a855f083e05ac403423b80d621e403482bb078210f423d848513de099411d82ed00ce160484f4485890a05841114485818e088e40f82e880d70f04420822300d6002c21ec6670065088e1e0883f1082146421e82bb0022088c64080591d4e023c7ad422380a6058415a406b878220fc4208519087a0aec23d826913de016409c8161037e0ad2034c2bb07820d6479e82e705d200dc05f80b5092e099402c8069107e1464420406985760f041ac82e9016a0b9c79e8037017e125c0df8265111e21e411184851b81019e035806900ce04b2242c2bb06b20ba405a80bf1e7a00dc2f8881900d6019c35f848490330aec2b3880715b61c3c06e813b0545125e15d83c11031088e3a1888f111a2ca41e0888f11220aec1ac82e705d202d4111888d1e7a00dc58e8b1102022cc2111c5f106b21b042e080df0446125c24f85ae90370aec1e082e705d2280403080c3103341f47bf480b85760f041ab89d320160ba410380bd01861eac753813b00da05f41258f7e90130184173443d85760f0441f8841178a) (ReplayFast.packedGroup 6 0x35c336821d044606cc12785ad0b56148c16d424f87a2208c40e89c8843b0d0415c893b05b2201c39990128367082404a89c50e8600cc1e8813901ae1d2400586af0d5604b46428341041a404c15c893b05b100ce0d980950cc2035c0058749041200cc86741b381ae02543358661138a1d240058a0f112227341378173068e32120b9c455089a05dc2904139900a15ac2b6813903ca019a06bc0950cc21d3c3a48209001606cc10e8928812b1d24104800b0066025406b888f0c061d0c4128c6506be01fa06bc74f02e6035c3a8804282e7082404a874f036608741a68749001600cc40088050ad615b4033820b06160c1c06d817311e2274455788911d66451a0b9c4b9049e41b206bc1b3012a035c40382b902e5035e1a6880304ca035c436417383661d24104893b1dee019c40380950e9e08741a6800b00661d0c24884b302e62074420807f139a0f3c5d1905282e72ddc218863502e634da10ec34d001600cc2b28e030be21d4406f8b5d043a010c5bb87311ded088e0058dc08367002c063c749190902561048749018e06cc3a180950016004c42b8c850026004400580330682088c3a8808c8447002c6058bbf0956314a04ac7430446223c43181b3018e15b43a48209001600cc04a86d50c660bec19b86ab150e109a04ac1b3001608240198743018e15b400982e309e214bc2968635012a16cc19bc7510e9e2a0454142fb8e920824005803315890b8e2868da71085088e3a187490412002c06381b3006601fc3a8856d107a210413a91651c8e431c64241b3818e15b43a48209001600cc21b8a0f11221d446db884118b20e5c4e68ba30c72414c73a88070366088c85d874f14fa2c043658a93164a2bac40d8aaa844737040d9c34710d9031e10480c7086e22443a88c590e9e1d242ac40c78e861d241048223001600cc063807f111e0b8c6db884302aa18dc31c85a50aca15ac71080671b4a06ca171c00b041200cc3a480c700fe223c132822320a6372440390af05f615ac0338dc10a862f6c20e42658e161c3403340c784461d24104800b00660d54063905304ca0b8c19b435580aa36dc782426584460824005803320a6099419bc0670ad6427a132c2090446002c01990530e1a37248578265215a1a6c34f91871b810996104800b0066414c386826485f7002c0368e2119bd0b8e1ab8b5884cb37243408dc08447088c0058749115e0f9c507820900661d3c3a8874304ca2a5454b8a83153a2962132c223107a207c3a482090e861d44421800b1e0a0f4c27080c700ce215c30389991b9236b46e042238e9208243c7850d0e9e1d443a187bd1b6e09d44208863111e207c80b88910e9208240058033152a2a0c52c8a8b09021c5c4bd891f0d962aea104c2091b16088c132423582be09c417183d4844708246c58b9d103a3c1a104c2230e92002c5a28209046a178c49142098e92002c5a286670abe17f42c58f07016e2f340338465041108d6333855f21c9082645f8e2c800b002c21e8037000a21042fe907706aa149a081d07513de1edc78140e78e922ca45028ab0814b1d4432780a50086040c3a480e683ef1a8c42c40e79562039c4cd41038be215742b4834d0991039e3a485f10d46220c5dc8a67187e040c82040a5814a193c3a48aa4814b1d2405285e9113a20941ae8f330ad2039c0c680eb03ee1a8419b41f785f627ac4028801025a08240e79061046a168c4f4904108823ee2075c1f722f22b62073c5e9014a227417d882506ba0c44799855d0aca15a44f588050e8603ac35080e681d715742b4856513d6201419b80e7825a039c075895885f701bc0d086a5208103ae5808b1d15de298c54b8ac90ba63d3a073c24107f20e54827838c814b1d443a480e70d421a9409685a50b4615a42b389eb10021d0c83680a50fc2150c07540e78ad217a417d83370aba27ac2b287490e861d444198361104a218c44780e70e6a03ac4fb82470b0103ae2f48361104a223c075855d0a55039e3a88361104a218c075855d0e861d242b483370aca27ac40085b101ce148c03681810b321cfc0e289f70a55166641987eb084216065a18b010c8e2afa19bc06f0b310bee2f480eb0aba27ac400820b0ea21d243a1833710a631dc25b89f905f6223c295c96317f629f454b8b430a562b4c52a8ad100463a6a295c3ab19fa26947ac8b30866f1d244f5820b0bd220142a183070b4e039440f8d0d0d6e0cdc295858090a71d244f5820b0bd220144e88853103e0c2c2d380e51a1a0a5409648538d6e21460bb90408fe703543248b8711d11b963728a550fe6293a372c6e5065a0ca453746e595120ccc53546b7a082291c0d542fb8b620bec41244fb8d6a3e5224ec9eb210e27da19ac7e30fca04b2075c0eb12e63d2c24e87511106220443c88630aba15943a18334893b15a42b388010b461adc428906c866b1b9424e84fb17f62c0441589a5129e26fc59440eb93d603ac42988550ea20cd242aca1b096e343219ac0eb103a220c2b2855d10f2127442a888110c61fec2b489eb0e861b9419a8c370822166625b80e70b610cd64198ab9134a253c48c8a51066a2a5c54d85cf14a62c047a78a4c81d71fec4f58c3f14361d441b088250b321fec3a88361104a17a40758b29154b1d442ae874322c11fee44287fa954718fc4df4a9ba14245545444a9190f2))) (q (ReplayFast.packedGroup 6 0x39c43a18b01166206445fd819d1f9a2ca4737860502722bba0ced1311cd90646013909708063aaa03ac0d9014a01d48988ce880eb03640058b1d1652190c0c88add00ea1d0c5808b31022e100c0138b39170226944a7874f137d0646594811700162c7432180d9014a2c447388b01032218143a18b31137e04044a78a3b152d064606c8e711602002c58e864318ca1d0c54b874f1ac6311c4df40d980162c740528b1110c6221443c888315ba2d0c594864301b2045c1a68921058210343a187330e6e08141848b3110c229f40808431152e14bc6b18d3d0ead045e0528ce881b303643a18b3081b3002c58e88791686221456e88831652190c4318ac901b2358c4d289191cae1d4453e40d9814a2c4454b87431662040467440a58be2053c55880a50e9e064c0058b1d0e861d4406c8b3114fa010c0c88b43033a218c442888315ba2ca418d864303662b2485e89a5129e24644df8e571602045c54b41b3a1ba2a5c0ee80d0833b06445a1875114fa1d0c5988193029e2ac42f88c6510ea2a5c59c831503ba17744bd891f177a263456441918ea229f43a18b310be2029406c874f0326002c58e8aef029e2ac451f8a1313c621e45488c6510ea201c4b98ac9104a3d1c54b8b3905960f8488f831115ba077472b8a291a4a3e1c48a847308fe11dc58087951186155c4de88e1036a032208ac3590be23e7408b86ed1a6102562f8835f01b21d0c5ee814f012a130c5e689a30322122c2d78a1d0c424184004873d0f71037662882ce81b3099439880d90b5d02963a880dd06b21d0c05240d181a2358a052ca9714fa15745808565163a2cc40ee874f15de0294240863f0b96352a06ec7510aba2c044f58569100a20040a785f10e9e1d0c4128aef1662120408a80dd0b4e067439f81bd038a06cc24f82eb02be270c0c98b3910c62cc4580887911062d0c5fd903b165106ce577855d1602120453e8565163a029454b863f0b9609420cecf43190904563a78aef0aba2c042f88743166212043a88043104a15a4402814f15622ddc0898115017e06cc0dc85b1096e1cd40ce8203221e21844cd420390c62cc42ae8b010aca2c74402843b093a223c5fd8b4321923ed20cec447087e067422490c1025a018414b41b98aca200437381791eea2abc7a386be836715a439c849f0b62111c3738f748327000c5a080f5968a203c4088b11156203d40a7c34d01be053c4028c6d13d5053e1a685f11d222d7425b8187030a053c4018dec830f305c111414f8be22d7425b8e91030a37b45d782c3058a232207ac0031682053c07a8b4510222ac40018b410ea2061c40087010439061e0c38003168203d458081b315de298c2e9874300062d045a2880f16223e844088ab105720d0407a8b0103662bbc5988c4f072e0f2c5a189952186090c101418794c606cc5778b4510222ac40018b410ea229f401d834101ea2c042e98add0666061c5948193032e01c4036820d230e2ecc06781d101ee23a43a18c270371061e5a288111562203c588800316821d4453e82b90682061c1f080f5160206cc5778a630ba61b142f48c330e86218c4478b311686313c1cb821719fa1c24101421783662bbc24083330076174c51f89e3134a26ac45d88eb120a24fc46088ad01aa096c2624203968a204455882b901ea2c044078b11200a372458e4193968a2044558880f1622000c5a08a6315ba06cc57782b9030e03d458085d31652065c0c9841d01ca2efc10589eb10ee1cec40341b983662bbc5dd8b30832710d45948b4510222ac415c800316820d0407a8b01036600dc0348b1d1686430c34686d10e8618a20c3cb4510222ac44078b1100062d040c3819306820ae46058c170b36093a0c3c0f5168a2044558880f1622000c5a0814f0ea230cc1a082b90e86305c0c382d88327000c5a0814f8e86000c5a081b3152e03d45808751153903d65a2880f1622000c5a080f521022044558855d037224ec0c840f5968a06e4132800316821d0c598875114fa203c588855d0bc6204455881b315de28fc4f18689043601bc038851d0a6e2abc25b86a10a5e1aac68681f90b5e080c5948b1d00ce033c18282fd0606298c2ec845708e21224412803b08e6218c10b8a9713fe257405080c300b2094c0a780f506662b748468b1503a624aa0a7c5d911da23ac4a0896b0982064c744814f0949085e0ee832d1322240c10b421b968a06e40018b41101e2c442ae85e310222ac410d82230b5e03945a288111562203c588855d0372000c5a087510e86086c111820314c6178c2d78b3114fa04b4106816f152e077413e832d08e61c6c4bd891f059e09bc16082f7159208f44128891223d09be5a2880f162206e42ae824f84ca201a111c1910b52150a10dc2650aba06140968295127623220dcc00316821d0c598875114fa203c588855d0bc6204455881b315de28fc50989e301c60b145da85af0a661ce48098aa706162a5c1f08219030a0c441a681dd13222b740968a63120624bc204803b04361b7c564829d19ba447c72b8b291236245434c8b8d11862c7438d903911c20dc423f81b88413190c0f5c3ab1b4631244fe41b380061d3c5a041398c7e120465540d781823e6204ac5650be203747d74033841202544e280d700660f4409c81eb06ae273c17782bf0a8d04e61048095138a1d0c01983d10272) (q (ReplayFast.packedGroup 6 0x439c41e41299142058c0af812909da027a382c0df061e150c106870502591c1e86c90bf06111c162f589eb0ad11bb600a871109dd1b9e05e880689071e5c6c384828d9b264c1d346038c062ca2068c1dd064e0342288c191100d134628884d0833b12340ce46cb90c63a7c35bc74908691ab63a481928c37065c19980f6893315742f190810b5e060c24c453182fa0042101c2bb0406091c4e1894c89df1e1c3c5853109dd17161c6840b081204b222ac7490ad906b644883530796113422a81770b8a06b2073c74f01cd174e2e9861a8d2f01c403683d705091a06401870d0e16019c30342499d56253c12446298aba178c6c985630b21186e0568cfe8983046404f4491960218fc4a9447f8bba29f21acc70b0e1a019a08bc2b9146e045c200895c856f23d430b40d786b217f415b80d6806300c41a08a9687cb11fc863434b8a5e1e32175c50121b204b211ec7091b9228ac27684b509221012109c7cb0f0d045e1e5811705cd07be0448ec083b33b9c2ea4031853a10cc56e819306fa2ca46848b01032e0eac1668827147e278c03a831101122c7411e821b179e190c41c834b134a26a44d5861b199e0f9453e8abf0aba178c49f896d1182076405080a913ea1d6c2c8821315de11cc2ec86d709823c3429f8030816302c40f78c0d0b220ba42468a2a81630bac31482ee8113209c4b1837d1cd90006058800101110b4e15c82d28c831c14356462990061ab4515462193de0f44310434f8e0e0d3a310c67b13de300c0f7862105da200c515848d0e5918864f781ef0cf6300c2c4872d03ce0d3a078c0f10e920a72302c85910b6103c23d4253944a094a301cb1d12ca0a72300cd610b760b8a24cd01b221a12642c8456d86fa064a0a9c1530955143e0af839086fb1d0c1be441580b2405437a850f0b150df63a7837d082a220c3e987e90fce15b4512812d0b9f01bc42845b18ce201fa179c29505e50df644181f7110610541be8c330019169e3a48ce28b4b216c42c840f1449163642c90f914490df6441858d06fa16060a18a7121f204b21bec883082a16345e487490b02166484b8bfb15ba0df42198f87152d16362c6859b8e922ac22ccc7510e9229f22c6c8130e922c4444181f68b031d2459844158ada220c2c08413082a289461e812c8b031d242f48ce88adb220c21bd063086d0df6441896f06fa28922b5c847032515a63528d1a8ac7145467a4561867e3dba2acc8811c5e096e27d825a885f221c6d08a2510b106660cc842e8aaf1f4c5c945479a1a038c182870b0e7d14ae35086a50259149e4018f928a4308348498ee88987209c29084c28a471abc355812c8a431d24711450d896a02f2280c3ff080204b2264c2b91d1d113e44f908d089e11340d382ad00b11316512885e8987000c31844b391121f4c36644ab895605ec00844aba16a05ec00944a58bbe12dc2d5449f8d9e1b442808a22893b145424c449b91261dc2245c875004e100c53041d38e12074a223c403004d06be1a0874f05721d442fe8e71018203647b88043022609c415b8d3101b6016422381af111e317223cc3410572082c23c447f857224ec403870b00cd11e61838bbf0893060407444419c3a019a21fcd4112f50d3e382806683ab02940ea8ec481fb10cc07e43438b7232a20bac2af1112100c6258343069e05d462b434388060d0c226443d9bba07a409d403d869217bc01e443b90fa10e61158d7f086f289442e44338e922b22213c7190e2e075c23c43f18e161c3483243e7911618021e7c5eb1d210d7e43c885a86af1ccc10583558276201a055c0ab0fe50cde4f5877c86270c4c2c643218e920fc2181ca2b226909962b3826485f70bc43e042f7858631ba066c13101990b8e4f58fe885b322847c542cb8572289a048c67101210546338815085930b044f042c785721902162c7dd1a4104ee2b082c4817b0b0c09d4067817a019a095c12b00cd04c6098806681c7038c03340b7816e019a05ac0b500cd04de09b8066813b027403340938126019a162c56300cd023e047806682770b1403340998132019a042c08500cd004e009813a8023004409d40e9802203a215fc7430871043e038806d07ae043a14ec07514c509f62e7849b15f509be03a823c84d301d41b042659ca616aa12dc47b04a745b4096424f80ea1822121c885179108f6755869715b908ae6bf841504d1088e1f18838843b36c452a8a6f06422a8210dcb4316522b245318add210a20e458e421793d633a2101cc951c2e019a08bc455022e113a086c1610219074e77b8ef100cd06e660b844300cd06ce0058d64833b304c0c8c2c7059103be2cb86c50d1603bc4e34117850e074a08ac6f90dfe1a9c2aa40ef80162c72073c0c106b217f402182b71a62274c0ba80e7020203bc67982bf092a3dbc8a882ea8203157408a8d2e81cf274c1ac85fd1a6205d42ab825901dd0366060898e814b210433d8c8080bb016c02e87c880eb064c05280d900ea2d0c073835f1d5233a4201885b0e6e1f9c11590b681cf029408b878f19d2036403a8b43107e02943a18b3100162c7458882f1069a39c450280e7145a04046d38921081a1cdc42d411781b201d45a1874f0ea202943a18b3115de29f40058b1d1622045c1788e711cde039c5808433020212044a88ea3152d01d60528ce900ea002c58e882701b2) (ReplayFast.packedGroup 6 0xf6c0f4405b8eae016a24fc6eb0eae127a3b3c7570dd62a32213c7570dd6109a1b1c75706c51d8637587571f091d7e3758757128d0326375875701911d1e37587571fbd051e3ab81468c971d5c32546598eae1bac739460b8eae19622f4c7570dd63a022d1c6eb16f915f6375875716cd1316375875711a90f6e3ab86eb11a10b763758757116d017e375875700bd0af63ab88b284bb1d5c46640458eae0112115c757118d07a63ab8cd883771bac3ab8ca6820f32bc28586ec81af09740dd8a9f1d821f4c06b810704ba06ec4f88a9e83871ffc04382b08377041c12e80d710c607940f489e91d8a168c1d786a3009a23743de8db70bd6144c7bc86fa820f09746b282bd05ba097406b8863038607940de81e903c2005444b82530fa61d2c39f84b9037601c435382b1098a43ec3ff822b1eda276c2be86fb0c16041c19f83da8afb01c43ec854905621bd44ed87fe857b0b7412e81c3057a0ebc005857c85bb097406b81e503d2078480a82dd0bd20ebc3c090830782324411a85170b2a17cc3b345e985ba168e44b80d688930c2c224830685bb0974760874b04ba3b0454f80d7038606f400a87d30e7e240425c427d8f9a35fc11584c484bb035c1be886303ca07a43a4874712c609744f4875f0bd2209416e88451b6e1ef42898f5681af0af42d186b70386201c3a4800b10c607a40e8874f15de035c6af8b011a5e09f458e8b29166218fc6cb40d78b461d2415e81c30e9e07840218a2101ae1d7e23c873d99c6166a2d1c863038606f415e886f10e621ac6008d570fa6061455788070e7e168c1eb46cd8f1a14bc4f945ef80160f2c43f86cc808f06a42f780471c3d1b661fc8390853f222427d829e808f154436c80470a550a7e14f812c8dd71bac39e475b90b6216460d847a81db31e4076847a8d6b1ad467547558d420f3a17bc34905ed1cf60018a168dd71d245094505848e08fc098812709c6016220fc06d00de171420f442f963a1d2458f402b9fd6282a00dc757003600ac46941438fce050a129c887085e36843ec825288530d3c2c943b1825601621bbc47b09590d76043812c80cb019405e41fb83f6078409d43518582415a18bc2b907962c3a18ac2b914610c0634488588513123c2ca42819bea12aa109c79d0425097644782888467099c4f441458e2a15e2092c7090e7e281c18540c583421bac3e78bf0803f0d4451e400980b2405460e4001803e064c0018009000203140ee80838e822cca000c01f0012000c5a48c7b0012007c1d18c2d059e0b5405080010006209c52485a1010629fc1968a651d323592041c74d024900060008741024900065fc808309861da461683a305aa20bc0a68505024a007416780090eae23ec613800316661d343a583b114fe2bc445988cd065a237c4858bbb0001007e00f81258012205a070c8870fed007e3e9801e80b7285c4f38b68803f007c44381f70b1a002445a401f80120c04004805b003e21c459987412059007e0058009003e02260018b1e803f002c00f871300122fe41d1882700b6218c439808910e2190c418878f09861f3442d88fb0f9a002489384fb02490226004830080b7002c0048bf9074620bc0018e54803f00245fc83a3104e232c4178e5516521d6c58e40098e862fe41d180091062130c3c7801f10c6016c1be88fb011200245fc805b0e860e8c41884c30f1e007c431837d11f61f3443a81248013016c1be80090e9210a2044c1450111007e02d837d0efa00243a188fb17f20e8c041882f0f1e130c31e80e1003e221402d874317f2020c261800906fa23ec3be878f074620bc31e80e1003e05163fe87dd024b049442c40e186fa22043af8c670f9a216c1f081851c5608a43c4861f0a5e3d04070412590b60f840c28e2b07ae08a429787888013002439e405b8012139a00fcadd165230ec58e40098e86007c0048771113a1df43a485f5185a20941ae91591661007e00487710efa01443a48ab1062e0a72004c77d028a30b41d1856b00122b5c44d801f164a0494167805b065a0c5452f8e71155504960ee805b8ec229e200fc7550ad500262b5875517f20e8c433882f0c7a020c282878f1bca2f3c3be8757185a130c3b4801f163627744c2825d05aa02840048fd2803f2fe4433808309861da41d1882f0a0a37945e7856b0efa1d5c1d8801f13ae2334459890b11be04940ee805a824b15c447d8c2d07460b3c16a8001065a016e3b08a76803f2fe4433808309860e8c417863d0f1e15ac3be8c2d0abe007c16a80a10012164a00fcbf910ce020c3c783a3105e18f41bb877d0abe0ec43b485051bca2f3c3ab88fb003e07740eb88cd1166242c479828110221edc7788085024a016c1fa82331c551ede3b08a6c8efb1df43cdc74916011df661683a30e921d4414e8f0114f91dc60a282578e922b720a2c8fb17f22ea41f4878f1c5608a42b581450e26130c109c709042505162b58bf9199a23ec1f48c61028a2ea4282886904ae1d5c6168771179623344c1879b0ed21d0426147718ad60c9c3b887610ad51dc63aa8a7a8eb721c45e747578eae000c52147578e9228fa023c2a7113e06a451e8453008e021a39ec00b09cd1cee2738b4885b3228416c8ea10c71134615c8b0e894f04ec2f082591e16164465c803f00ce016425384d080c710f43108062814b1ce468980a48e73))))) (q (q (q (ReplayFast.packedGroup 6 0xaca345c20b13fe27ac5ff80b488532004310849508510b963e6887b05ca216a203cea908f50a7e43f8ea9187a101a0ffc2bb182502ee44481ff017611ea0ffc8891d6a0a7a0e5c33b05720c1a008c1550021071e3ee87111712071c0e589ed03fd05fe0bf868a8953100c43f8bef030612a22e2c2b90e120e744f5820b048e27e42e245158a2a0f3a3e0c4c30e391ace2a885e70d65141605b806706d1137e16085c505a70b4c1ca4295852a061429b812c885f227c2178845126e27621d8c245047e141409684df1b6a0ec21fcc3f911b5151e3cb822a866f34342a383368eb704ec60285528eaf0b4c1c646ed90fa169442e87e914491b2600580888aa704ec3e045298b36000c55944fb85722e22031c49500c512a651a8c78881f08e48938863081e13ec5a0440f9f8608e64318adf10e621bc43581c31f9620cc54c823915960b8441e87450f1e2ccc3a68f8714fd0b8660089ef04da20e47e582391b4e0b8411d83d987b22e6a170c83905c2103c09681851aad103e043874b0aa508e66898ece838721ac4378863038607bc519823885cb1044207812d0fb21e7c5cd852f0f120dec41f423990de218c600886a838721ac437887310c6070c17282e1116a12a4005879f0f9a29c43ad812d0e1e324c11c44a990c621cc437886b0d922c0a172c1c310d621bc4398ab314320b9423d88b0838721bc041886b00162c7c58184a910de21cc4318b2b1aae1f4c600874d047629fc294874b15e204e46cf878f15321fb40e146c998020f846ab868900163cfc58f8b3b1656279c565874116661d2c57881391b361e3c4a788c50c0f0e5c2f445a190c63f2a2c2c82d1062168400588188a7f14fc3648363085515b63f2847a807b00f428ac2f713d5143619d854f0a921404227442f997627a212dc1d90b1e164428a868302ae2e42065c2471b9a032c37642558e1a1c2c05a860682b30bbc1738159145509263c38f530ffd054e3a4856d02a507be6d0825a82a707bc0a9800c83df1d4435687fb0d5a1d3c005842f0c9e1d240f78743049107be2c286ad0e9e1d24286882703de002c217864f0fba207c3a18add110209522c2c8270d5a054c0788749043a002c4c6821a8493209c32682488a1b209c356800b085e193c32687090e02092212ac64d200a20ac85e888f072e1e3c15d875682a703c4356815304aa01f603e847a84ab1ab412a815280331f9c3f4810b047604b42a1898b13d6006428685b287cf161423d885504761f9c1f3485586820ae43a88c0b02de0afc31343e7847609e642a84b713d6090e2a385b282a71ab4005842f0c9e19342b88243115e09e480283970e920f9c0a990bc87cf1ab42b882430e92002c1f342798486209c13c48af8ae21ab41218827115e09e63a48278915f15c435688af0487090c3a78608915f193c3268331135225b43a488ad853a34ac56e489d953a2a5a124c4c304922a8a44dc33314f9223e6d18a9691171c2445f4883935a213a440c9a5129e2a8a43bc8110b350eee005861a86a329a4442834701360d4460785371b1105667be805302b10a06245807e800b00141dd828090e30df43fb486d82620e3a434c74703d1219e2ae83e490af147c0334045808a2522429c06b13e51bce14586f290a310343dd47599102300239ac7e908f61cd4840468f88922182345c06d08220e2a169c1550955054e169840d188a054c60545bb814e02bc2d144c58e1604da1f3c82704dd0e06347868b09ce002c21743318e920cc20d6c03b070613140d6433181de193a082cc7f096a2d72069c8370ce2057c13a80590702144c37a81790a2e162c09d80d31ad20cc42dd40d38dea05e40af805907ce030408283d50eb2034c2d248398cf62762419c86313be21ca262c8e5098902262178088903720fc6db83a6901328245e985dc8fef20442734281868e303c1fb828105f11fce38485108ca3219c328461b901e139a217c815085d1126038806d07ad087e2858ffb10b5025e03887e9012d06b60cb83330c3631a407c41178e920d0418b8891035a087c08b42c3858611223f5c51509333cbc24c47e19f661afa112c5e108d6089450f47c98aba3c22348c0570d21132e3ee8e3883c3078426545618572158219ec2b9067a402a3e0c0670b1d1ca638487288e5b0f9423c813a84f3258c1be8eaa820304042ae85e304f11ca63ef878c81df03bc58841e78b2a16444f781e70275070638581c08a9b19e43d8848f0a9907ee40281fa8dab276442289ef055a05ca2ffc0bd05fa027a058c55d01820cfc2f280b08477104c11d45238bbe17fa237c2350e590f162fd859485b7123c78542d9826e0b62094c2c10f8204b2012c129002a1b5409a806d05b6002c01281b307890b6e03681350daa00940d9800b0252157c31d846f0e5106ce2af852305b64202012c129026a01b42af81b30a4618ec23788bf00491b56094855f1e9a13b438786d520b608fc58b82751f651f06205838a8e5f130c4154129826a04a46b5800b03223d7c2058c7f026a04a46b5800b03223d7c205841b1b8104a639781910abe06140c1898902521b52397c191026a01bc2af872f030a0e546fc80cc825304d41c78f5f09ca108409480588f6f22246ad477d96562c4c4ce868b00162c7a3b8ce5914fe44ac559475790121e1a2e3c3a90b8d168e2d181e88dd7) (ReplayFast.packedGroup 6 0xdc7358153005600146ef859a806f00dc03488790c0a05f42b6885c806f032c015803703b221e41628ba31459032e0838749000a255c4e081270196085c40340cb9382032c39c81570f4a255c002880502de1de41c8817d001a04ac03785370a6a0492095c7790eee064401580370fc204aa0bec7e312ed05be4e080cb020e255c0938005018e216c63e8385069625da0aec6f30ae60e42095c805096a3bf48828404824f200c09541258b5616cc2f88c9a820f00ac01b8005002a1c44123810712ae27046e6894d02ae049c39c826110f204944294107805600dc123810701ff20f4065c87900d1023e0028ce8805700ac3ee806880d70014438859a805701ac00287bb027600ac11f8245011e200c0c8800d0bc6032c05c80591972117c13280c68173146405c40cb8f0a2d7c2718cb900b10036002800c8127162c66585190a161e12047c06b0f760d52015c06b0f7600ac047880322d20642047ce17026e0e52015c06b0f76024c0158e17011e0e52015c02b012601ac3dd813b10060aec0c8878d08c2162c2fe8d611dce143a015c093014201ac002859b0c7a0d6c07f8059019609d44e089e50f4e0e341c88e6b0d06200c15d84ab1dce0df40158f3517ea139c4b181ea81971eec62f87871ece41dc83c88030e1e023c2ea40938196024c07fc5190a161e22049c06b01960d6c04940cb80d61eec09d858f0b2617e40ce861e812701ac3dd813b00b21c2428890370f4628542c985910bea1a0a035c093070e0d54572855d000a01ac1fe8dc080d7024c1c48ae50abe0e1c70b87110a620154277817d000a04944f986cd00d6319c0cd80ca812700140498ae50aba0032065c743231d024e04980cb000a04ec0b781d31c2e1c3c1c2815d0bc6106c092878d08c2119c2748f411972164484085af0c0225dc35f86dd01fe20920aec1d31c2e0e14387816f000a07fc0ae878c83ff074c274897703b107ae79086e104ad07660028dc083a704ec3f9419b90f202920b7c0050b360ff43fb40ef8bc61c92049c2bb1c2e03bc1da8f39129a024c22040ef800a03bc400813b0aba25341df820302bb04942088dc081df0aec70b800515ca43740ff8441013e0604077812502ba08fc1bd82b482bb280c3c490451ecd049619a8ff681df1e0c5018f670a1614242c940cb801601a62738877000b0b0400280690abe032c70b81d2819701a400282c10066032c1a08347069a03bc0ec81251ebe416c83f412580d200cc16080050abe201c3a7874301960d1c1a6834101de07643148a4b061e072426240ef81960d0403480331cd61d0c3a7834d068e1d4416080050abe201c00584e7004a102409680ef1dce1a743148b4b06620494411858e824b157c31e86650e5e33d44d4859112da16d409240ef806639ac261800b09ce06cc6f7863d0cba2d2c39789a52252203c7338f59151d032e3a782c100d200142af8807019615147a08731000a01a40128a1d2102102440640cb800a01a4160855f100e03bc38080ca81df151489c40cb80d200cc7358751058200142af88070016139c012870d0e160f9409b80cb08120fdc0968def0c7a44a440782a31cce2c2c0f58a8e81970b0486c838a80d31ab420680050582032c077815d10f20d7c03489ef014a14dc0bf83c3055204b20aec00501de04ec06586ad081a0d441be82c10d22066c0b1815d02de302c255839505162e241c5419b881a0b046358c4502ae12ac187828b1712092a0aec16307bd032e356840d06a20b040ae819b074e21446e68421048e0cd40aa87f1181645d406543a7800a0b040cd835582762e220cdc6ad081a0df400282c101de0d541d3819b01c611947a0419b82760eac85a8a4b08ca066a1d5c3951ebe0e2c6d7868e874f1ab400282c106aa04ec0ae840d06a20df46058309069a076412d8d930b262084232809b10b6033425640ef8d5a057407742d3838a0b4c6eb40ef8d5a03bc1be8351081a0014160870d041628840b7826e82bb10341be800510f20d7c03480a50e6a1f9c25684310a861162092c80f0c4504366ea882d15260eac56b40ef881a1d6206dc559160100160028e6b004f054c3cd400589b2009c002406990f2026a002c03708aa001403487490ea202241608b0115ba01d414e8a97165203bc2ff863f0b7a1b9405681971296255471d88f511ae1adc30b80f3081a1a5c08c80cf0a860e2a013c743006e136422a80690e921d441608b890e121d3c6af8043024a1ce4013834d08d2102c204840d025a139c35c87df01b611b41d3815d021911a639c870905820c1c301873708d9009e26c874305822e24092874f00d21d443958469004e186a301cdf3074d11b683b895717461e12234c40d0c3504963a8874f008600dc6af8455000a01a43a482c110f2207c40e84e70d72036c184840b1dfe2a0206dc70905820264234846d1502036c0928a07060a1e1438387ab1de517fe3018b0082571c3c3bd812b072513663a48a9109ce136458045a39cd6054c58044d98e9e054c73587430e9201a426c8751029e227226cc74912450016448800489ab10cc56542cb89b213542d1414d89fe1b440f4814d07520b420dbc22b1f9d0206388808082630b0445f8b890e1a1c2c06680e3194a0c3a084c0df05823a442d984b5036e3a141878543021217fc0988b8485670cfc15c8c910596)) (q (ReplayFast.packedGroup 6 0x103416080111932000c00282bf0022002c038840d09be090414582c1013a27ac45f80e308ca0a3c84c86a30b3e037c3448921046e026c4318089168e18c45328b2b1caa1bbc4b48b4120222b7c0cb8d2b1c621b44581853b1c26096c11284a6813b0014008800b00e2103426f828f213211241298816813701b4038840d0582002c6ce9047051e137a008c09d0022367404d8183144a0dda008c2c1081a036c1c78397013a002c0638011039a08a416982bf10c6000c06587c32132289423d8aaf0861036e160800b081a027406382d30022073440381bf02f641a413d40cb800a2d1c59d897d1665031e1c580c70ead0276160840d061e02743998806813b0b04206800b0a860e2c04e80db04960e340aa80ca81b710342a182c10016014c065c01302fe42643e98094818f0e2c1258053095500463f88010812b000c049c005168100461c68011072901d60c8886c80d31e1c1d8878480a300146a240378c5e1ad43ed812c80671f4c2c64027800a279c5658b3b0246047c1654025877a08dc50140198582072463b830e800b1d0c002859b0032169a002c751004e009400280690e5a006601280270bc600643a189390ea2219c06340318c422102012c74900ea006401383530f36054c735874911220f2c012875d02b21c9c146402588aa009425d8019004e1e6c0a98e6b02d618243a480310ffa17ba018c02708aa00643cd81531cd6045c063402788aa009425d80270e9200640198751006e380c01840378e9233a400c80330e92009425d8027049e397a019c7490b46009e3a480190066009c0288ce8804f1d0c00c80930ea200cc0028433012a0d1c065829d152e29f4598832d004e39ac01b81928197218c00c8c4d088e2652049c7510e9200cc3a18019102a15ac39d837d012602541a38036812b00cc6744093902a00142b5873b06fa2ca4005808900ea39ac3218abe806f0064201829f06be1cdc25440338032178c0198e6b1cbe166c3fb8407053d00ce3a180190bc61d2400284330d5a1ff43a88d81062229f45988027952e202459c40258e9e1ba200cc749004a006467440258e9201d43a88033004e00943a48455006300c458040338e922b743a180930b32009c00c859b0e92009401b80050866084403a829d06c2032c0cb8bf70142218c1894027804a00643a48751004e03bc3a880190d5a002c3a4887900ea0252013c7510d5a17b400c8749004a009c735887904d2209200cc03300321d3c3a8814f0e92009422a80318e8643a200cc749160203d40198749000a002c03e801921022ed463e84b7096a0394735812d017a00c484d40338e9201d401987510e92009401b800501b6002c248808881b71d240128455000a433a049c749004a2a5a019c751006501ae064861c80671ab43a7874900ea1d0c3a4802508aa00140198801100a04ec1ab82c3103e036c14080eb13de073c1338ce480671d0c0058455000a00cc384810f0fba2e240e3848b099621e440e8f13012500ce01b8033001602243a4802508aa001406d8879050218f4588838101cd00ce019806b14b500ce2df803281cf2b743a48025152e039c002843307321d24577829d13c62ce453e8b311cae077448d8919117a17a421289a081cf00142198749006e2cc414e8a7d032e395c8c286d081b71d24005802508aa09ba035c5d915cd00ce2e18a56804b1d0c07380db0e9201d4012855d0bc61d443a7851f07ca032c2b784b500cd00963a880db0e922cc407380750e9e2bbc5808481053a00dc2ec89e315ba01ac22a80050866009453e8033011218fc55180f112a2253c43186b712820f9c43a8ea51036421459c86c70c0d00ce11e803281e30a7401d80370bb2278c56e8005086625444aa8bd51282235c46089691d4a05b41c188ad0a7a15f40d683e30a7d039e3a4806b1621036e03580db0e922c4206dc74f08aa1d443a1804301b61b04073886707cd039e3a4845501b60d047358153114a2fdc58040db818e1d2403a800b0ea21d2404ac21d08aa001410d406b8b2e01ac22a874901e20254431874f0c1230cc39e40958e8601ac3a483bb011200dc1c08b010c7e22b44b5894f0e9e2a8a047c80304a901ae00280690b2e204c2cd8479027635d400280690b2e11e409d875107c901a60d7875101cd00de22a864e805721d4530402591360a72006c1bf0bad00163a18037004a1e3c01584c31cd620fc034800d005600942618e6b006e1e3c421867b107e376c22a8751000a15742f1806b0b221d3c40f87eb00863e62035c00d0aba2f342f18037004a1e3c4218679005600cc2c4806b0aba1c2c25a825f17ad01ae1718731134500de01580250e86130c735878f001a41dc33c80fe804b1d0c3a4808f005601ac06d8751001a001401b8089001600cc3a78025114a03ba012c0db0ea200342ae8bcd03ea00ac01987b9004a178c002809501963b9c80d81b30b5e409c25a905b05b2162a077c26917ed00de077802b00d6036c3a88193152200dc735810d134a22ec59c8a9708fe2cc2077c06b0ea2003400288630e9e023c2ae85e3131a1b2c21a8995107615bc25b83f881b71d44002800d01ce00fc15d87490e9e023c0808a2106b2032e2f1855d01de12642c84069800a265a006c79b02a639ac0348a91001900de1fe888512e500ae035802b006e39ac0a9806901b6) (q (ReplayFast.packedGroup 6 0x19141bd4383843a04cc39d868d024e0fa447d8811021e213c4da896d06e20e643a580e70ac2036c0ab8d2887031f143e3876b0c32048408f86ea86fb249c4678eed06f718741158377824215f21b9c8fd1dd906ee3c9879504560dc41b9876f045e08c409080c90afa11dc251845c82cb1cec09384d5043a1e543c981330256039c40780ff037619140f48165185a395c1b341658e76049c26a83e9043a04cc49789b119ba067442780db1d261d1c45c8165096e0d5a0ddc3e9037626c4427876d0ed60dc45068614837723ec47e81bb06e10b86408810e810f1c4c04981c50f1e21ec04380eb13aa277c1708d00810f024c09980870603172c10fc74b0201021e38981c501261f4c43d830110f604cc3c7885b10b2087c043801706ee0a32043c6c90c7e21ec23d80870e9614ec08086870d9d0dde09986c90c7e1d2c0808d9906cf1d340a7428d863e0d9c1bb8003051909e611d87e700fa09e2146c78f080608ec20980930e9a21ec14687ed05610dde1b388ef01290da643e8436839f26bc0e7436786ce0da204cc2c301320c2a047c70d0e160ae419f8e4b2122023a110c07d1e9621847eb822102590da604a8741098601421b3c00b01290c7e00180e686370c7c087831b029d023e380808e8523170414882c686cb17dc14e828a86c314ac28a40d381a6420a195c32b0a4501a6040806886bf10343764105820a064a137c6a104dd0d6e30886c286af184435f43558c221a121a9c6110cfd004e308801286a3184427a434d8c2213ca1a5c61109ed04f6308813c811318e404443498c6602221a3c635011104de09b80888683199404443398cd2022219ac66d011104be0978088826b04d404443318c560222192c62501110c76333808886271384044430d8cd6022217fc6af01110bde34f808885eb1a6c04442e58d320222171c66301110b6e330808885b3197c04442d389d60222165c6ab01110b1626e8088856b13b404442a989ca0222151c8a101110a7e2b28088853b157c04442958fea1b8a069c0d30f010a3e38f8426851b21ec1ec4223863a088a145c89305e90a063c8903a84fb08ec82340098be6002200ec01d0b7509ee1fd841e82eb06142e740e181c205d2010c0210ec109d602b8582820b159c082418b8e16062a076c88901d909be2ae84a484d30cec26442678e021a02132c70913f109862f986f084bf18fc6cd4239869208e212dc67905b5095e43e858084ab000c095424f90f629d2123c003029d08e606f82f713d608e211ec637011108e61029091061a200c05e84b503160a542d942298c760222112c8030e1a083438580e3061d03c606180f0800b00142c2421f800a103a0e1c005038508760028238843700142824105800a041210bc0050ee1084e002877c84230014306420f800a0d9a101c0051119016e002805a83ff00141d741f5800a202a0f5c0051715076600288a88053001401441d3800a17320e6c0051db5003e002800e839300141cd41c7800a21ba0e2c0050c6106fe0028f10836700141f541b1800a24f20d7c00510d506b600289fa833b001463d419b800a31fa0c9c0051ac905fe0028a4882fb0014668417b800a0ce20b7c00510c905b600288ca82d700145224163800a2a7a0acc0051d0d055e0028e1282ab00145084153800a0da20a7c00514fd04ce0028b2a825700144f34127800a2b7a092c005114d048e0028b3a822f00141b2410f800a2aca086c0051145041e0028b468203001457840ff800a2c4a07ac0050c1d03ae0028b0281cf001454c40db800a299204dc0051665020e0028b2b1606020c2e5874b15e1020e002809b16562d1c581800b0846228c52480db000a002c39d868d01121594344864d18fe21343a58af10106252c4a788c3134a112c6d1882f09aa2a641cb85c481070014688808281b70014581864d08461f2c3a58af101b620bc4d289a9129e25b468886cf166614ec3ce85d10425036e002800b18fe108c1cb893d073e171426a409b800a002c6b2402b8276019c2a9849d0b21002e01587cd01d60204027800b172611ec83890990d623222005c00500561f3407580810e1201a402782c509a6036c04d80e7084621cc005874b1e561d34644820f188a0e5c0018b471caa02740d8882e81d700ac16284d30f9a1c243c380db0136039c00580eb18520a2c0e280571fd61d3410780f500060014211887300162d1c5658e55013a06c448340f588f627ac811886081d7001401582c50e12036c04d80e7084621cc3a0800b0e9632243a684670a5a12e40018b2b168e2ccc5658e5515e229fc48389a5129e24646cd8e5716062a645158a208057039c211809b01d61fd401540f18b1e164c2f089ca81df1c746ea8ac281d7000c00280db168e002c04487410f1e026c073842310e62cac6ea899f11ea269448c8e5516661e8407780eb0e9a0e5c7b38a7f13fa2a62077c7f503dd03ae002800b01121df445a82ff0c2d039e00287cd00062b7c80880bb1169036e3e682e510f61e7c48688c501b60f3410f89cc81b721ec48680db0f3e0b943e6800b02c60f54136826707b240dc3878c9320b9036e3cf887b05ca1f3433e883f1d8a087c64840cb80763c7204dc0050135031e0028325156604cc56f409b910e1f340fb809b11690276002800b01121df45a38e550c29026e443827c8023) (ReplayFast.packedGroup 6 0xdac099812b0f1e053c0b881d901b60ccc0ca829f100e147c38580e30406063c106830b034618f4421839705be33bc04f892f02323b520d1cd2b12d625a44b3894f11f626b4427876d0aee0de405084c0832b18fc695896912ce0dec441418f85fe0b2c096417185720cfc16382910b82037c6d2868a82c322541e5831718ea00bc3a6884502c20d4c02b81f3197a1704828416785720f841f481a3058e049c19d8bf30c4e072a00ec19b0e7600740b881930f2a1e4c099878f031e059c14d88950e9a053c0ee819512e22eec10f419591860dc4651839701b6211431e802082cf1f1c3e2812b122a2474461896d06e20de4424839707320e84093822b112a1d342be8845029e059c31e86d31b3e06da0b8c01d03361cec3c78193031e065414f873b02e218f40dd8971129624540e9c1d303323af45dd810083a71c4c2b880db03a602b42bc8ca303921d4c0a741bb935a230c427837110c6176a0b8c1330042036c74b894b135a230c427886302e10656099863f0042036c7b28955123e328c1b3418f8f2a04cc095878f07e60fd40b9863f0042036c0c78f650ece29ca0c7c63f032a256c776417387d2029e0938079912a00be41f883d061a273200ec73b003a0fa4093889506da08c4117876f033604cc3c78193033200bc8148020805f0fa409382f10f2a04cc095878f01b6464448d81bb117a18fc325818f11fe24440a7802f00f20cb410a401d84621db43b7819b0f2a1e4c099878f032600741cb8399024e22540cc88450c7a06ec01080db1946349c0a78311055e05ca010c239029e367c10f401d86d6007408c817d124a22ec48c81991d960b5405380210e3500760c9873b04960664167919105aa0c4406d80a1003a037c22b80bd0616082c4f5809e853715c409981c3024e3ac472b827f81b608e40a7424b826624544d6884f10c608740dd863d0c7e211414f89cd01120d1c297850705fe1f5c52e812c837724745ef891511ea185474b829f01b608e475e814f1b3e04020ccc1dd06cd0656057894f123215ec38a8eca831f2254190830d107905c67f3837082d31a24109829f100e147c0a0c70b011e038c101401b8e26024c00d80eb13aa0712016c9d501d5006e38981c501d6021c049878f003600b408dc73b063a210c14e87130236057c09881290b1605041a38e75010a17942d98ee7096a215a0a0c73b0a5e05043eb83d7025a17942cf859d033a14841068ee90e9a149c185835902a5050617f819282630d247d6808882533a846c290d3068d046e39d812709aa0fa418e8843072e0a742c9858f0236022408c81930bca036c0bd874d0666053a08dc4cd1e2500b618e8843072e012c83b802d01b6064c18e829d0bca1f242c58489016e1c344d1402d843a049c39d802d07c206cc14e806b010b203c07f406b917e04c438682250e160b2c09b8128805b039c0998e09126224644fe83668037087409380eb010e1cec04981330d1a01ac26a801b005a0fb442789b711821cec1f681930336017c25b874d1172053c06d829b1e2d00b6075806b09aa021c016851d00bf064c0cd855d117e06fc385870d044a0334096402d803603ac38981c500d6135409980870e761a3410e81270246024c3ca879302561e3c016808500be0f840d982c10236127c4b488fd0326185c2ae8119117e0e547af870d044a092a08dc5b50326157408d88bf0296055a08dc2c10281017e0938133032a1cec346821d0256213c4d989b1136a26dc45d88fd12da230424f86d30236017c16e89131292150425d84bd02ae1c6c0e8816901ce0ea40ee842c823704cc39d868d0236185a042c78f005a1a34093812b04ba08ac489857d07de063c42789b3136a26dc45d896d1182127c3af86d30bb212f406d871b03a202140b4c3c105763102042c12701ce05940ee8198805b1a34093812b0c7a1914421804b04560e5c2be83ef031e213c0b2893480371c4c0e280eb00d6135409980870e761a3409180930f2a1e4c3e287c70ed6006c0b4861d02661a3410e812702561e3c4af88fd118225a4407881101fe043c2ae88bf0e161c340718085178e04040dd82bd0456239c2be818f02e200b42ec849f0c7a210c025839702ca10aa0ddc0e3178e157409f8645093e16d40ab8239016e010c800416990961cea0a0c55d16ba037c5ad88be8037048c3b580870e761f1c3e28713038a03ac03584d502661a3410e812701261e543c9812b0232006c1f083ef05421d1c0738165121e07a432281950752050430a895b12be246446082d704fd006e075878f0035059607380f382b20d9a00dc11902661cec346821d024e064c0cd855d058222fc385870d01c62f1c04f80a106b202dc07380db02ae0ca400d8c2d11fa0b4478c86148037065c19488e9125e03cc07c85c702d2006a035c133010e1cec346821d024e048c3ca879302560fa403589b1109e1f143e3876d0ed60df41b8837906c60dda035c0870e76049c1f481330e26071409180930f2a1e4c095878f11f60dec035876f02ca0dc41cb838282cb18f43098843072e0dd2035c0870e76049c1f481330d1a087409581230f261e541bd884f136625fc47e88fb06d61c4c0e280930f1e1dd430a822f046218f4322806b0c3a210c115845702420dbc2be8165037614746488101069615321bdc8fd0d1a1f143e3876b0702)))) (q (q (ReplayFast.packedGroup 6 0x1d2c06d81330202055c01d86d112d622ec47580f901423522039c0730125027e64883c1087a1ed424a842908de164a039c89700e603043e480ff012613f40dd4073812613f439d80f100e6027c64840f1824613f439d8133024e036c0cb812b001a04040ab8073072e0f0464884d509f21ec41f48cef125e24b449988fb135a25b43a08d170136046c3468373109e05ec3e3837102420f6c11681e880e713f403981928187118c4e540738e82035c15c855d10861ecc4ec80c301e20bb4174801500e504fe09f8f56827b157419740d78126043c27e88110e7502ce3e7905c80cf123c1e2400d80060032025c1c709fa06ba009c67101b215842fb80d70eb63242006c27b024e003402580db0666053c89181ed21460d3c0618e4319210036093827b001a004c0a7833301b6036406085610bf609c464889ef0511004e188827b001a010439d818113de0ae400980670186016404fc25b0109019e1748593091e3242006c00d008313f404940138aba04ec0fd81fd0585003613d82b9062206ec07f855d001a201c133831d0aba09ec15c83110166010400983c11922019c2c981e11e2612240718349061608040c74067857208d4098813d0626019a009c55d04f60ae4403831105d209344208843018611944ec858b0bbe0492006c55d04f6049c15c8311013e030c06080db00820ccc0a7818113de05ac1e084851c160b9c3d6824d1d4e0034009418187a20cf20b5c12704f6027c06080db0666053c15c83110302093461c816b060e2744179818a8303049c13d809f0182036c199814f062208d461c814f057203940c0816b060d06061828fa9083904f60fe84430616089c0c082870839027e2ae82b9062235cc1748271078232441e989ef0f92163c2c980db09120ccc0a781e10372038c2bf813d013d0a4e44b809284f7031c13d80b3002d09ee18d8323024d044e3b4811f0c7a19c4075827b09aa06743a0809b0e9a1d2c0a780430202003c1318cc501fe25e45ef857b0aea02842da80291a46037c09381131f0e0cfc073427b93d21ecc449847c84db1d540df87048383121c0e0426b8cb60af44b04263823e040404d80eb001e0d0c662424d9456318c033424b825e08c45bc813684630ad43878784842f17ac040804f13d6085a117c5eb042d080e38487df040508ae3c282a900b1085e295824c842b08543a68216844325d46aa42158632024a101c2d30f0907ae154834883c704bc0444167872e037208fc16701250096324811f004a15d20e9d0d915fe0c220e1c5510ffe09b43b182b082d3221c019416782ce05a20ddc80f0e7506de09687d71dd1061e0ac8d25043d059e3c781670b92006a0b3c16700361e3c0c38549036e05a4449867105b627a433a86770faa1d043a587ff01360404155826d04d6053c0c980eb00e214ac6f584b711e20d444f5818b0eaa16cc06d8f7d05fa008c17780e6836f006c0db8166830f006c0c386db0dba1e3c0dd852b0d4a05a44f482a50fae1ffa0ddc1670036064c0dbc24f02d1061e00d81870e7606ec0b3405380ae014c1aa4187810a06dc0b3801b0f1e1d040e282db0cea0d3407589e9112618f43a58101001e098c0de80bd03860f3c0c380db005204b43eb8575054a25443ff89410a761d34752814e838720044f5883f041609c4859418781ca1d2c08080eb0c7a0f3c2d9818701b612842ba895112823bac1b341bd802a1c2c25a89eb08e106de0db801a837708ec3e9888710bd06de338816883670b64171805883470a9c14987fe832b152417a86fa830f16d471f802882fb066c0b9c0bb002d059e049816702d31d040e241678036066c03d8016827f177c40980fe823309e411040a78e9a024a04cc19b03260d1445c8e930432061a043c55d1d1901e63a080928037024c00d806d8e82026a00ec335003901ae835809280c706f40f181530131012e03182b2804b0adc4a5401d861a0162006c06d001a09ea00dc713038a007400d8123010e024c0998025060204cc31f873b0d1a13542b887950256012c4a58bd5135a23d44b486150c2e066c3b584d7023226e40e18127109e0fb424f404b84be087a012c08703261c4c0e2801d09aa006c2b8808701261e3c01280a707c20a7c03580790365009614f804b0576147c4038335061a1c2c02c813704ea009405a83f1031e080a053c7130126006c14f81c5003a13542b8808702661e3c07380a7126225ac03c81c3024e04fc31e810901b6245c704414585821d34204820d02a60c1a084c19b053e04240c7840900d504fe099811d01b634ac3448e971472016a08ec0210335029e057878f129e246408e80db014e02b419481451a4d047645d874b0202066c11c8cd5029d02be180813280b715c409980db0406033c713401d8e26006c09180870e76024c0e287950f2604cc3c7801d0d12084c34686950d260a7c0b380e702e6016c45d894f1232074c0cd405b81ce0a7c091812b124a260402d837102d20e84434405b81ce0a7c1b585710266048c095822f046215f4325822b027e02bc1d0817d023204741a3822900b60c3422b805909e2449429284b7197607ac0b28ec282d30de43ba811909a608a20b3c73b02661a342b8819b057205a200ec78f02461e4c3ca8713038a024c043801b0ae2066c00e80e7032605843a681270ae2070c39d81670572) (q (ReplayFast.packedGroup 6 0x4a037c79f00ce01bc18682a9012232bc151406f85920b0483b894d071e0e4c151840b047e04b402c82d3066a078a00dc0950e8202540148009000604cc07583010052000c099800901d6006c31f873b0d1a026c04a8127035e066c0c9805b01ce38ec08e80da80b700a4099873b0d1a02540d7800900b6036c04782390b8205c41058a2e80b704cc075863f024e161c3a5800e8037002400180eb012a00a40578003013602540148009003603ac39d8127033a064c03780e700fa23a4497805b047204240a78f8709a9016e073829f0266049c06d805b19ba063c0a284d480fb026c0758c2700fd01be14f809b01d601bc03e82b90a3e201c16582ff0e16023c52080e301b62f840a7874b0202072407a8cc50b5e25e425089431dd501fe3a58cc5020101f614f82b900de201c112818e80df147c15c8141100d012618681ea80530254037804900061cec04a812302260024075819b1e4e135403e874b0052225c11c80e7029e01fc06b809a80fb03ac07f85b9043d0126001807d09aa025400480eb0336021c0c9806d0e960404093839900fe12040a782390091021e0018095112e039a03fc1270732061a03ecf27012901c6160826c80df1e7c3e587090f0e224c4868233040d01963a682488027270400980571e09018e14f8b6e8093036c05683291ec1010620481bf0fbe12dc19b826480330bdc0964013938208aa004c01910c60024009800b038e10e40254013801200640ff849b035d002600c804d0082004c00c8863001219c43c087650be6034c2ca8493009216c41ea855102b61bfa009c01910c607fc0d78551002619c42f98071010e1f2437f80fb098e2f0a020c01900820136001821c8083006443180630206002403287810eca369c1ea815b0ce21d140208151009a1e041b481430aaa1bec3548a2514821c9c320809680c701940018019043a19c408f809b024e002418f886306d201ac07e806300fd01ae4bb87e70b49019600c81ff035e01943d7889880cb002400c81af03fe3c9c001812701ce026c08f806309a900660018079003100c6005809280330064004831f0006049c01884d501360254005811f00c71d347c3814e80bf029c0a7403f8aba00f608c807d04f202f443084b5021616ca018c00300d600662ad803100be006403180090006049c073809b09aa04cc1f4819300ca1a3401f89b3136e24644608e5719ba053c06d803d033500fe0ce884f0f8600fa032c0190326178402f831d00de01940ce403f978e35442578ebd01ca34343a9835701c600fc0454065971202f415a81c080bf00c42ad80190326000c408810f029622fa00cc019006315740c940198ab600640c980090062000c09380e70136017c10a8327065209fa02fc0630336017c2da815716ba037c748853306ae05e40c28111020a150c05b405f8012018c099819b09aa039c093805f136626dc48c88c11cae337413f405f8012018c09384d50266066c34683e901ce213c3e180e909aa01940668709029e0834542805f1172036a074c1330d1a049c26a83e9073204ac08f81231f0e053c11c80db02f6065c66e8121126224cc3a388bb123225b43d4814c80cb0814066405f9de2019440340318032064c00480630ae2209c18e80310d12017c0ab800301b604ac09380e7013613540998329032e0e6466e8931126624644b683a5059e077c07440cd8e12062c23a405f863a1f240438f13026100662ad80191116066a00cc05f0326018c00180f90bca0b8445f8e9316ba037c299846b06ae00640df80cc81f3000c04d80090202064c049819b117e0b0408f870b0e1a038c3a680db01ce049c0a9814f061600ec69a81f912f6242436f40a5a0e216ca02fc0630326002418e803105fe063c05282cb0006017a059c4bf0e2d029618e80a5048a0494059879f0552238a074c6d109fe09aa018c031068e0d242f28ee71e260842048c2a90112019e12581350f9d018e004867100ce0244127878106be1d94026825710fa10ec0208da700b21ef40af815b01d2018c2f9849303cd018e09d8015100a20046d381150bee018c720820b039d03a62c9848d0e461b9a06bc7af0b9102460c980950bbe1574145407186ca17dc44986710122154437f81a5033e27641ad88ab00e214dc0e14013912619c42f98012813f164c789808880cf066c43e804b802e01062ae85df0d462f92018c29d1e2a0d22009c5511eae1bfc0ad8f36801b035c2c94009801a012c00480310026027c074878080130034025867110c6075407c81ff0f023c3c0338008806300c4006804b0ce2218c0ea809f09fa010413b8f0f1326144c2948003027d027e00680f903fd00c6006804b0ce2218c04f803081f316840064041808209da074c2b9192219e41e9887d04ee095c28b851306563d5c7bc86fb0d4e1aa411d827d1a3e3f147ed80e920ca164a061c359100d01be14e80c30b1d0026648867907a60f4424785f30012152c3ad829d1eae005441b851b069614bc03781ab04c103c6478872881af0224750834681870a7409881290b1502860de84b5069a14bc5eb4041818217dc24b80c30b29003600180d700820032039c1bb01fd019e0608066808301040c9855d09f50036049800d01ae0ae408f80730c7a19c418e89ef07a2188404d8561067a053c099812701b6065c27e873b0d1a) (ReplayFast.packedGroup 6 0x85401080318fa64042010c741000600043a6824701ce0cb406d8099004100a6023804280471544359802302ee4132011c6a50bce1bf2000c7410001001e19c834100b1000601080070002221c019804a8003000c04d80e7025601f400386c5004215c40c9819b0e7615742ef826f0e9615a408087d7025a08340c580bd0046049c0d8808f0052135400083e9125e10ac0c4874d029e077472b8f87075a037448d8915014e1e5c31e8149171a230c0ed86f70c161c6c81c88e10b5211cc064830b0b2a06d410d4023800e064c001873b113e008a014c2c10aba09bc03881bf1052074a011c0070006039c04d807d004215742ef826f00be13541fc874d029e1d2c0ee810100c6008c08f81230bba25ec48f82cf072e01ac06d81170076113414c8028804715742ef826f00c60fe43e58067042e008c027852b0061018e1fc85690fae04b411282a71dd2083414b84b505f60904071405f8042001c13785df0aba000c073809b00fa1d340a781dd1412246c5c687bf02460b8438485690a0206dc09684b5170a0a9c05e830f11ee038a018cc730df21bd40d381a10a9e04b483c8059046e018a013c3f71a65008e44f9015055a0edc03d40078006039c01180070122002c08f804d00fa026c259874d09aa053c5048bd31a69001e001802301ce026c003812700fa04cc364820900bd001e001813300fa008c364864301ce026c018811f02461cbc80689a5133e22ec47a8d350e32053c0eb80650426005c04e8617000e009a032c0bb0125008e00180230125014e3c7811f0e96014a011c023010e000c05180e70e9a049c04d807d029e01b44dd40538f961c2402787851dc60192011c1930006024c05180030e7604cc073809b00fa04ac011811f02464034029819b03321efc1ee897b171a0ecc48489a70ca20974489874b0202108c001874d203e053c06580da80a7028c00180e7013601f426a83a300f1008e00180210136028c09980e700fa014c01180891baa269445d81990e310226099807d0c861f2c384809b0f1e1d34040804f00d2053c0ee816700eb1c2417c815d0e7e09940c5907107f201d2029c00301361d2c05180e700fa13541d1805300f306641ee4053800601f407384d50002240c08080210136108c05181330f321d340a781dd0132036c04480788013002402940838012020a04ec009013900460048010814f00240e2405180120142051c00902fd025e004816e812300240b6408f8012058a043c009021901f6004810680471574043802307f20b2c03e40898012041c07384d5074604ac044808b105a07341ee89a50146077c45d828e81171e642a340898746194c0548cce810f021c0119079155a0e3c11f819100b20ad419c8088810f0d043d0809080fb0b4c11440678bbe279433981a70772019c3fc4079807601e2037c6a31aa101b63c784c30e121f2c3c387850e963b8c141824880d7227c0d48b27045d019e44f8efb0a55008604a8021000603ac3a5800f0136002409981010b96041c32680e70e9a09440a74043913e06a469186bd06c2010a031c38d155a326c6e7405b84a6135201bc655090500b61ae8036804704bc4f280668043002400181070136039c07580210d92002c129874b0c8e047c26a800f074633da010c00301d6039c04d802103261d2c0cd80090bd6041c11c80df029e010c0118d230c8e058c068812680470b9414f85ac8043000c06d80eb0e960404073809b0e9a008c0a7401d85ca018a004c0030126002400e86bb001205f400e833b057201b40c9806f08021f5c043806b00b500760368009000600b404c874101d6026c004817d005a000c03e813301ce01b40c980210c7e0072036c00902fa100c477402d8006036c0368003001200b400180e7106a053c0ee832d00fa04cc3b9801c80fb000c073800902fa20d40a7824f032601f43a580eb0086040469180db0046063404d408780120f2c037850d07fe14ac217407d93aa002203dc0c508a101e64888f1c80df002419d83170796225441a81cb089a0ab465e406b80120f2c44a8b091c9a1b5202dc009067620d414a8160803b002444a801c805f06842008452803b00bc3d989d9003a320a024c50103a500e601c803d8a021c1a01cc70900c228040788272803715740614013856a08a2004c2bf0006006c18f800902b2017a004c0130d9200e40018133001203ac31f80930016012401e80ff0e96098a024c01300060024075809b024e006c18f801700b6012201ec03d100a046201cc013000600e412780928073004c00180310006047c00d8013001203ac04d887d063e0da403581f1002e1a8c0fb803900f60bcc20b8721020205d42e985eb01b501ae43e806b06d1006e00180790035016e43d81ee8037000c00980310006006c099809b001203ac00986c9023e02543a58139020100a621f87188037000c1494013801200a40d780950026006c001812701d601b4073873b02661a3431f8e3b01b604740c9401b812a00a40048003026603ac18080950e82004c001819b00b6064a009c01b012a004c0cd806f03260a7c609406f8e061e7c05e8231056a1f443c5837f0fde2f12009c01b012a0024001812701d6026c0cd801301ce03cc037804989aa0e6410f874d1a4a053a009c0950036066c3cf87cb0e1213ec3c28331064a3c1402a80491002))) (q (ReplayFast.packedGroup 6 0x22c4a08f1a8023000c03280c10082013a006c003002a00340548847002100360288003001a000407580070c8e20ac4d28013043d0056018873a8027000c45d800d0136000466280ea801b000c054804b0e760034008c0970052064a006c04b0326000c02882550002029c3a5800f02021d340a7804b0e761f2c04d87970f321e443c780a9084603ac003864700c2012402381330a3a135412f868d0b96252c4a88bd5129e00940a389ad11ea25044b4808b0cb225144c3884f0c2a1b4447c805d09b601dc22d8eea800f1b240c986c90336000c02882550002003400e800f02020a7c00881d901b61b143648007011e049c39d809b01d600d408f874d029e0ccc01d8cc5006e25e45c68c211286269c06a865708320112008c6c90326000c00686c90e760084170400d80a2000c00381270002020c364808f01d604cc326872f134a22ec08f807f0135001e364819b000600040548007113e015401480df01fe0064017801f0e96098c31e8074800f000c02886c90e76026c00080eb0266028c326874b0202003c2e580070502048c009878f0441001e028800300021d2c00786c9014604cc0548091013603ac3a68281024600f44f280390126028404640018e82000c006810f0002005438680c50006204c51080fe8003000c006810f000e1f4c0168001102603fc03785df17da18bc890802a80030144001800d005a004406381270276043c003800b023e1b2406d809b026601343218223032e375440984d5134a26a407f8089117623ac4b685570002035c3a9810102ae1b5c36880b30d1203dc14280cf014900460038173001b001c016800d0022013443180328023000c02880070d92006c016800d024e002c00884d50f8226a44b681690006014409986430101006e01f8006801b1f4c06187b701da02b406980a90306082c7ed80bc800f066c0c9874b001a001c02b808900d6006a006c057001a066a00dc55d00e201a4403866f19e9001e0cd80070325003614e80790036036400680dd0e160d0419c8137017e0162003c00300a204cc01680db00ae009c0938197010e028c39d874b00a6055c0038dd50c861a34769405780061cec0ce81930006026c02f80570e960244047812709aa01ac2ae85df023e01ec23980010b21017e001805109aa1cec01680db02661d340a78057024e021c199806d19d9015e0cd874d032602a4065855d00ad00b602f800b005a004400b802d01121d2c07180b70ac62882016c05f005a1d2c0b480170bee1a8c2ae80e3016e16ac3378538805b0144001805f0016047c09186c9005a026c03189a51176019c00b80b708e61c5a033c00300a2026c06481d10f7d017e001873b010a01440018067005a023c04d855d016e017c0708473134a047c76e4067833600b43a680e5032500b60168173013100b600180cd0e9a019c01680b100e5020600182130266036c0aa8d2880f70144864871c804f02e403d83f705f20274013406980023dca006c29d00ae036406e870b026e0032023c70900f601a4040804680c302a401440078aba022400d800101b21c2c09b8006804f01ec013806101a102766e380ae80bf02743e4855d01c2017a003c0bf000e0a7404f40b1819202c405a8239041607ca00dc089053a201a000c01b000103960b8800081c704f4000404b80960a32015c02b000103861ce800081bf143400040dd86b2000206cc51f0001035e1078000816302c400040d3862a0002068c4d1000103362b080008197099c00040c981b20002062ca2b0001030e070800081830b1c00040bf84ea000205ec303000102e68708000816f096400040b58b820002057c8d9000102b6625800081530cec00040a18792000204ec0c10001024e05f800081230ae4000408d85de0002044c2bb000101ee1da800080cf0f1c0004065867e0002016c02d0001013e00082b91d0a0a442e089d11b4a082c4f580df17fe019a014c001057200a4027874d00921f5425b86a10e8234344f5808d00f5012600082b90091007e3e789e50ffd0066000801f00aa0ae444f82a7055a00640d9805903ea0194222812d058a08f48a782e8803f0004286889f03521af400c86fb05b206cc84682ad003d006617a801880f30a7401a407580ea01e203ec7d304f218ba03dc00106760ae41858bf30b6610045c2407980020ae419d850d035a0bdc17a82ea80eb0004172889f053e0ae419d850d0df606843eb807503a6113c1628f3a80eb086412140718002157428f85df0b1600ac33780a080d700042ae87cb0e12177c13785b70ad227940db84b51f8e00aa033c001058e17041058a41016a133a01ec00106760ae40098203007900d627d80008027000419d82b90406140413481cb21b2074c525820b025a0a8c01a81830025019644f81a105ee07d2031c04d01de375456b405f8c7a1cba016c315189600040608c110efd008e35188870045002644386a321f61a8c443800b0d92154474a85030012276c0cf802c80ab000444f833b00aa069c171844f032a140202bcd6f0001013e44f80010aba177c2db8569009e14041ff86a118e612c420a866f03ca2c52027c0010a1a0cec2ae85df0b6e072c2278057017210540d1852a80970b34000c0010129011e03a82450db1010e6ea882b0c8e2bea010c29f05ca0f3a000c0010042000c0b240218002) (q (ReplayFast.packedGroup 3 0x26944a78575002e07240048022802b000c008800101d6004c3e988870e9604042dc81f701fd004e006819a8023000c0038001001e049c041811f0136004c10f400f801a005c00680bb033500360288003000203ac00386470136003409380110e9604040078013002a03fc2dc8575129e2694002882b073e016c047401580a2000c000809b000e0034008874b0202004c075864700fa023c316882a8027000c02880eb026601340218c4704bd0046001800d024e0004053804b0e9a020c0a7874b0202003c00980110325004e001805104aa026c00080a701061b143cb80eb000e191c06d81d9066600ec2ba80ab12a2) (ReplayFast.packedGroup 1 0x2543a080510006000407580070c8e0034007812700220054009800b04a6047c26a839f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h56 h58 h59 h115 h116 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2942 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z3954,Z929,Z929⟩,Z1566,Z2267⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,Z2378⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,⟨Z1360,(R Z4119 u56 56),Z1360,Z1360⟩,(R u6 Z1921 6),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2150,Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u116 Z992 116),Z3980,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1586,Z2304⟩,⟨⟨Z421,Z3311,Z421,Z421⟩,⟨(R Z1187 u56 56),Z4064,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1746,Z2413⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,⟨Z1383,Z4138,Z1383,Z1383⟩,(R u7 Z1965 7),(R u116 Z2570 116)⟩,⟨⟨Z775,Z3874,Z775,Z775⟩,Z1487,Z2205,Z2782⟩⟩,⟨⟨⟨Z189,(R (R Z3207 u122 122) u125 125),Z189,Z189⟩,⟨Z1041,(R Z4008 u56 56),Z1041,Z1041⟩,Z1625,Z2331⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u121 Z1255 121),Z4081,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1823 u52 52),Z2433⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1405,(R Z4162 u56 56),Z1405,Z1405⟩,(R Z2034 u56 56),(R u116 (R u115 Z2674 115) 116)⟩,⟨⟨(R u65 Z826 65),Z3904,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2229,Z2805⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3263 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1079,Z4025,Z1079,Z1079⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨Z1309,Z4100,Z1309,Z1309⟩,Z1883,Z2467⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1422,(R u121 Z2098 121),(R u116 Z2691 116)⟩,⟨⟨Z873,Z3930,Z873,Z873⟩,Z1534,Z2251,(R u115 Z2845 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z937 115),Z3960,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1571,Z2271⟩,⟨⟨(R u1 Z373 1),Z3299,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,Z2382⟩,⟨⟨Z569,Z3515,Z569,Z569⟩,⟨(R Z1371 u123 123),Z4123,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1938 70),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1468,Z2161,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3178,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,Z1609,Z2311⟩,⟨⟨Z433,Z3316,Z433,Z433⟩,⟨Z1200,Z4068,Z1200,Z1200⟩,(R u115 Z1775 115),Z2418⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨Z1387,(R Z4143 u56 56),Z1387,Z1387⟩,(R u71 Z1993 71),(R u116 Z2583 116)⟩,⟨⟨Z784,Z3878,Z784,Z784⟩,Z1493,Z2214,Z2786⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u59 Z3216 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,Z2336⟩,⟨⟨Z471,Z3375,Z471,Z471⟩,⟨(R u121 Z1261 121),(R Z4086 u56 56),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u116 Z1835 116),Z2444⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1409,Z4166,Z1409,Z1409⟩,Z2045,(R u116 (R u115 Z2678 115) 116)⟩,⟨⟨(R u65 Z834 65),Z3910,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1519,Z2233,(R (R Z2829 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3268,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),Z2362⟩,⟨⟨Z522,Z3433,Z522,Z522⟩,⟨(R Z1318 u122 122),Z4104,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,Z2473⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1427,(R u121 Z2106 121),Z2700⟩,⟨⟨Z880,Z3934,Z880,Z880⟩,Z1538,Z2255,(R u115 Z2850 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u59 (R u57 Z3012 57) 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3970,Z951,Z951⟩,Z1576,Z2276⟩,⟨⟨(R u65 Z402 65),Z3303,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,Z2389⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,⟨Z1375,(R Z4128 u56 56),Z1375,Z1375⟩,(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨Z751,Z3860,Z751,Z751⟩,(R Z1478 u125 125),(R Z2167 u122 122),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1613,Z2320⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨Z1210,(R Z4073 u56 56),Z1210,Z1210⟩,Z1783,Z2422⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨Z1391,(R Z4149 u56 56),Z1391,Z1391⟩,(R u71 Z2000 71),(R u116 (R u115 Z2623 115) 116)⟩,⟨⟨Z790,Z3882,Z790,Z790⟩,Z1499,(R Z2221 u123 123),Z2793⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3245,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z4017,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2343⟩,⟨⟨Z477,Z3382,Z477,Z477⟩,⟨(R (R Z1292 u25 25) u58 58),Z4090,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1847,Z2458⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,Z2054,(R u116 (R u115 Z2682 115) 116)⟩,⟨⟨Z845,Z3918,Z845,Z845⟩,Z1525,Z2237,Z2836⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3276,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,Z2367⟩,⟨⟨Z527,Z3439,Z527,Z527⟩,⟨Z1322,Z4110,Z1322,Z1322⟩,(R Z1901 u69 69),Z2480⟩,⟨⟨Z709,Z3775,Z709,Z709⟩,(R (R Z1450 u25 25) u61 61),Z2117,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z892,Z3940,Z892,Z892⟩,Z1547,Z2259,(R u116 Z2891 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u59 Z3059 59),Z35,Z35⟩,⟨(R Z976 u52 52),Z3974,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1582,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3307,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z4060,Z1163,Z1163⟩,Z1742,Z2409⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨Z1379,Z4132,Z1379,Z1379⟩,(R u70 Z1951 70),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z760,Z3864,Z760,Z760⟩,Z1482,Z2197,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4000,Z1034,Z1034⟩,Z1619,(R Z2327 u125 125)⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u121 Z1246 121),Z4077,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1794,Z2429⟩,⟨⟨(R Z627 u69 69),Z3625,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,(R Z4158 u56 56),Z1395,Z1395⟩,Z2005,(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨(R u1 Z804 1),Z3898,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2225,Z2800⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z504,Z3390,Z504,Z504⟩,⟨Z1296,Z4095,Z1296,Z1296⟩,Z1869,Z2462⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2062,(R u116 Z2686 116)⟩,⟨⟨Z856,Z3922,Z856,Z856⟩,Z1530,Z2241,Z2840⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3291,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1699,Z2372⟩,⟨⟨Z553,Z3470,Z553,Z553⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,Z1905,Z2484⟩,⟨⟨(R u71 Z721 71),Z3782,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2141 u41 41) u58 58),Z2730⟩,⟨⟨Z898,Z3948,Z898,Z898⟩,Z1562,Z2263,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2943 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 Z931 115),Z3956,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1567,Z2268⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3296,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1710,Z2379⟩,⟨⟨Z559,Z3509,Z559,Z559⟩,⟨Z1362,Z4120,Z1362,Z1362⟩,(R u6 Z1924 6),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2154,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u116 Z3098 116),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u116 Z993 116),Z3982,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1587,Z2306⟩,⟨⟨Z424,Z3313,Z424,Z424⟩,⟨Z1191,Z4065,Z1191,Z1191⟩,Z1747,Z2414⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,⟨Z1384,Z4139,Z1384,Z1384⟩,(R u7 Z1976 7),Z2573⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,Z1488,Z2207,Z2783⟩⟩,⟨⟨⟨Z190,(R (R Z3209 u122 122) u125 125),Z190,Z190⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,Z1626,Z2332⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u121 Z1257 121),Z4082,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1824 u52 52),Z2434⟩,⟨⟨(R u6 Z641 6),Z3658,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1406,(R Z4163 u56 56),Z1406,Z1406⟩,(R Z2035 u56 56),(R u116 (R u115 Z2675 115) 116)⟩,⟨⟨(R u65 Z828 65),Z3906,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2230,Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3264,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),(R Z4028 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1675 65),Z2359⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨Z1312,Z4101,Z1312,Z1312⟩,Z1884,Z2468⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1423,(R u121 Z2100 121),(R u116 Z2692 116)⟩,⟨⟨Z875,(R Z3931 u56 56),Z875,Z875⟩,Z1535,Z2252,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z939 115),Z3962,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1572,Z2273⟩,⟨⟨(R u1 Z379 1),Z3300,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2383⟩,⟨⟨Z573,Z3524,Z573,Z573⟩,⟨(R Z1372 u123 123),Z4124,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1940 70),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z745,Z3830,Z745,Z745⟩,Z1471,(R Z2164 u122 122),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3179 u58 58) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1011,Z3988,Z1011,Z1011⟩,Z1610,Z2313⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨Z1202,Z4069,Z1202,Z1202⟩,Z1777,Z2419⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1388,Z4144,Z1388,Z1388⟩,(R u71 Z1994 71),Z2586⟩,⟨⟨Z786,Z3879,Z786,Z786⟩,Z1494,(R Z2217 u123 123),Z2787⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u59 Z3229 59),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2340⟩,⟨⟨Z472,Z3376,Z472,Z472⟩,⟨Z1263,Z4087,Z1263,Z1263⟩,(R u116 Z1837 116),Z2450⟩,⟨⟨(R u6 Z650 6),Z3707,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1410,Z4167,Z1410,Z1410⟩,Z2048,(R u116 (R u115 Z2679 115) 116)⟩,⟨⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,Z2234,(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3270,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),Z2363⟩,⟨⟨Z524,Z3434,Z524,Z524⟩,⟨(R Z1319 u122 122),Z4105,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,Z2476⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u121 Z2107 121),Z2703⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,Z1541,Z2256,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u59 (R u57 Z3015 57) 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,(R Z3971 u56 56),Z963,Z963⟩,Z1578,Z2285⟩,⟨⟨(R u65 Z403 65),Z3304,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,Z2390⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,⟨Z1376,Z4129,Z1376,Z1376⟩,(R u70 Z1947 70),Z2541⟩,⟨⟨Z752,Z3861,Z752,Z752⟩,(R Z1479 u125 125),(R Z2168 u122 122),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3184 u58 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,(R Z2323 u125 125)⟩,⟨⟨Z446,Z3321,Z446,Z446⟩,⟨Z1212,Z4074,Z1212,Z1212⟩,(R u115 Z1784 115),Z2424⟩,⟨⟨Z619,Z3618,Z619,Z619⟩,⟨Z1392,Z4150,Z1392,Z1392⟩,(R u71 Z2002 71),(R u116 (R u115 Z2624 115) 116)⟩,⟨⟨Z791,Z3883,Z791,Z791⟩,Z1500,(R Z2222 u123 123),Z2794⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,Z1638,Z2345⟩,⟨⟨Z498,Z3384,Z498,Z498⟩,⟨(R (R Z1293 u25 25) u58 58),Z4091,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1852,Z2459⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2059,(R u116 (R u115 Z2683 115) 116)⟩,⟨⟨Z846,Z3919,Z846,Z846⟩,Z1526,Z2238,(R u115 Z2837 115)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3277,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2368⟩,⟨⟨Z550,Z3446,Z550,Z550⟩,⟨Z1349,Z4111,Z1349,Z1349⟩,(R Z1902 u69 69),Z2481⟩,⟨⟨(R u71 Z714 71),Z3776,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u25 25) u61 61),Z2135,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z894,Z3942,Z894,Z894⟩,Z1549,Z2260,(R u116 Z2892 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3078 u52 52) u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z977 u52 52),Z3976,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1583,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u65 Z411 65),Z3308,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1168,Z4061,Z1168,Z1168⟩,Z1743,Z2410⟩,⟨⟨Z584,Z3568,Z584,Z584⟩,⟨Z1380,Z4133,Z1380,Z1380⟩,Z1952,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,Z1483,Z2200,(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z161,Z3204,Z161,Z161⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,Z1620,(R Z2328 u125 125)⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u121 Z1249 121),Z4078,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,Z2430⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1402,Z4159,Z1402,Z1402⟩,Z2011,(R u115 Z2636 115)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3900,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1511,Z2226,Z2801⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3259 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨Z1301,Z4097,Z1301,Z1301⟩,(R Z1875 u5 5),Z2463⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,Z2063,(R u116 Z2687 116)⟩,⟨⟨Z858,Z3924,Z858,Z858⟩,Z1531,Z2242,Z2841⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3292,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,Z2374⟩,⟨⟨Z554,Z3479,Z554,Z554⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨(R u71 Z723 71),Z3783,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R (R Z2142 u41 41) u58 58),Z2733⟩,⟨⟨(R Z924 u51 51),Z3949,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1563,Z2264,(R u116 Z2902 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2944 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z933 115),Z3958,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1569,Z2269⟩,⟨⟨Z368,Z3297,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,Z2380⟩,⟨⟨Z564,Z3510,Z564,Z564⟩,⟨Z1365,Z4121,Z1365,Z1365⟩,(R u6 Z1925 6),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2156,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u116 Z997 116),Z3984,(R u116 Z997 116),(R u116 Z997 116)⟩,Z1596,Z2307⟩,⟨⟨Z425,Z3314,Z425,Z425⟩,⟨Z1193,Z4066,Z1193,Z1193⟩,(R Z1772 u51 51),Z2415⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1385,Z4140,Z1385,Z1385⟩,(R u71 Z1988 71),(R u116 Z2579 116)⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,Z1490,Z2209,Z2784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3210 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,Z1627,Z2333⟩,⟨⟨Z468,Z3372,Z468,Z468⟩,⟨(R u121 Z1258 121),Z4083,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1825 u52 52),Z2435⟩,⟨⟨(R u6 Z642 6),Z3661,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1407,(R Z4164 u56 56),Z1407,Z1407⟩,Z2039,(R u116 (R u115 Z2676 115) 116)⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2231,Z2820⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3265,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4029,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),Z2360⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,⟨Z1316,Z4102,Z1316,Z1316⟩,Z1886,Z2470⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1425,(R u121 Z2102 121),(R u116 Z2693 116)⟩,⟨⟨Z876,(R Z3932 u56 56),Z876,Z876⟩,Z1536,Z2253,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u59 (R u57 Z3003 57) 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z942 115),Z3964,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1573,Z2274⟩,⟨⟨(R u65 Z396 65),Z3301,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,Z2385⟩,⟨⟨Z574,Z3531,Z574,Z574⟩,⟨(R Z1373 u123 123),Z4125,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1941 70),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z746,Z3854,Z746,Z746⟩,(R Z1476 u125 125),Z2165,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3180 u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3990,Z1013,Z1013⟩,Z1611,Z2315⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨Z1204,Z4070,Z1204,Z1204⟩,(R u115 Z1778 115),Z2420⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1389,Z4145,Z1389,Z1389⟩,(R u71 Z1997 71),(R Z2592 u122 122)⟩,⟨⟨Z787,Z3880,Z787,Z787⟩,Z1496,(R Z2219 u123 123),Z2788⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u59 Z3230 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4015,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,Z2341⟩,⟨⟨Z473,Z3378,Z473,Z473⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u116 Z1839 116),Z2455⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,Z2049,(R u116 (R u115 Z2680 115) 116)⟩,⟨⟨(R u65 Z837 65),Z3914,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1522,Z2235,Z2834⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3271,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4033,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1684 65),Z2365⟩,⟨⟨Z525,Z3436,Z525,Z525⟩,⟨(R Z1320 u122 122),Z4108,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,Z2477⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R u121 Z2109 121),Z2704⟩,⟨⟨Z886,Z3937,Z886,Z886⟩,Z1543,Z2257,(R u116 Z2886 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),(R Z3972 u56 56),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1579,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3305,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,Z2392⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1377,Z4130,Z1377,Z1377⟩,(R u70 Z1949 70),Z2560⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,(R Z1480 u125 125),(R Z2169 u122 122),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3198,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1617,(R Z2325 u125 125)⟩,⟨⟨Z450,Z3322,Z450,Z450⟩,⟨Z1213,Z4075,Z1213,Z1213⟩,(R u115 Z1786 115),Z2425⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,⟨Z1393,Z4151,Z1393,Z1393⟩,(R u71 Z2003 71),(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨Z792,Z3885,Z792,Z792⟩,Z1508,Z2223,Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3247,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4019,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2346⟩,⟨⟨Z500,Z3385,Z500,Z500⟩,⟨(R (R Z1294 u25 25) u58 58),Z4092,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1860,Z2460⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2060,(R u116 Z2684 116)⟩,⟨⟨Z849,Z3920,Z849,Z849⟩,Z1528,Z2239,(R u115 Z2838 115)⟩⟩,⟨⟨⟨Z315,Z3280,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,Z2369⟩,⟨⟨Z551,Z3467,Z551,Z551⟩,⟨Z1350,Z4112,Z1350,Z1350⟩,(R Z1903 u69 69),Z2482⟩,⟨⟨(R u71 Z717 71),Z3778,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R (R Z2138 u41 41) u58 58),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z895,Z3944,Z895,Z895⟩,Z1550,Z2261,(R u116 Z2896 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u116 Z3095 116),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u116 Z987 116),Z3977,(R u116 Z987 116),(R u116 Z987 116)⟩,Z1584,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u65 Z412 65),Z3309,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1174,Z4062,Z1174,Z1174⟩,Z1744,Z2411⟩,⟨⟨Z586,Z3569,Z586,Z586⟩,⟨Z1381,(R Z4136 u56 56),Z1381,Z1381⟩,Z1958,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z771,Z3868,Z771,Z771⟩,Z1484,Z2201,Z2780⟩⟩,⟨⟨⟨Z187,(R (R Z3205 u122 122) u125 125),Z187,Z187⟩,⟨Z1037,Z4006,Z1037,Z1037⟩,Z1622,Z2329⟩,⟨⟨Z457,Z3335,Z457,Z457⟩,⟨(R u121 Z1251 121),Z4079,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1810,Z2431⟩,⟨⟨(R Z630 u69 69),Z3653,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1403,Z4160,Z1403,Z1403⟩,Z2016,(R u115 Z2639 115)⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2227,Z2802⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3260 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1661 u41 41) u49 49),Z2356⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨Z1306,(R Z4098 u56 56),Z1306,Z1306⟩,Z1880,Z2464⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R u121 Z2093 121),(R u116 Z2688 116)⟩,⟨⟨Z860,Z3925,Z860,Z860⟩,Z1532,Z2243,(R u115 Z2843 115)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3293,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4044 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1704,Z2376⟩,⟨⟨Z555,Z3485,Z555,Z555⟩,⟨Z1356,Z4116,Z1356,Z1356⟩,(R u6 Z1918 6),Z2486⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2143 u58 58),Z2736⟩,⟨⟨Z926,Z3950,Z926,Z926⟩,Z1564,Z2265,(R u116 Z2903 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3959,Z935,Z935⟩,Z1570,Z2270⟩,⟨⟨(R u1 Z370 1),Z3298,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,Z2381⟩,⟨⟨Z566,Z3512,Z566,Z566⟩,⟨(R Z1370 u123 123),Z4122,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1935 70),(R u121 Z2523 121)⟩,⟨⟨Z735,Z3818,Z735,Z735⟩,Z1466,Z2158,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z3985,Z998,Z998⟩,Z1607,Z2309⟩,⟨⟨Z431,Z3315,Z431,Z431⟩,⟨Z1198,Z4067,Z1198,Z1198⟩,Z1774,Z2416⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨Z1386,Z4142,Z1386,Z1386⟩,(R u71 Z1991 71),(R u116 Z2580 116)⟩,⟨⟨Z781,Z3877,Z781,Z781⟩,Z1492,Z2211,Z2785⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3211,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4012,Z1048,Z1048⟩,Z1629,Z2335⟩,⟨⟨Z469,Z3373,Z469,Z469⟩,⟨(R u121 Z1260 121),Z4085,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u116 Z1828 116),Z2443⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1408,Z4165,Z1408,Z1408⟩,Z2042,(R u116 (R u115 Z2677 115) 116)⟩,⟨⟨(R u65 Z832 65),Z3909,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,Z2232,Z2821⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3267,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z521,Z3427,Z521,Z521⟩,⟨(R Z1317 u122 122),Z4103,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,Z2471⟩,⟨⟨(R u7 Z688 7),Z3758,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,(R u121 Z2104 121),(R u116 Z2699 116)⟩,⟨⟨Z878,Z3933,Z878,Z878⟩,Z1537,Z2254,(R u115 Z2849 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u59 (R u57 Z3011 57) 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3966,Z945,Z945⟩,Z1575,Z2275⟩,⟨⟨(R u65 Z399 65),Z3302,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,Z2388⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,⟨(R Z1374 u123 123),Z4127,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨Z749,Z3859,Z749,Z749⟩,(R Z1477 u125 125),(R Z2166 u122 122),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3992,Z1019,Z1019⟩,Z1612,Z2317⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨Z1207,Z4072,Z1207,Z1207⟩,(R u115 Z1780 115),Z2421⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨Z1390,Z4146,Z1390,Z1390⟩,(R u71 Z1999 71),(R u116 (R u115 Z2621 115) 116)⟩,⟨⟨Z789,Z3881,Z789,Z789⟩,Z1497,(R Z2220 u123 123),Z2790⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3235 u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1055 u69 69),Z4016,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2342⟩,⟨⟨Z474,Z3380,Z474,Z474⟩,⟨(R (R Z1291 u25 25) u58 58),Z4089,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u116 Z1841 116),Z2456⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,Z2051,(R u116 (R u115 Z2681 115) 116)⟩,⟨⟨Z840,Z3916,Z840,Z840⟩,Z1523,Z2236,Z2835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3274,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),Z2366⟩,⟨⟨Z526,Z3437,Z526,Z526⟩,⟨(R Z1321 u122 122),(R Z4109 u56 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),Z2478⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1436,Z2112,Z2710⟩,⟨⟨Z889,Z3938,Z889,Z889⟩,Z1544,Z2258,(R u116 Z2890 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u59 Z3058 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z975 u52 52),Z3973,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1581,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u65 Z408 65),Z3306,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,(R Z4059 u56 56),Z1158,Z1158⟩,Z1741,Z2394⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨Z1378,Z4131,Z1378,Z1378⟩,(R u70 Z1950 70),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,Z1481,Z2170,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1618,(R Z2326 u125 125)⟩,⟨⟨Z451,Z3328,Z451,Z451⟩,⟨Z1214,Z4076,Z1214,Z1214⟩,(R u115 Z1789 115),Z2427⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨Z1394,Z4152,Z1394,Z1394⟩,(R u71 Z2004 71),(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨(R u1 Z795 1),Z3886,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2224,Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3257,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2348⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,⟨(R Z1295 u58 58),Z4094,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,Z2461⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2061,(R u116 Z2685 116)⟩,⟨⟨Z854,Z3921,Z854,Z854⟩,Z1529,Z2240,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3283,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,Z1696,Z2371⟩,⟨⟨Z552,Z3469,Z552,Z552⟩,⟨Z1351,Z4113,Z1351,Z1351⟩,(R Z1904 u69 69),Z2483⟩,⟨⟨(R u71 Z720 71),Z3780,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2140 u41 41) u58 58),Z2729⟩,⟨⟨Z897,Z3946,Z897,Z897⟩,Z1561,Z2262,(R u116 Z2898 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u116 Z3096 116),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u116 Z990 116),Z3978,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1585,Z2303⟩,⟨⟨Z417,Z3310,Z417,Z417⟩,⟨(R Z1186 u56 56),Z4063,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1745,Z2412⟩,⟨⟨Z590,Z3570,Z590,Z590⟩,⟨Z1382,Z4137,Z1382,Z1382⟩,(R u7 Z1962 7),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z772,Z3873,Z772,Z772⟩,Z1485,Z2203,Z2781⟩⟩,⟨⟨⟨Z188,(R (R Z3206 u122 122) u125 125),Z188,Z188⟩,⟨Z1039,(R Z4007 u56 56),Z1039,Z1039⟩,Z1623,Z2330⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨(R u121 Z1252 121),Z4080,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1812,Z2432⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,⟨Z1404,Z4161,Z1404,Z1404⟩,Z2022,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2228,Z2804⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3262 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4024,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨Z1307,Z4099,Z1307,Z1307⟩,Z1881,Z2466⟩,⟨⟨(R u70 Z676 70),Z3741,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R u121 Z2096 121),(R u116 Z2690 116)⟩,⟨⟨Z863,Z3926,Z863,Z863⟩,Z1533,Z2250,(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3294,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1705,Z2377⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,⟨Z1359,Z4118,Z1359,Z1359⟩,(R u6 Z1920 6),Z2487⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2145,Z2738⟩,⟨⟨(R u115 Z928 115),Z3952,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1565,Z2266,Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
