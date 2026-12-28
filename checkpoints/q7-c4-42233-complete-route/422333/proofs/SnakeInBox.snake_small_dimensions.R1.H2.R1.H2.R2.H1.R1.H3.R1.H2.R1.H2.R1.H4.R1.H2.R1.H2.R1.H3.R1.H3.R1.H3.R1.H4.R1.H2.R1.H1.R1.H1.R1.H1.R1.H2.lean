import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1977156 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 105016045559987) (lf 139103322218701) (lf 140754603065566)) (node (lf 117110136348821) (lf 125908377247941) (lf 130307497681093) (lf 3490145)) (node (lf 14966841503) (lf 1053955576194228418) (lf 130307900334251) (lf 12483354682)) (node (lf 15906250925) (lf 48934106603593) (lf 9372026984762366017710) (lf 117659824472116))) (node (node (node (lf 1105927) (lf 125358956118106) (lf 1105927) (lf 1105927)) (lf 35738222026805) (lf 123710025195679) (lf 1157563659344281824)) (node (lf 963853893275631750) (lf 118211393167559) (lf 131407277777123) (lf 3482023)) (node (lf 15235063971) (lf 14027448519) (lf 68727060930661) (lf 17046757502)) (node (lf 1450033) (lf 119311441764505) (lf 141303419314353) (lf 15033172022))) (node (node (node (lf 9961593105864873607174) (lf 131956697071716) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356244535) (lf 9371954918370892693662) (lf 3244315)) (node (lf 120407194837147) (lf 99135754527527676485861384) (lf 62129454243881) (lf 1089553)) (node (lf 56628540137507) (lf 132505178579145) (lf 139104127590573) (lf 116558433779736)) (node (lf 99517816152213) (lf 1558297154291458122) (lf 1024053) (lf 128655343566906))) (node (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 15235326147) (lf 9445746396616225063072) (lf 3490121)) (node (lf 12684894365) (lf 1663051) (lf 136905372803301) (lf 15301910628)) (node (lf 129205167038635) (lf 990910679573102740) (lf 140203907735787) (lf 14227767336)) (node (lf 3691323417) (lf 53332555767885) (lf 140754468831452) (lf 17046683712)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 103916399648923) (lf 8265136760400524181660) (lf 141304359002361)) (node (lf 7822230220957683957892) (lf 8412670172895966150788) (lf 130307497435301) (lf 3408231)) (node (lf 53330676293663) (lf 14832738507) (lf 131407411765419) (lf 14362402902)) (node (lf 8707709976289488486564) (lf 66526963769431) (lf 1974385) (lf 126455917625396))) (node (node (node (lf 1237127) (lf 136354072559706) (lf 1237127) (lf 1237127)) (lf 103916399665309) (lf 140202833862863) (lf 3227907)) (node (lf 720660063086346376) (lf 127007486173379) (lf 1071984270166999238) (lf 3187075)) (node (lf 15235113123) (lf 14966972619) (lf 132507057873069) (lf 1187894)) (node (lf 97318457409680) (lf 123709622493385) (lf 8892402629997261095088) (lf 16107044918))) (node (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 140200551866543) (lf 12986944728738600517664) (lf 3391803)) (node (lf 102815008776339) (lf 128107132035271) (lf 62129454227529) (lf 1089576)) (node (lf 126455045701766) (lf 8855446076609906933904) (lf 9298240007368015970476) (lf 125354526933016)) (node (lf 99517749035156) (lf 121510733373595) (lf 2039929) (lf 139650460008506))) (node (node (lf 12013756563) (lf 1017924579749298371) (lf 15369789603) (lf 3408215)) (node (lf 14832607389) (lf 12175256455500821782594) (lf 9150666052579048063176) (lf 16107217008)) (node (lf 129205167022243) (lf 1540279456911376406) (lf 132507192058063) (lf 15301640232)) (node (lf 4362510361) (lf 123709890978005) (lf 139104060407996) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 125358687682646) (lf 1597587) (lf 1597587)) (lf 105015911211163) (lf 53332690034775) (lf 141304358969569)) (node (lf 47832446984211) (lf 47834057990211) (lf 1062975421309026468) (lf 3359083)) (node (lf 123705863954585) (lf 15906513101) (lf 1071986469458493610) (lf 15435874311)) (node (lf 16040468655) (lf 53332287332425) (lf 13577312604388730732592) (lf 138550545711156))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 139100905971885) (lf 140202699612367) (lf 3178765)) (node (lf 972865490711117960) (lf 8486430125394151096454) (lf 1071983720075411622) (lf 3383707)) (node (lf 125905692565667) (lf 16040845519) (lf 139104127639757) (lf 16643981329)) (node (lf 12148170915) (lf 119311307448473) (lf 1859763) (lf 12482773050))) (node (node (node (lf 270353) (lf 139653412798566) (lf 270353) (lf 270353)) (lf 139650796044446) (lf 141302345490653) (lf 3547567)) (node (lf 837756402579759250) (lf 128107668906181) (lf 66528037642281) (lf 12483338298)) (node (lf 58827831877675) (lf 121510599237829) (lf 69826572574827) (lf 136349643374616)) (node (lf 1396149973036613654) (lf 999920078253801626) (lf 17181909208) (lf 14630469696))) (node (node (lf 99516071190675) (lf 117111478853827) (lf 15772442819) (lf 3359067)) (node (lf 10805829783) (lf 120410282221763) (lf 1117024664621465800) (lf 17046683653)) (node (lf 1053944579064422562) (lf 122609976533143) (lf 140203773485287) (lf 16643981352)) (node (lf 4362412057) (lf 121510733455565) (lf 210015244501054) (lf 131954818023496)))) (node (node (node (node (lf 1122437) (lf 136353804124246) (lf 1122437) (lf 1122437)) (lf 855787295844155546) (lf 69825364451415) (lf 141303956250849)) (node (lf 118207768879251) (lf 98531217821735768159698950) (lf 1612349146718330918) (lf 3375473)) (node (lf 1008894837687255184) (lf 8707854109071898132676) (lf 62129722712165) (lf 16643981319)) (node (lf 12819226791) (lf 53332287234073) (lf 132507192074417) (lf 13422362678))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 1135011022429913244) (lf 9371954918371161194702) (lf 3211535)) (node (lf 50029725442067) (lf 57729796874311) (lf 57731273498697) (lf 3506559)) (node (lf 1026915284114751620) (lf 62128917192781) (lf 132507057823917) (lf 10200989720)) (node (lf 837768498751226002) (lf 136903761928345) (lf 991317) (lf 119859250413626))) (node (node (node (lf 1450129) (lf 139653681234026) (lf 1450129) (lf 1450129)) (lf 35738356162593) (lf 141302345441489) (lf 3375433)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 128108608659657) (lf 14228168788)) (node (lf 102816082665643) (lf 120960776315076) (lf 62129856897103) (lf 442408)) (node (lf 8120623157) (lf 53332555817045) (lf 141304224653533) (lf 15704342592))) (node (node (lf 117110136283283) (lf 125908377182403) (lf 13134568226422339960868) (lf 3375457)) (node (lf 12819095707) (lf 129206509461699) (lf 1630363545496281130) (lf 10201653272)) (node (lf 12684992683) (lf 999917878962077846) (lf 140203773485231) (lf 102266661453876)) (node (lf 1531963) (lf 139103053766813) (lf 141304358887647) (lf 117661971955796))))) (node (node (node (node (node (lf 1204357) (lf 128657088397396) (lf 1204357) (lf 1204357)) (lf 105016045559979) (lf 139103322218653) (lf 140754603065534)) (node (lf 6641530511650192507012) (lf 7822338331541218279556) (lf 130307766132933) (lf 3514795)) (node (lf 8191210140627843104918) (lf 5436448843) (lf 130307900137643) (lf 1105984)) (node (lf 12684992677) (lf 66526426882133) (lf 8855513644349823500462) (lf 119858847760436))) (node (node (node (lf 188423) (lf 126458467762266) (lf 188423) (lf 188423)) (lf 35738222026797) (lf 123710025162959) (lf 3162371)) (node (lf 963857191877664902) (lf 127007486189767) (lf 128108608643271) (lf 3506545)) (node (lf 11476983971) (lf 14966989007) (lf 132507057873125) (lf 10201735192)) (node (lf 62125695672361) (lf 136904298930391) (lf 132506789224625) (lf 15301640246))) (node (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (lf 69823350956091) (lf 9371950412022486253726) (lf 3326251)) (node (lf 102814874558611) (lf 119310502125765) (lf 66527500755017) (lf 1187973)) (node (lf 56628540203047) (lf 8265082710607389065360) (lf 9298240007368016167116) (lf 117657945423896)) (node (lf 103915996881045) (lf 1558297154291458074) (lf 827477) (lf 131953878499386))) (node (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 13624729795) (lf 15504023779) (lf 3342667)) (node (lf 14832378013) (lf 58829979623499) (lf 132506789388489) (lf 15435874309)) (node (lf 102816082649251) (lf 1761367) (lf 132507192090831) (lf 14362001448)) (node (lf 8120623145) (lf 68725987057749) (lf 140754468831420) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 103916399583387) (lf 9298167940976811278492) (lf 141304359002353)) (node (lf 7822230220957885309060) (lf 8412670172896167501956) (lf 1062977070778040516) (lf 3424615)) (node (lf 53328528777241) (lf 15906480331) (lf 129207851638955) (lf 14630838362)) (node (lf 3154468903) (lf 53332287348761) (lf 13577312605488510992464) (lf 128654940913716))) (node (node (node (lf 1368199) (lf 138553095848026) (lf 1368199) (lf 1368199)) (lf 139100906021045) (lf 122610245099727) (lf 3350935)) (node (lf 7969714099905612644488) (lf 127008023044291) (lf 1071984270166999206) (lf 3219847)) (node (lf 8338730055520019054755) (lf 16040714443) (lf 139104127639781) (lf 1187904)) (node (lf 131953275027600) (lf 136904298930389) (lf 9445818464107209818288) (lf 16643981366))) (node (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (lf 140200551866527) (lf 12986944728738332016672) (lf 3440955)) (node (lf 120407194820755) (lf 128107668906183) (lf 62129454227497) (lf 12080685108)) (node (lf 126455515504774) (lf 8855446076609772716176) (lf 9298240007367613317292) (lf 126454038577176)) (node (lf 846776247694688404) (lf 122610245001371) (lf 141303956185305) (lf 13422362688))) (node (node (lf 801725406134829203) (lf 1613893) (lf 15772475619) (lf 3424599)) (node (lf 8117414157133615939732) (lf 113813212455107) (lf 1117024664621465828) (lf 16643981317)) (node (lf 837765199746654370) (lf 12617996333166656798742) (lf 132507192058031) (lf 15435874344)) (node (lf 8120705077) (lf 123709890977997) (lf 2089087) (lf 125357748158536)))) (node (node (node (node (lf 1597603) (lf 126458199326806) (lf 1597603) (lf 1597603)) (lf 102816351084699) (lf 69825498701915) (lf 141304224751857)) (node (lf 47832447049751) (lf 56630687883331) (lf 1062977070777794724) (lf 3391851)) (node (lf 725166411895472272) (lf 14832738501) (lf 1062978719843958954) (lf 15436144742)) (node (lf 11745452199) (lf 66526963769429) (lf 132507192107241) (lf 139650057355316))) (node (node (node (lf 684626317392527492) (lf 128657893703776) (lf 684626317392527492) (lf 684626317392527492)) (lf 139100905971869) (lf 140202699612319) (lf 3195149)) (node (lf 1269787) (lf 8486466154191170060422) (lf 1908841) (lf 3408255)) (node (lf 125906229436579) (lf 8781650092566125297862) (lf 139104127639725) (lf 17046683665)) (node (lf 12148170899) (lf 136903762026649) (lf 1851570) (lf 109963645616186))) (node (node (node (lf 663569) (lf 131957099724906) (lf 663569) (lf 663569)) (lf 1144019321196232862) (lf 141302345490649) (lf 3211591)) (node (lf 981871590655615122) (lf 128106595131529) (lf 62129453998121) (lf 524293)) (node (lf 58827831894059) (lf 121510599237781) (lf 62129856929871) (lf 138548666662936)) (node (lf 4362526773) (lf 120960977551514) (lf 16712007896) (lf 15033172032))) (node (node (lf 117108257235091) (lf 125907571876035) (lf 15772442787) (lf 3391835)) (node (lf 12819112095) (lf 129206375243971) (lf 1117024664621449416) (lf 17046741118)) (node (lf 1417261) (lf 122060287959238) (lf 131407411994831) (lf 16912449576)) (node (lf 8120705065) (lf 139103053766869) (lf 1720444884026638398) (lf 136352864600136)))) (node (node (node (node (lf 1220741) (lf 138552827412566) (lf 1220741) (lf 1220741)) (lf 846779546229620890) (lf 123710025195735) (lf 1157564759124410592)) (node (lf 118208171548823) (lf 113812943986883) (lf 1612345848116068390) (lf 3408241)) (node (lf 2886000675) (lf 5436465223) (lf 68727060930667) (lf 16644104312)) (node (lf 16040452263) (lf 123709622509781) (lf 141303419347177) (lf 14227767350))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 1135011022429847708) (lf 8265145767599913156766) (lf 3326223)) (node (lf 50031738724379) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3539327)) (node (lf 1026919682161262724) (lf 62128917192777) (lf 139104396091597) (lf 102264782405656)) (node (lf 1482805) (lf 9150593986187843240136) (lf 991285) (lf 123157785346106))) (node (node (node (lf 1712273) (lf 136355548954736) (lf 1712273) (lf 1712273)) (lf 5033746499) (lf 9445746397716005191888) (lf 3408201)) (node (lf 12684861595) (lf 8560262138234951729288) (lf 136905372803303) (lf 14362386518)) (node (lf 129204361732267) (lf 120960776315028) (lf 62129856897071) (lf 12482723880)) (node (lf 4362526761) (lf 53332555817037) (lf 141304224653501) (lf 16107044928))) (node (node (lf 99516339658901) (lf 117111747322053) (lf 130307766132963) (lf 3408225)) (node (lf 14966579355) (lf 129207314800843) (lf 1630363545428901930) (lf 1105960)) (node (lf 15906218155) (lf 122060220711062) (lf 140203773452495) (lf 12080119860)) (node (lf 1414164371881812010) (lf 123709890928845) (lf 141304358887615) (lf 119860995244116))))) (node (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 105016045559963) (lf 139103053717709) (lf 140754602934462)) (node (lf 7822122132367603810436) (lf 8412634141899923931268) (lf 130307766132901) (lf 3424613)) (node (lf 1318945) (lf 14027432139) (lf 131407411962059) (lf 13422878792)) (node (lf 15906218149) (lf 48934106603545) (lf 9372026984762365821102) (lf 123157382692916))) (node (node (node (lf 581639) (lf 128657491050586) (lf 581639) (lf 581639)) (lf 35738222026781) (lf 140202833862871) (lf 3195139)) (node (lf 963857191810515078) (lf 127008023060679) (lf 131407277777095) (lf 3252619)) (node (lf 12013854883) (lf 16040730831) (lf 139104396091627) (lf 1187880)) (node (lf 62126769446957) (lf 136903762043081) (lf 9445818464107210014928) (lf 15435874358))) (node (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 69823350956087) (lf 1843297) (lf 3424567)) (node (lf 120407060603027) (lf 128106595147973) (lf 57731273269289) (lf 10201636888)) (node (lf 127005338427555) (lf 8855378520966094717072) (lf 9298240007368016167084) (lf 119856968712216)) (node (lf 103366241173668) (lf 122610379350219) (lf 827445) (lf 136351925076026))) (node (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 15235342531) (lf 15772459235) (lf 3424597)) (node (lf 12684861589) (lf 58829979639883) (lf 136904835899593) (lf 15436128358)) (node (lf 129204361715875) (lf 1540282755513507910) (lf 132507192090799) (lf 14630469672)) (node (lf 8120623129) (lf 53332555767837) (lf 140754468700348) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 119861129461846) (lf 1597575) (lf 1597575)) (lf 105015911276715) (lf 9298167940976408625308) (lf 141304359002337)) (node (lf 1237015) (lf 1630279) (lf 1062977070778040484) (lf 3457383)) (node (lf 53330676293661) (lf 14027432133) (lf 1071986469458690250) (lf 15033491552)) (node (lf 11879702695) (lf 66526426882121) (lf 13577312605488510992432) (lf 131953475846196))) (node (node (node (lf 1630343) (lf 139652607492186) (lf 1630343) (lf 1630343)) (lf 139100906021037) (lf 140202699612375) (lf 3449251)) (node (lf 972861642219094152) (lf 127008023109831) (lf 1044962122311188646) (lf 3416479)) (node (lf 1351717) (lf 14966972615) (lf 130307900350669) (lf 15033573472)) (node (lf 131953275011216) (lf 123709622493337) (lf 9445818464106941382832) (lf 16912449590))) (node (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (lf 105015844126878) (lf 12986944727638820388896) (lf 3522875)) (node (lf 120409073901723) (lf 119311039013061) (lf 57731139051561) (lf 442373)) (node (lf 7046766631) (lf 1744981) (lf 1957999) (lf 128653061865496)) (node (lf 103366241058964) (lf 122060556427466) (lf 140754200363224) (lf 14227767360))) (node (node (lf 1220629) (lf 46734143692867) (lf 15504007363) (lf 3473751)) (node (lf 2080595991) (lf 120410416455883) (lf 1080992019110461640) (lf 16644087928)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 140203907735759) (lf 15704342568)) (node (lf 3557105689) (lf 139103322218715) (lf 210015244632158) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 128657222615126) (lf 873787397950718084) (lf 873787397950718084)) (lf 855787295844221098) (lf 69825498701911) (lf 141304224751841)) (node (lf 84023517546408279781031942) (lf 56630687948871) (lf 1892455) (lf 3441003)) (node (lf 1008894837821505680) (lf 15906480325) (lf 1071985919098699946) (lf 15704580202)) (node (lf 12819226795) (lf 53332287332377) (lf 141303419363565) (lf 12482723894))) (node (node (node (lf 900799099506311300) (lf 131956428636256) (lf 900799099506311300) (lf 900799099506311300)) (lf 851282596235411612) (lf 140202699579599) (lf 3244301)) (node (lf 32437673631771) (lf 8486466157489772093574) (lf 62129454243941) (lf 3441023)) (node (lf 125906229502117) (lf 62128917192783) (lf 139104396091621) (lf 10200875032)) (node (lf 12550824099) (lf 136904298930377) (lf 1024121) (lf 116560715481146))) (node (node (node (lf 1187977) (lf 136355146301546) (lf 1187977) (lf 1187977)) (lf 139650795946142) (lf 141302345490593) (lf 3227975)) (node (lf 6241394717) (lf 8560262142083443769540) (lf 132506789404901) (lf 1089600)) (node (lf 58827831861283) (lf 119311307415701) (lf 62129856929839) (lf 139648178307096)) (node (lf 3691421737) (lf 122060489179290) (lf 140754200363224) (lf 15301640256))) (node (node (lf 99516339626131) (lf 117111747289283) (lf 8634112179769926238370) (lf 3440987)) (node (lf 14966595743) (lf 129207314784459) (lf 61030211084363) (lf 1105937)) (node (lf 11879686315) (lf 122060287959190) (lf 131407411994799) (lf 17046683688)) (node (lf 8120705049) (lf 121510733455517) (lf 1720444884026638398) (lf 138551887888456)))) (node (node (node (node (lf 1351813) (lf 139652339056726) (lf 1351813) (lf 1351813)) (lf 855786745484361882) (lf 123710025195727) (lf 1157564759124345056)) (node (lf 118208171532435) (lf 118210990497987) (lf 13208364209916567142438) (lf 3441009)) (node (lf 11208532131) (lf 5302214727) (lf 62129722712109) (lf 16912539772)) (node (lf 16040583343) (lf 119311441764553) (lf 132507057856721) (lf 14362001462))) (node (node (node (lf 1679533) (lf 126459138850916) (lf 1679533) (lf 1679533)) (lf 1135011022027194524) (lf 9371954918371161194654) (lf 3326231)) (node (lf 50031738707987) (lf 99135754527523827993837576) (lf 66528037642343) (lf 1105925)) (node (lf 1026919682631049348) (lf 132506252353743) (lf 139104396091565) (lf 10201071640)) (node (lf 103915996995749) (lf 8265118743802991411352) (lf 1024101) (lf 125356808634426))) (node (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 13356277955) (lf 8302034753247350751392) (lf 3424585)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 132506789404873) (lf 14630821978)) (node (lf 102815948431523) (lf 118761551593620) (lf 69826438324327) (lf 524328)) (node (lf 4362526745) (lf 68725987057755) (lf 141304224522429) (lf 16643981376))) (node (node (lf 117108525703317) (lf 125907840344261) (lf 128108474425541) (lf 3440993)) (node (lf 12819095703) (lf 129207314768067) (lf 131407546245347) (lf 12080701492)) (node (lf 11879686309) (lf 1777753) (lf 140203773452463) (lf 109963242962996)) (node (lf 1414164371881811994) (lf 139103322218709) (lf 141304358756543) (lf 123159530176596))))) (node (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 103916399648939) (lf 139103053717661) (lf 140203706269886)) (node (lf 7822230218758660702340) (lf 8412670170696942895236) (lf 128108474179749) (lf 3359079)) (node (lf 53328528793625) (lf 13758980293) (lf 131407411962027) (lf 14228185172)) (node (lf 15906349229) (lf 53332287348809) (lf 9372026984762097385646) (lf 125356405981236))) (node (node (node (lf 1122439) (lf 131956025983066) (lf 1122439) (lf 1122439)) (lf 103916399665325) (lf 123710025162911) (lf 3219847)) (node (lf 84628054144109948558278664) (lf 118211393151171) (lf 128108608413863) (lf 3449251)) (node (lf 15235080355) (lf 13893198023) (lf 132507057873101) (lf 12080783412)) (node (lf 62126769446953) (lf 136903762043033) (lf 9445818464107210014896) (lf 15704342582))) (node (node (node (lf 1695879) (lf 139653278580836) (lf 1695879) (lf 1695879)) (lf 69823216705591) (lf 12986944728738600517712) (lf 3506487)) (node (lf 120409073885339) (lf 119311039013063) (lf 66528037642341) (lf 327685)) (node (lf 95668720124038) (lf 8855446076609906966672) (lf 8855504637150434525356) (lf 123155503644696)) (node (lf 103366241173652) (lf 122610379350171) (lf 696373) (lf 138550948364346))) (node (node (lf 12013723795) (lf 15235375299) (lf 15369789635) (lf 3359063)) (node (lf 14832345237) (lf 58829979607107) (lf 136905372803273) (lf 15704563818)) (node (lf 129205167055019) (lf 1540282755513507862) (lf 140203907735783) (lf 15033172008)) (node (lf 4362510377) (lf 68725987057741) (lf 1153060608667254972) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 105015911276699) (lf 1826911) (lf 141304358969585)) (node (lf 47832447000599) (lf 56630687899719) (lf 1044961022799544484) (lf 3506535)) (node (lf 53330676293657) (lf 14832771277) (lf 1071986469458690218) (lf 15301927012)) (node (lf 12819243183) (lf 48934106505241) (lf 13577312605488242360368) (lf 136351522422836))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 139100906021021) (lf 122610245099679) (lf 3514795)) (node (lf 972865490711134344) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3359103)) (node (lf 99517413499043) (lf 16040714439) (lf 130307900350637) (lf 15435874321)) (node (lf 12550840499) (lf 136903762026697) (lf 9445818463007429755056) (lf 17046683702))) (node (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 139650796044462) (lf 123710025212113) (lf 3350935)) (node (lf 120409073868947) (lf 128107132035269) (lf 66528037642313) (lf 1089590)) (node (lf 1400875) (lf 12544200349672429617172) (lf 62129856929895) (lf 131951596797976)) (node (lf 3691307031) (lf 122060556427418) (lf 17181909224) (lf 14362001472))) (node (node (lf 46731190542357) (lf 55531042054213) (lf 15504007331) (lf 3490135)) (node (lf 10805829787) (lf 129206509478091) (lf 1117020816129425608) (lf 16912523388)) (node (lf 1053944578930204834) (lf 122610110881943) (lf 140203907735727) (lf 16107044904)) (node (lf 8120606761) (lf 123709890977949) (lf 210015244632126) (lf 128656283091016)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 855787295844221082) (lf 53332690001951) (lf 141304224686305)) (node (lf 87421443301523) (lf 98531217785703672605851654) (lf 1612349146718330950) (lf 3457387)) (node (lf 1008894837821472912) (lf 15906611405) (lf 1941613) (lf 16107233392)) (node (lf 16040452267) (lf 48933972287513) (lf 141303419363561) (lf 524342))) (node (node (node (lf 9887797121271134814212) (lf 136354475212896) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1135011022429913260) (lf 140202699579551) (lf 3326221)) (node (lf 50029859676187) (lf 8486466157489704943750) (lf 66527500755045) (lf 3473791)) (node (lf 810742502000967812) (lf 53331750395977) (lf 132507057823949) (lf 98966247473176)) (node (lf 12550824083) (lf 136904298930329) (lf 991333) (lf 117660227125306))) (node (node (node (lf 1319057) (lf 138554169589866) (lf 1319057) (lf 1319057)) (lf 1144019321196232862) (lf 141302345474209) (lf 3342663)) (node (lf 10805813403) (lf 7969930299079227113608) (lf 136904835916005) (lf 13422862408)) (node (lf 10994520702001000833058) (lf 121510330671253) (lf 69826572574823) (lf 12080021544)) (node (lf 3691421721) (lf 1810525) (lf 2072701) (lf 15435874368))) (node (node (lf 117108525670547) (lf 125907840311491) (lf 1876069) (lf 3490139)) (node (lf 10671579287) (lf 120410416439491) (lf 1630363545496281162) (lf 1187975)) (node (lf 11611234469) (lf 118761685827734) (lf 140203773485263) (lf 12080037940)) (node (lf 8120508441) (lf 139103053766861) (lf 1720444884026638398) (lf 139651399532616)))) (node (node (node (node (lf 1613957) (lf 123159932829786) (lf 1613957) (lf 1613957)) (lf 1548349) (lf 140202833862875) (lf 1157564758855909600)) (node (lf 711652314142883974) (lf 127007083520195) (lf 1612349146650951718) (lf 3457393)) (node (lf 11476967587) (lf 14027448523) (lf 68726792478821) (lf 17046683655)) (node (lf 8781505959783715651750) (lf 136903762043093) (lf 141303419314385) (lf 14630469686))) (node (node (node (lf 918828892453732484) (lf 128658162139236) (lf 918828892453732484) (lf 918828892453732484)) (lf 1564735) (lf 9371954918371161129118) (lf 3424537)) (node (lf 10404224882845128286226) (lf 99135754527527676485877768) (lf 62129454243913) (lf 1089543)) (node (lf 56628540153895) (lf 123709085556937) (lf 139104127590605) (lf 109961363914776)) (node (lf 103915996995733) (lf 1794139) (lf 1024085) (lf 126456320278586))) (node (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 9445746397716005126304) (lf 3457353)) (node (lf 10805813397) (lf 8560262142083443753096) (lf 136904835915977) (lf 15033475168)) (node (lf 129204227498147) (lf 120960574849172) (lf 132507192090855) (lf 13422362664)) (node (lf 8120705079) (lf 68725718605909) (lf 139104127525053) (lf 16912449600))) (node (node (lf 117110136316053) (lf 125908377215173) (lf 128108474425509) (lf 3473761)) (node (lf 14966579351) (lf 981897982156300482) (lf 131407546245291) (lf 1105974)) (node (lf 12685025453) (lf 53332287348821) (lf 9372026984762366017742) (lf 116560312827956)) (node (lf 1414164371814563866) (lf 123709890928797) (lf 140203773386943) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p1977156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c943468891009d24463e6874103e21d82448c60f086e180407e88a70e4a1a344488911118625fc1ba837b074e23c415882650b66269449481bd136626ec4dfc7d5137b1d240f887689377269c4dc85c303e21f324dcc739136f076c39e49b58b8620024d3c5c30ec106ee30785c503761c3c4cec4e10b9d06ee34687250c1e22fc3468725112206ea488c68d0e4a183c2b3898511ba136c301843706da12bc332c02b0cc91a3621a868c837724441cf81bb125214d44d749118c1e06ec49485350e4a26bc48e801b003e0d72461c3a511ad06ee4ce856f0ada1584392860f06c6269c0dd842d07ee1814488804f01f203f41ea837b04c60c020ddc9a701d2183c392899d0ada15bc0dd803d136a013c21b860501fa230c4538408936b1c0c0f386fa8377269c07481bb046926ce2708492934f183c4d3899d8c1e26742e749b18b4e16b429d8342933b183c39286030c0210d421b842509c2139c2ce824d031e16ac2ef899d135626be2e385c50ffd26b60f381d50f2d26ae1cf835a8b3b16741a1830f0bc126a638d804e934f249c4d2c5930b9d25fe4bf837a9347036c1e949a184be0c024cfc829075e1f9a4cec01b01ca236a4cdc01b003e0d7a4ccc0e504660d6c1cf878e932f13942e749958c1218024c9c1a70b211a9e2ec85ce8d0b1a9c342463f8d4e18fa24bc4970d6d264628583d48cbb1a9c32e498f80f2071a24bc625092d263600880651255262e285821c931301a4068498780ca085a4c2c60b0ace18024c1c365092e2606312866c92ff0ac4008801304ca25f60dc85b292830e1c4a0497b927e17b24bcc6a10d3d25de1c3828f12eb0cec15d4973836616ca4b8c2430bdd25be2ab828f11f617b24b6c4d509150ae615c844692d7136c2e7496991be11224b3c67d08991a06341868092cb0044067892a80db01b40e3496385fa18c410983d492c3043c49b895f8892257633386788d5f1abc4adc6b10d3125662c3850c92af06bc10b495580fe02c24a9c54f092d18be317868092a301e40e5494f927616ca4a6c5070439252e1d385d092930e942e94947821e11224a2c13f0931250e1c889418676111a322c6a70c8924fe35a868b8d4e1a2a49ec46b0a1918be490862f0d4524ee007801108e924e630485d0926f023c1b34935834e1632499c60f0b9d24c62a885ec925f0fb42f248f5821e23d2496c301079924ae18083d49253182c2f149278c161782492c55d092d1cae20a85ec8e4b1cac39281db0e51248e19d858a92430cec2c8449b851e126a479c55d093118ce26d86130b9d0106319804090ef23cc15d46238d320b9e358887682a3157436640bd851e0d9205dc15102aa0f0c1e080bb017a0b9c1718622923f090c2f9423984be0c1c1444237847200e411b491d8bca178c20388da923715ac0a284aa9233225c17f4903855a240a48bc3130505245618982889217242c48a875f09961faa48ac4d309921da2489c56b0b592446014802d06f61c22485c90b1081243e231848e921b20741cf880a92171fc4266876e921324243f684cd0ed5242625c84bb0ebd21f61fc887c920f0a8c254490587420dda32fc6a10cbd240e2b484a88da7060c01f46cd848a17ba363c6d30d9a076c3634901882a23fe12285f091fb105447488fb91660d92335c6a70cd5199e3588666897b12f447cc28f092d23de23285b28c7701e4067806a8c570104315863a91eb0cec22548f38d0e1ac432c462d8b62143a1a7c62d069d23c612e82b091df033c10e48ed8a6e00fa46dc53b11b523ae2ab849691d310542f848e7886a23962bd860091c70a9425448e18bda237e45d8678917f180c45f86048ccb0664027462d8cca1134316867c91bb136c2e648db8a7a00fa46cc8ad0cf1235e27385cc893f157424f48d585fa0f4a469c22b042d23460e18490919f0a0401f48cd8856232e17d83d49193150401f48c78ace180a462c39f0ba1230e1d1842506e9230617e83d4917f10dc2b7804e917b18542e848bb8d621aba45cc5b1038922de216837a8cc318bc33048b58a56178a459c66b0d4e1ad232ac6a50ca922c61ce8376915f18642e648ad8d621a1a455c313007d22a630883b70ba1225e1848896914f0e7c1ba48a5891e123418a8539007d228e247848d062a0a0a44fc32f113d22860b4851489f3146427c46918d621a4244fc19d009d227630786009137153c418489986160f4a44bc30b0bc1225610483ce9127056410c489184960924027468d8ada182c3004141812602440a046258d421a320a0c14102861894000488f849610dc303488d842e222e08083ce9113033c1e748878f4222163e9888383b61d9a440c46b0b6521fe09b849090fb0fdc01f487b845e21d243cc50f0a2a061c185803e8c73182430246338c72189e01b86270c651aa62a784988c6311c417e85128c47000401b86230d5218c243bc687092d21d62998531007d21ce17d887188620f32437c2470bdd21b6152837285370a6c355c2f704d1189602086250d5618e2435c26104be1432434c07f06b912de0ef84b687270e4c3cb84b783e61d621c9c1e303be1d720ecc1d90f2e07ac3bb41d983b2077c3bd43898712210c42684b510b50e261c4883d097a21021c4c4b7098e212a1c1c86907061fe41c487fc87070e4c1c1880e90d3201c40c837f106d219e2db85b90ffd) (q (ReplayFast.packedGroup 6 0x1e9a521c95d1281290652087fd07021fa2520c37f070e1f8a51fc8b30bd928763ba8a1d0f2528f63ab877b1477076c3bb4a39851e260a51bc4d709ca1fb251ac4d70b9d28ce19782ae94631f5c2ab87da945f118c26b84a89243069c4904a2d84f209a2515c463091528a63b4878703ce1f52513c2430fa928963c8886103de1dca511c791143f287c3b94a218766174250fc1e70fbd28760f387e094371ebc12087e080a7137c2e6405180a601442254a198eca1f440ed879e942f1d843bf81e70f9928560ec8a138ee21e3c0f387dc94232844509881f0832203a509c413082a2032508c83b103a1044416415b82b61442507c35d04ba0dda506c83707ba20a221ac435086e0032505c9c304ca0dda2a2c1690a8928263608a078da2077c3654a05811e0daa501ca030eb207dc39c4a0383ca078c39a4a018f4e147c3d149ff828a12c24fec5270a1927ee02683290a2a1b740b549f9865a0ca413449cb8086011c21d49c3805a00a41bb494f8e9e1d2c448873e92370c8c1a24917865a0ada44dc8f11135245612182470f2d23c62f88721138523ae2a784f6914303ec068489b8f6223fc3ca45218a42214c28f88408e43091c2f8471d867600c415f471b8662161c38bc04908811c56239843d836216ca21cc43d009610e2389c04700861102387c4710b651c3607f80a48e1711b425444d1913620ca265c4cb09a2210a384c1b10b6604840e24055838e07340d88138806b015401a47078e0a1d640ee87348e0b07c40ed87388a43146c290883e8e0720bc1ee88208e031d14047879e8dff1bf420583588dfb0d7407383588de71c941f886f28df7097c13a86f48ddf003c0d986ee8df300ec06846f7805a00ac25846f58a1a1b742a546db823e1b6a379c3c507ea1b7401f46ef80f21bb60e481c7030604e2374c3af0dcf137c2e946e585fa09a2370c3af0dbf13942e946dd8a1a05ec28a46db82ee04da36cc4b511d5005637480148daf1b6c38446d58db21c1a368c6d50e051b2e36786fe8d8b1bbc38246c38dbe1c02360c6ed0df91afe37986fa8d7b1b9c37c46b18dae1bda356c6cb0de91a9636286bc8d071b9435846778dc21ab2339c6c90d4919c636886828c9f1b7433b404f8d8619ca013c6c10ce1006600c802680431afc0104017802e193a01ac019006900ce00c8032801b0034027400b8016013a004c009009d005638b80148e131c2400a47078e0e0052381c70300291bfe37f80148e0b1c7400a47018e1a005237ec71b00291bee39080148df31c5400a46f78e0a005237ac6fd00291af637c80148d631c4c00a46ad8e1e0052352c6fb00291a0e38080148cef1c2c00a46738dee0052338c6f50029011602280148087010c00a402d805a0052015c02b0029009e01380148043008400a464f8d7a0052023c047002900a60148014806f193c01b46438c9e190a31ec64f0c79000635280008cdf1ab433946498d5a1922328c6b10ce11936328864c8c6f1a0c33b46358d0619ba01bc637006d18a631a8036800318a4000414188e62282011c0230281234e034894e897b153c25e489f896a272a212c1af11a50a66237891a812b008c04a4025804a0a6214bc025052d0d2e272894880b7016c2124349805a23c200fc01f122d0d1e00f8914868b016c1a442b7805a0ada157c02d055d0ace01682b2856b00b415a42b1805a0ac2143c01f050d00d601380348687016c1a541ad80b60d0a0d4c05b068d020e02d83448037006c04140878036021a042c01b0109022600d808880b301640d441ab80b206aa089c0590359015e02b8112822f015c08b4033804e00ca08cc05702310a0e016889e813f00a404f40a38052028a050c0290141052e015814a828f00ac0a340a58052029209ec01f0505022e00d808a803b007409e411580ae04520a4c02b02910a2600f8288850b007c142428b803e0a2a09cc01d027104ee00e813a826f007409b49dd803627724d0c307134108e600f823893ef03a420689f5807a08f24f9c2fb079927c635785ee93df0bec28646a185f611ac2b9850c8d2f1a8434b49ed8a060f4a4f5c4190ff51a4e356869293d303ec10b45278a4e14a401f49e782c208524f2c17b02d9278e189849093c310641b249df87ba1fea34fc69f0d4219fa316c62d0429277603080d90111276e092812304292766357858c93af023c3a049d5916624da4e9c177042927462ae85ec939f05a410a4987836e261a4e6c29d06e5256e216860691db162c343c95b0d0d21e617c82688a8b087410a80db10f114e629c88ec8a87150c01e85449397155c24c49c9899624d24e3c24703f9271643785ef1387090c3cb49c1807600e42a349b187e617944d3c3cf079a061c06d8897007d094607e8101114d093e1288049049d125e24b85ee9333101c202803e91871004201803e917f00ec01e82349147183c2e648918676153c25f851b0b151a360e481c501ca02122cec8a3003e123a212c311068506ee0dd86ff0df6076c38141bb8d1a1c9430788bf0c1e1c94461868d037622442b7818f0c0210944d889bb0b3a16ac4cc87770d9e236c119891d0b861e6a4ccc60f0e4a230c34681bb112215bc0c78601084a26c44dd859d0b5617244e086c9134e236c48e80e91331270630781db03c217441d3873c937713844d2c7d50f4625fe0ed87689123) (ReplayFast.packedGroup 6 0x1b5c358808311620d6c1ac844300fa037c24183cd08ba1a94256864f0d860e2c3418411097e272e2a78a389163000c16b8a070d822a2c35881eb0dae001c29586bd0a6a005402788c90b6200ac016837d07561b0c19d88b106be09ac24184ad0d0612fc147887712a522c62d88355010203942f285cb1495110e0018047000e14ac29f8301009e232416b804313860d6c06c80e507a617944e5860d088517ce20c85ec8bbf061c2a389c104f60d641af83b107fb06fc00d42d79412000c1fe86c3000e176402785df123a00541f98029005a0b5c35888b11396193c36b8411080e266c35e89990a8219dc28b8045008e0ebc02986830b0619cc2a789950d7e2a9435b8b010da10b5e0018007009e26642a086770bb2177c48e801507fa1b0c1f9864f07ae145c26482d70dae10440018387067616c4015802d088e19f433f866b12f202f458c858a85af07ac5044007941207ac00386d683d7000c58f40078006001c203804307fa101408a86d1008e07ac0d483f3005200b400c85f30d620b5c1d78673015625060f886a48be7000c00383f30c9e0ff4361841107ae07ac00a85b1005600b41c3833b128219f433f866b12f202f434184ad096212cc2a6858f0ce6069c3684007800607ac00a85b1005200b42f085e90da2001c3278a090c12185435f8b210d862c2c58b837b082617cc36b86b50d7219ac3408b250d620e1c5918364964b0ebc1ad81bf14e12c8e00185b1005600a40168019051e0cec341844b095a041408785cb015e1a9258ec30705fd001e00185e10bd21b440218b1d1646185422986c1000e2aaa591c003008617a458e85e103d62c843048a08800f06fc0034b218006010c023861f08822c7e1cf89c283d707ac2f0861314112c761e788951637036c0684b17848a1b2a0f5c1eb000610140278999158608b40dc41eb80062c5c356804f0da2247430981ea96331a0c2a684b0962f000c02789990da208c4365891d0c26077c3604b1582e2062216bc0e708120d5c1a982d6962705dc0b54b0b80062c2a588c0dd01a52c3e07381c6961b11ac2584b0b8a9a155c37b8682961310542234b0788d615d43644b058ae2180a581c2b106f52c064bc89c895ff10641b34afd883217c257dc41106cd2be61e68af78662143257ac5770862181a579c6070b2e1812578c385126d2bbe30c88dc95db069c19d858e95d7067412a4ae982ce092410e4ae781e20292572c14709612b8e20f8604917b10444a046c982ce143a0f5c1eb0d81001e0f586ac800b040407d82188007001c00280030d921b42367c3a311791b2636481db0d9d2b86256856b028d2b7e05880ad0136045256ec45f0b96117256dc28f12a52b6605880ad01e2045256bc0bd12ba250a56ac04d04992b4e08a80ef15920f3a568c32907a52b3e07c824c959b06bc3384acb81522b2607a811487370e6c1ad4ac78a5e14b401f4ac580fe071a561c231046600fa455c5e30bc208c411988aa8da7178c2f0848d01d21b4a560c22d045e266401f83150bc12afe35d83f30bca1784116822f062a00fa55ec0c707a5062e12e82b682af085c0bc821c8237062c08d815693cb255c10d819513c9247e48f86af13912aee07a80568e5b1cb400580090d852ae61cf8372956f03dc04f4ab588da11bc35e48cf86b60d7407488ce9567002c006802895630ddc196834892db0a044b644c7898e1da2557c18704692ab6162825d05092aae1f4835a955307b439e4aa78d1623e2552c5ed1262155c42448c98a7e23221d4c3a907d229d22c8c4db0ba5068e0d18590954709fc2454aa184be2a7e1838284953b2a041af4a9b875e2a3a54cc28f05751b9e37382ba93c711944f18465092212342cb84e310d604f254bc3a106b52a561f9835a95270ee436f4a91891a1244272813c951f09fc1ae46e78cce1962012c031004909b61dc86e6804b26c415f826d004921b61d2886c8ca3194433c43db848617c2083c44b07b6041c0204a8d91420f4a545c3af14e92a0e54183cc9513148c2454a8789221b6c28940d5870e0cec4a080d508952a1623985b2857b00c415e4a8381f60f4a540c0d900c2006a53fc1e90fb929f629585e894f7076c3bd47278e4e0024006800b0d59277e1f189de94f3038c0584a77801619ca1f3c00b0d810cde1f3833694eb09fc1ac4a7384f20d62538c9ad147929be3c685570f1129b63c585510f1929ae2f285e30a8221f2534c41506cd299e41a855110652996232848c94b70ee452f49ad935a296a531c8410aa220fa530c7d90aa21f6a52fc4e50b99297639a81e90eb9057e239815f0a1d296e3ae8a5983a61d6252bc00d001200aa52ac4650a5e12424d8c0310581269e2f289a70bc1266e43a85e28d770fcc2f285e1030e266c4d886bb0a5614fc01f80db01ca0f4c1af89a38652268235dc3f30bca17840c3899b13621aec072803f112e0f4c03088a08d77061c1f9899b06b60d7c1d78315050a00fc12f89a28c9b193435d4a5383da1d52528c7d509ae1f5a527c33b0732111a526c72f0e2201021edc3db066f0cdc2234a4b891e122c0c28136923314ac48c89990bc1292609f88f2948f214c19d87ee9233150423285e3030605e4248850f0a2609e419589188ceb135c2708a370676212a325c681088d02ee3258675017607ea470c55711c2250a522c76d03aa))) (q (ReplayFast.packedGroup 6 0x2fc620880bc97df0e841ae4bed80fe2fae071835a97d31c944d385e3030a072a1f3c725001a0f9a4d4c725086210cc4d44be7862a0c5c1af4be590be09143ed44978aae12fc24b42298e4a08a25f1c18301d208ea5f0c187030a07325efc46d08de19ca019c72509be00ca5eec72505ae143a53bc725001a29da5edc3d5116e0f345ecc0dd17152f5e1ba8bd580be027a4f4c10113d12f4e2d884ad0e162f460cd81468dcf1b9c1b44bcf8e4a0fec1ff803e979b0e1c05e4b4f8bea24fc24c489f8aae2d3c44f4bcb87e20f4a5e4c2450be92f1e289850d032e05aa5e2c725001600240068670978314345e085109787076c3b24bc188e62efe0ca816a977b1c941fb83f9134e247a535c72514d6178253ac72504fe29d4245848f0dfa0c5c0c2803e97771a3c31a8387082a02f24c0c28f071e2b6c4c0836a977311a409b4bb7864e098c17f4bb5836e06d43564bb38afa181a5c5c0f717152ec60808bac975f13542554bad81f20f3a5d5c0c704352ea6025804d04a92e9e2ae878a974b15b43004ba381fa01aa5d0cab706e90b6612381d0812f025c021403385aa0b641dc8032973f0e8c1b94b9d8ef627243ab4b9b85fa0aba5ccc30906012e5e53d8756888f0dfc2088446972b1d6c0ea879496d3074c5b44b9381fa09325c8c3d5079a03740684b8f8e4a00ca5c6c03908192e2e03280d096e71c943028b730c012e263bd877703ba1cda5c3c4c904de0e444ba44b9897212d43f8499b8e4a00244cd4a45948a1e2a5c2c1d30f4d281e3c687db03d21d3a4efc78d140e1e221efc9df0ffa0f7c40f431f811202c2182c31f060a06a25c1c23907aa0f3406e831308192e063c881d30f592dfe072823c96fb1f7c0ed877296f70dfc25a828f04de0cec37380bc96f306742c14b778e4a002c00680090d890b7616d82dd061a0a225bac1e70f112dce07e82829677066c46d4b2b8eee1e5c4f1c1e90e71236e39288da83cf079c3b542eb88e20baa2c0c72501b200fa2bfc57f009a1602012c397004912f629189e2871b0e3425e44c389862cea566c54f15990bae1758b2a8df7098437d4a4d8dc629324b6c53712d927ee19889fa95b712fc56d4b718aba17ba4ffc46f13fd2c8e2398b22961b15c45864a2d88ce28b25a4c3271691177e24085de9627047c5894ab780ca2ada55ac46b15692dbe392800b001200343414b6d8eee2dae3cb8b6983ce1d625b3c7250016002400686d0920f241c5b2c7250012003400586f68ccb1c9433248db8016236a5b1c00f02661a32267c1b50b6512f626784bd051e21da5b0c6090b9d2d7e08e84ac96bb10544984b5b84c60f325acc125028d2d5e26b85d296ab047c09c4b53845617a25a8c01100352d3e49f85f494d30dfc5344b4d823a04e24f8c55113e227225a5c41311fd2d2613182b08a4b14942f04b47883202f237dc2790df52d162c3850e96170a3c5858658968702140e34b4185fa0f32566c4bf15992cfe13282b0856f099415b4b3d819e086a59dc38d14712ce621f8374966f23fc4b4c10f12d12cd613082889667033c1e94b3184c20a122efc2610bbd276e4ed814680cf019c2d94b2f815e02c402f80a4965b01fc1ad418b85ba062c16f4b2b8a5a09dc286832f04d12ca611581af04292c9e28c84f6953f21ac54f4b258f2a1f2452487c0964705a42894b19839207140728b18964306bc0e28229844e08a401f4b1f836211a40e481c5091a123c07283151633061c01f4b17836a06dc3654b0b8cce0d92580c0c701d52b461de803305b118de31b86b8959b0e3c51c4ac7873e0d62561c31701d200fa560c1af15892afe552840310fa21d4559c22d0bc52a962f285e1045e21d2535c2d704661792394c7290016002400686ca94af119c23486ca8e4701e404080d287cb2b441e743e18e46002c00680090d490ce619c83e11611043608683e50891282e072801a940f153c3c5487f8e4a21fa455c2d1003d000e00188aa93fb000c55f49c380062b024d3c0031585266e0018ab29193000c464499980062b1a48fc00313351b4e00186d2919f000c467491d8006269a48cc00314d5236e0018a5691b3000c48c454580061512022c00300891c4e00187129187000c4fe46f380061bca021c003008500a60018028808f000c023402b800600aa458c003138500b6001802c8def000c37b48a58006282a43fc003133114e6001853890fb000c46145278006149a346c0030d1921ee001891c90eb000c46d464f800621f2221c00311490ff6001887e807f000c01f42d7800621d20f5c00310f5013e07480dd0431001e2218677009e001c1d7891e800f000c015802d0b620ff42568683009e0df4221867705ae1ac400385e5140e1b040f583b30756184c30486d70d4a1b0c00a86d10d7e0a3c19d810f082a1b6446c844a800f0b5c00384430bbe0d7c027867701ca06fc00d83b3123d0ff6027844305ae001c50483af0766172c2ef85e506be03941fe45df862a0a12027c003088619dc16b80070a2e013c1ad8359062a0a1432788db10ea00542ef85e51162247e2db86c09163000c4e186d70b62010c01480190c12185436881150d7e1b0c33980af1616105448f8acd0035193e16b835b00fa1a9436881f10ce5110e00182d7000e16c4015802d008e013c29a852b119214fc00a86bd0602281c36081eb1516) (q (ReplayFast.packedGroup 6 0x1bb45c485c1143d0b3e50a897306b6234c25182d109e506b6167830d0359330661f80f9079a2b5656a89a098a3330411c8c5918a217842fe8cd7194e095266ec13b0311336e45d85f099b30e4440746a9827e1aa266bccc1047228941e980cf041e335602282610b65334e25884ec99971f340ef879a99931c1c50187dc8df30f4c00680090df20a22660c239079a3164660824e9987170c2dc8842998317f42f04ca380c2328a630cc6110c132a62fe824e994b211c2de8864850f0a1c14580110df1305e167830d051508ee01d803d0475289660b8bb1001628946548cc1194932a62348487199132965128c3f040a17a43848c9f97ee288a512cc1719522ec40058195033a19940098cc308d2121c13f82810a1e04ac66589a1036230fc1e68ca501b6103c2f48c9f13fe289427083b3073e32c4668c7f510ae213c40d885d0ea626043d64a258cca002c0ca8469025606740d8850f144a093a4c0c08f1301333e2da85c10f1d327e1b682ae944b063c0ce80130bfa107c21681ad055e16ac4ff8a250b6a327c42d4cc39982330a666c1a70fa9330e654804919860b44665c00f187e328c1ad4cc38092004c00782850076034461f45218a42330c4224cc188e632da654cc17002632a46608469090e3314664800b019a04041e889a105ea05a409e850f09b2138c2c34cc9836a0664663c16302553316124824b0015330665482391981330e42b851910b9330662c85e9040a0f4a65fc769107a20fc3d18b71197b24fc5244cb58f361f34657c1db0ec132a6009800f195211f4144823900762a341e64ca9982e32a4657848709ca32d44d08cb70016040465b8bad001532ee2f885ef18ee155c63c4cb98b76171c4034cb7833a06542874cb5994a0f34080800b0cca065409581b107a6036c2f48cb3992232c62e08a3c995f004c14482390076329262ccc59108a170c4044cad8f621d6c0f8873a99571e5c3ac81f10e7132a6009813d00760c1c652cca5194f040407c83d0994b003c06883d2994703640684ca18f121e043c287930f1a1df45dd8c9889372074428849b0fed0e3619d838c993f16d442687f310aa206441b8c9d95b6326e343889099331e243c0878b15b61df264bc4b1024a16ca60bcc17192b0134025824c83e71dbc0f987da992702b405780df0111324643081e38ee6078c3d6497b900625ec4004c8f85a23236162837299171dcc3d681e10ea532263ba87af03c21d52643c83f102220f43f5828f124932162da85b71089320e42185bd10c1320641f855d107931fe09f897a98d71fd4635885c98fb16f44204c7b827e2d3a62acc55102131e64188415102531de42f8817082a20d263ac46f0b6531ce1478814959b2b3440e4c718fae31be3b58c6d83e21d2a635c8651036215c41c884f17762b6a634c85f1096214c632855d1305319e42f884b12f6214a4a7c94f0e993196425828f0fe12b363fb885f10b221445668754982f305c5d44c6380960952630c5bf100d052e0a5812a98bf206420a883698bb06ac0c44c55882a20ba60bc1b5182e11a42d94c17886231540da800f07ca084410280c7079a16cc176832b0242305c3004c5b8bf6174262cc5bd0b7e1ffa62bcc5718b21d041c587fc98b30dfc1c2874698af203c3fc83950e85315662882ed18a7300c2f44c5187a208142f44c4f8f321ea43d387a511221e82626c469099d0b36166830d0279312e0d78a80989316f433b48c3807e0bd44614bab84522eaa623c0f700ca0292622c0350161310e231837706ea0cb459f4c41846214f42f14c3f87ca26841e94c3d87e624642f0852b1192036c07283e507a626841af4c3b8ac615944cd4c398ae2181a61bc5b3036206cc0164c358b620722619c09d06f52fbe03f8bee89e712c4257846309e530c6237846d0d9530be04c806a985b114c228835898570aac0164c29967612b2613c18f0b5501662d685a503020162612c2fd178d308e006800900161b5a610c0e70109307e19082ae983b0eb45e7835a983700d40574c19836606c435f4c17809a012c01f80d305f630540d58543031130562d0859b0311304e4d58ac701ca0c5401f4abb879e0f3406382f5007d279e2e785d1077213b20fac22d13cd07960fa81e50f2d11862308abb08b530461d784e7114525ee2ae897b11e5303e2f285e10a76269a519c4ab146612b20b2c165001530360f88742981712c425584d9055d30262be8602980f086c07c80d2980b074c3c04c03845e3006116803e97ff17942f0822f11912ff63ce82450f9d2fee116887e957f185c55f4bf982ba08524bac26f12e92fde2de85c10f0d2fd61088bbe9587158c2b280088e4b1c945614b198e4a2c62590c72516412b463928ad0957f1c9455f4aa58e4a2a9258fc725163d000e392800293fb1c944fe49c38e4a270a4d3c725134d232639288c893331c944cc491f8e4a247a369c7250da5233e39288ce923b1c9448e49198e4a246235dc7250d75236639288d88a8b1c942a248c38e4a230a005c725001500263928008801b1c9400644358e4a10d229cc7250a7121f6392887c8a4f1c94293487b8e4a21ea43ac72510e9193e392864e88871c9422142838e4a0a0a01fc725007d0b5e39282d683d71c940f54b118436085407c8b1091b71c9446d8009001a002c01684ae97e71c941fa83f1007d) (ReplayFast.packedGroup 6 0xfd41b5824d009a06540c789a103120f5411b897301a105ae010848708fa05ac00b49418b7616e43bf46678c3e000c50a412b825601120b5c313152205ac327836b049a06540c78189134e095e65c8a3c82d70c4c548816b06d6328c56a83d482d70c4c0b583ef007e0dac126836b009a06540c789a103120f5411b80d100d207220b5c313081a318407380dd01d207640e581b1036632a41ea415b86620032010c16b002e00841e2815b02020932010c24f002e05ac010866704e20d5c16982d104ae22dc62d8bf307e60fd41f4815f1282010c377897f996218824a0c115049a02c465b815b008a028c2d883c900d522de1f9855a90e725cc38a80428df301ac021466784720d1c173c011004d0086189828b15420a141fa83d50022008212bc01706262ab412b842d05cd095e0b580170cce04041e2815b04ad199e00b8313155a0b9e17382d106e50b9e189828b15420fd41a882e68cb70674613416b82d6093a173c37917160f520b5c01702d60fcc1a882e70bfa17442ad462196fa1eb22d5c97f0fa90b9e00b82e70022097c01342e786d6005c189828505ce09322adcc851905009e01383d486d7012c07c89a107a90b9e00b816b07e60fd41f4804d009206744d083d501a2180446984df09ba18820b5c017062608e41a38b350022009c0b583d5049e004c00885fd0bc60b3e4d3897c82d7005c1898239068e0a2c16882d3049e004401383d5020217f4216841f081a029407380e3015617445018c60804f0374010c0f901a1005e51282cf002e009c23e8cb705ce05ac13c8bb10ab60dac68180470042138426b83378b0e0cda2adc36b0bfe143c2acc20d0b650dae1e7820f11ed0b9e53e822d045e080c01f83070a2505ae167802708fa32dc173816b020209520b5c2cf004e11f465b8487002e28945a08889079a2eb40b542e7804e11f400b82cf05ce17fc19bc50f041a23da173c01704960b3c013847d196e121c5128b4111120f340b5c0470da21b2c17a8a911a01010611481ca804f01045d8802704a901066288bb1002e05ac0138d03059e28942ff84310e522d9c435804115420b4433981d50e4e2cb44a0402798a2005c1678a25033a065465b8027008216c406782f51542086c168822906b601dc01f822d193d094e3ea817583a61e1a0b9c7a90fb6074c3c6416b9762005c1678a25168222241e780450cee011c10285e90b7a2dda076c4e709be161a020c51104220f4a013c19d10d6011200bc2cf144a09ac37c847d196e2a7c13c8bb104fe0a0445b88730df22a7c13c8a2504fe2ec4167847d196e09ac14088b713f60024362801704a500860048d0c802f2a7c5d882cf0df211f465b8a2504d609e413f8281116e27ec5e280090d6200b40108027002e1994207823f096617f42ff842d083e2c3428786d7035a1cb45b7814f02d60a3c1c3817302ea16ac00a833b0576196c32c865f0c92199c173867f03fe0dac2ac855b066e03540768040916f32dc25983cf13e6328c068835b0072035c1be8bbf0a1e094c2a689f30d6200a4015802d079a0bec45b85fb161a158436b8b6f01060054147845f0e5a0cec15d82e70cb12a7e16786f908fa32dc5128bc1020227ec0068a9f09ca329a439c8730bc1329e080800907ce00346834bc1859e1be423e8cb7144a2d0454f84e5175a28244f9c9f300112a7e6798cc1027921ce2fe82528df3329c5d88257144a0b3c37c8bb1194e21cc00680090cee13a42ff85fd153e0b442db85d10d812a7e54f8bc1050913a61e683cf1542328c2744ca7944a0b3c37c8bb1033a056c4358a9f05ea0114168835b19460f3c653824e99df16ec2db8786994f01e40c781950bfa178409d8cee8df308e4653815b0df20f344fd8331166a2f0601e8bc08df308e437c4cc1807a2f1a0adc19d02b62f02167c2cf198211f461f8d0f841e16ca686c6c50b6a1b02685c6a91a1324fc5b84d078b721b52682c88919520f32681c00906522cca680c1df07cd25460d98950857b1fbc3b68849102a0af43a64cff90ae1eb44278a490ee533f643285bf101533ee67d88090b8e1e4267dc5c119c533e61bd8373074e2ada67bc1cd19460f4a592c7bf164a1d6a67ac58516c933b6676880a94db29b43c94cf3860e097c09e4cf1906a20c441987a10d521d9a660ccc1049d33be03c8077046e062401f4ced8fee0e0440e49cb90b21fdc42f881d13962142675c5b90b6a202215ec28f057933a60e681b899cb1ec43ca81db0eb5260640187f90f361f8c400874113022012660ccc1059e11f46728431134228942d983d300d2328c45080db0372121c0e64ce78f9e1f2c3eb8adb0fb5339602589a1194d088611081fc99c716fc3bf4a7f83b21d4453f878e99ab16cc1e783cd00d232a2167c2cf144a30fc0678ca9040a17a41078bb119c6335412a4ce3849221c40068c4916ed32a64d0825f008d0b3e6288bb1059e30fc2f08ca3152a0b445508ca907993386596835b17aa01e46158376974f2e9c3c442cf859e093a66fc2c519af09741574a1f90ae157442742cf98a2289461f80f91946330420784310bfe17f420f842d0cca06b4167800d0012034401d828509d30b441ad42cf81f2328c0c785ab059e09741388261096213a41ad83b309e7334463e85bd0fd61e8c41f883d102226043a442cf808a01a4167835b0766)))) (q (q (ReplayFast.packedGroup 6 0x1f0a646c7bf0e421e92624c00916ee002c62440cb8092161c0654c858092161a0adc5bd0f4503ee0ad8c3f01f60d6a641c32b134131860ad8c3f06b610cc6514c27934e29c260bc8430b8a1e3a561c7b1048a1e52360c37700be22c2065c0c101961b0401f45638aca2b0c2b18a7716ce076c394472b8fc21f3c39587d297830f3407d83d283df07bc35646c182be010a0f2c6a503ca1b020f7c67303de1b025b7c815106615b44744ae7987e2a5407dc0fb1945289e56480b0925302c43778ae701591f1e3e3884f10ae1eb42ae886e916f05240b7819e8cb7289c3de45fb95420a1418983cc8b4315744b8456d8f82090c3ec44e987e60d1a227c00901a106b61f4834682b70f34274804b1341008623a81290016049c2b786030b42067a00bc01706260084227825f04c2056c1b581ad090e09e4275856d191a09522d1c5990bde24fc2d145998b32155c2a888488b4717bc35b89790b1e212c3f888f9102d1666425855d10a515b6327803f01ce010467d41ad8042113c0ad836b04c2097412f859904e206b42758255033a066466941ad804206b42278261002e16645f9815b06d6097412f856d04aa063c2d98337178115b6124856d19622274192800c8b330084227815b06d6098412f801709d6166462c822d04aa168c19b85b28b33193c62c44eb9962196a227c1ad0042005c18983230b32113c23e848709ae2a445f984eb1759166600b8313035a0c8c010844f08fa121c5488bf306d613ac12a81ad002e0c4c227847d090e2a4464c8bf289d709240d58c26889f005c189802105120d5c1f98c83193d0cde0d78c84864713842738284835b008400b8313066e097c12e815b06d613ac2438273035a193c1f6822d1232168c00683230686187c65885fb06650c8e19b802102b60dac2758487002e06b4327822d0b4624a412a41ad866e13ac13c8273090e00840ad836b04be005c18981ad06460fbc01f844f18c20fbc01f859904aa168e0ca818f0311166611481d8889f092465883d50422081462e432387ae08fc20680c701ce0f54020840f19622dba0d6c4eb090e008419b815b06d6097412f8017062606b41f7803f089e0f5410882050312168c2cc41ad89d6005c1898021066e097c12e815b06d609e40d682490ada0034191833d0c370f5406e840c89d7008419b815b002e22dc275415b84c2097c2898cb710d608441ea810102b513ae00b8c170c360cdc12e825f00420dac2ad864f07da13ac660822d0c3e178a660c249001a10c42bd833299630924218800c8c370cdc130825f0042005c6588bf31972005c65883f300420cdc12f825d07d209c41b58cc1035b186c0d68254998309242b6800d0b3e0c8c47284ee99630cdc130825f0042005c62c864f196232e60b085129963008400b83130516137460b833704ba097c2b684b3047e32c4659c7710f56076c3ee4cb1996216dc65f4cb18b6e211a32dcd0f07a9166660a81890cb61664653c333001915b6124824b001a10c42b683329933121c23e8021191b063c613cbc10b650dae080836a866f005c1898021066e0d5c5f98c27142a06bc114804102ee04bc10d80cd019e011412a41ad809a06b432d4c85836a04ea37cc5b108e61be2641c1af0452071a613c021002e21cc19b824b184e09fc01a83e907ea04541ab8313090e320a613c017066e0fa401083f5049604545f9835710e60c4c14282d31906309c0c181af038d320e0208c27816229fa2acc42d06e501060d78040866f005c01084b3068e007c23e848709b2138c2ac8336975b32dc0b0850f0a260bec2c34337868e2eb46138cb711560cdc17d851304220f5219bccb7066d316e07e899a98a3193c116861f1231309e11f81d910c621543b8884d10b6342c3d54bc58f4e146c3d44bad86262c822acc017068e007c27182d3090e11f44398021175a0c4c2ac83ed164232ca5e0c20d040206222acc2490356092c1898bbf1782193c116855903112f062068a7f01c62cba5d6c42d17592efe0d785b28ef31e543bc81d70e7522ae1e2850d0662161a439c35111550086010824e82d71cac3db402182d6008423e8cb7090e005c1898bc1004e2efc54883f310e625fa5e0c3c50bfe1432439c87304992efe00b816b004e2efc1f98cb3002e05ac0138bbf17e60d5c010827f08fa32dc5e084f1004211f40b584870ac2143c0bc81cc978315c438a8c3715c92efe0b5802108fa005c00f88ab05a62efc65b824d172603cc0578a7e977f16cc38a81b31411009e00882fd004d2eb600f88ab1919294e3ba8a530f252df620680e701d22dc60e68a70889f1074228844f0cb600325b7c941100e218c3f9885b106e17c446f894282d705ac1274ad587de00fa12bc10108561994006819d096105ae010825704f2004c008816b002e121c23e8313083e17f42d981b90006103407380e90399095e127801704ae0d44010827f07d205ac080847d085a17f42ff843119be19940d684b10ba217f427881010cb6093212bc16b002e0084243847d06262a4412b824e953f06c40d988b084af17f4512800304ad28966758c60892f1f8c40287f910162004147849685cf200c512880a82d705ac12f82e7002d28965b888009407039c07481ca93f732643c649f390ae1fd440d884f15b6217211bc19d0c0105ae00b802108fa05ac2438bf307e6) (q (ReplayFast.packedGroup 6 0xf3c55d86ad005201140218019008e00b406381610c5a0dec0768ae30c0a1b4456985cb165e07a435240ed8b0e03b426b8aa09617005c02a89cf00422c2c6638d149a57084c2894b0b802e01544e78b0b1a56350e59986449a73144c10985b29a570f2c10b81b70c892c2e681801700aa273c2fd802108fa135c0b289590796085c10c81b702ce010c5854d03802e01544e78cd98bf6138402a84e715422ccc0108047008a2a0c5854b2396460f2c0f2498b8b620f2c4c549cf836a273a66ac1b7040e2d160228b4483cb06d40f24cc7886606dc0678ae91a0532fe2cc85ec98cb0f341e78307018e00fa5f2c0cd04392dae02a8abb045a17a2585c7270e52074c5b341ef836e07ba4ecc9310aa22762555c32d066212c250ac1b5141311bc5b581450015274e0da84ee90ef011402380430ce607543944717827e21da2fdc021142913be0228047008633d2230cbe50f510b663eb82450f490af6685879c83cb05a410e402180aa005c0d7871700420c4c1ab8bf30452274c02040218e2e01540d78cc700420b441aa8285039216cc01e82d88043015438b8cc716a606bc1ad807909de1c5c1ad8079165a079402a8cc7002e118455082850bf62f2c0108a09057a1c4a504c42b05622adc1bb42bd84d6015438b8b53198e0794596801706b611842fd840f1542008459184b3191213cc69982bd0b7a1dcc4278c7f0f590af63f788330e9a0e643f7884916160af2279c7a30faa091465f4021881e2a0c1ad8079165a2d4c0d78d25086216cc3228b531646008427944618102331c0d7827b045200fc10a85b302ba058423a41e580aa1c5c0f28cc716a606bc1d58aab00f21184277cc750c89118638b81e507562aac03c8081002e347402a8cc716a613bc142830d08c2186427644ef835e09ec114803f17f219120f2c0550e2e0794168835519aa2a8459984ef18ca282266ac487050201020f2c71706b601e45968055002e335463281e499ab331c277835b00f2020459681af04f608a401f821502ba0792663c48705022c8238bc055035e1c5c18983470452121c0e2471780aa2d4c38b8c5898cb06bc63a4b95819a10841e8449799fa166424b85ef0b7e1ad434589f296d7331c005471780aa06bc6a3465b9646011c274c50d191a161a02aca7100aa057c27485e90466269c1838d290b662f0469c8c348197196c65f405582be341c695805514e2137c5508b6b050901566838d2b02be032c02a8a708477013438b405589ce0c8c189803d154208ec439835500a92dbe64481ad02d62dbc44d855d18f12dae01d83131a5208ec0e3835510e72f041ad4645808a011c0218c48819734c40658d0702be188430e89e70b7a26fa0d6c7c70d6a1a2c59285bd0c89032e6838d2b02be06b41d58aab0196137c43940cb9a0e34ac1d58aab02be06b406584e710e72a845e040cb82be13b45388d071a560eac555807902be06b413d8d311a8a032c6398715008a3122322c7a3048e32fa16cc1210271057e6988d0708ee11f4272803510e633641f98c3d0bd20a042d985cb0c2a269c1ad8d4501ca018c01f8ad3000e006c057815f011a28f46a5854d172a271435a864516d60b640e98a51027e074c3ae4a998b32271435a8d3f057719743458cf1057624944798a9918ca205a54cc68b0cba2a6469b813f051e1d8a439cd0709c234c46a18cd510e63552448c9ad1711188e2e0877d0f1a1e243c2878b0c4622426aac3e91a99335666a8a709aa71f1c4324d45978230fc4d0804b1945335668384d709c211f46988cd512b235126a8c7d91a9f1e9c0ed876c9a8b121c61f8a831782351c68b81cc92b332340b2895899ab11f46a289a1065233546a34d4d8c3a17426a5c7750fc235260ed87ae9a8f11f42d94d4592e61c546974d439a0e121c23e8a9109ca33cc00f8487007608ec5388d29038934c66988d070c121aec2f085e306260d1c327818308fa2a42698cd311a8334f43104d3f8ed61f5c0ed87a49a7b16f44d24d3b83b61e8a69cc1210dd934de3f786a90ebd31763b787db03b61ea2284c3c50c0e320c2bc850918b934c623e85b31a6229c269ac7d704821e92699c7630f9e076c3ce4d3192e606c4697c6730d9634b60ed86d09a57316466ccd0709ca11f400f8cf3090e2a4401d8d290b65290652087e519b21fe264ccc99109d34a61e98a8313112b8e3088ae29a4f076c3cd4d258ab2256c19782b09a4716e46654a3b94761d5a3e3ccff127e1f1a2d0c8310f7616843e94d218fb2347e3b681f10e9934761d68b2c8adb17c42b6855d15f1346e1ba832d056133560d88cd498bf019401446618cc21a8a50dca1b0f912be63df82430fad1cae62f886282d71cac4b8816b0f75059617d8af8825705940954af785f62bda68cc4150f6d345e06d8988819731cc21080cb079d34564d686ac98e70bec20e83cc8257143c59d812b0b0d0aee42487ef148e31cc15d4d13879e0f4c21889a0936f26dc39a4d11902624dc3a5487790ee1272686c1df0e512a663cc87a10f3a0cec54c4d0b8f3202f43d24a998f322a643d24bcd90021fe43fe8bcd0fc533ae67588609a0f0e4c6594a7f815629fa660ccc10f35333666687689a032d944ff86f699bf017c0144cd38b6e1ffa660c2410f9932c63d185b70f5532661f18830991b14340cb85128e4332342ab87a90e42) (ReplayFast.packedGroup 6 0x2a440088013193233a2386c173002e341c571802f06260d441fa83570e261c6c26f8285006a0044564870d0156289e4df85bd19151c6e50781730e2600bc5f98017078e1c6c43bcd3104e213b238dc157035e03ec0db84ed04e221dc5da4713805e2fcc00b83c71a8e09e402a802101f606dc5698bb482e7283c683802f078e0c4c00b84b302e6193c1f683f30e2608ec130871b0516137c4558a270197032c6a542c19a921dd2065c2c1019526be4d7877f0b861e1a513c4b3084a2c8a38dc02f02e60fb4327871304c208ec1f98a0f1a0e103c13584b309ae13944558a4101da166438d85ed0d6a1a2c54c8b248e3700bc0b983f3141e341c26b840f09ca12cc1f6864f0e26098411d88ab01da290401a801107f20f1c00b826b045a109448c80890e1a172c0568c7105761ad465f4173941e341c017840f062605cc513823b16d60a2459a828b09be1c6c4558a3696d7289c0178d0706a22c2e5078d4c951b2c2c41e4713805e0f1c00b8712944f05cc01783e918b105ce5078d07005e0f14207831308fa135c27281730e3608ec2868a27146e04f2513c02f078e005c13c8bf30e27015407d8157036e1c4a0b9cd0709ca135c23e8a0f005e0f142078313002e12cc1f483ef083a108409e84e9001a03b465f86b50d1627cc0b984970b7e33045924a0f9a0e00bc189801709c2139c191828b006a00441a883f506ae0fa45b58a8d085e283c513809e96d7183c6524a8d805e341c270831309ce0a2c1f483f317e60d5c1fa83510646004401a84db078e005c2598a8d16d61c345648b6f81562dba5b5cb6b02ad2a360178d0709c20c4c273828b11272fcc1ab83230c6205e40bb8b70900f1d7c3cc81db0f950e360cb819309610e0e218843318120032143c383050e20dc4038819109a216c56b87f2850f16e440288030fc61ff43fc838d100106e61f68c50835b08b4449415d9986334c40340fb836a057410e402f805e004412f8261029603ec1e6416f8b0a2b920a5c5e907a62a0c2d98209163503ee0d6802f04be09840938d070022005c14380fb086210cc006814b02de09c462c416f9a26228401d828b18c2172c60484ec829710cc68980111636097c00984871a8e33dc0dc40fb850e06b4017825f04c2049c683801701f63164546825f0026004426b857f07a6228401c816f0226052a07dca8d00920134009827904e203ec220839f009213b46708c9e81f709e41d580fa951b103c5468cd917f228dc673c42b085e00325fcc26104ba004c13c827117f233661988584951b1074210800c850f00bc12f83d3018e2a0c0d68a8d08620a1c0064c8799ce1f62546ca8d005e097c1e980c7035a09840938d07190e0a1e1438c591a8e32660d78cfa990f103c12f8a83001a0cc42158a3704c20974009827904e22fe657284ec946f098412e801315ca33f465f86b50d721a0462c84b30d1633c4135827314820aec4258a37100232644a14a8d805e097c541841d001a098409380171a0e0f4c06381ad050e097c541841d001a2b8c20d83d3018e103c62c8173802612cc13984d704ee15fc0768149007e23fc2cc81590d6a1adc0cf868b12f206840bf89f3042a06bc0b9858d0a363542143c26104ba09e41388275007e056427685b304120cdc0c48191031a12c20d6cd07190e00bc12f8bf91a0e139c2708011035a0a2c01d8a8c835b005c017825f1a0e0984093828717f2136c27084b3035a0ecc1cf85cb16de329621884330c0615bc00641ad9a0e00bc12f8261024e2fe426d84e1081e12cc6308ca5035a226a5fccd0717f2321e30985e0850f341c30c85e1005e341c5fc828690e718642e8428784be108427384e110e60a1c1e94873875621ca1c2c381070a1cfa632c79718031d740ea877a97f300bc68384e104c216cc5b5c1af193d04ae2f6855d025515b62b685ec93070a3c1c0898294ff17a413a8c009397022453f498b8452085247fc5f1025624c423045fb8f5609143ee416582ee07120a5c149033d04ae3ec88ff0f4d049e5418165191a0032076cced139500be02a802101da04ac01783cd079e341463288951342082c63a822d0306013464f847d029500be09580ed0bf601540108017081e268c59983d31506031c104820b131608b42f086090b96184c30a85b31a8e2b246638c75024e15fc017842b0016044c0cf402f845a00fc259802f1647287427982c18b8632d2017c26b152a09ec5058ca1165e00bc16085c5161720443f58847190e2eec41742c19096214441888130fda0b6419d838719b619641604a09909221643f78815106616644e7cbbb11f1262e02a812b01da268c1e982090042351c64f412b81da015401080170bd204ac6828c65036a2fe2095c12b036a0854094c1290b6504ae4d18b33161503b62fd8055002e273c4c58889079a0f3c55d8b6b112a0334105818301da181c28285b281db0c1c19182fb00aa03b42398a09025503b6183832305f60114076850f08fa19124c5c9cf0bf6015400b8b23131608bc11685e1007e18242e58615060e2ccc663c8b10e25262e00b8055164633644e780211316331c585c6ad15a71704362498b802e01545918ad31a862b4c00b8055164617ec194898b1542137c66a85b295a7005c02a8b230bf611f426b816519aa23da4e7c5fb00aa008400b89cf1a0617a45858889079a))) (q (q (ReplayFast.packedGroup 6 0x1b2a24bc081092d19861f48d1c8197120c06544618be217b4230855705b117ee2fd88628c732fcc1e7461b8fea1f8c1f187e88b6b10c45d245978da2076c33940fb88ca060c5d680fb14f91596116864e89e306dc59e44dd96a604d432744bd85fa09a4286832f09d1125e5f9835e82e306bc06781711111121e14e826888fb0f3c1e680c705e200fa1f3c0cf1112055c10b83d517e60b14074830908190a6e14d8046805f1b6c01781368647159436442c587d62b52144cb4906f50a1e006899b1605010609a80408473055c5f941ef85ee00320dcc03d171906ae3b3883314921e820b9c02106f505c61ea83090452057e4ab821b032a05b202ac135164100be0c182188043119c2348028802f00bc18980cb0042135c26f828500222ab40b982d115720fa41f9835707ea0d4401a8aa109b6005c13584b307aa01545c580d101de02ac0af8c390c0e14842a6870d1a7a20e43b988450fea206c3a987df070e0cec4e486611361057e0658021005e0c4c168835107d20fcc26d8d4c80ab032c010802f06260b4426b8a0e804300bc02a83f302ba00840b980170196181402a802f0bba0fcc3278c390c0e320c2bd8af31766121c26c801f0356004c0a88b1480ab156c00b80cb02e6008461c8607190615ec5d9802f02be015413c8a2482bf0c4c4b283d5019a2ddc2da83e682a3003406683d48043032c017802107e60c4c0a8828b09ba0fb43334151805e00841f680cb09aa199a010c55b02e600bc00b847d144a2fcc13c8055004205441e4871b02c207ba0a8c02f144a032c13c805508fa2fcc26a817307aa32e406789d31a8d032e0b9801702be05c431c815f02e205cc191802f0626054414482c504720f541fc8011166a12cc0dc80d1009613a406541b9864600bc189815102be08e43278b35096632e42d981af164505c6191815102b9057e1918c5902a305cc00b81b9050e18e40178287064605440af817303720fe412f83d506260b1400880d1009206ac009804b0c9e121c23e84e902e2309c0c44287837205440af825f064605cc0178313002e0a1c571861a850f00bc18981730646121c0a8815f04be097413981b9058a0a1c008847d09660f5406e80d1009613a46a587c7092e16fc1ddc9150f690a1e5cf8b7c83730a1c0a8815f04e600bc0b9832303720fe41f6825f07aa2e2c00880d101de09745ed84f104e60eec008860b006a000c4e5428782a2057c008802f03720fe412f817307aa034402583ed04e611f419183d704d6165c25e84e90c3e0a1c00189410e5512f6191802f037205440af84870026097c327801107f205cc1ea80d10092259c25e863102f2178a4b3c48708fa05c4189897d059e30540014597805e05440af825f03720fe40b983d5171609741bd4509922a286a271c763102625143ce41b9864628920a8c32302e600bc1898017037205442728ae30c0a33cc304861a82a306e40a8848708fa00bc00b85970c9e08b427185091971138e00b802f0b2e193c0b9871b079206e4271827302a205cc00b83d5019e351c0da8607008e01142c142bb8ffa0cec3f141b982a2121c23e832302e600bc18983d704d612cc0dc84e5152200d4679825d07aa0374066803f19722c8467d83ed045a045448c85cb19f22cbc5208ca118e2281c4b38d4b0576171c3fe42bb8576105435a88fe92cf31c440e880f0fca1f3c3a182bb0676043c4b341b982a200bc0dc859789c609cc0108323199e33aa271c4f102a305cc00b84e115e6121c1918173005e0c4c2718cf3027a09741ea80dd019a00fc5468151045a24642cf859712f63052546c48716410546191802f0626138c679817307aa037423e803f197212cc667886519fe24fc0a848938b821e2243bc761027e1e6a38bc5c10f150c8e0b9801706462bcc38b8877005e0c4c507871782e60c8c00b8d070c0e1534579802f07d20d4413584b309ca09e46a38d2500aa06d40db8b17002a1b5c35886830d8619cc1c3833b051e1c5a191cd0702e600bc1898893155a2ae41f4832307e60fd42598ad300aa004412f826104e20f54068804b09d231ac2de8a8c95a700bc1898893141f0fcc5f98357002e283a449cd07005e0fa419183f317e60d440b9801708fa139413c8055004203ec38d80cf112631ac54cc5c11941224e1bc81b51a8d0c8e6838173005e0c4c2708aad15720c8c00884e7006a2a841f483f317e60d5c1fa8351002e12cc1ea8893141e2e2c06880ef16dd283e64f898b808206bc0bb898a9127341c0178313112503ee65c816107920bec07d815719aa08620a8c7df109e215c0a887ac92f705646534379805a00a41bc471b87aa03ec0ab81b7195107be5f98513079203ec0f7815685a3135c26f828a858b1384273828a82e7341c01783c7078a0c4c00b84b3141e05cc216842b085e1c6c4bd82d1058a139426f8377166a266c27480cb18b206b4327497b8e3605cc215842d0836341c507802f078a103c18983d709660a2c23e84d709d2352c51b88ff0d6a1ae43458681100e33c44a1876110021e6c09f897a946f1dbc42587a9027e319a38dc02f07e60d446838173085a106c585470d98fa21720b9cd07005e0c4c0b9870d0c9e18242f1822d1a6200440098261059d1c4e3ff85c50efd1c363868c59005e0c4c00b8d0702e62b8c386840d01d2039c23e84871a8e) (ReplayFast.packedGroup 6 0x24e60b58d07127202724bac8110b8a1e022c9c7870a321e2a2b0cb9d0f0d06ee33a816b1a0e02744ca86090c0a067427381bb0ac200d42c983f707f209345c980f301f225d404485d101520ef24bac0111a260f5233ac16b1a0e02743048a5d177a2fe22d0c3f70c9e269c0c285e2813b341c0b5809d0b4218541f6892f0bc223242d1c0db079d16860b58d07013a13942828d570b961c14538450594e2139427080cb096605242828d4b03820b643b588310fae19d40d385a28383166450481c10d6a23fc4e285a0829314ac0a448ad8e0a34642ee8cea8e0b246468e89a68dcf1d9c38287d28cb31d74554877a813b29c404e8d3e893718541f6892f0bc2269c1858cd4839f2a345de86151482073c3f5884718aa25bc40841cf9482273c40e87f7101620ec3d7826f051e0cec4ba86e70cb222b40e7849a939f155c49387b70f66273c3dd49278aae271435a868b0b86249a546ca5d122b20142e18840867f170c40542cb882a2dea04ecd0702d62974276809d067e245416583a517b20dcc1318327060200ec1fb8b8b079d0cfe30a83b5125e0cfc4d34a31834e14644ec409d9a0e05ac52e809d177a185448acce5110e12cc48a8a310ec2170c3b44a319a76170c69349158fc21f3c3cb875d1462245420a8c7a94bb184c620864f181d05ae0b58d3e91f31e343c2877d13f6326c3c541ed94ba07540f6873891d7266c0048c9282d705ac53846dd801219da34ac3cf079a2d2467c40d187aa1b7403480d1089f012c6424353862e152a0b5cd0718d23504065816b194631a45f98d410196341c09a8a5507e213946ae843d092e350c2598be100f2113c2338a8d09220ad428b8a2d05c231746a888eb0a9e1a540e0c68b11f2138a0b5cd431a8231a406584971a0e13946ae8d610966323c64e8cbd087a0d4c512835f079a3304170804308ce16cc0e084911a9605ac6a885170d661a4c47543539a0e31a46a08d430196323c5f98be106a6353221ec46908792f8609a8c3517c212426b0c0cb13320522651c3591946172c302444f8086011c022844e97f32fe43024cbd8b32153c42c4c9d98ee28da647c3e907560d62634cb630c41262606e898897f3180464a8b78939b200c4e687e296c716fc65a49cd8ffa32743fc486f90a61dbc3d48cbd10dd1416520881718ee31a2123c1b116c505f63b787a903c21d3a0a4c465092212f409a8133178e0bec0a48973008905262c38bf882271f0c40b87f10f5220d412388fc813b13b468383a506e60a7415089cd0596323c38a85b317b202740a48cdf0a0a142c127819f022605f40bf81ca990700246414d439a0e139c6a18d5d09c2139c01a8a71125226e2606c763181a1f3a4dcc9b91abf1c1c3ae492980fe0ecc4944d5d873e355a4dcc9b903c232aa6adc11d005523f614788fc9aaf355c1ba4d598022027a6abc37316922f625d3cba70f25320664088469aab200c2ae880a9a9320f46a3c5bd109d23e634588f89a87341c698c4e118b134962e1881091f323e44034d1d8a7e0fdc2f04bd9879a2f641ea46918d221a62098c5410262124268cc64f0bb204d42484d1386560c02468c35f092e232446885e8916f004c45b81ee9a0720cc087874c8c1b0fb4306891c99ef27042f44a8d8096004417b80d107a9121e5468358813b0b2c243809d1335121e2438029059533b6197832b04d2011a2c1c04b0092160a4f7c57713dd2636032898d07aa0c241e74ceb8b6211fc0e24bf988ca2fe2674c3f517e6266452a81770a1d0a4e17d86dc80470a4c0114ce181e603f40574cd5862e0f32669c24b164a010a661c30907a9328e1e7835f01f2328a660c3cf19460d7a5fcc50f16261242305c2fb17f1158630585610c01320e005800d0ced24ae216892b198108e61e3823898b700441804af3837205c2495cc83059616d4579856f18b5249e40087f911f21f8a227c44f001a24aa2c9c6010b26249a660c42d190616d4579856f050e10b407e80f907aa0b2c1444ca784921514022412788e20bf40934991819e26442784ca58a1e16c410e44978072125a641c42d0c012fd61258cc5001a002436a45fd8bfa2fd41ea4c7d87e617942f0822b134e0c541858bc106bd319e16b83f918c307ac2f24c5186b60d645408c3e985f05842784c27819e011a612c2fd0089305617a8c0293db031c4f68b3c8b4334642d04bbd977a29aa5fcc6dd16452df606781b716f92f6e5f08bf2939b273454f433f87d60cfc22d4bb58b7a206a5aac1390242047c5aa4bab832a085a396c00d0e5924ee49d8ba5836e16ca1e2c64f078a0f1c5c64ba396661b525c6c22d02c232e42d8821a96fb01cc6174b71802611c46124b6f88e20bf436e4b6b858a2aea1f3c1b707ce2e8c0044b55967a0bd42894b3d835e2eac01f4b35819e06dc1f388cd043a10bc0b380088a8b11cc0da8544964b06dc1f34b2397e62aea243c47105fa121a0fbc1f70ed12c560048a7696170d0418c4b03934e17a2372c4710dc92b563278aba83ef07dc3a44ad382ee2d52077c0ef01af035c02b4a8d86be0ec45404a2580f20d7a507ca0f026a193c53e4a0f830614ac2328133134e0bd45e349cb8c9e17a2437c7c310de1ea24bdc421079d1a5e34b86b68c2f14d41f686170bc1259e1d8886885970dec1658374928318e45f98a9c8d9325cc341466792e6)) (q (ReplayFast.packedGroup 6 0x216222ac455165d235e1da85a78c32235a02dc5ad00b6169a47ccba107c123663aa89370f5d1ef6004800d0f792346307856f0c051f263cc81db0ebd1f062e8899707791ef600586d48f6f153c40141bb83d206ea0bfc61309c205fc2e647b5862206a23cac5eb19751cee28c89f08e4b0cd446844b9836e12e224dc3f309351be62998b8c84af0aac12b46a989821aa2364c4710df107fe2c481fe839f03440e746c7987a2362214c5710c22180420f846b0852180c080866509622d940ca8515196e0c2c5db42cf98060b3a33ac9ed007d19c62f588fe87cf033c1f3464d892a23e2314c38711f913ae12584ea8a130e4456b448787e6121a25cc5b113a5057e0d7815e89372b9c0894499801a3122223c46f192d105e5498c44870300f45f4434f835e279219cc46519d10cd668c8704859700f44c5429586ae351212bc46d04ad0a460098bd284df0f642234223870202f2110c579194d07fe24a8cbc804f009c5a041cf830e304a0bec38717e105560fc8508826311a4098411387e60d62084c46312d903861048d1681b7097c58e40d1830e1c92036c52b14c9008e20b81090891000604e8c691a2634ec00080db004629c45de81530e2a25246ab837d074e1a541eb85dd0bb20344070888702261ed43d8873b0f661ef4338810f04de0cec0d9806c822731a46898001013a34ec06d8a7102a6008c38a8bbd1292355c34a85dd0bb20344070888707ae05541d3837d02261a541eb8d57074e0df40be87d70fda20f4364874b04de0cec2d8810f00db01b41a7417d8aae1262089c8010ffa1f343a082bb0aae043c22688df12e103866348001013a34ec06d80231292355c1d3817c81a311c45a082fd16e216cc1fc80d081b718541f6849b125e178445f82d701b603842e683d108be0ed417d8082804731a4000809d004601440498d3b18d200046898155004602740288a71022607fc11084bf039d08863f584b9124d07fe3da87bb0f6e1ecc16587bc82272904089884a80a31194295848b16261232011c09d181e0274634800114e2054c0aa8d131a76315c48a80230f7e1eec3db87b10e761e542ab841513aa2f22011cc570a12008c65d8c790f4a1ad43358d108047315c4888c0d0aae271435c86810d6a19ac011873d195a1e5a011c60d0cd61a2c2ab841514d201441b286c7052a008c0ee81c18b861e8a0ddc1d30e710556689800118d202744058a7102a6170c423415388ca14ac507848c8003027433a85a30001024e4da883c8123090c4b8864d04410006689833518d206ec30a8d3b1a9616640e087bf0dc61c44397880110621f5c409884b15f231e442487a5138a0dfc35a86b30d7219ac324868114d20d9419c810d012602441e780b303fa07fc111815302aa18a452682910001070633a87c1152631a46898d3b037618546a587f103811f0604e8c691a76344c0dd86150cea352c4b48c5c8ceb0cd433a8c690376185469d8d13136e1f043e449b7981a344c69d8c69037618542848c8919761ad44888cab0cd618544db8cad83ba023c53487d298ef076c39a4675879e19d434a47c198ae1eec3db87c30e761e543e0841513aa2d72504cd110f4922e61858546866b31a40dd86151a76344c04e864f0bba176453883350b4622e465a8a090b8620f2504cd4b122a25a660781c1096a282219aca71037631a42ec85dd0c9e027419a88b9826a22e42464335837631a41eb86151a76344c19a8ce51a9616644e286b50d1605f465a8c71161231dc1c8839512d21d2263bcb09093312644d9c5c30fa912664e286b90d021ad434589b309312c262e1882e9367043c0f8844d06761da44b4c6d9051a0dcc1d288068933170c3a4433587ae18544378cad0b32315c4d98969181a271435c86810d6a1a2c33586e7082a29a4584805108920d9436383350046043c49b879680471d2c39c8749096a008c24c496998ae1ff43fc87cd0e82200c20a896916b926ce41a87db0e9e31dc4b4897090df0cfc42345af942e171c51e45a3874e174a29ac3ed093624bc2f081870b4608d2166c85f10961664437417f8c26246429a8cd50bc2119c327818302fe26cc16685ae9a7731a4693ca5d14e1344e634809d16c1335668e85350da5275e4eb87f899831fd46a985b5898a1dca144c6010c0a16d42b782888fe31fc426284bf0edd1fc63f884c10ebd328e2df8910963f04cc58f4c9d8626122a2eac5d51371326e0f0875c947726b451d4c9383b61d5a642c1d30f51035e22f80d707a131ee2e0873693c7278c3bb4c5588ca148c245848d19e604d40998bc698830ef42e94c05980a1f3a2cec1330b392c4e6798c8d1626144a607c3b90ba52fe630e85ce8c0f32543034a778da2076c53b4be187c21c9c5d0c1e916cd2e7630885ce96f71d240ee87d48bab0edc2ea4a5594aa1d3a554c0f100ad2a3630c85ce83af074c0eb873c94ab07743d44a09897e1faa144c3a5050e03e407e828907a924e641c85bd105d19d61d28ba08c1b1d1c0ee87a081b3060c01f408580c2036404241ed83ba1e920ddc09d0b9d05ae2628768813b341c0b5809d0d760fcc2e5835b079e0d6406c801705ae351204ec16b1a0e02740dd8609123906ee68381bb09c202740b586091232032c327818314aa2fe20ddc16b013a183433a8d07037613b449c8a3d077207b24e7c1d50eb9) (ReplayFast.packedGroup 6 0x98c362cab707a912f60b484bd035e1c5447b85b30e1e0d043228b35019e13a4466842f00122bac0b384f10452089c17a86c50a2112f625e89ae936f061400e499186e62d241e64959836e06d42cb8b16922f319c2b243c5836a06dc45882fd078a0b5c2ec8abc878b049c1e28962897b245c30e8169112223dc0db81b508ca296c1d380350b9a22c406582fd04d212f40b8899901c6031c07383d506e202aa0b8c46512b205c41e9491785d611942958c03139617a22e4c17f197105c6063899882d334cc0b88a7102d2297462c45058fbe215c3d687730a9e12d20b4c1710b921414538816918b216860d7822b0c1217942d081c49203240465a416982e231640b481710b92141453881af045607145698b29047e22ac480c5c30db922ae3e687ff100a202c401873b0ec12266417883510661cec3b346dd907a21044238769098213ca33ac5990be9196e2e186dc89d3033c4c887c107a905a6538816914ba05c462c416982e217242828a71035e05a4110870f09d226dc32d89e50e52002453b465b8442002c66289ec89d318245de416982e217242828a7102d211c42398c59068306bc1158341185e07d4022804304a90d063278b530a6219d20b4c5c90a0a29c40b8834118b205a40d7822b1652086c06382d7038a2eb45aa43418b92141453881af068222640e28229044e0bd432d8645019e1b141ea8af709d122662e48505035e04e4569818503062eb410a47c185ea08a2362c54b06a6226232dc2fd0cb6152c1a9831516822a0c4fc84408cb70bf44ac84bd191a22ac5c14341835e08ac0e281af027206145d681f482e30d0448881708c4b10cc66941718b92141453881630a5a240431286c509ca196c3398469035e30d40e28071044e05c420785bf19a118962e4850514e20d0429681630c4a20043e6880510061e6c4f787610a9e29ba362c5c90a0a29c40b1867308d2119c2e48505035e30d40e28b210ba601c411383bd02e209f448b849306222b42312c90108d217242828a71068214b40b186730c4a221a339c46908ce295c00a86bd0d8a19cc36887c10d0518961bf81350b9214140d780cf02e2057c2078433038601ac04680a306ce2a4c33686250b7e27ca480c5c90a0a2efc5384877807600e42a447c18a9e146c537465b900220144e688088c5323b43e5449f87c62582221c039026a110a1a0c49f14e2196c3e084e10b9214140b18b1f10ee00f431484670ba60ef413e834115a2245c0b8802c8c5314dc245862915cd21de0d782291642071c09a808502bd18a629b8ad6893f196c31488010ffa1f3440588030f36240435a868b152621dc3f1828f093d2b9e183827706262e8a314c5c90a0a29c40b186290b7e2192314c7c10b92141453884e10cb6058c2e98a9306fa18a42df88388c53105457486290b7e213a314c4150c521f643ae8ae70f9518a612286290b7e1fd2574c7a70f4a1d643cc8ae78aba131451c4ad789160c1c13b8313166616fc36247c18cb617242828a7102c61f02544c1a713b129be2608a698d52222e34389348f83222c30e87c09117187452d8c6b0b7e20044e688048cb729c42e485050a5b06bc47b42eb88ca14b417a8c8d09d2256445582eb07aa033c32d44dd835e08a459081c7026a01ec01f4163835e1c1411589f114ca058c2ec84dd0389058e1158b53119214fc2a080c7167a10941a7816311160952532c4650a56137424880170919272e327816119722eb40bfc3c9043103ee2a6817f13e2272c42f859908ca14ac07d49cb93e205fc2a684770a9e155c0ff88fd08ca03ee07d850d0a1e33cc0b0816907f917f623289cb13a610c42bb829305f618040a085fd0a29272e1108af513da2d9a07dc52b08ca27c4272806d091609cc13e80fb1806272a52fc15702d9293620a8bc88e3b0a3c38e491589c22452507c433049618124f7c8090a2e146c4018465044227bc4da89ed0f7927c630489191a3a300a12cc6b50d3a19f422585f504b2163a476c54f06762b6c25f88ec8acb17842b285e2844308840db80cf15d127b606681e513c91b761248cc50496003436e49e5809210cc4de8cd293a709241258b66937b0bf40a842218af2059c110847113770bf428a49b788622bd417d857710e20f540dc8353042214424dac24917e926960dc83529267012406683cf07aa0c244fb81b9081a086c07383e712660c04009816c92670bf40b480428bef2ed4408415b82b61eb2292cce50a4a17dc63486150e09175630c84e10ba923fe1da86de8bef024c2928001083e103c65a8c5914ba0fb430a8a6b1a96166469281550bee1ad433582230b861fac1da85d08c2f16f43ea45258ef6000420f87930486103c4d78cfb07da185430b88ff0a4a17dc35a868b13f60ed452f45258f262e9c2928a6e8a0b1414659491588ca2a22488c60f133916be39481dd07c1141669f8ce51a66221c4d68001196a244449985af122a0554207898b0a0a054c62e8d4b08c218a435a868b100e35444cb8a930e0d265e3ae86a90f2d262e65a896d8b862692499c911122a182451e870513ce26cc493c5c3137924464888d27124e24cc4b4c4e7181d24ce0aa85bf103620e443286290fe9249e2df8c8a9223170c48849158b7e1882488c9bb1265227e43b889e896b12d44e48687128923fe1f686150a56178247ec8470a56))))) (q (q (q (ReplayFast.packedGroup 6 0xb144cc8161175a32920b4c61507da24bc2b2822f18060c4444b845f08b62e541db8056826f05a400f842d000204dc1d2855906ea0a8414e8b730c12183c16c899b04922c940148c4d18b104de0b4801f085a04dc307892b0512173209bc169003e10b40008173026e316216cc04b111e092c4f68582850f012c4994173885a18244ca89170c0a283c5bc828306560b6209bc169003e10b400089f1189a1a540dc83fd026e10ac4f28286826f05a400f842d000227c434a81b907fa021c0b681370ce605cc4fb84f0885723dc57a820f11990ff64f8842d0492088459280870ce604da1f1c7910b7a1e1a191cd55100104de62685b3035e04dc24680cb07f9021e18b8548805300b4014837a803f007c043816914e2297462c84e10646168c638834b19463302191c4e10696315200fc087003e139c4a4816883572eac10d40af86ea0dcc04c829d0042133c458401f8646322404383bb003e0c8c05781af0b6615fc1f1842b081e04ac35a86b90d161a0430b81ab0f9110ae0b4893b035e16cc215847502421a32215c26704ca0b621f1c57f08ce11a40b9840f02561ad435c868b0d020f8c3eb87970f961d742628ac887c710ac0d5c1ab07c620044018761087a1e6a0d5c8310ece13140d543e382a60f8c25e8449021e340c3a5843d0e7105ce234846702d227bc016817288571ac4215840f13dd15fe42787df0ee61fd450f88570f5a13144a282451a11007e1918169010e0eec00f8a268a471f0428844bd8eb22cdc39a442b8fd2186c3cc873f02a62cda191c169010e0eec1d38d310ba502be50e8323015e19644f1824503761e243ab877d174e1e2c09f84c50bde24fc47940af810e0eec1918a230856103c09586b50d161c5c2e080af0f121d5c3be843d898a2922215c169074e00d41b983751692026c1ea80c713ba045405843bb8c26159455283f910e90c8e4488087077605a41278035087a10ac21783a7049e174c2e888eb0b36059c1918631167e22c404c8376887b05a41d3869506e60dd40dc8b490132026c61d802907aa11c406388c28777184c48b42d999f20f52127c1b5150904ae09582d90be106861b9837513960a844e4415382a61f8c1ca873e82a70e441cc874082930dcc1ba8b490d89007e23289150a4633cc1918d3907aa0f4c673801e815f1eb42e08776810f352c0a480af010e00042078c5d034231c20a4cd4b02d231741a580af18e202bc0b480870002103c25e86b50d6e25e45388247100e285c35c86810d16155c0a980cb029218742e8836d049e2d8c3e3424f88ca1b942d986670366165a0a4c0cb02923544383899682a7285c2e985cf06fa18740a982cf19e2265c19d844b15da043c39a40af9a96021c000840f015e317469f81a192da0eec44f87fe815f2a4c6a58169015e13b42d140af810e000420784bd0d6a201c35b89790d16285c01a891b02d20e9c127842f14e2174430e85d3019610f40a488ad059a15fc2cc8cf10676162c2c78517034217a4581823304620c6408a88b70162337c05744bd8e4223c456185f4859f24943ec41e98f662bb43ad408782d212f4043890106fa0e9c1d28cfd18b207a40d7843d0b6619cc4f7840f08c21ad435b86b90d1625e43408a1719fe313c5648cf119fa285c67f8c4f146e253c4fc810f1002200c15d82ce942f1fc4425876b09a61fb24fcca3719fe0f8c52b49ef82d22bcc34a41e9942e07a42df87de83d32e0467181e918f527460b6821893932adc498c3d517320f3a480cd4d010f12f40438900924b20cc6818a47089523f63ea882f108220fc3a487eb021e0cec16748df848a1a920e0c1c10f350b761e6833307ee0d0a130c2db04c20b7236fc1f10ed91b0e485882f108220fc3f5876912621abc57646a59a12249233ac6dd01f60dbc564459390961dac28c89c886df074c64941638b8a1e4a07dc5c50eed022e2c9878c810f03ec043846908ce16c40b184bd02d20df41d383a50cea022c1fb83f90c9e007c60188c9123213c42e581770925022e0678889166610ac1b7830100d600ec04546758d7a1b0c00a86bf0da21a0c023804500861a943588287021e0cec20782cf8896237c4e840fb810e11a42338163097a05a445880cf01f6103c16785d309662874595870715910b3e2338469116202641a58c4281f70dcc1ba898d064e0f52043c163142e05a42d981b7036a058c25e80fb074e0e9404382cf085e045c4ac8ce70cea23241fc89ee8ceb103c0a583d70c9e0f1c0d6823f14a619d453486b90fe21a04418884b12861fb2167c3a50d2a0fdc16789190b96292c654813d07aa097467c40fb82d216cc0db81b502c612f445889f9081e10ac67380fb07ae193c1e381ad11fa08fc36f85d30966294c534c6750d6a1ae4345868119e22db45648ad114af250c69b87ec91fb05a425e81630b6606d40db89f9081e10ac52b80fb8b6606dc0da88b102c611dc0a585171192031c1e989a1149612cc53788510fc2217c3d7877511fa03ec5344a6f8b3229bc5648a7715a332143c64ac98fae1d7463f87d894ef2f2435b8979126a074c3ab4a6f8f4e1e5c3d48a890eb1295e0b485b3036e06d40b189f907f2022456484168297052c2f482f1180527e6458837306ea272c131809b079a0f541fc89dd022a105a4f7c22f1601273624585e904ee300a4e5c37306ea) (q (ReplayFast.packedGroup 6 0x33e2044c0010112032c2d8846d08de011c0678b251112055c32740cb811201340258057000207bc26f82a3120e0c9424c80cb164a0a6c009834700650a6e5c1829a819712640008089009a07bc26f80cb00d90b7617b87a683df022402b8001093212f41458b2503de0aa401684b918e907be02b828b000212f4026804b01ae07bc5c182688517000425e804d00960fdc14585b3036a06dc25c8ced055207bc16e44bd8d420fac4d244998112000424c80d7009a012c0f783cc894f170c3bf4499911215cc5a08545008d0f26592822f160e0034005802d0791022602b808918b1066e25684a9033616121e4cc291a010cde1578d010aea1ef4150c5bf16ed022602b80010112067e235817f07ee2594193417f800222241934089800205fc1f585b30972022426f80ab853e0a42044c17f07d6000432785b3097206d41fc83f712ca015c60184bd011200d414582a105d6129c252826302a20f540248159188e04540cf81810bc6172c055889085d7193c1f58269079206b40b742a182fe0fac000864f0b6612e402b833707ee300c25e82eb0522054414684990956153438989b30542221a24cc159031a1a9c0c443b78aa2200a19fca6710750a86520897503820a8419f827c82ff00041db849909be05fa274c4ab028a048c5f288da89330edc01a8889000216cc48e83cf02fe06bc2e580c7188e0224056889088bb294c2a88a0687d70fdc601864f07f20b5c0b085c885431054150417f8b660f341e7817f09710ede2d98ad5112a14cc2f4432788de11b436a85c30ced0bae3278263079212a40d6858484fb09f43c342a191f6293213ec5c70ffd09ce5c387ee84cb0b5c4b1417f84c6033409ec4ad167612a202bc00108c6135c02b8c4d0b6606dc0148c2b0521015e00084d700ae2fe209bc0131682341202bc00109ae118c02b806d025e013406583cc825f0cac19384a881970fdc60189da80db12ac19784ac80af000426b846300ae032c532806c8197135c23180cb0c9e0c7c13980d7897216ca065c3cf018e232424580cb0bd101b648b852b00da035c2ee86db02fe144a06bc52b14fa122c065c27d1805015e00084d700ae000426b846307ee193c2d9831f027a335c148405788c622241e780c71192123424589cd19ae356c25640558b86320a000c13700ae107c000816918b2032c02b8137083e0004571824b0492184430088a902e20cac192805501ad032e09b8057083e000457186110c02032c1db812f06560f54067820f0a4a16ca097c24b04922f82065c41f15c6184430085cd019604bc1958c4d07aa033c2928cec825f092c124872713a6074c39440ed864e0b52041c03d07d62aea02bc13700ae106c00083a306ea2e7c0b482eb010606bc2d98265025e0a8422e862101da06bc2d9871509d2191222ec5b311ee2634339412f826e106c00081af173e0e8c4c88b4907d60b141ea8229019e0714097802c85d70e8c4394083826e015c20d800102d233ea02bc13700ae020a0a0c3ef0ea5015e09b8057076a169c09b857f0b5e05042ac82eb01da0c42175c61507da08ac2f24141826e0e141758499028211742a5414187d60bd45ca8b3315d609540a081950c8a11c428a449985d606bc2cb847308e2191406784e9083a108424c8aeb032a148c0d542eb88ca0bac2cb852f058a2cf40b38503172a09522d7c57f0ab212f41158c588b37130449a4311909e219442e87df0ee61eb442b8311127e1aa22cbccb7175a09541628421157515fe4d78559826e23fc02b452d8f9e1e5c578873c8a4b119c2348046885706dc4774057826e015c041416b921205ac3f5405780ae04dc55f842b18b103be1db80ee897b06bc23e821482d705ac41e447d95a6071222ec185164111560098a4a885704dc2ea805680ab0fac02a82c482e32d9c39481db162904462d78b6680af04dc02b8083935a149202bc13700ae0fb462c813700ae0fb4088405782e210ac02b808301db16f436e405780ae103c21580ed02e204dc30a85e50456285c33a442b82e204dc62c83858c2a245a076c8510fee217c25f80ec82e3015c207842b02e226045668599197e1ad4335868b142e28dc27183851a1628244b78d3682e314b40b8442b826e015c21083b7006a11542e8417191ee093c0b881b705fa34521fec31f09160c2c01f43ef8b7a1d22088c13707d60b1402a8cfa8107206c427886510ba1fd43ef885707fa1eb202bc13702d2316409b805707d60fbc088842b04aa01344b2823f02d2313422e808288eb16642f7442b826e0fbc0b48b25189a10ac22ec467087b32642d942f783a61e2a041c6bd0d62005434186d70d7e0a3c25f86a480af0fbc6268d05079e031c1e68889022204dc052842b08ce0bdc178847d0b66020c18f81af15ba277401a8057076e02b2215c6bd0d62005434186d70da21afc36583fd851e12fc46f43ef826e05a423283fd07de0b144cc8cb902c22eb462682fb07920bf46528b25008a161a1fec137168222242328c73079e2aec62688f7042614bc5a2431f891e06142454111826e05a40888c58862316643664289819a25ea088c111137108be0b980cd164a079402141738092012c4de4111826e0edc0888173006a338409b8111019a05a45928673076e00d41e785b307de06bc18f4173809601242c380cd08ca0bac041845d07de) (ReplayFast.packedGroup 6 0x2ecc00640578af60aa4254401d802a0004308841f15c623944da801d09ae196a00ecb9d002b000400e805708da11bc2358015019a04040c44015802a0eec00080570133118c62c40158002032c02b8463002a0c9c067846b08de16c400e8191009a08ec0d5800109be015c2318327094611ac00e840f18b208ac601822d03260674599823f112e172c1bb809914a6065c45589b301f6074c253419d8002137c02b8463064e10ac0a780cf0b62055c251846b08da0074207819316660b8418088b9033e15942e583770132294c0cb819d14c2117468f419d8e2626cc07d8d1f048a17bc34b84fa832f1f5407386c28327193c4fb4015803a107400080cb0966015c2d8840f002a033c00481ab0002015c2318c590c2a0fb4601818d912e2cca00ac46308de11b455a8bdf002a1afc33b8a310da1032e00e80cb031a0cb4220836d0ba50636000805708d611bc23685b1003a06340268047019e064612a81688197000402b846b08de11b400e841b083a032c157818d831a19940ce84ae831b063446d84af008a064c215418d99b2065c21580448313012402181b702d10606569821a80af015c1dd843c82970d943ce40e1865a0cc4254405780020a6c000843d174a015c00e840f177e03840248421085e03340808043031216140c08ae509ae137c146826315060fdc6018005029e052c437418987d623520c0c43d00ae038400080490b0a051c255414b948219c413e86b50d6619743358693029606042a884f8830308bc401414b86ca205a070c0010b662e9400e818101c20e1448b84410b960f12070c001003a2e942d9818109de33d407084411856095c1c6814b035a086432781891805052e0008ba5078e0f2c0a58269062a0b42070c61507da24bc60180e103130bc41e94181805605bc09e861507da098c49780e107a505be2208c2b027905a652f821c81df097452540d78326065c2554057803a00040268aab16b216ca00ec00100ae11ac231801d02d211bc23680d70052191206bc01d02d2000402b846f08da012c026804704aa2c9202bc01d0002015c06b84db0c3215a419e812f0b5a16940c082c508be116c07783d082b30edc40240d78106000402b801d02b205a40b784d70a86005c0bf80d682df000402b804d028e01b20acc2fb0ae60a4c16283cc80af0074000805709b62a320a8c1610a52143a02bc083003a05a400080570277135c62c405780ae00740b48001033600a401682a304ba098c162815107aa04ec18f801d02d2150c00084ab03220b140ac8bbf19ba01240b7413b82b201245df818d1496150c09d818902df03842d940e794c6211a065c3b50ba5015e02b8083836a31d400040578002032c26b801d02d2020c5b58bbf00ae039c4448c2f0012034458340e781ce15d439385c116ed039e37b82fd0de9032e00e81690002020c5b5805705062c941e4802b0a5e0bf400685750de9015e0b98ba500850076000801d0776015c237846b047a033c444802907aa06e402682ed019500a606780291111015e000801d09b6015c0b7829918c6000400e84db02de06d41dd805701ce0a0a0f7c9f7079d067e01d89f482df000400e84db02de15a409784a907aa0aa4613416f803a0eec02b800109b60a0c06680e707aa06dc02182630521048e0dc80cb881a05b407484f081131544132401d80ae2ea4000801d08d6032c04480cf0053330c4b2401d824600040b784d70052067c0da801300022efc0738a15003a00f40dc892c833f00040b784d70052048c0da8001177e039c0058a15136e2c1a0b7c12317f1039e5df89328053015c687800100ae067c014819d07aa0f3c184830104c607bc0b740298002137c26b812300ae039c06680cf042200a45a089a50c61039e00084df09ae048c02b83d5079e0c2417e89a5081a32dc07383e7008600a60148336833f048c02b80010506067c0cd80cd00022efc14383d504c612e20cfc0cd033d0a0e09e8665050612aa0cfc001177e0f3c1ea89f706120bf4206802b01ce06dc0d583e6824700040918463033d048e02b80010536048a0cec19d0b09099627b86970bdd048e5d285b3041e0f3c1ea83f9024613bc131816f033a07be0cc84b0824708341328bdd00862baa02bc00100ae136c1dd8b25024607bc481828b053706d463a412380ae0eec592800109b608f4091856909520aa42678046847b11b423784630c89048e1dd8b250002136c1458013036a0a6400580cd02ae085c10e811f024612b4157823d01d20f3a11ec23d12d21a32145c3bb164a000426d829b00560a8c145826302a20f542b580c7095610340c68317061e16a2015c02b005a12b2151c3cd079e033409e826300590a6e59283c90abe149c37b80c711810a2e1dd81b90002136c25684a90ad62cec0b680cd177e09ce4fb8218845f20cc4298273107d05fe15486aa81970004231832681130004231817e80af000404480cb164a015c02582ad06e60dec1d3809e80af000404480cb164a07bc02b8b830536269411784cf037213bc615826906121034027838d02d908be592822f160e0034005802881970004044829b00ae0fdc60180cb055a0dcc1bd83a5130e07bc14540cb87ee032c235896503dd032e32783f707d616cc4b281b50972032c615871b05d50a6e44483cf019607be236846f0051032e2d981b51856))) (q (q (ReplayFast.packedGroup 6 0x60c246401d803a341a0f3c5e10bca31f44e08aae83a7234c58d8cf7114106b60ec885510b6210c28c81ac836b270c2f241ad8fe6206442a883710b623b442641938d22162a0c5c463025e2684245887707f90446236846f008502be0ec8c1680d3120c00b402988c609e462685b3036e00aa010c3f306bd007600e86e900410076010801d085a0e7c4538ab9055a0aac014806311022a7c538406397b20c04498803b171500a6010842d15720aac156839f053602bc01488b0803b0084034846b0ae202bc0318431086600745b28cd7071a28bc143850e80c715c42358c39032e009c1578b0d088e0664572401d80d202bc01088810ae211ac21884330de600745b2835f1782018c61240af804222042b8846b049e08840db82f70dee00344de4083886210cc0c940698042020c057846309ae2d5c13c85b306a230fc034802b024a01b466b84ac815f020c010818b154204441a88355150602bc1e6843119ae06d42e786bb035906d600e86090b9604f42d886ed193d02be0418aa10042062c088835107660a6c682887119ae02ba088c5d10ba618240d640af80420a6c5508351166604442be8249008a0e0c2e5870a810700840c58083015e118c26b831f0916173c5f9860906be15241858bc08343098c385419d855e12a20cbc57b0c0d062e307896a815f02bc4488a270c1231f2076c6170fbd020e010829b0106118c26b8bbf1495020e057808300420a6c0768bbf0dde11b4022811081db0084088824901da3022088c433086204420a4c5671139020e010829b01062efc377846d17be34b46184083810603b63048c9e8107008404181b5141e320c2e28726815f0ecc1178113193d02762c685610b8a3332006c43108660032010c2730c1e1824308809d00421f7c41c819701da10b41cf8ab9051a05240d080af04f9052642e884f10ae153c3fa84bf12a61a2c0a440ed84e6182404e8021032e183c308818b075e03b413e41978442093c0ce82f716ed062e13986090c22008441c860f10ba1fd442784bf0fbe27cc42b868b0a9e052634e8aed0ee5008604e82730c1e18240c5842d073e229c16c819700420684057822f193d008604e818b085a229c13986090c1e0b640cb8ab9051a0e7c3088149169208bc5be8c9f189a00844588a1709d6256c2a68622832f088412782f71335062e04e82730c1e1844193818b075e03b6272827f14ea0adc2188525019e0f5418280ec831702741938c4d04e618240c5822111ee17f40ce82f7035e1ca40e9819683170c9c139860f0c220b1419b823d0316079a19ec84b142e264c3b5418b84e6183c3088327066e08f40c582c4866f027462682730c1e18240d7822f0b66119c3128673014618ea193c6170e0e08bc192c36f061f03ec3d142fb8d0e166a17bc4310aee0bec30583d508e2309a0cbc19d0442065c3938471086215dc3054115822a037c5f5419d809627920c5c1d30315065e11086250d5a1c9c067819c83171e843cc81970f3902760c5809d05db26e4175c3b30ba50b561d785d28317062c1178c65045e28ea168c07306b908be1d98b2d00fe2f6c1d98869002e174a0cbc7a9178a23b43d3418b84e617e4216840f0c1e1824308818b144e11943798a8b045e1f5c3ed873d0fa61f3c3cb87cb07160a3c502866d0cbe065c3ae422f84e6184430682730c1e10b452a8609081e17e40c58a2708ca1bcc545822f03ba043c3cc879d06760e3c225867d0cd60af2117cc770e71062e218842d081e09cc30786090c22062c11742c58fb61f6428d81ee856f0ebc545827f14ea0fc415b81a905a908be13986090c1e0a820c5cb8f031608ba151c54f1a7d062e1d784e51516062c1f881a8854334f413ec52104fa213a14cc57902e10a4e55082870a210a2e1d989b8850f2a842ef851484fb2174282884483df1f6c0f787d8849b09342ff80f907aa24c4008801304ce25f2139ca21137109864fe811284af0fcc63e85e513fa282c1af423d8c9a1e22117ccd118ba354428d870703df1f5c3e986290f9d06d621888e4835b150c00b419d8862232a0cbc38b09821c720c9c2af0279048e30a85cc81af185429a40cb825e098c09e40578a5a1f3200cc001002a0064219824b141e30e45718609053603341258433009205a40d783cf03de06e44e8401d8026002c157857d13fd006600a80570002006426b843103220924604860918b1006600a80570862000400e801900120924604842b0c12026406b401d88de06d40058cc50afa13a200cc01500ae10c4000801908c600ac09e8bbf01dd006600a80570862000400c8609032209246044019803a005402b842d003202942188001032215f412480450e1611b413180d7177e00d409180cb1881048e13983d28197031c4ee8aca8033005402b8431085a103c00e800102460034015802d0032098406583b90b4223e435641238afa011414f870a8197308c00687290e5a1ef45b38b7706fe127c015802d00320f841dc826080af007400080cb00ae0a6c00084d7003a032c00a8083024611b425086d5008e26541504123803a032c00080150106048c0c8c0550f79048e00a80010af6011c0bf89951705032e00080150106003c067888900120f542bd82fb05da2654091408384922eca02bc083002a000402b846d08c61b54022804700a9015e01580570506) (ReplayFast.packedGroup 6 0x7de0f8876483e7203c40d83dd1019051e0a3859083cf32a466383cc828f0a2c0a341df835e16cc63a846d0da105fe3cf874503ba1f420aac5a31371052e1ec8960828f00343198c5880570abc60f804d005504163cd87f91016275c3fd8aff116617ba057ca1b02aa2b0a02dca010f5901663cf82450fa100ae2b48058801b003426d8b1e801b00ac02d82ab0056016c12e800d0b21016e26d81de801b25ac30c84db0056079c05783bd1482183c309801108c6122c0ef80350a7214dc2ca828d00f6137402d8147009208ec05280a9020a00340bf8a1103e619ac0a58885089219e445d889b19f907ce33e86b50892226c41d41e7853e077a057c96b0c32183c015846309b6110c0848279007e122c37e8081092e02bc2ca837d073e0ecc1af8a11145e0f5c068828d010e226c35a86b90cd61a041b281e38e86203c4a387ce83bf118c57080988057136c231802b03b3118c4b941b982ae2dfc10b41b58f42104c3cf409f813e03fc1b9419786ee0dcc07f8196833306645ea41ad938a2b0c2f741a5873e2ac44534199809603fc1a48ab8832f2f5404f835b002210141424193811e0e2c57d419187660b420c7c3ab0245062e1468a2e82ff0f7c415883907b220220a9c1530fd20e5c3a3416f958a01fc2ee89a704f60d820aec263025e0c020a4c3130811050e2d88268827710ec0048440815f020454d87af01ae02ba08dc0810076269c0e340d7806a032e04083b317da02c200fc01f08c6135c4878335026616cc4b98c190522098c0bf83cd150605ba05ac6150bc6178420089a6815f1f840ee8754810f06bc0e38b210102061401f405590f616542f4403788ca14ac0288037065e12942c38b49191900de232850d0a1e098c6798491186e1b6a013c4651332124409a8133178e0c2401f401d881e002400e802710aa218c3d5885b109a32fc14386b4804f07cc013801d03c6103c043841b0b7216ec01b8cbf0d6a1a2c66583ed083630f402a83a908a630b424089fb00d32d4c24d40378012214440e880b03fe130c1d487f6804f00742078009077e0e2401386eb0e321cc442a88630f56216c2fd87dd108621342a78519197e1a945a789d901121acc35b8143034a0c7412d86490d2625e427c858b06060ba433186430c5600dc08d80b5044a271a013c01d1922219c03483ed004e24ec05781b508a633bc2db8b2d03ed02be0898021185a0eb463e8a0b125d01a669180090c3e0fcc0138c7d04fa17940da8c030226008444b8bcb035a0e84540401d992201a400e40878012187c38281d880d332cc2318d2300ab002461e83f30c3e114c616849b050230fc03480c70441007600e815c804f002424d802708a6187a013c3f303cd007600e8cb1004e16dc2e287dd0f1e07743308750804f0154421401d9922002430f8c7d015d00260048d0715c6107c308801d0002009c00c8acf0852035c0a4813b18b2062c1ea4033826a1232013c57d0c01002e2318c3680130074004800b1a0e000400c8033187215c42358027019628bc5c98087186e0dd41d38890810f341c065801d0002135c0198571145e00640048c39004e063c157846b0956002c0a3811d121e0b0c2e940338012341c00e8001029200cc00c80cb09ae118c0c585b3079a0f544c4801d1a0e000401980cb09ae062c2318009079a0f540dc80870182327401f418f803a00640cb8000819700cc00e8c588067007468380010012182430280cb01f200cc26b8463123234741e780d10da500ce0048d070c12181406580f9031e007400089950ae2153447289850032002c48e836b049a0f5432782e1060a08c42f18517006606444d98b090b9e12cc2e18841107e1fac3b484f70d222bb20c8c803100a1ffc15b87e30992064c59340cb831e0074683800100121824472800b019606420c7c01d1a0e00243048001132a12942e74145819a24c204cc46309aa12a2041c7d70fda2bb43b54063821e1cfa016c4cb098e1dc2005c009003a341c0008019176615f40ca889d132a1804005802d08d60ab465b851509ae172c4d2830b0a960dd41e78039171500b668380090016007400080490afa00645d98199005a18044ca804d00c60dd42e580990505002e026801d1a0e00042be8009176606640248019005a002c4ca8c5880b7118c5d7405583be1f52016c01108da12c4006c2631721002e2318c0a80130074218843300b61ef40068009001600b4041800100aa032e26b84630279020e02d8433086226a45b384330862343202dc05b0b7e032a02dc05b1a0e00740008083160a18243104083803a00042358579086610c42168199032a0a0c586851509be2e6a02dc431003a020c2b78d070002234430784db0332063c46e84af00b60b1c489408385b20bdc00e80010afa10c421684d708c628bc04184ab028a292c66b82c316ad0bde4b680ca858b17143ea40cb803a32d2041c01d000215f400c8433086210b426b8463058a28bc141808319ae3024065848b063e18242d98877010e34a216cccb3003a348a162c46309b204f414f8c36857720bc2e28784856f0aec402422390621ff43f48223101d0ab6024804d187211ac141427d987a09f2143c68b0d521dc213ec3f318fa17842f2827d030e151a022c46d08de011213ec27b0616121c1e9427388ca0c7a11eca9d079d0886464803f0bd2)) (q (ReplayFast.packedGroup 6 0x2c7c3fb8775049a078c416801f04ba002a171ca3505870abc01182d10b120b0c0018d4b050e011c5bc8995020204ea16cc6150b9d0abe30a80b5055e08cc46442d198ba262c1688c6880bf3084008805f1a361b02168c2c70c262672163ccb50b7232ca06ec1b1036634ba001c0dd0a5629ac45a800301d2009a157c5e30bca150443e40338a8200ca14fc4c90b150a5e2698aec850f182430286030b060cc409d417988ca14ac45a85e101d200fc0c18179152109f657686af12e1096e29885e1112e0c4c1434249875622ba014c029149508ae2e985d109ce1872036c06d095a28cc66b845483f306bc10d41f786ca0da4208870083df0c4c1ae40ad876601fc05641e389a61f840d3881d067610441ec826f0cf619fc33789790b1e264c28b854d07820b8427a893d10b10766521817c838b086c10a80f904a9057e473815f0303092c124817082bf239c3028c09086e05c20a5c33b053d04f603b8d2e80df0ddc0378372824712342458135050200fa08dc08107fe0d6a088c7550aa21d32086c0e1027903062548ced0335024e3cf83d90f41021e06083d2810b2f0462583d280eb1f8400487d080e30eac2e840658746048a02ec5e50806247a026c7b71009011e64a860306621812021c31506b1008e11581af00e2263c0268181047e011c08d8023092a005403886130c12185402181af04560194042805f035616cc02e8255009627a46198375074a2cfa02ec4950296021a026c01500e2003c0238615035e017403a88f7009901d611581af021a01c2026c1af0456086c0af80390389008e00a80470c26182430a8043035e08ac2d9802300ba118c47b87d70e962144400883110461664087839507b2104c224867b0cf219bc45d83c30bea02cc0884023804606bc03885b3002a003c0238615008608ac0268065010a01d410d81c502be11ac04941c5807a05ec2048b5280cb06bc13e404d830201c400a80470c1218540d7822b12a20e7c1288ad304aa086c02680651671008e00a8071008e182430a8043035e08ac0118181047e263c043c81d101a203c5088c570ff20f640f18cdb0cf1008e038808700ba008c0ec87d680bb01c40d7822b131d008e11581af0086011c30a860900e200545088087038a017430981f9038e02144ab823f004507160ec8850810f011c30a8609002a28440388613008606bc115811b030208fc043883b105a1d541c5898f10160f644b087ae802b01c4008800f008e182400a817711122ccc51283411345060603881af04561094086c061038d021e508805d03f2021c011cc570046207c3a387a113aa2bf2011c023017f07dc3a24087835e263a011cafd0d6a1acc35c866b0cde1a041b283670046275c3cd4023821a0f64137802307860f04224831b017e096c08786410e9e195445e829680e3010c0d7822b010e01c40e281c7010a06020a5cc6f1422315c44381ef0f5e202c416814b0ea907be49387fb100a1e6c4eb8557021501c60d7822b038e01c45a985410a5608ac0438043010a091c0af408780e22d4c11581ef0a7e021a0f7c1ef035e08ac23e41ef808e01c45a986090c2a06bc1158b29043603e40e380870e460c2c18a83cd158e08ec12a41df8e96212c41888f50fd905961ac835b062a1602038c0470c12010c0d7822b02ee2c44038816510fd01c65878b42808f08ac2f28071008e00240bbc3f3002901c611585e30bca0c5c0d7800f161e247c01f834f00c20e02023c22b0bc6179418b81af162205ec587803e808706bc1158ac1038a071c00c807b00e2077c0bb803f0086178c18b85e4808706bc11581c700e20714560801900f6077c08f8d2f02ee00fc30a86090586010c5088047009205b416b82f308e214342a685ed035e08ac0e3807b1582006403881df038a047c0bb8609008e01240b682d71a5e11c401f8b530626012c30982f30a1a161c16385cb09160f5c30a8043142207bc15742c796ae2b4a023c1af01a606ac12a8956808706bc0e3807100f62b0400c83a7058e011c021843f06f10b1e0d785b3114a11c404d80d302bd077e0d7822b03bd0b0e3048d4a855f1fec2e1882083df1acc33781af045607141e180b30301046e157811b035e08ac0e281c70dde2b4c04081df980e2ca208dc6150c260abc1f98b530a2e06bc16382c302360ebc37782d703be07ba161c3f316a608ac1618112858f0fcc5a9822b158e0b0e18a8086856f25143cb42af8faa170c3e640dd835e08ac2f185e5116a23242a080dd140604cc0af40698ed61fb435186810fae01a442880090c12208c2f083d703e222f43a582ad9296204a034c699117621245ae8813055a208c00083f3073e01a44c842ad8fae1a6445d8b4b0f490a7e087839908990a1e2958465150d0a0e16b85e884fb08ac0e3410b95fe106451f40b988a2174205bc3b31915029e1478bbb0db102561ae8313135501be1b880ff02790096018833b07b2293c1e083c30cfa19fc17182e50c7e19744bc80250ca6195c31e81a30c4e042c05c806f016e029c0f08094834714740d14269873e032c03f8ade849b118c5178bd1095905e606880e908e21244189825f007e05e4289422584f20d7c06884908343105420887af00121e7a0cec64b0d7104be2de83670e92023c3d14111847e255a022c1a1008a04bc0ce404588de0444022804711b5) (ReplayFast.packedGroup 6 0xebc1f98c3f02922a8454183cd03a60fcc00a8295152a0ebc55083cd0d7618544d58a830276103c61f83b30b9602cc135801b029203842ef8b310bd2087c45f8c35025a347c00480af191219c43598649137e027c3e189c70f51027e35986490d6a1a1428c8479099207f43d9401b802a1aec30a83f3029200243ed87d90fc21f4c530801b052a30fc54a89ab0b960ebc3e787cb16ba0cec35a86b70d1625e464380070faa146414f400787e609e41408463146608842d98125018a001a00dc0150d76052400487e114c218543e987d90fb60fcc0898ac700420df41d983af0f9e2f0439e87cb16ba0b8419d86b50d6619743458693190e2b6c59387d508c61c940a7401587e60524004801502ee185404f87db0fb21f843e980fb031a1f3c5ae86b50d16043408980210766172c1d78a81003604dc64383d300763134231815d018104361f9809f002a1dec61f80c7036e0b1207dc3f3013e00543bd839f158e26ac3ae810d00fa06dc3ea81d501f5027e00a82dd0292027c00a8ad0821b0fcc628409f82ee185400a83f30292002404f839f07660434010823d150208ec1f284411762063400d8a0b026e00e410c8c4d02d906361f9800f031904de00d8a0b19ed04360bb809f075e172c1d9839f06fa04dc30a83f3002a05240048c3f018e033c06681b715420f34207823b0276336419681d7197e1ae4340810c83af0a6c3858d2e821b32840ef85c511f9027e0048015026e0fcc1ac8c3f018e06dc086809f0292171436e410d87e60d6461f80c7036e03340bb8615002a033c09b8009053634140f3840f08da29fc12e8517021a12cc0eb809f8eae027c3c341d79512296209bc01507e600243c9813706b230fc06381b70b8a211a09bc00902ee185441d83f3069a05241be839f0766172c1d7890d0eaa1fdc08781d710a20a6c09b41d7801205dc30a883b067600541f988ed15b6145c28c868f0bd2211c3408c03045a112c140840f128106f64298859102a21243f78a470b32105425f8aa704b106de14088c918a504de0c68d2f08da16cc042825d195204dc541810c810b34bc2368009004203041318084831b002406781b711120f9411d8441176205a20bbc00902ee006413085e50766300c0c68256835b112c4ae8936833b086c0d5816c832f2ffc43f8541156505fe27088a282f32da44e7415f8aee0a620a9c60902bd053e3eb846308ee29440a487db0eba00c426989b1057e09ac146848f16be292a0a4c00b13720ecc30985d081a30dcc1bb819701fe2f541ae40bb83ae1cda035c06b1a5d02d630181010c0101be1d284df054a21b4198806e813f171439d82450eed020e3b6851f0ed101ee3dd8243113101a6317814a80cb10444b0405f917a1a7c14b400b80160b1a02eca6b00ba034405a400b8016262a01bc19d07b5002e0058cb50b8e1d5c65a85c7001600dc3bb405784b605e201bccb50b8e002c53d40278c12296a012c28d03c5007e2088508801731a416880230016015c01284b309ae007c000803512960e9c30a8609006e017c53e80650292009a032c07b14f1017e232852b015e087c4d38d4b00be0bcc54f88f680bf1434289854d029e06b435986b70c9225e444381fb03d21ec2012c00b00ae009402f8463049a018e1558c3680bf002c02b85cf0c12008c0288065000200da02bc34b001500de1688589196a285c4438d4b0b3200dc1ec8056804b004c234859c803f091c00586cf0016135c00084e509660d8c011801f08ca119c23d847f19d630d466f821f1886172c2f083d7006e352c0238b3f06f6103c65a81530002008c1688d5100be1b8c388872f10621efc41180250d1634d405d405f85a235442a7888705a232d402f868f0d02250c40340258dc61cbc3d2874b0fda2124411876b14ae1944012405f85a2017c034808280bf0b4402f8d370f31017e1688cb5128619fc4bc8d5f052e0ada01bc5eb015e018a00fc00b09ae000427284b300460b442c485b3036634bc11186090b963224057801f02fe017c1eb8063006e027c1bb406385a2162465a859908ea1ad435b86b90d1625e43408887100e020c4a18063128a06d20bfc9a7037a176c0bf405f839a12142f4401f837e017c53e801e844706cc13b8223037e30842f24223839a088c11988c90bc109de24281bd0bc5088e0e689a701a205fe13b849080c70b4465a876b0eca1d7c20988e080af1ee43e887e704fa1d92019c6370781007e00f86e7082605fa00fc2d10b12166465a81530ada1adc35c89790d021b9c0bf808307b2238422480630f95002e00580571526007c15787cf0fa61f2c65a837f082a17ac01180af11d21ad43358365051a0b442e1896f0fae294458f824c8017007c2f58023015e0abc1688589196a002c000879514221ad435c866b0d0200cc2728a41057a088c403894307b22f0a019c2af003e17ac1688589004602bc3ca86b712f21ad4345866b0002284402b803315260144111859905a2162450b8807010628e4271403386fa174a005c057003e17ac157802305a2118c26b826d00662c7c5208051049a0a34161840f1422193c5ad800a8587226c35a86b70cd625e41b2880f0fca20543b18551052d015e00f8c0d00460abc37384150bd602bc47486b50cd61c1c02b41e38a9a28ba00fc2c309ae0abc1688cb505c6182441d8c891526)))) (q (q (ReplayFast.packedGroup 6 0x1d8a06ac0471a950216247811d149501a600a8154806300c40ea8c5c8063212401881a318ba153c637404798ba15442f58a6100621b7c0884031802a007e175800a802b005406a801f00d200c40388832806300542cc801f09be00d42228d2100f6291200fc01502b200542cc85eb09ae170c073401580d2153400a80c10c12265409680b5008e058c09d81bd1096325401189df0062007c2e280848063008c4ef81970b8a00c20dec04703460054060854d00d2182405a899502c604ec023812d192a008c4ef8c5d0a9e2e120b1c047034606f40b18c5c837b011c0348015034618243b5894b18d9068e3ed87d90a9e1f5a0b1c54f1a9d011e0348015008e0346304894b1371032e3f585c50ef9011e00a80c10a9a01a430480b5132a04ec02384d7061e135c1298069002a034406541078b8a1d5a068c6090b861714510877e819701a400a854d0c1202d44ca80c10276224430480478046011a026c1e10e85007e034854d132a103c0608007039a134419d801f1092208c3eb8813100209bc1ec867b0cfe19bc4bc83c109ea0cf200fc54f009a209400f8814810b137c2728031907a20fc2a78840802b0054005807100d1005642c885f03a6135c07384df0fee1dd42aa855300d2001c41687330de21c7c259833f0676170c4058015142220741c385c514da02443aa88d90cda19ac4bc867d0346032a00ac51902c60e7c3fb833b0eea00d4042875501a200c41cc828d057e197434e801481ab154462e40cb8732104406a810680d3032c060806914c21f82034cc5d00d2135c06580c1037a154416041bd8182039c2de8856819701a426b8c9f00d2135c0df80cb034f1dcc06bc5bd0ed1032e01a80cb108a170c404807b1915032e30b80cb03e20fba065c035001601ee1d980cb00f501a60df84b30b3206f462e81cd006a074c00480c109a20754424876b10461f5c28d83dd034e01a4449800b01ae1d2a0eac54f1aa1035e1d980d700f5074e0ff8850839b1fb42a787ee837f31746a884df054506f6427885d0a9e215a0dbc4d7145506360c681ab079e0f4c1948170831b03344464189826204d4467835d038e09e406e4131839204c40e640758822105403a417b84fe13941d782df05b60c840c64137800208bc4dc41318b62089406e411390fe08c4089411b88d20622089c40710fe232409a8113039616c406e82790921044e43f8135080e23241ab84910262062207bc33b0225018e53883a300c61742041cbd51ab20a141ae40638746020c0318b9f06ee109c2288bd50735018e1d185d30746020c07b8c2d06ba0e8c5eb804b026e018c27640f781062ab412e83fb061a037407b8423026e16ca07bc3a30236229c5548adc81070e8c53885d10b46002c5968bef00fe115c22883fb082e2ab455c405b81ca086202bc17b0431000e00180568023175c02d877300221f7a02dc08300b600443ea405b8106147c3ec801183b6016a007c01101ee003a008cc5f01ee00420d9c3ab15dd06c64ae8192835b1c5403c41a989a6264a029c3af00a5014626b8050834303742d9401f87b2007a0c8c4e1115d063613f87b503522a8c249803d17710626233807882ef06941ae415d8822257c0be40718c2a01c20a7c0dd039504de2518b3e825b182430141258bd6118205ec3630179044e1c581ac821b052414340d38192062203cc0791a5d030e0618d2e81930324697407380e634ba067c0cf1a5d01860308d2e80230044069400f801e034a07dc82b1072104440d40f188220cec45e844b07ba02c2070c81309821d8a059c43506e50286050800a816320e43ef810f0ea502b649189350f9502863708999016622441d9807d006a02c44cc80b311220ecc03e80e30159019e03380a081b31fa43f3873f0f321f2c062c3dd00cb0e2c03240bd9412342c1b380bd011e1cfa060c8a9137102ce47b81b1036634bc4cc800b010209e4145835c815f10645fe40ad86c2120c2e940a792b223da052c07d07ea0d6a04fc0cb007d024603f83b3006a032c4aa80ad01e2024404280a5125206cc1408ac501b20722042c0851295024605683b312aa03c40c88bef014902262f28407123d02161d38b2d04d2115c4aa407b80fe2b6203bc3af045501be50f85bd190101163bd82450f2500863d081a10f39006e03788e2802b1f8441d877512421fda003c00b029200241a683f3002a1aec30a800702262b1c010837d0766172c1d78bc105c201ec2f48517003623242a0808100ee2504207823b19b20114042885910be20ec48687f711da2142042c599197e1acc35c86930d0213dc167401b87e600540038021178201ec2f4830b02260ecc0a4801b1502027c09b401b8292001c08983af0766005435d85cb07e601ec2f4802117820c2c2a381851216145c170837d158e006c30a8009144a2c643848085015e352c44382cd011206f203dc00702260ecc1d783f3002a00845e086bb0b962b1c00d8615029200242ed8091092602cc5128b03037e0bc46978c751216352c638807b0dba0b343e480a71a6502ce1f98bc1150204dc45f809f87ca316a048c0e50306070c11a40078036005435d861507e605240048295187e2a544d580b30766172c1d7809f0502001c06089a70121030600483f3187e001c05982950bd212240e680919942352c3bc85990121027e00a8295152a) (q (ReplayFast.packedGroup 6 0x434304814900aa2de405a403581a2341a015c393005600d4509402b806a00ac26b8495064a29442e2877a810b1e2c2e2883e806b26e401a800b07260ecc6594035806a341a03cc07906b500d6015800b09ae137c01a8091144d00d62e8802b0016137c01a8615031502063c685c5034501b60838768805f0c3c5c485c516f500b63c185c5104100ae00582ed1a0d004e009800a801b0e4c659802b001a0b84005802d0027044c009802e80ab04ec0b882370c0900b6005800d0966063c0a4802b005a2e3c0bd80e50376046c3ae402d801612cc175402b801a12cc1c9800b0056305c0a482d5121500ae006802b0726210c00587dd0ee213343f9802d03e2259c3a8402d87260034015800b00aa00b442d82e110861dc426687f300da269c25984bb109a02ac1ab81c680ab003400582e1072600ac016885b10861dc426687f300da269c25d884d096617a4055800b0a7a21d404081cb02722d342378055095501b6202853b04f62c2a015c4b30ba6002c0a483af12150036006855b193e12cc00585d3075e05ac0a3890a801b02dc0068ccf0966002c015806d0762021a036c393001a1fcc05b8ccf001612cc3b884c5109a118c036848b04f20682036c00b005612cc1c9800d0fe61dc4269885b016e333c262884d08c6110c03f806d183a042401f8035091203ac1be808509ba1f12042c00b199e2fbc0d4881900fe0d7c0718497141a20dc3f987ab010a09043ee4085999e002c03f80850c8e18d434082b906c902160a680a9011a0742036c00b019a333a015ccc9001b002c06983b307560ebc05b8393017a352c00680fb00da00ac08d406d8ebe03fc3b7402b8012002c1d9839f07560ebc01584d301b21f92015c74f102e209c06287a8801b0024005839f075e1704259860f020200343ab877d098a1e24231806d0ace021404c8279005500361d9839f07560ebc00680f70ece1cd43b18765018a1d6207bc12101ee048c262873f133e03143cc41238e96208c06287a482031f2c3bd81230eb902f606980b705c202f40804123898a00343eb40bd801617041be83af07560e7c1d98d5f147a003409080f7082a02f433586b50bda04ac2a680a108ca143207bc0f70fd104863f284c51025046e3e584d30fb50406259800b075617ac5fc40ff89a6357a07dc7e90ece134c41a40f7898a20c2075c00b06ba1bf408d812081cb1d5c3be84d30f1902de25980b7109e03940758773098a1fd43ef8087170103ae1c98861016e213c00583af0b6a1fd2072c84509761dca05bc39310c2002c05b884501a60ebc3fa84cd0ee5034e25985d2816f0e4c430800b016e2d5a066c07f0261021e005827f06ba046c53a40138016044c464800b0102004a024c07d01d500be0058b030502002c089835906be020408d8123092204d409981c3007e01e42f38319145a167c164845906420d12009c01309120d7a00ec0cf01f5004e040814e800b012406680870026001400e81af02d204041ea82670b65007600280870026033401785d707e6001c54183cf01f60bc400e80e5180614f42f4402f805e327a002c08702e60bf42388a8317e6058465c81870009021e0668087079e0fcc01786390012256406981610312089c64f408781a6256408080ff0472021c54140d392b2033402581450202087409480d2810f033410b815705ea0794043803e805f00bc68340e5802601245f9816d15060d7c00282f118062dfa017c0cd009231340178bf30c722a0c080805706be03dc17882fd007e05b4072800481ef313405380d280af09e40538c3e805f0334017827912b2029c1b58156805f313406680f702ae16c40d7802f0922061c02b40f7801203dc066804b020209441e781bd07e6135c27284e1089e0ce40a2831108ce2efc54c41bd80960c7c1398467028906c606783d2835320dc40c872b08220024414404d942e281c2ab804c834721040a48844827f1384124410b812226e2047c7ed1026208c3a5808f071e042a026c13f0bda1ad4345849d009a0a3c0f0873e80eb1f4c03a87ce829705040ee80ec824314e4091411f935a1d5a034c121023e052c034418b80f626e2097c00f06ed037606e83b100fe04ba0c4c0490389058e5db86f4829f044c1af828104f2269c0a74159806a01ea0aac27106b1052e184851280bb185402e412f84e20d72077c0ef0521047617e895882230ecc44840fb9a0a268c1e9408981f62fec04440fb98c21782043c0e901ca021c17e806a81ef0fa41444069802611cc03440af819e0f4c60a818c80b317b42f780af00b103c64f587f881cf25642d9401b89be006a055c0ab01b9014600c800100a2001a070c279014d03561ad835900fa0b5c53f40bf80fe0622041c39f15720ddc07f808280e701cc1ad40b18d8e000a034c50f0a260cac17f404781c2138a018c26d0121007e00f80c101a9005600f80c1008e219400a82d8803f26e4018826d002a317403480d516c2002405888150fca203c40d81f30f9e146c19d801f0e86052c073867e8163005400f801518ba01a406a8b61001202c406c80bf0fa21f4c3cb873d036203c205fcc5d01aa0024034801516c202fc058c8390fea1eb407d8753016203da05fc0d5001202fc2a6801518ba00c406a8b61001203643068387082203c433e866b03ee062c09740f1870e03c2073c9790352) (ReplayFast.packedGroup 6 0x12c015807906b20084598819f000615142d9846b00961c3c039800f02c200ac010803505660d6c66f813d11ee0d64598830d008a142c002816700e204b421c81190666040c0b8402b80061514387804b00e623dc0158023005d00ae1d783ab073e0df400185450e1e012c03985b308d623dc007800500561882025c003008a085c2a285b308d623dc387800f000a059c0b080e910fe2f3c01f86210626012c0b8805b00d6024c1ae809706fa0ebc015405b801e000c0b0887f008a1c3c034404b80061514007816110fe011410b80e9007e1c3c025805b00d306b40dc405b812a01aa022c00f0006151447b870f02c2018410581c7008a012643f8c9e808b000c2a285b30e1e018400788f70416071c28085e9193d00160b38161000a2c8c5f9817106520f940d882130e1d003e0018545001e01142d889bb12b1011638780cf0439003e00185450092003c019c70f00c20872007c00f0092000c2d881af12b2145412f835907662d44540805a801f0124001800107ae013c044803f00d2061c16b85271332085410c840b0b6206bc0078a81018214540b189051a9626b4022803280d31514316850f0452300c2d8847100c206e2024c0690092022618b83090a2101260018069009e0122034c35b06be0ebc0708292809300fc02480e717ba054437d835f06ba0eac2054049800600fc16585b108ca07d464f40038006083c10880f90e1e093c0678061018623dc0488069009202c416b8405175202d2024c0030422093c107870f00c223dc07c809100d2030c06780491752030420582ef17ce1442034c35b06be0ebc149404980060844107870f049e033c03080c301f2024447b8205009214445f3803f030a072c64f404985fe036c184835e8007093c00180a30e1e11c41068049073e0944048851504be098c17c8ac71572060405c843e8093028c387820d040211c40348003143208fc0578071011202c45088d4b0be21acc33780bf00920f5c2ec851305c20f02024c2830092224205fc0f3022a0ecc08b40af81461c3c106847100d2000c50c8621015e14542a680910496352c08880590d6619bc05f83d714e6327a05fc00d0b820f0420c8780815f028c0348003047e097c17c81811a9604441ac83d700670b8450c89ad0f0210640198afc814701a44ac80e70146142c10d80af0112177405f40a3814602c431080a700d200042de8252817f01cc44840b18c120222051c0a301ce25645d480af0df221fc058817101fa1b2409e82d70506080c28840b1832a06ac0f58510815f029c0348c9e8147039c23580a700d20244125844f0292327a04ac09301460ecc0f7807281270e7c04a4069835e1c3c1278bbf035a01ac07e80690122024c10181c6812707e42888be7045102460af8aea80d3142c0fc822906120c1c1af40038012001412a8003032a07e411482f51795000e1278003000a0024575806907a60bf40538c9e80d3093c001862117e62dbc0538bf6805724e40a085f71a9201a40154073876601ca043c66f07ba00341e0401b8366006c03140858be61adc4bc85c10ac1017e35b8979010e0aea028c39d151d00de04485d90c5a058443f402182aa0082012c8510012208a010c35906b609ec09e803e800702241f9800312b202ba000c0011371000e1f980850bb6049a000cb6d000200b401880910132056a000c1c10f3616fc3d68a930f32000c30487af0002135c2d1879d00a216fc04e87a107221eb40a487a90f3e024c01288bc80031ebc3cd85bf0f5a05243d4809d0f421e940008093036a2382001ca930f321e6c2df87ad029202742e885cf146a000c1d384b30f4a007c01089830f39009e4188a93005a00043f6880110460e442df83d90826213c01181490f7e212c19d8036802b1f5c42580c11062002441180bf100216fc1ec884f0c1202c400a81ed0e96009c3b587ed00be0ab205fc7d718de1f5c0168b7480ef304403b405787560fa4647805714e6313406740bd8182352c1be83a3168e1fe204fc831106a1d9c2608833003e027a05bc0df0231027604e8620804b19f433c866b1176278401285f2816b0bfc28840ad8c1e231a014c29b08c6135c01440a9906202a440940ab801a0992054c4150822352c0048a18811b02a46a5808d082a34ca054c08d001228642088d32813f146c41888350ece0bec678408d80ea220c010408587e60a0c0638abd023a0632040c2a710f100d65638035135501be0a1895880d316f438187d51042043c0ae405d881e0f44508405580160eac2f5801f027e2bbc037403583320692015c7f50b7a1faa006c00d1371004e3868d490a42222c4a2400d801600ac683800d002625fc016c3b3017d004e64f800b07661744009870d0c3225a40ac40138016327c17583b300fe08bc2c484ed01ba2b140e486ed0306004c1b0835300d20a82009c2eb04f60b4c04f400d9a0e26e4009800d005600b451e85c5145100b6005809900ba0562006cd07001a18240168a21001500b60158d07001a00b402a8013013a04340178023192900b601a800d9a0e004c04e802b001600344dc809902b100366838013013a352c00381490056003401682bb082632fc35b8979010a175c0a48081003e023204ec071001502661d7814913ce03740b7408d813a14642794087924602b43af401385c2004c53840558182))) (q (q (ReplayFast.packedGroup 6 0x1f32001c009000e001400187db00ea1f643eb877b0fa6008c3108137132e003c50c4009801a052431085bd0011003e0438688801b000c0048477001a148401185c501150036001801f18ba00340048477000212d40d38009001a000425a8477004601b2006c009000e00140018849001a007c00980a91062004401285930b8a1a6c3c48087001d0046002800900062124006884b00220002009c00900060014424800d109600040608d4b0023091439d876a801b001400481491a8d00260038005001a352c00480c10016004441e8813106200540bf81490766048c3104011801600346a580c100122864003801102923044310808d0026204441787eb0033021c334817c8027004400689111a950046005800d1a9603040048a19000e0014001801f002218840468013101e205c0438689008d004e0068d4b00122864060800b002218840098007011a00140018001013e0f740328c5d03b200ac3af8a930e69004e003808d0006000441f882f1082021c34486a90ed1004600080230c12065c0ba400d803a006c000824500261ad4335800d0032000c008802d1371006600180110b7e000412285eb000e001400c87fb10062004078851b100a00843f18bcd017a0642010c003000a0c8c00c800711ae2a4c62b8104802716fc2f58005000e000c23a85ef05ce04ac640813f011900362eb8001048a001400185c1001a00840ee8012804317ac5d382650f15004e0058001048a17ac0028003002602ac02a8c810aba009c3a54013907e00b43a640078002001c2d58013029216f431040138002004c31080231802004c00ec6210046006e1b780008027000c00f8007000a00042eb85bd0faa21043b4883d0982004a00bc0210139003e0118620800f002c003802d001d001e1cf800704f20d7437e8467177e2d42003cc4d000e25641cf8003002e337c1ad801b007203a40ce401b802e337c049803f008229c200bc39f000a229c1bb832d0dc20ac2003c39f000a31340308c5f00a205da002c0070a2e005c2318005036e09e40734017800e00c40018001002218840a4808b06de0b12003c007000a00c40144007800a001c26d82eb00622242003c017006200140018001003e00740198007143200d43048053057625d400d869d0cd6064c51080ba8037242c065801b12460aea01ac01d002e000c01980071422007c6a585ed0062317401a890b00bd00d63748004806700c464f401d803a286400480170006001c002861d11890076018801d02a6327a00ec0050dd2352c001801f002e00c448582bb082617b402f8c5c80371e342e28840802f006c2318005002e06cc3748062802f006c2318016803700141d58b57000a006c00bc0030062030404e80050366352c00b8a19003e31740428974802f00140d980710182000c1f48c8f00ae0a6c682801d0a861074236825d002e066a018c005005f00c44dc402b83b60002001c003000b001431080218b7e1f346578000801f00045cb8179000100160118a7080070014001824f005600844ac80a701ce030c03080cf0192141c0af8563042a003c0178071179e0b2c64f402f805e00cc2028c9e8067300c205402f8002008c0a5861d1441003e1278021014e0004039800f0046052a007c24f004201cc015806101ce0d6c1d7800f019e0014064815f075628441af826b1a9611ac2b1854d0002016404786b5009a1fc4503865d0ece1d8c4bb875e8057000c002803300431c3c0d7800106de06bc632400f800a000c127800f004200ac061803280570e7c37e8039007611c4138827904be09740418c8d06ee0dcc052807d183a02cc04d8331087d0086007824f000a000c010803f012600ac017803392b22534073402f801e008401f8093073e1c3c238827505e606bc0378081191a2d4414e81710136229c07a8c1a80570184387847105e634aa010c00f049e0e7c001816100420d644d580330b62256412f8cb88043000c1cf800f004208b40b0803d0056055c2d88959197218c4131840b01720dca015c003073e003c010822d044e082447b8c9e8043058410a82190b62256465c863104c604ba007c39f000a000c00084fd09fe073c5df8219001e0b5c4cc817907c5003e01c804f02c900160078161004216c40d78959000a0e7c015802f007e1bf4138827904ba020c03e8049152d00be18b80428057143443582f30dfa00fa002c00f004225640d785b102c20014286886b05e600fc08886fc800b003c0108213040e25642d880030a8a00140b3803502e200bc12e802b00e204b401b82d708720d7c02280df00ce040a015c02112b200bc12e800f02ce00d40b88213035e16c40018545000a0584015835f06b20eac1d783b3056a019c5a880b7020600ec21c80ad0c06012c2a5402b80422564017825d001e059c01a8171042606bc2d880030a8a00140b08bcf062e00ac01f83af0766038c15a8067020610e4056860306a6012e2e580ee805f003c281802112b228b40078021040e25640d78003193e00dc01780458766035201ac00f0a060084109820712b206bc0018545000a286401a814900e204b401b853100ba10e46a5804502860ccc1388342808b0004146825d05520d64092837d0d6a19ac4f08c04806b00840d780a1193d00ae1ac86ff062e0c2428640218006151400781610e1e16cc47b8045042e) (ReplayFast.packedGroup 2 0xd82002c02f0015000e00b8003000a042c6324005800600ac085811e800702742eb86e101da00ac06b4001935a0024001809d0bae16fc3bd87cd000200b4076400180121cf464d800080070024002877b026e00243e980050fae001c3e78003029218840468a19001a00643e5400d829218842df800900ee)) (q (ReplayFast.packedGroup 1 0x76c0008770800b00043ee40038f56000653889b9000a000c549800b01320002001c10b0015000603f83b305d6000c03d800101ba0b4c56281c917c6) (ReplayFast.packedGroup 0 0x107260012000c4b70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1977156 : (runProg 6 (evenMask 217) (s1977156,get4 s1977156 0) p1977156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1977156 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1455,Z2369,(R (R Z3258 u123 123) u125 125)⟩,⟨Z466,Z1736,Z2573,Z3762⟩,⟨(R u71 Z732 71),(R Z1901 u69 69),Z2733,Z3952⟩,⟨(R u70 Z1099 70),Z2225,Z2854,Z4053⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,Z1482,Z2412,(R Z3316 u96 96)⟩,⟨(R Z524 u91 91),Z1777,Z2621,Z3830⟩,⟨(R u65 Z828 65),(R u71 Z1991 71),Z2764,Z3978⟩,⟨Z1163,Z2253,Z2903,(R Z4069 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4149,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1535,Z2433,Z3445⟩,⟨Z610,Z1825,Z2654,Z3901⟩,⟨Z913,Z2049,Z2797,Z4021⟩,⟨Z1303,(R (R Z2297 u41 41) u61 61),(R u58 (R u57 Z2953 57) 58),Z4085⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4165,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u65 Z1676 65),Z2487,Z3658⟩,⟨(R u70 Z673 70),Z1852,Z2684,Z3926⟩,⟨Z1039,(R Z2169 u122 122),Z2834,(R Z4037 u84 84)⟩,⟨(R u28 Z1383 28),Z2340,(R (R Z3205 u122 122) u125 125),(R Z4101 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1460,Z2377,Z3291⟩,⟨Z472,Z1744,Z2586,Z3786⟩,⟨Z749,(R u70 Z1940 70),Z2742,Z3960⟩,⟨Z1105,Z2229,Z2859,Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1513,Z2416,Z3321⟩,⟨(R Z574 u92 92),Z1784,(R Z2641 u123 123),Z3866⟩,⟨(R u65 Z837 65),(R u71 Z1999 71),Z2783,(R Z3986 u91 91)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2260,Z2908,(R Z4073 u91 91)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1575,(R Z2458 u64 64),Z3591⟩,⟨Z618,Z1831,Z2659,(R Z3906 u84 84)⟩,⟨(R (R Z948 u84 84) u91 91),Z2062,Z2803,Z4025⟩,⟨(R (R Z1319 u92 92) u122 122),Z2311,Z3052,Z4089⟩⟩,⟨⟨(R u65 Z411 65),(R Z1687 u105 105),(R u121 Z2523 121),Z3718⟩,⟨(R u70 Z679 70),(R Z1874 u5 5),Z2694,Z3932⟩,⟨Z1048,(R (R Z2194 u41 41) u59 59),Z2838,(R Z4041 u84 84)⟩,⟨(R u28 Z1387 28),Z2356,(R (R Z3209 u122 122) u125 125),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1468,Z2383,Z3296⟩,⟨Z490,Z1757,(R Z2592 u122 122),Z3801⟩,⟨Z772,(R u70 Z1947 70),(R Z2750 u125 125),Z3967⟩,⟨(R u71 Z1146 71),Z2234,(R Z2885 u64 64),Z4061⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,Z1525,Z2422,Z3372⟩,⟨(R Z579 u92 92),Z1795,(R Z2646 u123 123),Z3881⟩,⟨Z878,(R u71 Z2004 71),Z2787,Z4009⟩,⟨(R u121 Z1251 121),Z2264,(R u121 Z2943 121),(R Z4077 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4157,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1583 u91 91) u96 96),Z2464,Z3620⟩,⟨(R Z627 u69 69),Z1839,Z2665,Z3912⟩,⟨Z1013,Z2154,Z2808,Z4029⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z2326 u125 125),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4093 u96 96)⟩⟩,⟨⟨Z450,Z1721,(R u121 Z2531 121),Z3733⟩,⟨(R u71 Z717 71),Z1883,(R Z2698 u84 84),Z3937⟩,⟨(R Z1056 u69 69),Z2214,Z2843,(R Z4045 u84 84)⟩,⟨(R u28 Z1392 28),Z2360,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4129,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1478 u125 125),Z2394,Z3307⟩,⟨Z504,Z1772,(R (R Z2616 u49 49) u59 59),Z3826⟩,⟨(R Z791 u96 96),Z1952,Z2754,Z3973⟩,⟨(R u71 Z1153 71),Z2241,Z2892,(R Z4065 u91 91)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1530 u96 96),Z2429,Z3384⟩,⟨Z587,Z1805,Z2650,Z3885⟩,⟨(R Z894 u84 84),Z2025,Z2792,(R Z4017 u91 91)⟩,⟨(R Z1263 u91 91),Z2269,(R u58 (R u57 Z2949 57) 58),Z4081⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4161,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1595,Z2478,Z3652⟩,⟨(R u70 Z664 70),Z1848,Z2676,Z3918⟩,⟨Z1032,(R (R Z2164 u105 105) u122 122),Z2812,(R (R Z4033 u84 84) u91 91)⟩,⟨(R u28 Z1379 28),Z2330,Z3198,(R Z4097 u96 96)⟩⟩,⟨⟨Z457,Z1727,(R Z2564 u49 49),Z3758⟩,⟨(R u71 Z726 71),Z1890,(R (R Z2722 u49 49) u61 61),Z3944⟩,⟨(R u70 Z1091 70),(R Z2221 u123 123),Z2847,Z4049⟩,⟨Z1428,Z2365,Z3245,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1456,Z2371,(R (R Z3259 u123 123) u125 125)⟩,⟨Z468,Z1741,Z2579,Z3763⟩,⟨Z735,(R u6 Z1909 6),Z2736,(R Z3954 u96 96)⟩,⟨(R u70 Z1100 70),Z2226,Z2855,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1483,Z2413,Z3317⟩,⟨(R Z525 u91 91),Z1778,Z2623,Z3831⟩,⟨(R u65 Z830 65),(R u71 Z1993 71),Z2780,Z3980⟩,⟨Z1176,Z2255,Z2904,(R Z4070 u91 91)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4150,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1538,Z2434,Z3525⟩,⟨Z612,Z1827,Z2655,Z3902⟩,⟨Z916,Z2059,Z2800,Z4022⟩,⟨Z1312,(R (R Z2299 u41 41) u61 61),(R u58 (R u57 Z2954 57) 58),Z4086⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4166,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u65 Z1679 65),(R u121 Z2516 121),Z3670⟩,⟨(R u70 Z674 70),Z1860,Z2685,Z3927⟩,⟨Z1041,Z2170,Z2835,(R Z4038 u84 84)⟩,⟨(R u28 Z1384 28),Z2341,(R (R Z3206 u122 122) u125 125),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1462,Z2379,Z3292⟩,⟨Z473,Z1745,(R Z2588 u122 122),Z3787⟩,⟨Z752,(R u70 Z1941 70),Z2745,Z3962⟩,⟨(R u7 Z1122 7),Z2230,(R Z2880 u64 64),Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1514,Z2419,Z3328⟩,⟨Z575,Z1786,(R Z2642 u123 123),Z3868⟩,⟨Z840,(R u71 Z2000 71),Z2784,(R Z3990 u96 96)⟩,⟨(R (R Z1214 u84 84) u96 96),Z2261,Z2909,(R Z4074 u91 91)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4154,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1576,(R Z2460 u64 64),Z3593⟩,⟨Z619,Z1833,Z2660,Z3908⟩,⟨(R (R Z949 u84 84) u91 91),Z2063,Z2805,Z4026⟩,⟨(R Z1320 u122 122),Z2317,Z3095,(R Z4090 u96 96)⟩⟩,⟨⟨(R Z417 u105 105),Z1693,(R u121 Z2525 121),Z3719⟩,⟨Z682,Z1879,(R Z2695 u84 84),Z3933⟩,⟨(R Z1051 u69 69),(R Z2195 u59 59),Z2839,(R Z4042 u84 84)⟩,⟨(R u28 Z1388 28),Z2357,Z3211,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4126,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1471,Z2385,Z3301⟩,⟨Z493,Z1760,(R Z2593 u122 122),Z3803⟩,⟨(R Z786 u96 96),(R u70 Z1949 70),(R Z2751 u125 125),Z3968⟩,⟨(R u71 Z1148 71),Z2235,Z2886,Z4062⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4142,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1526,Z2424,Z3373⟩,⟨Z580,Z1796,Z2647,Z3882⟩,⟨Z880,Z2005,Z2788,Z4013⟩,⟨(R u121 Z1252 121),Z2265,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4078⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1584 u96 96),Z2467,Z3644⟩,⟨(R Z628 u69 69),Z1841,Z2666,(R Z3913 u96 96)⟩,⟨Z1019,Z2156,Z2809,Z4030⟩,⟨(R u28 Z1376 28),(R (R Z2327 u105 105) u125 125),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4094 u96 96)⟩⟩,⟨⟨Z451,Z1722,(R u121 Z2532 121),Z3735⟩,⟨(R u71 Z720 71),Z1884,(R Z2699 u84 84),Z3938⟩,⟨Z1057,(R (R Z2217 u105 105) u123 123),Z2844,(R Z4046 u84 84)⟩,⟨(R u28 Z1393 28),Z2361,(R (R Z3235 u61 61) u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4130,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1479 u125 125),Z2409,(R Z3313 u96 96)⟩,⟨Z507,Z1773,(R (R Z2618 u49 49) u59 59),Z3827⟩,⟨(R u1 Z804 1),(R u7 Z1965 7),Z2755,Z3974⟩,⟨(R u71 Z1155 71),Z2250,Z2896,(R Z4066 u91 91)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1531 u96 96),Z2430,Z3390⟩,⟨Z590,Z1820,Z2651,Z3886⟩,⟨(R Z895 u84 84),Z2028,Z2793,Z4018⟩,⟨Z1269,Z2270,(R u58 (R u57 Z2950 57) 58),Z4082⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4162,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u1 Z1653 1),Z2482,Z3653⟩,⟨(R u70 Z667 70),Z1849,Z2678,Z3920⟩,⟨Z1034,(R (R Z2166 u105 105) u122 122),Z2813,(R Z4034 u84 84)⟩,⟨(R u28 Z1380 28),Z2331,Z3199,(R Z4098 u96 96)⟩⟩,⟨⟨Z459,Z1730,Z2568,Z3759⟩,⟨(R u71 Z727 71),Z1892,(R (R Z2726 u49 49) u61 61),(R Z3946 u84 84)⟩,⟨(R u70 Z1093 70),(R (R Z2222 u105 105) u123 123),Z2849,(R Z4050 u96 96)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2366,Z3246,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1457,Z2372,(R (R Z3260 u123 123) u125 125)⟩,⟨Z469,Z1742,Z2580,Z3778⟩,⟨Z739,(R u70 Z1935 70),Z2738,Z3956⟩,⟨(R u70 Z1102 70),Z2227,Z2856,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1484,Z2414,Z3319⟩,⟨(R Z526 u91 91),Z1780,Z2626,Z3854⟩,⟨(R u65 Z832 65),(R u71 Z1994 71),Z2781,(R Z3982 u84 84)⟩,⟨Z1178,Z2257,Z2906,(R Z4071 u91 91)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4151,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1541,Z2435,Z3575⟩,⟨Z613,Z1828,Z2657,Z3904⟩,⟨Z937,Z2060,Z2801,Z4023⟩,⟨(R (R Z1317 u92 92) u122 122),Z2304,(R u58 (R u57 Z2955 57) 58),Z4087⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u65 Z1682 65),(R u121 Z2519 121),Z3710⟩,⟨(R u70 Z676 70),Z1866,Z2687,Z3928⟩,⟨Z1043,(R (R Z2191 u41 41) u59 59),Z2836,(R Z4039 u84 84)⟩,⟨(R u28 Z1385 28),Z2342,(R (R Z3207 u122 122) u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4123,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1465,Z2381,Z3293⟩,⟨Z474,Z1746,(R Z2589 u122 122),Z3789⟩,⟨Z755,(R u70 Z1944 70),(R Z2747 u125 125),Z3964⟩,⟨(R u71 Z1142 71),Z2231,(R Z2881 u64 64),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1516,Z2420,Z3333⟩,⟨(R Z577 u92 92),Z1789,(R Z2644 u123 123),Z3875⟩,⟨Z845,(R u71 Z2002 71),Z2785,Z4000⟩,⟨(R (R Z1215 u84 84) u96 96),Z2262,Z2910,(R Z4075 u91 91)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4155,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1581 u91 91) u96 96),(R Z2461 u64 64),Z3596⟩,⟨Z622,Z1836,Z2663,(R Z3909 u91 91)⟩,⟨(R u28 Z960 28),Z2117,Z2806,Z4027⟩,⟨(R (R Z1321 u92 92) u122 122),(R (R Z2323 u105 105) u125 125),(R (R Z3099 u122 122) u123 123),(R Z4091 u96 96)⟩⟩,⟨⟨Z421,Z1695,(R u121 Z2528 121),Z3721⟩,⟨(R u7 Z697 7),Z1880,(R Z2696 u84 84),Z3934⟩,⟨(R Z1053 u69 69),Z2201,Z2840,(R Z4043 u84 84)⟩,⟨(R u28 Z1389 28),Z2358,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1476 u125 125),Z2388,Z3302⟩,⟨Z500,Z1763,Z2594,Z3805⟩,⟨(R Z789 u96 96),(R u70 Z1950 70),(R Z2752 u125 125),Z3970⟩,⟨(R u71 Z1150 71),Z2236,Z2887,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4143,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1528 u96 96),Z2425,Z3375⟩,⟨Z583,Z1797,Z2648,Z3883⟩,⟨Z889,Z2019,Z2790,(R Z4015 u84 84)⟩,⟨(R u121 Z1260 121),Z2266,(R u58 (R u57 Z2947 57) 58),Z4079⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4159,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1585 u91 91) u96 96),Z2471,Z3645⟩,⟨(R u6 Z648 6),Z1846,Z2674,(R Z3914 u96 96)⟩,⟨Z1022,Z2158,Z2810,Z4031⟩,⟨(R u28 Z1377 28),(R (R Z2328 u105 105) u125 125),(R (R Z3104 u92 92) u122 122),(R Z4095 u96 96)⟩⟩,⟨⟨Z453,Z1724,Z2537,Z3737⟩,⟨(R u71 Z721 71),Z1886,Z2703,Z3941⟩,⟨(R u70 Z1086 70),(R (R Z2219 u105 105) u123 123),Z2845,(R Z4047 u84 84)⟩,⟨(R u28 Z1394 28),Z2362,(R (R Z3236 u59 59) u64 64),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4131,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1480 u125 125),Z2410,(R Z3314 u96 96)⟩,⟨Z513,Z1774,(R Z2619 u59 59),Z3828⟩,⟨(R u65 Z821 65),(R u7 Z1971 7),Z2757,Z3976⟩,⟨(R u71 Z1156 71),Z2251,Z2897,(R Z4067 u91 91)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4147,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1533 u96 96),Z2431,Z3430⟩,⟨Z599,Z1823,Z2652,Z3896⟩,⟨(R Z897 u84 84),Z2045,Z2794,(R Z4019 u96 96)⟩,⟨Z1300,Z2271,(R u58 (R u57 Z2951 57) 58),Z4083⟩⟩,⟨⟨⟨Z368,Z4163,Z368,Z368⟩,(R u65 Z1670 65),Z2483,Z3654⟩,⟨(R u70 Z668 70),Z1850,Z2679,Z3922⟩,⟨Z1035,(R (R Z2167 u105 105) u122 122),Z2817,(R (R Z4035 u84 84) u96 96)⟩,⟨(R u28 Z1381 28),Z2332,Z3200,(R Z4099 u96 96)⟩⟩,⟨⟨Z460,Z1731,Z2570,Z3760⟩,⟨(R u71 Z729 71),Z1895,Z2727,Z3948⟩,⟨(R u70 Z1095 70),Z2223,Z2850,Z4051⟩,⟨(R (R Z1451 u25 25) u61 61),Z2367,Z3247,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1459,Z2374,(R (R Z3263 u123 123) u125 125)⟩,⟨Z471,Z1743,Z2583,Z3784⟩,⟨Z746,(R u70 Z1938 70),Z2739,Z3958⟩,⟨(R u70 Z1103 70),Z2228,Z2857,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1512,Z2415,Z3320⟩,⟨Z549,Z1783,Z2630,Z3861⟩,⟨(R u65 Z834 65),(R u71 Z1997 71),Z2782,Z3984⟩,⟨Z1181,Z2259,Z2907,(R Z4072 u91 91)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4152,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1547,(R Z2456 u64 64),Z3578⟩,⟨Z616,Z1830,Z2658,(R Z3905 u84 84)⟩,⟨(R (R Z945 u84 84) u91 91),Z2061,Z2802,Z4024⟩,⟨(R (R Z1318 u92 92) u122 122),Z2306,(R u58 (R u57 Z2956 57) 58),Z4088⟩⟩,⟨⟨(R u65 Z408 65),(R u65 Z1685 65),(R u121 Z2522 121),Z3716⟩,⟨(R u70 Z677 70),Z1869,Z2690,Z3930⟩,⟨Z1045,(R (R Z2193 u41 41) u59 59),Z2837,(R Z4040 u84 84)⟩,⟨(R u28 Z1386 28),Z2343,(R Z3208 u125 125),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1466,Z2382,Z3295⟩,⟨Z484,Z1754,(R Z2591 u122 122),Z3791⟩,⟨Z758,(R u70 Z1946 70),(R Z2748 u125 125),Z3966⟩,⟨(R u71 Z1144 71),Z2232,(R Z2884 u64 64),Z4060⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1517,Z2421,Z3337⟩,⟨(R Z578 u92 92),Z1794,(R Z2645 u123 123),Z3880⟩,⟨Z876,(R u71 Z2003 71),Z2786,Z4003⟩,⟨(R u121 Z1249 121),Z2263,Z2911,(R Z4076 u91 91)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4156,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1582 u91 91) u96 96),Z2463,Z3613⟩,⟨Z625,Z1837,Z2664,(R Z3910 u91 91)⟩,⟨Z1004,(R Z2139 u41 41),Z2807,Z4028⟩,⟨(R u28 Z1330 28),(R (R Z2325 u105 105) u125 125),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4092 u96 96)⟩⟩,⟨⟨Z434,Z1707,(R u121 Z2529 121),Z3722⟩,⟨(R u71 Z714 71),Z1881,(R Z2697 u84 84),Z3936⟩,⟨(R Z1055 u69 69),Z2203,Z2841,(R Z4044 u84 84)⟩,⟨(R u28 Z1390 28),Z2359,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R Z1477 u125 125),Z2389,Z3304⟩,⟨Z501,Z1769,(R (R Z2615 u49 49) u59 59),Z3806⟩,⟨(R Z790 u96 96),(R u70 Z1951 70),Z2753,Z3972⟩,⟨(R u71 Z1152 71),Z2238,Z2890,(R (R Z4064 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4144,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1529 u96 96),Z2427,Z3380⟩,⟨Z584,Z1798,Z2649,Z3884⟩,⟨(R Z892 u84 84),Z2022,Z2791,Z4016⟩,⟨(R u121 Z1261 121),Z2268,(R u58 (R u57 Z2948 57) 58),Z4080⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4160,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1586 u91 91),Z2477,Z3651⟩,⟨(R u70 Z661 70),Z1847,Z2675,Z3916⟩,⟨(R Z1025 u5 5),Z2161,Z2811,(R Z4032 u84 84)⟩,⟨(R u28 Z1378 28),Z2329,Z3158,(R Z4096 u96 96)⟩⟩,⟨⟨Z454,Z1725,Z2541,Z3739⟩,⟨(R u71 Z723 71),Z1889,(R (R Z2721 u49 49) u61 61),Z3942⟩,⟨(R u70 Z1089 70),(R (R Z2220 u105 105) u123 123),Z2846,(R Z4048 u91 91)⟩,⟨(R u28 Z1395 28),Z2363,(R (R Z3237 u59 59) u61 61),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4132,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1481,Z2411,(R Z3315 u96 96)⟩,⟨(R Z521 u91 91),Z1775,(R (R Z2620 u49 49) u59 59),Z3829⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),Z2758,Z3977⟩,⟨Z1158,Z2252,Z2902,(R Z4068 u91 91)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4148,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1534,Z2432,Z3434⟩,⟨(R Z601 u5 5),Z1824,Z2653,Z3897⟩,⟨Z907,Z2048,Z2796,Z4020⟩,⟨Z1301,Z2276,(R u58 (R u57 Z2952 57) 58),Z4084⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4164,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u65 Z1673 65),Z2485,Z3656⟩,⟨(R u70 Z670 70),Z1851,Z2681,Z3924⟩,⟨Z1037,(R (R Z2168 u105 105) u122 122),Z2833,(R Z4036 u84 84)⟩,⟨(R u28 Z1382 28),Z2335,Z3204,(R Z4100 u96 96)⟩⟩,⟨⟨Z463,Z1733,Z2571,Z3761⟩,⟨(R u71 Z730 71),(R Z1900 u69 69),Z2730,(R Z3950 u91 91)⟩,⟨(R u70 Z1097 70),Z2224,Z2853,Z4052⟩,⟨(R (R Z1454 u25 25) u61 61),Z2368,Z3257,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1977156 ok1977156)
