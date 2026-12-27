import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (lf 7315365933) (lf 44535120437257) (lf 15772246187)) (node (node (lf 118209782161559) (lf 1474612) (lf 118209782161559) (lf 118209782161559)) (lf 93091568025196665124454420) (lf 14966972619) (lf 13577312605488242360368)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 104466222637210) (lf 999920078253801626) (lf 3187075)) (node (lf 30239724216359) (lf 864796144030826654) (lf 1892515) (lf 3473719))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 84122774184073) (lf 125356540198966) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 132505178579145) (lf 7852564533)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 139103053766861) (lf 3260685)) (node (lf 819750800968704162) (lf 7121298999747529801888) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 981897982156300482) (lf 9298240007368015970476)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 122610110881943) (lf 1007723)) (node (lf 2885984291) (lf 106115557138589) (lf 6376087631) (lf 3424537)) (node (lf 101716168319113) (lf 1459221259950268482) (lf 57731273498697) (lf 3424599))) (node (node (node (lf 98966516727957) (lf 100066832859176) (lf 98966516727957) (lf 98966516727957)) (lf 864788446912544936) (lf 14832771277) (lf 7449927727)) (node (node (lf 4093911069) (lf 128656283091016) (lf 4093911069) (lf 4093911069)) (lf 12953526441) (lf 15101272265) (lf 139104060407996)) (node (lf 10773132750418941878306) (lf 4228341815) (lf 12986944728738600452128) (lf 3162411)) (node (lf 129204361732267) (lf 12027664488512367419458) (lf 128108608430249) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 114912455614601) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 8781650092566125297862) (lf 1007733)) (node (node (lf 6375596059) (lf 126458467762266) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 53332555817037) (lf 3260675)) (node (lf 56628540137507) (lf 11806208975238779568176) (lf 1876069) (lf 3391803))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 7449600047) (lf 58829040083011) (lf 132507057873101)) (node (node (lf 101715094446217) (lf 138550679928886) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 1080987069898653896) (lf 7986798679)) (node (node (lf 53330676293663) (lf 131957099724906) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 1135030266232520860) (lf 3211535)) (node (lf 1384489) (lf 5033746499) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 5167996997) (lf 7584211051)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 122060287959190) (lf 8255266875)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 123710025195727) (lf 3244315)) (node (lf 8560118009301034123428) (lf 112163609419970) (lf 57731273269289) (lf 3359067))) (node (node (node (lf 47830836387863) (lf 1376296) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 5436465227) (lf 132507192058031)) (node (node (lf 6241624093) (lf 1785946) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 1794139) (lf 1720442135784439870)) (node (lf 99517413499043) (lf 4228309023) (lf 15101321433) (lf 3178801)) (node (lf 129205167055019) (lf 118210990497987) (lf 128108474212521) (lf 3424613)))) (node (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 128107132035269) (lf 59930565189677)) (node (node (lf 963870386419851410) (lf 138550545711156) (lf 963870386419851410) (lf 963870386419851410)) (lf 103366241058964) (lf 53331750395977) (lf 974931)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 68725718605853) (lf 3449251)) (node (lf 100616656707747) (lf 11806208974138999439392) (lf 13134604255219358924836) (lf 3277119))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 6107586627) (lf 1908921)) (node (lf 53330676293657) (lf 106115557187741) (lf 6510338139) (lf 3326223)) (node (lf 89464347826477860678582308) (lf 1614019) (lf 108203214782563847118569510) (lf 3424585))) (node (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 11215908654132681343016) (lf 7315529805) (lf 7584211023)) (node (node (lf 837756402579759250) (lf 131954281152576) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526455) (lf 1777753) (lf 14020088513050675347548)) (node (lf 1400995) (lf 35738356244527) (lf 1008928926708908190) (lf 3391779)) (node (lf 8560118009301034107016) (lf 1630279) (lf 62129453998121) (lf 3277149))) (node (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 5302214727) (lf 1080995317645164718)) (node (node (lf 14832345243) (lf 1917034) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665770) (lf 51133398212635) (lf 2072817)) (node (lf 125906229469349) (lf 106115691405471) (lf 15101206689) (lf 3375413)) (node (lf 1053944578930204834) (lf 118211393151171) (lf 8855486620552901755048) (lf 3424615)))) (node (node (node (node (lf 13423018121) (lf 3424627) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 119311039013001) (lf 62129722662989)) (node (node (lf 84628054252196339615170568) (lf 1490998) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104703966975552176150) (lf 12396644407632502292552) (lf 679987)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 12839492372788972978204) (lf 3178761)) (node (lf 127005875314855) (lf 12953575585) (lf 15906676901) (lf 3440961))) (node (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 129207314784459) (lf 139104127590573)) (node (node (lf 50029725442067) (lf 126456320278586) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 103367511432038939215151126) (lf 1024123)) (node (lf 1008894837821505688) (lf 139100906021045) (lf 6510338127) (lf 3277077)) (node (lf 92919941079177) (lf 1613893) (lf 15503777959) (lf 3211601))) (node (node (node (lf 99516339626131) (lf 128653061865496) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 13758980293) (lf 61030076833839)) (node (node (lf 1946378261) (lf 119860189937736) (lf 1946378261) (lf 1946378261)) (lf 12953526453) (lf 53332287234073) (lf 14020088509751603462204)) (node (lf 55528894275619) (lf 35738356211743) (lf 53332555800657) (lf 3309863)) (node (lf 10994520702001000833058) (lf 56630687899719) (lf 132506789404873) (lf 3408225))) (node (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 93089501971846011145191444) (lf 14027448523) (lf 62129454063665)) (node (node (lf 14832345237) (lf 123159664394326) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 104576584825607806998102042) (lf 1974465)) (node (lf 1026919682631049378) (lf 105015911309471) (lf 1876163) (lf 3522869)) (node (lf 3288703013) (lf 1035945575865442498) (lf 13355992209000575352874) (lf 3211625))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 11879686315) (lf 99135754527527676485877768) (lf 1071986469458493610)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593222676) (lf 16040714443) (lf 13577312604388730732592)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 120960977551514) (lf 3195139)) (node (lf 56628003282983) (lf 860289795624386718) (lf 1925315) (lf 3506487))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 1080978823360118984) (lf 974951)) (node (node (lf 8191210140627843104918) (lf 128658296356966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 139103053766813) (lf 3293453)) (node (lf 1035923583082487970) (lf 1597507) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 82814444134824463330082835) (lf 92369177608216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 1053955576194228418) (lf 9298240007367613317292)) (node (node (lf 10404368998033204142098) (lf 1572928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 119311441649815) (lf 1007707)) (node (lf 2886000675) (lf 139100905971885) (lf 6376087583) (lf 3490073)) (node (lf 128105521160357) (lf 112713432342723) (lf 57731273498665) (lf 3473751))) (node (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 14832738501) (lf 132507192090831)) (node (node (lf 6241394717) (lf 131954818023496) (lf 6241394717) (lf 6241394717)) (lf 12953526425) (lf 15101272217) (lf 7449862207)) (node (lf 10773348923201055662114) (lf 4228341807) (lf 12986944728738332016672) (lf 3195179)) (node (lf 102815948431523) (lf 12027736546106405347394) (lf 16175145189) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 128107668906183) (lf 62129722712141)) (node (node (lf 819742003801809042) (lf 126455917625396) (lf 819742003801809042) (lf 819742003801809042)) (lf 103366442524836) (lf 1712209) (lf 958547)) (node (node (lf 6375596055) (lf 128657491050586) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 68725987057755) (lf 3293443)) (node (lf 56628540203047) (lf 11806208975238779568160) (lf 59930162274341) (lf 3440955))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 11879702699) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 119307280490633) (lf 105565599039546) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 6107619411) (lf 7986798647)) (node (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 95507501207548606221221916) (lf 1135030266232406172) (lf 3244303)) (node (lf 26940786663461) (lf 5570617411) (lf 13208400242012188368966) (lf 3162439))) (node (node (node (lf 84672462880915) (lf 105563317338136) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 7315497035) (lf 7584211047)) (node (node (lf 120407194820755) (lf 125357211287616) (lf 120407194820755) (lf 120407194820755)) (lf 12416639157) (lf 118761685827734) (lf 8255135803)) (node (lf 1351843) (lf 9298023808193998979228) (lf 123710025195679) (lf 3277083)) (node (lf 8560081976655523119240) (lf 125357748953282) (lf 62129454227529) (lf 3391835))) (node (node (node (lf 47832447000599) (lf 117659019165736) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 5436465223) (lf 1080995317913796814)) (node (node (lf 10805813403) (lf 1835104) (lf 10805813403) (lf 10805813403)) (lf 34638710399019) (lf 52233044189259) (lf 1720442135247568958)) (node (lf 125906229436579) (lf 96111964126363120197550110) (lf 15101321425) (lf 3211569)) (node (lf 129205167022243) (lf 118211393167559) (lf 16175145161) (lf 3457381)))) (node (node (node (node (lf 145140367032329) (lf 3539313) (lf 145140367032329) (lf 145140367032329)) (lf 15906349229) (lf 128107668906181) (lf 68726792478797)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 62127843418185) (lf 974899)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 68725987057741) (lf 3482023)) (node (lf 127004935774371) (lf 12953575613) (lf 13134604257418382180388) (lf 3350935))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 12175328513094859710530) (lf 132507057823949)) (node (node (lf 7969822190145161576584) (lf 119859250413626) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 6107586579) (lf 1777849)) (node (lf 10625612834976808796184) (lf 139101174472891) (lf 53332690034719) (lf 3424531)) (node (lf 89464347826477860678582280) (lf 13624729795) (lf 13208400242012120989734) (lf 3162443))) (node (node (node (lf 1243008891927830546) (lf 119856968712216) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11216124826914795126824) (lf 6241755205) (lf 7584210991)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639145) (lf 53332287348809) (lf 14020088513050675347516)) (node (lf 1351717) (lf 35738356244511) (lf 1008928926440472734) (lf 3309861)) (node (lf 1400875) (lf 56629748359235) (lf 13282160193960214593576) (lf 3342685))) (node (node (node (lf 47832447049751) (lf 128654135607336) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 7449731147) (lf 1974385)) (node (node (lf 10805813397) (lf 1966192) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550665754) (lf 104576584825608357357961290) (lf 2072801)) (node (lf 125906229502117) (lf 106115691372719) (lf 8302034753247350751392) (lf 3391797)) (node (lf 3288703019) (lf 127008023109831) (lf 1925227) (lf 3457383)))) (node (node (node (node (lf 13423149193) (lf 3473779) (lf 13423149193) (lf 13423149193)) (lf 4228259887) (lf 8560262142083443769540) (lf 62129722662957)) (node (node (lf 84628054252200188107210760) (lf 117659958689846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407757334) (lf 12396716465226540220488) (lf 13651140118578578735154)) (node (node (lf 14966579355) (lf 126459138850916) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 123709890977997) (lf 3178765)) (node (lf 100617059360931) (lf 12953559225) (lf 15369543845) (lf 3473729))) (node (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 120410416439491) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 128655343566906) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 103367511432038939215052822) (lf 8389615723)) (node (lf 1008911880453079196) (lf 139100906021037) (lf 6510338079) (lf 3227927)) (node (lf 128104447402149) (lf 55530236715075) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 14832738507) (lf 7449960527)) (node (node (lf 4093878299) (lf 123158724870216) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 15101272279) (lf 16980484317)) (node (lf 29140078370853) (lf 4362592311) (lf 53332555735073) (lf 3408169)) (node (lf 10994736874783114616866) (lf 47834057990211) (lf 132506789404841) (lf 3440993))) (node (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025198314593337380) (lf 14027448519) (lf 13577312605488510992464)) (node (node (lf 14832607389) (lf 125358687682646) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 122610245001371) (lf 1843393)) (node (lf 1368103) (lf 864796144299327662) (lf 1876131) (lf 3359031)) (node (lf 4094042157) (lf 1646665) (lf 15906726059) (lf 3359083))))) (node (node (node (node (node (lf 141841429446674) (lf 3285391) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 118208171532435) (lf 119858847760436) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (lf 103366643761306) (lf 122060489179290) (lf 3219847)) (node (lf 56628540153895) (lf 1581121) (lf 1925283) (lf 3522871))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 8560262142083443753096) (lf 110016382146554406048989228)) (node (node (lf 101715094462601) (lf 128655075131446) (lf 101715094462601) (lf 101715094462601)) (lf 104465954168998) (lf 1080987069898670284) (lf 974935)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 1135030266232520908) (lf 3326221)) (node (lf 1035927981128999074) (lf 4765294659) (lf 1892455) (lf 3227973))) (node (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 1679437) (lf 1957999)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719541) (lf 122609976533143) (lf 1007675)) (node (lf 10699336765825203077155) (lf 139100905971869) (lf 6376054815) (lf 3162395)) (node (lf 101716705222793) (lf 125907840311491) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 1080969475564863656) (lf 15906611405) (lf 132507192090799)) (node (node (lf 4093878293) (lf 138551887888456) (lf 4093878293) (lf 4093878293)) (lf 12416524441) (lf 14564270233) (lf 1720442135784570974)) (node (lf 10773348927599370608674) (lf 4228341791) (lf 12986944727638820388896) (lf 3260715)) (node (lf 129205167038635) (lf 12027736550504854511682) (lf 15638241481) (lf 3375461)))) (node (node (node (node (lf 13020446866) (lf 3457393) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 119310502125705) (lf 62129722712109)) (node (node (lf 963857191877664914) (lf 128654940913716) (lf 963857191877664914) (lf 963857191877664914)) (lf 103366442524820) (lf 53331750412361) (lf 958515)) (node (node (lf 6375858207) (lf 131956025983066) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 53332555816989) (lf 3326211)) (node (lf 10846928735012546469922) (lf 11806208975238779502624) (lf 13134604257418583777348) (lf 3522875))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 11879702695) (lf 58829979639883) (lf 139104127639781)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465886920854) (lf 5839151171) (lf 7986667575)) (node (node (lf 53328528777241) (lf 138554572243056) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187765) (lf 1826911) (lf 3260687)) (node (lf 31339370061863) (lf 13356277955) (lf 13208400242012188368934) (lf 3211591))) (node (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 5436448837) (lf 62129856897103)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 999917878962077846) (lf 2072701)) (node (lf 11476983971) (lf 1564735) (lf 122610245099727) (lf 3522847)) (node (lf 8560118005452542083208) (lf 125358017388738) (lf 62129454227497) (lf 3440987))) (node (node (node (lf 30238650327059) (lf 123156577386536) (lf 30238650327059) (lf 30238650327059)) (lf 3557187603) (lf 6376005711) (lf 1080995317913796782)) (node (node (lf 10537361557) (lf 1867876) (lf 10537361557) (lf 10537361557)) (lf 33539064487979) (lf 52233044189211) (lf 1720439936224313406)) (node (lf 99517413531813) (lf 106115691405495) (lf 15101321377) (lf 3244337)) (node (lf 837765199746654370) (lf 127007486189767) (lf 16175145129) (lf 3359079)))) (node (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 119310502109321) (lf 68726792478765)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855654) (lf 62128917192781) (lf 1007699)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 68725987057693) (lf 3547567)) (node (lf 100617059377319) (lf 12953575609) (lf 15638241477) (lf 3375425))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 120410416455883) (lf 132507057823917)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 1761367) (lf 15638143161)) (node (lf 123705863954585) (lf 103916399665325) (lf 53332690001999) (lf 3195157)) (node (lf 89464347826477860678565896) (lf 1630403) (lf 15638257863) (lf 3342667))) (node (node (node (lf 86321931657363) (lf 125354526933016) (lf 86321931657363) (lf 86321931657363)) (lf 11216124835161333678124) (lf 7315628109) (lf 7449960551)) (node (node (lf 1286173) (lf 1638472) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 53332287348761) (lf 14020088513050675216444)) (node (lf 29139809902627) (lf 4362592315) (lf 1843297) (lf 3162407)) (node (lf 58827831877675) (lf 47834058006599) (lf 15638257893) (lf 3318163))) (node (node (node (lf 10256777044239291965458) (lf 131952670539816) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840787) (lf 6375989319) (lf 62129856946257)) (node (node (lf 12684894365) (lf 2064508) (lf 12684894365) (lf 12684894365)) (lf 94905178115550791936065562) (lf 104576584825608357357961242) (lf 2072769)) (node (lf 810742502202319010) (lf 106115691372703) (lf 1892581) (lf 3424565)) (node (lf 3020251173) (lf 963883583378350274) (lf 13355992209000642732106) (lf 3506535)))) (node (node (node (node (lf 368669) (lf 3506547) (lf 368669) (lf 368669)) (lf 7449485359) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 84628054252200188107194376) (lf 119858981978166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730988573316399126) (lf 123709085573321) (lf 8389566565)) (node (node (lf 12819095703) (lf 128658162139236) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 139103322218715) (lf 3195149)) (node (lf 127005875298467) (lf 12953559217) (lf 130307766132933) (lf 3506497))) (node (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 129207314800843) (lf 9298240007368016167084)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 103367511432038389123694614) (lf 8389615707)) (node (lf 1008911880453079192) (lf 139100906021021) (lf 52232909938767) (lf 3375385)) (node (lf 101716168335497) (lf 55530505183301) (lf 1908841) (lf 3359063))) (node (node (node (lf 85772108734610) (lf 138548666662936) (lf 85772108734610) (lf 85772108734610)) (lf 132503030833321) (lf 15906480331) (lf 7449960495)) (node (node (lf 6241361947) (lf 125357748158536) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 14564384969) (lf 16980484285)) (node (lf 55528894308389) (lf 4362592303) (lf 12986944728738600517712) (lf 3424553)) (node (lf 10994736881380318609451) (lf 56630687883331) (lf 15638257865) (lf 3473761))) (node (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025198314593337364) (lf 14966989007) (lf 13577312605488510992432)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 122060556427466) (lf 138554573062336)) (node (lf 30239321546787) (lf 864796144299327646) (lf 1925351) (lf 3408183)) (node (lf 7315267629) (lf 44535120453701) (lf 130307900137643) (lf 3391851))))) (node (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 128106595147973) (lf 62129722712165)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 16040845519) (lf 974965)) (node (node (lf 4228112411) (lf 125358956118106) (lf 4228112411) (lf 4228112411)) (lf 104466155389082) (lf 1810525) (lf 3227907)) (node (lf 56628003266595) (lf 35738356228129) (lf 1053968771944300706) (lf 3359035))) (node (node (node (lf 13691617436) (lf 3375485) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 1663051) (lf 110016824868412175078228012)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 1080987069898670280) (lf 974903)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 1008927827197264028) (lf 3162383)) (node (lf 1035927981531652258) (lf 5033730115) (lf 57731273252903) (lf 3293509))) (node (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 5436448843) (lf 62129856929895)) (node (node (lf 120409073885339) (lf 119859653066816) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 122060287959238) (lf 8255266907)) (node (lf 11208532131) (lf 7084401006900703232156) (lf 123710025195735) (lf 3195163)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 8707854109071898132676) (lf 132507192058063)) (node (node (lf 6241361941) (lf 1753174) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 1008925627905540248) (lf 1720442135784570942)) (node (lf 99517145063587) (lf 4228309039) (lf 15101321437) (lf 3309867)) (node (lf 102816082649251) (lf 113812943986883) (lf 15638241449) (lf 3391845)))) (node (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 128106595147913) (lf 68726792478821)) (node (node (lf 963870386419859607) (lf 131953475846196) (lf 963870386419859607) (lf 963870386419859607)) (lf 101167217803412) (lf 62128917192783) (lf 1007735)) (node (node (lf 86441664369572614550798358) (lf 138553095848026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026781) (lf 68725718605901) (lf 3350935)) (node (lf 10847144907794660253730) (lf 11806208975238511067168) (lf 13134604257418583777316) (lf 3277117))) (node (node (node (lf 148439304618014) (lf 3473789) (lf 148439304618014) (lf 148439304618014)) (lf 12819243183) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 1523770) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 5839151123) (lf 1908953)) (node (lf 53330676293661) (lf 106115557187757) (lf 53332690034775) (lf 3293455)) (node (lf 57727649128487) (lf 13624713411) (lf 13208400238713586106406) (lf 3342663))) (node (node (node (lf 29138736029715) (lf 1245208) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 6241787981) (lf 62129856897071)) (node (node (lf 120409073868947) (lf 128655746220096) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 122060220711062) (lf 68726792364093)) (node (lf 1368227) (lf 35738356244535) (lf 122610245099679) (lf 3277089)) (node (lf 8560118009301034123400) (lf 125358017413317) (lf 57731139051561) (lf 3490139))) (node (node (node (lf 47830836371475) (lf 125355600674856) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 7449747535) (lf 1080995317913600174)) (node (node (lf 12684861595) (lf 1884262) (lf 12684861595) (lf 12684861595)) (lf 33539064487963) (lf 51133398278171) (lf 14093861976347205419070)) (node (lf 125905692598437) (lf 106115691405487) (lf 15101305049) (lf 3309873)) (node (lf 1053937981860438178) (lf 127008023060679) (lf 15638012073) (lf 3408231)))) (node (node (node (node (lf 11275534473) (lf 3391859) (lf 11275534473) (lf 11275534473)) (lf 3288719403) (lf 128106595131529) (lf 68727060930661)) (node (node (lf 84628054252200188107210772) (lf 109963377180726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855638) (lf 62128917192777) (lf 1007667)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 12839366271999406604316) (lf 3383707)) (node (lf 127005338443943) (lf 12953575601) (lf 15638241445) (lf 3408193))) (node (node (node (lf 13825851550) (lf 3383707) (lf 13825851550) (lf 13825851550)) (lf 16040452267) (lf 120410282221763) (lf 139104127590605)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 103367511432038939215151174) (lf 15571026104)) (node (lf 864779649745649816) (lf 103916399665309) (lf 6510338135) (lf 3227925)) (node (lf 97318121824421) (lf 1663171) (lf 15638257831) (lf 3178833))) (node (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 14027432139) (lf 61030076833871)) (node (node (lf 2214830107) (lf 117661166649416) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 48934106505241) (lf 14020088513050138345532)) (node (lf 29140078338083) (lf 35738356211759) (lf 53332690051153) (lf 3211559)) (node (lf 58827831861283) (lf 56630151028807) (lf 16175145191) (lf 3375457))) (node (node (node (lf 87421443301523) (lf 138549740404776) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 7449862223) (lf 62129856913489)) (node (node (lf 12684861589) (lf 119861129461846) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 104576584825608357357895706) (lf 1974497)) (node (lf 1026915284316102818) (lf 105015911309487) (lf 1925349) (lf 3473717)) (node (lf 7315234859) (lf 1035941177416278210) (lf 13355992209000642732074) (lf 3539303)))) (node (node (node (node (lf 147339658756124) (lf 3252619) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 123709085556937) (lf 8389566517)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 123709890977949) (lf 3244301)) (node (lf 127005875364007) (lf 12953559201) (lf 130307766132901) (lf 3522881))) (node (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 122610110881991) (lf 8389615675)) (node (lf 2617548835) (lf 106115557138605) (lf 6376087639) (lf 3408153)) (node (lf 128104447402121) (lf 1459208065542299714) (lf 62129454243941) (lf 3408215))) (node (node (node (lf 98966516703378) (lf 98967321215016) (lf 98966516703378) (lf 98966516703378)) (lf 132504104607913) (lf 14027432133) (lf 7449927759)) (node (node (lf 2214830101) (lf 126457259802696) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 14564384921) (lf 16980353213)) (node (lf 55528894341157) (lf 4362592287) (lf 12986944728738600517664) (lf 3457321)) (node (lf 102816082665643) (lf 56630687948871) (lf 15638257833) (lf 3490145))) (node (node (node (lf 118208171548823) (lf 109963242962996) (lf 118208171548823) (lf 118208171548823)) (lf 93091568007182266614972436) (lf 13893198023) (lf 13577312605488510795824)) (node (node (lf 2214846491) (lf 128657222615126) (lf 2214846491) (lf 2214846491)) (lf 104466222637226) (lf 122060556427418) (lf 3162371)) (node (lf 56627600613411) (lf 864796144299262110) (lf 1892547) (lf 3424567)) (node (lf 4094009381) (lf 48933703852103) (lf 16040943819) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bae263852d0a9a23a436186b70d4617b4479864b150e2b72574c5ef14952b9e37d88ea95cb17bc35b4ae3895623a2570c67d0da6273e4ca88088e3300bc39387188c7b18d44e7463b8c76009431e4adf8d7625ca3d5c8230f552b763518adb8c9616b256cc6f90dea1bec47988f511d61ae455289c10c960d344778ad783320a9256ac8210fe216b2569c607129223c2568c5cd14652b3e137836105e52b3649f86e715970d5444a4ac98d4e1a9444d4ac78d4a23f21bec023004218fa1bdc37d00620dea562c369158715143744a6b94ce24fa3f9ca930dcd070e2d887f10fe62084407883b0f0229ac37341c1838607042124ac187360e4c1524abf804600941a34abd82420dfa55dc4970c8e1714304867a95730a3c14580f700b92ade45d8311119d2ad615b826f069e0a5240bc8170d352ace2f185a2956309a41338892931305744c48a50955f0474267472790461c9a4c4c98904f52ab61d784428f2316ac3c8858c95571a844764aa984d209ea546c6a91519024605980b5008a0242553c6bb0c1e1b42552c6b914452a8e35c86d09543093c3414a9f8b7e163254ec8210fd11d06410874095272a4c41e4a9b8c02141254cc6b90c2e271453486d08f6320843d84a97905a28f414b4a958f421e12549c9610b5528a6004804914512a4636086e6951f18041834a8d896e16ac3e1c9610f852a2e53f879a951316fc35189c514761ba2522c4d314892a1e51d86e4950b0c8434f86d4950720f4540c68114ff203c4064a7d86aa1b9a53dc6070b1d29e632583d913be1b9253bc06b057228d41ad8783052d259614b896505291cae395802e94eb26f42af47df8fc21f7a539c6bb0c121b42538c009019e28a2537c6bf062e1b52536c0630095267635f899c8f7b1ef43eb4a6b8d2e0a52534c97b104d299e33d8a65906a298e41b880694c327a436a4a5f93d21b9252ec55f0daa296e4ca87d894b30b540594a578c8e16aa52ac26704f5294e03184ca94a31a84527c15d0b1d28be3608a2e949b06ac33e4a4b89ba1ada524c1310abd291e0c285ac948b125c2ae4a4386b6278c520c295147f20ec51ec8210efd28ee41d8a3990421fc23c1c7c50fc21e0a51bc0070012161a51ac6ad146906ce12781b2946b01ac25c4a33849e19f2518c2d313fd28be32486e4945b0b4c1544a2b824e158a514c4430a09289e420879f87161c5638a879e944b19542d54a238a6e1b92498c9310fd12886165828a943f125c33d4a1d892e1a0a50dc2d303a1286632a85ac942f0ef42c64a15895a1bfa509c34f052d284630786d2812f04ac02880968e072094381494d929a00ba507c267052d17e62fc85f7089610c2506c05104f9282e098856294130c2c1c5471b82f616b2380c71b003d1bfe38086fe940f0f6425b41d583aa075c27a84f3017602fc502c42f08562512501c3550dd51ece41187b294030ebc22c83cc8547051c151828e93ff06640e749fd859a0a9246dc4630791235e4fe88db09b6235a4fec4dd09c223e24fdc463079927e64fc89fb10ce173446e49fb8ba2172c43749f9923e238c2e7887493ef17042e1886692ab148c4aa49718cd225c24fac6c313c527ce2b680b293e30d844e049ef86b61b9a4f6c17b055127ae36889e9930e209a4f3c6050cfd1c5e38b88351381279629b89e38d4e0d6c37449e18a6e27044efc983096d277641087c08f7b20dc3de49db849e06d23c8c97b0fc90dae017836b0e5a20143c849d987b216aa4dac46d13691cc6196828a8e1f00bc387873093af0c5c17949d58d46197c37249d385961ada4e8c0cf060d273e31980268ebb20843ae49cd8242272e11c837e93931b544e3c9310ee9271632585aa93870db415349c18a6e1a9437449bf8dca26f64c387d6937708e401b49b993661e5a4dbc17b130126d623786e4936720ac3b949b18a8e13223f3c82b0fcd26be4bd87d6935b19542d949ab8ef620dc3ca474590461d124d4c3090715269e2f7898a934b1ba423b86e69347141c27f49a1805e030c3948747904a1d1a3afc33906011c4e3af83890e261e6a4cfc2cb054d267618886d493371a6c3b88837102926662a6843d0a09265e31c8026932b20ac414499392861dc24c8c52d0991263e16282a6931b0b1c154498b85ba1ada4c4c7eb0eed261e41b88348507142c36a427984f21a34141498585e21e1e38b878693071f04410883a8a7b1aa4255853d07be12da4c0c2cb055125fe1f784dd09951d963a588050ec925f6134831704f525ee41b87ec92f3187430f801e8e23099c41a883b0e2e1c443b887950efe09f41c58095052d25de10b81d892eb1ecc41187a292e7181c2fb49718cce00da4b7c60f0be925b6307893b0bea209c3fdc8370ff525ae2418969847a00da49dc69f1275259e066803692cb01cc038895e92c71e044b0c80f0fe5257e0c4818b126b24d4002495d819e13fa3f5c7130fd5256e035829692b3061414a4957890e13f24aac521004d254e19e863092a30cf419d8026929f10e4013494d8e521c1600f87050e39252e32385ac8dff1bfc00249498b06251e2c2800c928b001400f86ff10461c6a4a1c8370ef518c6318862f004d25061968300927f1a9c1b086e6927b185c49dc3210da524e61f784c6926f1aa42d54935805e1c0c412872892671ca401749318e2220b2497c0810995) (q (ReplayFast.packedGroup 6 0x284634f8b0e94071a9455249c58d46271204bc2bf012d27c63628a0292fb1a7450849778d8a27c24b7c5bf15b916a617285a892d71a7c53749578b86294249fc69f12f920a6362893e901f1ae449d480d8d7625ba400c5e514950fc610283f08e630b6439847fd83e625da3f8c4591559080e10182628fd304c415f838a8f8303ec2958785804a0d2a3a1ca650dcd1c661fe867a872b28d442740138e3215d437d88eb00261be447983950dea23d4562836d11321a9c35c871906de0dc401b834d11da185c3a188d50b96125c3bf8a670dcd1dfe57b88f28e871ae42ef86a7069a292c4738537138220ec41c882110561dfc3e088290da2141c28588e90d6e0fb41a684d109ca213c0358a350d320a740bd85bb12d6255a38cc8ef00260e541b688990d4e0d341c281a90df21bd437d88f311ea23ac3258ac50d721b9c41d8839107a2084415880f0fd21dfc3f88829101a1c6447685e715b21adc440874311aa2aec58c474384ce292c27288e7109e0ad44ad47198d72192c35385bf15ba185c2c789c5031619ec2c686d303fe125c3c2425f937a158a0c9c80f1001004e0c98013073a1c620c9c013073a097c479825b04ae064c47785bf0e8517f62fe85028eeb20843ba47c78a7e23a20e9c82b0ff9004e0c986f911e6004c46a85c50b9623bc09cc57511d9004e37a88f505c21bec0c985bd00262bfc09c8309065a22045828a4b11cd004e37c88f30dea23d41708ac503a6226435386fb11d61ae43e381930b7a292c4738aa5107220ac414801306121b4c3048b198aee23c2009c2e115b222040c985bd1496239c0e9801311312c5e1e385a2962b046c1804b1383ca0bfa393c727005d2c4610481ee961f145419486d4961b08a4113829496170da429d86e896130144194827c8e47007c3ea8722960714fc25584b6819303240064afd8c121b4a57cc50b11d12b1634e869f11da2b644404979892e299c55247a5848207420dcc80d101e1f720c9c1d31132064c47386ad0372235437c86f50df623cc47a88eb092e1f1c552883d101e203433d871d8c1225e20c9c7c705c206e446a81d311321be437a86fb11e623d447586a7092e2b1444087a509be1abc42782b50e3a064c47747a58f4a1adc2ef88ee95ab28bc4f48a72832706e400c8ad5065e0e740e781d1032615d40bc4ad582721c6612b825b0e310a6603182988e3b220444c88d5092e1a9c3d284df0d5e213c00c871d0cf62aec4bcc617106b23c4394c57711d91c7634f82670d721a9c4058809100e208441588370eea1fc441488350dce1b941b383690a7200bc39488250b5a1c740bd81cd02a609fc13d8051064e25e400f85130da11e963d288ed15a7179c35b47a58d72185c33d880b100e208441b87f1106a27141e887a4958b1bd447a86f911e60b8456c873111da054c57c86170cf6202c4c9c8210fd2163a3e3c6f911e6192c3248af511dd06e617081b88e3315f42c087188f4f1ae436947a595aa1b923c2c3a50f091c0e38180048f0b19f433d8251089a1dbc1df87d50f4d1dee40f87a48ef31a6451a47738c0e23c21f8c14902f106e60dc825704b60e741f8874391da15dc2bd871983de0bfa1f8c1b903a622645698af904be23cc12086ad07f606a437a86fb11ea23ac1f8861711de2bdc55285e994ca19f22d4c01509ca02ca1d0c6bd0667142c36841b983a622645698b0915b22204581830906660cc419788f5004e0f1c34f82670bd21ab437d86b711d6134427286b9109e01ac15a83a1081a16a40bd81b90532168c3be860515f916a629b869f04ce1ab40e4815304f61de43b987a110561f1c420877d09762a9414c85a90c8a1c621d0c26703a2073c0a9817b04f6264c14c40138742049413385e90d5a0fec0d486f90dea1bec35b88f311ea23ac26884e5109e01ac15a8013053205ec0e7800f081a026c3a187e1107e2a94322864b0e3316ec477401380d614dc35c86ad0ef61e1441b87a10fae1cf4420856301362a94562848f0026194c38c4b0995a617bc5818309065a0ccc4408b0511e92c1e035884e960b074c44c826711da2be435686f915f623cc42786b90c2e01ac15a86d3105a20843ba877f04f60a640a9817b03912c0e2f786fb15f604e2580c64b11dd2bfe2f78afa95fb20ac41486d295f7139435b4af98d3a1db637a88f487e3192c35683850dea1bec47a88eb0d72185c552883b107220f41f888211056203c3d287e90fe220a4406881f0b1e2b74369867d0eda062c0ff825095ef192457ac57d11e12bce35581890b592bc632a86e482730c0409c83a095df0fa42654aed8c1223c256cc1710e612b5629684c695a72ba447343f18c9620ec41e8821101e1fa43f8880d0b1a271433d844d074a0efa09cc11101d604e20e9cad307e2239c16682a5033223bc4e186a303221be437a8ad515b223cc47a800d1072192c2df86b9009220ac47687fd0aee23c430485f703a60c1a575c4e10032074256ac6f911e616fc2bc88ec95a70fc447382cd054a0664477817b0d460b3437c8ad911e620ec3258ad487e30b34152819911de2ba446a83f10b8a298e37c88f287e30b344e182a502f6066447781950322022401b8087001a2ba446a83f115d6136c47586a30df21bd447988f50c96125c53188ed0aee23c455d87ed0b59298e3258ad315ba19ec3f6ca630fd9) (ReplayFast.packedGroup 6 0x37c06b828117970bd40aa81da979321a447a86c504d21bd437888f311860d5418582bd049e0e243cc87970f2a1dd43c4898704fa2aa45be82f30dd21b9c4d280d902aa042429886530c922dd44994bc78f5a0f8240bc4e5102d296604084df14b124e626e8938978b0d54461431585820c545be870497870d5459ec30b16792f061aa86e88e732b14281431384d20c4c39c4bb7976e13f25d1cba305e52ee62868bb8977f0d545dec30b0fd12eee249860b0cf52ee605d84f487c7014c001803b07c612f25dbc11b0a052dbe58e8b6e976b158c227855e9767066c15244058f121e5a1f2c01108060f94202413382662c742b14bb188aa1c12506c76303b50c56134831514192ebe18c86d303ee0bc2122c65304892eb61b2836312650f5624683d508052ce61378b3897570d545d4c311174f04c41c54b878a622e1c2ae89330e0a1c0c22384b109e52e96285853112d627a43744b43968623ba5d1c1050082030a3c5c5c30b211dc6083874a81cf09a418b896b0da611543b887d101ba039c179827d0eea1e2a3e8c5170e1a1f425d0c02903b52dde134831716ed2e7e2f588f296ef284441688270eea1e1c5bb465d89d209a418b865d0dd220ec41c8775147a26543c4829712d60bcc08285130e95197627482690a6e19745b688e7132a213c26f899094df28444e38a6e96db14e429d8269062e197441688270eea1e1c4c3827d05e60bc4373804f16d9197629c853b04d20c5c4b586d30a261dc438287231266200c32e86e7107620e43ba87890e960bca32ec269062e1974111865305e218943c58775103d1dc61348770965f2cbc0294b9d8fbe157a248c51309212e6e01d84af09711ce60ad82808c2712342b1403f862e1dd4134827d16fa25ac50885130e1a1ce4029803f0e5d10a61b1836504d20c5c29c86e30e5624cc383870516ea10a430985f4930b22644278b9911cd1d2e1348b7d04fa1c3401e874b01851dc65be81f7130a1dc25ccc4df16b52e5e4b08724970f14e45c34b95911e192c4454b93911a19244474b91922e192448a49918efa20e414b86e900c626425c7c373006d1cb639687e50b1d2e365c584cf0a9a00da5c5c3f3006d2e2605b84fe844f087411381b0970f26d42ae4b858c9623323b2c0c30eca076a5c1c91f0c9224725c0c8cf0c9223425bfc2e305a2211a5bec31302b62aa25bdc4dd08492de6035884296ef09f406c82f296eb1d1c3b181db05ea00f40614b73802210125b8c619092a19ea5b7c1330ac11d26420871510721e2441d877504d20d54185874896db088c4d04b6b89021fc25b4cb6505e52d9e0c28a4296cb1d444204b638a6223a25b0c49709b215725afc4b30e0d0f961d283e496bb125c324867a96b702042644b5989621f125abc509092312442ae4b55849e0e225a9c081054d2d4612787d4969f061450c4b4d896612c405e8934969724a424b88e0967717542f18b3b092e24925a4c7df0ab92d1e47584d311a92d164c186e49687192c4794b4193821fa459fc71510812a361ec8a8c967b093c15e8388967717542f288de8e9309f417987e90716035c01e80ff0186014c39b874896730d8414b4b378caa1f1459ac8390dc90916122868096670d941b1894c8e13014c3848738966302fc4a24b2f8e6e1c7a3e7c24f0f9d2cb600287a896571e343fd81d50bed2ca635288e68e771cec3954b27938a2c963e28838964711c41f180050f5d20561858814920b1b1455248f791ee241429f88f891ef14c429b88f6959709bc14a4aa595962a920f0c1e10c052c8623e848508452c7e00683b509952c7624a848f12992c6e03584ba961f1afc35d88ba9617047c04744a788fa129a584c1310ac12c1624283f894331a8c50c4aff954a2b2c4e286a311452bde1aa836111292b2e37489c515952b764e288a7145e229256cc6470be92b1608d80d0955b183c2c64aa59156278c44948b3916624a4307891e938b1a9c1b086e88ce3121c33889ad8062154a4c4c11f011925f64be88610572210a4bec2c3056e211a459c6090c2e247241bc087054d20ae35e86bf1165209618b86bf0c2e207c4e386d29047008c0684821908a0b5443c481f82ba24fa40ec5bf10e1206e45082d510a92066147828d041e05da40bc5dd0d6d205613482bd100b057413d47e18bca1ada3e7c6ab0f9d1f5609882c307211f3e137834f056e061414a89ab07111f2e2e189888f9316fc4e247938d7625f2115c6a31359080e1158202803f1e4c00f40058f260012017c7d5005d1c2e3ea870a8e432014390470d900a1c32384c8050e111c1e40f87068e77207c39d4737903e1cda3b1c8250ec51cd641287348ec3208c3b0475590461d52397c8210e5d010e41080428f8b20ac40b4145905605123d0c82b0f951e2641587888e5b20dc396478d906e1f22087c7a1021d1d463d0878c8e9b1f843e747338fc21f1234dc81d0d351cbe40c869a8e5b205434d472590361a6a0a2c7510289043e3a6810e80871ccc021402f8e5e00ba390c72d005d007e392801e8e3f1c7c00f470d8e42007a002c70d00091c2e38580048e131c2400247078e0e00124b2c6ab12c9075636481d483871aac0e14a998b7e2a62388c2b50e2125e6352897894ef1ab453b4a438d4e290a4c4c6a1131124f634e893c92db1aec4b64a6f8d3e2c22528c6a71615))) (q (q (ReplayFast.packedGroup 6 0x29162ef86b6940f192456f43698d4e0da414b810b0dd11e3e353836900ce0a5a386c5310d861ba427a834d016e0c02218c3a708610cae386878f065500ae2e6802a936b0e3c0708388926f14bc5224935832a0dcc155481f86b60a523e8c6c514f91ede35c8a848f5f1abc2b9474f87b21d3a3c8c6c314851dde356895a8ed726f452247638d52281a3a7c647126d1c6631183230db11c3e0af858e8dc70f741ef89348d070d0c1a280268aaf0eb41fc449989aa14d458d42078602081c18344938b7e255c0c287e512f62b6a10fc3110f9d076610f814303b111be1808305046a2c42229c69d02ba264a226c35b04ce2a5c40740038b9a185c1278839107a265453f80030d050ff656887e7101100ae350881f0e9d000e30b869d0da60c8c19283110da20ff4227802b08d211bc23687d10e3e1c0456884ab0ef61d144058809153a1e8427c80c100060efc2c643fd8da61b441928323089e1dda1dec9f114ca2b4210dc2cb13020a940228379011907fe22483be83f7207c2c641618d3a0c9c31186d2821b1ae430b869d0b7e1a8c32581610dce1b94086821b03f616ac3c88a990fde28e422987e7132a202c2c786d30cf603a40ff8701136a1c9a0fdc64b0d461ae40b086e704361b942df86170d3a07ec4058809153a26542c7858d0da21b4c22980e903fe0ff2128c2cb054907ee35c864b0d460584372847503f61b9c10d810d0b7e185c34e867b0e4e1c3c3db87af04a216343f5882f0da2113c2ab849884a311d41d2844d07c214dc24c41618c9616fc35c86170d3a20ec41c883d153a28e44ca8a7f0b1e16344b786e30da21b4c33e81ff027e114c10c80e90e0a1c8c3b5875304a2203c0b041fb8c961a8c2df86b90c2e1a740fd86e5107620f454e8a7f0e3216320fdc1fb0c961a8c2df86b90c2e1a744058809100e2a744ca89870b1e163436886d30dce07fc1de80e904360ff6382876283f7192c35185bf0d72185c34e867b0cfa124c1fe858d0fca1fac4c3882f0dce1b44369821b0ec603a40fd87048437192c2df8617044a086c4b787ed0cf9293608b808a928b15fc2c0800c8ec711d42cfc10d126515060cc82d30399013e027826d04f90eee19082bf0eea2a7434e827904f60144027826b0b1e16443108623077625121b1c59f0b42119a0fac54113a900fe01f886881bf05040fa81da807f037c33b876311e629bc01f82bd14b5039e06e87d0807f0c5c36282690aaa29ec073882d104e1dd43c38987127e2df417882f306c61b9c0aa8109007d039e3628a4d01cd29ee3628541134a27a40734a6f86aa296a3b1c8f30ec6296e37d88c2949b150c2a083170d8a09a44b5831909da143c28882f30e0a1d44499884106c5265e3a8883281bf21a436282690cee265c37d86f3125a234c1aa830b057a037a506c5cd0e9d265e4cb88f311861d8e15e8762932f1bec33b474f82ba29ea06fc0df0e9d0bae17586e6903f1fac39243638d8a0d8c32986e68fc718dc4cb47778932007c3dd47718c0e16323b1c6c506aa1d3c59f86e881bf1e643cb87950eea1e244c38b7d15520bcc06f82f08e9f0c2c5aa474b8bae1ada3a4c2c317550f9626c83e48e430c6418d87010a261874368431b8a2a0c6c36a461f87821dec38f43198632187c36946e392de185c526858e8cef00744404675858604c41c7465d830a2b2a214c61b0cf905fe0bf85ac87c70d545d3436594b6159218ac7150fc50c4e3ba827c803b007447541ad89ca1f8206fc9a50dce05540848223007f24cc3248a0c803b21a45e4801d007e1be406f86c5174a230c47482bd0e922ddc37489c10cba14b44c240df85821b145d288c301be1d24374403f807e06b429b852d0d8a2e94474898505662ddc32e41ad862e1b143748839132a1b4c38e88f2807f1b145d2803f01be1ba2099c9c712d5037e16086c504d229bc5d28b6c807f0b041348a6f062e20ec41c8775132a1e2449f8b7d12d61b4c17982f111e6055428986090e461d2c3b38ba0803b0d5446183610df200742968537007e261206bc9c704f900fe3628269058229bc2988317007e25ac416882f104e1dd40c98787127e09f45be80de807f1b1413482c114de1b8c29c85130aae0c54479401d86c21dc45bf803f0d8a209c4c386e5105a27743ba80d7003a0c4c1b1836106ca0d3444c88f3109e19443258bad0e1e1cd43d78b5300a6239c25783e309a62e6a06bc03f10621f7c3628827130e1b9418b882d0eea1e1c54e81330d8a1b941aa836306c20d941a6889911e6213c5178651175a1c843b1874f16a6239c5b78a4501ae23542b084e50cee19d43f08a4f11d904ce28a851316661944479403f86aa0d8c1b283170d8a25ac50886d30a2623cc30f8617163a2ccc38688ed0ca21d3c372883b107a20fc51c803f14fe1f7c09984d108521adc3f086810baa23540d688ef07ae16c23b8c36306c20d9418b86c504d20b045378771105a209c41887750f0e1e344c387df103e24fc13e8b7d0dca0554027889911e623b41688a2f0ca2192c5d68b3311de2dd428785d5170e134435b47718d8a09a41608a6f06c60c5c4b586d30a26142c47986090c3e2ccc39186510ece1b9441d88390eea1e2449f8771179519fe32f83d715262752214c5bd0d6d0c565d68b33062a092c30f877714fe19fa06fc04f02aa10a206bc01d04d2) (ReplayFast.packedGroup 6 0x19d2653c167051532961f18b3f13e9266e40a86a113350bb641d883903a61cbc17685f686630c1408c80d2865f0cc41978026994710ac4a6417d856e09c40be881e9057078c17f46658d3a1a7c44446638cc6199401b428389d220ac141432b84020caa2cfc30505fe04642cf4ca185fe0c040f28667818e009a2ecc5d90cce0fb42dd452f895614bc3b1404f857e013a64fc211052132761ad88d09937131458547f38d0e1a2432585c50fe5326634f803e992f03ec1a44c95939e19ea58ac0f118bd12360908b1488070f5c24684029927001c4c082cb008a2062648c4d30ec5323e35186ed147616b250ec6a30c9628744b74a7786b61bb234bc6970d2a14dc53b490f8d721b0c4874c8d8c06161411a81ec97f303e414647f592c220f43fa87330c961a94269853717f21d8a3e1c1850b9216ba26bc3d909ae1aa43a787c30975322e04382ac991300240464c5f822e317a643c0c706093216191824d0711320e12081ce9903047402541c5838a005a63fc36104de0a7263eca7f0cf9297e35c8aa30d4e297a63dc10d111d2e760988b9c98f313746234c778fa227a46094c75810a032c0254c7389b6131a638c6bb14be2a9a637cc1318db27a45e04c6b8caa3072634c2d10549319e43d826f10f1319622d844294270ac45094c6385620af44304c61804214aa62fc04901a1317643e8879108a21ec15c834f1751316e2e085bf11c52f6e4478bdb1115316657c88ea88f311e422b84a498af280428284fd01e2118c2954c55824a16a25cbc6c7172e295a629c195054904f609d813d01e60054058414d85a60c1c0a681a298a31084211845f0799313e11781ce989700540e7423b847600da59bcaf90da1124e30b84928e431afc3904a978d462cda4adc2b912b528963538a96889b1a9c22646118c22312a506c6a1141919b63518a248cd703b401345298cd600d433645258a4a008c29449438d5a250a626c6a913b100fe13b803e975f1afc5d74b378d822cda56ec6c515b92f963548be492b71a944ad49938d42264a226c2b108992ab634e8aac920b0ba44824acd8d8a2b3261ec6a518791516352854497831b145e0481f8d4e207a36cc69f0db1056e15e815a86371afc18d47198d3a1c6224cc6ad09310c6635f831898971a843874bb98d962ee21eac4d307a92c8e1d48b2298931b1c5ac4c318d7e30c2553c69d154d1d3e2e2874e97df19545f74ba18d4a2e825d2c6a5174909fe350827e83eb1b0c0fa49c58d8a271240ac6a110292b3e3628ace926b0b3449a41ff874e07fa623c47f183129360248a4c979701245e54c4585aa06b2621c69f064229561588a5498830d6c0c28bdc952f1a7c54b4c3f8a62142c2ae4c3d8a6e28ba61dc08105920aa261ccab9181a001c5be4b5d8ba22d7261bc6b913c911b6382846c986b0d6c38889e2986714e44ea42db85b60a3a618c69f062e1b4a617c5d50d6d30b60a4817698570ce43704c2983220a92613c007028e2ae2612c13f0b1d287651d86ec8b171acc15341b58b9e00441618131049e125c2b187db0fba1d743d88a7f036a2dcc2c58a1c984707f410083908c2714e43094c218d3a183c3c9858f0612054c1454c1f828e05da60ec2b70d4e0d6c2e181850b5a1fdc4b08a95107a207c34b86e68e8719243a18ad09837142c4fa89e9154527d629889f498330ecc1fb4c1785aa1ada5ecc24717b115160348545097130562e889db80220b0c4ed4c138d7e0c443694c1182a6163a4adc35b12b510fe21f84fc981f093c1c84943930e250c374869712b5303614780451571302e1da83f69813033c1824c078c1e163a602c961107a280a53ac13114e9300e1d883cc9803033c2814bff9012265453944938d56124a5fec7c50efa256a5fdc4ab164a2e825fcc6950dc9155e211855708492fde1b68bf701da25025fbc2c505192fd619c82fe97e7181c2fa4bf191262d3c45d4b7d85522df41534bef8d462a425f4c28f051603dc5f44bed85162fae19a8337004d2fa6109802697cf177c4c54be592f616aa5f1c2dd05be005a5f0c4e7002e107a232c46501f6009a5afc4b116bd209634e882497bf1a24305842b0be9285e34e8621142d0386248855d0abe1234070894c96571b1c595421d8af215ec00641018dce2694080821d12652f7613382b105292f6e323888c852f19743568295052e061403588568cbb23f445886ab0cb91ad60e586b5038d2f66126894c97af1b0c29f86e497ab08341314bd381de03422cfc0f101a511b6236859e97a30a3414882dd02ed2f3e2a2835f0dd92f3629b855c8db30c8436c42278306089c2d6427f82b209ac13f4133826624fa5e5c11701192f2629f8a2e86a7153c264410f817a0d4c0874ba589562e925d6c241071127b603189ec974f05ec0e64ba58a7e12e25d0c6c30a7e1ba22a0c4ab0a5e12e2081c5df0a81040608081030dd12e1e1178262859f0b3c04089c296ff1a8c33b4b7d8472068a5bbc69f049e0c845704b7587121b4c5b7c9950f2d2db635f86d2844b089410c838896ab0ce41484b1b849e2b7e24b868082b70c740ad827a95b70c7413d81f9071126a638a89a8953308f41c04a9786420d6c13382b1107621043ba8a3d0e2a09ec14a81ab83562a4e190838894fb07bc18243598d5a099c158835900e60a5a504c2b1069e282253dc6491521)) (q (ReplayFast.packedGroup 6 0x1bbe51d86ee9adb22fc493892b1152195441441f1834a07c411f4d6b916e0d544654d69917e0d544694d678caa1f4262ec8bb06aa233a443cc5d110d35966b186e7147635926b1cd630c9619244914d658dce20f453f8681124a238c4ec89009ac7249432a89289ac30b641464d5f8a9212226aec235045e08526adc60911a129f61bb8a7c86c70e0409083629ab300dc331843d0c05355e4528609114d35563238b7685f3165417c4d53940622c26a8c9ab1951353e5b0884e9a9b147c0134d4b904632626a4c8d511e6239c47783d90fe5351e4c38d419a8223c26a2c96b1a87223c539888c9a832fbc4774d3f81f203ec1484d3d858e0a3a69dca731175273e4e78aba99eb33d44474c8d9256239448189270e9e24b2601c2c9051d0dce18b831110f90d8e01981190fe2141217cc2f905fb118c60142f986e6179417c8c8d06c60ebc17e42f9991a0d8c17c843f12ba003269ccbeb052125a651289e286e70dcc64642fd92d2180c17e8502991b16546464cff823213fa646c363140233fc69c803709fa121c6018025191934e611e81e1191934de51d8bee9a6b257468984fc9a6700dc2408c00993334b433b8c99117d34c649588a9124e2d3c43b4d2f91e22bf44794d2d91ea1a7c4404d2b910200fc4574d29899e131c26f8a4c97e322e45f888629a4f22fc01f8890875f11641d783c89a4b22e432588bc8cbb226c32e886a9a47245c4898915113e0f3c43643638b2a0d8a690cc0d0551135e47888e711322354477884f09ae23ca68fc8c5118223343a788d09a3b09a418582f29933220464c88ae9a371a8c4934d19919e2fbc4664d13875e0032685c6770ccb19946854d0d858a2062685c9210d42224266cccd9178133f64958655124d104628180cf00190f3e0c2894a86c70d8c1b9ca0105f2140c06783b100190d8e5008cff05f20dcc1b183838dea0dfa1b1ca0119fe10441c1837f1a160f3c67d803709fa15342a482d10bd617742f788f5158e0d8c67e4d0b9402140a1b9ca010a060dcc01883cf0bba28dc5e986e0882f1b1436088ba86e700c45008503079e13f4296834d077216f466a8d1b082e0dcc2ee85ef1a1933ee0238cfa882f280428184fd19aa00c41e78417082614b411c834d077216f41bd85dd0bde342c2a38ac7161e1ba441d8839153a26543b888b31a260c24165898119260a34046809f1a31342e685837a961f2c3c45f86c91255346e01885eb079d3466024808d19f602d23b8c92112561dc449648b391661b4a68bc8231a2b19dc45748238d4623ba1e7c3cb079e002441144118822117c1e74407804600941a443ad880e0eb41e54d1391661994374883b10722a744ca858d0da6344646583211111135e03584d69a1f093c4654d0b86e61bf22c8c6a10b21336659f8748980f22cc68589208e731a7460342f98af61ce466c800b069a0ee42de8a010796161427e8121006e0ddc2ee85ef0bd60be42968cd51a1b34046778d090dd220ec54e858d1166342e495860712590be637082f90a053426437891b123a22845f78d0794762d3a682c8f11132230c47688f311de21a43248c1c8e73002c0038595079a2804011873909f9340e35c86c5117d339637486e719c6192c6724d018d461a9c4514cd599aa23d267fc1210232140267ec6650cee22dc45c810d117933ee07680d099f3222c4418887111e21fc3fa8cf499ef09a44eb4cf59116220c446874f10fd33662bd8cd899e721c445c88cd167a222a058c0b1016603cc02f4cf1922622e4466888b177a215a66cccd9006a00cc0058007069a0ee42de83cd14020f2c011802501a20dfc2f585dd0a0214b42a68487158e323437a88f50d7222cc66a86e910762a742c688ec99df1ae4360892a99b333640058ced8bd6178c1e54ca785ba329a675c2dd051533a60c28c8e99cf240c29b891899af335c47d4ce5922614dc47e4ce3920214dc48b4cd98af63362670cb3f1951337e3fa874e99bb2494543892899b724941ec88e299b3002c1dc85bd079a28041e5845f080e17742f78cd90a9215342c2850305f214b437088f50d723354459834d158e336c374883b153a28e42c6891d123621bc5a788a099b70db437e4ac791ce1aa45634cd98b0a14a42444cd78a6e244266ac69d11d9334e473884f09aa23aa668ccd10d5a1aac47e4cd191361aa44514ccf9276230a19ec33d004d321e5f58c8698ff1a9c63f4ccd8aea332e26584c9090a302a085c1270abe042c04d4659830619642d64b31810a133a05dc0bb166126fe1f789be9993280420f4a4f8d0e293a663ca0d0c0e0ff2662c037033e322a661c3171862265e4cb82f299830c7c1c84b1182a22c4265fc37706f200da166c2cd068132f61b683009977021c4a24969890e04844b44b8f810e133a1bac375171d32e61638ad6996f093c5704c7d858e0d0203ac60918f900ee01d8074996b0c445d48797132a0a0a131c1cf039a082c1314cb3858e314a251c02301e6128c2b94cb195722ec602e802102ed26fe2f085ba88f711ec1fa4363851e0a3440c8363067d253e4df856086830664154433f86820cfc013410189fe13f4063894e81c70c8435c8799105a20ec549838b101e2a140fe810101c62ec2657c389137209ea589c2d505a6005a19dc33b162532b61638be8995706440064a878caa2a1c50c4ca9849e) (ReplayFast.packedGroup 6 0x36246b343f9886a10dc1fc4dff96b630ec5a9854d0a9e26ea6cec48b0d0103d649688d31b3a22fa079c0f301ea0a326eec8491096267442e4dd591e6043447a4b338a0a03e46ee4af1846a0c0214dc7f7152a0a6a498c6c115e118460ca803682c3184449881608f73144c3108aa28c5718ac3dc45398d7214e429d831b16661c046ea86e69bfb03e40134c819bbe320401b4c87990e009a3dcc33504ba07940b682148ac31ee42b04dfb819e377c4cc83071bf3153c0f480369457007c38287bb145537de32f83df0b5528ae499849b14551586499849b02521582650c46b0b550cf6650833b067937d634186e096670c6c5994de18c460c8c3d34ddb8d7214e429d89330e0a145419286d4985b060c33085ac9843146c2334137840a30b2088c7e7132a3082075c11101d604da656c1d3132a2a9c6f0880c85db20e41768dda92bf021c1f4800c80eb1f4412780751079041665684071b0d01061378d1d14260414020895e9be7371433d4df1917a20a44534def8a9613fa6f6c1931079019603286e2996f0c4465b4deb80f20032205c4cf081613224a6c31704d20bc2095c12b12990eb62bc857b0b2e0eb4147459d8b3a07b264ec6e90dca32743258d089bd3110c6004de7830a2d3c1338963103d259e183823f12cd3796615817312a927ae4f586e69ba3033c6e8895c9bc713fc27e80c7086e009a6f0c507084e13f26efc0cf12ba081c18085051a9a03ec6eec45b0a55376e4ca8afc9a9b146c6a64dd986ee00da6ebc3270da9375633087269ba72e3c10e42558e4e1da412a443b887600da630c02518c13746282845b17d6373e1808305046a07ba6e6c20f0695372e16c88189b9314dc4734dc790d623f4523889a9b8b23ac24b88d494e729cc4784dc397d636826e0c869030a22626dfc88d0f6e233a1e5cd39040a0f2a6a7c8eb1a9e235266ecd0110ea2494453818519b9364e4798a8190d223c447688c3198e22023eeca810fb916566c982fd955622020f6c59505fa07b267dc8ad10ce237c44b8ab51181114e229882c83c7078c18341ed876207b25e9c0d119f62f4c0108bd09b7b1c546ddc8eb044223ca6dbc54d0a9e00da6d5c4870cdd366632388f09a3f347c4674d358d4e226268dcac71b6933b645f8d1b0ced2a3e63585a09507261c415cd990dc91dc6440815d10d10f2e5f582fe87731ba417c8a2f19390be646789e3114907b60f68a8f09f907b66db81ed05f22dac60083b90dea1ac43788595001a36ac0a782a50795199e54186e487970f2c2f78d048ccb248c47088ff122a24a46b183cd8fea27621dcc6671b6e0f341848dab0a5a0ee42de8ced0b2a19946778d630ee21b9468d86a312462ab448d4771907620e454e899511661dc2333cdb703da0be46dd8d351056199a6ddcdbb02a20bfa6ddcb6b082136e64ae89469b6f07b42c28411151f165450044fb89f62a3a6dacd630dc9199e27e84ff08b2199a6d9c8a506b6233a2f4ca2f0c9217a2506c267114e28344304da584ce220264ecc9d114d3426466835b1145303e1908afc905f24a44678c0f10e51fae0f583068b432284465835b1a110f361e689fb0bca236a1e6c1ed05f216846008c2b077216f42ca83cd0796008c2f585ef0bba00342c28db306120cb46038cd511da16343f587e7105e20246d28877124e24b449588d30c8e2b426d9c2ff029236826d2c79311e12ab655689310f2531ae4778869118623c463588989a27192445345a188b228045f585a105fe0c0469c80cf0cd6078c68941ed8b2a07b44fd86e10dea369455f83cc9b4b07b42ca89fb0dc21a0c22c86b1079617bc6338da49b2719dc6c88d93116e218c43d88ab0c92331a4d6c035135936b64938921125a21dc46988a9158b192c60e4413833e0a921d6cd7716f907b60f68595079617742f785eb079a008c50089fb19aa0be41d68d011a550eb635882a718be140a0f6c595079617742f58413079a008c1d68a0113f636b427e850303da28dc5624dad8b2a0f2c2f783cd004a28044fd86fb080e36b46d8c14b02ed29a65348a729b5f233c45289230f9e21ca6d6cc67052136ae2ea85dd079536a648d8871119a20544454da785963696147814b1031368e35488e6968f2d1c4734da185220a2c16f805c98db31b44ce4d9f933a27a43e84d9d8c961f426cdc6b90daa0dcc43d87b711552ad60c28ab49adb1b145e08b850dc934c66988a3b1ad9359e48988b51ace23226ccc6e918ba19546c64d97899212141fb4d958c1229aa6a9c6090cf92b7656e8d531175364e45e803f111d364645d803f1119363e024800c9b1b22e41aa88cc9b1719c43724d53945e22f2511ca230fa222fc6a988b49b1314dc4584b85970a23426c3c2c705150bd634081fd0cf50886427886916a2230a0edc2f505e608840ed4d859162226c462834f0cb9360e47788e711d6324446a4d81915e0c5c4404d0f9a1e21ba338c6710c96229c4e288bc8ce322e44e288a283db27ec1e68a01004600942818bb718be2b1400384cb0ce2154c301803503d925ae45e896b111d30c630b8c309aff228408688a69afb04344684d7b91560d6c4494d7996ca0bc26bbc0450019288e46288c91a06288a6b7c4cb010e251a633c4fd1ade140a558cab118cd35d647f891518ba27026b9c2a5001a066c01b4d7186c222626b7c11b19f5)))) (q (q (ReplayFast.packedGroup 6 0x34ee15c8ba899d323d447388c30a6e31b25c2c8f510d2239c4278e3311852cee68588ae8ccb33cc4dc8da885d722dc431887b1156331c45d423f9112217c568887c810b0bac37982eb010a179411f866495db021c5be46658dea178c2f385e50b7a2b1c33288f311de2b1632589d91162218c45688b511560f6424b824f17ca201c34049d9968e19dc46a88e70d161b1453c83d90a6e1fcc1aa88c88ccb179456386f50bc6179c2de874f0aee105c47985ff1a1221c448988cd1676093c6b245ff9ac6105c563866513b220ec1dc8acd1acd028636f8d3a810b0bac37980a10bfe0212555c8af1102230c57b884f159a122e185871083db2b14479408583da3404042848a814307b417585bd155617bc2f688ef11e61bd40504aab83da34040428aab15d907b617586f303da17bc11f8b8499c31a8c3258cb7915e220447588c3130a1f4464ccb3f177d2e160f685ef170a23bc56385bd17df192c205c8d511ce23ac3fa8e0283db2e14339808505d617c45f7840b09ba021c58a84c7076611fc006858503d92fbe5638aab883a2aaa5cfc67711712aae33988b711122aac01f441d883a19cc6954b8595da17b44794aed973e0bac37885f08917122c436c8b711122aac00e448b9a2a10763508880810b021447743cd92c61bd437980a19a02192c05088b1115a0f3445a40a18c961074566408595da02142ff82eb0bde16f445786f3158e1bd432580a10fa2107641d8a391c05028632588c1118a0f34464408585d61bc42f88085014223cc37a86f310da102c26e8b15098e0ecc23f81ed8886008c2908c5f09fd028604282eb0de607b40508aec83db0b2c17586f10be2372c2058b1502960edc0d240a1958e1bc46b186f5082e16f45f78b8511861bc42f884e5059616f43e8883b107220f451c81d314fe16ac2d683d102f6260447888690b7a093c51986810c0a122c0f6841d01420a3436f868308ce109c3bb4b85958e2e145f7c8b1116e218c45a88bb115614dc12786070bd12e1656388c310d2105c5c28d6b1222215467087d0970b0d545c289150c0e1d0a5c2c3550fa220f44208a7f0e2a28cc654860710b12bb617589638de223ca042c2eb0de2021437a86f311e638a4436c86d116e218c4498ac5115521b64b1891110da227c56288c892c716f44b1886915da335c45086c504de061415b8a4295db2b1c44c8185156a1e044b0896e92c7231444a8865170a2bdc29b8ce885d70bac477465d99a2371c4b1865c94df2bb465b42eb94de0bac71b85e70bca2fbc71186a3193138ee5bf887a80830d3c0204e1989fe13f46238d28887f10fc27e8c470b0a2e3c0064df18472069a587c64b1259276651c89d91b8d087e10f88ae94df23d41758e3b1c6e179c2f28bef0b7a29bc55bcd011ac62c3c37d8c7307a22bf455b860914ae258451c883d10162b3470c4ab7956e22ea587cd6315fa2c3c47888af0c12358c683c8991b8a29aa57ec92910ea229c6838df094df38dc3a7c5e705960eb2175c8f51c7638dc2f28bef0b7a23545878ac71c7e23cc6b18aed05d6352453788ae85d7239c45788f10e9e1fbc4b0899503a620f457e82eb0bed38fe479866511aa18246b188eb12f2239a71ec981133e05ec1a68d371295199656386649c7715dc71b4e399ae23522715ca39189a239a6e5c2cb1c5517fe2f7823f8d5e38820d2cd77103102162f884dd098e0fa41f5840b1c52161458a8085034a35dc2ff86011b960dec11f8265041608341484c95992a1b4265bc6bf10d232dc461421f91e621a444c821f118538de5f78e359baa23b25f7cbef11dd38ce29b8cd897df1bdc5f747338e661a6a718c14700192fbe5f785eb0d5e38843e1c5e30d4617b44578d0b1c521f0a4f0c6a307b227823e1c5eb11aa23ac35185ed10d2239c44c83d912ee28ec3e14e2f86ea35ca716c3bb105903c62c28e291c5a311c28284fd01e231841a481770515388671084c89c530b2c7144e2d8b0a133c6948583162a13fc6bb84390a5603ec1464e298b0a369c5be85831aed2fbe47786f91c51288e6ba86551445286608887ef107228645f7817b069a0942715cb99187138a62f186a31c49389e41687a69c4b335447a88c3115e23c44768e1d0c1e31da6b8cd71115d388e26d89b11c43131c6238b149c3f19544704e1d8caa23c24ecca3d1472276467d4b1589fa2c542824e1b947216c24bdc97b0f291fee3fd8806932f09bc35f831118260d3c4cb4e19917222f445d8647117a218c51988aa9c2f120c2214e15924a384e46888a7156a21d2708c923119e229455a887283e3002c0f8843a9c1f245409888589a7b05c469e477791da23bc3238bf28ecb083c0778026842f0d3c3bb408588163834042803681ff0e241c5821701fe1d92706c583001936be4aa86df02da361a55bcab71b5d28a60248a290a0a116c27f4d4598c213fa69dc597051525ae6a28d3b12d5382e089811d0165382607783489c0f116c2824acb915e37045658898929b1afc4a64e0598c23742701c8ef11ce276446a4c11915e23b4478860f1826230a5b6c37316d92a6e0678a9b18111d5603d800c8433258453f864f0b5a086433e418d8eaa1c9c1ac818c944f289c5f741e583ca30220e3c6070d8236d454385e9107605ec1208a9d1822071a700ca3b0f9136261ae8b1c8bfb031c2fe8c869acf) (q (ReplayFast.packedGroup 6 0x3d416582dd0aee34046b181c3159a20ec51e8b391131070e45c88ab117a224c431835b030a171c0e140f583ee03c41ca84db099203d4043821c81eb07dc1ca84db0992018c07880850dee1adc37d85771a022ac469682af01ea0b9469388f31b22188430488ab10f6113444940f59a0234b44d188bf124e234c4488d6910ba22a424580f493472ac431088ab10f622f444988bb0c121132310cd631a022adc56689a318ee20ec3108d56956f2bdc44a8d19147e2ce2406c99d16de2eaa1cac39503ee20343598e2086e723bc45788eb1186213c478837306aa04c4513480d83ee03c426e84c9098e0fac2bb8491945208721cac1f701e2021435b880109be00641ca857b101a1be42488ab7124e24b447285c51a762fe46984ab791de12440fb80f1010a20341ca857b0d6e137c4008019156e34ee6978aed043934be0b88d8719d30e740e84ab78df21adc26f880100322fe455b88e391c617242e2887491c7238c2e3886697f315ec0b881d1039a095c0d349cf91aa23cc4788899092e17146ca480d872a07dc04286b709be20323d2c8af11de23ac461884f11e23874351831106aa1f440988a2710820b0c38a8869071a05c43d24395872a23d2248c57701e10e5607883950d7207dc37c8d2d100222bc47788eb1102235418b857711e623c44e78d2e872b07dc07880850d6e137c47a88af11de23ac4618881109e0dcc09882bf0aee0d5451388f083ef07dc37d88f501e207dc5fc849105db0b6435c857b158e23bc47588e711e614dc32586e51076277460b88d505da1a2c1ca8899188a334c25c8063131e2df41c981711b0d0e560d688e719a60e52176c8ef11e6192c47388eb0a6e1b9441c81d3132a22bc390857711e218242fb81d705da28562578a149987305c0d688d4982f192c2e28e2a97f323d44738881115e07dc0788ac70df61be469683170d7223bc47588f30a6e192c3728839132a27862bb8d2e91fb20a444f465d91fa240443585c70cb9124637c81f791ea07dc042849113c20b2c54186b7080e15bc27f49e1915e230c07881f709221bdc5fc857713c12fe671c88ef043e2f6e27089a693c32b1c4f04a2382e20b742bd81d1039a09640d34491915e230c07884910aee288a541c4e3182d288e5638d2d13c1268e4478bdb134622324f0c8ef11e623c470e89a38c1231da248c6f703ed094e45b82b9108907de47a88ef0dfa22bc04280f1134607dc2bb8673158e13a412982cb0d6e00b656386b9168e23ac47388c311aa0c441aa85371446278454188390d161a6441387d70f120c6c2488baf0059094e35c8b4711d6239c46a8af704a61a2c4f041f78dfa22bc04286731a5a2b1c274867717f20b9435b83731a5a2b1c35c88eb11ce230c4408d9b06aa14dc28a8513005a270463781f710721e244a649a3810a330c4d189d789ca275a4d1c8e70d7223ac45788c306aa270441f87df0a6e334c4d5884f059604c420389a30abd330e4578d2d158e021433b8bf9192f139414d425391d6239c674850704a52fe635c8ba991d6239c4618881109e0d545df8b3f13812e8e16f81ac901b101c40684fe96d30b940d649ab95ee2264461884f057223ac47388c31132213c5d489ab042d03c647688ef01e237524ebc2df0d6d085e13782b9042d03c637b80f0916f0ac415a884a81cf2ebc07382f2904b23b444088f3104a21a2406c50518c2116c64b8bf90a551eee4618af71a7622623b7c5c511b91d46476880d11e114e671a88ee89370abc16582dd05be34046b340f191de38d447788eb0d4623d424d86f901e21d4429c476989ba293426447658e5e038a3a8c2af05960b7416f8d67115d126e24d88ea8c4328f450943138626038a24dc8ef0d4623d424d86f901e214e635c8cd5115e23b4461888104d20d5427f80b713ae330c3c487510c42188c41c88330a722f022d7c6b9158e335445788ed11ce230c6cd83110a6e14542898c6f0c4600b224dc8ef0df203c42d7849a880f11dc146828f080e1d922d7c0850d6e137c26e87691c31126e47a8ac70df219cc66a808509d21ae445b88af11ce23b428a8513118614dc1888c6f0c4600b435b425389fe02dc2d7402d803e1eec391876f0e021d1456388c311ce14dc5e088410e2a20fc3ef88390f1220ec4ee835509a22da41fd84e5170a213c0d481310ac60e3424d802d04a52da647388d51b060f6434c8ba3097522de56386f91ac91da627f8477051e0a346d3816d1c1116be35c889911862bdc1378c3706222da223bc04701da0172078c82301e107e616586b709ba07e2078c8ef01e223aa14dc2e50d6d03c66e386f90a0e021407884c9098e1adc03183d108ee22dc4558da9055e0b7416588631126170c1ad8185053616ba23bc08501e21adc37c85071b52021407886b7055e1be416e82cb05be359a0fecb3910c103c64578dc709be1be42838cd501e235aa0fcc28d01f201740048b8f010e20dc1fb8981047200cc1bf40f19b8e137c26e86b30df2141c3398cd511ea23b44618e25109e2354188899d18da0d546cf80f102621704416883308ee14ec33081a9153a1c54393838d0ed2094c0fe81f90b1d371e37c85071ac936a666a88af16760b946b54d9b99d222ba6b2cd65115d35ae47a884f118622046cd8b6f177d359e47a8af710d2213c4618acb13561d226b2ccd519d1) (ReplayFast.packedGroup 6 0x5643844a7991860c2c434822113722052535c08514d629d637888f494d722bc35f82690d3e14b427488c311ce23ac6368bc118de0d5428384550a2a20ec41c872f132a1e242578215175e02dc38085030e8a120406180fd0aa51c3e30d870e80eb192403a4a4785d232d23a1c6070e8522ee36188ba836b13640da4a13800e2bb231fc6c10c7d28262e08c4c88cb1a8c23243cf8b8e0f3a19bc33717ed0106355804093231a9c4c84a018d4638f22fec5fd004d27660678c8093af2b1c67249a38d4a29e23a1c6c10e8524c61628d2e91771a945fd467f8d4619fa3fac6c514d50eb62ba83ac8edf0b1471742198b7e086236ec2bd1bcd1a5e35d8c0e894703e4251463f8d462a1a078c6a301e1034635280d082c31aec0b046018d4a37da297c69d1bc112463558a4688cb170c61643cb804a0f2a1e7c6ab079d11260908cfe887f1a9c53b443189aa1a5a20ec6a5179d0fe60cf8b8c87930b246ff43af8d4624c21a3cd3312b9094e3558ab4842b1afc67b421389a614ba0e2c6a71671070e1c28252838311242184187842611920b4c7050e0224cc37f864f030e16b2078c35d0cc21bb2068c5371261021645780f101a21bd404281c30de607042bb8169038a388410a8e19068e141c68084df09a223bc47588c3109e371432581310aca26f43e84347838623ca10ace291b5e10fa0e2c4dd09921adc58a8be308f2280421241c191de070414981c301e21bd4379816911e612d467041c1838603c406886f5010a1bcc0b481c11c42137c479857705fa12d468088ef0c962aac65b41c18de61bd426e84c90d6e2c5423c857714022dec58980a505ce29340e281c109fe255436f86db0c0208520b4c1c301a205a42bb8ac711e623bc4768c5b17dd05a6042816913ae03c40b486f5038623cc1a388af03f307e4477434781e203442bb82cb1c5236bc27f84fd08ee10e4341828c83f3192c56381f882d303442bb81c3158e02140b48c9710da1074479416981e21bd445786c5175103460e180f1010a1bd437980d102d2137c5cc8afd0992131c7108d0105ca0b7c1f584910b2905a6068816901e21bcc0e18085068e0b5435b84e507f20f242bd83af0bff05c45be848b80f208721fcc8ef01a20d1c16a80f1010a1adc27286f3038633e437a8d63158e05a420b88f309160fe445a88b11176337c45643f997120fe2245c8c9118a347c3fa88c087f30d543e88b651a390f264798ac709150d1e47780d1068e0b7c1e481ad0792021407881c30dea1bcc068834705be05a41d7817111c617fa1d7c4fd075e168c31b8be8879b0b7c66143c9810a03c40e180d1068e23cc16f8afb07910d1e45788ef038603c437a8d63158e2b34420871510762bdc06888f302df28f455888c3110222645838c171426282446a806318a903460b480d102de13fc27e8347009208721a3c4c918f2133a0b7c0d102d203c437981c3010a0d1c0b782cb0d6e13fc27e847708f20a3c14681710b361a0c1fc8be0872b1b7458b868281a305a4068839509fe13f423b83cd0596369c1478167076e161a1e6c7691c310e560688169068e0b2c27f84fd08ee0edc2c3814b051d0d1e45781c301e21bd45638d6303f32b3441d8a3d01df239c461884f042e2262068c16901e21bd40e1816f09fe13f451b80ef0042317c06884c9099e00cc26e8c1882df03c437986f5134503be0b786e101de0d1a0b7c45d0c7d05a607886f30dea070c04289550dbe05bc0fc82df02d22bf41ca817305150e561ca88ae82d30b7c36f89551b5e1adc145828d02d2028c5be439585be23cc6b18ac7159a20ec51c839487930f342df876e872b2b1c47788ed091634144b7816d002a2e9a0fcc16f01e21b6c36f89550a421bcc0e1808503f205cc2d1857919d60a2c14883c9002e1acc23b850508f21fc423f842283f305bc07886df0de61bd40e18085072a07e4457841711e6358c47788f111da34142df86071316137468343958a0e1bcc37a88af1ac6334c563839510f7334c47588e71186213c478853714ea30f21cac91711a2216c6718a750fa105be07886db12aa148437986f5038602141ca8bf910f62e64622816f158e23cc4ec88b911c62b124eccac713b223ba4afc4dd0992257c2634bf9872a03c437981c3010a21ec5cc82d5158e1adc272862090f703c437986f5072a0a4c0e189a3096a358c4118cb6872b03c44aa86db0a421bcc37a81c3010a0e5443d816f11e62eae6b188af1a022bdc566883b108228f438a8cf3160f230c4408c63159505be172816f0b4615e40d683c890f734042ca82e510f62bf626f86b690f734042ca82e511e621ec00a848a90f70bf447988ef11d6239c47888ed0b7e14dc0e3439581e21b6c4aa86f30dea105c0e18085072a07dc57e816f05ce200458388b9115621ec44988631176238c4be8de6960f34046b188f315ee2b3441d8841147a28e438a8e1119e2238c6e0894a95fb168c2bc88db09ba132426383eb09210e5620b80f10de61bd41ca4ab786aa289a4d1c41703ed1886479848b91de38744768c5b081511364928d6315f90e5647681f7115e070c6b188f31a02105c57b8acd107620e44208a3903a61c5467887c907a234a4282842717e623c20fbcba9115d070e37880f081eb2c1c47340f1810a03c40fb839518e6136c37d83d10d6e132437b82af00c6))) (q (q (ReplayFast.packedGroup 6 0x4f20c1c8ef0b8e21a460b88d503060a6c6694183805a23ac47786a90b8e21a402888410e2a20fc3ef8c1711aa14dc44080970536213a04bc2bf0262158c33c8391071e0c7418f806586be3622028c537187a0cec478404f823600b447781890eea305c46a82490d9a23ac29b8a3913ba28f446186a911021624274805110d20af4127817f012e03c4622884f19a6013c34585ad0b56151425c818300c903c643482bd11323704133881e809f23ac29b88c3109e04c4027831d01e20c7c1b240f1892a1f745da404f809e0e443ca898717ca107407886e2812f093c2f48b1880a3046c01688ef0312305c46a824911020a6c46188eb109e04c415f8cd30d9a14dc51c87410d5216242748051031a06e41b2809700c601ac44c871b14590d96391801f10061f4c31385190be621ea0dcc60b176a102c478418d8c1a308c47883fd0f29014646188eb109e04c415f8cd3182e23542f287750e8206e418f809700a206340358279013a090444c8153001e286a0dcc6cd11d614dc46186a909d2213c09881b906ca0c7400f87d30a32157c43d840b8fae0ff64c3833a86cb23ac4618537109e04c40dc82bf031a09341b241b9892a2ed40dc867a86cb13a400f87d30a3215dc43d42498ce61bf20d7c3650db1063633e8a8b0721062644088c311d623cc37888f5031220ec0c68a02831306240c6c5771c39062651c88eb11e614dc37888f50d720c8435482e909d2280c41c883f108226540e987df0e2a1edc4078a110a26062443482bd144a22640c685c911aa31144278cd302621f542b18c23048606bc515846b0b65063651c85370b1231340c688d5049231143ea884e831323cc37888f5140620e44ca87b70a261ae4508880f0b1206a420583fd0e0a06243fc84d30ba506260d48a3913ba14dc35487050e461c043fc88030ba618941ec8c91045612ec50a817b00c606245168898881723cc37888f5140620e44ca87b70a261ae4508880f03a628e429b858905d213a40c683fd8c2a2c620c6c723003e1d9c40187b50c4a18fc336860103b20f742fc411b82362202096c12d0abd046e3848ac702360bf401688e711de23ac46188ed11e616fc29b864b08160fec0c688690ee20af4127833d0c36089c3cc880b10761a0420e80f1163a04bc66042278c960cf430d8619049e0af42df8a9d0eba28e42c882270f9218040bf83a5077e1e8c3d487270dfe007c1af826d063e32ba19ec3fd12ad0636479864b0a6e16fc46181a90bde0634478833b10761d0451e8a390f9218044b783dd02f60cf444c82d30d6e0a9415484d109ca0ddc031884f04c60afc098800f01350cf6133835b0562259219dc43f0dda22641a682d306760cf42c18c2912aa10e4208418d8c9614dc2df8607187a18fc2f4883b107a091c54e8a3d147229fc2c68c2503190f7e43982bd105d0a6e27285ef053506362df86a90b5616b438b83df031a1e8a38bc5bf0d5231342d58b7107ba0efa384c6f10237220447a88e70d72046c01688ef11d6230c4768793087a16142c1800d1802033c28387c1150a0c04413834d0e2d046e440802d15da26b42a9811b023e048438488f4829b0a9c0a682ac8e13239c56382fd11de23b455a87eb0e120a9c15682d303451c26461832111d622645558267186e0d6c3b287110a2a20ec25684af0eea1c22576c88115da23d23b2c6b904ce0d6c158876495db1ae401688e711de23ac46188ed0f26160c5768839132a2a142838db895db1ae44e0834d1bbe251a562c5eb15f52ad6476879391d6230c70e88f10642280c4f4879292db141c47884fd0caa109c4b64aab91ce23ac46188f5113230dc4f487b68f071e0c47749ab9afe22a23c1c6f51c6905be0b788ae843f0adc40f416f91021e0c37988ef010a2b1c29686f71ada20ec51c821f05961e9447388f302de235210fc6f7010a14b45638d6d107628f447a80ef043e138c3e1c5e713151e9627087e08f0716bc47747339afa232a2d7c6f30dee38d224dc6c504de2c9a1e6c1710af60bb60e881cd045a069a016c0e7005a23bc44086f511ea1be437a82ed1c6900b6477802d115d085e43283cf112907e651a8783042d04161378733146900b6042852d01ce230c47388810d5226b45e0883b005a1bc44798c1711aa2af408288ed03f20b2c6228251133e15ec0d18171181907e651e83cd01dd04164d68abd11e6230c1aa852d143a04140bd8250820b230c1aa88f30a5a287447386a9178220ec60b88d503f204546e0402d8dfa0214274849b11da15dc2f1867311ea239c35488eb0b5e0b2c35b802d035a2e143d28171082a041455945af8ce623d4461852d11ce1aa45e0883b147a26ac44c82df04a621a408a802d15a5126e33988f511ce1aa447584e90b1216bc24d8e250f861ada543ccb31c5129ae2b6809081cf039c457416f8c962782073c16f0de6039a4f0c5c51899039e042816f0a5a1bec563855509d209dc6968269118623d418586c518da0d546378bc108aa20e44ca878901cd05be477808502de2b1c37c852d115e23cc362864b0dca20e44ca86f50d8a09dc6968e3511ea0c5c4f0416f9b4622bc535816f0109045627280150bde2c842a9811f022a16a252ac2bf108d05be2968277118623cc36283551ada2ea441d8841182e1c5446a816f167a139416a8ae510d11c261588a5504fa) (ReplayFast.packedGroup 6 0xb4c35b85bd0c3636dc26383d1076a0034614834d11de1864478461b86ee314a30ccd370cd9182e48d891d0d4619b451d8a908c0302a427d800f11de230c47688f311e2387430385bf0a5e2264682835b05ca350457e883d0bde29fc6f945ff924a21c43038ad08bfb248c60e88728b530ac415b885e83cf21e44528895114e331c43041df8562283a054c4fb001e079c2bc857b0bfe003405480cf11de23ac461888111e238742d486a30d8214b42a6854f0dca00dc41d8841147a1c540ef85d301e1077e06785a90a9a153c01b8881109e17f444c81df06b630043f48443061218dc37045ff8af615e40f384fb001e137c26e800d0bfe1484291895511b625443f18c090d5e08142d145ff819e2574600854d0982110c025802300c117f606782d3010e20dc025837706f2018429183468bf3158c4de83ae815315e42bd800d019e16a42a6854f006e01ec666804b1002179405481df18021fc423c8b7a8ba7033c297808706ee012c18085b381ee01820efc9550dbe077c60440998132342404c83af1b6516a626384c9145211fc28245a1919a219446781850c7d164626384c907661636526850489f7003c2bb84fb0a71156e2638c4709f908c611881ce8a27144c5cc452f97320b54289cb530a9a32fa27dc949019e13ec4cc83051bf22a6a27dc6df12a210e460044a185a6160c2c2800d106e033c043837913320f164dd82a8801f003c47340d794821b9a016c0d70da9003e1e2800f0dea00b429c441d9b8218fa016c02d078b1be4007402d8aee003c01688ef002623ac47988f110d2171c29b863f02f637041b68c6881a30b8c0d6400f801e239a03bc17119d5013e1ad86b914a2278c4998ddb0e0a20cc09783250f3d003e02783c5001e01dc378841d11de23ac47688f111ea21a42e18c6b01a20b2c088883888df33f428c441d878a013c03b86f119aa003c5638cef11de23ac46188ed1c3a23c447a85371406183c638883b1072144c28a8a9d147226540e98a090da614bc3a883090e3e33ac3bd815303fe164a17bc2730e0d01de1e28539078a01dc027802d0672329c17b800f1a090bde03b804f005a0ce4653800f158e0f14165828b02920bda03bc3c500ee14e208ac289060901de563800f078a00b40278339146e045403b80c71b4204dc17bcbf5069a06de46188ed11e623c43a18868822b003c1e28587005a013c19c8ac705ba33ac146816d12aa373c6f18477022a1882080c91b123e21bc2e385a08133358c37640779b9e0c140128021026e370a007c585009e00b47068083135a1074016804f078a1bc40078e291c1a335404c80cf00ed0266041848d02420c2427d8c010a0e1282041c0cf15360ff4282400f809e1074016862b1c1a033c00789ad03d2141421c8c86801f00b402783c5083a1bc40418e0d019e3354007807787020d1c180850706121282007c02d009e0f1420e86f10106383406782dd0bda1adc268862b006601dc080846f05da2fb4026800f0872141429688c3113203d4427835b0572250c39e80988107160c016800d01060ddc54340838106198c16e8583006e0d1c21e81b719d60a3c0c38d770c060bdc4cf41b7810600dc067843d0a0a11f433185ed05ba160c2ad8c09051a17ec6bb8685036e26022adc083006e033c21e850508fa0d1c33185ed030e356434282f7036e0942041c3790106267a28cc92711a6248443b8c1d1151128647588c3113223d435c8a6113c90406067803300ee11bc1448c09091a0402237c0cf00962c2c4ec407780ae01dc025441d878a00b402785830b0a107429c420f826e05dc1078c08883b0ce420e81e5001910764aa8c2b0c5e17f21fec43917d5040606781011bbe141417b84391bfa0a321e3c023004219021e2c02d009e079c2bb83c507fa10741e3857b043a033c22c82070c6a05cc6308335089235741a344599ba2033c5858dcf050e012a208cbeb004e031c6e743c7883a013c2bb83c50bc600b42bd841f004a15e435b84e708220f1c250817117c22c146e8800c883f2fac5f6828d02e611dc6e7441d809e15dc1e283fd0bc600b40f38cef06ca15ec31988ef11d6230c478889913ca20ec51c83910b4605c45d18dc111aa0f64115439188b20e421fec5e3005a0b2c2bd86b70af20ff4273841102e205cc2cd801716fa2f2c10e8dcf1ba22fac58284a1083d10465f6840b8c660f1c55943fd859615ec2bc85ff0af6300c1eec05700190f16016804f03ce1bf21c8c3c508c610421b2c2df17d62fb4146817300b6009a0f3c3390aee0d940f386db0a42148c4aa8de51b422fb40678c090d621d7c0ef836386c6168a0f3c33918561f8c31b8639018e321c3af846f03ce0e0409084fe86cb15dc19c82cb0af60a2c6f287e3018e11ba027c04f11cd0d5e2e28ade86772d1c6228cd28493141c1c4838f0612156c4f386e083730c7c382418d840e07ba0c4c357048e0e3a08dc4970235060e29b8a7682372f6434040518d520f742d5404f823600b44778189009e1e64405883b0306230c475818900a221a42e3824f0d0237140c68c45113214dc21f418d91d6230c434824f0d02125451988810b1213a4110831d063e0c841b2405191d61aa4501805111e9013e016811b11de062402781838c8e2c62027c02d023623bc0c488c30492060c027413d82f6018c13185a90062)) (q (ReplayFast.packedGroup 6 0x3424374437b918622641ad82659a5a213c47a888106421c420f6c4c7099216441f582648337003c04485ed0c161bc405080191446066c420871503d90bae46a84d9109d07b60f688ea833715dc0cd41fd898e1324623858c83db230c44c835b109e23d444083210fd1066e461889906b6350205ac3af05f10286169861b0af215ec00680cf010e20dc0258379197e0d1c2a68b3281130bac0cd80b50142340404480850a5a188441d8841147a1c541bd834503d902d617580a1033634040078089010a14b4310883b108228f438a837b03da02d440082af115e2bdc56541258846108422f84a4816b066c6808089010a14b4310883b147a0bac00780a1107a29fc4208715147207b405a82af024a022417580a1010a14b40cd8d010c42210438a81ed0d6602d2092c64b1a0233ec26185771a462fc470883570cda085c12783d1024907b648988cd1b1a21c46548856816b0284007808903360bac042852d1a02188441d8a3d107a29fc67d883f0fbe28e432580b50c96340467d84c30aee1abc6918bf11c220d5c3368217049e0f444be812594a607f205ac4c31a021adc26885770406348c10b84970ac62c6c09888428143028400784df05d6066c6808089010a14b4310883b147a02d40f682df0d6e04941bdce151179049631088410e2a20ec51e8125068b35c44768dc1143904964668d8d10e2228c45c82b7049e07141c78063024a132c20780b283db3404461886d05fa19dc5cf886303da224a05ac089033602841758ba311e615dc5d540a185d6066c04480850a5a003c05085f1016a07c616f8afc816b340431740a18336340404482eb010a14b4310883b147a33ec41e8a7f1472130c00d84a7001e137c1bd854f0c660b7c37e86b70b3a15ec2bb80a1089a14a46b18d23092e19ec340860504821b846fa83450686119c09d81f1016a35dc05946338336340404482eb010a14b4317c621107628f44778d71160d0bae044819b001e0bac26e89a70c22021429688eb1a021884315c8410e2a35c4461884f11022ef445746218ce21882313c7e9109d18864828d7b0dd918462f7860b85ca2bf227dc8c3109e0ae444c43c98bce0b741e642038406233a175c8eb01120bac042819b0a5a230c479884f1132371446a88af0262271426c825e85d70224042819b0a5a003c26f82e515fa2b4c2de82eb082e358c47688f311e222bc3038d0685d716144778d7111da23cc45786c515120f4426582ab8b061d520cdc19b0df9071e47786a31a55066e044800f0336071c1e484dd05560bac1658c3909f6284c6d3814b17610bae6b188f3118623ac30582af0fc2165417586a306aa1992305c8c311de23c44278881115e04c41858ab68557137404082d515fa0aac20784ca8793066c0078089010a14b430584df0791182e0e3801b03360224042852d001e0aac1e444fb85961d3c35b43c9918623ac47988ef11e2213c6e288d5026213642fc42ab8792020416a8a130161071e00781c709ba156a0e3c2d30336003c04480850a9e153429684fb09be130400c82ab0b7a179c0e38601931a26ec4cf42ab806e065462782aa89f70b4c044819b082e003c042854f0a5a36dc56986b7032a16f46b188ef0d4636d441d8a390b560f4426580870102071c6d78d2102ce161c5e983b70a05071e00c88ef0d460bf447688f3038e23c20cdc00f09f613742ad8089010a15dc7148db7033623b417e88f30c0222d45bf89128c03220453c88ae8337137404082d509960aa450983e9033600322adc2d315c913ee04480850a5a003c2bb84fb1c5217c42ad82d515f9156e47682fd11e6208c33b88b5115622b443181b5109113ee0078089010a153c2a682d309f6148e2608611055113ee169800f0112021429686b711e623bc45786c50d4616f432586e5107628e42d583d10b0635ba044c0890df9130e471892510e2174446f44a9801e381470c43038af20032132ca4d03c7141463284fe8153021c006408989f602a451b82650112341400784dd11de1a8c26f84d103c614b404c883f0fbe0c0a044c4fb0152003c51b82651ac623bc35184df0a52022447981b715020d3419c8da708ee0c02181c8c3040623ac479884f1b8a04c42fc4203922a383c5a5856283c7003c26e84df09a228dc70c85070a42148c4aa820312a201741e881e2840722646b18203118623bc62d85ab135e0c0c1f8c35b0c310c0e48a8e0f16961592101cd631236232c48f88a111ba0d6c2e2860a83c7137c26e80191a52133c0458031023a0c0c0f183cb07e2080c0d386b481130b4c30d83df1b6e02221efc4c3076a32ac516408985a6186c26f84dd0032133c044803707be0edc00681910d5e098a1efc4fd09121484254426589f602a4007860104ca0f7c296854f0116132c1e88d01013220ec51c88ef11da1f2447943df89921644526808b0a0a13fc0198c6484cb180405484fb0a52003c31082650a5a36dc6b183df0596364a0a7cb1f029e0ab21d8c421076231421efc3770d6e0a942de817b04662fd417f83090ab60f7c466863f119d0f7e6b183df0c7e222c4928cc710e10f7e6b18923111a383c35185ad12f60f7a2adc91b0c7e2472150c9151252238442c81b510e5099626383b5001a053c0a882a107d632fc4b382ff041a0992150c4c90be2156c35b86df05420bfa310c00f09f6) (ReplayFast.packedGroup 6 0x23d44e788ae86e7013c37a800f029602142a7854d05a20dcc5098d4b0af21dba1b9c2d115a6130449a80368557137440080d10bca0b4416c82e11a0234b44798b9f0cee005c3258d031b16218c4498125107606142e383d11c35066e02786f905550656445889118f622220a5c00f032a153c2a6819b050a052c02786f906e614e21bdca3909210dce26e88010af6034404580cf006e0dbe1cd815e832b003c0cd84dd050a06540a5804f03da1be41b9432f9c3a23ba0cdc14b009e066c0ca832f0a5a1be426188ef083a23c2197c04f0df20a14007814b1c3231840ca804f0a7215ec2bc800d019e377c282836f08b607bc1978c0886e7034429c4195850a013c007819512910aae14282998aee14e2142c6f5009d066e009804e832b37ec067837106de266401b414b809e0db437a82d1001e20dc10e80a18df214e2044c08105aa0f145a9405584b206540e7404f809e021429680890de201540508d0111de340c552883b147a35c4461886911320adc56540a180aa0224378800f009e021429680b51a02340c55288410e2a23ac42788f50f7622ba02ac08900aa1bc4007804f010a153c2a6852d0142052c20b819b050a23bc351882a850b33540fec839132a304447a419b8596178c2bd86b709822df20a5c00f0112013c042854d0a9e028408ac5771c5102862f6898b0982180202ac00f009e0214296808900aa1bc46808d2d014202d46768b9f0cee1ae471d88c310c6224c5128afe816b17b430540a19a0623ac3158afe80ab0154007804f010a022437880a1009e208c59d40a18a9e15342f682d30a461ada02ac00f009e02242f186f11a5a15dc02a8d1680f70bac47540558c1623d41b988c3109e0afc440404f811202d42f5800f09ba013c37886b7022a340402a8be305be01ec1d883eb07d2028467781ed146e11bc2c3852d0a9e00dc0a5819b0612129a0cdcda1018e057a050c585001a033c041854f193600dc025828702bd01ee16f84dd0aee15ec2bc81ed001a15342a780cf006e057c5f582850815015608a80b50112003c26e85eb0d6e013c17380a100aa31ac47640558de213740a7854d0a9e0874067807b006e012c02a863d02be1f046e68c010fe22aca0afcaf106090546493889111a621dc62088a8829f132403d821c8143003c05a84dd011217ac35b8115009e0b9c3788d010b0a02842968583001a37ec1a688f50d72226437488c310d228944404115801e02d426e80890bd61adc37882cb1626057c08a83b1146e0fac1f4800d197e054417f814f0f82131427e8c570886115c5bd41158af215ec08a415f801e16142c1811592be00342e98db6816b0224378837b19de0a64007804f02be045468083df03fa14b405a883b1472230c0cd82aa83fb003c51b811503fa0ed42c3814b0d662ae21dac3b7076a1082155c2ab11b90f7e1ef852d016a20ec51c88d5033723bc4788869033622621efc57b095208721bdc299001e013c0af811501121bc42bb85850b061004296854d0a9e0dec35c88eb1186213c44c84fb006e0034098835b13c607a442089a918110eee1fe860286f7146400680370c8a07a46048beb0c5210e43014299801e013c0af81150112137c16f86b70b7a178c14c8a8e8557237c70f8867183a225a14cc5850b060f7440c41158a5e0b2c5098c39029600342bc8da7026e11dc08a415f809e057c14c88ef0556230a14cc29902be0224378804f001e23bc47588c311e2213c43488d511ea220416181310b920c84513834d06f6087406780870ba605321bdc8f5064223b422f815d1c590a660af804f001e137c2978d01053223bc155c8f110d2226446a88810b921b7214cc8cd112a230443288cf10fa195413385c90566061424885a10fee14b454a82990991066e2e48b4e82bf013c04485770de2057c47a8823001e16142c188ef118623b4427886911aa22043b8800d13ee0b0c1dd8dfb069a038a0afc0890de2003c2c2804f0a5e23d435c815f0a5a230c434889912d222020b3c07b0995057e00784df01430aac264404f8142003c04485ed009e13744c5860b0ab61bc4680837a8143003c04485ed009e13744c5860b0942161468086f111ea1ae4050852d0a9e022c6fd834d0dd2226413288c2811700340458aee81431644006895d0f82164454d800c809f02242f686f10142003c0cd8d01009e0b7430583df19de28dc55c816d02ce10442c38023076e0ed402e828d0612057c210852d094f117c41389870169117e66a87a7089b23c430788ec884334a4282415f924e246442e88d3115224ac09882b902bd0f7e00c85850b060f7a200c5830b0a020c00643df801a37ec06780831332153c4dd803704b2073a027c19b1a0202840278088835f26544c8415f86b6289a027c8ef0bda1bc4007860b11d6335446188ed109e226446a88f5110213ec1ad85c10d72099407189a50dce0eec54e866102be285c027419b81420224378800f05a612840cd88ef11da23c446a88f50b8228620cdc8ef001e06bc0cd88ea835f0b4c30d8db68337003c04485ed05a61adc25080a1146e0f7c26886f10336133c03188c311da23c470e884f11aa23d444085c10c1e32b409882bf064225b40d7873f01361004556419b85a6144a050c00f011217b430586f1014234040cd84dd134e15dc1bdccef03da14b41bd80b5816a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1211ac08306ca00d42bf85810afa0034067895d0a0a116c11a8c6101f714ac0f780fb181108d61b280830b0215fc00680cf0a0a11fc24185750afa00d40198235069a1bd41c08b8f07860f1e2ef839087870d342dd819907210eee1718816876b192419e439b9592301c6778d2d11ea1b4441389870dce1ba46e48b9087232ca40db4365810615f415581e583ca033c7038a7086c708f4337433d8d820cf20f3cd1303cd0cf62fa8ded15210cd647388eb1186279444c42ab928a020a11fc2e1032e095c0e44235810615fc2c0800d019e377c4ae820712a9086e4448267114107b650688f083cb020c4ae89448307364c0b9c8f10c9223ca080c5370201054635b840d039d053e1698ad68203277c0c140c78ee623b204fc575010502660e18a54811f17bc1728c4a810b0b4c30d4083801e1bdc007804f0a8e021437985390a8e136c2bd8083029e257c2bb81ec8107151c6398c470a0a033c10e404f801e013c04c405f88ee0c12027c00f0df6003c37b8ac7001e013c047809f018e0d34041805f0de633bc07580af0202358c1e28411107a17f453f85ff021a307443a405f809e027c063808300be003c3798151078e05cc5f58641076a08246044173801e017c027809f018e020c0a8851b08ba0e420a8c5e50af608745d187a5019e116419a817302be0d8a041c00f0de615dc041821b17d6190c01081e507e1020e2c28583001a033c04185490a9600dc54c82350776057a063c09f011e013c563800f02a2031c184833917d602bc6d68cd50436040467788b3104e261c15584108437146c21c8c011291054604f804f00be15dc0a8419b8b8e28ca0a8c00f17461e9410e8007019e081c22c40eb99de249c49688d310ee22a449582ab14760f3a04fc08f009e003c02f84e1158e1bcc165819b0fc23354075834d06ee32fc2a4849d1c5214a46038cef07ce04d416583c5107226544598aa30612141c145828d068e15cc718821b013e260209ac921125a234c43b8743125503ae007805f09c20b2c35b87e10de60a9415380c717d60cd428d849f183e30341478079013e1ebc2a480371ae610041e184370c763082047c04f001e2f6c02f404f873603ac027834d001e2b1c379808f01221ae42bb83fd07890246493892d1152054443b8b0f0f02171c0c289610b59023e00786f31a5a017c075804f069a2b1c04888f50aee33bc11f8507026a0e040478235043a033c60485b3009508fe1e28839132a36fc5518d43150a356a048c4e1002a0b947058381006a0242075c04f069a003c02f84e1158e0de41bb855b0de634b411f800f00be0cf43798d2d09c2156c00b804f06ee0de41a68ac70bca15dc6778365002e0f1441c8995082e2a8c28380370a921274211857308fe03ac280441791e218244794365924e24b4495803710ee12742e3842307a2186219ec05f001e13842ad804f06ee0de41a68ac7188a0bf4379823f806e15241b28c071ac60cf435c86e7107220f44ca8a7f0f4e34442088321047e223a208cd7d11990cf64938921125a234c448833d10ed102e1338b24812313842f7801505ca155c2b8809087cf12741f3843b1abd013e027839a880307a42c18307019e251a1a5c9d10019013e00786f3009e00d42bb821d0012033c0af8207060e0d2c01182fb9a9a110c17d404f8de6100401b8549009d10062a5804e80bf003c37b805e85f70bec28140c786020bfc06380cf026e36821fec83b147a23bc46180f111010fc61088dc282df0c8444040e7842205e202fc00f00be026607386fb02dd017e00786fb001e02642b3805e813302641cdc5390de6003a0bac6c111e102ce51988688133017c29680990166052e2bb84d68167003c02f80b3013215a40a582cb1872165c35b414b801e017c379857719de14b456380b31b6a20ec51c8c8d1a3e20e44ca80990a96152467a880f0c0a052c358800f00be02cc2a4857b0af205d42218391980208720bac02502ea0e442d1414b8af62df42bc8bcb006e140c1bb815f0886081c0a540b385a615a45694099801e1bcc02f854b0a5a2b1c2718577050a33bc00d84c301660e6c04c8cdd107628e468f83f105be29aa1f8c839132a20ec51c8d2d19ea203c34b8d57144a21ca059c4e305aa15b424580b280bf003c37d805e87bf29cc47943b78d7227aa1dac1731b850e6e4818927125a2394469892b073622a202fc00f0de6017c29c43738e6623321b2c5830b0a00340678ddf0a0a10f465f405f801e0ed428d857700be0dcc1b28381006a29c410e436586e60d3400783b50a36141c379857719de2b1c2bd8365076e0f166b186e6876f20ec41c8a39132a347c6468a8519e90d961658365083d0ed62bd895d06050e6e1ec85c507e1017e00786f300be14e2155cd6313dd04d60668dee815f26ac451405f801e1bcc02f80cd00662b1c2bb8cef1ac60aac1a68d4911861b9c41d8839147226546468def0a0e146c28f8d4d150a1b54538805d19ea0c240b9829080bf00cc00784e3026a15dc142801b06e6382c08e82df015e128c02f895d0a3629c21b9c00f05571bcc027428585ca2b4a0cdc0cd06f2081c6a68dee8297008c1a5404f9bbe0872007c04f0df2003c1428538801f013c007819b0df2052c042854d0a5a1bd4155419b809e1be402787830296066c20b804f0dea0dcc6b188ef11d6) (q (ReplayFast.packedGroup 6 0x117e461884f09f6203445740ff8bae1be402681ab0aea03fc0f888af11ea127c4618797062226542be845e893f1eec42740ff8dee23ac47386f901fe013437888c3121e22644f28839132a1bdc21d85750afa23d4179c8ed154e23c20d5c6f711d505f60fc889881ff1be42ba86f7093e121c56488690de223ac47a848b09d222bc44c86990d161a5446188e7066a23b418882b7095e14dc41d8839108231bc63681ab147a1e2438a860f0c4614540be80ff05e5127e37b85750df21bc44738ac911d6340c66a84870a6e270441c89950afa2264608849b117d1276564889911ce03d44748ba513061b9a245cae311cd121e57b8d7a890b1b9c37284850a7e239a242c89d06b6231a23ec85111f229244624479907e1f7c2af88c308df04c4427446b8bda262a195c6b915461b5422580db0655077e4f1835b03be20ea14acab105f220ec4208a3d0e2a1164353881f052a0d8445542f987720be435388a7112a224c32489f088b3116444f445b959a35ec373445990f2211c44a8bbf1125115e36086c3121510f631f8c5d191d0f8659f8bbc873301ac35684d50a8107ce52c839916a504b6286812c8087125c235855913ba1434284897315b2050c0f983a909e21c1438f8b1d0f5a1c1c1f08b9b008510ee62c88f4881f103c00d431386420c4a21cca4503320d042ef80a704c50a8e05182510546206221bc3630ab906de6b881b68487226c4588997118904ae1c4838b048604aa20fc11f0aa5096e0e781cd04b605e21edc19704ae073a1a8c90d122e1504480418f84860d4433a402f831e1d5c3ac8703005e12b429a83db096d06ae3628d791209038e190869f06b61edc07188330eea28f438a827b0356207a20ec8b70529106e41288ae882f23cc53788f4882734fc6d0423b91e222bc47988ed06c6235436485cb04762fca11bc9950f12304411b441195ee0ff2200c5ab11dd0e46327839087fb23ac4618881177a213a1e3c96109210f0e2c088188767015c147439b82e20e546c3424d849a183433e4391831616b2037cb1d0d01010e037804284971834125867c86ef22d448c889f122a2324488860f132d0dbe23c8cc8861b0c3438243658afa020a1b1cdc511e50d2e282847f0766078a0e0c1ff12ea07021a3cdf50d06327a17dc5e103910a8618c8b6f190908de11b8890850f04a45ec426184ba0744108868484771fec33d40cb8196078a11bc8bf1a3a234a11acb150886078c0118c5e8463065c2dd420f825e0e2a103c19904c507b615e884283cf1aec6aa41e5806e08ec118418d894a106a0c3cab1105a20cc3ba8715110e0c8413d402d8d3e00b20a8ccb1103104ee15088ce81f7230c43488d511da06d442740f385be205a067c2dd02a10336079813a8113343c1c4404d810603ec2c0857d009a033409083fc809b013437c808903ca013437880830bae15f42c0857f01f6033c2a68945006e0ddc66240cf8aa626b4006848508fa121c06783470b760634630819904c229f40c3868483cb013437c8089009a1bc404185d70afa16042bf80fb128a033c0f680350cd226b40af81e503ce16ec4dd834a83cf131425f804b050e1ada0f2c3650f8237a2052c57507de13741d884cb0d6e029400b40898dee0136041857d0b0215fc026808906da0b44209800d019e0632044c04d010615d42be80fb0a5a02242a68945019e00dc0af86f5061233bc47a845f104e261c69a83c68113020c0f285df011201342ba857d0b0215fc07d89ad001a033c1a3820f031a141c398834d0dea0e6a0f2c04d010615f42c0857f01f607942a68237001a12fc5c580cf06de1ada0f2c089009a020c2be85810afe03ec4d6800d019e0d1c0c686f5072631840f240898df6013604180fb009a16dc4a2808903ce15346ec8c8a83cf020c2ba804d03ce25142ef80cf0afa160407d89ad07220632044c083009a2514067857d0b0207b40af8d350612020c2ba85df0afa03ec29680890672081a0efca3d03bd081e04185750bbe15f40c141ed870206320f3c083009a16dc2ef85750afa15fc07d854903ce2514067803702be033c01b8c930de60ddc1b289d1040e0bea0f3c0fb0a92020c02685df128a033c01b815f01f6151c56480830aea15f429683090de602266778cd5180e08d2026c0830aea15f42c0857f01f614b41b183c3090a003401b8553019e131425f815f00961adc184804d050e03dc157806101120b940f382fd1b262e4c5c181ed107605d41dc41ed953a1dd40f6827c8787020c2ba857d0b0215fc07d8237006a1534243800d019e06341e1838086c7020c2be85810afe03ec2a3854908020fd411bc23713760d8c2dd4237846e00dc2dd800d069708cc4e842379b5608dc1a54401810603ec2b585670a9215f42c0857f09c21adc379800d006e033c600815f16d6110c2128be306c90ff6018818c87e31ae453086e4878f05cc372429f91a60d6c45441e78d4e22940f388a0846b08d414f86d2831b0634183429f904e261c1dc41e583de302207dc0fb0dee03ec37d80830afa0a7c0f28944853f03ec37980830afa15d42c0857f006600d41f3800d019e377c4ae8505069a0e04241847f078e16ec14f856f0d6d0f9e1f98c7287230d341c842359152234c1ad813481f7020c11a86f10b0215f44a280cf12ba07942828c61006a10d407d43658046) (ReplayFast.packedGroup 6 0x8c44082e5009a149447b86f10a0e149c09e881711d623cc47388d50ed630f209ec4390a4e013429286f10026141c09e44c5860a0bfc08c8380827b2b2417288f7118623a4479889911ce23bc15886c704ce131428c81df0bde0054272813c8873013429288f70de2004c2838085053610e447984c511dd149e026852511ee1bc4283829b0a4d10e617284388a97192c5eb452791e623c41be84c591aa23a447588e709162d1c49b87bd0ec5123618f8bd888c71f7c5b044618a62297a227ccef1b6910de2458d82884b23ac4748363187d068e1658b7d006204740d18250842308440bb441390a6147c42843cb8a6223aa1b8c9110a62241a1a3c43711d50ce61b882fe8663048455742d785ae177c67442c9889e2a8213fc5cd10d108a635b8b13164108261648b52840b2e844c18ba481cb0564350800104fe09ec0728b2e82971b9411486e8807f175c2ef803e80bf125c2858c9480b709dc17e830b04f61dc447640599b3223ca011c14b00be0d341e585a5009a008c37886f50de6016c19c834708ee01140af820500b20e04019848d166206ee26484dd1815016619c805b0de61bc4011804d0796052c02f834d068e01140038477041201643188c2b0a0e169410282cb130238a4145817b0376262c57484d111d62d8c198883f0fbe10dc48b8a1d12210cc6351854906621ba2102c5a511ce08144c0817b0825052e0268023000e1bcc0a585770411052e02684c50de6016c1e585a511ee0ce403b801700461bc406280470fc60a3461582cb0d621acc293846108c610940a544c580b60ce403b8017009a008c00386f30aee08240628049008e1f8c1468b5518561ac4359859b0a4e11842128ccc84130ce41828dcf004208221e5c1490046013400386f300b60ce41a3847700b20c141048dcf06fb15f44774209804a08242938c2a868f013401180070de60ce45e880250042149c1a341ef85960a320a4c57511dd017e011800706721d7c02383cb17a10176146813700bd008e378805b0672052461581ef00460a3402e847706fa17ec182441391ee23cc50e88ec840b23bc66988e911e6226407a86c30c96147a011c1ef029230ac19c82dd040a3684011802109890cc6361864b12190c0e41d89dd1b0508161088db083df07bc0a48c2b0c7218b419c805b08ee15ec6e741ef829230ac2cc8b5482d7316c2d6414980b60ce4026859f08260524102800d03de15e40b541ef801a01742bc8bd082d7008407c8bd080b70ce416f828d00ae0a2c026805b0606052400682050dea05ac198803103dd0cc6069815f07020c02181c339066105ae19c82df051a016c145804d00ae0c0c1028149001a05ac09b808503df160c0f745498dda1a3c375430386722fd4182837901a505ae19c82df051a015c145816b060514d637a88c286630cc45fa412596420492266c69d0c2e0e82207c13109b215920dfc1f109be033461d8081037e103c266452f8a622f02294c8dd0c0e238223ac9d50cbe11d42d8419b8c8e066a1bdc6e706f620ea291c2691335147e3528ba50a7e2d1228dc4ab0d8614fc4d141478a6e051a189c69f06b60ac413383128a3314fc3c8451585ba028a289c6b70bda1bf21d8c3ef076113c616c8251131e067425641ab81460b2c0d540cd85be29645a981130199135e65d8c7c898b2fac69c866b060a057c2fd8b10896f09bc4348b6711dd12a61698ad2894f10b432b85f488bf2d2441f43358c9617146028c4c861f1a7c4c98e2681ff1b3405182dd059603fa0a3c4d5094d028e2eb86f90aea1bdc051874b0de20cd44758cd5028e07c426e801908bd0c36187830c88bf230c47a88af08be213c4ce835506222034098883305861c54434838d0332320a0a3c6f7028e101e6e488ea866b051c37b82f3809a0a8e5b188ea828f15d437885d70e96134405186f70df2051c47588c311ea239c0f8884f0262157c3ec89950afa0bca0a3c6f111ea1be42ba86f70e96051c47584b50d72101c413898713820d3419a899f15ae0a8a252cc6d1185101e35c80a30aea1bc466a86d50612051c14680571289051e37b88eb0df2230c37c86f70de21d2c26884071132028c378874b09a223d40a3846f0abd051e2ba86f119aa028c3eb89870fb2265435c86d513820c241a6828b15ae09444cf81470959101e25a840710ba246425288d2880f23ac46184a7109d028e25482cb0de2175c4e985070dee15d437c843b080e028c1a0841f00922512051c43b009a0b2c4e98da701460aa44cf84b7033e04641bf44b78876013416585070552267c0cf8abd09fd101e37b84a905961bc421d804d0bae274c28385750df2101c20f84b7034a13042a783f9055112de37b850709520b2c378843b009a1be425744ad903201140a841a5859626b455e8251133e06740d280091311107e1a084ff0a061304240841e89531bdc2ba85d70df206ac16e86f1095a182c66a843b113201344578a75096e12a44138987138912de21d804d0a0e14b4257c40709fd12b637888f50de21bdc21d804d115e1b1437c857519aa0cd441c8995095315f460844a7894630da252cce70862278c251c83b147a277425142438d3a23fc307824289471de44ad44a18f622dca24fc8c31132213c4578ca511d106ae37880ff835603fc47a86f9118615d466a889911da23a460d860f15e9))) (q (q (ReplayFast.packedGroup 6 0x14c46c38b2b0612209c36b409789a2138426d88d50a36239a02bc8c300da23bc05e805911e6005425484d105a6020c47488f10d0e1a244758057079628bc41f88410fbe1c5405f80970c7e05ec06a88e70a3e018c51640d591d6179c04188e911de2004305836301aa213a04bc8810b8a025c46a8c45109d02fe2f38d3d0736087446a80450b8a280202bc8eb017a23cc00a84a909a20b4c477808300da23c434386891a5a23d421d81711a7a18246c3821d0612015c02286d7109e34844cf882d106220cc098817b069a28e43ef87151296159433c838c817b005425484d1010623a4477806d11e21bc437c86f71a5a10ec46188eb1a7a14c410e83af00ae20fc5ce884e802b005469686f1017a0a6c00a8d2d110202f447986f511861bcc4758899056201b44778059010623a447886870d12213c09883cb068e10fc0ef835b115e20e44208067144e04f40e9871506120c7c5ef838f0dc22f6430284a6817b0054696806d11e2235405e80bf0de623ac17586f5118623bc427808311d223ac1b180d5826214c42fc40bf802a1bc469640bd802a34b444c85e711de0b9457e88e707b2179c1728afd11ce01b4345868715a61bd437884d109c6230c02c810111d500562f382dd079a02f416e8ad302e2179c1e6889901061a24574841511ce168c5f480770c6e0c2447a8015109e05c416e85e711d22b4c3d2841511d610ec2d183990c0a1efc4ca86d6817b05c416e801907660872036c06d0479023e2e882c3049e0c441aa871313b501b637888f30a32046c37988eb0dea230c37888f30d0e01b430286310c5a035447682fd004622bc3e8883b107a210451e8a3914fe1c541e98ad1010623bc43488e912de16fc0bb82dd079605ec33e8b7115d209045ec88e7011e04a40878069109d01b608d86f511861bc447986f30d0e01b405f804d115e1f4405e834705f902fe03686870d1223a41e586e504c202f64208715107628f408d86f311d61bc447986f5004615dc1e988ed0b7e23ba036c11b0de623ac37a88c30de223cc036868b0d0e1a24198848f092a09840118df5115e141c3e8883b107220f44208a3d14721e8453f87150aee23b41e9808311de100447483cb177213d41ab80bf017a0ea45ec842902d10f4e46188af06aa03cc4278ca910d20b740678ae901dd0d5e3458689079613ca198c11b0dea230c37888f30de601b41988260868f220446183550fa2210438a8bc307fa2da4434433191d61a1c0118df5115e141c3e8883d107e29fc3ef8681049e21a416e8ae911ce2f3426889a685f7299c3e84291963629943e8411b80da15f408d42878bbe182a08dc6f10de60d8c46a88eb0dea230c47986870d12020c47788e90c9617141e582590dca19fc434883d107e29fc3ef83570cf6181414384d105d60a1417e811b1be90a1e1b188d511d623cc1a3856316ae1434143406d80da09862bb82fc84b323542e486870d121bc437a86f3079623cc1b188c3049e192c333406d84b2235411e857d010623a447784450d161a2401186f50de622bc46188eb04c2226457b853115fe20ec41c883d108228e43d08a7f17721bc447983630b8a192c3f9868105ea19fc57983d317b21c04094810f00da1bfa130c23d0de623ac37a88c3004622bc12c857d0aee160c2c288ed001a1bc4479808311d223bc29883551a92287404389b684b308f42be808311d223bc344857711da0bf401186f5115e230c12c8e2905961bc42ad8ae911e613441e588e706aa192c50e851f02f6018c4c64259847a15dc17e86f311d61bd44618023115e15f404188e911de226412c88991186094c43482dd15d20a6c0774259947a20ec4fa423d8aee3352108c7df084907ae6e080d683d312843ed40e79b8a158a02ac1990bb62b5c1a0811d12e225142c085bb010e01e402a847b003209840bc81cc80ab06642ed85bb0bb200dc12c805505f61024073868483c31adc2f586fc837f0b545a98c3b139a06fa0ddc4e10df905de2df864d194219ea090c6e713d22db202ec1210afa0172090c03503d20bfc11e8121052216140bb82110b0600940f0804d0881048623b815e80bb048402e828a8243102c16584c5026e07ac1488583001a35dc0238301097e00dc09081bb066112fe019838088171cc419682d900b908c620589e283cb15342a784bf03ca08c401b448d806600d41bf40cf814603cc2f78c7d19720664606811d02da0dfc5c3823d019e16ea08dc0830a0e23a447988d511da23bc29c80230de61bd41e588af11d60d8c461864b0cfe1a8c6b6883d129e29fc094812f02350f2e37983ca87231aac1c8413d809a1494011813d110110e65748018827b04f402685250de2004c28388c311d623a447986c30a6210e4172861109be2bf446a836315a629142de88ed11de1a8c325867f129e1b94094812f107a29fc08dcb71023510e6475804d11d2149429886c30de223cc00988c3027a1b7c283848d0fae10e44c386910dca05cc28cc64b06f9123642782bf11d604c429886c31a9e2c2426e8495091e156c44c86a706b627d40ef884100ce1c543f4848d071d10e602688e911861f643eb87a1130e27d444c82d3010a1c3457486a3003223bc2ef8206827b013429286df0026141c47b848b027a334c46188eb11d22ca442781310abe1f643eb87a1130e1c3209ec04d0a4a) (ReplayFast.packedGroup 6 0x1b20f2ca7b1ae901263788083010e06dc5f382dd0bbe012437a804d05561bcc04f81df090e006427388c303ca13f427f84cf084e02dc02385b9043a073c1848241040622f448b885b114e04c456784050719080e37880c702e608ea0dbc0490de2020c15586f50de6027c043800903be001c0268175036e1acc40c8c6708ee13fc2968481088611743708309040506de02686f1010606d42ee80a5038d06d64798487045e06dc56486a70992228444a8861108e227c29681b4845f230446e88e1112e219c353874280931bc404182ab0dea1bcc04f80870012077c003804d02ea0124022850309fe14b458584810982110c0128bd106122f9c101c2f91b7a21020efc007009a0b2c0ef84ad0092177c20f898a83bf267c4c084491395021e04f86f30dea0aac3788083009a23b40438503176e13f4024820303be08bc1fc8a2d048d08be273822f04530b4c52241df8bba25fc0ef8553157a162c11442038a5a1bc4026817505f2210438a8411115d021e37a86f3009a027c15580090de2020c1018e170886120423f84ff0092133c11785df0b760664043422f96521652043c6f1010601340ba8ac91186239c2ca85df0b7605ec4758537010e0a52101c45d157e1b820f6c8af03d723cc1b1889902e61fd20efc9ad09f9071e56481b68387013412388ec837b1a9c0ef41a78dee23ca0c8c6ab0b4a21f442f8b9506b60dea08fc267121e1aac1498c6306b607aa078c8c301e223ba080c37311a503565c08b930642057418740998132212c0f688448133026416082bf10c9026643e82c310bd022e00a81c6810f070c04c887880bf1af402f40678af2019a005c00b00122ba426e83e905a6131c265811f0115019e06a80670aea021c080857b1be104062bd806715d206f42f386f301aa182c37884dd017e0fac2ba8083034e0cc40188233060e15443b4408781aa019c2ba857b1be215d406a823d00ce020c37981a7006a00c411983f70aa234a4183808681ab15d4411857511de15dc2ba808308ae0b4c0338191001a20dc1a685770de215d437a8d630dce20ec41f8a3911861f7c47980670aee0b4c574817b0aea020c06a890b11b217144a540d58aee12a426882d315d204042ba86f50bce182c37986f10a62035410140678dea179c033860b0de20b4c5748019039e098c1178bb319160032033c06706610cee0e188b710f90cc62ba8087047b179c30583c905ba10e2043c5e70c161bd427d857501061bcc11e888080cf1bc42ba80830dea179c30586f3002a04f4011857b0aee00340438d01020223cc46188ef09f62204427889911e223a4133835b13ea1c4436383cb148620e4184831d063e077c0c581d30dc2019c17d860515b1021e0438a2c861b14c41d742fd8bee23c217dc42d19450a46433886b0ec621c2130c8ed115e21a444085231185096624388b111f2214444188c511360f844f1425196be1c7a123c881118623ac43488af109e20544dc8bbe847b230c47588af0616127a10fc0151a29087616e828c820b005445788e7020a22620f9c30d126507561aa852f167e19d20b4c45f178104a629b88828237137c16f8a59010207cc066856d099102fe09284c680df1744148404392fa12da00ac0150236010c4b1406d81de22ba021c129017e210438a883d14fe20ec51e806f00da23c432480150de623ac02188ed05fa031c01183d311aa37142e5867a8253005408dc57519a9043e16f84e3185d02fe03788c300da23c432480150d0e1a243e88a2f0dce22bc1ad804d113223a429f853111ce23ac26d86f31a5a33542ea89d2817b30f45328b5c80df010c37a8cd4808715d400ac06f017a1bec47588ef002a21a405f88f30b8e020c474806d11e214c431f8dc105a2043c4008042821f01b447780bf00b223c400a886911e61bec47585c7010623a4298863f1b8205ec34488e70dea010c696833b1302018c28f40bd80de1bec47580bf010623a4036868711aa23cc47788f10dea23d455d8531100e261c227406f817e23cc00a886911de01b4478868d118601bc44c83cf0fee2a5405e406f802a21a405f88f31186093c47785c700da016404188e911e21a1c037880b1076354c51783cb11e9040637988ea80df005443480bf11e6230c12788ef0b8e1a1c03688f11472252c0bd810f14ae0f440378100821f23bc00a8869017e23cc2e3806d00b223c469688f504a2354c1a68d47100d040605f804311de005443488f30b8e01b402c808311d223c4343825907961f842f28a2f162620f42118a7f1b3901be477801510d202fc47985c70d0e01b44788a390cb22774461824f00b2020c474868b09a2025c47586fd0a62096451785e909ca137441e883f0c1a213c4738a7f0fbe04b42a2806e817f005404188e911de01b4478868d0d121bc437c86f71a5a335470e88c311d610ec2f18531075e20ec41f8a3d0fbe02f44e982cb09a215ec2af8b7d0262018c427851f03e2239a05ec8691132370410f4015802a3354378804280af2994517404391de23b447985bf00da031c02c8cd505fa008c457808311d223c4346868b0d0e1a2437a86f30796230c6b688eb087a17a41aa82fb107620e412386190f42074c4b9804303a9005604188e911de01b4478868b0d12005425480bd11e6016404b88eb00ae004c37a88af1a5a23d421d81710c12)) (q (ReplayFast.packedGroup 6 0x287c51988c0824325f442588650576225207cc01511ea23a4457884f1186291c47540f7924a22e4484887110ae233448980cd849e0752065c3bb0df902c604082d50036284c06680b0810f142c230407f8b8606143ad877d0fde20e40d8836908ca11d412a407d8d8608c203cc26702ba1cb2036c9c904f5012e16a821c80731e8c3d487610e4e1bfc00f87fd0a6612cc5dc40378676211c43c82bf112900d61ad887c804f227c29b889a804b020c01082e5102e009401082e5010601340368035004e01e41bf8ad6806b177c01a81970b7615fc14383f4804f00e4012804d002a002c0ba8037004e14b42a68ac90195009e02680830bbe00840128039006e0184013851515621604243806d001605d42bf800d050e2b2403e80b70a0a13fc1a584350b7614ac0bd80f9010e012c41d8063147a0a7444c406185ca018201cc083004201fc5648025009a00540058175007214b4065c1fd1549021e5648487002a2a946738c11105a226447588c3147a2f74094407d9592121c00a837700fa20e44768aa51382090c673407d802a08da01cc039128901b601280210106013400581750c8a01b44b8807900fa01fe26f807f06a501f600a8ac903fa116a03cc2e500fa0d02036c0250042020c2ef800b00da2a0c37e406d80420b94041802700c3138c5224027809a077a012c08300420eec01086f901061bec02681df128a01e4166402180421be40108083004e01b40128939137e153c4b84025809a020c0128027008a121c010801500160064043824100c20abc37b88f5182220cc38a88871526230a043c01900da01340128083004e011401085df002a002c0e781cb055e054c37b88f51822061c461406d809a020c0128027008a121c5588021002a002c0364061809a020c0128027008a121c55880210bbe00540058061039a01b60bd86f711ea30444168833147a1c5422c88870d4e1072030c02104ba020c012858102f101162ef82d315d2160400c810313fe082c0bc4027804a008402681750dee07da010c0270042002c6038025009a05d447a8015118622bc594817306aa0482013c0210556020c01384db0a8e26c41f38a28804f002c37e40218556020c2ef82e1008a1bec013806d0042074411f8019006e153c49c402185c2001c01280830bbe05e4010806115d200641ed8c75006d009e02282e10556001c01280830bbe01340058175004e066416681c9148a2f2c0bc8c61083d01b602282e10556001c01280830bbe002c2a683f312720f9c5c78d29003207446a28178808b0b841558007004a020c2ef804d002a002c0ba82570df60e5c56b8ab1004e2ba4022801911ea226401b8b8b04b61a9c2a684cf1a5205ec03184ff0a0e25ac4168a3d1ae20a72022c54f0073002401980ca804f01b46c088f4804b020c4a282dd01062f9c026800b004a15a42b786fb095d00960418025000e021c5e8804518fa013444c88af01060094003808717a2011463e802702a600e4005851505ba1694274812307f62ba40a88a9d13ba23cc07b88f51072074c1b086a7180e005447688e711e2281c1da859303ae23ac591884f093207020a8c83b01ed048e0db88f281ef05cc41440878016020c28a85df0dfa009c60382dd009a00540ba830905120e741c98cb900da2ba400c88f5039e1b4c0bd882d104e28f43c38899115e2b3c63f80b714d901b65648c0700da005467386d3104e261c4738537172223f445a4027804a020c5f385df0016145431d8c0705ba013400a817519d63034147830918fa11dc07b8349004e1bec16b823f07260e7c00c840d08322ba420a8ac900da14b46738123006e10d423384890a0e191447589eb0a6e226c1b088b080db005456e8839132a22cc47a402585ba020c5f385df0a2a002c012816d19d60cfc1068aeb0df901262708018801701244aa809f00160d0c036816d19d501b604f800b0dea021c3788083009a01b40a881c702d21abc26484c7149a0d2a0a8c2cb0b0205442db8c9280db021c00b8049013e002c37a851d0de2020c026806d128a06346d389d3034a324c23b84e70b720dbc282418d813e1bc402686f5038e01b60c6816901061604036803507e6068421084830b7501b63788083128a15fc0c6816900da012404f800b0a3a1bd4043804d046a078c0da80470d660f0a0c6c169013e002c37a8087010601341658da70b02054441b8477001212340f1416980da012404f800b0dea021c28e85070de2020c02681750a5a153c2a6803702d20b2c0cf8c930b0205420b4c2f9107e1f7c47582eb0abe07b4468813110b5002e02688af0a6a05a437a80490a3a021c37885210a0e05d45e28ba9001623541b1884f11d60ff418a840e8017020c2ef800b12720fbc26e89fb0a9a06320b4c6f5009214740e180878dea012428e80870a0e1bc402681e5045e2d1c46188e706c622bc59488eb0a6e05a20f2c0490a3a07920b3c9450b6a059a024c6f304060124041804d05aa251403c82a70552112411c8382845f0b54041821d89be24bc2da8afc83db27e406381ec840701240f2c0870de2013404f81df91e622bc0dbc8d5018e23b42e581ea810f1bc4041804d002a03cc40b829b05aa01b45648d2a80db020c2ee80a4809305d402686f50de61bc404182ab013e021c0ef8487036e012416e8ae9159223cc0f2883b147a) (ReplayFast.packedGroup 6 0x2fe40084dd0bca15dc0b981750de6005c173857511d623cc478886911de02fc51c86a30b8e16ac1e881251ba502fe41d880b0f321a8c2e38c33061a0ebc12588c7110a214c29d824f033607545a889330d0211440dc40658086027c2bb817302ea1bcc37a88f701ee334c05f88eb0132122c47988c311e221a444088e7109e23a45948a2f049e04c40d7850d107e210403287df0e2a158c5a88249063a362207bc09f0de623dc021857702e605d437a8c4511e62b241dc883d108229fc38a80f711d6230c44c886911020d6c159824f049103de37986f50086027c2bb8175188a23dc56483b910821c5441c87a1107628f43ba88f309160054461889911e221a444088e711d20d6c159826717ba0d6412784f302b606044da82fa817f23dc4758b2919a611e43724043808615dc0054043804622bc3628ba30bca0fec2bb81730aea15e42bd86f50de6010c4e982cb16fa134426e80631aee122c47b8ac708260a340a88309107621044ee871509720d4446b88c516a221aa021c173115e1b1400b8d010242121c22d80f7107628f451c8e131c22085c02184dd017e0f442d585c710d1010e3628cd3091623dc32e804302fa211a119c2a9184e2df210dc82d153a293a108c8af1a060c5c016409b82620b0c04d41198232001a0c3c1870d01080e65f82fe819723d406588eb0df6080a105c6a706b603144f48a90840723cc0b98c4502ea226447888c30d4e18241ad8a911072265449d8ba31101032e4798173188a15540658015113223d447488f10207182404340cb8196020a053c2290332040c27380a71459080630483328207040c0cc82d313fe0a941058b8683d70b8c57e41e989b21c142b041e3993214ba0d7c6a503ae260c2a24195849e21a20c8c50b154614c4231883081b7036c474411b8c122d7206dc4df109e23cc26884dd09be136c023811b11aa0644366890f096a125c00a8531187e1f6c3ec87d70f6226543d089870daa1b4426682010c3a036c34884b110d21b942e883c10c9619443d187ab07c9036e27a84f301b60e9c30f4191909e0d8c4798869084a17440f44167842220c208dc4db11d5011e26d84df09ba011c010811a82c31a9c33b413590821c541fe402198b2003c2ba857d0041046e44c86a718b20134457800f11aa0054434867702f223cc2e8857d11e218240f540478d9a136c62c800f0a0e137c022811b026a0b2c007822b008a1bf427883750b0215fc1e1854d008d04d626d8c59023f15d4007411b98b2003c2ba8869109e220416086cd08760134476841b0df2091a023c04709fd04360d28a3b12dd04062858dd6815f222c42f888f0b8e0642048c8f1036a21a201ac03509b61bcc37d80af050a043c00d8091021e136c14281f10b7a1bcc479811b010634042bb80eb01ab340400a8d6301aa21a446188ef049e040444c8dc111e20d6c31f860909d60cf2080c89d1216354c3f68b4e81ab035444a8861114622946ab8bff0335035606a8d0906b636cc534821681ab358c1e283b71076182451c8923040621ca057c6f30a72136c01a816703e100d637980348123020c4874035823e00d404885df0a71024601a811f0be2136c0b34035823e1bec379860b150600d4454829f1b5a1a9c2be8134806b136c049811f0df61bcc35b8a8311e6182c048819513f20abc35c803503c6225201ac09113f2043435c86a7046602bc43e888b10be00d42be8743111902be35386b90122099c057810110ca15f40ae80d5119e0c3c39c816106521f943f38987101226441dc867b17760d9c23640af84ce02ba0cac2af103622244658921043602be35c835b035e24ea048cc070afa34040ca80af0122185c465886f03ca246a08fc23909b60a1454185750de61bec08f423989b60a1400d86f30df61ac411c808104750646445819110f108ee2ea811f8106047a11cc9f3099106d630481b4846b12ac11a42378d3a185c60942358d5a2ff202cc4c300b1061e532818683c7024c17282df10c2078c410423391ba219c46081e310fd08c63528b02845f113453a422b8596028a113ca3f12ed045e19b82c506da270c4a08227022e001a113cd8f022e002210ec54306be1ba2106c2d5102d047626e83ef0df602fc00b82e114890236165819d054a260408e808c817b182405e4065849e04c440888130fbe1c542b187d519520c7403242038b8e1242058c4df016107f60a98c1483cb192c2e381e483ef1aa41d7883b13ba28e425d89ed045507b6169851283cf10c44f284d50a6e128a0f2c2bd04ce0d6c0d083c70f01078e229893a83bf13744d380170bba0ec20ebc35f15850756329835d0dcd073e2bf85811aed015e30486490a62017c50f868700ad072e350822682570b0c095410599a20412071c2b301c5071e487849c83871aac3b240b1809602c203cc6a100f101b634f806c83831a9c18940d78d4e035a0dbcd010c4106d62e381e683631a9c24d41ab802a2cda0d2c6a30a9506863558958832f1a945e4418d8b7e1c3a0c3c6a517ad05e628a81aa81a716fc1c840c58d3e1a5a006c0c50019011e023800c801300240694007800e034a046c007011905b6025804589ae15d40224059802a23bc4578059082d05a65328a1e82a31b946b68d24823f130c47988991602243c46188ef023e064201ac03510f104a600a8d2a8247)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1406c883b107e27743ef855f0262213c05a8ac5086d036635181f503a902ae4168827106227744c387df0dd2157c1a68131054e213c0318ba502ad021635186bd06422a141f88a5d104e197c097898700020e1c37440778032004c04282d300ee14e411485df040e2a0c024407780261bf200cc08500260064026857511de0a8c3518076803312a447a84e10dee0064055888080ef23d400988c300ee013400a843b07e215d42bb832e8033179c25482d31506138437b80970032081a03bc309064201dc44040a58bba05b4052406d869a270201ec30b04d21e643cb87750f1209f41788d1d0446042401e80d9134100b63618a85138e0c84036813304f21a64349826b09ea13cc1f880d908e600b20abc8810412239a0a3c61d05910146288850f034a192c41d8839107a28e44ca87890f4229fc028817f06321c0405d87610f661bfc27c8275152e076c21986cf08d219ea029c09703c9000635c81d50e6a1d1c3db88310fbe209c3c6882d0eea1ba41af814b06421a7c016800104d6030413e827b09ee014c0ab8146805b1edc413878d0d721ba41af814b06420754395874716be13d40fd802d04da03020f6c6b9012e1b3446183210d3e07b4680820f8106213c44c82a31869063e35186cd12c228e441e818f089d06d64c18230812f020c477820f1186025c46181a710d206d458c409791d2179c37b88f30c96085444c80970951085635186b90d3e09dc366835b03861b9c245860b04c9083e36686f70a71080e133835b056226420ffc4e1134e1bdc0014107930e1e3437486e5029613cc27a810708e60daa06dc08305961b3400180db13a60eb42f841fb807a0364060400785be001a012c1b9004907a60b684e70451079e47582a304be27d20f2c6f311e9075610e814b1265074611381c483272d6c497852d07a2380437241778d5616fc3f788090b562bcc0bb8703178d00e635585bf0f8a1c945cb869b03f61fbc404819304320e943a68af302ee093401c418f8c121af43ff882d15b213ac368403b8022063c39d803a8247048c50f886682b3056459681fe80731b1c3238ad90bee2dc433e803903fd073e351815d0d3a099c159827b0f9626cc311807e80671a7430b824f16e9001e146828b026e0c14019847701da001c00483dc839b1a743dc41b985b220042f3860b003224c42ba83cc815715ec0b887c30372006405582da8377311426f84a9016106e60b885e705ba07340e8822d0aea2f5451082ec813b019c3788090813728e44f0403b82620b0c04d803b013906be493891310ae21c466c88cc833702a45be416982d20c320c2c1850249062e5ec8248830306042e6881c830321d42e18924828f04c4584855f088e11a40f4412593ea28fc40f40dd8d460aa4153817b01b9040627c84f716be143438f40e19196079c488406b895601ac0a384d5024a150206bc4d9056a1a7c133883b107220fc51e89950fbe1e3c08086d501c20d9c586818b01ad04964ee812482fb03d41024163802a0e820adc8f7193a20ec24580150e5d050618f820e81bb0d3406e41258f9a20b441d84f509e6271419540f78046220206fc91f0de2248206ec6ef0b59031619683388187226445782a3138902fe13882f6811b0b1c63e81cf051900ce018803304061312044c7b50865013e0b8828a805305e437e402785c22b4a00bc017004e26540148c3114c500a609c8082802f005c4614027802e265435f83170d3e230c36686d50df610ea00bc789132a1afc34f8269101e0d543db8215002e1624226857d11de020c351802711d1005e4ca880f002e19cc34f82690f120d545d787b708aa085406e89b300521c8c40186250be6113449f8575129a1d4c0a081630352007c3e98823132a1edc3c48355042a037440784550d7e1a7c134801d0f8a1554277851680530af443489950f6e005c15f82af0d9a17b442786f715fa23b421d8575009d005e4ca87b70f120d5410a80dd101e11544a6869f04d22ebc4d986bf062e005c01e87230e3e1c043a987670e6e1d14479893d00522aa415f8052805305040b187b701ba0d5447980c5167a037c3ca80290ca6261c06184ed13e1005e34f827d05020af40a088f30e4624f400b402789de1f1200bc75302c5000e00b86fd11e602343bf808d01aa03cc0ef80170bba02fc5648555004e0fec47a8089090a230c43488e7000623b2044c8f502422b24013804d115e121c22d88391082265438a88c3046e0c44044408d81aa14e200bc6fb01aa005c2ee8782802f035437a853905b2292c2be8016804f243c0268d02802f05cc06a86f505b214e41dd801701ee013445781250a5a339c0ad88391052009c04684f11a1a12b41ba839308ee26041f6828b183e0dbc6308500824b14e40b98175024a20e447a815b85b223b447888f304fe0442092c6e50a922b24081c34d09e103de47b843b01d623d206ac09f0aea0352075c01511e623c45948ad481ab010c47a804301221bec21d857702e6035440082d1002a23cc47888e91132040c47540d582ea005447b8d1b107226541ef40918aee010c06a8575110223d447988c3012223ba06ac09f0aee05d42f28043017e15d468080eb11e621a447785c701a9032e3e388e6817f06ec4e94065808615dc06540438086027c37a8065017e21a44798c451186220444c81e50291) (ReplayFast.packedGroup 6 0x8c0bc8002801b239c0098869000e23c446a800d004605e447a88f3017a2b9a006c8d50002226447386ad009a122c0098869000e23c40ba888104ce15d447685cf005601e411788f280130d6c26884db0011001e2bb80068013138c0be88e6800f0df42d7804d11d200542f9800111320ba400688f508761af44758007070a004c434837d0d5637042bb88ed001222043b882670566124c15181cf06520c9c03f87e7132a26cc5ac87c50f1607342598701003e1d8437f87a9028a03941df81dd01ae052a004c0070026013419687311ac204dc18282ff018a11dc076800902320f72003c00d11ea230c475804d11d21af421d80150be6000444c82e90d4e0a8c60d89e3107620e44ee89950f421b54542830906460c9444080070916161447384f509e601ac05b844b109e0c040af870105be0e043a287b3051a03f41ee80c1074601c421984710979001e00688f5009a10ec47486bd1186000444c82a313c620e44ca8a851102005436a8309107e1f7c47586fd0aee001c05a846b109e13445244007809a001c02e400d809a23a4361800111321a9c00686f500461bc417980310dc204f4034883b147a23a4361857d01e202ba018c0310b0a1bd4011830900aa160c2be809d0eaa021204ec04d11d21b0c00088990d4e0054440820f1185021626f86111995015618482f3009a23a4361800111321a9c37a80230de201a42bb805480d315f464e4055802a000444c883b10821dd438a88f300aa21f443288cb04ce0acc402405586b616a40ca8388808723a4473889909161ab4461801500fa2202018c0f70062013424588e9002a000444c8ac900fa14d2018c04d11ed00b647a86f10302037c48d85c710dd00664ca81628003013400a82e9006223d401680cb165201541c28069008623bc00088810642025c042843b0c960fc2000c04300d200042c28019059608cc2bb84ac810b23d44778385019623a400a8097087623ac669808480d300042be82d50002161400c806916f9020647a88ef070a21a435e88f30a72093c0d2864b0b8e024441d81870a3e23544ee83ff09790156000858511860b444e1805500d3160c6f54055806223d446182d1138601340168b290196122c47486bd002a0a4c1748bcb197a0c2437d843b020e209c36a402d8002006401688c305a215f4034402d800200c401686f70532010e2be8000805b0e1401888f500020064434804d11d2005421d82a30086220415e87b7104e261c3c6802d0ee21ca2021c03111ea000400c86fd01fe0452000c019006223d4434804d11d21af40008043070a015437b80810122029429c408191aa23c400a88f302e600d430485d1049e213c5198b7715c2202c44083090eba0b2c0fe828a80ab23d447888e9002a10ec47582a3013a1a8c477804b014a213c46a808100a90276478801515aa23cc04080a509ba17ac19789d302de0fc2040c8eb070a1af400a80b100f6213c0988a5d0abe0c843eb8881130e03fc18688ee808700c447a8001009a23a446186fb059e010c16880a510020282021c84f11d623c400a88d500860156479860903210006174804d003200c400088f51652032c478886900aa220408b86f71186000c479824f11aa18242e885e880ab0ba402688e9003200c447a800111ce23c435e86f711e618240cb8839132a24ec52d400191ea2ca4065848b11e221a44748015087623ac07580430002220416580ff11de0cbc1868c7107e220ec476830913ba15ec0f78d8303462df46bb8ac51911010e37c88c280032b5435e87b706420af441383f1130e1e3432d800109ea13cc01681d5017210bc0aa8702806300c402a89630de205cc0ba86f5004600646c988e7009a1b340f288f70de200642ba8ac700861b9447788d5013620ea02ac04d00621bd401186f1003223a42bb857d01022b1c47983fb11de239c02a883b0349020636681e50de201344748b47013a0d3404088e700ee2c0466d409d8de21b340f2804d168623a447386c3168e147c03182ad02f623b4479810d11dd020636681e5009a122c1a688f70606152203bc1b5174101564618869110223b4473815d039500c637a8031003215d404e857b0af202a40cd86b3199900c637a80230de200640c1805509ba029402685850b06257c0548d6f07d601dc01883790192053203bc6cd03ca1542006c9530c6216142c185fb001a0c1202ac077003215f402a86b300d101de00c86f500461bc40c140698b0a160c0cd40558b0a160c0548d971add006602a88ef00321b340f288eb0046220437888f30dea230c09e82d3009a23a436182a30d46192c372883b107a210451c8a7f0e2a01a456986b70ab623b42de88d502d6037450f8a0902f6181447382a50dc202041a683090c4d01a636681e505461bc447988ef0c9623a436186a30dca20fc3ef88eb05a61344357806915d2182c1b18a0b109d01a636681e505461bc447988ef0c9623a436186a30dca210438a883f0fbe20f453f883b13ba23ac169848b1b06239c14d853d0a3e213c031806902620afc09682a7176a157c1a6818a80ab0b4c02688e902da08a40a7834109a20d34031820511cd0066169801900ee02ac115857f00a902ae47a801300ee1bdc475804d087619cc00c88ed118623a435e82d3002a0ba447786a30546144c26880850156073436a8719064a)) (q (ReplayFast.packedGroup 6 0x22bc00d81b11131006e378857d000e12d40798b4705be0004457803311d21b2c0b9851f00c626044cf8c7d033a067c1bf801b022602b42bf83dc806700cc01ac179000e1bf2019c57d001500a600386f1002613740f04023800e23aa00cc001115e0d54654401391de1bc447a84b5000e00044578015118623ac434808311aa2be42e4899d105a20c44198741147a1ec43ef871504a62264058884f00f60b0c0088403021600ea006c8cb122221bc42a837119b1001e0f28001115e00544618355000e0034440801301fe15d45f388f311da136c30b8b290efe31da009c08311de23a400984d109b6138447388d507b201da009c1e50d9a1bdc3e18538801b001c4618053001a0184427400d83ca000445780170f2e1df42ef831106aa024c15f838907160904006889904520124518400d857e071404a81c0800f079400088af118621a40038881002e1e5c5e181a6800f07944348001115e230c1888355002a1afc3668277000e07fc46a800d109e0b0c00886f711e600cc12782a10ba2023c47683890f321e5c3cd875d132a29fc0d9899d028e04fc0b2809f0ea623a42888722801b1bdc01a400783ca21a44618015000222bc35f8b2911ce001c15b82c31132213c54185bd0dee23cc03a88f10afa020c47788e90196122c0288c6c800f07944348001115e230c18883550d7e001c07f88f3006604e2003c1e5118621a40038899001a0b2c4738b290d9a020c11988e90196122c03186f7010100360f28b29000222bc18883550d7e2a0c2de86f711e600cc03a8834800f07945948001115e230c18883550d7e001c37b88f300661f3c476810f11dd001e137829311ce230c1888355002a1afc077884f0efa28f44ca87890f3220ec609899d175e26940eb800680130004457889904de0a5c0e28b791b09001e22a812a8003000446186fb000e1be400088c2800f000446186f511ea001c0ba800d0012101c68d8839132a001c0ba804d11e200a44744001870a0024000800d19a2001c0ba801311ea0794378800b02b6004c47a80230002369444c4013800222641ad8019107627740098007089a1b34000889906b600340048015009a23c4477848b0196070c304888111e600e437b8d828073001c004832f009a003400086f71746334c0e34013800222641ad8013003300240038d408027005441c8995000222641ad8009001a33440038aa30f4e03a4191804d065e23a447888e7067a143c21788bb017e1c7a006c007001a006437888f5089a0024000801311320054026832f11d223b40438ae718d5006600c8013001a002400380011a09006637a800d001214e2009c00d0012004c00c81e509b6025c366888108d614e200cc01311860034476800911de001c478804d11d2005425a817500022264475805502e623cc06380190b7e0fec26e89a71102099c01c84b1096605dc3f381d3153e163c0ac87768033001c47980c702e623ac476800911de0134474801511aa170400c888100be008c47a4055801a001c00088990de223d42268c1a8033000444c826711da002447788d50b821aac00388f1009a23a400a817505d205cc4798363018e19ec4058809153a28e439781d3189206340b58af309660bf4385876703b100360068013001a1be400c800d009a23a4004800702ea000444c88f111de21a447983cf0fde26543b6802991e623ac00a820080331bec006c04d11d2005400480070002226400680290032079437b88f111de21a4479832f0986063c24840198052003400c402980520054004800702ea000444c8067047a23d4477888111861aac04b8321041d00360148009000213740068067047a23d40f68880801b20041578029009a23a400a8009000e05d4000889905ce008c0ff88f5087623c4477886911d6230c355832f001a0a8c18681850c2a0fc441c869904e209cc19287a1140a13ca014c02901a2015a014c0550051015e02a84df050a0134004800111322e8c01888f5087623bc434888111861aac13380e280ab137c14286f700ca00d2018c6f101a900a626f82850033000400488ef1b8221a446a800911de172400388f1009a0a8c31f400d8a62006459a4009809a23a400a800702ea000444c88f1001a230c00488f503ca1bc401188eb02e623cc440826705621a9c1ad82a313ea049441d883910821dd40e9871515b605042ba88ed018e0ed44b9807d0856050c12840098d9a0034461800711e20134474801502ea000444c86a7001223ac21d82a313ea2b5441c88f3132a05e454288808013000444c800d1186013447480090dee000444c800d11860d6c3538029000e23c40b988f315221824105883d110229fc5f380b2805300c401488810d9a0034461804d11d2001c0ba800111321bdc475843b150a209c4c389f48063000444c802911020034461800711e205cc10588f2805300c443486cd001a230c02688e9000222645f38009005100c600681a90062220407f88f30ba2173446a809111d900c60d4800d1186001c47881750002226413b81390c1e1dc46218775105a333a006c6f9001a007c37d88d511d6004c43488f30ba2001c478804d11d2015c3b6402b802a1bd437d88f500be23aa00fc5dd0df207ac08e400d8df2000444c8013001a007c440826711ce1ab4026848b10d2001c478817511e600ac06a88ec803f) (ReplayFast.packedGroup 6 0xc2c3ce81310072078c38887df0c2600f43e8401b802622643538001000e001445780150cee184400d8013000a000445788990d8a13741f784cb098e018c29688c3037a220200dc0090002001c0028013115e121c011808311d214c409a81b68027004c0028023000222bc00d801d1102230c47782690616012c0b6809904421e643ba857500b5007600488f28037004c00285a50012008c0038001115e1b1435188f31102230c041864b11d2078c42781bb09be064c47640198002022a009c009000a001c00088af0032020c474848b0d96004c47988e711de23dc354801b11aa311414d8260803723bc00088af010623a4365802309a6268a00cc0190012001c0068015000222bc594801d007e029a00cc20d002700340118001115e002e46188e7109e0c2c005400d800a2202005c6c506aa2d02004c001000a001c005821f000e002437888f5000a000445786a7113222044618b29002e0d54025879707f9002e004800b0d4a1a9c44c816d11cd002e00386f111ea000445786bf000a008c44088c3002e0d543cb883907fa2efc5e089c10a5a101c4c284df0405002637888f50046001c00088af002a020c21d88ef118623a4298801a800b008c0038001115e002c00482df000a1bc456288f5002a020c21d88ef11aa230c4ce88e9105a277410988e7016a004a002c00b010623a400482df001a0a6c0d6800502e623cc0118001115e230c47680c710d214c41de400d800a05cc00488f30016008c0038001115e020c47488ef11aa23c42e2800d03e206fc680803b02d2179c063400d91aa2d1c24588e711ee2a32004c00b001a00a400c80090016001c00088af0de211ac47a8047002a020c47788c30546006e3518c6c8033002400680070032139c235401980160034014400f800e101a004c00b000a003400c801b0026001c563800102ea101c415800f0011006e00c800d000a002c0008058803300143788173001a002c3788823008900360058019005a006c165808300620032016c0190bca002c16e804f02e2020c1ca800c8037006400d86f1013e00d200dc0910033006400588ee8033006c00c88e88037002c003800e803313a400d802d0596001401188f11186213c4768869001a1bc40b988f30c0e2b445458018805b006c16584e9000a05d40058007000222bc4d38ae911e2230c476800d09a2239c47b86f1065e147c0fb88f306aa287403185a71401006e274800502ea002c003800100360b744d38ae9109e134424588f70209006e4348001115e2bdc0908001115e226413784e9000a002c0d0878112c200cc36686f102e600b424840058016008c00088af000a005404188e90d96006c44c826f006a1bc4024804d11de230c42788f315ee1aac11a88e709ba269c4348d5115950136002801b09f50126002802305d6002c041801b006a1bc444c88e9000e230c42788f31b8a04c40f3403589f600ca00dc001115e002c04188e90d9600540028023000e006c17580350de223d421d88c3109e0c44098853114b900d600d800b000a00a604188e90046001c00088af0a620bac36588c311de213c47983550d4604c407389bd0dd1006e1658001115e002c04188e90d960014003800d0de2006c2bb8e29158e23dc0a8883b147200a4031898d02f623b4477896f11e500a641d89dd19a62e94473401b80160b2c57488011c51003600a8007000222bc47a843b11860c444ce88330e2a00345748a4b0bd636ea006c015000e000445788c3133a20c43ef8023109e04c466984070abd002647a802311d2142c0058ac7000222bc0038407035e002441c89950036134435b85e3001a1a744ce8ddd09aa231200dc8410e2a20fc3ef883b13ba142c23e84ab04260a4442687491181002600088af0d7e002c00382af05ba0b2c0098487080e002451f8afe800b15dc00088af0d8a001c2f9800b004600a4041829b11d214c4024889915fe20ec41c883d13ba28e43d08a7f009a1bc400a88f3006a07c42de81b1096212cc46a88ed11de0d8c32580d315e619fc17a8b71169a0014044801a806b23a42458034809b008c005808311d214c414d82df000e144c26f84368093008c005808311d214c414d8007000222bc0df8ac7002a122c01a86f111ea10ec2524035800e2b1c0118531000222bc362830302a100a60058e290052000445786c5000e002c01a88f5080e2bfc41c8995002a020c461843b133900d6000800b0052001c37888f3010623dc01a40298002001c16f800b004606fc01488f3010623a42988035868a23ba005c0350de21dfc2ba800a808b008c00088af007623ca00dc1010a1213da005c0350de223cc00d8023000222bc00580f3050e012c44c86a70077230c46a806f10d1002e00d803503be15f4022800b11d21bc40118007000222bc46183550a621524532803a808b00d42be800b11d2006c0ef802305d6001c00088af008a226446188290a6220fc3ef846f01cd00ee4fc81230a52125c3408d0f0c0e04ea01cc2b90262278c41d883f108228f43ef87150f1e158c5da818907c6123c0f94033800e00044578af701f1006e47380350aea1bc447984b5000e006c6698033091623a40118537000222bc01c884f118607e444c82cb1652033c0668868807312d4003801b004614dc2738be701f5006e25a80330916005401185370002))) (q (q (ReplayFast.packedGroup 5 0x445788f5110223cc00b883900162ca42038a2f15e9002e00088af11ea220400b87d90efa09a4475801300060fec1b1800900160a1c0f4802100f6213c44c8565056a071404a82108017004c47a88f3110200240018001115e04a443485d1001604e2009c6f90009002e618861704350026041800b000a134400480270df20062005c00b000a1db44408001115e005c3ec855500060fec00286f90849002e00788ea8007235400280030016226400986f901a9004e00088af06c2001437d80d105c22b4c40084d111ce03d4102811f11d1002e00286fb05a215d437c86f51002020c21d88f511ee15dc07540038016000c004c0050df21e0a001c00505a21bd400480a3000602340cc8ac08013001437a88f5001e23ac0048b2911ce00a400088af1102342c00b8199107201b44fe400f8df60012005c009000a2264564800b001a23d447686fb11ce0004457836104de0054002840711d625dc41d8839153a28f44ee89950f12005c18d8baf039a220438f870107760b64051877b19a6213c07a88f3097628d463f8617075628541df813f0b25003637a80048017226400287830012020c2458015000222bc37b88f70361002600286f9000a007c3c140078a161e844ca8029000222bc18c831b0e3e0a0c5af84f505de2d6405d40059186004c44c8001115e0d3c00d8009000e00a435380051076275c3bf87d0800b006c473800d000222bc011801b0016004c44c800d05620004457834f00460c2c4bb88410e2a0e241208775001e1a845548a3d000a2ac440f853702f6054c00e801b05ca07242ef80830085003e007801311321a9c0118009001a0ac400088af06160d3c00e81a9003600145588007005223ec48f8cd701c225dc0e88a4310aa20ec41c884100e601c44ee87890e2a0bc4112814305362374269802f0c96026a007c01311320004457800f138a00b441d400f8036003a016c01311320034158800500022ac451e881f02f61dd401888af06160d3c00e801b000e00a44e28259108200b438a8bac8063004c44c8023001a0ac400088af06160d3c00e801b000a2ac4014853712ee20ec4208a430eea1c540bd83890482002c016c5e7000222bc17281c9002a054c554402980021b14457401d802a00b200dc001115e00742d2808311d21b2c00988990d56005400d8005156200240118007005219dc29888f315fe192c41d88390c1628f451c878916b216f42d685ab11aa230c44083d7008100764778015003a00b60098899000a001c0008161115d007600d80050002004c55888990012008c00388af090e0a1c479803705d61a9c36280151102230c46a83fd109e) (ReplayFast.packedGroup 3 0x20ec41c861d147205fc003401191e6003447a800f000623ac47383350291002e00286f9000a1db4007800311e6213c4758015001623a438e81908017003c00183fb06c623cc42788eb00f60054002800905b200044578083001620ec41c883d107e1ec44ca8a7f0fbe1c84009840711ce139c2b18be70d6e049c43485bd00220f5412287268027003c4758009000600141b2802511e2046c434400b8106003c00188f311d6001400482d900160d9401288f110d218242e88b5d0aea202408888ec8017003c002800905b2000c1fd8029000222bc2038b2909ce27143748be7185e040c44c4009801e001437a80130012)) (q (ReplayFast.packedGroup 2 0xfec0008b4711e623d400388ed0c2e23ac01481670355000600588f311ea001c47686170006172c1fd800f06c623ac0148001115e14e402588990fea05cc1b281ab13d2030a003c00b11e6003c00a800900060014000800d11ea23ac00881f1037216f42ea8869010623bc06d88e90546192c35180c30056) (ReplayFast.packedGroup 1 0x1437c80050dea23d400088e7001e000c479800711da185c2e588eb12f205cc1b2800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h60 h63 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),Z1812,(R u113 Z2745 113)⟩,⟨⟨Z510,(R (R Z4052 u42 42) u106 106),Z510,Z510⟩,Z1294,(R u71 Z1999 71),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4128,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3318⟩,⟨Z903,(R Z1585 u127 127),(R u121 (R u113 Z2529 113) 121),Z3577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3861,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),Z1849,Z2770⟩,⟨⟨Z555,Z4070,Z555,Z555⟩,Z1354,Z2049,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z732 71),Z4151,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,Z2363,Z3376⟩,⟨(R Z945 u67 67),Z1634,Z2583,Z3620⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R Z1900 u69 69),Z2803⟩,⟨⟨(R Z601 u5 5),Z4090,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,Z2203,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u1 Z798 1),Z1519,(R u63 Z2396 63),Z3434⟩,⟨Z991,(R (R Z1718 u2 2) u42 42),Z2650,Z3719⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4033,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R Z1210 u72 72),(R u70 Z1946 70),(R u63 Z2824 63)⟩,⟨⟨(R u6 Z647 6),Z4108,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1419 124),(R u124 Z2266 124),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z866 u2 2),(R u63 Z1547 63),(R Z2459 u64 64),Z3517⟩,⟨Z1034,(R Z1768 u3 3),Z2683,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1832,Z2755⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,Z1312,Z2005,(R u57 Z2915 57)⟩,⟨⟨(R u7 Z701 7),Z4134,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2331,Z3323⟩,⟨Z913,(R Z1609 u64 64),Z2541,Z3591⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3874,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),Z1858,Z2782⟩,⟨⟨Z567,Z4075,Z567,Z567⟩,(R (R Z1372 u89 89) u123 123),(R Z2063 u72 72),(R u57 Z3013 57)⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,Z1500,(R Z2378 u106 106),Z3384⟩,⟨Z951,(R u1 Z1653 1),Z2613,Z3641⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4018,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,(R u6 Z1912 6),(R u63 Z2808 63)⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,Z1404,(R (R Z2219 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨(R u65 Z824 65),Z1531,Z2410,Z3445⟩,⟨Z999,(R (R Z1741 u66 66) u106 106),Z2657,Z3733⟩⟩,⟨⟨⟨Z481,(R (R Z4037 u42 42) u106 106),Z481,Z481⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z2839⟩,⟨⟨(R u6 Z653 6),(R (R Z4114 u42 42) u106 106),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2276,(R (R u63 Z3234 63) u64 64)⟩,⟨Z876,(R u63 Z1553 63),(R u128 Z2467 128),Z3545⟩,⟨Z1045,Z1774,Z2689,Z3778⟩⟩⟩,⟨⟨⟨⟨Z161,Z3831,Z161,Z161⟩,(R u70 Z1102 70),Z1837,Z2760⟩,⟨⟨(R Z526 u67 67),Z4061,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1320 u89 89) u122 122),Z2022,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z714 71),Z4140,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2339,Z3333⟩,⟨Z926,(R Z1613 u64 64),(R Z2565 u49 49),Z3610⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2788⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,Z1376,(R u57 Z2081 57),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z758,Z1510,(R u63 Z2385 63),Z3390⟩,⟨Z973,(R u113 (R u65 Z1676 65) 113),Z2619,Z3654⟩⟩,⟨⟨⟨Z433,Z4022,Z433,Z433⟩,(R Z1184 u8 8),(R u6 Z1921 6),(R u63 Z2814 63)⟩,⟨⟨(R Z627 u69 69),Z4098,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1408 124),Z2223,(R Z3179 u64 64)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1536,(R Z2432 u127 127),Z3479⟩,⟨Z1003,Z1746,Z2666,Z3746⟩⟩,⟨⟨⟨Z490,Z4042,Z490,Z490⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z668 70),(R (R Z4118 u42 42) u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1450,Z2285,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z886,Z1563,(R u128 Z2481 128),Z3563⟩,⟨(R Z1055 u69 69),Z1783,Z2696,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3837,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),Z1843,Z2765⟩,⟨⟨Z551,(R (R Z4066 u42 42) u106 106),Z551,Z551⟩,Z1346,(R Z2033 u8 8),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),Z4145,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2354 u42 42),Z3351⟩,⟨Z933,(R u128 Z1623 128),(R u113 Z2574 113),Z3616⟩⟩,⟨⟨⟨Z368,Z3882,Z368,Z368⟩,(R u71 Z1153 71),Z1886,Z2797⟩,⟨⟨Z587,Z4084,Z587,Z587⟩,Z1381,Z2193,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z787 u72 72),Z1514,(R u63 Z2390 63),Z3417⟩,⟨Z980,Z1693,(R u113 Z2636 113),Z3690⟩⟩,⟨⟨⟨Z453,Z4027,Z453,Z453⟩,Z1196,(R u70 Z1938 70),Z2819⟩,⟨⟨(R u6 Z638 6),Z4104,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1414 124),Z2241,(R Z3184 u64 64)⟩,⟨Z854,Z1540,Z2446,Z3505⟩,⟨(R Z1025 u5 5),Z1754,Z2679,Z3759⟩⟩,⟨⟨⟨Z503,Z4048,Z503,Z503⟩,Z1290,(R u71 Z1988 71),Z2878⟩,⟨⟨(R u70 Z677 70),Z4124,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2302,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R Z896 u66 66),Z1572,(R u121 (R u113 Z2522 113) 121),Z3570⟩,⟨(R u6 Z1069 6),(R Z1798 u67 67),(R Z2726 u49 49),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),Z1824,(R Z2750 u125 125)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1295,(R u71 Z2000 71),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z695 7),Z4130,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨Z905,(R Z1586 u127 127),(R u121 (R u113 Z2531 113) 121),Z3578⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),Z1850,Z2771⟩,⟨⟨Z557,Z4071,Z557,Z557⟩,Z1356,(R Z2060 u72 72),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,Z1496,Z2365,Z3378⟩,⟨(R Z947 u67 67),Z1640,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨Z391,Z4015,Z391,Z391⟩,Z1168,(R Z1901 u69 69),Z2805⟩,⟨⟨(R Z602 u5 5),(R (R Z4091 u42 42) u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,Z2205,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z804 1),Z1525,(R u63 Z2398 63),Z3437⟩,⟨Z992,Z1720,Z2651,Z3721⟩⟩,⟨⟨⟨Z474,Z4034,Z474,Z474⟩,(R Z1213 u72 72),(R u70 Z1949 70),Z2835⟩,⟨⟨(R u6 Z648 6),Z4109,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1420 124),(R u124 Z2268 124),(R u63 Z3231 63)⟩,⟨(R Z868 u2 2),(R u63 Z1549 63),(R Z2460 u64 64),Z3519⟩,⟨Z1035,(R Z1769 u3 3),(R u124 Z2684 124),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1833,Z2756⟩,⟨⟨(R Z521 u67 67),Z4057,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1317 u89 89) u122 122),Z2011,(R u57 Z2917 57)⟩,⟨⟨(R u7 Z704 7),Z4135,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,Z2332,Z3325⟩,⟨Z916,(R Z1610 u64 64),Z2560,Z3593⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3875,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),Z1860,Z2783⟩,⟨⟨Z568,Z4077,Z568,Z568⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨Z751,Z4160,Z751,Z751⟩,Z1502,(R Z2381 u106 106),Z3385⟩,⟨Z952,(R u1 Z1655 1),(R Z2615 u49 49),Z3642⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4019,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1176,(R u6 Z1915 6),(R u63 Z2811 63)⟩,⟨⟨Z619,Z4095,Z619,Z619⟩,(R u124 Z1405 124),(R (R Z2220 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1533,Z2412,Z3446⟩,⟨Z1000,(R (R Z1743 u66 66) u106 106),Z2659,Z3735⟩⟩,⟨⟨⟨Z484,Z4038,Z484,Z484⟩,(R u57 Z1225 57),(R u7 Z1965 7),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z661 70),(R (R Z4115 u42 42) u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1430,Z2278,(R (R u63 Z3235 63) u64 64)⟩,⟨Z880,Z1555,(R u128 Z2469 128),Z3546⟩,⟨Z1048,Z1777,(R u124 Z2690 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3832,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),Z1839,Z2761⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,Z1322,Z2023,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z720 71),Z4141,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2343,Z3335⟩,⟨Z928,(R u128 Z1617 128),(R Z2566 u49 49),Z3613⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R Z1875 u5 5),Z2791⟩,⟨⟨Z578,Z4081,Z578,Z578⟩,Z1377,(R u57 Z2083 57),(R u128 (R u124 Z3097 124) 128)⟩,⟨(R Z760 u8 8),Z1511,Z2386,Z3405⟩,⟨Z976,(R u65 Z1679 65),(R Z2620 u49 49),Z3661⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4023,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R Z1186 u8 8),(R u6 Z1923 6),(R u63 Z2815 63)⟩,⟨⟨(R Z628 u69 69),Z4100,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1410 124),Z2228,(R Z3180 u64 64)⟩,⟨Z845,Z1537,(R Z2433 u127 127),Z3495⟩,⟨Z1004,Z1749,(R Z2673 u60 60),Z3749⟩⟩,⟨⟨⟨Z493,Z4043,Z493,Z493⟩,(R u57 Z1232 57),(R u7 Z1974 7),Z2859⟩,⟨⟨(R u70 Z670 70),(R (R Z4119 u42 42) u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1451,Z2297,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z889,Z1565,Z2483,Z3564⟩,⟨(R u6 Z1060 6),Z1789,Z2700,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3839,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),Z1846,Z2766⟩,⟨⟨Z552,Z4067,Z552,Z552⟩,Z1347,(R Z2034 u8 8),(R u57 (R Z2929 u49 49) 57)⟩,⟨⟨(R u71 Z727 71),Z4147,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2357,Z3372⟩,⟨Z935,(R u128 Z1626 128),(R u113 Z2577 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3883,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),Z1889,Z2800⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1383,Z2195,(R u57 Z3110 57)⟩,⟨(R Z789 u72 72),Z1516,(R u63 Z2392 63),Z3425⟩,⟨Z981,Z1696,(R Z2645 u123 123),Z3696⟩⟩,⟨⟨⟨Z459,Z4028,Z459,Z459⟩,Z1200,(R u70 Z1940 70),(R u63 Z2820 63)⟩,⟨⟨(R u6 Z641 6),Z4105,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R u124 Z2255 124),(R u128 Z3198 128)⟩,⟨Z856,(R u63 Z1541 63),Z2450,Z3509⟩,⟨(R Z1027 u5 5),Z1757,Z2680,Z3760⟩⟩,⟨⟨⟨Z504,Z4049,Z504,Z504⟩,Z1291,(R u71 Z1991 71),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z679 70),Z4125,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2317,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z898,(R Z1582 u127 127),(R u121 (R u113 Z2523 113) 121),Z3572⟩,⟨(R u6 Z1071 6),Z1799,(R u113 Z2733 113),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3823,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),Z1825,Z2753⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,Z1306,(R u71 Z2002 71),Z2908⟩,⟨⟨(R u7 Z697 7),Z4132,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3320⟩,⟨Z907,Z1587,(R u121 (R u113 Z2532 113) 121),Z3579⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z1851,Z2776⟩,⟨⟨Z561,Z4072,Z561,Z561⟩,(R (R Z1370 u89 89) u123 123),(R Z2061 u72 72),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z739,Z4154,Z739,Z739⟩,Z1497,(R Z2376 u106 106),Z3380⟩,⟨(R Z948 u67 67),(R u1 Z1644 1),Z2594,Z3635⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,Z1905,Z2806⟩,⟨⟨Z612,Z4092,Z612,Z612⟩,Z1402,Z2214,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z814 u49 49),Z1526,(R u63 Z2401 63),Z3441⟩,⟨Z994,Z1725,Z2653,Z3722⟩⟩,⟨⟨⟨Z478,Z4035,Z478,Z478⟩,(R Z1215 u72 72),(R u70 Z1951 70),Z2836⟩,⟨⟨(R u6 Z650 6),Z4111,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 Z1421 124),(R u124 Z2269 124),(R (R u63 Z3232 63) u64 64)⟩,⟨(R Z870 u2 2),(R u63 Z1550 63),(R Z2461 u64 64),Z3522⟩,⟨Z1039,(R Z1772 u3 3),(R u124 Z2687 124),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3829,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),Z1834,Z2757⟩,⟨⟨(R Z522 u67 67),Z4058,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1318 u89 89) u122 122),Z2016,(R u57 Z2918 57)⟩,⟨⟨(R u7 Z706 7),Z4136,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,Z2333,Z3327⟩,⟨(R Z919 u3 3),(R Z1611 u64 64),(R Z2562 u49 49),Z3596⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3876,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),Z1866,Z2784⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2078 57),(R u57 Z3015 57)⟩,⟨⟨Z752,Z4163,Z752,Z752⟩,Z1508,Z2382,Z3386⟩,⟨Z956,(R u65 Z1670 65),(R Z2616 u49 49),Z3644⟩⟩,⟨⟨⟨Z421,Z4020,Z421,Z421⟩,Z1178,(R u6 Z1918 6),Z2812⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,Z1406,(R Z2221 u123 123),Z3158⟩,⟨(R u65 Z830 65),Z1534,Z2419,Z3467⟩,⟨Z1001,(R (R Z1744 u66 66) u106 106),Z2660,Z3737⟩⟩,⟨⟨⟨Z486,Z4040,Z486,Z486⟩,(R u57 Z1226 57),(R u7 Z1967 7),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z664 70),(R (R Z4116 u42 42) u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1433,Z2280,(R (R u63 Z3236 63) u64 64)⟩,⟨Z882,Z1561,(R u128 Z2471 128),Z3547⟩,⟨(R Z1051 u69 69),Z1778,(R u124 Z2691 124),Z3784⟩⟩⟩,⟨⟨⟨⟨Z187,Z3833,Z187,Z187⟩,Z1105,Z1840,Z2762⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,Z1344,Z2025,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2345,Z3339⟩,⟨Z929,(R u128 Z1620 128),(R u113 Z2570 113),Z3614⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z1880,Z2792⟩,⟨⟨Z579,Z4082,Z579,Z579⟩,Z1378,Z2170,(R u124 Z3098 124)⟩,⟨Z772,Z1512,Z2387,Z3413⟩,⟨Z977,(R u113 (R u65 Z1682 65) 113),(R u113 Z2623 113),Z3670⟩⟩,⟨⟨⟨Z448,Z4025,Z448,Z448⟩,(R Z1187 u8 8),(R u6 Z1925 6),(R u63 Z2817 63)⟩,⟨⟨Z633,(R (R Z4102 u42 42) u106 106),Z633,Z633⟩,(R u124 Z1411 124),Z2230,(R Z3181 u64 64)⟩,⟨Z847,(R u63 Z1538 63),Z2435,Z3498⟩,⟨Z1013,Z1751,(R u124 Z2675 124),Z3756⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4044,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1235 57),(R u7 Z1976 7),Z2862⟩,⟨⟨(R u70 Z673 70),(R (R Z4121 u42 42) u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1453,Z2299,(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z892 u66 66),Z1566,(R u121 (R u113 Z2516 113) 121),Z3566⟩,⟨(R u6 Z1063 6),(R Z1794 u67 67),(R Z2721 u49 49),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3840,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),Z1847,Z2767⟩,⟨⟨Z553,Z4068,Z553,Z553⟩,Z1348,Z2042,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z729 71),Z4148,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,Z2358,Z3373⟩,⟨Z939,(R u128 Z1628 128),Z2579,Z3618⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),Z1892,Z2801⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,Z1386,Z2196,(R u57 Z3111 57)⟩,⟨(R Z790 u72 72),Z1517,Z2393,Z3432⟩,⟨Z985,Z1705,Z2647,Z3716⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4030,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1202,(R u70 Z1941 70),(R u63 Z2821 63)⟩,⟨⟨(R u6 Z642 6),Z4106,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1416 124),(R u124 Z2257 124),(R u128 Z3199 128)⟩,⟨Z860,(R u63 Z1543 63),(R Z2456 u64 64),Z3510⟩,⟨(R Z1028 u5 5),Z1760,(R u124 Z2681 124),Z3761⟩⟩,⟨⟨⟨Z506,Z4050,Z506,Z506⟩,Z1292,(R u71 Z1993 71),(R Z2881 u64 64)⟩,⟨⟨Z686,Z4126,Z686,Z686⟩,Z1468,(R (R Z2323 u105 105) u125 125),(R u128 (R Z3314 u127 127) 128)⟩,⟨Z900,(R Z1583 u127 127),(R u121 (R u113 Z2525 113) 121),Z3574⟩,⟨(R u6 Z1073 6),Z1800,Z2736,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1828,Z2754⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,Z1307,(R u71 Z2004 71),(R u57 Z2914 57)⟩,⟨⟨(R u7 Z700 7),Z4133,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1480 u89 89) u125 125),Z2329,Z3321⟩,⟨Z911,Z1593,(R u113 Z2537 113),Z3589⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3873,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),Z1852,Z2778⟩,⟨⟨Z562,Z4073,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R Z2062 u72 72),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z746,Z4156,Z746,Z746⟩,Z1499,(R Z2377 u106 106),Z3382⟩,⟨(R Z950 u67 67),(R u1 Z1647 1),Z2604,Z3639⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u6 Z1909 6),Z2807⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,Z1403,(R (R Z2217 u105 105) u123 123),(R u57 Z3122 57)⟩,⟨(R u65 Z821 65),Z1528,Z2409,Z3443⟩,⟨Z998,Z1731,Z2654,Z3724⟩⟩,⟨⟨⟨Z480,Z4036,Z480,Z480⟩,(R u57 Z1220 57),Z1952,Z2838⟩,⟨⟨(R u6 Z651 6),(R (R Z4113 u42 42) u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,(R Z2271 u106 106),(R (R u63 Z3233 63) u64 64)⟩,⟨Z873,(R u63 Z1552 63),(R u128 Z2464 128),Z3524⟩,⟨Z1041,Z1773,(R u124 Z2688 124),Z3776⟩⟩⟩,⟨⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u70 Z1100 70),Z1835,Z2758⟩,⟨⟨(R Z525 u67 67),Z4059,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1319 u89 89) u122 122),Z2019,(R u57 Z2919 57)⟩,⟨⟨Z709,Z4138,Z709,Z709⟩,Z1484,Z2337,Z3328⟩,⟨(R Z921 u3 3),(R Z1612 u64 64),(R Z2563 u49 49),Z3602⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3877,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1144 71),Z1869,Z2787⟩,⟨⟨Z575,(R (R Z4079 u42 42) u106 106),Z575,Z575⟩,Z1375,(R u57 Z2080 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z755,Z1509,Z2383,Z3388⟩,⟨Z958,(R u65 Z1673 65),(R Z2618 u49 49),Z3651⟩⟩,⟨⟨⟨Z424,(R (R Z4021 u42 42) u106 106),Z424,Z424⟩,Z1181,(R u6 Z1920 6),Z2813⟩,⟨⟨Z625,Z4097,Z625,Z625⟩,Z1407,(R (R Z2222 u105 105) u123 123),Z3178⟩,⟨(R u113 (R u65 Z834 65) 113),Z1535,Z2421,Z3472⟩,⟨Z1002,(R (R Z1745 u66 66) u106 106),Z2663,Z3739⟩⟩,⟨⟨⟨Z487,Z4041,Z487,Z487⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z667 70),(R (R Z4117 u42 42) u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1434,Z2283,(R u63 Z3237 63)⟩,⟨Z884,Z1562,(R u128 Z2473 128),Z3550⟩,⟨(R Z1053 u69 69),Z1780,(R u124 Z2693 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3835,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),Z1841,Z2764⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,Z1345,Z2028,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R Z2351 u42 42),Z3341⟩,⟨Z931,(R u128 Z1622 128),(R u113 Z2571 113),Z3615⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3881,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1152 71),Z1883,Z2796⟩,⟨⟨Z580,Z4083,Z580,Z580⟩,Z1380,Z2191,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z786 u72 72),Z1513,(R u63 Z2388 63),Z3415⟩,⟨Z978,(R u113 (R u65 Z1685 65) 113),(R u113 Z2624 113),Z3689⟩⟩,⟨⟨⟨Z450,Z4026,Z450,Z450⟩,Z1194,(R u70 Z1935 70),Z2818⟩,⟨⟨(R u6 Z635 6),Z4103,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,Z2232,(R Z3182 u64 64)⟩,⟨Z850,Z1539,Z2437,Z3500⟩,⟨Z1022,Z1752,(R u124 Z2678 124),Z3758⟩⟩,⟨⟨⟨Z501,Z4046,Z501,Z501⟩,Z1269,(R u7 Z1978 7),Z2865⟩,⟨⟨(R u70 Z676 70),Z4123,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2300,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z894 u66 66),Z1571,(R u121 (R u113 Z2519 113) 121),Z3568⟩,⟨(R u6 Z1067 6),(R Z1795 u67 67),(R Z2722 u49 49),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3854,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),Z1848,Z2768⟩,⟨⟨Z554,Z4069,Z554,Z554⟩,Z1353,Z2048,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z730 71),Z4149,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,Z2359,Z3375⟩,⟨Z942,(R u128 Z1629 128),Z2580,Z3619⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3885,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,Z1895,Z2802⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1387,Z2201,(R u57 Z3112 57)⟩,⟨(R u1 Z795 1),Z1518,(R u63 Z2394 63),Z3433⟩,⟨Z987,(R (R Z1715 u2 2) u42 42),Z2648,Z3718⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4032,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1207,(R u70 Z1944 70),(R u63 Z2823 63)⟩,⟨⟨(R u6 Z644 6),Z4107,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1417 124),(R u124 Z2259 124),(R u128 Z3200 128)⟩,⟨Z863,(R u63 Z1544 63),(R Z2458 u64 64),Z3512⟩,⟨Z1032,Z1763,(R u124 Z2682 124),Z3762⟩⟩,⟨⟨⟨Z507,Z4051,Z507,Z507⟩,Z1293,(R u71 Z1997 71),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z688 7),Z4127,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨Z902,(R Z1584 u127 127),(R u121 (R u113 Z2528 113) 121),Z3575⟩,⟨(R u6 Z1074 6),Z1804,(R u113 Z2738 113),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
