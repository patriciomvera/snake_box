import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1835537 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485877768) (lf 61029942616163)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 14027448519) (lf 68726792478765)) (node (node (lf 14832607389) (lf 3441021) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 14564368585) (lf 141303419347177)) (node (node (lf 125905692598437) (lf 138550679928886) (lf 125905692598437) (lf 125905692598437)) (lf 106115557105825) (lf 123710025195727) (lf 210014640652350))) (node (node (node (lf 147339658756124) (lf 3375413) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 1663051) (lf 130857387475110)) (node (node (lf 48930482233365) (lf 3375457) (lf 48930482233365) (lf 48930482233365)) (lf 93089501971846011145191444) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 12765561280206010400794) (lf 974931)) (node (node (lf 100616656707747) (lf 123158187999296) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 12986944728738600452128) (lf 3187075))) (node (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 5436448843) (lf 128108608659625)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 5704933443) (lf 7584211023)) (node (node (lf 123708011454617) (lf 1376296) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211759) (lf 68725718605853) (lf 17248887001)) (node (node (lf 31339370061863) (lf 119860995244116) (lf 31339370061863) (lf 31339370061863)) (lf 125907571876035) (lf 9445746397715736690848) (lf 3260685))) (node (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 15906480325) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 119311307415701) (lf 1080995317913796782)) (node (node (lf 29140078338083) (lf 125356405981236) (lf 29140078338083) (lf 29140078338083)) (lf 864796144299327646) (lf 123709890928797) (lf 1711436585662906428)) (node (node (lf 128104447385737) (lf 126458467762266) (lf 128104447385737) (lf 128104447385737)) (lf 1468216364308684866) (lf 107598678076773038304280644) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 128106595147973) (lf 108203214782563847118798886)) (node (node (lf 1252017190694215698) (lf 3539285) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3959857203) (lf 14966972619) (lf 68727060930637)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 14564270233) (lf 132506789224625)) (node (node (lf 1026915284316102818) (lf 1523770) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1153027620231151792) (lf 123160269275294) (lf 17249050865))) (node (node (node (lf 13691617436) (lf 3506485) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 84628054252200188107194376) (lf 3490145) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93091568025196665124454420) (lf 12396716473473078771788) (lf 139104127590605)) (node (node (lf 1318945) (lf 123155503644696) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 14967070923) (lf 679987)) (node (node (lf 100617059360931) (lf 131954281152576) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 141302345490649) (lf 3260675))) (node (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 6241787981) (lf 16175145189)) (node (node (lf 10404224882845128286226) (lf 3391851) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 1744981) (lf 7449960527)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 4362592287) (lf 68725987057741) (lf 1900760)) (node (node (lf 31338833158153) (lf 128657088397396) (lf 31338833158153) (lf 31338833158153)) (lf 117111747322053) (lf 6778806339) (lf 3211535))) (node (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 118761551593620) (lf 62129856946281)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 139103053717661) (lf 17249050845)) (node (node (lf 1044928033423917192) (lf 125359358771296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 127007486173379) (lf 107598678076771388835266596) (lf 3162395)))) (node (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 119311039013061) (lf 131407277777095)) (node (node (lf 100615985488019) (lf 3391835) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 52233044189211) (lf 9445818464107209818288)) (node (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 1153027620096835744) (lf 53332690051153) (lf 141304224686273))) (node (node (node (lf 148439304618014) (lf 3424567) (lf 148439304618014) (lf 148439304618014)) (lf 3288719403) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 119307817394325) (lf 3228003) (lf 119307817394325) (lf 119307817394325)) (lf 12617949332) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 53328528777241) (lf 131951596797976) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697964) (lf 53332555817045) (lf 8389566517)) (node (node (lf 819750800968704162) (lf 119860189937736) (lf 819750800968704162) (lf 819750800968704162)) (lf 46734412161093) (lf 141302345474265) (lf 3482023))) (node (node (node (lf 84672462880915) (lf 3506497) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 7315628109) (lf 16175145161)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 102762974726248130400632900) (lf 110620845065368920025317422)) (node (node (lf 6644129827) (lf 100067638165556) (lf 6644129827) (lf 6644129827)) (lf 4228309039) (lf 105180088500219139439820828) (lf 2072763)) (node (node (lf 89464347826477860678582308) (lf 1835104) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 954875284611965122) (lf 6913024035) (lf 3326223))) (node (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 5302214727) (lf 62129722712165)) (node (node (lf 10805813403) (lf 3342709) (lf 10805813403) (lf 10805813403)) (lf 12819341499) (lf 53332287332425) (lf 13577312605488510992432)) (node (node (lf 10773348927599370608674) (lf 116560447045686) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 11806208975238779568160) (lf 1826911) (lf 141304224653533)) (node (node (lf 32438613270563) (lf 138553498501216) (lf 32438613270563) (lf 32438613270563)) (lf 1646665) (lf 128108474179749) (lf 3490077)))) (node (node (node (node (lf 13423149193) (lf 3522861) (lf 13423149193) (lf 13423149193)) (lf 90673421238059478307651620) (lf 8560262142083443769540) (lf 130857454854342)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 52232909840411) (lf 958563)) (node (node (lf 56628540153895) (lf 109964048269376) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 53332689952801) (lf 17248821441))) (node (node (node (lf 13825851550) (lf 3391803) (lf 13825851550) (lf 13825851550)) (lf 3154468903) (lf 981897982156300482) (lf 13282160193960349040712)) (node (node (lf 972865490711134356) (lf 3457381) (lf 972865490711134356) (lf 972865490711134356)) (lf 1499191) (lf 1080987069898670284) (lf 7584211051)) (node (node (lf 10625756967207516225564) (lf 102265856147496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1564735) (lf 51133398294605) (lf 13724936101521842143284)) (node (node (lf 1384489) (lf 128656283091016) (lf 1384489) (lf 1384489)) (lf 11953868503918762827842) (lf 9445746397716005191888) (lf 3227913))) (node (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 15906480331) (lf 1925227)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 102762974726246480931749908) (lf 132507192058063)) (node (node (lf 93469629776035) (lf 116560312827956) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 139103053766869) (lf 138554170359994)) (node (node (lf 89464347826477860678565896) (lf 1966192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1026937276964864197) (lf 1876069) (lf 3277077))) (node (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 7449731143) (lf 68726792478821)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 35738222026797) (lf 1549287205720621080) (lf 132507192107241)) (node (node (lf 99517413499043) (lf 125356540198966) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421857) (lf 6510338079) (lf 7986864223)) (node (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933703852101) (lf 127558718357668) (lf 3277089))))) (node (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 1053944578930204834) (lf 138554169589866) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 99135754527527676485861384) (lf 61029808365607)) (node (node (lf 17044108140563) (lf 3424597) (lf 17044108140563) (lf 17044108140563)) (lf 1080969475564880040) (lf 14966989007) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 14564368537) (lf 132507057856721)) (node (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728433) (lf 123710025195679) (lf 210014640521278))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 58829040083011) (lf 1908841)) (node (node (lf 84628054252200188107210772) (lf 3408225) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568025198314593337380) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 12765570287405265141786) (lf 974899)) (node (node (lf 127004935774371) (lf 125357211287616) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 12986944728738332016672) (lf 3195139))) (node (node (node (lf 5570207763) (lf 3309885) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 5167996997) (lf 16175145191)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 12752183462) (lf 5704933395) (lf 7584210991)) (node (node (lf 864779649745649816) (lf 119858042454056) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738356211743) (lf 53332555767885) (lf 17181769944)) (node (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 9445746396616225063072) (lf 3293453))) (node (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 15906611405) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3506545) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 121510330671253) (lf 1080995317913600174)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (lf 864796144299262110) (lf 139103322218701) (lf 1711436585126035516)) (node (node (lf 792726454291169416) (lf 128657491050586) (lf 792726454291169416) (lf 792726454291169416)) (lf 1468229558850871362) (lf 107598678076773038304280612) (lf 3424537)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 119311039013063) (lf 108202919607636519910162470)) (node (node (lf 1252030385236402194) (lf 3178841) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3557187619) (lf 16040714443) (lf 68727060930605)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 1008925627771322520) (lf 9445818464107210014928)) (node (node (lf 1026919682362613922) (lf 119859250413626) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1153027620231151776) (lf 122610177917086) (lf 17249050849))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (lf 15906349229) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (lf 93091568025198314593222676) (lf 123709085573325) (lf 139104127590573)) (node (node (lf 35736342749209) (lf 125354526933016) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 14967070875) (lf 13651122103079349665842)) (node (node (lf 127005338427555) (lf 138551351017536) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 123710025179297) (lf 3326211))) (node (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 7315529805) (lf 132506789388457)) (node (node (lf 10404368998033204142098) (lf 3441003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 48933972369429) (lf 7449960495)) (node (node (lf 2885984291) (lf 128654135607336) (lf 2885984291) (lf 2885984291)) (lf 4228341815) (lf 68725987057693) (lf 17181769944)) (node (node (lf 57728185999397) (lf 131955623329876) (lf 57728185999397) (lf 57728185999397)) (lf 125907840344261) (lf 6778806307) (lf 3244303))) (node (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681343016) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 120960574849172) (lf 62129856946225)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260897) (lf 8265136760400524181660) (lf 17249050813)) (node (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 113263121064130) (lf 107598678076773038304034852) (lf 3195163)))) (node (node (node (node (lf 145140366901257) (lf 3260715) (lf 145140366901257) (lf 145140366901257)) (lf 4094009381) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 86871620378770) (lf 3440987) (lf 86871620378770) (lf 86871620378770)) (lf 3691405331) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 51133398278171) (lf 9445818464106941382832)) (node (node (lf 56627600613411) (lf 128655343566906) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 53332690051105) (lf 141304224555201))) (node (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 119307280490633) (lf 3375461) (lf 119307280490633) (lf 119307280490633)) (lf 12148048020) (lf 132506252353737) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 138548666662936) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697948) (lf 53332555817037) (lf 7852564565)) (node (node (lf 1035923583082487970) (lf 123158724870216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 55530505183301) (lf 123709890961569) (lf 3514795))) (node (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14027432139) (lf 16175145129)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 102762089264516544363790356) (lf 132507192090855)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 4228309023) (lf 123709890978005) (lf 1925339)) (node (node (lf 89464347790445215167578120) (lf 1867876) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1026932878649893058) (lf 7181459523) (lf 3178773))) (node (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 6375989323) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 53332287332377) (lf 13577312605488510795824)) (node (node (lf 95119098552483) (lf 1490998) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238511067168) (lf 6510338139) (lf 141304224653501)) (node (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 130307497435301) (lf 3522847)))) (node (node (node (node (lf 368669) (lf 3178801) (lf 368669) (lf 368669)) (lf 11879686315) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 12765570287955625001034) (lf 958547)) (node (node (lf 56628540137507) (lf 116561118134336) (lf 56628540137507) (lf 56628540137507)) (lf 5570617411) (lf 53332555735073) (lf 141303419248833))) (node (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 1053955576194228418) (lf 132506789404901)) (node (node (lf 972861642219094152) (lf 3506533) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104730989123407855654) (lf 1080987069898670280) (lf 7584211047)) (node (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244535) (lf 68725718605909) (lf 974951)) (node (node (lf 26940786663461) (lf 131954818023496) (lf 26940786663461) (lf 26940786663461)) (lf 11953940561512800755778) (lf 8302034753247350751392) (lf 3178765))) (node (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 26941189365801) (lf 14027432133) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 102762974726248130400518164) (lf 132507192058031)) (node (node (lf 1351717) (lf 1474612) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 121510733455517) (lf 2072701)) (node (node (lf 97318121824421) (lf 2064508) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 59930162520133) (lf 3211543))) (node (node (node (lf 810733705035423890) (lf 3211601) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607913) (lf 7449862223) (lf 59930565189709)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (lf 35738222026781) (lf 1549291054346862616) (lf 141303419363565)) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 6376087631) (lf 7986733119)) (node (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57729796874309) (lf 129757741613220) (lf 3178789))))) (node (node (node (node (node (lf 141841429446674) (lf 3375401) (lf 141841429446674) (lf 141841429446674)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614661) (lf 56631493189671)) (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (lf 1080969475564863656) (lf 16040730831) (lf 62129722662989)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 15101272265) (lf 132507057856689)) (node (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728417) (lf 123160269373646) (lf 210014103650366))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 58829979623499) (lf 62129454243941)) (node (node (lf 84628054252196339615170568) (lf 3440993) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93091568025198314593337364) (lf 12396644407632502292552) (lf 139104396091597)) (node (node (lf 14966579351) (lf 1245208) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 14967087323) (lf 811091)) (node (node (lf 127005338443943) (lf 126456722931776) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 12986944727638820388896) (lf 3219847))) (node (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 7315497035) (lf 15638257865)) (node (node (lf 50031738740763) (lf 3309929) (lf 50031738740763) (lf 50031738740763)) (lf 12752183446) (lf 6107586627) (lf 7449960551)) (node (node (lf 1008894837821505688) (lf 123156577386536) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362592311) (lf 68725987057749) (lf 2097384)) (node (node (lf 31339370061861) (lf 125358553464916) (lf 31339370061861) (lf 31339370061861)) (lf 125907840311491) (lf 6913040483) (lf 3326221))) (node (node (node (lf 10182836931263069331474) (lf 3375433) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62125695672361) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 33539064487979) (lf 120960776315076) (lf 1080995317645164718)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 864796144030826654) (lf 139103322218653) (lf 14020088509751603462204)) (node (node (lf 1044931881915957412) (lf 131956025983066) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127007083520195) (lf 107598382910851810972958756) (lf 3490073)))) (node (node (node (node (lf 13020446866) (lf 3506473) (lf 13020446866) (lf 13020446866)) (lf 7315234859) (lf 128107132035271) (lf 108203214755541699262988326)) (node (node (lf 100615582834835) (lf 3277145) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 14966972615) (lf 68726792429645)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 1794139) (lf 9445818464107210014896)) (node (node (lf 1026919682631049378) (lf 123157785346106) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602264933595480224) (lf 1843297) (lf 17249050817))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 119307280507029) (lf 3539297) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 132505178595533) (lf 9298240007368016167116)) (node (node (lf 53328528793625) (lf 126454038577176) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 999920078253801626) (lf 8389566565)) (node (node (lf 127005875298467) (lf 116561655005256) (lf 127005875298467) (lf 127005875298467)) (lf 55530505150531) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 6241755205) (lf 15638241481)) (node (node (lf 87421711769747) (lf 3457387) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813353) (lf 51132995624981) (lf 7449927759)) (node (node (lf 6644080675) (lf 131952670539816) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 68725718556749) (lf 2072811)) (node (node (lf 57727112224777) (lf 138552693194836) (lf 57727112224777) (lf 57727112224777)) (lf 125908377215173) (lf 7181492323) (lf 3260687))) (node (node (node (lf 99516339626131) (lf 3490121) (lf 99516339626131) (lf 99516339626131)) (lf 11216124826914795126824) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 62129856913489)) (node (node (lf 10773132750418941878306) (lf 105565330604086) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356228129) (lf 9298167940976811278492) (lf 16980484285)) (node (node (lf 1044931881915941000) (lf 128657893703776) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 126457260597442) (lf 130307766132933) (lf 3244315)))) (node (node (node (node (lf 11275534473) (lf 3309867) (lf 11275534473) (lf 11275534473)) (lf 7315234853) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 100066162573463) (lf 3490139) (lf 100066162573463) (lf 100066162573463)) (lf 3959840803) (lf 1712209) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95507501207548606221221916) (lf 51133398212635) (lf 9445818463007429755056)) (node (node (lf 30239724216359) (lf 131953878499386) (lf 30239724216359) (lf 30239724216359)) (lf 5033730115) (lf 53332690018385) (lf 17248952545))) (node (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 720660063086346376) (lf 3391845) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 1008921229322191048) (lf 1957999)) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401632412) (lf 68725987057755) (lf 7852564533)) (node (node (lf 1035927981128999074) (lf 125357748158536) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 55531042054213) (lf 141302345441489) (lf 3547567))) (node (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 13758980293) (lf 15638012073)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 102762974726248130400632852) (lf 132507192090831)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (lf 96111964126363120197550110) (lf 123709890977997) (lf 1925307)) (node (node (lf 89464347826474012186542088) (lf 1884262) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026937276696404162) (lf 7181459491) (lf 3195157))) (node (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 7449731147) (lf 62129722712141)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 48933972287513) (lf 13577312605488242360368)) (node (node (lf 99517145063587) (lf 119858981978166) (lf 99517145063587) (lf 99517145063587)) (lf 11806208974138999439392) (lf 53332690034719) (lf 141304224522429)) (node (node (lf 58827831894059) (lf 128658162139236) (lf 58827831894059) (lf 58827831894059)) (lf 48933166964805) (lf 129757943210180) (lf 3178785)))) (node (node (node (node (lf 630813) (lf 3211569) (lf 630813) (lf 630813)) (lf 11611234469) (lf 8560262138234951729288) (lf 127558852591782)) (node (node (lf 48930482233367) (lf 3318163) (lf 48930482233367) (lf 48930482233367)) (lf 33538661834773) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 12765570287955625000986) (lf 958515)) (node (node (lf 56628540203047) (lf 1572928) (lf 56628540203047) (lf 56628540203047)) (lf 6644392003) (lf 12986944728738600517712) (lf 1157563658807279808))) (node (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 1053962173398221003) (lf 15638257893)) (node (node (lf 972865490711134344) (lf 3359079) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730989123407855638) (lf 1080987069898653896) (lf 62129856897103)) (node (node (lf 123708011454623) (lf 109962437656616) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 51133398294557) (lf 974903)) (node (node (lf 31338833174565) (lf 138551887888456) (lf 31338833174565) (lf 31338833174565)) (lf 11953940565911115702338) (lf 9445746397716005191840) (lf 3195149))) (node (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 15906513101) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 121510599237829) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 123709890928845) (lf 1711436585663037532)) (node (node (lf 128104447402149) (lf 123159932829786) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 59930162520101) (lf 3277079))) (node (node (node (lf 954848893111279762) (lf 3342673) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912544936) (lf 100949364644900102929465414) (lf 59930565189677)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 15101272277) (lf 132507192074417)) (node (node (lf 125906229436579) (lf 128655075131446) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744817) (lf 6376087583) (lf 7449862207)) (node (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485877828) (lf 1062977070777794724) (lf 3227941))))) (node (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 119310502125765) (lf 108203214782563847118798918)) (node (node (lf 30238650343447) (lf 3490133) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 13893198023) (lf 62129722662957)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 15101272217) (lf 141303419314385)) (node (node (lf 810742502202319010) (lf 116560715481146) (lf 810742502202319010) (lf 810742502202319010)) (lf 869299194305052832) (lf 123160269373598) (lf 1720439936224313406))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 58829979639883) (lf 57731273498697)) (node (node (lf 84628054252200188107210760) (lf 3473761) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93091568007182266614972436) (lf 12396716465226540220488) (lf 139104396091565)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 14832853195) (lf 811059)) (node (node (lf 127005875314855) (lf 128655746220096) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 123710025179345) (lf 3227907))) (node (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (lf 12819243183) (lf 5436448837) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3359083) (lf 50031738707987) (lf 50031738707987)) (lf 12282282134) (lf 6107586579) (lf 61030076833839)) (node (node (lf 1008911880453079196) (lf 125355600674856) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592303) (lf 53332555767837) (lf 2097368)) (node (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (lf 125908377182403) (lf 7181475939) (lf 3162383))) (node (node (node (lf 10182981046451145187346) (lf 3408201) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446957) (lf 1695823) (lf 61030076801067)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 34638576115755) (lf 120960776315028) (lf 1974385)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 860289795624386718) (lf 139103053717709) (lf 17249050861)) (node (node (lf 8560081976655523119240) (lf 138553095848026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 107598678058756990325784612) (lf 3522841)))) (node (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 119310502125705) (lf 108203214782563847118569510)) (node (node (lf 100615985504407) (lf 3359067) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 16040714439) (lf 68726792429613)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 52233044189259) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 1153027620231053472) (lf 53332690051161) (lf 141304224686305))) (node (node (node (lf 647215) (lf 3408183) (lf 647215) (lf 647215)) (lf 1433647) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 119307817394327) (lf 3195235) (lf 119307817394327) (lf 119307817394327)) (lf 12617949348) (lf 132506252353743) (lf 9298240007368016167084)) (node (node (lf 53330676293663) (lf 128653061865496) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 1810525) (lf 8389566549)) (node (node (lf 127005875364007) (lf 1638472) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021443) (lf 141302345490593) (lf 3449251))) (node (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 7315497029) (lf 15638241449)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 46734814781461) (lf 7449927727)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 68725718556701) (lf 2072795)) (node (node (lf 57728186064937) (lf 1785946) (lf 57728186064937) (lf 57728186064937)) (lf 125908377247941) (lf 6913024067) (lf 3293455))) (node (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (lf 11216124835161333678124) (lf 7449747535) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584825526706189451290) (lf 1777753) (lf 13577312605488510992464)) (node (node (lf 10773348923201055662114) (lf 109963377180726) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 16980353213)) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (lf 126457663258823) (lf 130307766132901) (lf 3277083)))) (node (node (node (node (lf 13423018121) (lf 3457325) (lf 13423018121) (lf 13423018121)) (lf 7315365933) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 100066162565266) (lf 3277149) (lf 100066162565266) (lf 100066162565266)) (lf 3959840787) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899516968988) (lf 52232909905995) (lf 974965)) (node (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 53332690018337) (lf 17248952513))) (node (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 129206509461699) (lf 62129453998121)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 1080978823360118984) (lf 62129856929895)) (node (node (lf 10625612834976808796184) (lf 100066832859176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298010295745849426076) (lf 53332555816989) (lf 7852433461)) (node (node (lf 1035927981531652258) (lf 126457259802696) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 55531042086981) (lf 123709622460577) (lf 3383707))) (node (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 14832738507) (lf 8855486620552901755048)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 102762974708232082422267924) (lf 132507192090799)) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 121510733455565) (lf 1794235)) (node (node (lf 89464347826477860678582280) (lf 1917034) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1026937276964839618) (lf 106993846205060452603936802) (lf 3227925))) (node (node (node (lf 117110136316053) (lf 3457359) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 6375989319) (lf 62129722712109)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 35738222026805) (lf 53332287234073) (lf 13577312604388730732592)) (node (node (lf 125905424130211) (lf 123157516910646) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421873) (lf 6510338127) (lf 1153060608667254972)) (node (node (lf 58827831861283) (lf 131956697071716) (lf 58827831861283) (lf 58827831861283)) (lf 48933703852103) (lf 129757943210148) (lf 3211553)))) (node (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (lf 12684992683) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3342687) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 12765570287955624935450) (lf 974947)) (node (node (lf 10847144912193109418018) (lf 119859653066816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 13356277955) (lf 12986944728738600517664) (lf 3162371))) (node (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1679437) (lf 128108608659657)) (node (node (lf 972865490711117960) (lf 3408231) (lf 972865490711117960) (lf 972865490711117960)) (lf 93696104703966975552176150) (lf 6107603027) (lf 62129856897071)) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (lf 4362592315) (lf 68725718605901) (lf 7986798647)) (node (node (lf 22542605918217) (lf 1736788) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 9445746397716005126304) (lf 3244301))) (node (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 14832738501) (lf 59930565173323)) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 121510599237781) (lf 1080995317913796814)) (node (node (lf 55528088969251) (lf 123157382692916) (lf 55528088969251) (lf 55528088969251)) (lf 864796144299327662) (lf 139103322218709) (lf 1711436585663037500)) (node (node (lf 128104984289445) (lf 125358956118106) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 59930162274341) (lf 3375385))) (node (node (node (lf 954862087519248530) (lf 3375445) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 14027448523) (lf 68726792478797)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 123709622493337) (lf 141303419363505)) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744801) (lf 12913153249393756454942) (lf 210014640652382)) (node (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527523827993837576) (lf 1892455) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p1835537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8639e897286bf0d84019835e974b2404452854b0ec203942cf4b499692285a5d1c3eb0902123c38745658ad2159c01445638ac615940144ba186f60b0a5cfc12706c52e7625186b70c5619cc3774b9b85660abc07e807c97330d6c04782c4972f264c17e89a695eb171457a4b9585a20a3c19d82ba9727194c3a24af3897e13c457948e791ce1caa517c5cd145d2e4627884bf16312e3e144828712d51ebe1da87af0bc228a44754b8b82d22e2c59a4b8d8b8a171c4fd47c791ee1f1a5c5ca6505452e261d0843a970f181c42285e0970b0a241514b838cf21d725c0c72f0d060ed45bfc75d16fb2aac268488391ea220a45bc8f5116d1f8e47a87e296e72dcc4884b7b8f2e2a725bcc7970e8d2dde324874895531a0c5548b4b0eb921a647a886896eb01c4158483590aa20d25b9c8c30c0d2dc60b482a696df2d844274b6d96421dfa5b5c6b50f012da619c82c296cf18f430d4b6586161cc43b04b6392221bd45b0c8e111bd2d7e0c186410bf12d7619f878096b719c45acc5c70bc51f2e3e5803096af18ec2fa4b558d6a1c42454c8ab11512d4e339875c8c230f1c2fa861107492d4617a8760969f0c0c3b04b4d8d761dfa5a5ca4b11f52d26377890992122d1e48588d8968b01dc05f4b4395921d825a0cac90efd2cfe2cf8b3d8ec22cee47e88a296731adc2e68606966f014c59b47b38f6622a259bc3a709d12cd639a816914892cce35a877e966306ec3784b2f89e62cb609a859e965701841534b2983321822593c4f109461672592c2bb1647243c418c8f510612c8648788c191ea230258fc73302d20a8c5328a468f672c3c3d988e2963b09a40eb4b1b84d21bc258cc3b509a12c5e35c877e9577171c33886b91576178a55ec1ad0c4129f609a8abc90a70cfc53e47b58f6a214a58ac6c50c0d2c4e09a801105ba02a2506ca0d116d2c4625186ee961f128c37b4b0d8d8a1822585c3b30bc12c2629783a709d52c1e33c875e960b171c33d83b70bc12c0e321882d8f121d123efc82d12161f7a3d1c8f90f4528865108030960301741524aff85ee0dc257ec18f0c111eee3dd802095f7018426a4af9876a17823d0ca710bc11e7e3d0879e95ef01841524af5876a2bce2f088b909a1235601886d10f9e227446a4af183e607dc28e851b0186031c214842514352bbe38f871702d22ba4576ca650bc52bae19f878495d31c8c38b806102d20b6c153486f91ee21ba199c3a108aa0f5a198c33300460cc23dbc76111f61edc4848a1695cf069c0f54a79865629e2572c45d08b617d2571c45f07a12b864d7850513a12b7e22f83d695b72b6c56f893d0c6626d256fc6370c62251a56dcadb13ed2b7616d801101512b6e4dd863512992b6656b89b70c6a252256bc6270c5224f256ac32705612b4e1f3861890d723844354ad18cde17d2567c22700512b360c782c695971d74564ca6111f52b1e39e83450f0528c651881d4958b089c1594ac384d20762422ca4b11650d5601883550f9a234c4224ac1831e183a54cc46d15311f4618c82ae8f5b00c43d687d0957f0c0c1764abd8946168a55dcab50efd219e43384029103220447f88a295731cec366877e956f1a84014480991ea202255aca6111652ace5568760956329c45234aaf879a17d254bc6a5152d2ab65068824955728344414aa98d7618362e286068bd7171430645e58bca1c642f54aa786ae0b12552c1a70c352a8e3bf8aa194c2228254fc25100712a7632187429537208c4254a9988de1dfa411c8ff1045219e43388b591fe22d254bc6a700511f9645587e4952b19443a14a93905a242c42447e991ee1fa2548c6550e91136e3c1847b0f01134e269871b09b52a3e01880cb0f921fae47c87ea951b0c9c1c54a8b879e00a2405c2fd0ec11ec63d8880a95131cac410890b11c92a1e3558028950b191c3a24a8382aa07fa47ec8ff11f92a063cc874294ff29844104805900a242253ec5730f0529ee17b82ea90571ed44154a79865200a253bc4d7110f1ecc4434a758f1a1d1a539c78b0e8d29c626b88b9917223844424a6f854e29b644388ab105129ae4338a6991fe2202533ca6110c92996514882694c7060c0f24a619216242252fc5350ec129761ef860694b713f43a1480191e62002155c78d0e890a86150871d0555296617588378f6e20da52bc63d0e8521b63d9886c94ab14043a14a538f2e1d12430c8f310c129463ca8742949f1fbc409c8d31025293614483030545292e48588bc9493117c0144a478e660ed42f34a458b8a178a521c5070e8d290619180288f5f12fc395409b850e242448787b70f5e20844248831054a0dc404d82bc83f308c40fc4a3f872a110c21583bb147b21bc47b8856947717e42fb84610d4600a251cc5f90bee11841e84a33891e28ca51bc5c70ce219aa51ac5c70cf219a2463c90b118d28ce12a803894271cc45094a31917a20164858804945f0aec3048a2d9066230e47088c2833b066c0ce8a1194220012515c05309a928a63d888b8944f066415d4a258bf617d43278186944711640144a218f92287e01087a58f4a1ef250ec6b70c111e7e3cf800494370014010879f11ee1eea50cc90b1059285e39e834b0f0128563418a1386161d7a21ac4350749284601887a311f21f22507c7c9006128363d789009417069c30e4a0982ea0aca503c07709d1) (ReplayFast.packedGroup 6 0x244448988a916c22304434828909921d344eb8c5d098e131462d87450d8a176431186490c9a2c344ec89af0326128c002859d0dea217429981c317c531766288c5b93aa316631e874498af0a941768bf106e2036c01f810318ab032c03387d70fd9314e1a582bc98a31734362888f189f24343bf4c4d891e0faa625c63d0c31311e3bf86b50e9a275c58b86c513b2311c4ea4c49878e0e92623c69f0c7617d43858619079a0f3c24084b48cf719ec4e94ae984be1bd233dc2df0cf62ba2622c34f069a288233dcc1d13b625044ad8a7f0e9a275c621890f116e202441285c702d230f43a38745124a140431182db0cf626ba621c77f162e1b1455dc9d91882275233dc0111576178c5c281d503b219ec33e830104661e941374c418c861d1261fc0c7143530f6281874698670964094838e984f19143a14ae995d20ce461348af84d222ba613cc27131130c6144888e984f26fc60e89d3139e256c4e88783097e14c44868c3b18652ba65748988983f309c0644ae9983e274c4e789bf12b62ba427789d10e7613c44ea87430c8a26ba574c7210e3e25044e8873b02d214c44ea8c31110a2224514882b15d224943a387450a12188c52389ae986313441da8c30983f256c4df89d3139e250460f8c3b89de1d1a61cc587111e243260fcc1d183d30de09b87ab0ff121d609b842d10ea1fe261ac00510c5307e0b484bf13b6274453f8531133a30cc451890d0f060d3c1a68c2b05b6307a619c28914d2223c26885c5076a2754618c9af0c8a1d12617c5c5111d30962e48c24985b1fd409b4c2b897e14c42ce859f15321f043fc813701b6038c28e84d51853220c4494c1f8f0630a445288a3104a21dc60f8b8498531e0c1a6834f051216742cf8a990252283c1c5887105ea29e45c2843f104221543f8851b0b92171c2164a7f867e23ac53f8782984f1fac5074c258b962842611ca0f0faa0192610c8710859307e171851c91d70bdc4754c1d93a2306e2b989ce98330a3c15d4bfd974e2ff260bc4a10936288260ac079064a0ac2609c97d0cf225e2608c24f04a60562607c1ab0c41303624684890749302e09a85a0961b173439d8b0c98132ff45d385870e7625ea603c33f069625b25d3c7830b0e2e9a602c58712fe2c5c4be4c038d6e19a2600cb8d17ff19e42f04bfd93062b1c4b54bfb8b8e17825f0cbe1140219e44fb45878e7a0d2c3c145858b0e00d42c24bf9824a024a5fbcbf7126e0b4c48b4bf785ba0b4448d4be18ce61a0c4fa4b8b92f223dc4a84a93939e14d44e848ab91562a4c3ae4af589d203fc2724a938ebe0c0c4af853512b923ce00388f292172cd43ae868312c123fe181868311ee2ab43af48f9804a0352458c155116123de0b4820891eb18944a448f380e223c615982b1044e0622455c8ab0eb923be28088ed8c8a1d22475c28911d30b5c0b482a291cf0cec168836e91cb1404470c64d0e9122be39f88ae91a704d416e8374916308740c348af851e0cec168819905762a4c1b748ab931a14d44c5489d82ce291244ac73317c122463148b8a908f1ccc57a4021908e0082002c847000900c644e80308f83234c3e047ab91a61eaa3d4c8d30f5121d646988748f9b23cc3e647a791e61e9a3fec8f30ff91f5e47987d68f7323cc3dc45d791f2175a438c8f910e1204647c88108fab23e43ea480f91ee203a3f9c8f50fe5223e47f88e690ef23fc448483991fe20e23f8c90b0fe12156485888e8433215410c411590aa045241fc855107d1f9e42a87e681df22ac07748199156225223ec8e108f91f1647087c48e7323c439c472b91de1caa40bc8ed0e551fce474872a8fe3239439547cf91d61caa2ebc8af0bad1f3645885d688fb21dc23e4219903208623e2c817043104563f9811481df1fc407740318f9e00c23e0c7cd006100863e280208f7f1efc01047ab8f820082002c7ab00091ea63d480048f4f1e9c0024bf588c600a2554c62515512f862e387ae81370b3c04d4b1f8c6a2c7a5c5c73517152e1e2e28b8695eb189c57a4a158e5a28525edc73117b52f7639e8bdc97671cc45f04b078e5a2c1a5a7c62517652cd63988b4e960b18a459a4a4d8e662c12104c731149907e610481f8971311545c44bf38c9e1d225f8c13505b20dc25f7c9090f012fb609f839097d71c34242871497d30fcc37748cd91c223325f3c18f07b618725efc2a3104b23d441248c991fe23223e4c0f107151ef65f086c900621f2447c87bd17be1a0433f802097cb0f2c2fe40a380aa028a34bc6950d2e00a23e3c7c700612f8e200840307260ef25f0c54b06261d825efc75f0eba0c4c188854900412f761a985790f052f6e02e831305492f6607582a48f87008444e87c281a303440064bd78ce61d7a5eac53513812f4e2db871497a31c3422e871291bf237c47088a6976f2edc37747a38f4600125e7c26b0f4b00843d2881c90b723cc42d485991f221625e6c67113912f2e48486f0979314d43ae4bc78e7e066c2e88608978b11643584bc38d8a1dfa5e0c67313912efe0c187d0977b045c0788144968f193c3a248bd968e22f25ddc38f071203e40a24bb98de22ede3af8bb591fa236a55bc3cb0be91abe3518ab68d5b1ab401386ae90bf23dc42f4bb38b8a1cec5d8c6bb0c112ebe0d382c2975b18cc58d4bab851e0d2c1764ba9942e1e045d3c33f12d9)) (q (ReplayFast.packedGroup 6 0x1260b282a8808b30ec0224043860620945c2815d11ee0a241528cb7069a0d3c59a8bb30ebe152467987ab0f7e1eec3ec880f0f8e019c00180430fe60124177883f122a1dfc55c87bd0f99011628680450d02022e1818289104a0a9402a8bdb170a057447b8cb710120d341a7808b120623ec48288cd106e298445481bf0efe027c67987bb05de203c67e87c6813f1dfc19f834d06960d3c14483030a92333c2cf859d0062283c04f8c17093a200c40f88c50c7232920dfc34d069e0a2418185770efa1f2c50787a7143e3294211867f0ba619a2045c30305122094152805517b623dc65b8b85069a0d2c1a78b350ebe152467987bb0f8633dc3e388cf0aee022c177883f122a1dfc3de86c10d21022e4128bdb0a921eec3e38577101e1eac3ee815d11821f8c02481fb0fe61ef4339866307361dfc045891108fa166c05381bf039a182c55d4681937e18063a385d78a062492051c577199e2a642a48c370b45012633081fa808b143441d8901121e33ec413882110521ec43f285d7166a1524181875f17661434022877f0a1a012455c86c1157501261a6834f0f82283c3f78048808b0d341a5834f051215dc2c987c1141e1fbc3ee8a1f041a0bbc06580450145175e2868cfb104e1ec44108901166a1524181875f1766243c41d833f069a0d3c678868119d21dfc024cb350a920c0c3af8bb3069a0d3c1448a1f0f7a0594106868f04220bbc06580490002000c3f885d70c02180c0e84681869a0d3c2bb8a0f143e1a0467fc75313ad33ee4808cfa8bfb0f342fe4cfd8d9207ea333c7c1141e1f646528067008600fc3f9866705dd18e6362826f0c72067c0eb4cfb921e20ec59a854917660d341a7828906062e1465b8cf302ba287c3e182ef141e20542bb81fb0f7a1dfa67cc3cd09c933de5c28cb702ba286a67ac3c709c933ce1448cb7054a1eac01f87ef019533a648788a50fee33a45074cf1921e22943f787e90f821fd42bb8ce9953204dc2d14c33838630cc67489d099df0a2448088fb104a1fcc41b82ed05d6054433381fb00360594065805b055133b6144830319d6136c487890d104a23f441c8ca9196e2cd4176854d19ca1fa43dd4ceb85120c0c3e087c70fde33ac59a875f0a9a153c3dd8a59996e083452c882099d70a2448088fb104a20dc67282ec99d330ec2a28b3511f629843c185770af21e041818289106e0bac11e82ed12022094441850d19c21f0450787ef0196018c15484d50296334a673c063055133961448ca9054a016c0654ce3855213540ae8cd299c3130c02d84d49867070c61989d098cb230c3e74c3392820cfc4ce8c3b19be0b6c2a28b35124a2414454890316c2240444188b7186605a466887470a1226ba619c3390e8e1d14284862313a631944d786490efa276425186f51866169266fc545166a241445488fb14c224044128883069a0d3c1448303170a32a465b82a502ba016c61d83ab199f15dc66743ab8f8e0eac5074cdd8b8e259266dc9670d76258a1d5c7bb07561e8a66cc5cb0b921e8a66bc6c513d9227e3d6889f0afd33564f786b913d9334e26084c30f450116022808a83fb055c0fe4cad85ee32b2668c3b50c6a13443928a46875713041d584d0999f2a642ce4ccd8c662762665c3b50bc933266338782998f276435c89d6998b1aec4d24a4f8196293c0fd4cc39346321432486bb135133064fb86b913e932fe2e389d6997b19343a14cbb831e2c3265ccc670f0132de17f8165170932d63f687ef102607ec65887a6996719243a24cb18982174c3f94caf96c22212656c06117e22a6c1524cab85ee04bc1b84ca985120c0403182a4994f0a9406e82ec994b1fac40881fb05de00fc0654ca38022100a650c63b0bed128634284a10ddd31ee0b485c5160a1b3c63d4c9f826e168264ec1690bc9070e0e18c9b8e9e276a62bc9150f6a243441c890f104a0a2419f82f718ad2a3e11e8a8e98ab00fc62a4c9999220bb264bc5cf0ba2284264ac6d30c31324e35c8a16992320fc48a4c8f8e8a1dfc646c63d0c9227ac35d89ee8a87151c2a18a1e899f0a9c39284cf0bcd322e1cb83ba94df14c425f828905b6018463f887f11122154415851d05c60a9212dc06114de31fa10cc39d121a21dc48a8af10baa1094213865f0f461e7c3dd8a0f05fe059412d821899131304261879e990f150c6394c85934618f44d24c8389e22662640c4a309ee167263fc4f315f531f626387a698f7179c507844f143d31e625186b90ddd0fd61fa83f30b3931de2e984c5111d31d609b85a498e712742ce4c718bf217d4114818695cb2b9425a4c6f84d20dba469c26911a531b60cc8b0c98d703145084c699402128c4dc4c438fe6146c28e8c510b9e110423480c30f5310b443787ba8cf718f43248533094627f20e1c67b03861ea44ed47c5915216723d4cc1d137e25044e7895b13a212fc144853118ca1d344eb874309de310c487890d1222244c44187f310ee22a426a84d10ba61754578851b0a3a167c031806100b60e9c3d4879f084a197c06285f90ff21eec0ad813705fe098c3e24c67867e2672632c6490c7a19344ec89d518c726bc630c6bb15462c9a62fc3a702b617e262ec1b10016054c51c41c38cf6070c4ed4c5b8f6a24520e1c95b13a230ec0e14c4784d20b5c1b745338c7a19344db41c3983a25044e78c47121e) (ReplayFast.packedGroup 6 0x13e2641c52f0a92139c0298049143d19ee33d89d291230c0c59a8bb3112131ce1818b3517661d7c2a4868f0f75309628680450f2e132410c830305120b6c31c8c25121e243441288fd1072082465b8b3502161d7c0ae8549069e0d3467987bb05de203c0fd867313b1309610c80450f2e14343bf89d90d761b0458b82db11fe1e0c14486390f9a2bc4537882510792bc627784f70e9214cc4da483d85b608240ae8cb706060a24152834d069e18e45ea8c1718ea32942a487c5107929be1a6834f05120b6c31c830312022cd4448c75f0f8e152434587ba8f9b140447788e10f9a23fc35d89f28f9b0c0c14489fd13ee2ae44488bd50d1a1a3c50f425d85b2309210cc941008a1f344ed82890f1a1e2412e8af104320cfc17b82d704d20dbc426884b1092209441c8a61054a2e1465b82ed0f061e0426d80dd02ba043c2b986c30d72329450742198512266c4cf8573097e14c4537890f121a1fcc43b8ce90a36147406380c5043233f2537c5310ae60a243c1877f162e0d3c1a68a6f0d821aec507891f134a21c44768c8318e52bc614489cb13ca26a46828573097e14c419f82f7121a20e443b82eb15e2293e3a68a0084bb1434527890f121a245441c87b504ba327e684899c91db14244764543941e1f042a187f9193d09764128289139626a419f82f705ae32ac1b782a5170a0bb41758cb704ba00fc0ae8cb519c9293e286828913b233242bc899d067e0bdc16b82690f020dbc36186b9109a212c4128839196e0a945c282ed05d600fc06e815d149d1f3664d87cd13b531de42a88a098eb0b6c5808cb7143d1f3626480450f1a1e2463a87cd121e243448a88250f6a31dc6838d09867e311e17b8c4698ef20e414489e513520cfc17b82d706e20dbc1528b8505da0bac65b813304ba00fc0ae80670fa6203c3cf8c7703f51f36684833f0f9934260228d078f1a2672682c9e510a626a2681c33f0f0531d6022878d18ea24543da8cf7133934060968a2098eb0b6c3c4878d1a020a243c1878109b615cc2bc899f13ca0bdc67b8c750d8621343e088250fde2c041528055019534063c4878d067e267c4d48573162e33f63a689a680930a2417f804899f71a4c2fa4ce98a6e33a25b8c05316e133de19f8bf185ee2fc262bc2d718ad33c624f86750ddd33a6061851c993f305c64f4cdf8b4611242cf4cad83520b0a653c0f3009a01ea647c783067e0d341a7828906022f6446282a498eb0a2417b8bf105da20e44254bd985122f62639c4bf1856229445188830fe621dc268851b072e110c2164bd986022f62629c137182e168a621c451143d30ce5078c2d902207ea580c28906022c02612c28919592f6e60b8c74841b0c143af820d05d52ba63618ae897ab0d3c1a68a0e808b01144ad4abb953211e42004a8f8d1e227252cc28f18a521d619f81c28feb1e0c1a6834f0ec21d742ce8ccf060a112c51042e9920223ec42a851d0a36031c1748475184a1fca300c4530969070e17e808b826a0dc2022c941011601140e182db0c021fd44ee8929187a30744e187830a7621d23fac80314b2307434087f490eb2b2459a460181160b6c022828903860d3c1a6860113ba24a461e8c1d138614ec25f8b35120223ec3f9885514c2146c28e877f08ea031c5078cd9191e27a2300c08b05b60b5c02281c30c0221d252ccc3d124d21d63408b35120223ec482885514c222a44e785730efe26fc2b98883069e0a2425f87f30a36147423a8665073a030c61d84d10b3e167422388748d0315145ea408b811625020a6c4bf00b61fcc28d814d0d01022e04589d08f9b30743c1408b808a070c0458803139d022e045882b120e2cd4050c535139d022e3e6833f069a0d3c1448303170a32dc152815d011614d42b98b35120223ec482885514c222a452c863900aa225c05085a11532305c5078abb0f4613146214a59966a241445488fb14c230ec462cccf0b3e1f1c0718c2c811733ec61e89270e8e13bc04548978ae6333c2ce8a0f143e1e8c22084c50a351f3614483030f9a200c4e08545166a23ec41b8a6105d61e043c184db047a15e467548038a6a15cc3facb350fbb2b243c147cd99be270429a8573166a240447d882514c223dc3bf89c50e8a18f432489c70d76272a3dec1370d971f1c3fa468188ea0e74508467f8332183a24ec10d19e5011602289d081d70a241818b350ebe114424e842301c203ac17682a5104a20ea211c5510f56225a022cc33038601144a089bf084626fc28682890606199c085890111f6209441b8a61054a0bb43c1803f0af2032c3f687d70c16019a085c66705120c0c59a875f0a5e152424e859b0f06243c48689130fc6209441c88a9170a0a9417682eb02ba014c01f84e709de287c3df87c319e621ec3eb8815005600b4085810300ce07ec339867e8b37166c333c2890606199a33fc5a3014e004425346679766240447d8825106e329a31ccbb3155a2f6a305c5770af20a24181859b120223ec412883714c20a9417682eb0f020154547459b8aee15e41448303166a1d7c2a4849d143e1f0c50788cf0b361e04487890d104a20e467982ec8b370a2418186cb047a1b0c17586911076209447b449d85122962022c045128111f62a48c72808b30cc0e18045137e108e16d8600873728343af41cd943e028c507409f8f82199c3ec800100cd))) (q (q (ReplayFast.packedGroup 6 0x27e1448b3511f620dc181834f00c615dc5ea87eb0ae6016c06582ef069a1f043fc8901120a22a448188cd067e06fc5ed815109961fca02ac2a9039607140ae816919a61354277859509e21bd424e404985120c0c2b98209054a32dc654815d00b606fa021caad0549007e14482db0c7215cc181801f166a240448188fb104a233441b8209054a32dc33d401f85120b6c31c877d0aee15242a28591107a272a009c30300aa010c04f80130a6a23ec530877f0512240448288a910aa20dc19f834d069e012461584bf09de13c467482e90fe6146c0e6860b073a199400f8c2117a901263bf8825067e0d341a789cb162e1b0427c40138086241445488fb14c21dfc41b8901104a202419f834d06960d3c18182890146006c00f8165009204dc46289bf00b613c40a68bd50f5a1f2c3de87eb10fa1ee440085a10196004c25382ef0d76099437681f1033e074a0a6c6c113b104de2a289be8147010c48288a911f629843bf8289060624044128869110605344df80a3003a018c15481cb039205740b4813703822f5466784ef0c150706441885919a61fcc64584d8826f13c455d84d519a62f52051c77f05120c0c412833f069a0d3c0e080a309de07340b482a900b6132c3f98cd90fee2f5409b846f0b41028e05187bd0b3d0736305854309390706278847d039905362a581c0813f010c48288a911f629843bf8289060624044128855106e0cfc1a6834f11ee08241528cb702ba027c29a814d118a272c4e284ef0d761d2431e89c6813f0c0c1448825054a1dfc19f834d069e027c2778c8f0382231204fc30305122094152809f00c626fa04fc77f05120c0c19f834d069e0704462809f00b613c43058bd5194a32c43d1460b8d8212764fb88e11375027e1a6834f13961b0404f41c18a92151462286c11395010e19f834d069e0c0c59a8bb30ebe15242a2853513961a2c3418c17188a1eac4e286c10ff21dfc4878911122623040218b611152314c27788130e92238437a863d135a07044e383df0c1d01561a6834f06060a2416d8639093a240447d8905104a20dc42a8a61115223dc10482a5196e1dfc0ae806100aa272c4e28b170d821aec5ea8c45138e329429f863d112e163e2778748893b0a2416d8639069a0c0c59a875f0a92151429a89cb0ce61a2c62287c30d8220543bf890f121a209441c81bd84121274672410b84320c0c3ad8289008a13240de879d0b1e15cc2bc8c670c161f34333810b120223ec4128837054a315417647cd85ae2672305c28905b618e42b9860a8b1f132418182890b1e1f344018783121e243462b882511fa247c59a85030a5e139c02982a902d21d2432489a28f9b0c0c144834f069a0cfc48f85030e92188c32486430ca2268c4d2899902d217142cd87c718e6240445b88250bce2cdc154459b8d9a0f7c5b98ab88b1f132416d8c6710061e0c48688fd021506f610c8045037a30743cb859b0f9a27642bb85790ae60da418182890b1e2cd448088fb104a20dc53082ed05d61e0436186b900621f0440a87ef1156032c00d80dd03f6057415448ab800200fc02481fa8b1f175c40985770af20c0c144852f0a92152c2c7859109ce014c4558781121e24444128b61054a0aa40e286f491570c0c3618a0f11561d7c48088fb120a209453088a900920732455c68b143d1f362eb877d13b21f3459a8901120622dc5b088ab0ce633fa455c5d710261bbc25189af11de23844ea8b0513a52236132868b0de1204e31187488f9b16442a585490efa15dc5ea8c450f9a320a2cdc5790ae61e5c181828905b618e44ec888d0b36240447d8825106e0a941048cb705da0bac02a815d01961fbc4098a610f021b0c35c81fa911b0b6c14486390606223459a8901120623ec41288cd106e0a941048cb700aa05742b981be911b1df414482db0c7215dc2a48591107b2f546228c750f9b0994345882716c21bca33dc05502ba06fa0dec219037a20f43e6877f0d821e0c1a6834f162e08640de80450cf60da426483031156240447d8905104a20dc4548a9309f31f045ea888d102213e467e87bc91570b7c59a8bb311561524448c68b18891f36022879713b119ee3cb867b0f9a20f648688fd15262cd23e6c2db11fe0a2431c87830efe2c5c36086bb0f9a2bc41a6834f05120b6c31c8a6f104a32dc60b883d0a6a218659a8b3b0b3919ee14482db0c720c0c4f2853510062cd41a7834d120223ec482882510aa298445482a5041232dc3bf87cd00aa05744dd84f7112d06f6022879704320c0c6128cb5121e24344888825118223f441c8b61166a2ecc3af852f0a923414181875f0d061a2c3398b350a9214bc5d9850d09920a24448810b05d6175c27380530552072c0de81c50cf61aec30786090dea173c24d84a30f7e21841f0467b8a5e139c02982a902ba1d24685867b0de9342e36181fb1a0f1f0c40a489186061d7c3458b350a5e2ecc144834f069a175c2738c1700a60a9415481cb038a1bd436088909a0b0a24498850309ce014c02482a505521f0c0e581bd02d2233c4fb8691161a1d2431e89fc996b1e0c1a6834f0efe1e5c1b489d9162e1b042eb8891120223ec4828825106e22a41a6834f09920c0c5ea87c71022222c65a854b09f233f600d828901c6036c1548ce585de05740fd4cb58f8e222c26487bd190613e62d0859f0946) (ReplayFast.packedGroup 6 0x287c223449f8d761cec31285c50d061cb437786f1093e0fcc2f088b31452298448187810eba1d7c29f844701da083c50f453f8d761894341823f046a2d3c45e86f0833b1cfc50c87f1057a0aec2e78085010e067227dc737060614ec265c2a514da1352223c4770226283a1a6c1a703d1073e3cb8cb2838b139c27481011515057660a8a40829b173450e410f8bde17c423240eb8af62ae2051c6d30c35027e1e78b5680c709e43884045805a2502018c14b041607ea016c04503a6027c4ec8063005a141c27e849905120c0c4df803112022094374403186060a2408788210dd100b601682d7014500be0708422805b03ac1818289005a00c4075810f10922084265802e821f2cd429d8b30805f03ac59a854f11fe1534181875f0cde14ec144820902b62cdc08782ed107e24543c088911346330c2fb402d805a00bc2bd8cec81d70c0c144858d029a03ac018c90111f6209441b8a61041232dc17582ed0f7a1e040ae810f006103ae29f80ea829b15ec26d8ac901d5018e4ec809f06060a242c6877d0dd613bc28384fd0a0a0d3416d89231242073c57b8bd50c6e240448188fb110620945b08a61029a22340e28ce30d12018a1a6c289060613bc4df81cf069a20ac4838af6869b0d341a78303051232a410482a5196e057402d8af115ee2aac1d541cf89de11dc2368ae1124a18dc008801f0dda10020e2c303104a220c16d877d069a0d3c0e78a9917aa05343e38879111620ec25f8447094a18dc5dc888d038a0c0450f4447888e127c27d84d090770d3c1a6889e8dd72244633465d8f3230f210cc83b121e197204fc30305121bac277850709fa14144ec809f0f06243c486882511fa20e459a875f04320bac17686890ce6126418180e10f862054104815d03f600ac679853b137d027e04f849985b6249204fc289060613e447f809f120223ec4128a610efe1aec24c86e9803e249224cc9c5133621f44e3409f86061d7c339868904322cd447f86e909322cd429d809e8933248c4d687bf188a18dc008885b0d8212643bf8a6717c51bae4ec84f9014722444ce409f86062cd43af82190ce61ba4344834d15e2027c36080a319221dfa374c34d069e0a245ec80e1104e20843d8883714c20bbc3bf86c10dd61ba4619815d029e07422a0c22304fd018e0318c448a7f15f42bd830305122cd410c85110a7e15041768a1f107e283c48a87bc966f0c0c1448ced19e632643de4b3186060a2441b8a6105da1ef426d810f19d5073e37781cf0de51976175865d0f012bde59a821915e3153c2a68c44950f23ec42a851a94ff20fc4834a6f806a024a022c0451281150e4438816838f0b6457b40458512074c0e3854314de28144d5833f05ee0b5c0224a6f85122764539850709fa26744df892505ee0b5c2658a9b003d132e19f84ca8a87150c4ed4a4f88120e7c1e948f78aa6139a2a1c28913b2224428384fd0a0a150c56d89d3124a26fc0b482db00c21d3415389d7104e28a445545439122141c49282db0e9a224427e85070f320a242c68ae1124a26fc30589d7097e1d142bd857d0d7218f44ea85cd0fe21fcc410890f0f7a150a462c6331155226e3a689d691231e643a34667942e25ca0e3c1d31122071c50284f91355071e0e3899d09f30b5c27c41c78f160a244d4833f05ee0b5c53f878313ee243c48a882511821ed45c282a506de071c0dd889b0a0e13f4333489b8e8618f44fe8b0d149d22460e989d913b621644488adb0e9a226c48788b70e9a275c4e988ab82d22d6a44dcb1713ad225e53684d691231d343cc828910fa1d1c27e89bf0c16275c4ea84bf18a121f63cc8c5890b31e6441ec5050e8d200e3bf8b170d7627ea400c50519791fe627e87468fef21e42524045808a132a3e6ca290f9d150e27a8a0f0c6e32dc6548c750a8632bc67847bd869a1b0c3c047b98d522a1a376c86d105119ee07b85c28ccf24c403089ca8c73236c377460b8e9e273a2cac1d903aa08cc137457f8b9a223a29cc5230a36031c061853914350c06144830119cd152e33885e08a871f04507889b0afe12fc50f83b10a72134227cc33f0996316c3c14045909a212c42488251072298465b8b8505da011417544cb85ee31ba24ec6430e9111be16e8874873b152c1838760872f128c27b8c8108fa168c2a58d0085d3216c3df4219860a1a2c3af41f1969e1a0c5988a4483a7004c4ad41cd8c7a17da0e5c2dd026a0dca0e4c199183107062e881930c1106fe1d0845507a5022e19f808a837b18fc557419f915216820b2c05309d5022601e808882a32094152414d869e0d343e388790a9a153c622888d0d16099431b84a50de5042e28488e081471f0c40a8303051206f204fc303104220ac53089070efe2cd43af86c10a9a153c448401380262742022c4db0f020574087823d0063283c35c8c2c8027250410c8303051201140858013100626fc2a28b3511f620dc53082ed0f06136c3c0810f051223ec41b82eb047a0bb4480882500621f0450788150fde33bc2618cd30196057467340558bee17ec32683d080932ab459a4013867e004c4ce401f85b62bda009c7970026007c09b89bf0ae627641448303166a240441288fb106e240c4668b6111061df42bb834d069e2f543e587eb0092015402d806301960bbc04f868b04ca07c43798cd30f4e16543f9839709a1)) (q (ReplayFast.packedGroup 6 0x31fe39b8c7e990f13c4643401f8e6e007a58ac5cd162911f6314847c97071cb45c14d1f8b8e347a682c6c51a0930ce3978c3299c31cdc6704ca98e6e32a2475c73511d50ee61ca83b883fb092c0fe4ad395a600e2538c04f14e135de0c385fa9aeb1f9c4444d73869630626b8c2f500a60ac2566c00702fa2e6a053c7e31012029c56681d49adf192c40e4d6d8ed61e726b5c5730a6a16726b4c01105ba076203dc00700f5359e5cd8d29000e342a6b2c00901a931e631b8c789ac70c0c5b94d6185fa239a6afc30b068a026c5634d5d8aee2ae26adc0770565356639883030ebd355e1a28cea94cb18f43a4426d859a05a464e8a65170905560aa8188846b0dc41ba823504d9355600381531735354e39683b50a8a3452186c30d0ebd354600583ea9a9f002403d4d4d96861e026a5c5450eb9177e31a801105ba04d413484a30b462294453880910d22d840ec8ca30bbe2c3a59dcb3b0eb935260498d0a9a8f140c24e4d458b8a18221a6c2d90699350e39686790b8e2c1c2f18d4185ea056c1574d3f82a6062269ec73503a51a1e34387ba9a331cf41a285c50c52066468c86089a771ae45f78bac9a7314d45658d378ae62b1a187c72f061e34d62a7876087631cbc2a683b109a1330e1308cc29a6701841504d318c6e2b0e00882dd158534be397890f121a220c47e84d11a5b1d74568c3a715a134ae17e875e88f70c341b7446d88da11ec3774a0b8c82282a694c2b300962e6a693c12d0b3d349633c85e29a2b1a0c68a4b7f8ce61cbc5bf4d2398aa0dc2690c54516a5347e399863115f134763978b9d0a8a236c47e8b529a37128c1da86ef0dd6178268ccb210f01345e1da872d1a2b178451489030eb920ae39f882a9a2702fc05e804b012d344603b84e695070d5c01182b101e603dc17983870eaa090c54182ae95db18d40b48aed11d5343e33886689a1b25ac63689929a170b1c63782c49a0b1cec3c04c7d85660abc07e8c7c9a030abc18fc31f064200a267ec2b3055e17dc2fc80fd08c231f6115802895f319c457c4c1f88c604040144b0b898a31f247fc72d11fd2a3e2968757022e03c406a45238a46146c08680e1183d19d638c8675084a19a226dc72d0d1a2c2a23ec72d151d08de23e859d0b3e125c0728a20820f1e0426d8107046e283a679c4b30f36170a677c61b0c320f940d6800c99db0084468869099d70a1c16582ba8a8f04cc2a3859e99cf048c0494ce581fa01ea0e4c9d513121cfc0e44ce3882a2b8a661c267144132f623083d28503088c1404cb581ea0352658c32701ee0ac21c6c0f70719291607d8144913b128c5a4415f948a22740af8a1a995f0d5c5d74cab8a0a309a153c061054d32962828a949933194c3a54c8f8f321fe2024c049041129c608f8092854f1cd431a83b514e20a9a645c78b190714143a14c75848a0e3a153c169054e1c9c5234bb184b20dba566c08115990d362a28bb10e5231fa084c6470699041e08381090f0531ce123828098df09440d94c678e6209a41858bb898af0dbc3af8c5591fa212a11fc23f04660dba629c3a914353146397853b0ec130ce25f853b09a92a763ca8a9c985b09a4615c4a30de930962a28b349843212c47e8b64837706ec5fac30b06dd2bfe165833b15fd2fa635c878097b7046404b4bd98c8e1d225d8c30b0e6201842a282a5104a24045b247df814a1f7c15f4a958f2e2a52153c1690c6a0a9a5b9c73100861d7a5b4c6b9146d2d6e0d8862082231cf41a982bd02221e0a043c73d06a6021c15e4b598a9a1d7227dc4bf09f521063d5884106291ba631986e889f7018427d433d867a32aa5abc34505752d3e47e875d14d2223c2ed84d0966f187436d81b083af17140cc873f183220bc41988b50f6221ac46185e103ae100c304866f04b212545aa4b318b92172c3cf42a7876a1cdc52382a70e4a225a582c26903a12bde35d8bb895e316fc3a085ba91cf09a44734aa9817e02ec08c814694db22042cf4a67876e0ebc50d4a1d8fe223ea50cc22917e922f60b58b5891571a7434d8028911701dc1584863804a008c359483f865a0cbc014483b906a1caa415c6250b8a2c140cc88b314962ec240ec1830bed1f36396830b05ae05a42e747af8c66171c35c85e10ddb2eb4375c8b511b51ba639a85c70f9a22aa2e7c8b7104a178c39382a28b232bac4848bac823b04740a143b988860ee229fc7330f5d12963e685e0893f1a7434d82af056603f401444478f0209ae0c78b6884271cb4188868f0ebd07c62e5828b111d0526341872d0b8a189439d86bb02921e043bf81130a7e07c43038b87155222fc460844d116a23f446e8a450ebe1bbc07682130f762a643e341f18d761cec0a487810a7e1dfc31285c50d061cb40f888dd11b622dc47e8a450bc21d743af844d01da084c22341f18d761cec0a4877f08ee127c3c0853f022618942e286830e5a1bbc3e387ad10f2218c0f885e11452240c3ae84490b2212920f8c47707260f820a4c6bb0c4a1714341872d121e243448888b7118223f45b08a450bc22d3c0f8875d0ebe1bc41098149089a08cc0768a1f0f8620743ff826b142605b224fc6bb0e7618942e286830e5a127c3bf890f122222dc5b08be90bc1127e24f86bb0e7618942e286830e5a237446d88d9116e23f45308a450bc21d743af878104260ecc076853f088f) (ReplayFast.packedGroup 6 0x14b2100c0f301a905d601a8757006e0d8c71a81750be20f3c71d874f0401390e70b864f1c85080601a803706ce08041b18e459c2e193c6478e4393b6256c3988e409bd705646f581e2840300dc01a80070ea606b40ac8db70402008c06a852d090e122c55e4175806a1d5c01b836706c638d40058007074e188c1e98025004e115422d80d50a5a1d4c3a785710b0212446db82011c86276c32b8e21034205d40ac4e4386720e9c31186530f2e1c4461e874706ee024c27082c70562063c70b8e3f14062db44ff4e3f9c2e36fc0e989531af638b255fc289157d38de5f08d59127232744c7426d940226544fb8a05129a25fc33c830304d938d60058e350be238dc21780549c7317343044e379c6a17c43ab8037006a002c1b38e370c9201540138e390ae216043a9820102b2063c3a7864f0c92188c4ed8e3f055e385c71e872f1c83074c4c44e3f93b60ce417a8e171c321e0c48688fd1c7a1cbc5eb89d69c7b27245b689c69c7708441574e39806a002c00387530a5a1b7c06a802507a2102420984929c6f17c401b800b0ea618fc0d683d102b2009c1004e358eae00dc01a800b000e0ce41d3862307ae0ccc1ea8025082a03541b18e338ca21914718c7530e9e1d1c2968e150f3215c44ed8e1717c238443c1890f121a22dc47e8e2f8bc21d74709ce13138938b67148e2b9c2a22dc4e9872d0bcd38a648787829c4f22dc4e98e151b7e38962f388bd12ca05a44a54e2393ea1b144f94e219c2a2f844ec8e171006243c45b8e1f9b7e38762f089d29c3705244e94e1993fa2db45004e178e76275270acb8d13ea17344f94e0d8e423832709c54513d13846396872f1389383e4e889bf09e62492706c9d1137e27644eb854516fd382e4b9873f13a92e764b7897f12fa25ec5ce89769c13116c1e8420f841e108a64bcd970b7506760ce87f106a2325a703c9ff0a762782702c025004e0cda0eac16905ae0752363c1970d8e182259cc5cd1671380e1ac838e8f431ccc3d04e0189a237fe25f89ce948300a41088a40846305d41184dfd852e1fc2568cb6110d61bbc56883fc9bf705fc15b4df98c82186a61fc0c3187d37de199841a96331c8438b8b1896fb0ed45be4df58e3e1c5c0b485e29be719cc6334a198c7e2862376c8c50ce21bb26f8c3031ab229fc1764def8a6231fa6f6c67316e514e61d4853895df19c45774deb84ea08026f4c35b06b200e26f3c6db00711ff63fe87be9bcb1abc3874bb984d22ee26f1c2fd0386212c47e8a5e9bc303fc03e4ddf80520f3c2724ddd973601f401181889bb7088413f44ff89fe15742734dd982fa0aca6ebc019017937560c28c7d0bf5310e55185a097eb091413f4a4180e60ac2290c1a7058d0c9629d852084230c94520410780ea00a2073c30b109a24044878bf506e2284c5b28211020e039c6214dd38e8a1d1c28486569ba319542808748823b170c08e85b8976b2c3c5da8d2a9b9f19141554b6d8d8a2db45864dcd93b21aec4ea4dcb84d2072a6e4c175055d2a2647587350b8a2a226e3c61b189a1872172c90f121a23243f982e50cd5371638385bc863b1b144ea431b863a0c6c0144dc3884a28826e0c35705850646168829103221a826dfc72d0e62258236ac6d50dae00e26dec2171081155e2ad8557005136ee07c888a9a4b171c6924db9844e0632474c7230e2e23a26dbc48d09222af26dac183103a17e42308c7c9b670d144d44db18e3a1c5c1a282bc9b5f1cc40224dad844e36ae08083349b5308ac11482b69b4f21d462a8d2a9b4b15145c144198c8a106c20c85090029352e3978d4a94670b1c30e8a330c35368e0c182b29b432ed4377449787be125c2004d9f84a606c22aec55d0ac200a257ac007058e012c4784a19879a33e42fa85f915ea28626cec797193110e624383a30871366e323861a9b3300240494d53823e354a6cbc0f70285365631d861a9b2714ec3ae4d918d8a25926c7c1271b0d363613c839096771c4c38684950cde2cec2ce460188fe1802526c75d0e7a2d02408c1d312a51a5e0a489668b5b16b409f86970e2116665ae8ac91a5508c60d181e88417223c486878681df2d045c140598a8a2e0c48188cd146e28d447d885516c2240445b89050cf2171c68a8a4d0bc61bbc37883af0296082c24d8231182e283c408887119a61e8c0fc842b018e016467483070b3203ba6c5c79912bd3626321861a9b0f160401c4d859a56360e5648d029b031b1468c48d594c221543c1877f0a36090423a88d49aff06bc1614bff8b8e2ffa6bec953051e254250eca1d0eb920ae4ca898f12722644415896a9af7263c0b4893897172e2c49b456f804615ba6bcc9950d06263a6a9c04f01a9346e169833b03851a0634089c30a762772632c47f08a612e259ccc65167129b6279813514da31fa519c1231465345e129803890571a0c4154c018c4e345a58ac7331a3500b60dc802c8f5f19c43d740138532004a1a6c737069922f632c8c008cfb19f445e48c58e6a2312370c73b16291b7e36f80370dc114e625f8538969f1ccc5a74d178b8a345a68dc6311a3509b639a826c9a2b1cb468a4d0f8c62354a022c2990089096e39b825a99a31ccc66844fb851213ea2e7c7350b9d097639b825c98031cb46004b578b8e343a595c73716551a8639e8b56813f1a8404f48bd8e6a22f20f8c73503e1)))) (q (q (q (ReplayFast.packedGroup 6 0x258c4ab895f12ca34744ac44bd8e7627fa0f1c75703c50dfe362878683c71d3c0f18abd020e169c57c837f06ce2ef46478abd06fe399c1b3437f991e12f42b88339074e188c1bf841509c2140c71f86471c2e276c71082b302b638b271fce5510ce1e0c4878911116e2d8470f815b056639f21bfc4bd157a162424684910ae20e9c273874706fe0dec73f8e79077e38fa73cc6230cae276c7108e7903ba0aba73fce550672188c32286470c42006416080bd10ce1e0c4878911116e2d8470f815b055e39f66bd8e7b83a639966df8e7a9af735ec4a94e1f8bca2f864da89f5128e27a463c89f690cf1c5c4d789d31282276c4ec89d713a224940088be117f6128c43344bd991e2af419c83a70c4612f470a8e171cfa1054270865713b606fc5f0852d1b9a399448781dd116e0acc70f4e7d9c22139c1d081bf1c7f003432a86138096342a25ec359157a19140df852d1c22399401c86150c26124c22d84bc9c2338442964d919b22258a708c20109cd2be657c85a7191e078a57ccabd15f20d9c01b858917792be62d381e3157a041c19c83a70c4638442b88b7909c2162424884830ca6190c3cb871106ee0ac471f8af91cf727e439a89689c232af432886530c861e5c0df8c6f0e8e399429645a783c62af419c83a70c460d8c1af803704aa09445de85710b4e399c73a84fd0c42385470b8e791b6f36dc4fc89690e6a38442a54e7989ce0b1c6888071012539de038800c9ceb102473745a7957a0d8c5de824704aa00dc2c485a71cb31e543a345a78b4e16a43884e339cb2340a55ec03515792ef60f18339006e00cc12a8251048e2e24296820109ce38cc73a835909fa2e24296820109ce10541d386230a061d041b08bbd072203d406a800907a60fac70286210566276c0ad8dcd1c56243a73ace6506bd39be1cf83ea9ccb140c727c2c7009e024a719c1e300660804273824704aa00dc27e8e329c6f280c36289fe9c6712d43a08710896b104c22d84b48317062c1164b5b8c8e2d6a718c9af102313c44e8452b833205320f1c7570e9e078c7318e4d06662044090852b11f200e424986510c8a1b7a408c1e306660ce41d386230a5a049c1b18811082a38ca408c1e3066614b4093836306ce041c2b88deb1cc6393419c83a70c460f6401c80270b02124472789db1c6213bc7068e730f06191c487890d031222dc47e8e371ce20bd415788109c63188c296858113b612446f583391c621d1c323862106fe0dec00c8189058202f41578e0f1c1a39940e989869ccb37ac70681d31326263c4c2898d132a171c6874e4f9bd60ce431187970ca6190c388818906ee0abc57cce1703a638fc4cb4201809a08020f1c24704a209540198e4d06721d3c3108e6515f20d647058deb074e188c73785711c9e195473987990e8e16ac2838391002e276c17a81e31ce2056c71589009ce738546f58783121e243445b88fd0a962f847174e6f8666188c29688f90caa392c4ed8e4793b205244ea4af986be393412882550c4238543a78deb1cc60ccc19c83a70c462be420a8e6f0ae2385c7088783121a23f42a58db71ce23504723454b93f2280c2a58a049ce32f843af4e6f8a5a39ac2dd8a8f1cdb013c1634e6b8f3a1d1a57cc623074e1d3c6f58e4d04a209543108e1500660ccc19c88f90a5a15c470b8e1113a617845f08a03139a281457c89bc9cd300cc733c0370b11399612a8247006600dc73183330ca21c4447c87950b1214b247cc3d507b2002447c4e638826116c1ec4e61951e16ea72bc025004e0cd2726c409073e0f52083c757020d36de5f08dbf0f06243c48688b711fa17843af817593460c2c4b04107820e2af401c824d153e05d42f88158957b049c090852d0ea62e220bac753049a09440198db7020e001c1d386231712395c0ba8415157a05640ad86550ca21d3c2b88e150672385c3c1890f122222dc5b08e4d13f2388c4fb89471c962f8437883591cbb09a44d14e4d8bce17943968e4c957b2af429641759cae041c5c480330016001c1d383d3004a03542968e5d02e9397e27e85889cbb056c2b8874f0672188c70b8783121e38ac4ed4e5b8e6a179a72ccc5b08dd395e12a8e570812303a72bc10704aa002c1f58c0e9cab2f8472689f89ca7394c2f2898f13ee25e44fa89e9136a227635c889c9ca722cc45a8a6111b61e0c39e896f12fa25dc4bf8c79126d219e27b88669a4b1cb46924db78eae36da728c5711bd60d84727ce151c961e0c48788b70bc22f84726ca030ce22812725c94713e627d44bc8d05164231b2724c9fd13f61ebc4d24db7820e36dc3268e489b9b37343c04e49820e36dc204841500160e9c1eb83331a7a00940ba815b000e188c01c80d504aa14b43a98571181e385c2c4865111220d7c3a3878b1bd6391e70a833906b21e0c487890d116e23f42f3898f13ea27e44d189f705fa2f5a71ac79b0e2138464598a610f0537ae70889f90e6627326dbc00b07aa0f442f8845502eb05d469ec127024214b20bac039153e09340ac41078eae38d40ba8415082e10241e683c90ea600d401b8367020e0d8a55ec20109cd041e01b8035000e139c1008abd09ce36dc3a78e17020e194464781a182e6265c4fc8d3d12d105ce6df81d3131e26440a48994820f001c0d082c71bd605cc08380929b6f38ec03c817900512af655e8db70916) (ReplayFast.packedGroup 6 0x2c8470582f500323bec03e804d0a5a15c46cb8e21131224441a58b61173938f66b382c317323a1c70b8ef9031e15c44ed81071c793bf672b82ae9df71d1c1c28d131da602f277cc507112137c672786490c7a193c70b8df0905720ac4a9428393e625244d288eb12c508b6141822c9def236c3784811935e20444df4ef5826e276a763cec713fd360e6c1880a9de7202c5648b5c9de31aec5ae4b9583322e52777c761040a254c5b289829ddb08143fe89529dd7023c01c4ee98ec21d745cb8673132a202c4d44ee798b62d72755cd03198a1dfa590ce8d16423aaa772c993140627b44d3894b08de24ba771c709071d3b864c2833f13313b7e3c18edd9d3e1b1476a4ed18ce61bc26cbcc051da2264a2decd970b793b6e4c98b0d132111264ca804512cd083e3398bd716a61ae437886ef01da11241074ed9932601144b2404f809e0032471c86d11c53b5e4cb898d0a8a261a76ac991067e2692769c125023e14b22dfc5830b7e14b2761cec30efd3b4658b89949d9f26745ae89888b7f045c2df4ecd8606285c4a84cc5998a26a20fdc2ef05da08ec0fd4ecb931204dc59a47fd8616260a3e4c0f50f910e364c48973133a0cec0e440fd81fa0e3209bc13713a105b63fe816c9cbb17943788e5d128d3b26025800c9d8f15144f54ec5931e285c4bc4ec39d861aec4bf858713293b0e4c8858712f53b0601986e49d7f265459a89669d7b1a0c6ac4ebb92f205244bf4eb9829226a275bcab517fd3ad62458b88981f00346078e611b0f160c6c34eb393060d144b54eb180de00326bec20105692e3e5c78d7c83530b0c00681a900713abe1a589709d5b265c1a5898097ff304c1a58bfe97b702fc4798bdb01753aae4cb89ff140626043628a1697ff2ffc4c74c13982625e25ffcbff1325304e4be8c1317f53aa61eb8333004e14b45478493022e001c01c81b50406095a753c98f132635ec2e385e69d4b14b42dd81171c213a8e4c7833f13453a864cb833f13553a7e4c9833f134d3a762a98ade9d37001c0c44e9983161d845c18b9680c71d5c0314e979d2e3a5674a86bb0d7227ea74bc78112222d8437a89d89d2b27f43628a009d2316042494d1d8c9219441e94cbf997e274a671c6b718cd018e3a98062896b256c39889da86bf1374671424d840a093459a4107935e27444eb89d51a3a2762031c0630be2041c1af83c70e9e12d431e864f1d223a1670b8e849d27261c02289589d2314bc19c82af05ea2be657c8c6f937e1cbc4ed4af995f21d844ed4af99c2e23ec53087810c430c744eb455b939234144e3435f80c617c4083835f0aa6138c2ac863d0566390a25ac64900c50d7e03185f1020e117c02a40638ea6018a0b9c1d302e6265a126ca7f05d5081618182fd12a9078e028800c8317263c40589a280c7041c57c85570ab21374271855308be14bc19c83a70c46018c1df86510caa191470b81a11cd6084447982b702f20032031c063020e117c57c84dd0ab2155c27185530a5e0e9c31183d30016078c735818b1c2a276c4ec8d1513a5062e10286470e8e23c41be837b0315078e329864318de2de41b1835f02460b1a0d0ce6503a6264c4c789970cf2078a031c10708be293c57c855b09ba15642ab84e30aa614bc19c83a70c4600dc019825504a212d40d0800900160efc3108e17049a018c72a865713b6078c6df817f0565018e3cb8062849b0d7c0a38e6b0ca6006405f8d488343041c57c855308be13742ab855907a6194432a86451d221d1c1af8247049a0dec11681a102f223cc00641a19c2e0682748c3591cd53a3e39689d295f31d3c57c4e49929239244f94af9874e041c22f83d91bd614bc31186510c8a385c4ed8e550672078e70a875d120223ec45b8a610bc2388c3c041078ea61d5c083415d96423412083c74f15f2078c2f88107079e05721b3c4fd1c85057631e8e4502ba0aba083c1e30be2041c324863d0c9e382c1b38e8f1c9e37c22d3ce4f03a6169c4cb4e8f8ae2382c19c82af05ea26fc73c89da9c43382c3c1890f121a244446088fd16c239fc7468b9d1c421cbc4e489c718da24fa746ca03130227fc636894e9c431d842a289c917ae272a1b3ce2106ce00dc5c4852d04020acc7278e0b1be1393e72789cd0e6e25a2727c7310e5e25626f8c95b008a26226c7c2891be134364c88d0d1271041e57c83591c42078c2f881070c7a193c32681b31d16393c7468d8f1c853a3616382af1ace0acc1bd80ad0e8d393e31e864f036617c429682010566390c3cc87470a0e393a745c45507420f42744c9910d762652743ce3b08aa0acc100852c839325cc0e489409cff27bc4f589ed12ee14ac4a24e5f84220ad257cc74f15f238841b18037020e091c12681e30be239fc1e383cf001a3a1c72f84e69d0f01c40378331045a00a273fcaf90ae2078c2f883390c9218f43278e171cfe3a167418997139a25a439b80449d07385c740c9891b5e256a73fc2af05ea276c73ec9bf1c2e39e63978783121a23f43af8e6d93b238fe33989d69c5b01b40284af99c421d3c57c4e21806a2e2469e4af986be078c0838363006e09445c4852d1cda2be25dec28905ee0bb257cc363006e2e24296820104a209542f8800d151e03541cf83c1078a03d431082b50c92390c25b8af08b4f169c6d78abd930e264c4c28991132a34744c645a792ce)) (q (ReplayFast.packedGroup 6 0x2f5a02ac75700a922be4bc89a3068a392a44ec507173520ae4e8854513910f5e45e8a0d160d0a164ea8941133a275c6c0897284db344c5cd417393fa271c4fd8ec716fd01563a7805480df3a8c725405580aa018c1d3862302e601bc41586450c86191c0df83d3004a009c22f83d71c0a09b43a08503050a0e241c5827f00660512142ce65074e188c3a98867089109b627387531cd62274136806b1caa39941b081d3050a22bc4cb426d84da39547328ca70a5a15c4142873d126e26044bc895112d6246c16d88fe913b0b1416181ad1d9111260e98ed90892263c49c895313061ae437643d78c8a06fc1e9802508be009c3218647074e188c44e84e10e820acc47983d702b634fc161875306c2395457185711ca6365c56f8eac95c714b454780d5071e00cc13f4adf921e243448888b711fa2d8470f815b055e0bd43af872d17c127d663c89f4913b139c3a98e5500e234444338e6b14de0b1456f8997137a28144c08a03113a27c256fce8f115e365c487890d122222dc47e8b611ce2350470f48af8ae227642968e11151e0304019827f070e0bd43af890111f622dc530883718262ffc3c08bab0d72264a415c06f02e60154031882b0ca622bc47bce1711cf399472048af9a3a009c32983a70c4622bc3cb874709c20ac415982f502b634fc161875313b638ac487890111ce2c1c4eb48e79c463b12457c027074e395c45746219c2e1882457ce170ea6222c31182af1a7e0b0c310c0ab0c423b3a415c0550a53276c23fc9d50813386c4ec43d79cae1e7415884e10e8d0d9e4ff89f9140a253c4d589810d763462055cb21121e245445b88c10f6a343477288bd1c3101be0b9805500c60e9c3118e9d09fa01bc32286430c8e06fc1e9845b1d4a15c42c085831cea00e40558c8f06650d7e1b0828484db09b44b34285850a365a199ce650c861d4c72a86470c4635fc1b08bfd050b3b6448788b71d4e2fec0228960815713f447b87531d4a16042c180390ae239541af807111220d84607800d0d6a30440ad8bfd121e244445b8b610bca39744fb406f82e613f472c817309fa23dc02a8e9d074e188c03781bf07a6195c22d8ea50ae202ac44882058ea6385c70a8db71d463a8476a81a982922762055c4fd00e222440068e571b9101be0b98c8f03521954209817309fa23dc02a8e9d00c602ac03a806f01ee16ec2c085830072385c0068cad07ad02ae02a865503523994209817309fa23dc74e8063074e188c3a983671c9214a423f873b0b7602ac16282051c8906a60b984fd112205cc27e88f700e2015474e8d110caa104c2048063074e188c70b87531caa1b7c70a8e9508fe3a4475285710b061dfc0d4890f164222dc4608d0d1c321cb42f0417380aa0e9c3118deb07aa194432a8645050a0ccc0b9871f097a1cec4fe89f3138e3b1c68a433380aa0f5420a889106650f5e5c78e451c8620aa199c28500aa0f5432286550ca20f5c012833315be37ac03183a7115e090a1b3c62306ce22be311875305860b1470a818f1aa614b42b88e171db22b8c6db428580aa0f5432286550ca210541eb8adf00c6188c14283a7087e009c6f58e6b115e382c3a98e551c2a2c8474a88e71ce21d7476b8e1301da0c142f088b314c2292c60287811cfe15dc6224e1992f20d2c72548e7920223ec45b88c114c2304c50b8d0c915f0ccc6f582c505863b4c0c78d3f1d0e0abc2b88e1705ea1d4c4ed8e191ce223ec5308802850b01541ea86450caa194420a8e4d1cc6018c3118285082a2242142c3a707ae0d7c70580271bd60a143a986df164222bc2b88e511d6e365a457cadf1d5216ea1afc0270586224469f8efc80ab1d3c02a422d9d2a2ea448789150f6a05644fe8949134a239c4bd41599182275c58689730332250202ac6490be201541e7815906be138c11688ae9c8b2e3c4cb89ff140a253c4b489811d5a066435d8a17059a2c92721cdaf12ce258c49a891912a2066435d82d506962c9450b48af8aa60cc631e8e42845b397c2a98e6a82b301540ac822d0c7a3912121c24313b508b60ac80550c9e18f432486230ea60cc41168367964208167058df31b5e08144b38963126a25544578950866318f41b3422d8c92193c02a81590be20f3c3a9833100c6139c1168e609be724e44c8899512a6260c4c986bb1be53986324863d0dbe193472183ed1cc108b603a806b058600a40068cad02ae08b2730c4e7079e19343248ca708fe38842968e910b060b1402581a888ff2e24294803508fe325a244c73103a5090e7058e8082b301541e785f11c7601542f88063048612243a98e3d0c9219341e78e2102b239aa710c4b7006a120c7084159879e139c03c802900e218f470586490c9e17c43118e610ae2276c4c482af174e0bd410f8e95001a24440ac8b61031e38647108b6d0ce6252458d89a49c43269c4be89fb115e252a244c5f10c9201543a98b89006a122423f8e211c7b13841594e2189ce344403c81430b7639aa5cec8310719090e16282b300ee01c41218a6f9da6024a121c75314de2e2202ac5f100c601543a982431be12b8e5b68ed48487116c01380250c9a3a2c571864f0c7a19242f886231dfa0abc15982f51c7a2e743a082431c42142a121c06901620e3c13f8243048a05640064e219c1616fc100852d0ae2276c4c489bf1cf20d2c4b94b9d9122) (ReplayFast.packedGroup 6 0x2f5a1d0c7c7103609ba1b3c0270add08b60738a0280df188c1d3806f08be015431e86450c86191c16483d309c6156400587530eae23c47174063894626ba02ac74f00aa01bc22f8063045a14a2031c74f0c9e01bc22f8055045a1d5c2f880630ea60d9c71d864f1d090d9e311852f06ce385c74282af05ea0b0c0c78af907423a84397899b067e261a1d0ce951d423b5474f8ee9169638e21b3cb2106ce31bc77443679d2a385c48088fb118229844ce8b5d1a190d7e4a089d513ae25cc0cc8e388667270c25189ac83432d4c4eb405580de15640d08529078e01520d0c06f0aa6156427184dd08be14bc1d386230c92194c68e800b0ea61d5c5bc88f11c2e39941998e1f0efa0682199ce171cca386c7778ac91d9d0b2631e864507b108b6324865107b1083e4a389b513ea27a2102c75d13b5062639b89be82e7261449e89b712de2e544cc41598f9a2402037c06300aa002400583a1073e1d4c3a7806f0a5a1d5c0ac8189040a05cc10786450a51083e47c803500663b4c3718e25041e195a0b9c3a100120e9c31185f1078218f432783c502e635f471d8ed3055e0b1417a89db1c2e08b455e42058eae14b45478af10826116c25b8e63006a17c431e864f1afa3a120c4c1590742002c3ab8009151e0e7c1d383c7077e0f0c0c48e25040909b61008cb50561081632b8205006a00cc76986e3041f0b145ad42058a5a188c06a8201196a384428187410f9211220c4c4fd1c4216ea0acc3a100161d5c2968009151e0e9c32486510ca6190c0ac88f907b2398c0198ed3004e06cc0c482c9040a083c72b82af11ed083e31186490ca6190c3cb820f055e0bd470c8b20841f38141c542058f2a16fa0acc6430ca619241d0800b0eae14b40048a8f074e188c1e18159040a083c0198ed303660b2431088f70447140c688420f8c86194c324852d040232d415888f6840b1e5c3e4838b071e088c014415989fa365a037c75700de01543a9806302b200dc01982050b1105ce31e864f0b4e393c70d87210e7614cc4f589c709e205ca102c20502b215c40058009074e09b410784150caa191470b8e151bd615c4311889106ce392474a8db3121e230457e82c2841f37ac72a83a70c460f64107864705c2243c6d942e19c2a3872107c0270cae06241078e57055e0cca107c6231afe083c44e889084db08140ac80090be20f041e2864f003215c4311863d006636cc48788c113b60b844ce835f04da0b0c157818f05ea3b6c19f8e7c84db22743a385af04d90d7e4ed8e171c9e256c0228df285c338ec6f8420582b200cc01b82050b11083e7328e5506bd08160ac83bf078e13242b883a70c4614342c687f90f320b843238db313b60814487890d122222dc47e8b6113a61cb410742e18b1a395426485710a1a195c2ff82e1195a35fc487890d122224541b088b711fa2d843da854b1406253c75089ab13f234ec502454b8c46083c396898f128e27dc6428d6112f1083e7388b971a86083c4fb42e18ae20cca0acc571074e188c6c388670b86390c6f581590c8e3a5470b8db313b2152c4c489d71ce6243417088c9146e274a0acc6231c86002c0ac8adf0c8a38360d982c295bf37ac1d389db1caa0f644088e2b004e38340c482af15be0bd43af8901116e275c58b8bfb13ed390e005864f0c7a06cc16181588b870e7c1d0800b00120e9c1e383bf1c4a219c311865716b6170c162874114de3444717c9db1c57399472a8e810e3e274c2f08a29120626246ac895a90cf124437144498562219c73284489c4f25dc2a289709c4b191c2944159873e002c5ad8361074e188c6d9890f121a244c45b88c111fa22a474681591caa37ac70a8e2e82b3188c4608e7f02b227f429989c71d8e2c9a70ec8b71c3932b66d98d7f06c232b26d9ce17175525ae6d98bfb12c90d9e6f58e491ca222bc1b3814912d536ce5fd8c9d129501be3a7806e8b8730f45fc82c481570624157406f80aa0e843a987570b86194432986430c9215c40058063074e188c6d9806f07b2009c72b8189055e02aa70fcd8103a6243c45b8ea680df018c02a800900160e843a985c30eae36cc32186530c920e9c311806f0a062fe4162862080df018c02a800b07421d4c2e187571b66190c32986490ae20e9c3118e1f00dd386e4cb84bd03a502ae70b89db1c4e243c6c0406f9c2a01bc6048b21121e02ac39688b71a2238926d9c6430ca6194432483a70f2e386c1ec8db31c3f0b141618ed31cce06ca6d9c0270312188c7058b211b660abc17a8e199c3e38641eb89d69c3f264c1eb898e9b6715c46d94e1b8e8e138470b88f111cd36ce7138901121e1dfc71189bf13ae1b146d289ea8b871d3c02a875300c61d5c3ca800b0012170c2d587468b87190c3ca86530ca219241d386231b92398c1ec85c3004e141c0c48bf917360b146d98b209b931e543fc4dc5935e13d44924db7936a271427a892a9b6737ac70a89d31c4a22cc52589d71282275463689729afb32d46be4d979b8a16ea6c0cedf0efd2c5633885c70d722c52656c783181e2c5c4b54ca793462b1c4bc4c13890612443884c0f934e2b1c4be454b9c2a3a542a5877f097a1cec4fd83d713e5152e487890d116e23f4738854a97ff19e44eb4be18d8a275a5d5ce950efd2b8e58b86b91795260e143895a92d736cc4bf4953934a0d144bd49398616))) (q (q (ReplayFast.packedGroup 6 0x333c51f81f717aa334c5bf4dfd921a23f45a98cfe9bab05f467e4d9780aa294c4654d458d8a15fc48687809197276c4c4899d1196365c6a287531ba937ce14789729bab385c6ea4df18a0e1d226eacdf113b22f846ea89d69be327ec4fe8e951bab19cc2cc4db99afa0b4c48c48cb93b6232c4ea41078ea6041a6d4c17d1471232e4c489bf13a2385c3a9899d0a8a1cbc465880a973b2e744054da591961afa204c9db081227526d0c79911bb141c3a5440991ba1022153c2db054d075e3ca874b0a0e141400b858d1b4227540eb89d297a722ec4a04ad784f607ac0f681531b7206341c8822917a5075e56b89bf124a13bc570897303ae25026d0c27b03d607b40a981b704a6094438985b7071d237646e8d9780aa35e26bec2cb059e247a6bcc7950e8900be106802f05d92f6e2e289d2973b2e744804abd93e227a455e89ea91bb23744ea4bb99a1e1c945c048dd91ba23da47cc8f9138905460a880e691bb23744ea4b1f97820ac41598e57177123764ed8ef51c2e2c7c6f5875311b92f0602680f300f928ae3948a2b05610d36555834c95b32b644e94b1f94a601563a7805484bb256c4c489bf13a2267412e89248ddb274c4ad899d12821bb44eb4a8f92c219c44b241898312256a439cba9131120f662d8cf688db150c26843d78f1620f202ac05513a90f4e16682db12350cd65e08bda80ab276c1eb8055163e193c74142e58d762812090c6bb13ed043e01a8ec081ab1e641c44071932e27344f88933135625a4750825c80ab0b9458f805508560f4c327864d07ae11b403884e50e82170c01488730a5a048406a8335006a0abc25d810e90e711642fd817d08620032090ca8f0a5a0354019812104fe0e3a236cb1f05ca01542e185568857154c27e84e485cb276c3a98b1f0c9e19341eb86230a1a26bc70b8d7913b23a5471f8c6f0b1a26244df894113ae1734236890f121a244417288c111922d8426184c10dc207045a58cf10f4e0f7c439842a88db1dfc3c087bd08da0d3c44f4d7993b2275c6bc89ae9a972b246a54d799a8a35e20a6c2c7058a063c19c815d029935e63398e951dea34d425189d09a8b1cbc4df4d359b421d725edc93f0ab2266a5c3c15b00a60aca58fc3d711ef23dc4e943d78ea60f5a576c0770a062f6a558c7950ca2194c00c81410a0e02f42e08d1302463b8a45dc2db163d075e1da81d68e030ed415882af00a6056c558446782a600321ebc6530c9219443118e1508ce1d043cb87010f2a01bc45d8991129227cc4f589fb136e27fc4d2872d0cf20bf45768d2b07ae258c48383b50f6a271c2378a07125922ee4ed84670e0201bc3ca87970e82192445d84e50a5e1cec4e9872d11bb3a64465c8fb14c2275c3628ece88cf275423389da917b1f2445f446793ae188c324865308ce274c4c486c50e7639ec3e4826b117e0d7a135c7c9117e2434586826b1a0922ee32486510c4621e20ebc01106960b540eb4879937e26bc4e983b513ae37ac33c82e1120212a677a875c88cf119c2a984fd0b721394381806e88cf119c32486510c4612a44c889f313f6271c4db89ff134a0ed417e83d68953192423389db13a637ac4eb8e170cf226744c48be10b31119e4ea8c8f0b1a1924311846710f21d1c1618ae113a6063c70b89db13ae26fc5f083b50952351243cc649191e194c3288623108b382c4d789db13ae26fc4e98be1076a0d7c254c8451179119e3248c8f1bd6163470a86530ca21b9c311874709de141c57089d31c2e26244a089db13ae26fc5f08d35124a0ed433c8467117a2e1c17088b311760f744658a4b10da28d40e08ca311ba110443c84a89a873abc4c34d359bd6385c70a89d5135e276c4eb89bf13a62f8433c83b50bc222cc5258de906bd347636289b8995b1b144e44c89891610ea63dc9fd135225fc5ca894c986b27ec4d3897d172a252a601c9ed026a24ba5dcc22701ea00a2433c97712e2254463f891a889b11344334b9792c217144b14b5b9d96256a5a5c5cd18052c8608d81230179062e0c5875d0ec235e434182fd13512bf64df89d11b4a276a0bcc4eb11e20acc0bc8556905720ac5014af99d323b5c709882b0cf234ac4cd8da513410f4e01183d28d7f276c77a899d10162622119c8c316c21afc6a282330de10f8661a83e095bf36a42ab4abd829227ba4faca0513563bc44cb499381ee03e415848f9939605244e648f793b205244ed48dd991237f43cf44cf850e17140b482cd18da133c45f45ad84e61b5c2d646a78d4e0ca43bb44cf916a208c267888e913b001c03e487b93120a244ad46cf90f61b3a219c4b1086515262a4868d0eb921ee34783050ebd129e43d8a0f094e04bc2d0446b88d6181a367c39d18891a5643c84a688671a540378432861b1a3c1864197832e1b3c6a2486788a21782219c695086615562aa846488f7098c23d47cd862634d20aac21d02a91f2645a88fd1a851df63668c7a888f05a469243bf8d8a240447d88c114c2111c71c42e5921a0b941df46219bd20b122e1c0271ba916fe4c886c5132501c603884ea8b7728044f68c690ddd169e4ca8a1712fd15be46689108ab30bf45dc454b811a003224fc5ef093d14ce03982b688db11b423b88dd11821b821e9c07907a51126181828905d501562f68054882b29844ea8d0513ad0f66565878087a7155c27543bf91fa) (ReplayFast.packedGroup 6 0x2372017c07f01aa1d5c01788bb12b61e643a78ad71002075c0da4e139cbe24ca6c3c5cd0cd5344e3168b1a932b1f2446d46df886211922c1c1991649035603f80d50eae00bc45d895b039e075c4c445818cf2274a260c7950ca6130446e8016899f269449d8955134e133c4b644339c26266212bc65314a1080e0058c70820f19243ca88dc81ab01fc3ab802f020e22ec2c0858312b610cc06a81d70e9e06d64c78991132a05244cb40d580fe00bc45d895b020e160c2b88e170e9e344c00b8acd1c9a232c3a98e951b0e276c0da820304b239ac06a42039c2e27644eb867315c506d64df8e950dbe232c0da8e1705ea0c8c1018e6704b2095c735c3390a9a1e1a733c72f13aa27644eb867315ed15362a6890e9a2736840a085071a26193c00c4b5182822d4207bc0f707212bbe4eb8aef13a9398e465835e9cc3005c0f64a238452288c2fa4e5f925a24c40a4892a8e971d2c4d24e5d9d2a1e02114c5f9045217d22d5c5ab12f52eee14382cb008516be2d78ebe8d2f258c4b4869712c10d6613983591775394e4608b28995b32b44e34b2b859e2caa728ca4d0b5526364c689a112ee2e544a24e4f8e2a1c2c124827c9c2726d44db8d1d127a34644b7434d8a8a0d32415cdeb0ec21d7c41586791c250d361a68b64981f303c4a98782981f2f0c6074c7b98f62652726c64f036d300e60189a6953f0b1c54f82c49197232c4fe89490c6e26da601c9ed180631a42d1415d82ba1b82725c2cb05a224d2547ca8f12cd01fe3ab807e9c931e5c5c94b25964a1e02021c0430ec1150e2a18c7e9c431e5c32887449bfb0d7404882c491f323e44e34d1b804a008c3584c758046061451d40fd8e5e03f261cc069001930ae3278db497a318ac61543419022042c7074261868209841b948f78946330c37a48458c9233ea098c1310b3d1b5e2848a908b5b1424328874883af075c4ea874f11ed16ae75d898083af275408385830b02075c219c799112237a416185ab18ea00e20ebc1070b022b5c3a78deb0f32160c4e98039135e189c21988450ca6075a219c2730dae16b41c8821108662f425e9c21107212d462838d12917722ec4c44ad78ca22b5a45dc8bb0e9e041c70b857116a23aac48688fd137e26744ed89d90e5e0bf45eb8cfe96b7193c40e4b518f2a32ca56bc795190528ae28288e091771d3c0838e170ae237ac4ce89db13a6361443cc67919fd1d2e75c89a28e270a3c61c41b7830637540f681e9048a06da03fc07f13aa1d3c38989db020e1d3c70b8571137e1cbc4ec8ef50d7637f43bf47138f2e1d3c0e787450c4619443a9887913b5153e480854d91820d7a03fc98900fe26fa295c93b0a5625b20d4c6550e8903f653488fd111e2d4451540bd9a36249203fc1070e9e385c2b889db0e5e3882017cb5b13aa26243a781070e26276c14c85830b0215c40178e4f00fe02f470b81a9008a193c4e940bd8f32385c6d080450e9616ac2828017007209c41c78a9f03d501fe14c802f137e01fc2a681cf13a501fe3cc8da10282141c72286530032344c05f80bd011a00e403f827306b203f22a6c303051215343298651124a250445d89ae8a9b176418182890532249465289af002e2f4c260cad71b3900be14c8e4f0512385c2c6850d005e26744ed8d83067e0bdc2a6854f1a06243c48688250fe623f441c84c30982133410682eb05521efc0a587a69b4b268c0e3892a805f0a6472782891336273417b8d83067e36146818451121a23f441c802e96b727542e68cfe8e271c4c4ea4b33921a340a389c1070ae20a646d287131c2e276435d877f121a23f45ad8c9a8e27385c4c482990e9e393c3cb85711666391440887129c8b142454a4b3385321d3c72787970ae2383c389c9d113b63bd4765886103a623ec24a827b0ca6298459987129b4b385c6d28c9a9c870b6448d4e2f8d6e2722715ca9b11d5389622e84b89c431d6c77a8e1f9b0626726d2c7530e621d6c6d2477d8c521df2367c72d0d9d057e314815e899f1cdc2674d3b8ce234ea126c2990499177e27b85de832f1cec0cb452b8c5a14aa192c4bf06492a0e1908a82833b1cfc0ce477d8e6a1df26e6ce171d2d0166397805895af1e6c56b44cf8e7e133a0a6c73b0299351670b8dcc96db1cec6a24a2b8e3a28aa4fac73b13e90efe39d83be86bf382c1af424d851209322cdc73b0b3508ce312823295632ac46d04aef8e762db2485c63315dd00b614c802c8b5f36fc48541c78e6e071a2d6c5af0b590c36396830c96531cfc59441978c52065a3e6c7310f9914ae39f852a854f13d415346c78b9a1b1a6c9c72f1b25358e1448d6286031cdc1804bc38e762f0a5cac73f172936e625f8dee94b31cf452c479186d236e2353c7910d4d387624683ea983f08ac60f4e1b807e07ea70cc9b31332255c67b892099230cfc5ae8c911779384639b8c309c0b060c1574be58ee62f9441f4d97830a17da669c0ad1a1509764ce833f04b931565fb899c978b018449241078e9e041a43ac80b18aa21d25bfc5f5178a0e9251fc183055e0e0c0f648cb919618bc315894c919726ec316893c820f0154465810708131e643a2410793b601542048d97137e3bd44c48749147e042c0834a3f89de27544ec86bb13a21cbc70b85d90a1a142c3a983f113ae19cc2e68b53120623ec48288cd14c222a4334866b1b9a)) (q (ReplayFast.packedGroup 6 0x294c35a86d30eae263c029852709d5059660380510c86294c29788790e922c0c6ff8d4711de38b44798d0f006a39f43ab875314de108440086b5131e2e240b2498f89de263c38b89d313a226744a085d713b6275c4c482dd0cf2369a400c61b0c3206b4400498f9d9e243c48689150fc623243da8ee5162628d44f489a31256251c237898e962724cc4a789f113562c4c4de4a6f94de34f41624e7d9606301c0504d0f90f201446ff8e2d11e6190c6a38093153e0b1c36c81ad1a1e0032716c8791c4f190c7504dff960637fa6eec8f10096377243ccb030c861d2443c85031bff301c77a4dfd9c4e260243cc973180e2c0c4e8887913b6379e29a8dab8eae273a43ccc0713a2190c581805114a62674492898905a6274c4ed872d0a6a369c43c89ce9aeb002c6e340a193a202844ed4d638f121ddc54b8079056133be4e98733137d2df66f5881113b6274c09b89bf135e2df435f4c078c8635e259bcc071d65207661984d7137a0ed44fc47a19bfe26fa09dc3b50f41034e03e80ff0eed03364d783b51c01014602886431ba901463218051001231043ca8b37019a1d2475080d318963654677839f07d206bc28580190bea00e409d86ae81a731043ca80510df62072066c05101a60e7c066849c81a7190c7638d6301a5033662087950c8601446ba8b370a1600245298b5f0bea1abc37d80731b2a06c40198097019935d61e083e516be034a59bc0510c8631d404f83c7005217d403c8b2d89d6307c1584ad39226185e4548251924a2744596899c81eb26ac29d899a80a3190c028874481a72cdc76340cd91da39f476540518c8600346158051006a00cc06980cd012206c430d861d0df60fac2fa84070939034e0288033006a1e24321800d185631d435780290bea0f2c22a83eb192a18740d88dfd01a61d62028c643185631d4529809501ea014435780290bea0f2c7378ba3006e09f207ac61b091e379a04acec70db20cda028c00d0c2e01b401287891856190c63a8a5305620c7c07a8dab00a235d40858ad3012a09446bf4d7587d6387401b84870a5a09f43ac8693174503360668e2c949335d4054481d8da6190c2fa8eb50db61b6440e8c75073e0f041e280390c3a006401481b10e92264c524808f1db504ee047813b1db701cc05a4a498c220f0428540d38122034c16280511a7a01b45244d6397261bec40e4b7385ca1dfa3fecd630ffa2dca76cc75d0ec2111406f8dbc9b77128c33886ee97e31cd41524adf98b62fc2343c50315bd1a16342868697d7018427a84d6974313f474f4b31830a00a2572c00b139b054c6e347418bea1d043bb45cf82d218cc34185ce8a6f0f741ef8a10826314dc09845d5938a277c29889e88ba71a044f389f10a6227320f0cb310ba61a420eec1f105161a442ea888e82a30c2c0a840bf911630f403b85031ab61d240ee81e105862e8457280be8793222c03b8775107e0f242764ba98c8e3a82590c7330e012b965908e7c956f2c6c4848ba88cfb121c21d444d824a162213ac1eb03d209d40c6441b87ca0f0420d442380521ee455b42719bfe108c26a41a5834a09c40f544238d0214c44f3429b916a34940b1867d11fa171c5c18b07089a0a6c189888f0f7e2c2c211463f8c7e17d22f8c0790e920acc15885f1020213b2208c0790a0636ec05f42498e2a17d401b824908221c2a38ac5f517d61c54208c41115c93b5e5fe8ac91ddd3086185826918420dba0ddc30b0e620d145b280e7120e209441887b5054606ec35045599a561564480894b128e24f445b8d1e866b0cd44e546418c8220725acc68916b10cd619a89cc8e1f1a8c3874ec78c7618624c6c9a5136e30b44a447ed931a27aa17fc15703610bbe3cf87a70f761fb40f982ff01960bba6fbc18317ca0aba10ec21d03fd099e13386770de1321e0d38df898cb33c447b48bb98ca37da17cc2f9143d0cde31e88ba84570e241c7831b042208ac07c833697a3151c2518c8717a20f7c76385a286670ccc4e54ed585b2358a769c12d182d25a64b2896717ae25a2765c019016905ee0bd85f69d8f04bc6614ec5890e2e242fa8d1b14453b06502894f163626aa2f6c5ed00dd0dc609983709d7f18c44d74ebb8746186275cc3eb0c313ade16b891697770c2c5dd4eaf8a062fca754c7c913a534563198d148387070c4924adf80d613a2503c5031a2201dc56f8503140e01bc3a44ea78d062762141c283132118e645a84a30c7129563268a5480871cc40214ea587d622ea1e8ca3918e2061c01383d09d43069c5198bae9d3f1e2c3a14e9d890e0e8c45d42c9805e0b240374ddd9bba23c274cc7450b521d2274bc66f0bea395273ec993028d343e1f486189687343c4bc449196861dfa246c9d30d061d72077c9d713a639f40774461891a124430c42c988c20b220bac7610d0605d2748c50717e53a3612482450c35093e125824f0c353a2e4fb8931129a0a9c4dd4d1d9a3a272a735cd251cd53a1e34189d29d0b347c4eb4e7d8d7227622b7c6690ade1e0273cc54509a20ed44d74e7587ce106221ac3e9086939ce3c68a849cd7332c4dc4e6792c20a1c4bc4e438c3a186412986e29a3b1ae44e44d17868a2c92376c6ed13b123763a4840f03d522ee30e8d170c3120061d1800c890f122c2438618891f186c247861c83af1e4472141b59a3a26da06ac7950ca6) (q (ReplayFast.packedGroup 6 0x1c6c38b89d1131225cc30b83690e9e1d343058c1d13ae14c458b86b9121a20e443b88c919d2146c7178675084e0c5a30bc75113120d2c12485ef13a2249470786e7137e2674320802f1a8a30744e789130a62185a320c75113120d2c31e889b05a604d438e87170d722fa45928915031e1ed46e58373128209645314533830619043dc87730a6517be3c58c5904921d344eb86b90ea2262461589410e2e275431685ef12e60d7c1a588c312222fa22f7cc2b128209244ea862d0f161d344eb86b90ea226242c687170e8e30643a28d6715c224942f7815b133a2d744028ac28bdf1e2c19382af0bde1a7c3bb424993b20924677478f864e2a5c38280f705610926637824903111c563c48cb28d3f0c9c2b1827d830a0aba124cae50d3e073c3c486490e8631d43c78715049209f218bca1f17aa1f0c421871d062e0bb40628e089c5f1c6433b81f30cd5382638e87bb0f8631143e3884303ea0c5c175478f8f1e158c7278777096220fa6cbc06d00191aae3558d96880b10147044e2d8c86294a616c6371859389e2838a649c3b1c141c84e0d8b4a04d428785a29bff242458b44b98f1a2d1a20dc41b07ca12e42428c4a9bd70e2c13fc391048e09fa6efcc2d12122d726d3c9090efd108e32684228adf1c5c38c856e8c3b1d243a386510f39080e247861d1b8e39bc1014c198f16290a543ca870eb91af6282879c88d7189435e846b0ddd0d9601a8364875b1e8c1d68a1e90770a3c41d8c189a670c2c6994d2980ea04042734c738a0601dc05d48dd806a00dc1b1461f814e23b432a8521175e069c694812302fe0d8c639825511ba187a43ac9f30e6621d26cfc8a51146220c47e881d1ae231426b7c9bb137a26d40a489b69a9b2cbc48c429f8e6e22dc44187f3148e0a7c26c487593fa26dc43a89f29a9326ec5c889f69a8f29b44924d3d91be16722d2c4a30b4934d64548c80949b15cc5264cf589fa2e242738cf51d612cae1438b2a96e72dcc4ff4d0f910620444e88271137d33864e189c1066635aa65acdd50306314c6a44c9d9b262aae5558c3298a7342c01981231c19308e4c9814487631cbc25f84f5186613441d8805f00ae314a5f3c535150e2f225e6c753087219b25c4c55d1bbd2a2e2fb85f5030a2a2a5bec0790ac2139a5a6c9e90ae6277a59ec58712e52c7630d848f0dc52c4e2838a9c960724944a089af137e0a9c4e94afd9be62622291c57317ba08de120823685270a4414987a70852148a33dc67b02392b9634f8d6e9573054c0d8465f8a6a1c9438c88fd10ee1d7432f851a84831dfc12087829513190c323804494df128c29a8d3487ff18dc3d8886b163a2f9c1ff4a35933e250c47589de941b38bc4e54365806e0d924f3c3b51241263e49689fd13d629f44db48d1964e26ba440c881164d21e670b8b4d13a921d659388811721200639686831791169609a84f70b491f8e4da867113711f165e689c488ef2ae436684770c1d1b6e35b8d1284b714c425f825a8d7f06643c08b250b83243c3938e528b730a2454443a98a022a520a8c731068a0b2c1438150864b1d1c3a486530f390a7602f84d483c30b0c16281ad1bb9077617a8c508287312c07dcd9f0c3903a62dc85c101f6050a001c8fd14d212fc628875d09a2085c074844f0f761eac01087d910ba2344192800300ca0a740ee81e1111d000e0018041169e0eea192ca69097e13442278877076a0ea434881dd00ca010401f888f0cbe0c920eeca6909a2113c67081dd0f3d15b63e28912885717b421544c388be15b217cc75d141a327211ec617120905e617a849082cb0bec17c40a7814e26fc36d8b03180e05e44ed864314a601440b2849d014e27446f584ef05321f8c04c88ed13a615e42bb89af133a1afc4c48b7d076a240447d833f05fa1c8439484c31106298441b8b5d05da0bac26980dd047a308a3f1cc07014e2c0c4ed864314a601440b286db13a237ac4ce8989124a21d416982dd12e63a844a046db82f2301c36cc757183916262b989e682f3029c4df8c0713a2190c5298051180e2c0c0538deb02f2220c48086bf00a2301c58180a7110624044e98afd0a4f1d544eb41798c86294c0288c0702ca127458180a713b637ac27789d302f21d5c7008271076a014c4d782b111da0bd459e825082f326746f589890d7e360c482872111522df44768250814f301c4e880a70c8612745818165180e01445298179183a276c4e9899d12e6175c39682d310ea119e3ab898882f3029c24e8d470c8613bc0b28c0714a626744b9825115422b1a053ce27180e27443218a5300a2301c0b2849d1a8e23bc0bc8467183a13bc4e9899d1282175c4d7825105ba004409a8635114a1f8c0538b870151119e4e88c1d09de273c4ce897304a209b65508d3682f312746a3864316060594603805114a6149c0bc86b50db21b6c369826d001600e447988ef09de23c402984df0eae29bc59b89d306c21e04487890d122a1f8c47e87b516262e0c772426d91de23cc0068dc7035a2b943ab836113b60abc59b89d305ea1cb46a6417991e623bc0bc861b0c32119c70e83eb055e00d41598757196a137c29641798016186430d839f07d220042c488f302f2137c3ab826d0a5920064798033036229bc26f81788a4f23bc32185271d76121c75c452780a223bc0df8421093a351c3218b03180e) (ReplayFast.packedGroup 6 0x1d3c3288e17183a142c057832b0589002e09e882d0c861c543a68e150ea207543c4874709de132402e874f0ca2194c311861707020fb453c83270ede115c1708e17183a12b41ac818f0366002c1ea8465084201cc4e8856b0ace274a2b5c9b7130a255c3048e11117d159e2648069139e14c45c88c290a3501ce70b80730acd0dde29889d086b30b0c163837716aa0d6222bc4c9027a20b43c487470ca2142a131c9f304c626da1f6c789105a07541c08617027a1d1c264874f0ca21ddc1c5839106b61c2437e80390b0603fc2b584570a1604f43c487470e9e20b432886430ca602b42c28d0b0926002c1f6458383aa1e241c58339105a0e043bb852f027a1d343a8874709de132402e874f0ca2190c38a8ad51c2e307443d889a8acf38542648069036a36442df8e23076a0a2423643818eda387209ec1d5105a1e2409e8a970eda1c145f6413d8f1207543a3851918321d3c41686430ca61ddc53c84b1027a185c578837906b619d42c54379858a0b0c2b38bf8827b0e041bc813d1c6a0b14161809304a6159e00381b28a3316cc2b14359899201a4057838f06570ce443d820a85c32e6401c42a780ba25cc0e4895a83ab20b432889af0e9e273c15384c903aa2f44034882d0c861c54170899d06561d3470a432b905a194c5fb87510c86385c02e851912e50b86264806900ba20b432186530c461c543c487471ace13bc3a68e150e020cb469f8af50b050a9e5e88751105a190c70b899d05c20a9c4e842e18f12290a153c4c900d214c45c8887f14c2214c4c4426392c62524153892c83ab1d4441686431c2e2d6c02ec74f00ba1e820dfc9e1097e271a07bc027004615ac35340d395aa1e3c0698b9a80bb1e2402e874717fa01745fa87890e9a30f4390882d0ca2190c32986230e2a274c4d7894113aa24944eb895b00222f8416d816901ee0d6c161818f146238e207bc05d17ea323c3c48c3d105a190c32981bf03aa29e413186a709d61ddc014870501ed098e2b28a450d3d075635285670eee13ac67280070c2506fe5fa805d191e1e2461e835900721d3c3a38585183a1d343a887290e421c9438d882d0ca2190c32986230e2a0e9c26e81bf03aa1ddc17a832b14f2051421f83c308b60fb424986b50dfa0e3c19c8787121e243445b82e11072274c2f38d7b042a0bb4175814b139e131461f41d58e061a9437c8a4f092501763c48bf5187a1d3c41686430ca6188c38a805d03271d1c479874d09fa160c60e818f15dd01763c48c3d0ea21c943a7882d0ca2190c32986230e2a31d427784fd133a274c4e789af128227544c4892512b6274416b801102d223ac09a8827105228a43d887e51cb607546b480a90766064c131805d153531d63c4874697eb2fd43a88725105a190c637c6530c4626744b9894113aa26245ca883311862ca43a68be097eb1e245fa895b18271d1c5fec3270562137c6b14bf58f1230f43a68973105a194432186530c462f444d7894113aa275c4928169059a00440cc8a3118d9072641686430ea21ecc5fa865312820b340e44bf597a21cd4416882f0c86382c14387150e9a38544474bd18e2a274a5adc6530e2a16e64e9898912b626744a085b913a92c0e4a8893712e2246c153896e95bf2cdc4c489d1124a256c4ce897315be2b1a572c36103a52a6e58587be951b23ac54d8cf694c72c0c4ad451993120a3c28c4a2d93a61cd44ad49e799ba258244dce1500d2082c4e9846d076a06d2048c09100191fb64b987b3869626221bfc34b06fd1ebe765850a8a331cac41a838c8a1f094c122870c88e719c43198b1b1a761c5c46d88c916ae1ebc221872311b229843c28473146e20e447e857d0a1e14645c187b303ea0bb40b2c165141d1ece4ed875113111e4e4ab8d1f12b10d66019835884370b145468119184502361c387930046086c179875717322a9c04680d68f272fd416145638d3e158a3b9c14119e6375a34fc3291b1919d63bb83771825185e1398e028bdf279c49145838586339c16340fb81f618620e5c33f10a6316c0e5456d8f661692299c2d50b05106e2cf8ed30b390c5e19387930eed01a60348cee831315b46814069831226fc397806913b50ade31b8dde8493002c6d441b78fda28b473f40d3855a034a034c5ef036e01a456682490c7a19343278c531a16142c049874700960c5a124c1b700d22b342f782490dce1d143a4850b1bee33f400a81850846009419782b100da003420d8cb480e7274429889ce80d30adc6ea853300e601a43dc800d0d5617d41e280288a671d1418bc76b05610ade0db810b0bde092437382b706821d444df87190e2e188c31e864f005e30743a68d811d2a243c488891311822d8445489d1133a26344d78bd10c0d0ade193878d0e8a2b543a38b47055e18f4326817d19a6142a0dbc2490dce0c5c0db827f864e1e34155864f14ea0ac415780b1030a09fc54641b7933a1d4459b85ef04921b9c4df87170a6600bc6a28c1d121e244c41888a9036e1934327897313a226240b98b270a62250c5ca89e0836f09243738751166e351448788c1062e042c3a68e950c2e060c5a38bf3036e02cc15b877316b5185e12486e71cc514ce18b85ef0ea2092431e88ed0e8a1d3429986170c831d3c60e46178e2e2ff44888b6113a226bc4eb89410d7230b218bc5ef0ea209244df872f0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab4474423b8a620ed431a8af283f3215c42e880f0f8e1e7c01081f90aea131c67441d7805e1d243a7842b11ca075c3ab833083af00bc3a485ed09ca155c3a7874703ae19243ce832304f908c6084865683af00bc21581d70f2a195a116c07715510866280861c83d7335c4f541d7809613f412b8108834b03b418e41a39c6e1cb4711418d9d1e276a084c74f0a5203b6025874f0c8e01c45ec850109fa005c07680a70e8a08c472a86ad0f3a0694084818d03da056c0bf855703460bd418c82ad09d60e9c0eb8a0313f228144f889bd1302265c35c84a30c622d220ebc21903ad076e4d7863113b1075e4e985e50e5a0e6a0d1cb7502fe0034158855700f21384014843509761b7a0c6c383163a076c157410995ce0df45d740ed809601c45ec8501002e191c08481d7034e191c0258bd90a0201c400b810903ae068c7248369037207ac0f6815b031a081c3a78e551cca14044ed80ed0433276475f89d281db14044d789d906c2275c4e986b91a4a22cc51488b514c2231c48188db0f022da4738875d1da233c411d80ed179d07ae0258bd90c8e140403880170212075c0c7874f1c9209644ed874f1cca256c0f58973059e175a0f5c3610e9e395427e8501099207ac66a89ef13da26cc4f4863105363bda0f5c3610e9e39542808973050e07ac15d834b08cd07ae4198b61135e27642518b0f0de618c466041d79aea09d2084c04b00e22f64280801709fa1d3c0eb8647150a04243ce41d7809601c40c781a712b61d3c4ed80d312e60d844ce874f03ae20bc41888fd1cca0c2c3af83450b0208b20ebc2870d41034e069891b12a20b644b6410983d607a46ba8277031901f61a2895480e3140c5ec404b805e012c476802f0c8e075c552804b005e042401781d700fa191c3ab874f00e2029c30d818f06c22cdc03489db15f224044b9899d106233ac4ad41d780fa012c01787570e9e1ad40eb80d5175201a41b08873121a23f457c89da83af01f4025802f0c8e1d3c5428df10f3904262838bd880e31d5c038407d805e012c476804b1c9200bc3238da1005e1d5c5d48071895a272c1998986809701f4724804b005e191c3ab874f00e2005c0eb81a702122b9c6ba82210319075e4ad8b3706c2276c4df8b8f133a075c492830b00c2071c3fe882513ae08644c440718e9e012c03e802f0eae01c42828a9c80e301c449289bf13a226741a6895a80fb01f43a78e5500961d5c4ed895b137e2494030899d1daa262203ec3ed0f32012c01787570e9e2ea403e89da87db2a14017407d8a322624181895a809700bc32380a717b2012c245807d08c2390c285840f07ca08c4006407d809601f43a7802f014e191c24587570ac614b46f0852080fb00bc053864707da10c4012807d141200322b1cbc10096122c0178647014e1d5c3a785219d420ac417a8518891700bc5ec86470e8a029c3ab874f0b5214142d88799002e08c40068431163e14b2218c43107d9012e0178bd90c8e1d1405387570e9e002402585a90a0a16c43cc8b1f0a5a121c1f58e42809700bc2b182b1009614843ab8973131200bc3a780a713b2122c2b5c9db121a159e47e8e5500d212a2245c34b0e7a122a2b1c74f005e029c32387450f3a1d5c17a837b175e14664ec89db00d225cc4eb89891dea1ae43db44ad935e274c4e889d7162a2762199c9ad0f8a2714318833289172fa44eb433393960ccc4b88d1d1691115e390873d160625e21f6c3ed1d7619f21f6c48b0dc632240198e9c87ab002c4ec43b38e3e1cf44b7897f168626021c0c73f0d76345a1bfc73f0bfe255449a8cdb068a1afa17cc637076a0be21acc28705ae1cf40dd432b85ae285418585cf12010be634182f885c31bac2f142a78d022aac5b2426f8e9626aa0ecc96512aa259c4ae847312c107264258d088327064c48f8eb71231064e0c982db05b224ea0c9c95505ba24d20a0c069138e1cec74940ad815a27b207bc9670f262582056c0ad1391034e3c88d7d12a902b649789e31b722592039c92d13c227ac6f7896280bb109c6e1400b905a190c4ea8789001601cc41687510e2a30f4056836900ba19444d7895b1312274c32986230dce1cd44a0892502d20b6c00882890b8a1cec61887f1100e22fc459882103b2065c72d8cb7160209bc1d987a4815b072400587890e8e1d3c41686530e2a2b540a083270f1e1ddc157851901ee34fc1638af5015a034a005c751001626fc41686431c2e064c02e882d0c862d6a0eac7350512205a0c9c789039230f43a7882d0c86194c31187150325072615380730ea2050441686430e2a1d3470a8c6e82831e246094073937e002e02e882d0ca2194c38a80730016049209ec917076a2faa092c4c914c5002e09e800b03aa20b4328865300321e240a08b510a0e2ac42b181250ee504f6416865300161d44311874d0c861c5470a84c900d2382c02e8073171e223c45f8d0d121a1d3c60e89730392275c1bf896280e720b4321800b1c160754264806900ba194c31187150f121d443a683270f1e38543bb82b10a5e1d1c02984ef09aa21fc52587f11be63432005c1d509921d3c41686530e2a1e243a3813d01ee002c039832715aa0abc4c980b11d3601f2039c13d0e9a1d443c4874709de01743a7882d0ca2190c38a8073001604f441686430e2a1d3470a87510f121d1c264806900ba) (ReplayFast.packedGroup 6 0x9c3548d768ee70a341458a1083cf06040f3476f82920cac4a4437f92aa258c4a88e4b06fd15d633985748db705a44a045398e5a1a0c69541d594ee075226bc95b10f6018417b81c7104220a441b8855110e2ef417584d509ae144428a81f303ee14e21e9c6730db50cde1e9891905aa25420d5c2030ede00dc01981ab1d4a0cdc1cf8c708edf317410144fb85b613ea1d8c53b07611db61da86791c0222e45fd474b9cca27644c489db13a6256c34180451ab224044a088b70c6637d239bc647154909ae72489d31282275c4b98a530c86323c724862313aa385c396826b12b6074c223898911660d5c5258cbb058508762818b790e9216b43298019043a256c4ce811f13a6140c3a4862302b22502399c9b5127a26640ac89568e2b14ec00147139a461d82382c7971879034606882f28e0700bc05387570096239a10ec0770a0630f420887951551047e5ff89d2809f1e6c108838b071204fc13c8028800f0c645418357154e0b0c00382f30496055c10e87d0800f013c08f8006809f013c08f80088e031b3452e46fd8afa0d243c146f98616314237bc4f117710d0e27e8a9c837b13f454041478d7e140c0de412b8bee2a2c0c2817d08ed02ee1a1812b06e5023e47780710a0630f403b8d5b1116006405d822708222d140478029070a051c3c58e568de706b437146eb85860b1c0918d988dc70b0c16386df8246024a35fc501184d1a1631884a3198623dc37b86c30f8e1a121ffc2dd00221ec41ff8c5f1a611a9e2ab872716511a963248a508d3f3894557469d9cd22e7c1bc46058a1229d22dec5030e9112de503802e857f1cfc3938605057d120e25b8035090616f2343c1990b1105660ac8a12812306b404846818d860d1c3c0467d8af2349a001ca69000630ca03ac8ab151501ae03a87b90bea0f3c1e3806b005105ee6ac8a7f089101ae0bd806a87ef19cc35c857314de2c4438b8dfe87e70fcc1fb84d08ceb292426a429b8e6a0a6a0ddc2cd0375187e3978e788c271d6c72845f180d2343a2f3cdd10c3d09c626482708a871cdc2a144bd919612f213bc73104ed11ae2e2846a82a31cf40a845bf9c163b0a2d4ce0b181d162639e8b2484771ccc11d44738d7211ca2c1c2d7184116063988bba8aeb18b467145638e7a1c4a2b0c2d91a65155e39f8a268a671ccc5c844d38e5e2d6206bc72f1a41033e3988938801b033c006406b80d60032026c04d001900ee01d800c8013002406b4007800e035a049c0070125025e0038096897b252449689b713fa2b0c4d2433580d2271c4c38a0d0669127e49e82dd16090d06491892718a224ca07ac0f5133d0c6e498891f122e311c48e42e5939e249464e806112b5097e08589ae848721e44ec4141897a16245b941138e62256a036c11311ca050434986990cde232c3aa806d13fe0b944fa89091d8101b6349875500da3a0a115c77f1d563a220a0c6930d32044c03687530cde323c472875513b6232c0a087170e62134a0a0ce171c81044e34c89db00d21a643a9806d0d361a4c337811312ce25744b18cdb126a256429d8d930e760f64316890311f60ce45b08a611a261bc43bf895504b215cc6c5822a822701b43a986990d2619bc089810b0c9a050412f8243126227940308c9d09de238212fc069037e27844a483ed125a364c03082db12023274441882509de136403983a7112217e44d2815b1a65090e3a986990d261cec35d8daf048612fc3aa898a848719345158341183a174c697877e828301b434987550281044e034875300da1a74455869b0d2619bc46581131396271c0a089c1127e26b435d8c6714de266c4e18799027e0c6c6f541138d26232c03482430d321d4c3378533093e155c29d8d93120623ec5b08a6113aa27644a086bb0572319c378825f0226269477c892c82271cec0758daf07b21dfc08983548aaf27944a189e1124e1aec2838c671122267a24fc66f0d261a643a9853300c2127c64e89ce893f232c27784f5112226ec4db893d093e2662299c0690ba61d744ec88fb14c2307443c45218f32320a28cc7531839090e349869900da1d5412144d392ce257466d895712be15cc6d38b10893f1aec633407d80fa2542245c9d50c5a250205bc0750a0602da23bc56119e9118619d8de2886325cc1a2899c80db1d54455806d182a01b445586990d2617c424f84fd081f1e743a243a18d7627621cdc9450ae6250a036c6990ea61a74455869b0d2619bc615849f0e9231f43a284ef074208445208799056201b465a840f1c160e6a207ce0b132e27fc4a789331d5a260414782e50a650e864ed8c2b0e8a1e7451588cb0e92141c03483a1196a01b415882f5128227544ec8af704d226721d0c8cb1c2e01a459b89bf074214ec70389e51286262c4cf86bb156d0fb670389c687431d741ec8901120e331441887b518f61aec4c8897b1ac225221cdc5d3183a1e841cd8ec31a5e350a123c391048e0e2a1cdc0691a8a174c5654383910620942698c5f16550df63de825f17950cce6ea83319b2e0ac2123c2471bb50c8e03b801908220c8c57683cf11162b3c159432398e6140c5a281190d0e025a18ec535149907463148199100e20bc45f890d03a204440cb84770741039e168828701cd06f60de83cd0ee21ee403a84ec81cf05a4073427795660a8a073c0e706162f7a13ac30b16ca)) (q (ReplayFast.packedGroup 6 0x2702065c8fd1426004c2ec811f0ea623f45b28a130cde20e419f844903de00ac00985d9023e00c455f836901961764411873105120a6416f8a350506144c39d8c2e819700ac32980cb0f2a296a065c8fd15262d92018c75b0c861b4c64a866d0ea60e8c5e6848708a61c2c3ca85d311de0faa016c369104623f41818289099230940e38c510ea6208c47e83030eb628d44ee80d50681004e01586e711fa2d9441c833f157e038450984510cde1cc4144820d10460c0c3ad802d04120a943e1815b119e1a4432c811f1942004c26484cd005e2db41f6401391fa284c01586e70e620a2441c833f041a2d942288abf01c2208c01687c3119e1a4432c811f0cde08240ad8ca1089219843ff814b02de06e401088991c2e23f45b28839067e2afc0708a1308a21cc41448013111e16342898550805b00ac47e8a130cde2d941b4829905ae00b4018893f0326251c2818b76806323f45b28a130cde00ac01682d905961d6c32980cb01aa00c42de897080631b5c2de89c50ba600c401740cb924624ac2eb8bf2805b0b641658369104623f4181875b05121324612802d019636944948795168d032e06a85d313d237f4017810b0063282c6438791073e3132016c2d706d20a640c98947020e2512015c8fd16ca20e419f8abf01c2284c22884490e620a24106882306060f9c01f87c30f761ffc40a87e9005a276450a802b170a0b5c16c8941026e274c74889248057052c0b78b6501c20cfc4ec80cf188e00c4424802b0d862984065851115d500b647e8a1316ca114441c833f157e03843988289041a0c0c411844907ce1efc3eb87c30ffe00fc33784c900ce0b64104815b029612a4475802d13a6073470b44a99d4e05ba1f3c731054a0aa416b814b13b21f0c50a83e688bb3674329827b0a06140473044238a26223a205c4e309ba0712203c5f504521ac21f3c7ff02dd0f966bf8eeb05890f665ae88051a61081610280910c8a108a1bdc4310f01024642c837b01210f06341875d11f6298448088830efe1e0c12086c1021a283c43883c108860ebc21643c19a2a136401f8cd886f71e34302833182360c9c20f82af184600cc6ed409181221914102c06d0a51024603682ab0a52081403682ab00d2024448688fd13b2274c4ed8683095109766f481e081231d24284825d0d6a1864203840b01221d4c1b08c1d0eaa1fb43c1425d8a320972102ccc700da0aac29488ed0e8a0054102875713120cc42b889db0ace243450b89730de607844788ddd1bd20dec5e082c707ce0abc69f88bb06ce14b2198c529198e15ac12ec77f0f0a0d8419c81e0840b01b429488ed1c1e395466380690f4230742e989db137e1d7448088fb1106298426a877f00a60d8437988f080db193412e86bd00da0f641028521183a174c4ed80691b66068648688fd0341081635e833107b219346ea825d00da331c03483e514ca0f042e98c1d06c2050c3bf8407121a3a5c47e820487b3193419886bd1baa09740368cc7005e1d5c1f28a6513120f040a184071d2e276c1b0806912e604dc1a583d88783193467e8185078218fc048845d0d610cc612e806d02161af40348331005e1d5c4c4882d13b6276439189bf12b6250449289d706060b6c0308dec866326fc12e806d02160cc435e83e51c1e276c4ec89d70ce60b921f2c79919550cc612e89db04ba1af419887990ba601b40858069183a36cc487890d110623f40568b5313b10cc6326874480db01b412e89da80db1d4c35e84fb0c9a37541f2806d0bee17d40c2833087cb19346ea8a650dba050c1f284070d3618fa36ec64d19fa06142048a65078218fc048840b1c4a1b7462543c18c9a3754198c3cb07820844198802889f71af432680690ece23b43a287991c1e1d544c489bf12b6250449284fb139d20b60e9882d19551d9e3aa89890c9a1d1470b882c834306844ec46bd8c9a097421146ab8eaa2622211c7450d7a1d22197cd4712b509763a8864d05560cbc4c4810b04ba1934645432f8c9a1aac211832f055e193444383c10bea19343b38744910f1934355817d08460cbc198487980ee0712439ca6b1945214642889888d371a6c4558211066121461818042907b31446b88c32905b1e640e946e598221b922c5c0370066162a414cb230aad209e4ad897312820d644ce438989160d7a0fcc799168d05160fc83b882371e3419383890722046c6588144815302a442847a591da0c8a20cc4f50f49024620c8e7507ca37a46bf82c3058a024401c480f8a0228623f2c9af13b626fc2d2cb8113a502a616e80110c6e04d427b84a30fca21b445480a9194616940298b088f6f17e40a98c708f63269c4dc89ed0b4a24ba3d2c06102751e6e41e88528f270c9c157435b8a62352210dc21b083e0d6c61144118a6a1d742b98d35120908b628184110459039e39689a51c1625ec4a980e68f2318f42fa478f8ce631e23c4ca3d08591d062518d6a8d3f1ae45ab441f864e091c15741c5856606140e282b0883b019c0008e1a879b0f343268501083e1074240869e83af1d2432b875303ad15a663885f90bea054c37d8b6684fb09f4196c565065a15a213ec27d0f720ad603c832f09d617cc15a427d8f1209f427285fb055a1d0213ec78900f20f3c41f827d00511e2627583cf107e0ac22b4c565030a0ad42b281850ad21ee427185fa8d53) (ReplayFast.packedGroup 6 0x31c6354363821e0d8a2e0c8df162116d643b8ce88af7072c4f643c99ba2140400583c91ba5018e0a38c1d00c636ca097c7190e2e128c62189d513ae1c04097456d993e2502097c133025e31922b2c0770aca1dd46fd456b894638322b3c1990951154664285138e6a2552288c63d0319018e4888b610dde018c4e844cd806e00cc75244a78e2e1dfa1e6c9670e6a11221a0c9470e6a24d2199c9d3133a250469d89d6856b09a42b64225894634f458841db93a2244c45489d9030324944ce8a7d135d05de0348211079e17e415684ea828f076c2538623084201a40a382b502fa0f3c1e3883f06662a2a0a3c1db094e188c034814702ee140452a8cf90ee20d020bbc1db028e05dc2778bf282ef01a42538623174214444c481db028e12e47578717044a002c0bb8699198e2d7448a87b51c32244c454874f183a0f320bbc5111312133403484a70c462e840ed814709720894757800b0e2e1d343a787690bee17d46638c1d030205dc1e783c70efe00a448989151d6222a43da84e71c3213bc1e6c3cd0a263a844c745138c562762288c751094d13360ed8b47028d0f3660e8ade844b12e44ce4147894e188c1558069094e188c5d0800b03b61c5c0a38015079a12bc112874d198e1d3c2458c1d0efe24543da87510637262419f8cf70635122e266893a828f129c00589d9096601a425381db001627642458147135d076e0ed84a689f713ec31988f489f7253431489fc83b701a400589d3102614040ed44c3999a2502253c18d098630ac25a44698d6a321a220c1351816167c220846909ee287c25344e99d5e239400b8a3f168d138e26e89408987204c4ed84c300d21cc4280894112b6014426ec9af0c5e2752261c4c3128113364cc86371351130e0348501097726bc31b89d8896718dc4a044af9366251431b89ee895334dc59186a0844b24d44ab863712cd079e11281e68047008c3878221147512060c18bd91c7a2d7a232c47108d21002206c64b1b690cb65988e3a82fb05f415ac069065a1ee415a806882fb01a419684e509d601e454585fb030a05f415680291cee1ddc2328c490e0e10342da8481097511de2f984ea877b110c1de445d823e1d72211c4231339115635d8aa319010e2643b88fd00d2174c5a9875d0ec2147428d868b0d12037c1cc84710f510dc6472806c86130c241b8419d97b62752083c38913b102160cc87a100d2041c4e789af12b6249429d857d050e13d403080110fbe1354042819d10fd114e1e089f281cb039402f867487430e844ea445191262404487851d0a36161c76c444993ee002c4fc443985a21a9a1c0c34503771aec4a0819905a20e042e08780805b00b40dd40e781ce27ca211c9db02a2256a20ec9490292251a1d0c3a1057f06643bf890f106223043048bc70c1e1c9c4d7892505aa162404382bf06a2021429b41798d6a05e220cc6490d5e2a2a1acc95b128226744ed835912e510464ab89bd127a26641ac896e837725844bc8e671346251c0dd89f881cf258c4a480e713fd0fb616382c314861b7a11dc97512f225dc49b823b12dd0f9e61c82b0878314ec25f8683150e1d7447d8a6110aa2c5c1e0851c874718f46da437785ea38121a0c5fd03021592171c53517921d8428d851d042e111406f8cec85071474171878284270ddc4df420d8ba61e84707886713b626fc1438b4f13a50826009890c83f71f944ec41758d06104207ac37b121a23f4009846702ea03d450a802c82eb05d43ae41f18bf20e7c51c41ef900226d20e6c80113a5071e338841882ff01dc6ad817f09fd06fe00c850314ea08b20b7c06109ea2b72079c4bf1b3d002615782b105860b140a981b318a63b2412582f30eae03cc004414b8d2633ec36987530cda115421c8c94820f15ec4e740e18bea17dc1e78177030211dc01440d5916623ec2f18d410ebd033e03b888b1a22281c2748d29098500b64e2853b13bd00ae385870d0c36186425784b31d1a35440d84013802626740168c8f0055032e27e86a480630a6419b8937059e245a016c9d1005a00c400981cf133900c647e873106061d842978d5908a219bc5d98a5f005a1b9c015801310460a2408f86590062268c4ef879719da0854154805309d601bc3a2403191fa356408f86590e620c0c3b084511766297c016802b0026084c018899f0f861eac3cb88150fb2032c0ad816908ba250a065c4c91072208c181873105122e14154841d05b62e4c4a1403191fa35643a9811e805b27444ec83030e6223f452f8bd719fe273a015c8fd06061cc4015802f005a00c44df80cb184a033c4f78bd70ea627b2067c79718b227a2065c02b11fa176401883030eb61d4c4154031805a00ac01788fd00623af43cc87450c862762018c02d0f3200ac0178c5913a500ae015802d80262672015c8fd0eb600c447e802b1df21e6414c8c5913a63af43d089d9194a1304531402b8026208c47e8303051200ac01689c113be267c06587991df2249c00f8b471285032e3ad80318ba62cd2016c9bf11fa0c0c628402b91fa0c0c398875b0056271c4f083ed037e1d9470b86790d1a1a3c41c882306060a2470881f10b92177461f81fb0602341a015c73105121cec2e287a1111d004e41c88fd0e620a24509833f16ca19bc2248abf03de00ac00985d9023e00b401880cb138e00bc39d85c50846))) (q (q (ReplayFast.packedGroup 6 0x17fc0538ba9007218f405f874d0e9e1d44663808f0de623c473b86eb0c2a0e941d384e107861d1c53a883f0f160abc0ad82b713b102fe0318511007301ac0318ba9013a029c03485bd0e921d1437984fd017e1e7460a8039018e23c45458c1f02ed031e03484df02ee063201cc6f31752029c210806905620abc2708e77074a1bac1f481af0c4237a401c8ddb02320e1a05fc09d00d21d2427e84ef00c616f405387170e9a1d3c1558cc7183a076c3bf4063813a10840348717017e16f43a4874509de13f4063800b0e9a1d3c3a882ab0ed6331c60e89891d560ac44ec891309c222a40be89d3180619c403140c780d6027405f874500d21d2427e85bd031a37540638c2b18a6342c3ce8d991d92305419682b11516118c0bb40c780d6027405f874900d213f40c68dd50b7a1084529840d0832009403c8d0b05620c7c53881011312043c063412793fe27ac49689491c662692087c5710a5a3072063c0690e9213f42de8717124a27444ce89db1c66250205fc0bf018e19240c640c7821e02fc035809d028e01a40638a070ea61d5c02a8cc70462276c4eb85711cd214942538c2b0bda0de42758911024e2e7c6f48b6113b230344e886731cee2c44049814d136d031e08780bf013a051c03484c9031a17646158941018e11d46638c8d0cb2273c0b8814113761aec4db414180d20e644928141094627620b8c39508861e241de40c7821e02fc034809d031a0e6460e84a7139e275448788c100d602740a387190e2e18240c782c3058e1bac37183391d920ac417a82f1018e2622087c0bf031a02740348399185601a427e809d16fa01ac6e48891017e108432b81d7038a2e2401382eb030a170c3ac82af18fa0f1c205821f1cee19b4608810f0dca12141b18379192d02fe03483e3013a01ac0348171017e06fa0b8c74f183a1d444c4800b0e9a331c035809d028e1c6438b812f1d56243c48988c1115227444ec89d50c12063c16386eb0dc63b24158876b0e8e13bc0c0412f80161e4c3c6811b03be086a04ec4b5080226bc0978171096a002c3a8874f013a01ac60e895b0e6a05cc4e989d913a229d4277878d00161d34663814700d21c5c3bf84a31222244c5b088a916221bd42d1866f04b204a41c88a7906520f3c51285fb02a61b8a0b9c73513121c5c75589150f6a27444ce89d30c9e0c6a097c171096a1d444c4800b0e9a331c3a7809d028e01a438b8ba1055630744ad8eab121e244448a88c116c21ed44e8899d1c3227640978cf719221454493417180d62ea425a874d0e9e1d440b88989013a1c5c0b98917068224d44a289430c7a1e6c155893a82e712d43a6874f0ea205c44c4800b198e1d6c04e8a2d0bb218f415582e907a905c62ff89890016331c3ad80690e2e13f4448878b17422f6452b8551079a0d0411c81d916ba316c684409d896a01a461e85030e2e002c3a6874f0ea229d43c589d9198e30744c4877f122a1ed40bf80758ada256a035c0690e2e01d40b8800b0e9a331c0db809d00d60dea04ec503064634442b2874680d724445b0890d1072243c460883102e2002c04e806900ea06dc3a889890e9a331c4ec819502e601ac51641b78f1a30f2035c0690a06295c31e876900d6139a0cac07502ff01a47578a2c82e3027403a8069096a140c067409d80ea01a404e84b502fe0c8a04ec0690f1630f203ac1b713a2100404e8069036e274427e8717031a12d40658b7d112227641bd837f0d7601d431e89d4813b01a40db89d109fa26bc4b98925028e1c744878915101220c443487b50802276c0c684b50e5a1cc461580cb16fa22444a08c5513b22e244ce801104d2021c10383451a620dcc6d881910d4205c404e81950ff611943e3440180d20f8e27e8a7286ff01a427e8cc701962a740d141b78b1a1c5c4928973135e13dc1bf84b5145a002c3a6874f0ea217644ec89d7183a128c58b8adf121e12e40db894086ff26bc4b9858d028e01a4264871b0e2e0a641bf89db00161d343a7875113b2275c6638c1d139e26242518425162e2d2448686710cee21dc39c8ce900410dfe4d78973124a1634034875b06fe06344ce8c2b17ee0d144a083e313aa01444ec80a91b950f8e4ce83450e3a1a1c2b38be107371d4c4e7437f896a11c40c689d118561cb449289af13b2250427b84a3036e22944878d6b139e1d4c3ab8cc7142e26220dbc01105aa051c03484c90e3a1c5c41888691182021c651840108ca0e5422183bd10ae217c43787c707c61b1c2164173966e051c38e871706fe06dc61a8173162226343318a7b0a55050627b8ca310ca21ac53088a71ad60502175c1851a010ba60a3806909921c6c38b82eb123e26644d3899f1342004427b8573084a128c58b890f121a21a443b88c917c633a471782e885d7051c03484c90e2e2d741348911122a2d843da8b1b0dea342439c82eb18d227b2175c4450e2e2d7448688c910720cfc38e8e2f0cc60bac17d8020856f262415b89b9127a26d44d889991dc211ca15bc2b7125226841ec8944856f0adc48b839b1296250c49d84f7162e2a842b542b789460adc48f8c85134e13dc651867111c631e22e4ce7718a63662289c18d081a2502238c1cf03190e66281887884732624751833f0a25053e27b8180818f051c38e87190e2e243c48688c11072182430382eb05da11c41cc8239029e) (ReplayFast.packedGroup 6 0x13d40bf8a850e8a38543118e17027601840ea417f8e9e273c60c85d9097e298a09dc4f5097e01a42ec896513ce2a3c07b8895027622cc14b805f02fd0656334866b084e10a421281f503ee07cc0ca87f110fe069450f853d053906965ea8a0f0afa082a0cac29705ce1e8c3c3857d141d05fe46387f10cd219ac14a8429084a07cc50d417d87ae276a0bdc8c70fe2145c34f41778eae05b4102874a82e7243443b890f110614f426a80dd0a3905c637e8241141d05b63a9804a82bb2a643e3869482731b2c09c4153885606f20a6ca9517e60dc20a4c5090e91051e39f8625117e236c3068bc708d60f820a0c73f0c4a171444787cf1672205c25288bf11b62334119839310322f1c23582670281051612582fe81c7054c0d940598a820e2a026c66f0f2100963ad8571007614640a2814700b2307403f87570c7a3b14071895b0e8a37543a48c2b00da142c01287910bf2101c68d84630a5a354c0268d53086a3594310803315722c72012c07f0c7a1d2428587450eae00941b3845f148100962858dd50a5a33f40c28a41004a0f146a9804d809a0f9c1c287ae81c7051460e8757131201fc28c814713b2275c009890d192625cc5d48145183a1d5c4c4801311b6016428c89d7028e2764339894100da038c4d7405980b2051e0a280690a32275c01d875b183a143403f8757014e26244ad83030512073c415811f00961c0c4e98901120623ec4a0871f0ef61de44df8169116e2094466883713a2363c0bd8669060217a41548579007e07dc221839505dd051628c89d70076051c0a2879707522e4c71681cf12822b644ea826b13a622f46364145828e146401d875b0ae2307402c88e50eae05143a48dd509d2281c60a8a8b029239dc26f84e10452288c5bf852d14e2080401a80330c420fbc0d88b1c82930ac41598c1f08ed051631e814480b3146402c4147983a256c28c89d70076051c72489d9021219cc47289af0eae26240098d59121a324c4b98ba913aa18ac1df4147828e119a02cc05913a5051e4a0895b0e6214644eb803b0026074c46d8e1713a223bc71689af0f1e276209bce4903a5016660e846705be27640a489d5183a03b44a08633198e275c341875b13a21d2c2bc87c900b2236c4df8c7911de26ba071cc7913a102f620b84ec807700ec60e405b9ba226fa01dc147133a1d6c3ce8757131200ec4b9836100b6194c05e80a712b6004c417890d1aae199c0c786b5014637e40d289d6817b051c3ad879d00b6194c01d89730eae26244ce802f0b7a038c4ad8013109602f44e840e380b6051c3ad879d0ca600bc2de81b900760d843ab8989133a374428980171c9a1d4c4eb811f034a166202dc757131200ec4b9828f06c2267419f81470eb61e744a082d100b6029c01789d5140e06645ca8589106221343a986c51dc900ee01d8cfe80b712244ad403b81c625044ce875713120cfc17e857100b601540178e1713aa16f43628d05121e243446088fd00262c1c4ad89d311ca37544d78d0b18a618bc6cc815d03821b1c4e8803b0af214da02dc0e3128226743ab8989067e051c3ad879d0c86029c4ad805b00260b5c2de884b03862742071c0e3175201fa071c1470eb61e744ce875713120cfc17e87530ca616f46e8801713ae04dc4ea8d05121a23f40098b0701c504de3298ae70dfe1cda071c95b1b6a274a02dc069128226743ab89891dda0cfc0e98723137e27444ad8137184a15e42bb801305ae2144389824d1202212c23d80e300b6165c0fa81f711060eaa0a5c0390add051e3a2857113a230740a389d9029619cc34189d713a618f43aa80548297276460e8623133a1d6c2b886d91312015432386450c7a25044d7818d04d22ed20a3cc1d0ae2190c0a2c75700a9050635b8b4b1b0e12840a286f0825b1e546038dc91486359a08ec72d0d0609a462b41158e5a1522087cd710ec1034657489090f7902ce0c18bf30202005c05982b2812b1e5447286bc810719244078051194222c40418759013a014465088b1030e089c110809506ba034204ac64917460252080c1830c9e07a40f6824505020aba063c6370ce218e446240bf9c72275a04ec9cd0bed020e31d814a80f70b542ab406b80d200941e786a900f613aa02ecce918ee04c201cc06b0016276401c806b0e9a02fc041805d134d020e035875113120cfc087405d818e01ac01c806911ca1d343a88989017e0404280800b0e9e28b404e8cc7028e1c6c38b891f133e268c4d08429084a19c42b9808306fa1dfc571834f121a09942da805c820301a428088e5017e002c516809d0abe2e84080841309c9020e338871b0e2e26843c0837d0ae62434488891515c621dc4648b6104ca33a451b86ef0f7e305c0fb87a7025a03140418114821f031c03480390a022394035874d0ea2262405f800b0e9e28b404e8cc7028e1c5c5ae826912222d8437a84950202043c69d892b13be072c4f4410f93c615ec49741018f16157c5be811c818f00e403488e500d61d343a78751145a374414c8989017e002c66383f1028e132438e8717128e250c4a5893b0ce210a42128b5d067e243c48688b7107223247178a3703ee30fc17682fb02da00842f2885d077102fe034850114e90276034888b0e8e01dc6b68ac509fd01ae034803911ca0632031c673044900e60a3842100d21c5c035809d00c6)) (q (ReplayFast.packedGroup 6 0x67e2b983690eb615143978299014e0ecc09b818b0f0607140cf890511522c9c4b787550f65067e400819e838b15cc25f85450e5e0d6c4bf888308a1067e2a2872f0eb61d843ae8217136a25e427880f30a45062e2a2872f121e2434489888311fa22a41ad8b2703dd04de6638b4108b9040e07784c90eae26240c58137008e27442a2819f020625bc37b897e833f38b40174137831613243ab898901de27442a2872f121a23f4009875d0d06067c4a885af0e7a04da0cfc02f014e27620c5c4c90eae2624017804713a215144da818b121a244c00988a912c2029c4fb8025164d062e4bc87571312040e012858681df011c4d789d313a215140238103139e03bc480888309e22c644e880470206273c3ab8b37033e00ec3c14103833e151439784bf0ae6329c0e284f10a6621fc534888310aa228c480851d0b3e1d743b0818b0206085c7058236838b25bc69b8998831717fc2a28801170607140c5897e838b15cc25f873d17ba34dc46a899910fe14ca0cfc545121a23f40778051139d062e05381c281df1cbc2648761005e1d5c77680a7031501462a2872f121a23f422e86590ec21d7410b8913115221dc25f85730a36147422280df00a2036e4da8b2719d901462a2890f110614cc4d7404793a2151439784c901de00bc70589cf0ae6074470f81d1038a274402880ef033e1b9c264802f139e15cc25f8e0b07e21514397898903aa240447d890514c22154454877f0f060904653851b0a3a254c23a810d0b8a283c3f987eb008e032400e80db02ba16820eac1c513a2151439781cc83a303bc4e880511c42067a0e6c75508b907164e8805101de067c0e789d101de151408581c48397167c09a8714838b1324707802f139e15cc5698c090eaa16a20e1c95116ca25b20e0c5c506160c444b6893b050e0b340b4888f03a1067e264802f139e15cc705875b0a8a1cbc03682050b561a5c14381c10132276420e82cd03861aec0cc85670c2612443bf85890d161a24189891306a20d4c61b8c17033d070e397845283831d6c2d582870ae612fc70585451c2600c4279806118fe150c12d8c9d008621fc53485dd042a0c4c53088a3038227da077c1c500a21d6c264802506c2070c07782050eaa1d2a0e1c361038a070c02884c90e5e029c72281d31c1e26243ab82e5038f1d5408f41c58386014426481cf00d9070e02889d10eb613242a281c3040a0d620e1c75b0a8a029c1ac4051838607141b089d1038e1d5c4e7857300a2072c3aa80ef93a2151407741cb86c2274426481c70eae273c2b981c30532014432a875b0a8a1cbc6ce827b0f2e39142778b3b0d6a1dfc487890d110608320e2c6d70389071e4c481c3002624340128b3c8387014426489d1038600bc3ab8989004a071c053895a838f27644b989d30b0e1a0c6a541c380a227444e78573038639241b081c70efe331c3aa8573167a26220e3c90d11fa07344ec41c3939e1b5c32a89d10a8a1d6c0e3874503861e720e3c573123225444aa826d165d070e4e889cf00a21954053874909de267470584bf0a8a27544b98d37121a2f6c07e405193a213242a2872f0216070c72481c5038e01444e785730396246c4a884f3026a0ddc59f4051805e01444ad41cb821615142b98d37121a244c47e88a918a22cbc17a8e051231071e724899c838b07144e841c38eb6070c3ce81a8838b26741a689248387042c32a89d1099215140a684ef004a0d840e2802f0f42070c697895b177e16fa0e1c361038627620e2c1c513b2070c4ad41c59c0a2d7c1e58210838725cc5e28925050e151439782cf0706010c452890f174a0c440e0c241083506fe1838c448377243c488888311822d840cac1c1111a0ec20becb61198e30b20b7c925135e250431b82b4820b276c005878b02fa30640828369027206540b781bb0abe13f427284e70cf6116c24141bb8f1616340dd8ae10e8d06ee4ad898918321e2c005874d198e06ec0df8b4718b2385c6b3815b124a0f644a041bf8f161d343a789cf0016331c0e1890f037e26fa0e1c33f16ba274c70b89d708e62a144a041bf8e9a22dc74289d283771e2c3a6874f0016331c034898906d21d1431187a106c20dec4878973051e1fcc65f8989067e2d1c62c81bb13a9065609c810513b605f40ca874f139e262414c8c1900160f8c03487a103661d3474f84ef00d20cfc4df89d7135e135c49241b38c9e18f470b8044832b276c0be878b02de1fe44e9874d137e1d3c4e78c19097e26bc3188194834b01a414c8a890c8e115a0cac9d7135e249465f81c6827b04f449e416f87aa276a09cc75113b503de4b280f7156a1e02082c9db0ea2276c4ce874f020a323c3d0410593b605f44c4899d027606543a68c190f1616340058a750e8a323c277862300d2274c0fc863d1c2e26bc4ad89d713b221ec49289bf12822754008806105b6173459c857f0fe20f7c3f088bf104205bc05286c71952041409c419593a622443c5800b03f2107c2d9813f0f720c5a09dc74f0e9a04ec647889108120c9c3d0862309de05fe2ec89af197e2c844df413b8f161fe44c489bf183224943a789cf097e01a42ec800b0e9a331c3c5813b1376255c4dc87e30512171c0bf893d12161ba20bfc4bf150a1d1c4db84ef0e7615fc3e7890d119a065209dc74f139e12fc03485d900161d34663878b076a) (q (ReplayFast.packedGroup 6 0x333c3e3403f9c0a0022011c4bf120223ec482888310aa22a426a851d165e151c01f8064800727442a2872f133a02344e785731b0612fc02684c9004601442ec800316ca0c2c48088fb0922220c530885504821bf428d851d08ea1f2c3e0885b0fde03bc153810309b1000e32485450e5e15cc6c189890dce02b4486891311522cbc2c78002815b1dfc3aa8d9080a3008c4e8899d011a273c2b9804d0a8a03045cb896112c6035c1878115061a287c05686230ca2255c028859b02e102b62b980ad015e1b340b840d79202241444188a90a662cbc4ab85ad1231030601189d10a8a1cbc4ce808d139e15cc6c18989097e01345b2830b14da240447d84910eaa220c53081570ca205244968bc3125d008e4e885450e5e267404689cf0ae6360c4c484bf009a1b9c2ff8643004602b405782410dfa256c5b288fb0eaa215446a811f0a36199421484270ee62872057c5730a8a2434489805111fa22a40a48b651a9902b62b985450e5e1dfc248891300a20c2c45481491a99008e0268643004227442a2808d139e15cc25f8ea100461ad43bf8d2f09de1272011c04d0c8600842648ec71b2a06b43db839f080a0f44011810b030e383c650866f05c90236026802113a2151439784c9005e1d5c053898903a63bcc234816c80e7298442a87830efe090428d851d021a11d41aa404d93a213242a2802501820134017847f00e6243c486808d110623f44ec80d7015e042c3aa80ac80e7274401280c1009a11fc264802f0f42385c2a28db30efe336c0398c250d5501ce264802f1202241444188a913b22c9c35d89b7021601ca057c91311522342046c4c9009a00bc3d08e17018227442a2872f1312074c5f9864f09de34ba026c0c1004a00844e8872f09921d6c06f808d015e01b431e881104060b043a2879d154e27644c4804d03a502be04680210182037c3ad874b06ae1e740578744811b0234057c9d10c8a18f426480210eb6151406080df0e961d5c3d0881103f502363ad840f00421d6c26480c101be1d24277808d00da23b40bb89d91d0e0b92046c021099227440608545004a037c16181ad0e9213bc397850b13b201340e98989154e0f942a580af07d202340bc861881bf1d6c0d38a850f3a0b0c32381a7091e37a2060c02101822ea44e8875b0992151439782051022037c487890d110623f43ae876105ea0ac402982710ea639b206fc4c90eb6081440880c1004200944e885450e5e276406f804d0f061dfc19c86b5198e0b1416183e5035a1d4c2a589cf0b0a10dc1f48493189612540798d6a809b1d6c26485450e5e1c843f289af164e2294451888311fa13443ae83a70099037e40886f30a1629946ee82c506721e0c39087e4818300943ad84c90182081412184c9005e27443ad85450e5e243c48685f111fa043a060cc2b08fd028e4ab80611241011e4f9873b18c100861b084c913a200844e78757131200bc2a2872f008e029c0e98e4900763b5a023c02513a200844e787530eae26242a2872f03423012010c0a3008e27442648545097e0304010863d102234ba010c9d10a8a1cbc060890d11fa1d742b984bf10ee146c2228761042e147406f89131152243c46080a30bb2062c0cf8395004221741dd84f1164e0fd46b589fd05c60fec370419f9c16062c060890f1182220c48689d10ae612fc28680a3008e1d6c26485450e5e134427784f117e625bc4db89bb127a232c35d83890cfd062e060890f1106243425f80a3008e27442a2872f0992067c32485450e5e23f469640c193a215cc25f80a3008e151439780c1031638c426883a7038a21140e785a8838b382c5d587550b7d062e4e880470146030425f85d9099215143978361031619bc3c881c3874e067e40884d0831715cc120877f0f0612fc2a2872f17922f9c47d847510aa147408687c7141e215c3f589730b0e03bc26c84d502070e5422184f1077503be01f80dd019103062b984bf0bb21514397887f14d2220c42a88a31202146c28e875d0ec2030433782f501de1cf4705896f0c7a2c9c2fb897f05c6029c32d81c31d9a1e147248989067222c417940ef842e147406f851b088a1e0c3bf8241021a11d451040a3808e27442a2872f01de040c4e784bf0ae6028c705818b12de25e44bd81c509e21714600862710fe220c5d2859b0d1a1a3c5308855143e1e0c120851d021a283a0c5c9d10ae612fc1b485450e5e062c487890d1226220c47e887711521d7422e87610a361474222865901be085c06d8533136e1f0c2e288430fe6158c1438314831727442b985450e5e161c4c4818b110624040e6418b93a215cc2c389890efe15143aa8157836a14cc71140a393a2040c4e78573097e03bc02385450e5e17fc0cf818b0dce055c48088fb1106298442a851b0842028c08f81c50e7a2f742c3831d0f06090446a84750cca1f2c14987f2838b25bc299897881471e5c3218e490da6028c0e2866f0eaa26242c381d30e3e08ea0e2c70d0cda09e43aa81fc82af1e5c321875d08ba19bc72486d301461c2c28786010362055c336418b833e17fc2b984bf0eb6151439783b3031604dc3bf82410cb207140e8835b12fe21fc5ee88d483a3151439787610eba085c360880109a625e44b08bdd176628820e2c5730eb60ecc3978545097e2404482888311520d6c59389b5078224f45ec84ef0c3d) (ReplayFast.packedGroup 6 0x290c3ca80650006290c3ca89d90a0e224400f80ae8047000c01187991486000c0118799003e1d6c0158085150a14a2042c02b003e0144264845712b636bc4c48757018100b602881248057008c00f8051000613040158337006224d2015c085139e14ec25f8051003e132400180230982115c397802b120222dc4418825011a00b4052892b1b6e2bea052c4bf09922c0c09e816916562492016c53b12c2255c48c89350b9613d40168cd0811b1cbc25f8883116e13243f98e6716060a1c1488957123224d431a8a47005b059c1d8402b803e008c1b4805100061304042802d05be273c29d84bf0dce1e64397845d1b2631443378217011a00ac052896112ae246449a868d09ea00440728840814b1cbc22e86590992115c3e680a516060a1c3f987f10f9e1cac48788b310fe230c41a8111027a2b64131877d165102962648e671b6e33b4227846c811b000c04289cf1b26314410b866f0992007c29d872f08ba196425f802300a21304373879900562e5c56c82630f9a17142e889b5125636dc4a38ced0762113c22588728057190c369802a805b273c29d84bf00a2132422b86e70e5e26245c7802d166a1d846c9896112ae246449a8307060a1a341da801109ea18d43e1846d169e207c2ee88070b2900b65c7898900a2132422b872f120200b441288310fe61ad45c58d73031e180c6c48262810b132400180230f32012e620802e805b240447d882514c2285c5c54023804600b4046839a805b000c02587950dce256c00f80510eb613243978507162632640178e0b15b2039c01689cf0b8a12fc29d81c10ec2104448083b5053d012e4ad801f0eb6000c0258507010a1d5c4e7806501590216001801f12b6012c283875b00ca1d2a025c4c913b2034c042802f0eae26245c78b37002620bc48680a50e7a0aec50b804b1b5d02964bc891b0d0601843fe4085811a273a025c6b5031e366a011c01f0006012c283802312c225444aa807d0e7a02143ca8b131932258c6c88d191269021602884c9198e03da011c01f0eb61324397802313b2331c1b080f48047000c0258507003e047c028875b09921e545898c99005e382c70a843315b200b44e784cf02b2008c29f404b803e0144264800306c202344e7802f0eae012c4c4895b1b5e06946bc401f803e19246bc8002803f132402880a5003e273c06f80db1196021206fc00303f23a440464085939e14ec028875b000625041ac87991486256c4b982cd13aa0d842648085074102964ad800301e618f470b864f0c92188c00f89cf00a21cbc0d98989014a27644928507112226744d786f912062d8448088c1110614ec25f872f128227542c182690d760ce437a82c307e62b02052c9cf0a7612fc02880030e5e0264030894105b6037c3cc8747154e13bc04084d511121f9c0528011135d03ce00184091be2007c4ad80df939e01444ce853b097e1cbc37c89011106249403084d509ea26ba00fc0510992000c01787570c7a2624079801f10fa040c10181ad0f6e0f441cf8c4b0d6a256c00980de82070144264802f01e6036e31e81aa803f000c391872101e61324017863d0eae01443978df108123bb406d86a509de080c4ad892512821edc030801f074e225a06dc7530eae03cc4ec89891dda036c425807481e7132401780f301fb2ea41b040f3800613240178c070eae000c0fc8eed13121d4c66380db01bf243465c40db8e5e1d6c47e801312d1035e486801312b50146001850500a21a942648a9100d902364ad89250a7601844ce858112e501460018ad70eb613240018505011a0144548874a80a3000c42c80508183273c29d872f13b20304480848c818320944e98925128225cc0b48b2a80a3000c2828ad700a21d6c032cbd90a510146001875b09922b5c282808d0eae273c29d83f10b1a019434b826f00a22762032c0030eb6132456b8505011a1d5c4e7853b11da02bc0c9896700ca26a2057c95b13a62504195899c815b14ec413408d95220812032cb650616240441280650ac201ce36d89d280cb276448b85cf125501465b288fb14c2240c5b0841d04d21dbc2c189f302420d241a3862d1a2603ac3e386f50d121fda00acda300290136405899c807f245c230893a80470a1c49b402184be2492001c0031c2e01343218021007e27442a2800300461c8439784c9004a26744ad894116ca29b413a8901124a274c44188ed0e8a070c2b440218042013400186531d42385a01fc04d0006029c70b402394a6190c70b4003809a008415c89d109921514397800306d2294c0e78e490c8600bc4e784bf0ae6008c0e9898900e623ec0e6402393a2132402680210006294c321802f139e15cc25f865116f213bc7248797039e1d6c2a2872f01e6167c09486170046038c16183390f06243c4868173110623f443b80fd09a21d743b0851b0cbe110c2ed821701b5008e264804d14a6190c01789cf0ca21d6c15782b305ea014c62885f11201000e02686e700421d6c26489d10a8a1cbc4ce808d139e15cc6c18989000600fc01184ef0c3a2042011c2990ae6151439780510f06090437e80651146167c667836b0f9631443eb802280cb151439788fd039901462a2872f121a244c45481ca807f029c25f85450c921d242778d2f0532151439785731b0626243c182410dfa0ce401f82f518a2241401188a90fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x167a000c7830efe0da476e802903d6379c3bf802903d6340c00d8001139d006e1b487830efe1d5c76e400196ca241c3da89051152240445b877f0d6a1e0c1a4824106161cc40018db31006010c3e3881b0002006c00e80d9026608d459f85a106ea12540ae83f904b201143248de4808b1cc4711811f1c2a05a42f4400182e21f543f58b65120a22a447d8855120220943c1834904820c2c398803d00020a2c06482a50546147c03381610881010e6ae86c913f500f65b288fb10aa1e0c1a48241061605c43e587eb161614740778043051a032201bc09514a900ce4ce802980520024016c4fd1cb211fa014c00909fa2fcc00480cb0e6200a439d804513121d54016800901962762016c9410aea275a014c009019613f44fe8949004626243aa8cc713f619cc4098c668047004c0e4401f82a2014c2734009937e000e0118051000613240048ef90f321024311802d168e31640178e171282273c00f89011206220c4608b6113b227544d789250d76065200fc4c9003e00240018799005a316401789cf0a762d1c77c802300a2250470b84090c461cbc6288d9305ea085c1578185048e04fc014843f13b227544d7892516a61aec0dd80eb13ae1e040df86aa805b274c001800900a23be46e28023005a273c29d872f00663a9c6c940339202220c066402d8012008c3a98cc709921d5c4c4801f00061e640178a8508120b243118ef900460144397875b023e1ab401688b71cd6056c15782f504221d7c47d8a610066097421784ab0aa900ce50b85a712fa347c4b7402d89921d5c4c4801f00061e640178a850812188c0288ef91b8a008c3978901121e39c450b82f512e6078419c87810e4205fa004c0090046007c028872f099227644ce89d3135e00b43418631076a273c3d08d930a76240445b888319962e1c26c402d8012008c028872f09921d5c0b689890ea62b6c08f8cc70ab100ae01e82bc8013008c4ec8051001200ac31e801f0992008c0598249028607c40ad80031c4e31542c68dc506c226744b989af124a25041a28d3107fe12ec1348011101a2214419884f122221b40c880bb08f60dec563868115760ec444f402b803e014401180b3119600aa004c00300a2007c0168e2700462764264802f139e267429d87a11c2e02cc46580990e5e275401089410d7609a47798989006629a447e803718a20bd4158800900a60ce426c878107f22d8a019ce170e5e0144264802f139e267429d89d50d763bcc4c4894104d2008c46588db1da2149a016c01f005a1d6c02884c9004602cc001858d006618f45328cfd1d3213bc2d8815b0096273c01b880713b2267457089251a622502025c63d0eae1d4c58f8ec50a5900ce01189d9133a132401789cf00a200cc6e280368067007c2648051004602cc6b3815b1196201c45f890d097a1cec35d878116ba0ce44c482c3031e00cc5868755125d00ce00f84c91ace056c02880231196127c264801f159a00ca01bc01f14d223f441e4033803e13246b3815b005e273c6858c53128236646988ec9100e0ac447e81dc805b007c02884c9004602cc0018a430e8a188c31e802f139e00ac6b38acd02b6314c68589411b323b2415882f518a2240440489d9133a249469889ae8057007c02880230166382c4ec899d13aa0e044b9402380061e5465984c9003e000c603802f139e14ec25f879514862e4c028803300461d145bc84ef1c2e00dc015866f023e00b44498901121e314417a804b0562015c055404b804e09e4027804b06722dac71a405785ea1e543aa889d131204fc07f8283072215c43848af0806f1e545218b93180e015a011c0330006007c3ca8a431726301c26480370046015e09680e3058e0fb46ee40238006301c27784c9005e273c29d84bf0f2a290c5c980510e5e3154011875513122e744ce40379cb2000a019c05100061e545c98c0715b2132401789cf0a761cbc01980370d6a1b54129825508ba0b0c2a740378992007c0018c07005e273c3ca8a431726014401b8b7904e613bc02587110cde00aa025c5b709622f4a01bc033006e000c00f879514862e4c264804b153e024c6ee404b80a2000c3ca8a431b8a1324603802f0b1608bc01989cf172600ac02b804b092a03a202bc003180e385c028879517262b64264802f139e14ec521872f005a24044878c5106f6085c4e9868d135e0ed4700888510d626741fe830f0dfa11e4510404b8006007c6038e1700a21e545c98ad9099200bc4e78a4309de00b44808c5105ea274c25f89af033a2c82016c9cf0a7612fc02884c90e5e220c26a84d113a617bc2ed83b50d1e015c02f87f312de0a44533402b8a7612fc39784c91b26327448088b7110613444e985ef075e0edc1da805700be24f40af89b680472b64397811f086622bc423876d13f5007e02589cf097e008c0018795172600ac00f802c8097008c00187950992012a011c01f0eb6008c03287570e95019600f805100462b6c0158003139e01944dd80a3136a1a0c3998c9d0f3230ea032c9cf0a76008c015801f00a21cbc26480651b6e13d448c891705f22762032c9cf0a7612fc011802b003e014403285a51d15019629d84bf12c22e044b3402380a200ac011801f0e5e13243ad816d1752273c72f8d6f0d2e12fc29d806109ea327440e811f1106240459a86aa8057007c3ad80030a0e) (ReplayFast.packedGroup 6 0x276c031875d120222dc016804f00be02ec1b480a5016502ee028804f00020d62059c00b13b627b44af894513d2268422383a90c6a26ca052c75500a200c40058e6513b6018c3ae8905115223ec5308901116e190c373804f0bfe00044b98573063a2f7412086b5014a1e5c5bd84ef13a625046b58ccf167612543d682790e16235c35986d1087e057431a844712b5029600080510062002c031804f06b1018e286802d0062002c05040318ea21d5c01689db004a0144732875500020d840508136805b1d5402f8343198e0414028804f0062203c43e802c80631d5c3aa805f0686331c08284fd0b1a0144027800112e6018c31180b3014a00c419b893481671d54027805100be0d0c663865d0dd900c601880a592b636fc4e7873d050e02cc3bf89d3197e275c4a089d9014a2312059c2871b7e1cf4264890f121a22dc41288fd0eba14bc4e9896b05360e9c4a58b7109d9018e3aa805f0686331c028804f037a1bb2028c05f0eaa1d444ed80510166018c6d540b38cde047c31e812a80c7014402f8c8f06860004027875500c624445b080b311ca26744e9843113ae250423989d88167017c0288c8f06861d54663804f133a25044ec84bb1635018e000897300a21cf402f8c8f06861d54663837a80a31d444ed800100be1d544b98051182a38b439e8cc70eae273c03180af93a202b62b98049189d018e337811f0c7a2a2a028c75113b60004027805f0eaa25cc0538cc70f3a1afc03180511b55018e39e89ed13de26844a284af0ce60d145f78b1a80a3017c3a889db0002029c3ce86bf009e1e9429a8755198e009402889d91c7e276429a816e80a3122c4cc89a71352247c27b8062809f1d5402f8051090203b44e7875113b62f6427e8025014e331c08f800112e61cf4027877e80a3191c02f800100a206f47398e4906c2027e3ab875513b60094663877f121a23f44eb895b13b202843988b5280a3017c038800112e61d444ed864700a21d0c27e811300760d84041c95b133a357c49240518ea2017c038800101a6191c3aa897300a213f41a18361198e0dec4878831013e203c07080171a362e240f3818f1306020a04fc00100a21d5402f8343198e0d841bd890d11fa1d444ed8dbf08ba14bc27e897309ce014c21140518eae01443aa800112e61d444ed8113139e047c4e88d39133901f648088310002034c4b983610fba020c143807c80a3273c02f8071000225cc3238755015a027c02880af031e2744069895b050e12a44ce40af901e36546e386fb0c2102b63a8879c8157275c4ec89d3135e060433886310b8102960bd88b28147002408240838d422672039c53504a100063ab8000807b25044d78c2d13b100060008138804f2bbc003c9db001613ec22489f30c5a251a000c00100be00f44728007039e009c6e0875500e6232c0c7802515dd01ce472875b1d5e249470b802513a227544ec80a108aa26ba01ec00100be0ae401e875504d500f6003847e8003001c3ad80010a520004013800700be1d5410e803c809323f443b8048807b047c4e7803b007a013e48688fd10ee2744024c53517921c6c01c851a807b00ec70b811f0eb6273c3bf81eb034614d43ae8905115208640da8251006713dc49240018eaa1d6c0138007139e017c00088e50f3a2d1c46589d1001a27f44fd83f7136d00364e789d10ae614d43ad879d187a1cec5d58913115200343d88a00801b273c4e885730e762eac4888b61128226741e989d88003009c4e889cf0ae614d4003800d081a2fcc2778e1712b61cc44ce8b65061623ec59f8a61082a0db4000400d80be19242de8007001a375468585c905620c8420c400d800e385c4e785730a6a017c32485bd0326256c4ce800115922d92003c0270eb6273c02f8007101e18f42de8ea10eaa00cc01e80a70076080c0d687b7078e020c33786a30d5e3ac400689d103c614d424e804909de013c17a823d0ec500f63ad840e8067017c407863d0eaa3a8471689d113b225044eb89af09760fda003c027139e017c0e38007006632bc71688ef0eaa331c4e88adb1b7e2f24480890313b222dc5b08a6f0b76083c4ab88c5127900ce4e78027038e001c6df809511f6017c01986430b7a2ea401d89d110aa29840c9899d1b7e256c29a8073007902565e4875f12be0c2c4d04033800e2ea405789d8800f009c3ad805f014e23bc003879d187a2a1401d892513a226744e98941135e177c4ec4027812a009c4e9805f09fa2992016c9d9128212ec4a0899d1c7e319c4ad402780be323c019802d12b6017c27e80270aba33d46ec80791711009e01382ea805b00b402f409580be372402f87551c8e323c5d483430986267466385d9023e27644a089d7175a2654057408d93b227444e989bf042626bc440853280cb22a403240858a62318a02fc05f137d019e00489da80cb14c42b986d7152213bc128405f800604e2020c2c71aaa342a015c0410055001e3aa800680af37a41c38c2302321882027c04f05e50146243843c809f093c0ff404b9baa39dc5964049858228ca022c50b14e900f65b28aad061609dc02482a10e521c8c145851d0a36124406e84750079010e32985bc80532294480890f174a16743ae87610fea112c6de401d93d6042c1cc8e17005e26dc4e389e109e2000c298857313fe1d44005899113fa128c0c4401b804a)) (q (ReplayFast.packedGroup 6 0x22d446485e107722d5a021c67100be331c4b9800113120cec0a5403f801600fa003c001166e3154000898912e60a3c02f803d0aae20cc46180431c2a1d6c0058cc7000e2ca200dc02313b6174c0348023000600044c4899b101624144548051124604d4707801a8087276c018c023004a00c201fce0b00022cdc01189db131225cc1478c5500a2273c02185730e5a049c6048829007d01ce11589131152053c492405f8e9a021c01e805f168e2e4c294405f807a385c4ed8023004a000402f805100fa1d4c3a3822b139e13bc0394087933a00044c489db05fa00f470b8023004a1e7403e840d010e243447e8051031a297c1cd4087800233244c4407d807a385c000898900be01443a989cf009a214c4ce404d93b601444e78535007a385c00089890046009448688fd00e613bc3a4864900861cb40264073922622a40394031800231540188b23181101de03b85030b7a008c1168001082e222c1598dad09d9017e01e8051004600044c4805f0732385c3a98069139e15cc3a6807c80bf00f402f84b70dae021c0058083011730f42b282228107020c4e740878046276c19280030a0626fa03ec9db0ba6000c03e4083804601442b9808c80bf00f40118e170ea630743a68023000226244ed805f0ba6000c034807d9b06266a01ec08312822674028807d00162764011800113120cfc01e89250e9e372c60e884914c2021c575403d810601f4005899d00a2008c0008989007a2364530874d0e9e331c60e8aea807b002c476803d010f1d346634083933a014403e800b13b200044c48bd909de020c47685e7124a25cc57e808f05a604d4563890f1226245441888a90f6a021c2d18cdf04c2022c24d81648107020c4df807d0016008c1d1874d0959020e03e8bd909de002c028800100e23744041808f8e9e306a041c99d00a22764000898903022284530858715d625cc35a873680fb014401180011312276c001807d135e26fc4ce802500e2029c17e892513b213dc0c088a3115a23f43da853911a6274c240894080fb276c0018023137e1afc053879c80e3023c03887a480f318f43758dc680c723c42e48d0a806f1cec01b8d0880bf16f42818023000208b403b8d5b00320ac46d680bc80a3008c4e840498002262419f8dca8087268c4f4894712562d347194023814613f472c8022806300041c64023804613f4082875b17b22fcc2944023806227644a08001131204144ce802312b500c60008989020a267417e833f006213f41cc874912822764492863d04d20b7470b89d506de00de35d8ee6806326744ec803100022624082833f05fa250408e89d28063267401889410002041427e87490cae1d6c16882dd12e61d2c0478924806300dc082875b11de14a2016c0010e95005639f8a2e800300044b98755005a010c00a80490ea2276c0018025006226fc4ea89410752066426e8aee8063010c3a889db004a005401680010eaa331c6d9890f1182041a00ac04300620a6400a802d0002382c3a8899d1c92027a027c7f9137d00c60188043809204140018c8f137d00c6018804912b61e5c724800b13b600b43aa87d106322de40e78a5302b60ac470a811f02aa188c4e9872d0bc622cc20a833907160bcc08b8042809300544ce4031802a26743a8875512b61f440248183006204244e7404980921d24000802d13b600943aa8623198e15346d94049805a14a4277804f0eae1d5401689db004a36cc48988a90006331c000897319c20c8c024404f8a0201b2024ce0b1282275446582be808702c4611401580be00541b4802d0eaa00041428063009e010c028800b13b600943aa80150bb2047c3968049005a2e341b480011c1625cc31383450106105406a40639ba226ba028c04f002a0da40168755000213f412b8284809f1d4400a85d9005a14a2024c02d13a9007e0058066802b04e40008973068a0da40168e0b00a2243447e8009002a256c3988b65061614bc04d85d7003d005602480090eaa047c4728369000225cc1a28051121e01240048755023e0e64460802d002e393400a8cc71cc5005600087550092047c01680090732005c72689af06d200044b9834500a2243c016804900121d5408f89d511821d540278be10029013e31789408093000c4df89d306d200044b9834500a22434024804f121e018c27e88c1106200044b98345005a2fcc4ea84391281018e1b4800112e60d14028890d11fa284c024804f12222d8448788c10eb6256c00a88e50f3a27445a3803c802b00b40008755073200d400a8e4d06bd0126001802d0eaa331c6568e23019600940f580491b550146001802d0002382c3aa8e5d0f02156c2d48e2301960092027c00112e60d140168755009e275c4ea8be10295013e00189bf121a23f43af82f51426188c3ad836912b6204c27e874505621e744e9803580f21062018c755198e276c08f802d0002382c0568abc805b000402f804f00a200b43378031101e18f43c883c7013a080c26681b0806300b43aa811f027100b600089730eaa00b43a889db0eae00c466389cf0e7a02ba018c05f006218f40278051000238b46208569078e273c00589db101e00640168203099a063c0a281b11572027451d86fb18960fac01a8365012e018c05b80f101f20bca031c025022601f404a4031800225cc39e8dab0eaa0144018800b1cca) (ReplayFast.packedGroup 6 0x6c005874d198e385c4e78573175624445b0801d0972274c4ec8dbb13ad007600280210e9a002c70b89cf003615cc5d5891116c2243443b82ab0c46331c3c6801d0a06163400783f1000226240e986570e3600e44ec851b162214bc337877700d629e2010c01d09de001470b801b0b1a00044c489db00421e5c5c981cf1cf5008600d89cf0a6a15cc007800113122764251886112b500760028a7516f2276c70b80010a522fcc740401b803600143cc89d0803727440278019800604144e889cf0a62001400189db0f1a04142648069000226242b98019002e2d1c70b81d2803315cc00785310006276c005853314d2228c59389d8802f000c00780470891005605882b0801f26bc0078005002a19341558066802b003c00d801d0032385c00280011312005415580171cf5005600c8e17003a01a400089890ca200543ad810503a50076002801b1c42024200dc019000a195472482ab002900660028dcf00cd005e2908004802b276c00188f8801f26bc4778501000a0ea40078005029a14a2007ca750009001e0028c151c5a18f403c832d19fa2a2c0d783cf1bb62cb422c804b055a31241f48056800b26740038973003200044c482f700a21cf400a8735000a2134480890f15fe214c68185930ec2326c4e740058046001401d864113b5001600b89d9000e25cc00c82cb000a00045c788310d42063c4c48a590102005439a82f7104a2e140b1816b02b60cec39e8bf10056014c43480510036008c2c38adf122a026c3da833d06122bfc1b7823f0112305c09482590dae1f6c05c80b503ca26bc1d684ef001e188c201401593a6001c4b98001131200542c3890f000e25cc00c82cb000a00045c788310d42063c412898905ee0cec00d80230b0e2b7c48a801d0f6a2ec200ec64f0002262475781e500d2056c5c2401b933a00144ad801b002e1cc44ed874f139e27640008989000e0d84028857309f2250200dc007000a008c0008ae51311001e00389bf003a385c00e89d5000e007401789cf00a214c400b89d90046006c60e8c608037006c04c8001000e007401787a1000a26bc01086d70b71006e4ce80070046383c00e802f0f42273c00c80690002262449289bf04260b6400d401d800e26fc00e80170006276c4ec8ba9002e001402880011312267403a8941135e213c3a6817c803b001c00e89cf137e000c64d401d800e008c1098007137e23b400380230a1a1e840028051183a0cbc4ce401b851224944ce806105ee132a00cc00512b5001e002895b002e27640008989003600645d48dd1002e01440118007187a16f475786231c2e1e743a789cf18363aac487891111822d8435d899d135e06744e98c910e02128406280c30d09001e00c8ba91ba2001c30580011312385c00b80510ae601cc490879b1331006e00c8ba913a9006600c8017000a00044c489d512b626744a0803713b1006600b800500a2000400c801b0c7a16f44ad8925135e26744a089d901520c6a00dc0011312005c00289d912b626744a089d31c56342200cc00500a200044c488ed101e256c492899d12822a344e9400d801a249200bc00b13b6000c4df80170032190c00589db000a014400089890b7a26744ad8941124a004c425846e802f006407e80191752002c00b89da8033002c0034017800a008c0008989004a256c1048ba6800f385c011800513b600944ad8001131226740098b32800b001400b800b0b5a276c0038008802f001401e8017021600641e480768033001401e80170dae042c02f8e1513b20144000898900d200bc4e78019000612fc2b9856312e6009c70b818f05860ce41994019807a00bc4e78005002e1b5c085805f198e276402880011312266c4e287c5127e15cc2c84017807a001c01789cf000a27640288023137e020c60e8e17133a021400e4007800a008c11685030032022c0674005800e017c01e80011312385c00a80050016276c206811f031a36144ce400580be00540028051198e005c4d780330155005e0038005002e040200ac051004600ec64d8c1a801b13dc4d74007807a0014271803d00be001c4ed800d004600c470b8001004a3604486890f118224543da8ee5002a262409386c5009a01fc05f87c9031e274c16382c30dd600d467e8a7111ba0ac42268dad1cae10ec29640158c461924754400d802a008c003879d007a00044ed800300be00144658335006200343a2869d00a9005601e89d4800f017c3a78005007a002c6638051004600044c4899d1c2e30745ae891513b21ed4039894100922482002c03d000a001c472802f0036002c0364007800a193401e8dd1035238140c1802f17ca006a002c03d13aa00f400389cf000a132400a803f008237746aa86e2807f000c4ed800b139e014401e80230002307470b822b00ca244a00ac05f000e273c002800313b6002c66384c900d212fc01e8e15000226244b9828f0e7e1fcc4878666800f00f4011807f0e9e0862002c50d000a016c00385010e92188c328805f198e00f470a8051000215cc39d822b121e2304304818f058e0b0c091809300c5001e02f80511392266c49189c5127e006c0058cc7139619c45d68b6f0091001602d8001131225cc147850d007a017c70a83f100a23154003893b128e252c19d803f198e253427d8671002a066c0218141098a131c002814710ba))) (q (q (ReplayFast.packedGroup 5 0x2502009c003000a1c14492400b8026005c0cc8015001200140e78001001606344c4834b014e385c16a819d1075005e00480a713a9005600287971726250400180050e0a2494394800300022624009834b000a00240538e17191e002c4ed8025003601ea009c0130016276c00281cf00061d4c1354013800a00245bc84ef14a6188c0018c8f0016276c01280a70f2e2e4c0e78299001e0da40008989139e385c00a871b0e4a27544e989d10142175c0098940802b002405389d5000a000c00480a71c2e273c5bc84ef14a6188c647800b13b6009400787050f2e2e4c0e7829906d200044c489d313a202842eb8941033a06342b1802900ba25cc45b88c10fe6018c23e84db052a0a5c37187bb031e1e7c1ee85ea8007007c05180050012003c1f8801900ce1d3c1558a75064e273c3d0862309de26fc60e80030c8e005459085c513d614c443a4015800a019c15580030c8e028c3a78c1d137e00642ea801713d1000e002800900ce0c9c53a878d0006005420f40198006019c002827f0011000e051800f07e200144df8003008a276a009c59b005222dc46084db08fa065c00988fb120a2984454878302623112009c00113120e743678a1f0f06283c48988a90cf9002600c81050026002200cc00500421e3400c8013001e0fc462c874f183a273c00e808c8043019c009c019000a004c3238ba91ce606f44b9802113b5004e009801d803238b4002401393b2001464789d1003a004c00783f115b6006400284a3004e1d3c3a6878d036e29d40068941066e307401685a3025200ac19c8d7f005d00ae0078005036e1d340098cc70f0a24445b0802b162100be02c838e805b331c009800f114e2d845888a8f05b6175a015c499151d009e009802c80470b84588401d9282003c1f8800500020074011874d0276331c4e8895b018e275a011c01d000226244ed88ff12b500764e98013800a006443e89d10032001431e800f10fa00743c689db004225cc53284ef004a1e5c000898912b6276400984a311b6218405087531d42275c3c7894080430094000898901ae161a00ecc590031006e4188e288033001400d81cf003600143cb801900421d0a00cc00500321d3c00d8e17005e39240008989004200742a98e7a8043001400c802f003639243a78e170002262427e8e7a803b0064017800500361e5c61e874f001e0fc427384e500de32f43a988631a9d006e00c87530032006c017800f07e200140a982310379006e00c8e1700361d3c4ed80011312257c0128013121a2eaa00dc0190e9e276c00089890036035c6d9401b80321d3c4ed858d0049006600c89bf000a00841558623001e) (ReplayFast.packedGroup 4 0x6e00b800100421d6200cc003000a323c4e84013802e00240018001002201c40098758802f000c0028c8f13a2002c4ec80050006003c1f88009000200440388c8f002e00645d4800713a5006600b800f094600240018001002201c41f8800d0016001400a898912e6161c4888b610ea6331c00d80190c7a375407d83db09662b4200dc0050e9e276c0058003191e003c1f88109023e083a00bc75313ae1d3c4ed872d0d06003c31884a300121ae42e38bb71a82008a008c9d5001600140018c8f001e0fc42ff80170372007c32b802113b60094005800f07e2005c0dc85ff003e195c01080050006323c39d89db003600443178001131227644e886bb094613dc00e4021800609f4004401f800a000c64782ab13b600942ff8e170e9213bc00b800f00360044317800b000226244ec89d10d76128c00ec77f01a2243c488891310d22d844548497111a0e5a00dc925002e06e42ff800b0006002400783f10b7a0e6432b40178bfe001400180170bae29d400d4017813217fc00b801b8016000c0048005128214a400cc64f09d1005e00580050012000c647800f000226243a682ab0236004c311825912e627644e8834b0946373200ac0050006323c32080050006323c01289da802700140048003191e04bc155400b800a1e5c5c980130016)) (q (ReplayFast.packedGroup 2 0x1c40058c8f001e0fc45d480070032276449289d3031a05d2009c01300220074542801d003600240018001002201c400783f1003200340058cc7002e273c00a8adb003e276c72a8535044a276200fc009000600040088071001600146478330803b006c00c800b198e005c4e780050f1a276c72a83610159) (q (ReplayFast.packedGroup 1 0x1d340048c8f002a00044c4834b0f06244c45489db002e273c0088071001e0fc44e889d9001a1d02003c0050006004c3a689db0022005c4e780090002) (ReplayFast.packedGroup 0 0x389730e7a002c00280030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835537 : (runProg 6 (evenMask 217) (s1835537,get4 s1835537 0) p1835537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h43 h60 h64 h92 h107 h122 h123 h125 h127
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1835537 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1824,Z2595⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,(R Z1213 u72 72),(R u71 Z1991 71),Z2762⟩,⟨⟨(R u70 Z679 70),Z3876,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,(R u124 Z2263 124),Z2896⟩,⟨⟨Z884,Z4075,Z884,Z884⟩,Z1627,Z2410,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3563,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z540,Z3758,Z540,Z540⟩,Z1290,Z2025,Z2791⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R Z2301 u61 61),(R u57 Z2921 57)⟩,⟨⟨Z926,Z4094,Z926,Z926⟩,(R u65 Z1673 65),(R Z2459 u64 64),Z3318⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u6 Z1909 6),Z2677⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,Z1365,(R u57 Z2072 57),(R u63 Z2814 63)⟩,⟨⟨Z784,(R (R Z4038 u43 43) u107 107),Z784,Z784⟩,Z1539,Z2339,(R u124 Z3095 124)⟩,⟨⟨Z956,Z4114,Z956,Z956⟩,Z1722,Z2486,Z3376⟩⟩,⟨⟨⟨Z437,Z3645,Z437,Z437⟩,Z1172,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,Z2158,(R Z2854 u127 127)⟩,⟨⟨Z850,Z4056,Z850,Z850⟩,(R Z1583 u127 127),Z2368,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z993,Z4134,Z993,Z993⟩,(R (R Z1768 u3 3) u43 43),Z2562,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),Z1828,Z2616⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3715,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2767⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,(R u124 Z2269 124),Z2904⟩,⟨⟨(R Z894 u66 66),(R (R Z4080 u43 43) u107 107),(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1635 u92 92),(R (R Z2433 u107 107) u127 127),(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3569,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),Z1869,Z2651⟩,⟨⟨Z553,Z3762,Z553,Z553⟩,Z1294,(R Z2035 u8 8),Z2796⟩,⟨⟨Z739,Z4024,Z739,Z739⟩,Z1522,(R u125 Z2316 125),(R u57 Z2928 57)⟩,⟨⟨Z935,Z4098,Z935,Z935⟩,Z1695,Z2467,Z3323⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u6 Z1920 6),(R u124 Z2684 124)⟩,⟨⟨(R Z601 u5 5),Z3803,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2117,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1544 63),Z2343,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z965,Z4118,Z965,Z965⟩,Z1730,(R u57 Z2496 57),Z3384⟩⟩,⟨⟨⟨Z450,Z3654,Z450,Z450⟩,Z1181,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R (R Z2167 u105 105) u122 122),Z2860⟩,⟨⟨Z860,Z4061,Z860,Z860⟩,Z1587,Z2374,(R u125 Z3187 125)⟩,⟨⟨(R Z1001 u92 92),Z4140,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1784,Z2566,Z3441⟩⟩⟩,⟨⟨⟨⟨Z161,Z3519,Z161,Z161⟩,(R u6 Z1073 6),Z1836,Z2626⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,(R u57 Z1231 57),(R u71 Z2004 71),Z2776⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2280,Z2909⟩,⟨⟨Z900,Z4084,Z900,Z900⟩,(R Z1639 u92 92),Z2437,Z3305⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3575,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1113 7),Z1883,Z2659⟩,⟨⟨Z566,Z3769,Z566,Z566⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2051,Z2803⟩,⟨⟨Z752,Z4028,Z752,Z752⟩,Z1529,Z2330,(R u57 Z2953 57)⟩,⟨⟨(R Z945 u67 67),Z4104,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1704,Z2473,Z3335⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3618,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1153 71),(R u6 Z1925 6),(R u124 Z2690 124)⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,Z1380,Z2138,Z2829⟩,⟨⟨(R u1 Z811 1),Z4048,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1552 63),Z2351,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z973,(R (R Z4124 u43 43) u107 107),Z973,Z973⟩,(R Z1741 u66 66),(R u57 Z2503 57),Z3390⟩⟩,⟨⟨⟨Z457,Z3663,Z457,Z457⟩,Z1194,(R u7 Z1971 7),Z2754⟩,⟨⟨(R u70 Z661 70),Z3849,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u125 Z1458 125),Z2234,(R Z2881 u64 64)⟩,⟨⟨(R Z870 u2 2),Z4066,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1610 u64 64),Z2382,Z3198⟩,⟨⟨Z1009,Z4145,Z1009,Z1009⟩,Z1799,Z2583,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3534,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1079,Z1846,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,Z1269,Z2017,Z2784⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,Z2291,(R u57 Z2916 57)⟩,⟨⟨Z907,Z4090,Z907,Z907⟩,(R u1 Z1653 1),Z2444,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3591,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1122 7),(R Z1900 u69 69),(R Z2668 u60 60)⟩,⟨⟨(R Z576 u92 92),Z3780,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1322,(R Z2061 u72 72),(R u63 Z2808 63)⟩,⟨⟨(R Z763 u8 8),Z4034,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1534,Z2334,(R Z2972 u60 60)⟩,⟨⟨Z951,Z4108,Z951,Z951⟩,(R Z1715 u2 2),Z2482,Z3353⟩⟩,⟨⟨⟨Z428,Z3633,Z428,Z428⟩,Z1163,(R u70 Z1941 70),Z2700⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,Z1387,Z2142,Z2838⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4052,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2361,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z977,(R (R Z4128 u43 43) u107 107),Z977,Z977⟩,(R Z1745 u66 66),Z2541,Z3417⟩⟩,⟨⟨⟨Z466,Z3689,Z466,Z466⟩,Z1204,(R u7 Z1977 7),Z2758⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1483,(R (R Z2247 u43 43) u60 60),Z2886⟩,⟨⟨Z876,Z4070,Z876,Z876⟩,Z1616,(R u63 Z2392 63),(R u63 Z3228 63)⟩,⟨⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1810,(R (R Z2591 u113 113) u122 122),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1055 u69 69),Z4160,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1825,Z2607⟩,⟨⟨Z475,Z3710,Z475,Z475⟩,(R Z1214 u72 72),(R u71 Z1993 71),Z2764⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R u124 Z2265 124),Z2897⟩,⟨⟨Z886,Z4077,Z886,Z886⟩,Z1628,Z2412,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z1858,Z2647⟩,⟨⟨Z550,Z3759,Z550,Z550⟩,Z1291,Z2028,Z2792⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R Z2302 u61 61),(R u57 Z2922 57)⟩,⟨⟨Z928,Z4095,Z928,Z928⟩,(R u65 Z1679 65),(R Z2460 u64 64),Z3319⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3603,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u6 Z1912 6),(R u124 Z2678 124)⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u57 Z2074 57),(R u63 Z2815 63)⟩,⟨⟨(R Z786 u72 72),Z4039,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1540,Z2340,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z957,Z4115,Z957,Z957⟩,Z1724,Z2487,Z3378⟩⟩,⟨⟨⟨Z440,Z3651,Z440,Z440⟩,Z1174,(R u70 Z1951 70),Z2710⟩,⟨⟨(R u6 Z644 6),Z3831,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2161,(R Z2856 u127 127)⟩,⟨⟨Z854,Z4057,Z854,Z854⟩,(R Z1584 u127 127),Z2369,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z998 u92 92),Z4135,(R Z998 u92 92),(R Z998 u92 92)⟩,(R (R Z1772 u3 3) u43 43),Z2563,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1830,Z2617⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3725,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2768⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,(R Z2271 u107 107),Z2906⟩,⟨⟨(R Z895 u66 66),Z4081,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1636 u92 92),(R (R Z2434 u107 107) u127 127),(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),(R Z1874 u5 5),Z2653⟩,⟨⟨Z554,Z3763,Z554,Z554⟩,Z1295,Z2039,Z2797⟩,⟨⟨Z745,Z4025,Z745,Z745⟩,Z1523,(R u125 Z2318 125),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z937,Z4100,Z937,Z937⟩,Z1698,Z2468,Z3327⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2686⟩,⟨⟨(R Z602 u5 5),Z3805,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,Z2121,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z798 1),Z4043,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1547 63),Z2345,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z966,Z4119,Z966,Z966⟩,Z1731,(R u57 Z2497 57),Z3385⟩⟩,⟨⟨⟨Z451,Z3656,Z451,Z451⟩,(R Z1184 u8 8),(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),Z2863⟩,⟨⟨Z863,Z4063,Z863,Z863⟩,Z1590,Z2377,(R u125 Z3188 125)⟩,⟨⟨(R Z1002 u92 92),Z4141,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R (R Z1794 u67 67) u107 107),Z2567,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3522,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1837,Z2627⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3737,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1232 57),Z2005,Z2780⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2283,Z2910⟩,⟨⟨Z902,Z4085,Z902,Z902⟩,(R u1 Z1644 1),Z2439,Z3306⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3577,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z1886,Z2660⟩,⟨⟨Z568,Z3775,Z568,Z568⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2054,Z2804⟩,⟨⟨Z755,Z4030,Z755,Z755⟩,Z1530,Z2331,(R u57 Z2954 57)⟩,⟨⟨(R Z947 u67 67),Z4105,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1705,Z2474,Z3337⟩⟩,⟨⟨⟨Z421,Z3619,Z421,Z421⟩,(R u71 Z1155 71),(R u70 Z1935 70),(R u124 Z2691 124)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,Z1381,Z2139,Z2833⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1553 63),Z2356,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z974,(R (R Z4125 u43 43) u107 107),Z974,Z974⟩,(R Z1742 u66 66),(R u57 Z2505 57),Z3412⟩⟩,⟨⟨⟨Z459,Z3665,Z459,Z459⟩,Z1198,(R u7 Z1973 7),Z2755⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1475 u89 89),Z2236,(R Z2883 u64 64)⟩,⟨⟨Z872,(R (R Z4067 u43 43) u107 107),Z872,Z872⟩,(R Z1612 u64 64),(R u63 Z2385 63),Z3199⟩,⟨⟨Z1013,Z4147,Z1013,Z1013⟩,Z1800,Z2586,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3545,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,Z1274,Z2019,Z2785⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R Z2297 u61 61),(R u57 Z2917 57)⟩,⟨⟨Z913,Z4091,Z913,Z913⟩,(R u1 Z1655 1),Z2450,Z3310⟩⟩,⟨⟨⟨Z368,Z3593,Z368,Z368⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2674⟩,⟨⟨(R Z577 u92 92),Z3782,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1344,(R Z2062 u72 72),(R u63 Z2811 63)⟩,⟨⟨Z766,Z4035,Z766,Z766⟩,Z1535,Z2335,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z952,Z4109,Z952,Z952⟩,(R Z1716 u2 2),Z2483,Z3372⟩⟩,⟨⟨⟨Z431,Z3635,Z431,Z431⟩,Z1164,(R u70 Z1944 70),Z2703⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,Z2143,Z2839⟩,⟨⟨Z845,(R (R Z4053 u43 43) u107 107),Z845,Z845⟩,Z1566,Z2362,Z3158⟩,⟨⟨Z978,(R (R Z4130 u43 43) u107 107),Z978,Z978⟩,Z1746,Z2547,Z3424⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3690,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1207,(R u7 Z1978 7),Z2759⟩,⟨⟨(R u70 Z674 70),Z3873,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1484,(R (R Z2248 u43 43) u60 60),Z2887⟩,⟨⟨Z878,Z4071,Z878,Z878⟩,Z1617,(R u63 Z2396 63),(R u63 Z3230 63)⟩,⟨⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1811,(R (R Z2592 u113 113) u122 122),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3508,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1056 u69 69),Z4163,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1826,Z2610⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,(R Z1215 u72 72),(R u71 Z1994 71),Z2765⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R u124 Z2266 124),Z2898⟩,⟨⟨Z889,Z4078,Z889,Z889⟩,Z1629,(R (R Z2429 u107 107) u127 127),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z1860,Z2648⟩,⟨⟨Z551,Z3760,Z551,Z551⟩,Z1292,(R Z2033 u8 8),Z2793⟩,⟨⟨(R u71 Z730 71),(R (R Z4022 u43 43) u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,(R u125 Z2305 125),(R u57 Z2926 57)⟩,⟨⟨Z931,Z4096,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),(R Z2461 u64 64),Z3320⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R u124 Z2681 124)⟩,⟨⟨Z596,Z3799,Z596,Z596⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u57 Z2081 57),(R u63 Z2817 63)⟩,⟨⟨(R Z787 u72 72),Z4040,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u63 Z1541 63),Z2341,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z962,Z4116,Z962,Z962⟩,Z1725,(R u57 Z2490 57),Z3380⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3652,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1176,Z1952,Z2712⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1433,(R (R Z2164 u105 105) u122 122),(R Z2857 u127 127)⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,(R Z1585 u127 127),Z2371,(R Z3183 u61 61)⟩,⟨⟨(R Z999 u92 92),Z4136,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1775,Z2564,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3514,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1067 6),Z1831,Z2618⟩,⟨⟨Z503,Z3729,Z503,Z503⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2770⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,Z2276,Z2907⟩,⟨⟨(R Z896 u66 66),Z4082,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1637,Z2435,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R Z1875 u5 5),Z2654⟩,⟨⟨Z557,Z3764,Z557,Z557⟩,Z1312,Z2040,Z2800⟩,⟨⟨Z746,Z4026,Z746,Z746⟩,Z1525,(R Z2324 u105 105),(R u57 Z2951 57)⟩,⟨⟨Z939,Z4102,Z939,Z939⟩,Z1699,Z2470,Z3328⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u6 Z1923 6),(R u124 Z2687 124)⟩,⟨⟨Z607,Z3806,Z607,Z607⟩,Z1377,Z2124,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z802 1),Z4044,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1549 63),Z2346,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z967,Z4121,Z967,Z967⟩,Z1733,(R u57 Z2499 57),Z3386⟩⟩,⟨⟨⟨Z453,Z3658,Z453,Z453⟩,(R Z1186 u8 8),(R u7 Z1967 7),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z2865⟩,⟨⟨(R Z866 u2 2),Z4064,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1593,Z2379,(R u125 Z3193 125)⟩,⟨⟨(R Z1003 u92 92),Z4142,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R (R Z1796 u67 67) u107 107),Z2579,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3524,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1839,Z2630⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3739,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1234 57),Z2011,Z2782⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,Z1502,Z2285,Z2911⟩,⟨⟨Z903,Z4086,Z903,Z903⟩,(R u1 Z1647 1),Z2440,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),Z1889,Z2663⟩,⟨⟨(R Z574 u92 92),Z3776,(R Z574 u92 92),(R Z574 u92 92)⟩,(R (R Z1320 u89 89) u122 122),(R Z2059 u72 72),Z2806⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,Z1531,Z2332,(R u57 Z2955 57)⟩,⟨⟨(R Z948 u67 67),Z4106,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1707,Z2478,Z3339⟩⟩,⟨⟨⟨Z424,Z3620,Z424,Z424⟩,(R u71 Z1156 71),(R u70 Z1938 70),(R u124 Z2693 124)⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,Z2140,Z2835⟩,⟨⟨(R u65 Z824 65),Z4050,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1555,Z2357,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z975,(R (R Z4126 u43 43) u107 107),Z975,Z975⟩,(R Z1743 u66 66),(R u57 Z2506 57),Z3413⟩⟩,⟨⟨⟨Z460,Z3666,Z460,Z460⟩,Z1200,(R u7 Z1974 7),Z2756⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2238,(R Z2884 u64 64)⟩,⟨⟨Z873,Z4068,Z873,Z873⟩,(R Z1613 u64 64),Z2386,Z3200⟩,⟨⟨Z1019,Z4148,Z1019,Z1019⟩,Z1801,(R (R Z2588 u113 113) u122 122),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3546,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1849,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z534,Z3756,Z534,Z534⟩,Z1275,Z2022,Z2786⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,(R Z2299 u61 61),(R u57 Z2918 57)⟩,⟨⟨Z916,(R (R Z4092 u43 43) u107 107),Z916,Z916⟩,(R u1 Z1659 1),(R Z2456 u64 64),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3595,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R Z1902 u69 69),(R u124 Z2675 124)⟩,⟨⟨(R Z578 u92 92),Z3784,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1345,(R Z2063 u72 72),Z2812⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,Z1537,Z2336,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z953,Z4111,Z953,Z953⟩,(R Z1718 u2 2),Z2484,Z3373⟩⟩,⟨⟨⟨Z433,Z3641,Z433,Z433⟩,Z1168,(R u70 Z1947 70),Z2704⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,Z2154,Z2844⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,Z1572,Z2366,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z981,Z4132,Z981,Z981⟩,Z1749,Z2548,Z3427⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3696,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1210 u72 72),Z1979,Z2760⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,(R u124 Z2261 124),Z2892⟩,⟨⟨Z880,Z4072,Z880,Z880⟩,Z1622,(R u63 Z2398 63),(R u63 Z3231 63)⟩,⟨⟨(R Z1051 u69 69),Z4154,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1820,(R Z2593 u122 122),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1827,Z2615⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z2766⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R u124 Z2268 124),Z2902⟩,⟨⟨(R Z892 u66 66),Z4079,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1634 u92 92),(R (R Z2431 u107 107) u127 127),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1866,Z2650⟩,⟨⟨Z552,Z3761,Z552,Z552⟩,Z1293,(R Z2034 u8 8),Z2794⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,(R u125 Z2310 125),(R u57 Z2927 57)⟩,⟨⟨Z933,Z4097,Z933,Z933⟩,Z1693,Z2466,Z3321⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R u124 Z2682 124)⟩,⟨⟨Z599,Z3801,Z599,Z599⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 Z2083 57),Z2819⟩,⟨⟨(R Z789 u72 72),Z4041,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1543 63),Z2342,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z964,Z4117,Z964,Z964⟩,Z1727,(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3653,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1178,Z1958,Z2713⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1439,(R (R Z2166 u105 105) u122 122),Z2859⟩,⟨⟨Z858,Z4059,Z858,Z858⟩,(R Z1586 u127 127),Z2372,(R u125 Z3186 125)⟩,⟨⟨Z1000,Z4138,Z1000,Z1000⟩,Z1778,Z2565,Z3439⟩⟩⟩,⟨⟨⟨⟨Z141,Z3517,Z141,Z141⟩,(R u6 Z1071 6),Z1834,Z2619⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,(R u57 Z1229 57),(R u71 Z2003 71),Z2771⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,Z2278,Z2908⟩,⟨⟨Z898,Z4083,Z898,Z898⟩,(R Z1638 u92 92),Z2436,Z3304⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3574,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,Z1880,Z2657⟩,⟨⟨Z560,Z3767,Z560,Z560⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2045,Z2801⟩,⟨⟨Z749,Z4027,Z749,Z749⟩,Z1526,Z2329,(R u57 Z2952 57)⟩,⟨⟨Z942,(R (R Z4103 u43 43) u107 107),Z942,Z942⟩,Z1701,Z2471,Z3333⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3617,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R u124 Z2688 124)⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,Z1378,Z2126,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1550 63),Z2348,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z969,(R (R Z4123 u43 43) u107 107),Z969,Z969⟩,Z1736,(R u57 Z2502 57),Z3388⟩⟩,⟨⟨⟨Z454,Z3661,Z454,Z454⟩,(R Z1187 u8 8),(R u7 Z1968 7),Z2753⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,(R Z1453 u61 61),Z2223,(R Z2880 u64 64)⟩,⟨⟨(R Z868 u2 2),Z4065,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1609 u64 64),Z2381,(R u125 Z3194 125)⟩,⟨⟨Z1004,Z4143,Z1004,Z1004⟩,(R (R Z1797 u67 67) u107 107),Z2580,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3531,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1841,Z2639⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3746,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1235 57),Z2016,Z2783⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1507,Z2287,(R u57 Z2914 57)⟩,⟨⟨Z905,Z4088,Z905,Z905⟩,(R u1 Z1650 1),Z2442,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z1890,Z2666⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,(R (R Z1321 u92 92) u122 122),(R Z2060 u72 72),Z2807⟩,⟨⟨(R Z760 u8 8),Z4033,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1532,Z2333,(R u57 Z2956 57)⟩,⟨⟨(R Z950 u67 67),Z4107,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1710,Z2479,Z3341⟩⟩,⟨⟨⟨Z425,Z3632,Z425,Z425⟩,Z1158,(R u70 Z1940 70),Z2696⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2141,Z2836⟩,⟨⟨(R u65 Z830 65),Z4051,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,Z2360,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z976,(R (R Z4127 u43 43) u107 107),Z976,Z976⟩,(R Z1744 u66 66),Z2511,Z3415⟩⟩,⟨⟨⟨Z463,Z3684,Z463,Z463⟩,Z1202,(R u7 Z1976 7),Z2757⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1482,Z2241,(R Z2885 u64 64)⟩,⟨⟨Z875,Z4069,Z875,Z875⟩,Z1615,(R u63 Z2390 63),(R Z3210 u122 122)⟩,⟨⟨Z1022,Z4149,Z1022,Z1022⟩,Z1804,(R (R Z2589 u113 113) u122 122),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1851,(R Z2645 u123 123)⟩,⟨⟨Z538,Z3757,Z538,Z538⟩,Z1277,Z2023,Z2790⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,(R Z2300 u61 61),(R u57 Z2920 57)⟩,⟨⟨(R Z924 u3 3),Z4093,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u65 Z1670 65),(R Z2458 u64 64),Z3317⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),Z1905,Z2676⟩,⟨⟨(R Z579 u92 92),Z3786,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1346,(R u57 Z2070 57),Z2813⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,(R u63 Z1538 63),Z2337,(R u57 Z3014 57)⟩,⟨⟨Z954,(R (R Z4113 u43 43) u107 107),Z954,Z954⟩,Z1721,Z2485,Z3375⟩⟩,⟨⟨⟨Z434,Z3642,Z434,Z434⟩,Z1170,(R u70 Z1949 70),Z2706⟩,⟨⟨(R u6 Z641 6),Z3829,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,Z2156,(R Z2853 u127 127)⟩,⟨⟨Z849,Z4055,Z849,Z849⟩,(R Z1582 u127 127),Z2367,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z990,Z4133,Z990,Z990⟩,Z1752,Z2560,Z3432⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3707,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1212 u72 72),(R u71 Z1988 71),Z2761⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2262,Z2894⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1623,(R Z2404 u43 43),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1823,Z2594,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835537 ok1835537)
