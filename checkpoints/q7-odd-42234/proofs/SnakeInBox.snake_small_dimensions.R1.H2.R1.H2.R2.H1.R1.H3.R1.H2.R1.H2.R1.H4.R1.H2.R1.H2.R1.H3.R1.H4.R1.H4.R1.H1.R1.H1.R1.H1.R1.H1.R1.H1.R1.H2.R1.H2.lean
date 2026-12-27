import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 12684992683) (lf 127008023044291) (lf 7584145509)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 53331750395977) (lf 132507192090831)) (node (node (lf 14832607389) (lf 126459138850916) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433495704) (lf 48934106505241) (lf 1157563658807279808)) (node (lf 125905692598437) (lf 11806208975238779568160) (lf 53332690034719) (lf 3424565))) (node (node (node (lf 1679517) (lf 3375485) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 114362699792520) (lf 8121098281)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 1080987069898670284) (lf 132507057660081)) (node (node (lf 12819095707) (lf 1966192) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 12765570287955625001034) (lf 3178765)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 12986944728738600517712) (lf 3350935))) (node (node (node (lf 5570256915) (lf 125354526933016) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 100344827939109294114947140) (lf 68726792478765)) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 12544200349672429731908) (lf 2039992)) (node (lf 106113677893785) (lf 106115557138589) (lf 68725987057749) (lf 3375385)) (node (lf 101716168335525) (lf 55531042054213) (lf 1153045214564843680) (lf 3178833))) (node (node (node (lf 117108257235091) (lf 136350717116456) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 6375989319) (lf 132507057823949)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 12617969311018801217558) (lf 17249050861)) (node (lf 11476983971) (lf 34638576148527) (lf 123709890928845) (lf 3211559)) (node (lf 102815948431523) (lf 1630279) (lf 13134568224772871192612) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1035945575865442498) (lf 7584145481)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 4228128799) (lf 138553766936676) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 53332287332377) (lf 3195139)) (node (lf 1026915284316102818) (lf 106115691389089) (lf 12913153249393756454942) (lf 3359031))) (node (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (lf 12819226791) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 84628054252200188107194376) (lf 126456722931776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 5704933443) (lf 9445818464107209818288)) (node (lf 14966841503) (lf 68723839311917) (lf 999920078253801626) (lf 3293453)) (node (lf 127005875364007) (lf 5570601027) (lf 12986944727638820388896) (lf 3473729))) (node (node (node (lf 84672462880915) (lf 136349643374616) (lf 84672462880915) (lf 84672462880915)) (lf 864788446912544936) (lf 14027432133) (lf 68726792429613)) (node (node (lf 10404224882845128286226) (lf 117661971955796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 12544200349672429617172) (lf 2072795)) (node (lf 864779649745649816) (lf 139100905971885) (lf 68725718556749) (lf 3522841)) (node (lf 6789194545579406164104) (lf 117111478853827) (lf 6778806339) (lf 3375445))) (node (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 14027448519) (lf 139104127590605)) (node (node (lf 6241394717) (lf 136353804124246) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 14899929238) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 106115691405495) (lf 139103322218653) (lf 3408169)) (node (lf 1053937981860438178) (lf 47834057990211) (lf 15369535652) (lf 3408225)))) (node (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 99135164195684672269221896) (lf 6912811049)) (node (node (lf 118209782161559) (lf 117660227125306) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 4228112407) (lf 136354877866086) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 66526963769417) (lf 3326211)) (node (lf 56628540153895) (lf 106115557105825) (lf 123710025162959) (lf 3522871))) (node (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 1053962173398212802) (lf 13355929156955920744490)) (node (node (lf 88520954912905) (lf 138551351017536) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558569) (lf 5839151123) (lf 811059)) (node (lf 53330676293661) (lf 95507501207548606221221916) (lf 68725987057755) (lf 3244303)) (node (lf 1384489) (lf 13356277955) (lf 141302345490641) (lf 3342661))) (node (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 15906480325) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 14295793812) (lf 1794235)) (node (lf 2617548835) (lf 9298010295745849426076) (lf 123709890977997) (lf 3211553)) (node (lf 828759099802173576) (lf 125908377182403) (lf 6913024035) (lf 3539285))) (node (node (node (lf 810733705035423890) (lf 125356405981236) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608782356) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 10805813403) (lf 136354072559706) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 53332287348821) (lf 141304224686305)) (node (lf 10773348923201055662114) (lf 106115691372703) (lf 8265136760400524181660) (lf 3244331)) (node (lf 3020251173) (lf 113812943986883) (lf 6913024071) (lf 3539297)))) (node (node (node (node (lf 13423018121) (lf 3506553) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 114362699792580) (lf 8121000009)) (node (node (lf 118209782210711) (lf 128655343566906) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 10805829783) (lf 138554169589866) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 1794139) (lf 3514795)) (node (lf 96218610196643) (lf 7121298999747529801888) (lf 1008928926708908190) (lf 3522875))) (node (node (node (lf 1812111379) (lf 109961363914776) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126824) (lf 6241787981) (lf 62129722712165)) (node (node (lf 828750302635278484) (lf 123158724870216) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136297) (lf 48933972369429) (lf 206716306915384)) (node (lf 123705863954589) (lf 103916399665325) (lf 51133398294557) (lf 3227925)) (node (lf 26940786647049) (lf 1613893) (lf 1153045214564942032) (lf 3408201))) (node (node (node (lf 10182836931263069331474) (lf 123156577386536) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959873587) (lf 5436465223) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 47834326425623) (lf 208915598770236)) (node (lf 6644129827) (lf 35738356244527) (lf 139103053766869) (lf 3195173)) (node (lf 58827831894059) (lf 125908377247941) (lf 6778806309) (lf 3490135))) (node (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 1712209) (lf 62129856929895)) (node (node (lf 12684894365) (lf 126458870415456) (lf 12684894365) (lf 12684894365)) (lf 7084382990303170461848) (lf 53332287348809) (lf 141303956250817)) (node (lf 99517413499043) (lf 864796144299327646) (lf 9298167940976408625308) (lf 3211569)) (node (lf 7315234853) (lf 127007486189767) (lf 15973802182) (lf 3457387))))) (node (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (lf 15906218155) (lf 127008023109831) (lf 8121016421)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 8117414157133615939732) (lf 128658162139236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405299277976) (lf 66526426882073) (lf 1157561459784024256)) (node (lf 125906229469349) (lf 11806208975238511067168) (lf 53332690001999) (lf 3473717))) (node (node (node (lf 1679533) (lf 3391869) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 114362699776136) (lf 7583899689)) (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855785096552431766) (lf 1080987069898653896) (lf 1153054011731837136)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 12765570287955625000986) (lf 3195149)) (node (lf 127005875314855) (lf 9445602263833815416992) (lf 12986944728738600517664) (lf 3375425))) (node (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 14027432139) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 136352864600136) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 12544200349672429731860) (lf 17181909176)) (node (lf 123705863938201) (lf 139101174472885) (lf 53332555767837) (lf 3408153)) (node (lf 92919941079177) (lf 55531042086981) (lf 1153045214430625952) (lf 3211601))) (node (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 7449731143) (lf 132507057823917)) (node (node (lf 6241361947) (lf 126458199326806) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 12617996333166656798742) (lf 17249050845)) (node (lf 93469629776035) (lf 34638576148511) (lf 139103322218709) (lf 3227943)) (node (lf 102816082649251) (lf 47833655337027) (lf 130307497435301) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1646665) (lf 7584145449)) (node (node (lf 118207768879251) (lf 1490998) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 123709085573325) (lf 1080995317913600174)) (node (node (lf 2080595991) (lf 1867876) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 66526426865737) (lf 3219847)) (node (lf 1026919682631049378) (lf 106115557171377) (lf 123710025195735) (lf 3408183))) (node (node (node (lf 148439304618014) (lf 3506557) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 128655746220096) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 5704933395) (lf 1153054011731607728)) (node (lf 8191210140627843104918) (lf 68723839311901) (lf 1810525) (lf 3326221)) (node (lf 819750800968704162) (lf 6644342851) (lf 123710025212113) (lf 3522881))) (node (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 14832771277) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 119860995244116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 121510330671253) (lf 2072763)) (node (lf 1008894837821505688) (lf 139100905971869) (lf 68725718556701) (lf 3162395)) (node (lf 828759099802173604) (lf 125907571876035) (lf 6778806307) (lf 3391829))) (node (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 14966989007) (lf 139104127590573)) (node (node (lf 4093878293) (lf 138552827412566) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 14430027926) (lf 141304224751857)) (node (lf 29140078370853) (lf 106115691405487) (lf 139103053717709) (lf 3457321)) (node (lf 1053944579064430763) (lf 56630687883331) (lf 129757741613220) (lf 3440993)))) (node (node (node (node (lf 145140367032329) (lf 3424633) (lf 145140367032329) (lf 145140367032329)) (lf 3288719399) (lf 114912455614661) (lf 8121098341)) (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835849238) (lf 132506252353743) (lf 141303419363565)) (node (node (lf 6375596055) (lf 1884262) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 53332287234073) (lf 3416479)) (node (lf 56628540137507) (lf 141300197728433) (lf 123710025162911) (lf 3359035))) (node (node (node (lf 13825851550) (lf 98966247473176) (lf 13825851550) (lf 13825851550)) (lf 35737416622121) (lf 1679437) (lf 131407411765419)) (node (node (lf 101715631349909) (lf 1572928) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558553) (lf 6107586627) (lf 679987)) (node (lf 53330676293657) (lf 106115557187765) (lf 53332555816989) (lf 3260687)) (node (lf 26940786663461) (lf 13624713411) (lf 141302345490593) (lf 3162439))) (node (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 15906611405) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 128657088397396) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 120960574849172) (lf 138554170359994)) (node (lf 2885984291) (lf 9298023808193998979228) (lf 139103322218715) (lf 3244321)) (node (lf 828759099802157192) (lf 117111747322053) (lf 7181459523) (lf 3359063))) (node (node (node (lf 954848893111279762) (lf 1474612) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363446580124630417428) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 10537361557) (lf 138553095848026) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 48934106603593) (lf 141304224686273)) (node (lf 95119098552483) (lf 105015911309487) (lf 9298167940976811344028) (lf 3309867)) (node (lf 7315234859) (lf 118210990497987) (lf 6913024039) (lf 3424613)))) (node (node (node (node (lf 13423149193) (lf 3539321) (lf 13423149193) (lf 13423149193)) (lf 91277957943850287122169894) (lf 936859236700815496) (lf 8120999977)) (node (node (lf 819742003801809042) (lf 138550948364346) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015642742935) (lf 132506252353737) (lf 141303419363505)) (node (node (lf 12819112095) (lf 1917034) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 51133398278171) (lf 3547567)) (node (lf 100616656707747) (lf 9445602264933595545776) (lf 1008928926440472734) (lf 3277117))) (node (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 7315529805) (lf 68727060930667)) (node (node (lf 828746454143238280) (lf 125357748158536) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136281) (lf 51132995624981) (lf 2097401)) (node (lf 106113677910169) (lf 103916399665309) (lf 68725718605901) (lf 3277077)) (node (lf 3288670245) (lf 46734143692867) (lf 1013431976714698912) (lf 3539273))) (node (node (node (lf 10182981046451145187346) (lf 125355600674856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3691405347) (lf 6376005711) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 1736788) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 12617996333166656897094) (lf 208915598639164)) (node (lf 87650737709102135901454371) (lf 35738356244511) (lf 121510733455517) (lf 3227941)) (node (lf 58827831861283) (lf 954875284611965122) (lf 59930162520133) (lf 3539287))) (node (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 53331750412365) (lf 62129856929871)) (node (node (lf 14832378013) (lf 136354475212896) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433594024) (lf 66526963769431) (lf 141303956119745)) (node (lf 125905692565667) (lf 860289795624386718) (lf 1826911) (lf 3244337)) (node (lf 7315365933) (lf 127008023060679) (lf 15973802150) (lf 3342701))))) (node (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (lf 11879686309) (lf 963883583378350274) (lf 6913040425)) (node (node (lf 10256777031044749778962) (lf 131953610063926) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 101167217803412) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 53332287332425) (lf 3162371)) (node (lf 125906229502117) (lf 11806208974138999439392) (lf 53332690001951) (lf 3506485))) (node (node (node (lf 13691617436) (lf 3416479) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 58829979623499) (lf 8120770601)) (node (node (lf 84628054252196339615170568) (lf 123158187999296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465886920854) (lf 5839167571) (lf 1153054011731837104)) (node (node (lf 12819095703) (lf 2031736) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 12765561280206010400794) (lf 3244301)) (node (lf 127005338427555) (lf 4765294659) (lf 12986944728738600452128) (lf 3408193))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 13758980293) (lf 68727060930637)) (node (node (lf 50031738740763) (lf 138551887888456) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 12544182333624451366932) (lf 17181909176)) (node (lf 123708011454621) (lf 139101174472877) (lf 68725987057741) (lf 3424537)) (node (lf 101716705222823) (lf 11953940561512800755778) (lf 6913040483) (lf 3244369))) (node (node (node (lf 117108525670547) (lf 1376296) (lf 117108525670547) (lf 117108525670547)) (lf 33538930286643) (lf 7449862223) (lf 139104396091597)) (node (node (lf 2214830101) (lf 128657222615126) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 122609976533143) (lf 16980353213)) (node (lf 1351717) (lf 11732417495893935505438) (lf 123709890928797) (lf 3309863)) (node (lf 129204361715875) (lf 47834058006599) (lf 15839568068) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 44535120453701) (lf 8121016393)) (node (node (lf 100615985504407) (lf 105565599039546) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 132505178595533) (lf 1076488969238724782)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 48933972287513) (lf 3227907)) (node (lf 1368103) (lf 106115557171361) (lf 123710025195727) (lf 3424567))) (node (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 1053955576194228418) (lf 13355938164705535475786)) (node (node (lf 101715094462613) (lf 131954281152576) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 6107619411) (lf 1153054011597390000)) (node (lf 1318945) (lf 68723570810925) (lf 53332555817045) (lf 3162383)) (node (lf 1035923583082487970) (lf 5033746499) (lf 141302345490653) (lf 3547567))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 1080969475564880044) (lf 15906513101) (lf 132507057873125)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 14765695172) (lf 1925339)) (node (lf 1008911880453079196) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3244315)) (node (lf 792726454291169416) (lf 117111747289283) (lf 7181492323) (lf 3424597))) (node (node (node (lf 117110136316053) (lf 109963242962996) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286613) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 6241361941) (lf 1753174) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 122060220711062) (lf 141304224751841)) (node (lf 55528894308389) (lf 106115691405471) (lf 139103053717661) (lf 3506473)) (node (lf 1053944579064422562) (lf 56630687948871) (lf 129757741613220) (lf 3490145)))) (node (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 110514274869385) (lf 7584129097)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 6375858207) (lf 131957099724906) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 66526963769369) (lf 3449251)) (node (lf 10846928735012546469922) (lf 141300197728417) (lf 122610245099727) (lf 3391803))) (node (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 6107586579) (lf 203416228479026)) (node (lf 10625612834976808796184) (lf 106115557187757) (lf 51133398294605) (lf 3293455)) (node (lf 3288670247) (lf 13624729795) (lf 141302345474257) (lf 3227975))) (node (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 120960574849172) (lf 2072701)) (node (lf 6644080675) (lf 1564735) (lf 123709890977949) (lf 3277089)) (node (lf 1400875) (lf 125907840344261) (lf 7181459491) (lf 3408215))) (node (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464594523139899412) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 14832345243) (lf 1785946) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 66526426882133) (lf 141304224555201)) (node (lf 99517145063587) (lf 105015911309471) (lf 9298167940976811278492) (lf 3440943)) (node (lf 3288703013) (lf 127007083520195) (lf 13208364209366475784230) (lf 3457383)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 936859236700815496) (lf 6778593321)) (node (node (lf 963870386419859607) (lf 1523770) (lf 963870386419859607) (lf 963870386419859607)) (lf 104465954168998) (lf 1008921229322191048) (lf 132507191877809)) (node (node (lf 14966595743) (lf 136355548954736) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 52232909905947) (lf 3383707)) (node (lf 127004935774371) (lf 9445602264933595545760) (lf 1004422578034032798) (lf 3162431))) (node (node (node (lf 5570207763) (lf 117657945423896) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 7315497029) (lf 68726792478821)) (node (node (lf 828750302635278472) (lf 126457259802696) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953542185) (lf 51133264076821) (lf 17181909176)) (node (lf 123705863954585) (lf 139100906021045) (lf 68725718605853) (lf 3326229)) (node (lf 89462576903014139050622984) (lf 46734412128323) (lf 1153045214564941984) (lf 3490125))) (node (node (node (lf 86321931657363) (lf 126455112319016) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 5302214727) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 119861129461846) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 103366625961301253300994070) (lf 1711436585126035516)) (node (lf 11208532131) (lf 35738356211759) (lf 139103053766861) (lf 3309861)) (node (lf 10994736874783114616866) (lf 1026932878649893058) (lf 59930162520101) (lf 3359067))) (node (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 53331750412361) (lf 62129856929839)) (node (node (lf 12684861589) (lf 138553498501216) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594008) (lf 53332287348761) (lf 141303419248833)) (node (lf 125906229436579) (lf 1581121) (lf 53332690034775) (lf 3375413)) (node (lf 11879686315) (lf 118211393151171) (lf 130857387475110) (lf 3285391))))) (node (node (node (node (node (lf 141841429446674) (lf 3424627) (lf 141841429446674) (lf 141841429446674)) (lf 12685025453) (lf 1035941177416278210) (lf 8121098343)) (node (node (lf 87421443301523) (lf 136351656640566) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 12396716465226540220488) (lf 132507192058031)) (node (node (lf 2214846487) (lf 136354743648356) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 66526963769429) (lf 3187075)) (node (lf 810742502202319010) (lf 106115691421857) (lf 52232909938767) (lf 3522869))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 16040452267) (lf 58829979639883) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 125357211287616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 6107603027) (lf 1085498367919390896)) (node (node (lf 14966579351) (lf 2064508) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 14967087323) (lf 3260685)) (node (lf 127005875298467) (lf 5033730115) (lf 12986944728738332016672) (lf 3440961))) (node (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 14832738507) (lf 68727060930605)) (node (node (lf 50031738707987) (lf 1638472) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 12544200348022960848916) (lf 2072811)) (node (lf 123708011454617) (lf 139101174472861) (lf 68725987057693) (lf 3490073)) (node (lf 101716168335497) (lf 112713432342723) (lf 7181475939) (lf 3342673))) (node (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (lf 31339638579221) (lf 100949364644900102929465414) (lf 139104396091565)) (node (node (lf 4093911069) (lf 131955757547606) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 14899929286) (lf 141304224653533)) (node (lf 29139809902627) (lf 11732412989545260630046) (lf 139103322218701) (lf 3375401)) (node (lf 837765199746654370) (lf 56630687899719) (lf 15839568036) (lf 3375457)))) (node (node (node (node (lf 13020446866) (lf 3375481) (lf 13020446866) (lf 13020446866)) (lf 15906349229) (lf 4899528713) (lf 8121016361)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 123709085573321) (lf 1974385)) (node (node (lf 6375596059) (lf 131956831289446) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 66526426865689) (lf 3260675)) (node (lf 30239724216359) (lf 141300197728441) (lf 123710025195679) (lf 3506487))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 1053962173398221003) (lf 13355938164705535475754)) (node (node (lf 101715631349911) (lf 136352327729216) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 5839151171) (lf 811091)) (node (lf 53330676293663) (lf 68723570810909) (lf 53332555817037) (lf 3211535)) (node (lf 1035927981531652258) (lf 6644359235) (lf 123710025212065) (lf 3178821))) (node (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 1080969475564863656) (lf 14832738501) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 14765695124) (lf 1925307)) (node (lf 1008911880453062808) (lf 9298023808194401632412) (lf 123709890978005) (lf 3277083)) (node (lf 828755251310133384) (lf 125907840311491) (lf 6913024067) (lf 3490133))) (node (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 6241624093) (lf 123159932829786) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 122060220711062) (lf 141304224751809)) (node (lf 55528894341157) (lf 106115691372719) (lf 9298167940976811344076) (lf 3162411)) (node (lf 1417261) (lf 12027736546106405347394) (lf 1892455) (lf 3514795)))) (node (node (node (node (lf 11275534473) (lf 3473785) (lf 11275534473) (lf 11275534473)) (lf 4228243499) (lf 114912455598217) (lf 7584129065)) (node (node (lf 118209782145171) (lf 125356808634426) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 10805829787) (lf 136355146301546) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 66526426767385) (lf 3482023)) (node (lf 10847144907794660253730) (lf 141300197630113) (lf 122610245099679) (lf 3440955))) (node (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 5436448837) (lf 1941613)) (node (node (lf 720660063086346376) (lf 117661166649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772715033) (lf 1744981) (lf 2039929)) (node (lf 10625756950164884652056) (lf 106115557187741) (lf 68725718605909) (lf 3178773)) (node (lf 2751782921) (lf 111063963566275) (lf 123709890896033) (lf 3342663))) (node (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 1695823) (lf 130307900350669)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 1761367) (lf 208915598770268)) (node (lf 2886000675) (lf 35738356244535) (lf 121510733455565) (lf 3391779)) (node (lf 58827831877675) (lf 125908377215173) (lf 1876069) (lf 3424599))) (node (node (node (lf 954862087519273109) (lf 105565330604086) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608667668) (lf 16040845519) (lf 1957999)) (node (node (lf 10805813397) (lf 125359358771296) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 48934106603545) (lf 141303956250849)) (node (lf 125905424130211) (lf 864796144299327662) (lf 9298154428528259072156) (lf 3178801)) (node (lf 4094009381) (lf 118211393167559) (lf 131407143297191) (lf 3391851)))) (node (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 110514207752328) (lf 8121098313)) (node (node (lf 963870386419851410) (lf 109964048269376) (lf 963870386419851410) (lf 963870386419851410)) (lf 104465954168982) (lf 1080978823360118984) (lf 141303419347153)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 50033349713947) (lf 3227913)) (node (lf 100617059377319) (lf 9445602264933595480224) (lf 1843297) (lf 3277119))) (node (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 7315628109) (lf 68726792478797)) (node (node (lf 828750302635262088) (lf 128656283091016) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953542169) (lf 48933972254741) (lf 17181909176)) (node (lf 123708011454623) (lf 106115557138605) (lf 53332555767885) (lf 3211543)) (node (lf 97318121824421) (lf 55531042021443) (lf 9445746397716005126304) (lf 3408207))) (node (node (node (lf 99516071190675) (lf 131952670539816) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 7449731147) (lf 139104396091621)) (node (node (lf 981886983818403986) (lf 123159664394326) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107875993) (lf 12617996333166656897046) (lf 1711436585126035516)) (node (lf 11476967587) (lf 35738356211743) (lf 139103053766813) (lf 3162407)) (node (lf 96218878664867) (lf 1026937276964839618) (lf 6778560549) (lf 3391835))) (node (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 14832345237) (lf 1835104) (lf 14832345237) (lf 14832345237)) (lf 9150418326558640242840) (lf 66526426882121) (lf 1157563659344150720)) (node (lf 99517413531813) (lf 11806208975238779568176) (lf 53332690034767) (lf 3391797)) (node (lf 11611234469) (lf 127007486173379) (lf 15503769766) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2afe24c85be8ca7194432980248e5b1cb40154abd8a8e0cbc36d4abb81da09c2394c01d0fca1ca255cc4ad09b5035e06b800e956f18ec36c48cb8a62232a55ac11d07412ace4ca87d48e671ccc01547098e12001a558c21504260a32557c04b04e12ab602280f300e92aae00a80b49553005405e4aa78a621b5a411c82510461b62552c18313ad2a8e08b80f102952a8625688ca953f1bf454ec49b0d55272e1ea85e48cdf198c4e5466d8cda008c33747b3903a1eca54dc1a305392a660d382a48ce3008400f867086f3049409484e886ef0de40168376952f01fc28084e0952b101423484750d4d2a4e1ba895e95230c44367822703d115a62b6856b0049159e2b3856900492a3e2788a3a951b0a1414080fd00e52a2e1b8808d053d22ae368889c9133226418b88aa95130ac4543c25906ae0a32542c8050d692a0e0bb85e6947b14142538a3c9503081c1a64a4384a6094443a490d8b8a171c4864a299452290c51f472d903a1cb253fc3b3085929f635a8a4309b529ee129826e94f318f436b4a778c860f0453ac6d7138213023e6c8150f991fce40a87f28e8b20543a24a738df21aea3c8c7ad0f2129c60c181c894db20945364a4b89f2292a537c19d0bf529b641186d68fff20043ff49df93be13024bfc1830bd11f3e3e7897f04e11cc6398802a8fdb1fbc3f64a6b8c761b5a534c133147e1f9e3f385a294cf18dc2f34a65863a1b6a3f3c79f0fcd298e36d816d14c320b43c3826e94bf0c9c2d186db14bb26543f44a5b85c602f252cc25104dd29560258a5494af0bec036830094ab0ee42684a5387f61082528c509149f04cc2d14a4d8a0a292e24285a08f1b20543c64a498a1e0154389c7130985291e04882db0179291628782cd0d711e3e3ec87ef0f1d290e3ea8825100929063cf880e947f01fc26f4a3d8782130251dc4a5098128e617686bc946f129426147ab834e17fa38dc71b0f5528d612c828e94670a340d9837e946312bc3824a2f80fe28b61ab828e8f1312a4255894e8e831e244178740945718f436c4a2984b21ad2397c0070ec21c2640f870883ef1cbc01541f583ee07d41c24a2784a20a3a512c3150701288e1608253062a09ba390c7210039250e19382c114361b6a409c943102528862528a1f80aa130a383c2c70d711c163838704943b0f9c26d4a1b904e1c5638a88130d71286619386da942f01541384429885210944a74a158ada26c24e1c4991385284e16c8a11834607424c3c347130d283e22684490bc9283634381a50bf5278e20189e29417114c01285690ce928260688528940f113c1ed4a05813200ca501c00d080228062fc85ff0d0e06aa4ffc6870d5527f6463861d121527ee1618011015127e608c8125073d15762af855c93ef0bc40a380bc93eb0d0c14149f387f217e24aec68712b927c6123839a93df0b0435c49ed8d5a088c35149eb82ea27a60cc81ce93cf16444f2c3f709d9278e34285f893c318dc2f249df92fa20423e9c2ef0d7d1c7638e87d309b51f5e40a87d68f3f20bc3e947338e661ff43cf49dd8306179a4edc18313b319342f3498f85ca263a3f1c81d0fc5275e199828093ab0b94123839893a70c7418649d1890a169a3e5c7cb104a1fa24e7c3b1080d273616b86c09397198401249c992821b6a4e3c3d70bc9271633286ac9387198435649b18cca26c24a0c9410f0127064a087cc937f0da414f49bd834617ea4ddc3fb0bf126e611480328e331f3c36d8719105526de16b86be936b1e943bfc8250efd26ce2c584e89363199c01247478fde1d1a4d7c3d3099926b63c4882f0f4526ae38a88128e9720743a549a9848e0e824d3c27f0bd526961ec802493470b5c14f476b862e1b6a38bc7170ed5268635a877d105e200a4cfc3cd09992676335802493370bcc35e499982be07a24cbc811132b209441149938df61aea4c8c2e90d79263e12383a2931b262c13747878e361e1a389c7130f95262e3bf87138e26262640886b8930f0d1401249858e321f3a4c1c27313031f3c4bfc7ef0f0925f641287ca92f70bb436049798a621b6a3b1c80d0ec525de16e86bc8f271c743c9497587f613aa4b9c2e912e31be435e47b5901a1ed22c3c5cd0d690fb6256858707da136a4acc9590efd25be37b86ba92db0fec2ff496b84a60c741374969889e00924b3c28712cb0d0419f802492c717a42f384510cc600924b0c5e90bce11441ed495f88ea256a4aec6850065256e116803292b320944084957907e015443747f590021fd24a3c947000d255603f828e92a71c4c3bf82708e171c2c0278709000d15762ae80248e5f1cbc391c01d0e161c8a382c705000d25460278057129f001c00e8705103a1c823e0c0070f822074382465d905e1e2232dc65d0cb600924a6c64312970c9c36c494987f6139a4a3c02b0e12207c39749458e5e00aa4a1c6d712831c54413493f85be02f249ec09109d524ee0d185fe926701b4268492f856a1ae2496c92d125e24cc0c1893990ee24de165884e926b234430388d4926724bc15c82b503062142498c93111be144445b493189f613fc45c492f854e0a04496c92d10ee0b04433492d855e0ad44354911925a241c4888601123924b649689010c0e2412496c6030c26243a495c8e109f623da494c9291256232427d88cc9257141c27a88de9253235c47484f111f5) (q (ReplayFast.packedGroup 6 0xb1435c89591655262e162898a800f001c4394b6b863e1b640f9830a96d3145435c4b67862e04cc1c04b658d72144457b88c6969b13ec47648cb8a82232a57bc3d70bd1042e07d80be800f219457b8006807f042c01f80ca962714ac2674007969a23fc00388650f662c4a208c6cd123504460888109014d0f9623e83e508212d8e4858b618c0a244a3d9c8db04a60c7430d890b16c2209c3c089ab04e21ae402585110f6613425b0c61b1216236c532852b16c21e1c40d86b90a222d444634b61863a236c1298b2496bf153438887e096bb145438344818a8a12025adc0370962137a5acc2450d592d5e23e85a696ab18ac0ee4b5387ae17b25a8c3d709992d3e1e884cc9317262c58e4b4d800e23fc4328b4d15ef0b1415e82c3124a2bdc4594b4d8a82299441389ab166a2c4a255c4ab009e130a231c46309b52d2e2e585c90e112d2625484ab0e112d1e2fc840112c12d160b081e696870dbc0194b31862a2cc25a0c4a511d92cfe459835711152cf604889749677100c01943ab87561ef259cc4ab009e1c4a1dec4a9077a1302519c80f1036197438d8a32966f0ee42f54b358a0e1ae2599c4a90ba61caa598c05515ae2cbe4da8270965b129426f412f862a04bc1c04b2b84a60c6c594c05704e12c9e08e839e964b09c402584ce800f001c591c6c9124d2c8633f85f8963f0ec42774b1d858a0c6612983188f131ae430d860f0c4a188428a88cf11a222d446a883b07f626ec32f86870bfe179c0ae893d035505ae0b3816b0f11260e02a8983143d2c6e1dc85e8963312a42558704943f142450f4b17896a1c320d9c1b315d52c5631288ba96271aec4924b118fba1f7c42582e311152c3e04884e8961b174c584c4b30f79001e35d8007124a21945848b0b8c1e244a584c86516022c12583c865160b18944634b038a5e120624085a0960325244ba89bb08ee049c2cc4aff8bd21794106818695fb283c24e494781220a7a18cc3190f5f05ac1374459896a12cc0628946800f1ebc00385d715da1aec494892511fe219447688db11ea11644394a4b858a1ae238ec71d101d24ae2628273077205942f447b78f6e233427988b88f6f13c427c88b4800f1aec003475588ea1012003c7af124e21cc576892511fe219447688f5058a13ec35c88110efe001c51181650ea91ece1eb88c68eab179c32f84578c422482003c4ad04a6219416288ff09f61ae440887bd101e1e7c26d83af07c2137c40c87ed0efe22cc3aa86c70b9a1754489892b1242244c1f084b70bf217fc115868b08ae11c457e8007006a020400781a71115001e00387050f6e1cdc1f78a4b0a6614bc3d9816b0e4124ae32f85e70bf217fc0ae892a95fb0f441db492b8cbe1a142f385e5030e0f5c1ec8245093a1ab23d7c90b0d76249c47688730f5e23d412984ad0e4e203c4928865058a24aa57dc05b15f31c3c39d4af78d7e212a57ac079053d2bce063894e8f67094c299852f0e420c6413a8a7b006e0b0c02d47af8b8e1d56363891a88b30b1412984a50a5a1ae4408880f103225f43de879f0fda136c20685a0886f08dc3df440d875e116426184c1009e103421b87548d7f0bd435f4755878a1ebc3d987050ba20fba09ac1350e221d5222ec45d07de001c3db4af187861302577c4ad09bd1f9618a87e495db23fc476857d11e92bae12c828c95d313441d884ea95cf11ac239842095cb0d5c18b837e92571ae4495861b10b213ec42b4ae3890611fc0fb4adb80de0d0414144e380fe138a427cadb109e0b3c41a4adb85760ae44184a8591fe14c447a49159216241630d8864905f089c1158162904b246c31e890a903f246c48588b3062e28aa40ac815122a18f448248099012207c2888517107d207e45c85151071202647d88490a26230a403c809100d207640e884f056620c240ec2c9056220d240ac63b0c86240a404c80911be140c41f480d89a203fc266480b812e0a7a404c4fb0a2a20f2403c8fb11d213f44244803863a190c3fe89410db1136626c82908fb3057c3ec47fd82da25aa3f7c2850506082c0c447e584a60af40b6826e8fbf0d5c158837e8fbb04cc16483848fb307fc0c347bf84b20d5c1588191051a26b41bf47a1843a2b6a00ec7a10039001e3d080068e7b1e8439e402b8fca00aa388c7fd0e211c3e3fe870e8e1b2034386475b901a1d6a39cc80d0e711c7e406871e8eb3207c3ac479d903a1e723b7c81d0edd1d7e40e875e8e57205439547bd904a2a120adc82502b51eb641287de8f2b20943ca4727905e1c9a3ccc82f0fb91dd63d687988e931eb43a444418fde11023abc7ef0fb11ad640586b48e6b202435a472b900e1ad2393c8030d69119e3df846688831ef4220421b8eea086a0adc75702b500ae39a802a803b1cac00e47258e4a0072388c7270039001e38880068e1f1c3c003470d8e1a001a570c45300491b0e17b86c295bf0bdc5544a8b85b62a2a4f7c4fb13dd2a961728aa494ff111453f4add915623d256dc1fd04992b6632b85e695af04cc15f838095ab008c1a94805828e170a2c3c825100a161a569c14107452b4623b846b0d552b3e352846d0d592b3600a842090030ab44aa47f990021fe2411c8230d712b2e00a80be959306341f085fe958f06040e94ac5830200923c0c8150f011fde41287f695870f542f6482390462042560c4ad1191) (ReplayFast.packedGroup 6 0x107c5bd84228f971f2c2d1494f87860efc4a74be18e4e2082570c20d15c1195e32c865700492f7e036828297bb008400f867486970d241a5802497b71e4435a4bd9894e14b450f4bd78ab623d25eac05d001d27be25284f713dd2f4e25284f700aa2f463e784c4979f0ec42044bcd895a1caa5e5c4f71441254e4a9878a886f0c5c21b4bc9823a05225e3c0fd00492f1619686490db12f0e2e582550f792f0618e8537130309c44c084c2977f0b9c4eb4bbd823e026a5ddc28f04320a421f1c4af07c613825dcc04d04ae09c25dbc6f912ed2ed626784d1020226925d9c015083d2ec633f85fa975f209c5324bad8a2e1ae25d5c4eb08e6273a5d4c5170a0223a25d3c3d90bc92e9624c85c29747129c2914ba1808601c24acc4770d191c1e28780550e0e256413841f182a607c40ee415582aa05c25cfca410d712e760b28a66973701540524b338df61afa385cb330baa1c2a5ccc77510592e5e4c28734972b051c2de4a17857e285a5c4c3b107b92dce2a784ce96db164c2c88032933b19a44ce4b438ac6133a589c147148d2c461a2856695f700743e349fb8a6a13024f7c0550989001e00388728f7f151c3d9c3210db5191e18f84838c8e1b620d9c2c902660e0a0b5c371168504b61d9844507b9001e003812d10ca05ac49281b3054e1b020d9c86502d624940d9890b10061ff449087870df220b4532881f0d9a2a120d9c86502d6249418e88ff03661e143c38747105a299436c852b0a8218dc46d8b51118e120c2678513099a1ecc42544838a5623fc2a088db0c6e120c4258b13099a1ece030806b07a20f6400787a3804a14ce0bd85e68907219429588ff0a82236c5a888c71626120c025892113f61be409988b289072d444c541b390ca05ac492831d11fe094c4b5848311b615045c28a651096209c416878d0e361b0417a82e3036622ca241c86502d6249424188b312d60c7412982710096219447f8b1314ca20b438d81bb15f5120e0b5892512d6059457b88c70df20c6631189208367222c57d8357036505ae47f82c516ea1eca096c865000e249c09686eb12422cdc47f88650dde22cc3758921046e0c5458888ff10ca1bbc45986eb124208dc15e831504a609c4025816b15f61e9c3c68b7311b613c45c2850511da212c46386c105c6222c1ab87bf13de2baa0b5c8650dde22cc15e831514f605941298271009623fc0b5857b0dd624845b988db170a212c5c487a70f461e345ca84830f9a094c138804f165629ec0b283190a662db25cac4a511da2c3c274888b00f228b25c4c865046e2bea5b9c86509a20f5c4c5416b90ca1bac490816b166f185c485471f8e3e1c920b5c8650dde22cc3758921046e0c54588816a9317188c463416b9316236c43286ef11661bac4908237057a0c541298b85109605ac278850515f623b446387a70d821e34171888b06ae0a343df89ef831a25b4489416b90ca1bbc45982bd062a29ec0b2898b11b61bac490816b0907246c32a85e682d7219415e8b2b062a094c1388a7b02d6059c0b2804f063208dc59b848313de1fac3e68b6d9636130259bc865057a0c541298271009e2cac18c853309071e8c57d416b90ca08dc18a84bb02d6120c2d08b3715f72bec432498b90ca1bbc45986eb124208dc18a898b16231dfc3d28afb96221b024c5c8650dde22cc4c58afa966f1c6c3f84afb857a0c5453d81650bcd262e37788b3062a094c43282bd04e2012c37384ce825b2194492812d0f13186c485412d924e04b447f8865124a1e2440788110efe25f446d8007124e21942838b6d13160b1412986e10d8e246c57d804f0a662cdc5b2c4c116b70ee42f24b37894e2d5257dc27302ca2cdc5b94533897614cc2ea872694970ee4519c4a7098127be29985a109061c8458c87050a7f174c39345338a7e12ec3928727075f174c38641b98a5a2d52096c865124a0b1449388ff04a6001c5c986f311660c5430d890b0cbe14cc408881910361dfc3a3871b144604b42bd81b910960ebc587888b06ae28ca0dcc8b3062a219449282c5144623fc050851502662b5c3ee830306aa0d5c0dc888b15ea029a1d7c6c915d904b647f8865124a0b14493800717261bcc459861b1216197c29988110efe12dc5ca884b149604b447a83af11d914ce35c851105f7271c463412d90ca249416288b3062a186c4858253144609c40b2804b16ca133c26888190a560f5c3f6801b118e14442d1812d017e02dc04882fa875f0c54162825309f627bc2568811101e1c9c3bf87ad0f3e288c138853309b6059c5ad83af15f5292e16283150c36242c47f825317122e2c463804b0a2209c44ac8a4a96ff0f8c5bf4b95862a2d74408881b0efe1c6c51181bb0fb92e4e432845712492e4629584cc971f00dc0424b8d8b8a244a5c5c559099d2e262ac8b5096ab1b2447a415982b22d525c3c9950f1525064a08a64970b0b0c50b4b83928209c25c0c3d709a12dfe25784da96f313a4267804316f129765328a5d0b412cc615f8b3096fb129426d4a5b8122296a5bdc46909412de626784cd157601c41d8852900421b34237842c96ef19342f24b758a822cd44cb8a6496e71324262853f02d51e261628a4b0a0e1e244944b718cbe179a299c5330186148a5b7c123009110e62d384390b452aee079804500e10c6e129831b15752cc61298b3096db))) (q (ReplayFast.packedGroup 6 0x8a40d54b9997320c326a1c31d156d3506268880d00e1072611d81c8854702341514d3f8802003a69ec50f0a1620e269dc327070134e616f801b016d34de16c8d0c88cb068c16c8caf08c934d611086a89a671a1c0194d318d561a8c10482489a5f1d6c3924d2d8cde1a9a695c2d3153534a6310885c9a070c5c5b38d030f49349e0e881cf040a0932692c02507b21332546ca8d00e6007c0c44d238bf606a46514d21840a092a68fc469080934761248a949a3733942674d19932e1daa68bc86510e625fc4854d15847a1a9a689c21f0495344616d89be9a1f01a41414d0d83460a82292c5370a4926d61bf89b504dd342e17182e1002d342617086c09a0f0b4c6244d059a0a20dc15a88349a0b0b3415d88769793170c5e485b89a0726544bc41b3846e06ca680c17505011d562fd87550bfd07960f28032866b0cdc19a8024884b10940fb4a578502295c14346818d021a0c0194cff99fe216c307890099ff180c30d885c90c7242430d886299fb07ec1984bf5894a2fd45fe4cfb8d0a0fe42fe456f8b5a15ba67cc55b0aae009267bc0f917bd33d6106828699e715a43394cf1830627742f4845118910d3e1058101069d33be6068c6299db150453c4c1b8d26306a657c2a10bfe32bc2fd4ccf999e2d9a675c4e919d3010c04d4ce7845606aa672c5610aca0092570c3d716a217942f4880d15c1338e179897099c311bc1da842a99bf025c1524cdd82ee20ba06dc11f01b5336e2de869f0b75336607b814899af0fdc273410f828e1702064c5250a42043c0644cd5848a0e8a669c095001d334617b8aca999f30343b54ccd810e003a665c13f0b7933260fe8248998f06740e74cc5835217ea661c58d00653306434825910cd32fe278857d0b4128b61548a2c997b129465dcbe10dad32e602a8c9281b7011c06d4cb790d6219c419886911df0acc1ab8b669197232c466853711dd32d622585789967023c27447cb8a1204cc3e58a1e92a7254c4aa4cb188120f7e20f842108920f7a657c12512bd32b600a81d2995700540e84ca9845600ca5e0c09909d115ce46586d6881b1abc206456f8ade00842b94ba784a62f02383c2cd0e0d2d1e4dd8b4696af0afc5ab4a2189f22882191c2bd064511763308ba687cb13e41f243ad875a1172653c68718612fb616c8bec82b307cc0ac4b45844a2d120f3c15f03cd2ef60238bbc994b107c2348422994727cc0194ca1830e17aa64fc7490fa132761eb84d2951f15045474c9b801205f45464c99864e29661548a58992f18fc0fb4c95801201c238ac5070e29324e18e8bfe9923015415682708fbf0c5c3ef4c8f80da0bac1424c8d863a1b62645c18319130b9414044d989b228fa35fc6f90d7d305627d8c14990f002403a4c8586ae28d2641c2eb00da2b2a640c381070a085411c4c7f801205745464c7d84a20a4263dc3290db12006128880098f3002c0384c77887e10ec2d44c17857e305a63ac541143131ce0e981d102ba062a074c0e9070131c6193825104e129b653687d498df0cac636c54b0db531ae17186c098d3015413b446585b22a6a231c46508c5319e0be828698cb1b5c4f0c3b913c1318e18b86d895f72bec2434c618c7629d262fcc0d070131762a08a6a98b702fc05e8043013d316603684ce979f10845e7842293330da4168801f18ae03cc07b831107321b3c10e89990501315e168828298ab091c35244d98d6613620d6c2a1035a0a7a629c0ff140e3146005807298930a1414080fd1891313e1408c4d86720cec0124c4b850a0a042f385e901fa1144624c20f0049311e36b86db0c8a0c843904c4585da0bbc00b4c43845a0dec017868a9883114c0808024962f12cc58b4c3f81e2037261ec5290da2045c07880da9877003c02184ce98730fec2fc84e70d0e2db261bc6e909a630d62f182869867126c2dc4c31834217ea617c94912ea049c04d4c2d8de6091c3564c2b89361bf42e14c29803a1fec32545438262150c2d14c2788a20f72612c4450855308e103824c98431c543d341e783fe079a1c4c343071203dc1414c1f8d960dea538c0fb0295137e1728a7088c3138423084de983b0b641b48a9a814701fc0514941928225aa60dc6950b7d1cce1f384ad0afa136a1b3c73306cd306624986a2982f15045ab86b3143d3056256857d09bd304e2e785d18ba21c32608c2210499303e04889b2835b08a40d64c0d932a1e92109c21904260dfa22dc5a908b6121a605c52b0b71302627b8a3e980f14dc36d4c058dd61aea3d7c4a70a6e130a191c3230f5d1cbe397819698071d6c0b84c018f4a2ca64ca8a1881070944154835f01060a3a192c32516512896154835714491c1e193870696af0c9c02a854104e21e044138a189443160c5ab47cf80aa13dc3e78a2097ff2e0c36c40c980720322241c32d0905290635c8a4109c1177e39a86b5130a1e1c26285df04e527c637989f097fb13d435c4bfb8a921b5a5fcc2af16e92f062538bc097ef020c26f479b8cba0a42198c7110f360cc25e0c05517812fd6393880e825f0d6c0974bf3858e1c1a073c38301ce0dfa5f8c0ef01d628da5f7c31d10452fb60cf836f05452fae0b7832304dd176e4ca85db0dad2fa633f89ba8bb725f43de85db0981264637d899097cf17242e587048fbf08dc3ef4be58e6a1d5c54b4be3817e02ec08c814c96f7) (q (ReplayFast.packedGroup 6 0x2d0446388ed1096222c1f38be49d2f0aa415688369d2320b438d88ee951309645ed8a889b271b0448989271d2a23fc44e8d931c320b8417b8a431d21364e16b82ed1b26236a74ac2e905e635f26c9c5411166222c6c988649d271e345164e9191b63a2e4598e8b10e503ce493854111b5011602280f300e53a3e17b86c09d1b249c459884b10e6094c5ab4e8b96ae212a598c8db116638344258b3110e53a26229844b0d591876463861d10c92e5e5cb84c09d0f22744858865111621cc15588029c3338644854e858b8a242a741c25310e519e633c891a9d030f044634e7f840a081c1434e7d8c12231a73dc90b0c02248273cc9ad15110a4e54b807f056e0a4c3ed4be584b22f9273bc15d001d39d6102820b073d39ce27a88d4997b150465e4b9984b20c5c6318357173139c6238842c9ba3060c6e84e6f82fe380a71ac47508e238d23a8c751026d18ce31981629cdb046c09280bc866303ac1984e1d84820e62705c2c50ff933b645d8901119e2874470463d9132382c6b78e1d0c7a318c4508ced114939ae0a285be9cd30bc41d04e679b8a1b62732c08b001d398e08381369cc3145428788cc9cbf0bac0348143159538ee1b68e3a9aa3303c499c4f511d907264998c591aa235d20ccc1990391289e1578a269cbb03dc07c82829cb71bcc37483a3028226c258cc72104c32c6413087049cb30b1c4254b2782522c9a72bc2530e4d0a4e3c882929cab199c1a286e886d70cd41b5839e9ca70ce46f54e51978a1c82727c6fd131d393617881470745375e6eb888e8657018400740e990361c6c4088995065603a436d4c6d865e31b2725c54b17e21b6a6a7c6fd028e353a0a4c6f10dd103c608b80f1029139261f9800e9a7b34f441d85171169391e0b5829e9c8b0b2c16688309c87152c2a487209c8302240074e3f863a094c1854e3d8a9e316271dc36b006538e62a088fe9c6f0b9c6aa4dd58aa23752715c36b1c5538a62a784cc9c4b38a42838e249c6b0edc007435384160d4a719c8b3062e2272718cabb099d358e2ca8d629c5f11dc3454e2d90fe150443d4e2b847e0e7a714c8b50a222332713c23f0065389628588b8943b129450e493992720ad415c885088d711ac23b86a883c7078c0d280329c4707840b14e218dfa16e270fc327156d387647f854111a5078e0f180329c3706a414e4e198c0a219270bc927086f2274489892110ca22cc21b888a9b272a245c3876a8f6f1edc45b8d93119138564be8a3a9c2729944394a8983222a22434c6db1b8a21a450c888c9c2337146fe88689c1f023401944ff89fe2ea428188b681b714a406d84e8808f011c0074e0d967e2272705c89b112a15044474e09913a249c4598da318c52d065a088da9c0f01ac68d4e0590e60b044594e0385a60a02700c30b1bff04340654dcf9b9e23a446b84f710910776187830d042e07726fec327111929f612c8a7c9bf703540074df98f1a1e5a6fbc87b06ae22826fac3010fdd37ce4398df1855e0b1c41a4def82e6058a6f6c0d9001d37ae0bf82809bd3162c2734de788e229fa661c58f1985379609f8c2a9bc70c741874de1804a3306032800e9487290c66044ff907a13fc41c4dc18d0e08fc6c14cb783520a9247dc8fb1092142446b48999b821b6c53c889890df32dc4374ddf85d20a0a6eec8c71bb7248430f89249bb304940194dd78ed622825c2c86510e62e1442547cb91fe236c43988b30f96212a6eac5550049374e36d89269b9703fc6e54dbf805e36fa6e8c2d30509357e4b28d5e9b9f236c28784f5107937366d186d69b9704041434dc985aa0a126e3c1250242370a6e2c31d062e21aa6e1c049001d370644b876b114d34d61168d349b7f00c41bd4dbd84b22fd26ddcc4d050d36e64638db78c1a244a6dac8c7124218244894db3924236c64328daf8c16244a6a1c89d1a86249a6d6c4ff09ea22d26d4cda911b536ae22283b307b5350e48d89211a8621ca6d4c8c709e623b26d3cd9909d5369603180489b47246c31d89209b43094c18a830c8e0f236c44e88b310e6212c49282530e0d367e44582af10e50ff6021800e812f13a42738033012e0ff40074d9d899e366e033800e9b33025c0074d97876210126cac2eb0505364e28288de9b23242c30ac8c70c2a24826c7c90b1b1b24846c5c613124922fe45f850b11a536261938822923f14544254815902a247c48441e383c6058a48fc9190c72247a6c3c90b1b0b184c4904d838dfa1aa26c0cc63116535fe09481210a512de65bc84e69afb001c44e49d384a6274a6bdc9651af30b441404d77800e22aa6b7cd6f119d35d61738bde9a030bb4680490d85da0a02481c90d120617344804d7391fe236c27888ec9ae323b447f8a8f11b52d3647f8b4d124924c649889249adf150447b4d6d85020a1c17580729ad735ac6b6883b09fa23326b6c4f109ee20fa6b5c8df1192142441e4d6992961b5c4508d678a8222926b2c44907b5358e2cb80329ac3047c023809e821f1bf4087436186c20d8c4a24d5f83060b941444d5d8d9a23d25d2c6fd1749356e1b783a09ab3091c0e844d98faa1e2c26c4d57878e107422183b69aab00944b28d0e9aa705d46634d51889e25926a7c49b0b813536256857d09f6136a130c2610e4d352e04a84ee9a9305dc4b04af382fe0a22061c0c315e5351e1fd85fc9a8b) (ReplayFast.packedGroup 6 0x17ec23a85fe981320cc73c443785ee32aa208c33507390f9e21b84110b161b441f344f3894a3022208c4370d6e1b442798411132221ca755c2070d593aa60068afe992309446484ea78bd208342f24ea584a20aa45c14e95830a0a1a21bc4370da23a543604ea38c86242a750c05504e93a7e22986729d3b06bc0e84de381220b8c6f18946847b08f46c9c19f03a110de3688d930d923a7474f8be512261b041538437124d3a7e4bd8d929d3b27346c9c6d10d92364a74dc6ad0d46088c1244e8b9d1621ca749c01d0f620f12250c421083e11242504b3191fe2cc444e4e8d8e021aea03bc0ff00ed3a2e1288e8a9d0b06042f6455f8abe15744ce89769cf7088c0e84de393720a825c1cb830db537364138dcc9adf0bd4360490d830624326b3c825124d097612e870c95bf236c56f88fe99db0dd404989a298f7017c043804898eb19844e54b85803e06144b14b33989a313c141818500d2009256fc541124d0e0e1ae823507052ad663a8926956731ac4454a3784a21caa3e9c3a304420e72208c89d10e628dc364891308220f9c46d8b4111da15ec3e989cd1c2e27b61768cf08fa71bdc3e989b7109613dc4f64a37922621cc7428e7b0dee26dc37b87d3146d2a3e2a0897d132a31945474a5d83063344514c1d3039e087c0d7474182660acc5178741014527b64458a291095278602f800e934328fc3c78a2e8d63318c6b386d68d071bf411f864d0d061a92279c6b109e5254e485865512351ac648984118b9a1042279c913113a1b2463d86b1124e163c2c6857b09e6236c37d8b3313360c741298263168226845c244f391b613cc47647b79166285c42544f3894a094c1318927063a1cd4393875710421df42798e67006618dc46387b7124222cc3218a171216212c6358e9d11151ede37b849b13d91ac663d8de312261b2444e88ed14ba17145598263000e236c358857b13c22b7c3db8953124d27864f0892704c6254a559c263156a001a3dbc7b7121235bc676831d15661b6a55ac6f905e6091c568859b02522ad24f0c9091ade27844204a5d913a23b436488db0af623fc2e289270d5e098c278854110d2297441387cd0fae103426d4bcb9796212a73ec84b147e222a56fc01515ce166c093811d15bd39e615f88349bc7378c5914e55889a12826f1c89d11b623b42528bd311fd35261208181163134e609e85bc99e70f540124acd89362b3201fc74f007d0d6e1ad8da0938b125c4e24c7b87ce2492623c647188d1f3e12887ce8a4b129c292499986762662324c64918f532fe0068d48997b34e405c4c938a5a32fa516c253192528761288a2c89e713cc50e4cb984a6378a656c45319e51cce27c873298a706a459d483386fa20ca620c6f31ca913fe35b84fe987f132c6294c25822e30fa1d9c3b31849302e1078c4097a7094c2a08be114c92c661788cac94d700e40ee4a3791da227442588b31682222c12c8bdb145d25de0c085e68c3b187448543e78d920f9a414c6ad159e127233cc2711cae1df21f3c67913261aec36086f707ce0b5c74d43e787ce19e436082a70d761bdc4bb8b0f0d9a249c439889d04a620a24bbc6790d761bdc36089930d9a0a9c4bb82f71c2d25de4938a431053236c439889d1096368c65c46798d823a545e94437913a22cc47f884b1c1a222c4328e7916cd10d6668818303a6073c11d81ae87cf10dc1f38991124e23b44bb88db113a302c63588ff0a8224846b98913094a212c3668cbd1236368c33c86b104be29ac6308827105220843e687f9146e18b43178053086a0e9c0eb8b189b8b060c7014a31896228c2668c17d1895302e4bb8913113a236c44582590d9a32f24bbc43712e60f9a362c44f0bc90f9e49388ed10e6227421b86c507ce25dc37d8bb704a6254c46d49e194ca27045e549539226334465e43e7886e278449383e70df6266c6d943e78d9a23b459986fb07cd1f3e02a82ad12a50f9e521889d11b621cc44583e710960c7424d82ad18161f3a4f0c927113a23b448986c513c2371421b8cd1800e23fc46d8d7310e624842a08a65104e1f346b88bcb146e0ee4425804b0bca195c0a08cd11cf9371652188ed1226236c65ec8ff1b46246c2e68cbc93c3227421b8ce3000d10de4938437139a22745e9896f0d9a2d04489888b1236382412c8e8c87cf244c48d85cd07cd10de44e88b31b8a1b1421b88ed10e631ac12988db13c2212a21bce930d8a2274459843711d93a762f3816514b110de4398a4311b637144f084371d333a3c4254e9392de2f4a419ce97056620ca6fbc2050d592f4e6fb892693c3015415f8bd313c2324a746c5cd17c13a1e0be89609bef22746c98be51bed38661dc8d709bef364c4e688db109623fc2a088b30ed620b438d88ef1115364e44e80071d1e236c74688fe97cb0bbc3604ae395c616a23fecdf710f6228441d82b3119a2324450887b10762d9c4d68a2e8d8b249c6c98993113a242c48986c509d201e45f28e191242190c21b888b1166318c4bd8259104e3a4c43946c5921622744898d931d321bec4bb85c51b263a6437d8be50d8a0a9c17482f314862d0443986b51d0e1e1c3fe885e9d33242c44e8e99122528be12c82b3145d3a6674c8e198d820b8470c4e9991da1b042e288db17ca3a6474dc2ed1c2d3a662528a430e56209c733864312412f964b78d9287cf)))) (q (q (ReplayFast.packedGroup 6 0x28a40e8843502fe09fc4dc8ca9044a0094188844d0c6a240c57688ed11fe222c46d84a509e229f444e438f987a32d45e742299c9213b20d7c0b3010e27940d789e9002a0fe42108489004a05fc1208b18835f00c40438aa902760bc400a81af1a121b0c1c783971a023a720d7c087002a0bc405d805f035e3b5c48841af85e20054123849103a22c64210815d07e2003a059c01515ce021c554813b002a0bc405d805f13ee166c0cc8e49002a021c554813b13ee02ca0ccc175033200ca059c4eb0b35027e00a82f1010e02ec02f806d13d206bc0078343155204ec57983f1006608ec04f8cab045227c204fc087002a0bc405d805f00da27a40d7800f155204ec1f8803304760fd404f89b909be10dc488409f810e2aa400a82f10176017c03689e9035e003c09d83f1006608ec1fa834301661bbc04f81831221027e00a82f1010e02ec02f806d13d2027a579c01505e2021c05d805f00da27a40d7800f0686355c012817f1ad927a6178806911bb05045654409894e129446e41af82ea027e1a18d6c810f021c1788015013e00bc047808d027610d464181af001a32c20d7c09f05e204ec5658015010e0234514812504fe275421a897b1221027e04382f1002a027c5798cf712f6102401983f707e22ed40048089035e0744123891088132bcc04382f1002a08ec58c81d102ea067c204808b1c91027e04382f1002a01b402f806901560f7c1fe8c01083e0fc41f98033013e08ec6c943df801a05d466889e900662ed41fb83de98030ff41e38965004a0904600408785e20054789808700660fe4579842100be11b44de89bb013d021e17880151aa6021c092813b001e2b2c1fa80690842107c22489651c3a0092789c1a104760742788c3f9091210726afcd5f07aa25fa67bcdd10869300660081d107320a6c0d74c01806200b411d81d113720e62579c2f1002a2b2c210841f028211244b28af3004927ae4f58032881306bc018802d08112ed6007809f16af05d40cd81ce88131024005809e9557021c09d8aaa95c70fd46ab4a1d9536068c657490d88da11dc2e040bf817e0f5c40640bf80de007c46380bf1096287445989cd11160acc5718287121a05f44328011099e14ac2b48ce519f203d447f8513026620341e885e3001e1aec024870100f2029c3a287eb0b4616a42bd8aed08f2139c04a86111226257459d8b319d761a9a571c06f003e2ed250ec2e915b502fe747801b00de0bbc67b80be837306e446d47cf894e23d23e5c7cb09d10c9619286c08f97023c019432585c20bcc19286d11c1a22cc17688731116236c17b884b113a0c543e78a1d11d90c96176887311b60b84445825105ee212c17988b3054e23d4253832511fe3b044938327142e1df43e58726864b236c25383250d752876439888b04a222cc42588db0da2227418a8a170efa197450e807913662cc23e5c97b05c2222c17b82f3054e1aec357887304a2236c425805511660c9447f86ed124e0c9c29b8b82864b21cc12888b31096236c2cf813316ae14b45ec8509124e1f2c4c187d112fa1bac2c087870e361fa44908325070607d457145838b3e135c47a8aed0b051d96459859f09ae1b2c3688add124e2bb425685838a6229a226dc8b30b3e135c36888db168223d457683e98a5a29a2015c1970ec21d94384802b095e160c1f484da86ff0c9c11b8c0106fd3c3e3788c328b0b0b9467841099682161447641078212041c1474f0d8c26242a785c8a309ea2282740c8db1d02242a784c2b310913c1e4088bfc9e0b15546ea8f038302258a5fdc63f0c821c92472c851059e20da322c64517f5234e46984f511c939a609d8e6894eb1ff46b58a749e03209c36b4c618772318277fc75709c13a46748876a9dfb198c3534e439cc220ec283883e988f191c7218c469df705840d54ef9963205740d746df865a1b7a779c2af1de53bc639287210e1a3bc40408bba9def07fc0f44ef583060bac1404ef384a22fd276fc08d1dbd3bc6396870501021182777c61f0c42214a776c3f309cd297600a8a5c9dd709642ed4bf7856a229a562cac512c516162c28bf6926f0ad449b4ed998c6223a1a8c39b07420cd44b2820f01f20d42480ced9117a186448047fd911e1ff446c4edd9dba22f430f890e81670e7c059839a9dd329c41cf4ee783423b9600a81cc9dc70b7c00a823c99eb302c67a4aa985e22aa2051c1330566028a48cc9190b8e24221cac3f5076d0e3e1c7839518b5087610e81e69bff37fc1874ee195fa1a9a76fc2d5053d3b76303860d11812b1e1208ac69db7090c0bf81d29db3180c30688ba9daf0bac6784ed59a0a1ae20e0c241073207041084ed38c323b4630d88529d9f0fd420c4ecd834217f2693c1a31a4d3b2e1938ea49cf700cc6548e7a89b3209c4ca87d709b2138a437ca43104e20b43c0871b1d9621ba5b3c955135a2d9a765c32704dd3b263448c309d8f10142384ec592c22bfc0c3802307b53b0e0d182e1195e2a6a760c6ed0d752a3654687ee9d7f28340194ebd88e611dc2fc4ebb8446087c2fd4227844a089c2fd4eb98b5a1aea400c8ed10e6222c400884a9d6f248475acb3710c92f2e46d8bcb11d93ace2fb86a695ab008456a4eb188e226e44af85fa9d5f0fe420c487190e209444404ead8bfe17e4115868a88e317fc65485f888df11c423785f89cf3) (q (ReplayFast.packedGroup 6 0x2b7206dc52b0372120429886c105de025450184cf099a019c037800f185e04b44f18ebf11ea1b442cb80da87d300341d88a00837312040dc83e88a8f236c29688f489b730141f4c3e917ca005c4b7809512e6120426d84df124e22cc46d884b11ea142409984a70a8e1dac36b889d0d9e359a2a3c8db104e20ac3e687ed098216a4740847914a5136e240897317ca1b4426d8927113a22cc4458e911095136e079848087d30fa4204cbe510950fa61f486d10d9625bc26f897305262bb424088b311da02846b58a6911150fa64b7897316822f946b584090d922bb442583e911be229443f89a111290fa64258aed1ad6136c448888f10ea22341f4889289b735ac4598aed11e623b2204c973012a25bc5a08be50902212c3fe8d6b1216249c459888b113a150447782590bb61e92149c8a30812232204ac6bb0dee02540be85e70cbe18dc66882ef05ae258c6e589730d260a4c5a3806f099d0a4e05f85e91ad60ee449388ff1116236c4768b411096136c2a08a74812b273404a8547080202542a383b10d76179434985fb031a18dc37583e1107a1e9c2eb897304c61b0417782928a8f17e42a38a008d63236c358889c91471024550483d87960fd44bf8a008f4f2e1422e80bf0049192641e88df149e228a149c2930da21922343c8b10a6e2282324c8c7124e23d444588db11da2d04425853714da2a5a149c8c71a2e222c4768b4110963834149447d967e2baa04ac0950d75035675d89fe812b1bdc375800f13da2e144b980d5005a025401080cd13ee31ec0928127012606ac2fd867f1ce207a451286d30d8228241538a38812b0354016802f0dd6025400789ed170a19bc01285e507aa11142028b210bfe06ac67686490da5035604a89ed170a25cc1cb83b501aa19bc01285e507aa365c54a842b806209221dac5fb1cf234ca1cbc5f90d0a11c206ac00f00c60084375809513da17dc36082d705de06ac04e8031044e012406980d508561b4c3268634812b003c4f1847d012a11c40198eb119520fec75d82270d0e197c337864d0cc20e5c4b7806318a62f944b986c1054e1e9c5de84e5144a1b4c1da8a398a56249c45988ab11fe212c7068cce944b0cec18847a7809213a406a85988d0f1a9c35286f715f902564f189ed170a25cc016809504921e9c4d189f713762bf4696447d801e17ec2ff8687167602544d189f70cde11f24fbc0cd1b49268e2c984e888fb11f43604969993e02a23d3c0950bee06ac6a581291345192604980d9134601246bf806312d1151e51c869313b9120635d86f711fd11f62f389e302fa09f4007847d08e200cc1fd86871d763b8223ec09516de13a20a6c25113ed045e5168dfd17fd03e607c8117029901c603884cf09a2113c1ee800b07622ba404d812709cd01c623e857b09ce13a40218d4100e20ec401083dc88fb00ac4938a250f02209c3c287ed00561b0415382f30f4e22cc47f890b118e212c439888b064e144c0998ad70902169c2d1835f06ba11f42a3872d0c921c82512c02b0d820a9c179804b0dcd1e9e02587a70f021b9e4598873111631c4493402b8d761b8c3738e8f0d761b0417086ed12f61bbc60284cd07721b2c36388b311fe242c42588731116246c44e8133144a00ac3d3463989d6139c09386389453008401180710012062a373c6bb14520f641e886e7099e29f40c081771bc129f637085e68dcf15a4373897694531aec26685690dce3a124fbc315165e28924f8cdeb004927a65d584e88c7333a404d84cf001615ac1ee402b924218e42e382a70c262494170888b04a206c442585d70fae1e343a287f30c02178448981691b221aec37688ff13d223b403f84fd0146020c1488bbb009a00aa4f4cc2f12ea25240218095171616645738477038e351a17ac90b12060bd436047e5979a23d217ac90b0f020bdc17a82e310ca22cc445816d0fca296444e832712231b2c49347a392161e8c481c61912491e8e20589fd03230c9443240619d1e219436a859f11661c0457086c100360b8c0c8852b099e1334030806b07b20f44007866f0f45064644582bd064e3a9450c804b104e133c3c0878d14b205942f389630d2603ec05b8079032217ec0c68c7c8323222c489819118f923f60c2802491e7268444548d9801a232e0ae87548d87068c4b6459b8cbe271a263c7810f9a0afc46d8c91142e015444586b304a609dc44e81650da223d45ec88ff1a1221940b6890b1d82249c29b8b1b098d137e46588f311fa14b446c443797ce174c32544359786095432583f18baa1ef21dac5291412035401981a5001d0e5e237842c871f3524679422991b62d0426241ff937a24ec1b8895e83830fd41e5841c833300944ce89ca80bb00541788f13048e356458c80330276017410681ff041639b40e0405d802a017c12382f11ab22c640ce8199027600940c5805d1cee0fd41e5841d035e39a41d1812501fa02d20d7c69f0bc90176178805d155506660108023092e062c1ea866f1d661072059c90b013f180c489408785e2005477c81d080bf021c1788015017627dc4f48aa900be04ec05981af033208a404f838f035e021c554813b002a0bc47898032871f2f3c20f84a108923b6c012409f810e2aa400a82f10176017c4fb89e900da027c05981af02760664114800f07ea0ed41c78c2500662fb411d83e1179e) (ReplayFast.packedGroup 6 0xfec00b846d0bf109364398be5081622cc00c884b090a1fac3e6824d121628f45aa424d90e61a3c311886513ba0bb40c1866b03a63aec1264983930600ac46d4983896e0c92242c48513052c262ad83e6829739740a548b18dfa39aa344c6cd19c218d22e7c5cf161108be0b988b11bdd07961fa83c90831069601981a503ca1a2411748e9834a20bc2fd48c388022126273859109fd078601181e1189a0c4227fc4eb0c96139a0dfc4ff11d2212428088c280cf1b84033845d170a0094570868b1011019e0df88490dc22b844618ba9176a2024345806712cd2ed63708ae110121a2c5d781850cae179a5d7cce51a492e2e0198b3f8b2613a44d2c1190b7506fe3708ae1101213fc34589670cae019e4d28067037d26962678cf51959259e2f385e5030a2692345c06f0aca133a0dfc6e115c220240df800f02fa33442f483d90d1617e42fd8403034e06740d28033093e0c042c98967027e132c2dd468b905e38bc345847509cd06fe00683d1037d23ee423850f11a91b86492884b0a1e236a338ce4311f5196e106818884773af423840739a7a212446b850d1185010e021823b0d8e01ca11dc34305ca091c37989b1131e03ec72d41bf9a7e17e471a8eac80e71b841728073034632bc695407380e60d0c644407386860b940df404386860b94370807313ea0a0403180430cb626c469b81bf8d9619c459f839b047606fc5c3c5fb1cf21a2a59fc11b1b7e3ac2338c3a3073a06fc62185fa80e71b844f8834305ca1b1c1418cf100e619c472e898e8577212c15d888a95cb171c48549f18f4a11444d6c45309991e961728adb12ca27c23cdc6d7124d1946492867f155626b447f879b0f4a18dc326864f0ca2194c48589270d9e227459f8ae5102226546318c8d0dae22cc43980f305ca2b6a59fc88b0576367c15a884b116605044b2898e95cb249435c8619175e2d323d2c79b135a23fc555888b0cfe249462a86a5116608c415a86c7124e1b3c459888b113a0c5c57287a5132a1b344bc88f48f371b1c4d686ff167e19344858925163619fc2fc83e1176206344d68aab111624944f9879a967f091c22189ad1556222c33f89250d4e2ec40c685f907c211a424e879b80ba26ec425880711da0aec03f89ff1482203c359879a888719fc01186510d4e110c5c549ad8cfe249459f89ad170e194424c86a6970f24945c38b3e975f26ec4634b879556222c37e88b30de2249c15a8bb1031a2ebc31b8b4508fa2e1c6314baf8de21bf43668bb1031a19fc2fc89271166222c67086cf0c6a227470681d504b20c5c23e8df906152eae27a850311b6381c42549ad8dfa26b25c5c6cf15d218d24d6c67f0bf608c4555888b11660ad44d64b6f8f5e236a5b3c53711b52d1e21b8b458d9e227259fc67f0bf62aac4458925167e091c45982b5046226b60c688b311161b1c3678927113a2b944d6847c967f19fc49286a50d56193424d8b2f92162c6e30c88c695e70cd41b6839e95d32d145d84aab83462ec2550c4b70daa23fc0798d710f9a2eba54bc8db0a6e23d2546c8cf0c262352542c4cd099e0f4c03780248117278c27384e90116023c75f8d3e94fb101c4e78a7580163502536c65f13b906ae0ae81aa94a701b45a14a4f894e32ea51cccf918b10f7e1f983de92bf26f41e081a31276257c09282a08c5318a42904a2585ce0d0c1ce49a985e226a2500c6c107ae1aec62284230b6a2d424ffc5030d7127de16b828293430b5c445499b87f62524250cae70941260e09985130b5122c60fe81cc914b14b425389829147091c54f489580d6050c05b48938ac62d42257c4af0ba61ef240ec3fb09d91fee1fd85f90bfe25241158b6c8f6326c40378b4287bf0054175808f01160f7c007446d894211b42104765856a2cd23a0c08f01163afc007464b89ca049c23845db9d7a11c409384ea8b4b0c4c60344db8d820b5c26d45259a420e62271c3fb14a626ec2368eac886f33bc57244358bf2339c2ff440992ea26ec047895c852b0a543ca877f06aa288c18a825302ca0c2c13881d5078b012c0b18dc6878324ec20081a31cf226f466f800f1532337450243bb8d82311421142ef809601b426188da81d71bec4cd401d85ca394a001c99512fa129c60386d7098207ec075843d0e421c4400e873b0f621fec1dd800300b209ac17784370f79000e001803b0bb60f121ddc97d094e130421e87ad07820eec32582ef00b200ec01c87bd0c521492177c97d098210f425584350e09036e4b788ff0daa1b0417782ed05ae25bc4b9884b1116036c27e84d708120c143b244099116227412c874081b71024271857b0d820bb415380db012a25cc459890b10ca23b4099894909d2231c03c85130022029c40e874289c71b0462280db012a25cc27184091166242c47681330b4a1fa440ec9950ed620722d2c5a30b4a144c23c8a53118d138e36082ef109625cc45984fd0d820b5c06d80950266168c44587e9132a1fac3eb84fd0daa138c1f086d71642359a446c1d9061521d667d8032903b227453c87fd8d9e246a2c1c4ad0b051e9e452887f107e28bc44a47419c1a23fc459888b124e23b4425889d103a2d9a06dc9cd01b51bae542892689031fbc0218a8c81b725ec06d41b98da223d206dcc05124e14ac0dc84810a62036c36082ef12e6133c02588ed109613f4459888b0e82))) (q (q (ReplayFast.packedGroup 6 0x139a31ec9690985136e36a863c88fb003441e437f857a0dfa0a6c2a902990c26145847c81bf0afc18440a389fa028a069c5631e1d03364bd84da801f034c0074075819a003a01ac035001d002e005807481bb002c06e40098012037a5d4c00901b9026e004809a96f314dc42a4a7580d6159464e493f802a24fa41ac6cf1069018636688f50caa18dc53186cf00c1298e635884b124e236c29b8a1f11661b5c1938a61898e209a50fc2dd0d81143602a850d0f5d28263678d7c93bf19346d949c98d9e3832250c4fd09410d5e1ab8d0284430e8c110839c90df150450f48698d76219e6b787008e3b33440318282894b129427a871d17f920d6030887290671884432480b89963a5467c475589ea12944ef8bfc8bfb0f2c76745f7828e16ea293c6b30a0e130a110c2211a41010e02189dc89b301ac2ad84ce88db01b46e4440585620c9c1288a6284df272413742e385c62c3c49e846d10161012236c93d08062c3c0948de2880b34fc2728a9886ef04a475841178d9a045a015c02b025907160368be2822f1b2419288150d820a9c17682f305c221cc4458251038a2dcc02589270da2045a0e2c6c90259053e2a7858b1d1e25ec5bc412d8d761b041798700824325742fe40d9906620d443382bf10ed01c606c83250d761b0417082f3054e25ec74786c9025a249c3808685029e01c409085ff14ea1d52090c18d024215ec0e281c7916621cc6b3894a838b212c476888b11fe13f426c4121824214ac36883768243133c55d8120829f036435d86c90d820bcc09687010d32053c0e385f70841053e19280d90d761b2436082f3025a1c0434c81e50d3625741708e8f124e0a9c4bd85ff080a1b44236814f082a07140e6852b02ca21a443788b288db00246a08de707a610541178cf914120092202c32501b21aec36486c105e61c0434d82e11d1e249c4bd852703890dde706846d10d1071626684150da207345218165116621cc6b38a60825b036419286bb0d820b8417986c912f63a3c5b98e290a9e1bdc55d8de70a521b442c58e0d08da350a06cc3250d820b8417986c912f61aec747812d1862101401986770bf617e40ce81c507ea003c06c83770a9e163c09043778d761b244938701029e104c35386370da20ddc733889c86ef3834236414f801e036426684d1101a0ff40a786d10a4e0ddc095440587f217f40e38421091e1244380412d864a01c4618812c80e31b04170897b1d1e01c42c5854f16f104b619286bb0d820b8417986c912f63a3c09689270e020a9c2fd85f9038a2ea4017840514eb365c53a4ba980660ffc54a86d10c6e309c52184d10096045c439412d96e638a42a78abb025a330c29446778cee26ea530c94b064e302453041b3836623fa538c3a30736046c5384ab59d76073253bc4010bf129a607e820b04fe0d32282c921124e231c485850514ed270642588b3156a270450f48a591fe236c47a884b11160944452486b80963742419c8331d2e21aa4b6c19d12d91096213842492a7008c00f8571188118e627384eb0c72049c67484d0920723b425688f491e7227442588f311651fe6017802d0d191f3e741889c8127024c00747978f9e236a3c1c65d1001087e115821f0d4919de1fd894908ee13fa316c1470dfa0e8a291c9950f5a1b6c291831301820c421c9c6a707261a8a044c3990c5a007c0fe83110da22a2c688808901b918b6689829c868b159c1a28cd48b0708fc6ad451f844600ca0a4c563029112862be8a6888cf0d0c22cc6f50dd1042e034810a8877128427343c5801a3a1a151c20504910a5637885671d361ba424c834a80c7018c007424b941e3a6a0f5c4131ac9076e0c68ba283ab0e741d18221049504862668a7f0a51012655581a30cb221cc50e82a705c20b7c16c884b00920a9403c89250bfe17ec1f0895d013223b42818121148212b456e412191da22cc485891b0b8e094c18a812103aa12b45aa41d59dfe1cd2090c9250b06249a024c2a30cb2287416c88b305c2249416f82a7121621cc555891b0b8e068c1aa82970bfe17ec73c8ca71d6219dc5498121113a094c18a829503aa076c51182710f6e059402588db1b8e01240b181eb045e006420a8d4083b70f8448d85c70f061df43c087f90f26209c186830b1456076c0eb81d9124e2d5422c84b30a3a147c23380c3087618b20eac31504a60d5439587270f2e1df41858a2304e207540b283c4852b0a9c14a465985a628722c1cd6710450a8e0d185ff07ea231c4858d091205019616f82a280c3227403088650d762b844638263000e1bdc18c4061913a12dc684888b0b0617942f383d907a205940c08177004a003c03284cf0a5615b4493894100c22ea22c1c89d0bae189c31b89530cb2249c6468827105a1c6c2c14ba9855a212a2c1c781124e3a3c360884b113a0c7412982a705c20bcc138888b1166012c47784cf19ca23fa1d9c8f509fa160a10ec6a30d4a124c1d9821d0c692e8e73c85ff0eaa365c75447f1801a002473b85e68ddf1bbc35d466b8c22244a2e2c5c50b96065a242c25917b62baa236c8270f1a2002184c32718d109362018ebd09cd018646d8d6f017e21cc35d856500c223fa0d9c8650d962274425824d0d9222cc11b81330a12167c47a8aed0b461fa43f887ad0e362e8c3ee830903650936439868f0b3e0934463898317ca) (ReplayFast.packedGroup 6 0x212c4598327057e138c68486bb11161b9c52c804b02ca133c57b85ad12162524300891289c72b8475b41919d1e19dc6d840ad825a246c49382d711e6209c0c888f5015a231c2718e8f0cee36ca271c921124e18ec43986bb0d82298c19286fb05f102b60c888f511b621cc3e6840b0f4602b4286884a8323236c439878107ce1b4461e889d0f9e231c18e87a3015a264c3db412d924206444638623025a21920c8c4e310ca00ac271819089e728dc44544e385ae21cc49088f3104e1f3430b890b083e2b7c74689211ade2f2c3058c531225107e35d886706fd0b5e490897b10ca2cdc4bd88651242262c16b84b71402264216bc97b10ca24846d788db12f62f9400b884b05ae1e5c27188f3104e1f5c48d89cd111623d449088ed09ee13cc03f8aed09c23b041f08927083e14dc63042d797ca212c47988270f1a1b4433b88ed0d820a9c17482d7134238344aa888a836706cc4c848f393ee25ec4798eb693ef29ac493891b124228a44fb4a6b9d8227da479c9f71d8227dc48d8921124e23cc514c8731c3e264c45948f3924223cc46d89f71402231c4f6878e94232a9c56e437f8d761b0438082f3002e0dfa4fbc8f31323236c0158990844726f450882231a4d264649088650c4627da479c91b11e6264451481b3930636cc49084b7036623fa514c8ff12423174493499191e623fc48d892118ba2c8a479c99111e5268644e825913421f3a4c8c91b124218ec36a86d70a6e23d43688e091322350a4fbc8c715c22cda385cb4111b61c2c39549e9939a21ca479cec1124d137616e85a108f2106475783e102d62bd426e44fd909613f447941b38a8e260c37781b304c626ce3658d7c93472df470a87d48367260c0d988e997ca21ca436c7a1124120562f4815d15fd1f7e29b8adc8f43231c3c7c62310c916ce3c789548a5f012c297456f86322192297c31313ed13962eb86b7122a180c32889128443175c301892f120a184c489888b009224820d2c34304420a020d0c6d5034206945a78c3a834313a4275847309ca0f5c1e883d913d2006435d83770a5e133c66080250e02268c0198cb7034114be75c870089cb13a4266880d1d7215d422985e4834b0694268880d18f20ff20d2c6bb0daa1c041e883d719ca3ae40d284e6893f016c0008a6a86ff0f5c211841f08d230ba1bcc22719921a9a1a4c569069215a40c282870ad206142b6899d099617aa127c57f0a5e11ec2d041e3804619a465041e1996225d20d2c01919a636646da81a18d822cec75d82f9034203660c081cc808f078c02386bb01b216b42b0856509d2139c5d08b8909a1036602386bb0dda1bec0f18019099a133c0258abb03c20ec41ee8021004628a456a8c9507fa27a44d18b3b1d6e3b0c76481a101b220540e68c110f420c440d2889c83c3078c26784e709d6164c67486c105c23ada0d2c927145a21ca023c6bb03c6011c27384eb0b2616b426789cd19d1011e023897b1b65011e36088c30806011c26684cf07ba09f46cd844911d22e2a023c8c312f62734376868b1322078c2a785ad0ac2339427483dd008e13446cd8ceb06f2078444e81a51241078e5f280ae834b249c459890b111621946778c0d0fbd02be6c880ad92423a3c4c98ec10d7631ac6d988491186100c24f80ad015e14ac2d68ce509d2023c732817b03c6069445988651c1a0dfc49341a590da188c42640af8d82230c4248403099e02bc035832b0b262ebc019817b11d102b63608e8f1b66230c4248403093e02b435d8ec11326006c76289610fb205ec0ae824f0bf615bc59f8eb1034a1b4c05785b309ca02dc6438aad01fa0c42057c4e9015e16ea2b7c96102f615bc50384e91966179467981a51d3d02b62c589b3015e02b42dd8b731baa281c7534cf78a7a1c92679c22d1bb133be3218c62893f283c24f4ced8a6e1daa4f5c5370005071617581c487bf0fcc1fb801507be02ec05e89e1027a27aa5abc01516ae126c56684230762278472080ba99af164466b4bc18b262f025efc2d517bd317e62f86da99cf008424c844f1791337e19580ba948f00547718a4702762c3c573803299bb1bf41238cd589361ab25cacce51729333e09f86fd0d3a12645794cc3892200ca346c6a5159e1a3260cc6fd12ba30644ae8033047e1a92200c4010806026475f8d9887e3096c1f84ba985be2ea265ac4eb1963139c047823a995b112c24e47418802100c3a04c9f92ba1a9a5d4c0911a19047e37e8965073a0e6c0a282450049037624886a2808f011c08f8ba8808f011c08f80dc993b13d44974c918806139a644c663138d320e22783dc98fb32bc14e49a9828e1bf44d44c7b864e301a638c503104531a60b2826e98a71b044cd82f3002d310e7538ce4988309bc0b28af6894312b425040a5898a327c0524c3d87f637a2617ce55138d1f9e298857d0fce1cca505c14705b60e82448c4f5112110ee4bd801707f61fec21d495b85b20e6a327c2470936228c356864f0cbe199c4d88a0b1162051423b8b2712b60e7a613c6e90302159a612c593011e2072001c97d00061eba604c8810c2622125e6c06b133a17941ec83d1179a0092446c3cb07290d8612c870d0e121cc41b0888c980306141ea8e3697c72d0c2b1806b169e26745d78bcd8a660caa5dec09300ea370a5dac4cf169e0caa4b4c2df143920f624f84690b22)) (q (ReplayFast.packedGroup 6 0x259a03ec0950631004643288c70106212c008806111fe026447684f9058601f446d8b4100aa029c45981330c7a151c3648ade814f29cc126407d90ca27f40548047180a020c42588c700c20264476807d032218dc539892710ca0b0c131801111fe13e44598133064e252c413882b105a1d143f6871b144234ec3ee8215000e033203ec0a9008e3014493891b10ca020c42582c3118e004403088ff013223b427c87690ece1db438b89950cba1d1c3f687a903b62edc4598133064e252c0538abd144234ec3ee863f0c8201f410a81f6832302a40238c05124e246c432808310960b0c13188c70022018447f809911da064441687bb0c22244c22e85e51746179c1dc83d1031a05740b283e5030e06f40f7820510522a5437c8397157a22cc082894b0466325a0c8c0a9008e301449388650106212c463806111fe026447687490f0e1e4438d81db176e22cc0c882c3026634ec19387dd042a004427c85e5077206ec1f2896b0199076e432808310960b0c131809911da231c445861100fe094448981db052106463dc87870152011c602892710ca020c42582c304c6026403082c90bca2e8c2f383d102ba05943ec818712d6081444e8a95072e10d43688add06ea2bb448186eb0a4502a613180a8823b09240118688819b0c9c0538ad700fa01fc1b34083918e01845f28873032230144938d7d0106175c17a88270d7e22cc19382f881070184635888b019a2f944398865055602640c88c051afa249c12888c712161afc4598327023a246c04185e70da20594375826e8107222c12882ab11fe23b427c86370cde252c07084d9104e20ac47a8aed12061e043c687d709e61fb45bf8323010617545818ef0856f05ec0124191808e04760308be5141103360508061056e22cc06680470d8e3a32066c099118e018447f8c05023a03344938adf03210ade04c80610d7e09365a088db11da231c47f8921008e1bbc4938adf0a0a2a3c3f48a4d0d9a2bb20c8c873064e0adc04c88c700c21f343d18d71077220545d1411d980a249c34788db11da13e448983e711ea1ccc4f587d48133006c04c8191127a296c587811d08e6378a0c8c191013209346b788b2849b02645f280611afa0df416486d51116006c04c8be510e6018435d8701049a1b4427f86eb01161d0476585990096047405b42f994561ff2164c8650cd6231a15bc8270db502a60308a088133053c04c80a900c20b2444582510c3a236c425805510ca0adc56f892711fe0b7436888f5114a2f640b287cd104e299c36b42dd85ba2272054c0a910e625cc43642dd863a2e0a164c0a905ba231c4b8856e81530264425886511660f8c2008061180a2b7c43282c911fe04cc46d88c70022144c17c8743015201544f444018132018443283e3180a249c47f88db118e222c74580cd0cd50be6602892711b625f44ca8c170ed621cc44e86d111ea301c29787ae81332194463884b0022018447f851305f2100427584e700f202642bd8a1f116604cc05387450fd6100c1cb866a880723fc4e889208803219446384010cd5029e09982c9014d100617c8865118e212c03088ff0a26100c1f18c0514e627344598873080204cc274857b124e23fc1bb82a50352358c3758a5e85f3231c17c866b10c90be630e85d700c21aec36082f9008e1b1c11b82e90e010be6360809514e60be21f1c319118d06ce24c81b280c301841d6c96f124108de41a890a826f1d4c09b406180c21e8206fc13f15e5018643280611226037c302890a836715845e440df8d76018437686fb0dee249c459804713be271c1f388db11ea14dc06f86cf1c2d037e4e68c6b10e6212c1938a611431018606f80610d75037e4b78eb680c321944b789210df622cc11b80471d82249c36082a700c221cc4e68a011116037c31b8b4681bf236c4458be5109617942f383b902fa10d41f083fb11da2d0403f84f709c21f543ed897d0f22130451787de80c31bec459896f008e3b0449381b318d6018442585e5138e179c1dc88db02ca037c3c289850cee27bc47641b39d82249c37d88b3064e1b04153886512de248411b888b0366094444e8e0d086e2e744da41b392de068636780468323249c0a7cc050d8e011a096c96f0d7e22cc47488ff180a1aec1548327025a2ddc4ec83d702ca03cc137412d864e0aa447f8c051236039407986db04de209c0b287cd0e5617342f385e912261a4c1dc89bb1ae10396072852b16a1039619382a9188102be5be80ad875a1482023c0470d9206cc7608047825a264c056804711da04b42cf82d710e6249c479882d0e36209c3c68781123624844598327098e212c0578865046e0af45598c6b070a1b9c128808301ca1c2c3a840af815a23cc41382d710e622cc4938327098e3a62056c04711da04b416b8873124e246c490863b11e6209c3c080ad118e264c4598327015e3424445825114b20aa45ff816500962dcc57b8ae50fc902be75b83d718862d42056c12d1326011c49088f3104e182448982d7124e1f5c3c6878111660c644328ec310e60c9c4458a5904a2219447686c1054e3a3c42588010a022ee403f829106ba0f8c0a8872e808f04b4490892705ae23cc4138781015a06444638047015e00644c984e30f1e053c0d0819d02ee2ad45c344e385ae02b409688f3104e1e046da81919326248443989270322) (ReplayFast.packedGroup 6 0x21cc11082a704621b340808925008e19bc58486bd19c61a4c45989bd0552222a080c231043621cc163884b0442367c70286cd1236114c60582a70abe04046ea8cf903fd040610d88730442157c0808ea683ff236c49386b711fe05442bc824701f60e641b481ff113a244c30685cd118e2f4c5238b408463086c43982210a56179c0c0855d19f2249c118892502021792118c8db0bce059443986d1113a1f3c18e80a9104e1e047508e988443004443282c51249086e1538233046206142ae821b0442302c362423184620a22120c9ed002108ce07f8233030a009422986c484670a9c14082319816179a110c21b189a302c4b2834f0bcd086e1538282842b222c15c886482031adc1538263058e0b147028d9f1096219408088db19f2156c2a781ef8302258c0a841018d6e04046ea81811a9209040e588c7034636da080c4b7089e0ee449381510af2091c08080fb073205ac1b4889d154202445238595163e281a0edc26b0a4d076623f857f0b41026e4a48975024e026a0a8c9211b16242c0a88ddd03b2242c49381511b46248431b80e5124a236c56f81db104e188443289dd03dd076e47f89ab03b60852109c99518d907be36780a882a3242c072892111fe054410981ef11b6249c4928813042b2cd43038621122621944bf84651b3d07be4858151124a24840f7861f118e13344068575135a271a0f7c90b02a208540f78557099908564928921138e053a0f7c1510d9a07ba109c90b15be05445c841f78bca07be753867282a3249449081ef02a22b7a0f7c92701ca24944908f0103b70ee40a889ab0f9a23fc46d8d710a0e187c2648b350c0e231c0258621122621946af86c31b3d0396492892111fe22cc0728ddb118e076c0f781f71216084c1eb88db15be1e6c41389ab166a181c49782a70596244c4458a1d10c9084e493892511fe084c408899518c62842109c6b905820b2c68b41f7924203946ed88c703b607bc49388b3124a0884408899518c6284447f41ef924a23fc28388db15c23c320edcddb118e03944938925124223fc31b86431216076c28389c711b5076e49386430c6e231c49281ef15be242c49388b31286076c43941ef924e190c48581d98c6e271a072c92501ca071e46381bb8c3e24820d7c6e9186e01bc4ce40e581ca098c3818925124223fc3648d8d121606bc46d85470f2e141c0dd834b038e15c407f81d9186a076e4ee883283b3188468b41c78696242c0d788db04c61ba43108d1710ca178c6838287125a06f602587128377242c33489ca835f0f5c1a484d300de26744d386e88343172c0c8c25f0e4d0396365889d1166249449088ff10e635f470287cf01ca236c0d088110efe288c0b2819083431ae4309851112162b8446341918d9623fc4398d7d124a38143e780e511b6248478685e902a30f5c0a7c61f118d039644e88b3062a24944908b3517e62044425877f1446363448580e5025b181c48940e5913a22cc18a88110efe09c4027816510361c6c097880f0cba205c3ff84b70d8e179c48d8637029e03942ea81511cae0c245a08ba91115039632e812d01c9053e40d871b135608d410983590cfa076410d412d8e122d2429f40e58bde06c43b08945032e11fc33d83090d22222c11882df0346072a06dc7110e4a1d3c38683a7019103363758dd2815f386c707829e8153384c44e409584162f1a041c49500c30f542114011812a011c36380830022025402380af0bce059403080a910ca249c56f80cd10e621a442582c312822d12066c095008e1b345f280610022020c04a80470152236c47f884b0a1202bc2f283cb07aa179c0c2802502fa018c4938adf07721e5c26087cd104e1b6c1898ddf1d1902be03080110106025402380a911b623fc31b89df0caa1b34434892715be1e5c00b884b0ae6266c2848827105623b457687cd0fae1fb44378d711cfa21cc1dc89b709ba1c02054c41f0caa271a04ac011010602a4439809507ae1b0405f8c450cde108c2f6849711f90256054887317ca01840088083015221cc4b988b3012a0f9c3cb88f5180a2b7c46d868f081623fc42585090d7602bc26083b9035e0eea057c8db0a1204cc493897d0f9a1fa441385a30b5231bc36d879b0afe0ca463b8afa815302a453988b28153301449380830022018419380a915be286441384c710962acc128812d16821e5c33b83e68153301449380a91116094407240a98d820f5c35d8d0b08461a7c4e3408390ca242c5b088651216020c439816d0022102c03088ff0bde02a445982bd1d6e30144938327019a236c56f840504de28646be888b0d66095c12a882710421b444e087d70f3223d417188ed1ae62bb405740cd810621cc05488b31d6e3014493832710ca0af4485816d019a246c6b381c70b8e209c3f987810bc2295413b40cd80c2020c50440a99ade29cc42580470d8e2484432808310e60b0c48589271006068444e4083802202a406d80830199036e5f2843b180a036c49340cd939a02a45f28061019a053c16b80db1645053e0308be50d9a033642588ed111622cc47f8aed12060ecc48884fc81532d8c43240a79242244c04cc601121501f6366804680230044439807d01070ba4360407d802221cc041884b00c223fc463809911da13e443288b30266053c493861d00fa244c3f388f507ce02fc36682d70cde))))) (q (q (q (ReplayFast.packedGroup 6 0xc7413a89950db603b453d807102b212ec01e82c3057a016a161c995063a1b6c646843f0e761c445e2890a82b31dfc129831d04ea265436d80ed191a10fc53d80710f7a0564163804d120e2f9c728415984a6265464688250c4e1dfc18e827502b2242a118cc0700b505664ca831d0db603b4646843f0f2a094c5e28bc30e221ca43a7873b0ee6127c0ee853702b1086e490815580e21e543bf8995063a094c64686db156e120c21f821b096e08c429e815514f609d438887290e761dcc24f82bd858e24920aac2310f2a265418e8ab709061b6c646843f0a7a1ca43b982c30a361d7410d852b0efe094c3de8155036208845924231843612dc4ca831d0db6323421f84830efe098c164823103620b14003831b0b3e2d7a118c2c9046226546468643063a1b6c2418ab70f2a0af2164c0711249086e038892504360b2446d42bd857a038c65c82c302a6300c3b842bd932a3234321831d0db610fc2418ab70f2a094c388872904661d3c3ae87730f7a05c4161804105790b261188995191a190c18e86db087e120c55b87950efe094c6368c470e521d2c3b7875d0586056413882c502e2000415ec1531c0105664ca8c6d063a1b6c646879504a612ec02787bd019604340ac4231932a0c7436d8c8d087e120c55b87950efe094c1318a7b04ea0a9c16282c701da219438887290e4a1d3c39d8773093e12ec02787bd02b20d546cf8a9b1826244a0acce3f13a608c40ac421b932a0c7410d4289932a0c7436d853d191a10fc3ca825305120af20f8c1f11c7d0b0e18e8253061a32e410b81f0857b08cc3de426b932a0c7464686db0a7a09ac5fd42ab875e1ef2135c43f0f2a0c74129826b05121ef2135c5d50c821e54586862b04d50a2628d8b1702a632e2135c0c3061d08ce0fc8d2f02a901c60388233132a0c7436a890b191a033432183ac8437301c46d40718466086c0388010843702a43bf831d04a6086c1f3424d9d7a0dda119c77f132a1b041538c8d173a25aa118c0270195086e36084cf054e2aba0aac5dd02a907be1d483aa837708fc37e81470c5a0e846058d348007236c493853702a21a3c00141178046007c2bb41018022244c1208924801702a40058d8e815302a40088101064901c636680708203153c47f8c05124e0404008852b19c622cc36082a705ee0bb4425887302660c9c3688e0d18bd02a600581170021002e00580a90203342400840a98da2086c2a788db037637540c081b10d922494493800b0202175c295889d01520ee42f6863703de209c4d58d170d7212fc51640a98eaa23b4607884b0a1e1ae4408897d132a132443580a8843706ec36489250016040429588ff02a208cc49388db166a20444ca86d101521b6c0c183131c0506ee08086c9124e24940dd88ff046209ac4088995001614ac36d83130436236c36888ff124a141c493889d1afa1dac45982d10506012c126421b8d92249c0dd852b0202249447f823104d620444ca86db062633e4368821b1af909de31282fa84d71ae459a851105f6236a118c6c902a223fc4928927020214ac33781ef0ab6209c38a88da8377153c43289250d92249c005852b0da206ec11886c9124e09ac22b423190e6236c49288b30e0e35444a141bb924a06ec585400b80162c8a10dc185101617b20ffc50f109501f63038920801707fc005891300fa2484303892483ff002c48981010a56086c49281ff10e62e146ea8cf911fe236c59a8811132a07bc4ee824083ff002c10d81ff1249086e008823307cd07fe10d826304d607fc11888da83ff098c10d826b11fe222c28c81fe84d704042958dd50a9e154437e82450cc6236c35286ad159e126c2db88c70a161ae440889950152333c1b580328437098c36a800b020214ac10d88db07ce249413b88ff0016244c78282418c1e219210dc00b122633e46448233118e1844432400b91160404295800b11660904492826b11fe03943648927043621cc13b8251064e236c2ad8c6912c509de439892711662cd4594881084d7002c1208925116604042958dd50aa6153c0dd892711b621cc13588c7187a3a9c47683b90ea909ae28589428483004403e8325046733e42ad8f028017002c3648241043724940dd88ff020214ac4938151170a33e446d8b35102225f44ca81ef0bce17944ee817d077235c4501843507f6281a0ddc1010a5637542a9854f0aaa061449388db0bce18dc366866f008e248449286d7104e26ac5fe861f11da30f4463400b843629cc492800b1e0a06ec432400b843629cc49288730d92002c42581010a5608cc73088db00aa093647f8927124a2cd4408897d132a31942644233843608c667c855b12c606046bb421b8016212c445887304a2086c118855919f205441bf801105e60064563423190e6222c128800b1096040429588db00aa1b2449386d105b9086e2a9854f124e086c4c989248437236c28c8bf3063a2b720ddcdd50dfa091433186ad09362c12005c88b03760044492886508ae06ec6bb8dd50a9e155437e81471d4e091433189631cea1ab460c81250936006c503800b016d07be31b86d6837706ec2ac8cf90ab6153c74781ee83773a3c49288db0202157c49381bb1a92375447f8151166a017440889e3151e23b20ddce8f124a21cc46381bb1d1e157c493892511b6146478288ff03ff2fe456e41018436) (q (ReplayFast.packedGroup 6 0x12540a385c1100a114c199839d06da00cc23b86a2820b25946ba800b028e222c154805f0816041461581171c6d041617382dd01de2ccc6c340ef902223b44ca88f5124e236c490889d0a6e301c32287550c8e184c12c832103de3a4a005c14705921b246a78e3d11160aa402f81f701de00cc247800b0b7503be08286d105ba203c408889d0f3e197412c8995124e236c36688ed168224846d1891b09ea19145fa86470dae1b6425785d501de3bc20fbc14705921b24173802d18b6051c15e8d4f00be2194366800b0bee186c20b81f712150b7616e82e190ae188447342dd97fa0b5e42a862111a90b2635b82e70b1a163c01981bb00be2e4a0ddc147093606ec61542c397e233f215fc4a70a5a141c38942bd892a15442dd42b9828e0b9c1408283030a05f44f08e37078e0fcc24a83b7088e16ea157c06d1aea0cfc68d42a985520ae444542ab828e1bf4615810f073a06946df81290b3908e60a382e70b7a08e44028591092a00cc4b287d2834b126c08781bb16d9032e0a3805f05ce1bd406581a48553017c4324289828e30aa13bcb270b8109d616c895e84df09142b3426b951609764ae8d2284b7164458742398b2634e211bc2e502a6060c1a08962846719845614231901a2eba110cb53030215a210ec25b04b9086e43d84f510f907e66d688b70a1623220fac5e9076225820f9c54915e1004e38f801283c30fec0f041f18cbe261c0a441dd848e197c4e18987184e179a0b3c5611749055609e85c2821b091c086415383060a020a6ccdd0c9e19944c3410d85e232aa076c079144d03ae239816a81c70b4c67840cd80da323c0bf8d1a81970d1461540c1868635e205fc3c9099902a673a8186813319345bb867f0d9a18d42228ce1164101c62728d8480a3116c2d1404d85ce18b2023c90b00223632020c8ff0a0e236a01ec2e513ad00ae0128ce5135d004602880110056011c07588b31306249c020832704c606c401e8d091242222c57082510552242c3218e8f1096252c5ff8827009601343c68b7300e2244c33b88ed100201fc3f2835d05222d2c3b085c480e3011c01e892115c20262020c0410021011e028802b0d761bec45986ed124e00f40238921002225ec4398071129a08da038c01100561b04170888b12f621cc35d86fb11661bb4493803d00e2209c3c08c9902ca179c01e8d9080e31854485803d008e195c05f8236807b25bc015c03d002200ac028c325002100f6008803d064901064bd8872807b0044747801112f623fc0088ce31166212c0998873008202a4267804b007a22aa020c011109634244458251180a249c67188b3064e0afc47f81330082246c34781b111ea1bac0608071019a317c1378051105620b41ae835f0e360e140fa84d1047210941dc87770ef21cb4391847b0c7e1102020c01119c622cc602892711fe1b3437580cb109601040998873057e342419389c918bd032e74780108183012c038cc050dd6004467188b3124e01044398d091d96222a020c97b002100f60088d09029a222a01cc6cf1b45009e33786631c0d00063bf807102aa2494490800110ca0884705890b004e0384595866f04ee236a013c07104c6249400080070b3e1dfc18e8253044209c401c886502ce2c747058155132a323436d843f0e2230a43f0826b0a9a013c060400180e2249413181b10196000401e8e0501d9000606581b100721e544ca831d04a623fc4bc8c8d0db607e421f871104661d3c3de8041004e00040a98dfe807b0554490824700e2249413186fd01c60a9c1638d9f10960af401e816a81c70554490803902ca1dfc18e825304e2012c071890b021a212c02a88db099e05662b28962821b0554490831d007205943bf825304e2012c37e8247028e0bc44d4803d039626e409280b881c7094c038803902aa24843bf831d04e226540b289251636012c1238cdd114618dc58c86dd109614ac02a88db1702242c6f2895d013d032e0aa892100e224943ca877f132a0c7412982630db61efc071831b11fe0c341638e051b3e0d5415e884a8083265418e86db00721e5471f89d302a6146c013c039132a32340fc831d0db610fc39487730e4a1d6c388874f0f2a094c0b88a2b03ba01040658027021a07c2076c2530072265418e86db191a10fc11987bd03f2167c3bf827109762d7c01c8995191a07e418e86db087e0a2467b40c18a9212ec1558724807b051c3168493159e1aac5688c0b183500e63bf8253063a09d453d81550f2a265464686db087e03b40ac85d7007a03043888c290e9e1cec16482c70f7a18ac185830f021a00e411880ca818301c4492877f04a60c744ca86db0f2a2dac0608ea10a820d5410d8a7b058a288c43281f310960d5471c82bd116507ce1628865055e0b0a060c77f04a60c7413a8795132a32340f9830f007203045b5810d06aa19040ac86db01da18dc10d804b14f61b5416482c514460abc163886500b61cdc3a580cb0a3225e410e82c390fe21dc4d48df0843b087441d88a109be0af612386fd1415087618285e70bca05dc1e88dc31c82024c41f8845106e1a0437e821c807b1dfc129831d04ea265436d80ed191a29ec0388795097600f415e864103e62dac187810d0a36032c3a6873900b60b1c48b86cd11e10af601e84bb01da14ac21f804b0e221cec02d82c7099e235a0acc77f04a6) (ReplayFast.packedGroup 6 0x221c78488ae881b0b34425436191fe04c4301812f12250d4e12c8bdb19090b061a181af869206ba127ca710dd108960af8ef682df08946a2831082db1f641a9831082630044492412f8d7218640e28515118e078442540c38d72206c38d88190fda20443ca868f02de05a40b6886500b60b04706889d0ca222cc44583151b42246c09780c7161a0d8412780c280b7203c02d8b8d0e4d016e40d871b10221dfc2538b17096612d43bd870f0e7622744598315190209c4099813100b50b062eb804885430b045f54211848608420d6c2a118fe06b201bc03b006d101628a8c2111dd100e1fb8032880301b46ca431f8c820c7c41143ef82fa17a21d6c75902e102fe05f83ac87cf02fc6ce43e58d4a16c435343e385b602ba1eec6fd157e0b8a1e3c24713850e9624d86a2823f0dc408f4399848e0b941cd435f801e0eda0a9c2e502a5052e168816b0732052c08c8e4685ef267c6ce427f84fe133a179c01b1625042e0858c5883a30bdc0e8813b05e50c6e5b68b0e8523091c31641b786be251208ac2eb14b90016570840b0022249446d88731be60f1c08a8b4100090456445825113760fec2ff818d0456358c277807905221b243c588ab0002249a052c50f173d0016445884b11da01fc43980550022249428782511be617bc18d865d0f3e200414883591cfa118427081150e621d8c3da83ef000a0e940cb81b701490f1e4398ae111b6212c02a8011124a143c44582511be623d43cb83c706361e7c1ee88ed00fe0a4456484e087bb2b8446d8011124a143c1288055078e26ec1fd85ff031a08ac1488079149214b447f8b6d10390f1e32e831a87770bc45ea80b4876f0c440f4c22703d10a6e14d8cae82ef05dc66343b38cfe1a9a1d7c12713490eb626684cf07a637821d5c015039a3b9c0ce803306560bb21d4c24708861e921d3c2470736263c62a811b12b90e5e5e684ce852b197c5b8818505290e161538cf107033914472437f90361c6c407865d06be041c1c04377813219fc1bc4089828e0b541998369073a1bf4044436b87f61eac4618da686cf0914579435984a22eea1a7c3d709360d042118181002d0d066728b50867f0bc45694329848e3932147c4811c8d00de01b828e817b04f404680bc864b2be402c432389e22df42068c92864301544f5415382a625fc1ea896486371f243be892a844b089477d431992720b72187c02512ca03fc14142fb98c62e64413851d0e550be645682b5110902ee73280ba85ef01ac17b423b92920fec2cb823a85ef0bc446e42f585be390415041c591da13ec47f410b802a0bac08581c485df0fe4248842083a3005416f82ef0066067c0e8802507a6108c22584cc85e7023449f42ef802a0b7c1778025194a0f240e8819b1c82337a0e8c1cf040a0742177c3d30912108a06fcd830926126406f803285db04f466680b685d3232c2f341e380420f640f18c9509a50b8e4c3845885c326ec4a489750d0a192a16bc7b102910b4e3338148859315ec2948aec844315b44ce8220858700c40168ec6857b26c43748569048a29c2142c06d05d6060c14242b99d3620a4215849c83df0f640f740d98412036214cc2991b850abe00f8efd040a258a155c8fd1af50aa653485ea8527278c4ae8cc5006508e60358102846711442f18d7a83ef060c1698233189d07be33085ec807b05d401e41d59b1222ca0e4cdf1131906ee320863f0e41069673284e8826b05f45df41298f4e237a08bc3d308a904267698b1510b5041641286d6816302c4266410199ca2a12058cce707b902ae62883fc8007000c05580b107f6309411d8948816302ac00182e70162032e0a381a5185502c600180ab0202259405881050b5616c411c40b18156051c001805f05ce33fc05880ca820b0ae46c341018156000c0a3805f05ce125467f83d5019733fc668841907e6032a077c60f121d02c666883cb019502ae17380b112ca000c02f80ab081203bc5c28cfe81df343c01240b1816202aa065c9e11cca02e2058c0030812017c63a8cfe815703bc36483430006072417380cb0de6254c1418e370cca125c374844f0156289469a8c1f025232ca055c13b016202ac20d84e907ee1662065c0cb00060b9c4fa80b10156040457389e48203032c17389f501560d0c140813b00be000c2cc84ed07f60fcc08089e08197017c001834305ce1b2c1418281019604140168cb31a4204a41cc41058b323bb427389e107f604060be8cfe819700c46df8524801739cc47340038006002c51c833f1ae9002e001800b11160aa4050840b0d9223b446d88ff0d6e24a41be815115be249c35c87550d1e2044407881912fa26543cf87ed0db61e6c725810903f610f439181350f860142001c00b0552028435b80cb020224a447a810500062622082c05f10ca254c71b8c750f1104060368d7512ca0f4c26840cb80160aa402f80cb05ce1adc14982dd125220444be80ef13ea23fc2a382ee81df1adc0a840cb85ce1adc03689f502a1002e44582a900be102c00580cb020a10cc08086fd055e098c1be82dd01de0c144938a9705ba20444ca897d0db61b5c17082d709ea0b0a080c0cb020a1254011800b028e222c154805f05ce102c40285610202075416e833301dd04060658105092a2014229800b05ce045c15586d300be0e4c33f8100822f0b9c0dd80cb020a))) (q (q (ReplayFast.packedGroup 6 0x90c108816103be073420b84150d4e25642734009839e04c416580a300f600242b481af9cde24520d0c8df04fe0a6a03dc1af0b36111a004c2cb0d96028c22981cf026200840728b550d721a3c229840b101e20643cf87ed001223fc459890b109623b444e891304fe04cc2568c151a9a06841f685a7087201ec1f587c1090d00263cf845300de139432c801705ae0e546cd80090f560b241f08ab911d90b5e2188ae3085d028e165845302623b5416588190e8e203c32e804b0d9604a4459884b11da028c44542d384fe1682165c1cf1126158c0e78a8505a6011a154c28702f20aa20e7c131039e0d2459742a9850e05fc259427f8afa23b20e9c4490945073e0e78131118e18644858dc50c4a21920e7c131039e0b5c6c38b4300de26744b341cf8262316459781af088e197c234806f12cd070e1a5833d0cd20f6415484d281f30bdc01240218262008405ac40d116500862c5856b004215e4153846d00da2f7c0e7817509a60f347208dc301f202d40e182f4839f04c4011c8b305962192010ca530b1a158c13f858b0042008c153857902620e04015858d0afe00640e981cf033e308a2c6c5630b1604c42bc82a717be0a041c0817505ed162e0988579054e0d2c5ef8283050201bc012817f070115fe2b182a70de215fc1a582830dd201bc4d8457f8ac6316437881b283a700640e945798262112e45982b511150ac61588939089515de597813082cf051c0b3435d9ace252c49341b786ba06da2bac5eb187e0a1a075cb0f128e03ac49e439587920e5206cc06f13ba25fc1ec83d1004a366c0ce80d88ae70fec21a45718bb6139a248c537149d0e1e37983871b7e0dec3748cad1a69037e48680de867f04ec19f41a596da230c0d2423d828e08f21ddc05d005e0eea1a3cb6d0f95021e0438c548457091c4d886f30455083600a8c73041a074a11ec01515962aa40bb83fd07ea08f219fc08f155108ae1a3833e83330d1c0cc4087821a091c11580870d0a01721ddc2470062124464f8086871f00541e583bb071d15be1ef8b50858b0b14432456d9276365c2f2455f9c36281414f455d8b22156e37886e91686133407e8533139e00ac24d8eaa8a672d0c07e86f109d624f42998ba08a13142406b851a854725744de8cc50066124c15186a68ab325744de85f9198a328c6cb83ff1a39155e22e85e70416025468d455597820a4a2a9c2d5166515466fb85e683230644130436f8dfa1ab456785b706dd13de27b84f90049153e2108475179d0e3609f895c86df05ac1cf429d8dfa2db41b7823f0aa20b8c37484990a9e0a741c68ba48aa316bc372839e84df1bf424d8c750d5a09bc17143c78dfa0f1a2a7c23f04561aa22a6c49309fa16fa1cec2ff0739152637e8247027e270c579454789363a6a068c0d1096914fe2e68a888a7b29fc25a453383660d2a297cc75170a3552234c283050e060c18043e987d217921ddc1410775113e0d18b8686e70f541e589650e3a0aaa061c0c306e60a4a0afc5e70a66057c75f8025019e0c42061c43501860dce01680d7044a0c42061c95d01862cea1afc977158a2a0c1af42c395c2117418782c30bca179c57083731b2e236421a437380621a140d585fa85870cd42f3836905860ba4112831101ae003c4ae8ec7004a17e423482ae861f0f442f24061892e0182060c0c1030a0b44362830e8353329c1b981a906060a721a7ceef10be18944604341868229d433789c686830d3c1a0866316a5110e2538be1180d0ac649b84430562113a1dac9b9076914a612986788757069c63e4173959a0fe400a849b03ca090c1d5820d02e61a9c19582ed12b914960a184f90b750c8e2be832286af007c1ab4523898e1b9a14dc4530c910a5e14b829a8a3b164464845198a32167228dc5190da5145628c85988a2714642bb450d8a3215c2004c519001110be28c842e8863146421845099bda23d2282cdfb11e9034606888f48a03156447a44ff8b1e23d227ec58d11e913ee2c588f489f3155447a44f78aa223d21efc54f11e90c8e296832286ef0bac1ef42ad8c9a0dda052c2ad01490e9e17283a685d300341744357975604c2159c2b306ad08ee11d8b00836700840d944a3907a128a279c2d516ad0d1637a834489e32414098409796da025a1f1c16b07c513be1688e4681bb1a1406e414d8dea0532272c68513e511062968a3c85f30be422044e38ad626ba10dc21b088501c6038813089bf302422144dd91f61102219ca8d08651366785844a8993367c0984445917e1112263ce05026110ee431843a897f245409844bb926a10ca0f5c3b103d508f61e58bb2817b005405e823c896f25744de423d8346005411e4223802a088a25ac52911e908f6111823d10e90f5e4e383d7101a19ba061c6a70d4608fc21f40118022030a259c0111be9039600880e482a300440a8449f802219420dfc011037d127600886e080e7004403940678022019a247c0110ce112260088dce89070044383447f8022295a23dc0111699116e008893088b3004440444538022201a180c01106010c0e0088302889f0044430444b802222ba223c0110e051116008891685fb004417e42ff80220bfa221c011110d1106008891c887f004437f443b8022248a219c01111ad10ae6cd8d9d19061342212c2cd16d1107e49788810c06220a20dc0111a0a) (ReplayFast.packedGroup 6 0xdc00488b311b623fc44584a70a5a1d9401dc81112fa2d92008c131008e00dc00488b311b623fc485801109e21d9402840118012236c01b88ff0a0e242c48d85c7008e204440c897d0f5a1fb45aa84a70a5a110400887bd0982130c1df803b10e6094425f80518c06222c0248912807700ec47f88b30a0e14b4253868f04c601442a18a510a4201642d04051921623fc13f809f116612fc463868f00920784445884b043a04cc3e2805080b3109c24380590e7a1f1a023c0e5006f04c43638037008e1bc400488db02c2197c05d84f50a16143c09b88ed118e048442540bb8012236c02386f102c2197c5aa84a70d96227448d88b3006e055426387cf10e60c540c589130b9a183c393852910ca1df40258a8314461edc306816505be231c2f6849b074a0f2c00a80bb0a9d062e02381610d962274459815510e60c543e784c70012236c378865f16aa129c01b8b710bca05941dc8a2317a21e1402a8985109613044b4852b10ca1ba4312820b0a8e231a0aac04702aa0586485809f006e011c0a4c049097d04de27a850b11da0dac463412189360e9404886ad0ff2279c28f40b19dc60c6a02dc4f511c2180c471403782621b1c01b84d7008e00243658e0d01622d5445988db1116246c44e8913056a129c12c853f0b9a1c9c35a8865090a0d4c3be8775032604842eb8a6d10e60c54511805b142e14a41858b8f03ae0eb439f41218c06242a058c6cb1c1a00dc02386f100122d5445988db1116246c44e84a7056a0964090890b0cbe2dc42f2815502ca278c1dc88731872288c18a80b102c1048615a85c706a6121403c818d0c32231c1fd881d0b260482058c07310920d1c0f580d4806f1b1c0238137016200dc365800911b623b4445891b1226173406940b1899229b41584037808e04dc365865f00122dc42f2816507722d5445980b1029200da0b0cbd10efa1e143c98727130a0c2c2ea85d30982075c29a895082ab29b414a40379c1a1ae446d8b4111da222c48d889d1022203c1f8875504b225f43bf8b0d0cba14e41148a2312aa00dc19241498cbe1bc424481f909360e942a8895d0ace055209bc0091166236c48588ed1116246c2e382b50d96034e6de889c808f011c098409b89f62c3a023c09b008e1fec051c12d1241011e02380a301a604c4073c4c701c6008a069c131124204b4365800911b623b449080a3008e026c06980e31065034e44e8bfd10221dfc49088b30f9e21cc18a87b7025220ca051c047014602c6264841b1dae0ac2051c1310d8e22cc2cf80090d96383448d88db12422d04476888b113a2ff412c8811101e206c30384af07e2197438d8c85150e28bc040870d0e121d4c3b080a30c42065a051c2350706039c731409787f63b345b6894880f71c3409b4011894e0f0c4fd400d937a0f04116844e80130024006801100f6197c22e830f0d962274003897715062b142b48cc1099d016e062835a8023025c365890b00121f3c2638873113a22cc18a800d06c220443bf8271009604c45118169054203943478d7d036223fc05184cf0a02016c0088409123d028e00487cf098e21cc44e88b3062a00341b088110efe09c402581311446039447f847b002214042674097801200343658873026222cc26387cf113a242c07288ff118e0d8428888110efe288c0088b54812b23dc30c88b880f70394006c07b0ac6025437880d316862f040518097001a336432f82930aba16f2051cb430ac60dac0518cd70ab601ac4d8400d81a601ec04a8097001a04c204bc563099a24f412d83b10aaa101a006c0090ac6034c266809500f62f045a186f10162336400c800d076231e42e180970a66007c0a4818b0d4204240cf81cc81a702542b1816101a60e5c2bb40d396aa1bc42b180d30936170c0a1813d1362146423b83a482c3025405185770cbe155c0a440a38de2158c051412985be088a04ac131012a026a03dc563001201ec09481610de21b2c069849b0b86050c09e89b1029213341a68a810402082c1e48b4308d61aa41958ca902c505860948893008d04a6098807b118e18645f1890a8137071c098407b8ac601ec04d86f10147126c5e485c301ee133a04dc13100f602562b18b511b0d01ee04d86cb012a01ec09840958de2158c5a181b30146197c374809516e1028e2b184cd0de202c41d8863880f706fc7068009099201ec35c409b8262158c04d84cd00122d0c00c82fd03a62cfc66c8ce90b7613ac5b6859114fa0d3c73d8c308137002426481bf0d72203c32e86cb004101ee3c1880e80430084459400980120d2c2718009069615ac0e185768043222c425889d145e23b2004c6c7039e00240368b43080201ec25f4009839e00245a1807b013614042b4802109a20f2414382a902f2366427584e91b860fdc09185148043026c2b481cf00122d0c03d8131035e114c280852b0262008436586b9101e206432e87ed02520684459884b0942222a04dc4cf0013073c098806f0012138c01282cb00f6026c26581611cde005c0518b7a82c3026c28081cf059601ec037800909c6009409880e5142a0b8436586e319fe0b840bf824304221a34352882f1b3607b41f98031005a33a428a84ec8137073c165807b00de002427180250262026c73780e501470b8467f409b80de0b2c0e78009099a138c01283e702f2026c23f80e51362)) (q (ReplayFast.packedGroup 6 0x149a01bc8db1216013c01b850711fd00de02780370d7220444ca8873029235a40388824806f027c0278037091e07846b940378012013c43986b9102225f44ca877f031605245e28037031e2fa456f8104806f1abc2e58036831f2fd447640378b9207cc01b418b809e1ae4408899512fa21cc359825304a2095412b84bf03162f14636894f098213142a08e2d12ae2cf46b8418b8012226c60e8888810f12f425c8be11431013e027813080bb091c178820c80af0cbc2a580571301013e485809f0262236c027805d010e142c0c7840903163b4445d418f9266021a0c5c67f1d9229bc0d24087829221cc02e804f0142021c34781711ab90176004804f10e6017428589330812231445d8445104a171c30d8853175232d443c874104a2124408d405d809e21cc043805d029202843478cb50e82046c0b8c6b9029b27ac40841498012249a08dc4fb09d1021e08d8e0480bb242c0438873009e0174084882510460c4c19388b305e20a4202ec825009e052456683f900ba07520a4c8250d72208c4088327132a041429582890c362142043c00910e6013c4758919010d046e264804d0589021e0048909010e046c0048ef3111201de16f8076810f002421d407788ca02f2027c13111b60024439804f010e01dc484884110e22fcc18e86cf112d01de03b808717d201cc439804f0292212c02a84c90d7220444be87af1ab905260048be9023718644624087921621cc02780770992246c425888b0b8e094404384a709f625242bb410789f6252203bc0770261024619b810680ef242c0a48077093e241203bc87311b61324485891b1682212c44585c704a2021a027c0491229013637e824705b205c425b4043848e284a004c04f001201dc1a180430122197c13784670ace09140c2804d0ae901de00480430122046c03b81f1009d01de021809102362f8c2b1807703c5046e02781310012010c048814d0cbe09bc03b811b02c2062c429860d10b9062e03b80910012010c32f826f161605861f48a070bc9046e02180090236051c048865f0315046e00480430dea024432f814d00ee0bfc0c786e9062609bc03986cb148613245aa811b109a215441884a700aa05820c7c0910cbe002402186f50d962c442b38345048a04fc2db839b1a6a0dea08dc00900861bd4048865f04de2d5437482e30236063c30786251179063e02180090122197c17184990dea1ba46e086ad16da0e441ee416196b62f420a6c0910086002432f814d1622159c122836e829b024402180090cbe2d5437a86e905c6126408d829d07ba0e44356411b893238845d2813f072211ac28c40bb858a21ca043c50f00aa177a021c0870086002404880bb0de6013a048c077097d010e098807710ca002402186f3010e0d0c08d865f0dd214ac04880c116aa01dc47f88db0c1e244c5b883e90bca05f41dc8a07086a15cc1f0827f134623b208dc0771229030624780031c490246098804f010e00241a186f30182013c004808705a2024403b8cff02120024168807704d613941d5828e8183197c06086e8812300241a186f31aea2b6c15e40878d9635f403bc04f0122064c0a68009009e024432f8c2d15061bcc3638247159e31545aa8199023627140438987085e1ba40c782210a1a01dc4ae888d01ea27e46e1414d8012013c048865f185a1bcc1238acf05b205ac1cd8a0f130d02460278009012205342bb4091809e02440b0811b032e23b2043c0090de608ac0434197812204c40e28161009e2d5436384ad00121bcc48588ff1116246c439827f04a2171c39a87571cfa08ac0438b1a82c304c44858161013d046e00486f306860b944c7839907121b2c08d89b1070e002412386f3138a021c4c3824e82c3119400440918012013c379824702c2197c3638c2d032606640488197031d066600486f30cbe2b3c57e4197809e05840c9865f001230b43798247159e31544ae897715fa0664096419380121bcc0ee40918122021a0b0c161016604c20c7c009048e1bcc4e2898718aa1a3437487f9045a3ba20c5cba505c505c609f8371074105860278009048e1bcc2bb83fb138a261c096895d0d563b34661412d93f22c9c27441079c760e7a027c1310087361c0218107008f115c4324043808e010c4d940479242002402384650259011e5aa817101421b1c48d8873111613246c385d7008624840b0825111fe236c02084a7057e14b435c804f1022203c40c897d161a0fc43de865d0f3e1fb4384832303b2011a0b8cb551096010c47f887316ba20444be8bd911b605866c3892115c2053a0aac2c7173504de0b5855e826705ac0574091812224f419f8bed0805048646a850b1181010e02180a2820f00241a18c8a80870024490804308ca20ca021c0091b0e248402186210c3e2194463800501cf0bc411e40439b0e24844198043001103962538ac081b724842328eb4819316cc51f40bb8582002202cc4a712fa130c26084ab0f5a01641de80da810b1c8c39481b7128a1d74146818f02e10166253897d0f5a12ac261870d08521d3406440518c1a22d2023c0470b02041c2d140478e7e251404283588077173c2e887bc806f25442ec82728023180c45440098d8e04c401b8009008201445aa80470022197c01b800911b623fc01d80e70d7100ee29684a70075014601b800900822d5402380110cbe) (ReplayFast.packedGroup 6 0x164c2de84e919ca05640928e74810f021c09840df8682044406f801b0255021e0438db882cf2d9c4a14087810e059c02a800703ae21cc1a081491166050647688db09ea02c629b8942810f059c0a0891303ba052443988b300aa001c0eb834111b614dc2538c7b1492250c413884b0c1e1e0443286cf0162246c44581990b9a094404341678282015400381d7122621cc0b381a10a9209020d0c91303ba23b425681490dfa0d0401d88db123614dc2e681a117961f24307872710ca09441e3824711160cd41b4895a834301ac12041679226050402a800703ae020c0ee412b827e1bf40e7816706ce074a06fc6fd039e04440a3816700360cd40e98e2b0cc6091406f8032823725f419087ae81eb164c09f86fd011e043c2de812b093203d40d840cb87460e7c1b482fe8107059437e811b0342020c00b80cb03b20cd41c58e888107046c1a0849b0dfa108404183f7036200cc11f809083b31bf46a781471c562db20d0c11b06821bf41e38247114606c40a2890d0121059609f86fd0936164c2e04141826236e400381d706820504295805512260524439889d0f9e236c18e8941088605942e689d9123505066dc88730282001c0eb83410317052444e88db11da00047834181913a212c5d388da828321cc0eb800702360d040a08171890605220a0c1d7000e046c1a080551226052444e87cf11b6384400084430f1617cc307830910ca02c4445411b89361bf461585b9028a2db4337823f19a9015609881b900a901ae37e83c7066a0ca202ac00703ae0524439889d0002204402a88ed13fe2ff4425806b11b501560a48873113a00044088055000e041c08d88c7175a212a035c45d07be009c26785e7176a01ac15b413b820e01cc08dc8490e82046a076c0990c9a1a0c0f385e680ab06e4076800703ae244c46d8149026221cc44e87cf00021e2c408860d118e126c02a848311662ff430788ed10ca13ec58780150a4a222c0418025150e0604121818d1dc9015646d813102921834463831d027605045a0891b0b9a1c9c294860f0efa0154432896b1096091c0b28b1882831bf424d864d0076335409f84ff048a13dc2df413b8dfa13ec619813b09f219ba09dc6fd09f630cc66a824509ed03b6098800703ae0d046dc40c38c1e1834429405d804e2a0c5da4043913a0004439403b8c9a0172003c13111fe001c01d81db029100ee01d800703ae2b840a488731166231c2988511128500ee003803b0186010c0a480f303b221ca061c1d715c2052443988c70a22062c35c400791fe052434780070186010435c881112fa236c0d08872818706e409d40439ae63894204848e800f010c00381d70076117457080ed0d7220444ca812302760cd40dc8aa70c6e0b0c18785e713c638ec57e815f018504ee0218d7c824702643ec89d881db2b8400d845d038a116444e89e3066a15c471d8741037213a428a812302760c4405b87d900d6258a021c03b0d1e010c07686b9102225f44ca88db01e621cc532889d03722f640b840ed9ae638940f0848e8087075c01d845d15c22b1402181410d72204440789950cba21cc24f888b0002227419a8add154e18dc1878a8319820d7c007835501da370a0a0c1c508b215c4178814100d61d0405c41db81e621cc02081d9928622ca01dc03b026106865ec89ea807707640eb85d71226236c0a488ff01e621cc0208b75166a2ce444e881112fa265410981a10db607ec0ed81e312362fec01d8adc83c71a3c3138c29087a130425381b883b3076409841df8482244a0ecc1d91b71077630688c683b32b840ebc09f0261075634c85ba83a733940a38167066a009444a8d610471073e1b4814702ce0b6c20841c39c620c42004c0090a11030e00480c2836f002428d41b18012144a0b6c00902d906be0048ade834300243cd419f80121a1a0ccc0090a4503ce00480f2832700241a8418f801238220b9c00917b905a6004843e82b7002433a412f801219b204fc09f1215044637e832902ce0cd204fc6030026244a02ec6fd0d021a8c35284931c4d012624d809f0326339410782090d56257409f827680273c344858b1b001205cc47f890b1242249c439840b097e06c424f804905c204bc412891b111623b423d8811101e20645f788230b8e09444ca865d0e8e0c9c196832f095e1ef453c88b30962151402e80130e42212c400879d0e0a05a408883650432085c0ad4173921605cc58d418b9022000456e4173801200dc0c783df1242249c08388ed122a127c0b9818b037220944258e1118e1065e1ef85bb01e212d46ae846f14fe13320b4c1690bb209a451887bc831f242c00484bf10e600dc4938921093e0124412891b1116171c1288199031e22cc1ae88270e5612b40cb41998012249c47f812f132e2a9a0c7c8730092222c128849f1236171c01b818f032f23b404b8b1a831f0024493849f104a15dc256818b0a5632ea04bc49b03ca25b40c7809683271bf404f849b16b233920b9c49b002a05cc21183d31c0e00920c7c97519a625720c5cc2b071a228a048c1450121054624d8378813f0a246f2801712ba0bbc7138a9e806f00dc098403b894e00ea032c00902a100de4858d85006e04c202ec46500ba0eea021c0430032068c25b837100c900de4858b1b121600dc70284c910e60b14232809e809f150413382650e32)))) (q (q (ReplayFast.packedGroup 6 0x1c46a853700ae250c4238b3d024100ee0008e05013e2b8403c400d80b200340dc80011c0a00ea02cc00d005e0c9c00980011c0a027c0038ae1069e26f449d84751b2e15b47538637104608c422d400d8002381404f80550c420034432403790ca004c0008ba902e1003600980071aba0032017c0011165004e02c8130800304c40a48059006e001c490883310e600bc02c801300d6001c490884b11da27fc4088001113a3074042402f80b2004c01780e700f101ae03582a709920164017851d026d01ae040805500d601640098085800a053a040c05903c201e60a7805480d721cc02c802f002601ac03c80811096015c46d408180b2004c13a800715c20d3a03cc059005e004c13a8007020e0d3a035c275167a0bca02ecaa70dae14dc46640599226181c02a4057894e021202ac0071241013e42384dd0a2e2b84460402f80ca001e00384c70262001c01780378992119405d402f826221cc0178007058e0b14702884b0dfa091c00384c913520ca40a3816b092624342e18c0b1b0500be0988873000e0b1c4258db9000e13240178e05006e01340e280550292244c47f88db035e2d0448d804f0b9a1cac39388270f921b6c13684c280ab0b14086819b002a01340e2868f0292244c47f88db035e23b45a080550372046c13f87d50fd22cb45be82d300f20f8423c838f083901564768149113a35740008bd304fe1f542f88b7c809b0f5c6dc4037800e0b141638e05099200dc48081d1109500be0988873005e3964003402f800e381426482a701d5009e29888cc803719bc5618024800f015400d8027005e001c0a4813110e622cc47688db111631ec4cb8c9c800f00bc02a801b004e039404381d7029204c443988ed11b6222c27a8537000e00144258bcb118e01fc05287d109c21d242078154800f21cc02a801b004e0394017888b11b604c4476804d060a075c04385ef000e01ac09188651236015c2bd8d4f1609015e432814904a204c427a80570a6e01643ea8aef1572189404083e1118e126c20c83b914762e5c3e485d50f3202b202cc53704a21eb43de86290a6e26541f886df00b100be013801b00aa00bc02e8489029204c443981671165021629b8a4880bb01340178087004e006c0eb8055000e01740a4813110e622cc46d8da90161017602e849b09ca17f412e808d06ea2a6415280af01ae0a645ea816d12c501764de893b05be2a4c54d404d8036009c01dc131031621ca017c0270036075c043800700ba00ec37e804306e204fc017804d1746069c05485e712c607d404886970bf101760eb8007010e006c37e8043027e013401d812306e200bc63a8af3066a091401280cf076e069c0af86970bf500ee00381d7010e00ec00d8027091201540a4818110e5010e4ae8d23198a17e401983ff08e6347c2dc85c10d4603ec337403b8dfa051c16d8583007600bc1f1403b92ba00cc2fd85f90926069c1ff86a31c8219bc5ea80b8804f075c5708027160e04c2013c0270076075c0438ae108ba006c02a80070bae2b14070856500ba06fc0a4813110e622cc476888b1096127c35c8943064e12b403f825112362044407853b10460fc41bf81c90cba1e7c32084610109009e01d81d70036021c00380270086022c1ba808f06060eac14f8aff07a2024a047c02f15c2117456289bd034615b42b28139054a049c60d408b8076075c04380070036009c02181a915c21b3c0df845d12ba00cc2fd89bd0bf2124c0d383ff055e2bfc0f480250ab2003c66086371b860a5c18883130292208c098404383ae021c02a8043155606da021c123036d009e5708027061e179c1748e4105460cac09e8cbc8077021c0eb845d0036015400386fd007604fc045808f008615241b683350739010e0eb800700aa021c00d808b15c204c400d81bf0d7220440218148811f04fc01786fd15c211740268ba3024606dc0d38af305862bfc34b8d970bf1022e06f80ed036d00ee00386fd03ae021c22e801b00aa00ec045808f016e0cd4161866f0aca051471580cb00661a8475e88b0816f075c0038055007606da047c1d7010e006c003805512ba1bf422e8247158a31543558565028a124c28c8cda811725742fc808b08e61462045c1470dfa043c5ca80f509260ed473a401b8262075c003808700aa035404580fd0036164c439894900e61a3c35c88110292046c46d401b8b2600b4204813d011e06942768cbf03ea006c0ae80b70bf6321c07f81d50b7903f60eb89e312ba00cc2388ebf137629dc6538ebb01fa19841ed8afe81fb1a9c0f585e48117278c22e8ae11186022c016859317820d1c274801905fa049408c8cd302ee048c07a822502f6339468d8025036e03f40e140f58bce056466d408b9186278c4ae80331d623afc6538123036e022c07a866f0cc6330468d40f5844e3aec65385fb043e179c3538187041616d40e1408b93c600cc75d895d004e0f9404540d58262075c0038055010e044406a80f502ca052443988db118e142c4258ba7113a18942a4886481eb04ac330859302ca00b44f188c3021e069407a83db0d2a05ac2f485fb14de06aa095c59302ca04fc01686fd13c6069407a85bd197e05ac0b040d582221bf44f1803308e23afc06a8ca703d62bfa088c6fd13c61174088895d00660a4c75885fb047e329c10f802705fe064a088c6fd027e) (q (ReplayFast.packedGroup 6 0xecc59081511d760472036c057008600dc052863700da02a424e86b91022265405186d68153000424d8ed705d6005476d842308a2056a052c00100ae010c01b802913ba01b44128093093a1ae440889951132028e04d819f0a6e3b6204dc0430052015c04bc49d0d72203c32e8049006e041c01040938002126c1758015159a354c17783f501262784176406d893e00a202bc029006e010c024805700da06dc000849b07be1a2c0178c59099a00ac0bc8301032e0f4c23f8c4909fe081c64f406d8002126c03683b30202081c102847e80db0004345865280af0004014803715c2010c02480cd012e015c036809b1095027e537802e81372094706888b1216227447688b3123609642e38503095a0bec064409392ba3454019406d8002126c06683df032e1a2c01784ff000e00ac0ce895d02c6090c10183e480af000424d81e50cfe29bc0178d9b19ca39fc67a83b2809300040218037093600a41b5808f0092015c24e80170d7220444be899500da0ab45c28c75038209742728025085a02340728b670dae18dc2f283b9013d023627b84ff01a101b60218029006e012402b849d0d7220444ca80930092023c24d867f164233146ae8b670dae18dc1d981510239015e0008029011e00dc24d82d504ba0eac09e808d017227842fe84be8093023c0248057002e0bbc0db806c80ef126c6198bc90b8604e428c406d89360f7c0cb802f09fe3afa02bc001093607945d8825d034e00bc6cd8bbd19ca194c73f83b280930004570807700d9010e0008029006e010c0018c390dfa012424e849b0d7220444be89950136054c00b81c1014618dc36b852b16ce00045c28c75004a051437e80570a9a2574019823f1539028e0008b8518ea00944b2871d028a1bf40248c190bca179c1dc817d04fa01d4081852b09ee039404fc4c111b5026e0008029006e010c00186fd0092127435c8811132a026c4128105104614ac189809f002e028c5b380568147257460c8a9f02e608fc12280250066114478840578dfa015a04fc00111460e34727409b8dfa012433f8d5d074a18dc03fcb670dad0126000804913e23372021c037005201fc00086fd05a20dac0218c75023d01fe37e8465009209ac1b5848900fe2094411831300020b441d5826b09020a04277865b01b901c635c899700b900de01b809b00e2071435c881112fa265435886370146071435c8811132a00a404f84da80e3026c01b807100520fec2ff818d0812127444586b9101e1974184889c813700dc570809b038a1ae44088995113a207c0148ae1013f127c25f4071806e05a401480710136071435c881112fa26543588637013e136c051ce190bc9027e33f8aab1642331435286a30492125c0fe868881370b840144071806e05a40148ae105c2071435c8811132a01c4049c8251b022272038c0010cfe2aac5d88b21198a069c1fa8d311b36104c268406d80da0b541d587ee806f00040148071006e030435c88110126227404d88ed11fe2a3c46d409b8d72204447f890b1116236c0798b411dd5024e0008071005200dc06083fb17d202444dd815313c631d42ff8471086a25943f886930d2e04b2048c6b9102226540d78104806f024423280368123000413582d10756023c00b82ef051d023e32c800080ff000416883ab1642139412e83f5012613ba038c00100522b84047800305c2071435c8811101e26543fb865d113a212c476809100fe09644aa8bbb11fe242c1b187bf00e20414412891b0a8a1b642e3831f060e1c8c317863108be2512048c0291116023e0008ae105c20714047831312ca208c24b8637104a19fc1c9408f800209ac16883ab15c219646bc84e5031208140a5408b91aa002c4f54087800201b45c0406b99e20002030cc63033d00a60a480a3000200a403080b312262274459831700d6222c12c860f10ca276c48d85cd0886236c142884b056623fc1a081dc810b038c00040298052028a040cd5d031d01f6468850f108501e6000860f0c0e038c42f402980020184059807900fa244c44e88b311b600a44458e0d0c1e21944ed891b0102183452288c7022a212a040c5cd04b20c5c408880f01d226543ca85870cba318c18584a915d606ec0ab8260805322cc18b88db1226167c1458d5d123617340408b4111da2ff427a8bf51022205c407882304be26543fa879f002606ec3af87e303220fac2528a410226162401484630bea183c0ca408191660c5c04d884b0a1e291441188110c6e26543b581dd0a56026c27d849b09ce16ec1fb80f10a7a179203ec07900c2227445988ff035e236c68c8b3480f302cc03c856f1b7101e600080610166244c44e88b311fe01ac44584050c1e212c142886480d70004071824080c3244c03e80598002244c05982370481015e27f8cca806f015c00b80610002015c00b82d112ca0aac38e83cb0846329401b85e480af0004168852e80ab03bc42f403b818622f4312885c806f1a840a5402f87ce0002009c54b0f6500360028c0706621eba003c00102fe05d467280f8800b098c000c13110e6052401780011c0a001401d818b028206e2002c055029e001c0008e05013e004c0f08004800f00bc006800700760502003c0011c0a027c00980070c4200dc02b8864806f001c01d8621006d015e4de893b15260f02003c03b001a00bc0008e050026) (ReplayFast.packedGroup 6 0x2a94000407992fe000203ac9d5000101be168800080db01bc000406984f6000202fc2870001016e141800080b30ce4000405786760002024c333000101060be8000806f060c000402382ea0002008c2d50001003e0a480110026003c58340139dae0002007c0010022002476b80230936077c00080131dae00cc2fe8c75189a00940348c67001e05bc67d80370bf633cc6e140378002313454885fa8053215430788d0804700040088ed7000600240098939010e1a3c05081b911fe236c020814d1669005642c860f11f1004e0008c750aa5004625f8149165e008c00b80010936005421183b900ae13cc0668003002600a429b8a3312fa20440084023965e000400b80030d1e028408580231216236c020844b029a0d82014c00100ae0334009802900b5009e35c89970209004620f8011114d008e04780b280070004004833300463bd401380370112000c1a7403780ca009e000802305ce00245998333050604d44f083cf0cc21792011c023004e3ada011c027021200040118027806e0002011c00304d633fa00bc1b90011004e4688603119d002600480130046004c00480b50026002400b844a803f0be426f861317ed005e0098027002e04a4000802700120a9c6788d90802f000476b805880270024009801f002d00fe3038d28803f004c00482150092007c009802700120a9c02f8133007e0d3c030c48b07f20f5420c405f8092009c03c8912803f0004155801f1c6d012600980271d6d004e00480130576000402f804900c1004e047801280c3009c6c84013804e002403080131db901ae066800080c300040718059804e029a01fc065004f0024013803f0895015e0008e5f0126194c054403f804e002401f821480871a1424686a6807f002401382bb0002012401bc05f165d009e0138009006e0a9c50e8022806f009c0048465002e09ac583402980020ddc5664027801201640118009054e01ac059401790960b3c43240138002000c15d40098292015c01380170052010c00480611022265400988db1c66301a009c029002e009c021800900c220444ca8057010100260138029006e06dc00b80430052015c004801300ea02b2009c057002e1ac47128a1a801300040138017008600a41e280370066015c31b89dd0bca36ac03680750d72204440787950cba0024706889d1236236c459888b063e0c5c31f8259146a0c3401f8995002500fe388803e801300cc27b85e70bca0a8c27f808d096a00941e7800880eb04ec0fc406d82d2092c15c40438086005c0e3406180021ae41a7807303f232d40c181f480af009c00b8b070093161400040438052009c0218037036d010e000845d006600940378bd7099d00de0198ae9013100d644f8619114d00c67128070805b0ea40004027802e2cba010c537004d005e01b8ae1002e0084018804305ba00d40164043800200d401b8017004200a476b8067005a1ae201ac03715c2005c0108d5d0062039401a82dd102226545b388db0dae18dc2f283b90162136467680a4806b00046ae8029006e2b8401880e5004225fc76b83b900ce0182018c029002e1fec032402d902226540c7400b8d72002c219861309ea2382010c0010052008431b802d00622b8401a8003008500d6000802900622b8401680210c6e08cc01a804380ce028a01ac0011d4e0b440998e3707f2283c20c4031800200b401086370062000c01a849d014500d60008021002e27c475b40318052005c06d402d8002008400b8d5d025e054c0234021804200d4021849d0d7220444be8995005a236c253853716ca0412016c001008600d40108017005200c402481530bca179c1ea83cb030a05f401280630a0a370c2b9809d005a06ac5c3404992160124476891b11b6222c2e380d2809300a424e81070121010e5708037802e361a01ac021002e357401a849d008e000400b86b9102226540a989211d4601fa01ac01715c23adc014803500020b943d28adb0ac20f4c24a82f7000e11540ce863314dd00d600b80648063000401482d108ca00c41b985e48063005c75b40218002005c02f8eb70002179460085e6802f010c01b849b0052012402b806d006218dc03a849d002e0c0435c882310220c4c010807b006a026a03dc0010cde070438e4021808600a402b8075093a1ae4407865d00922fa40104075806218dc014806d00ae010c0248e0d081201d403d809701471ae4408899500fd025e07280290bde136410d88d3014a318c12c84371732209c4108727018e1e342e985d515d62ac40da872e80f7000401b849b00da00a401884090c6e12fc33785fd028601a427c807b10460c4c0818c670a0901ee1ab88ec80eb193425f4031805201b40218037014606dc018406196ce02c201ac995104a227403088988063010c0148057012e01b401884bf00672e140004031800200dc01484090142010c03680a300ae0124706849b0b3e12fc63a85e50bce17f401283b902fa038401a803301ca00c429580b109b2086c46980a500ea0c5c12c8b9918be32ec06285d30baa01ea058c6b9102225f44ca84c11bad01d626c821b11a6029418b82590ed6209c410872b0f2618ac18540318002050c4f085bb00620924353895d199a01d405c8279020500c6018802d0a3100ce29284ff09fa25745988032815b38cc41140a59122223a051c49b0cfe))) (q (q (ReplayFast.packedGroup 5 0x158400384d5017e027c034819d0d36072a00ac00d04760712008c017165e14c4295800b001a000c00482e1001e23fc24d802f013e0794011819d0d0a10c471180770d26045c0158024801f127c006400b801a00b4005400d829202cc026800d001e00fc25d80370022005c2538537002a373400187cd13561ebc76a804b012d0056001800915b2030c0de808c802302cc00180110c0e013a007c1df001a01340598003002e003c0398015094e14dc00d841b1daa1c4c408804b132a1694068401b802e013400780150a6e129c059800300e6003404b804b016a1c4a00ac05111a1003e00b80b3006e00340268003001202dc00a841b00be012c00d801f094e003c389401f809a236a00dc017009a2d9a00ac00900b2015c00d400d80060134059800900f600ec01f800d002e020c24480290a6e129c024837d060a1ae43898811003e014c4be899514661b6c002c0050dad0036059804d001201ec014804906fa000c1828015091e1ae42a0881112fa265436d86d703f6005c519843d00190136059804d15c23b72026c04d01650126153800301120024024807b00b6213c03f8c5107fa0322021c0090092000c037807f0172022405589be807b021433f82ad16ee07ac2fc4039806e02740f7866f005701b40464005887a001200fc0031095007646180a50196001c0ce8a6f141a08bc0e68b6d19ca1a6c34e85b88027017c711806d0055002e0048049000600f404d801d048e028c02180c11c761bf400583b68023000c03e400f91b6000c0ff400b954601d2001c1490006003c05080d3002e01ac01c80110016004c18c8811132a022c36b862116f1002e008803900d6005c0698003001e10cc00f85371026002a008c05500ca003c00180090022021c05380c50162024c042844d0bc60d3c20c8d2300c22a4c05740a780aa019400780030012021c04280cd0bca0f541a7408780223adc05e8d9080d70194007806b1d6e021c1a74055801e015405340398012003c01c40d3801e034c06a801303c20d3a06ac0d3001e0156009803f807e0152069c0d3001e07846c840d3801e029a049c3750125019600780648003036400040d188d20002066c5530001032e2158000819306b400040c793b60002062cc4b0001030e1c2800081830e9c00040bb87de000201ec03d000102e662b8000816f07dc00040b196660002056c71d0001018e03180008153366c00040a58d160002051c9f1000102764ee800080cf019c000409b8f4a000200ec01d0001026623e8000812f374400040939dbe0002048cdcb000102366dd80008113326c0004005800a33f2040cc4d000101fe4cc800080f7) (ReplayFast.packedGroup 4 0x30e400580e500060004427800d000e019c00483050d7220444be899511b614dc2608005180d00460018001001e213c005800d000e019c03880210d7218dc40888db0bca25f4525400f80022c1c0008003000e003400580430702019c004803d0d7220444ca81b9006631d412e84e5010200941ba80cf076e01043d580bb02be2a6404884130c6e0ebc02e400b800e00045708b06800f12fc000c0070002002401b800d013a01e4228808d0096000c033807b010a3b54408897d16de06e2000c009006e003404e807908a202340018ae100320002003cd87000e003401b896300120274330808d01ee00e400180450122015c31b807b0186031c019800b197e07d41db81b9049a17e460d803080170024003807b001a0274001808500ce3b54408897d006e1984046804b12c601e41dc80390796018c4b68228800f0034003800b002e003c0478003093a106c5b38026801700240068c1d000e236c001849d002e14dc00782bb004d001e0068003001600440038019006a003c08288271356004c1668425004e025400e81be8027000c42086191071001e008800b001a000c004808f0836003c01380150936079400d80130aca3394003805f01520674711401380360034004802f00460674009401b8016003400180090102016402b83d30366)) (q (ReplayFast.packedGroup 1 0x40234003800600045834003800a001c006803318ea00940048081001e00040018301013202b2002c007001a00cc63a802501c2003c1be80170022) (ReplayFast.packedGroup 0 0x9881490006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h52 h58 h59 h63 h64 h108 h122 h125 h127
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),Z1786,(R u52 Z2648 52)⟩,⟨⟨Z490,Z4070,Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),Z2022,Z2835⟩,⟨⟨(R u70 Z679 70),Z4147,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1426,Z2232,(R Z3314 u127 127)⟩,⟨Z884,(R Z1610 u64 64),Z2386,Z3566⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3873,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R (R Z1850 u108 108) u116 116),(R u52 Z2665 52)⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R Z2061 u72 72),Z2901⟩,⟨⟨(R u71 Z726 71),(R (R Z4164 u63 63) u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R Z2297 u61 61),Z3372⟩,⟨Z931,Z1638,(R Z2456 u64 64),Z3613⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4025,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1200,Z1926,Z2762⟩,⟨⟨Z580,Z4109,Z580,Z580⟩,Z1388,(R Z2138 u58 58),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨Z777,Z1519,Z2341,Z3432⟩,⟨Z979,Z1707,(R Z2486 u108 108),Z3689⟩⟩,⟨⟨⟨Z451,Z4045,Z451,Z451⟩,(R u57 Z1235 57),(R u7 Z1976 7),Z2791⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1410,(R Z2194 u59 59),(R u125 Z3186 125)⟩,⟨(R u65 Z830 65),Z1545,Z2366,Z3500⟩,⟨Z1035,Z1746,(R Z2566 u58 58),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R Z1798 u67 67),(R u52 Z2653 52)⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,(R Z1321 u122 122),Z2038,Z2845⟩,⟨⟨(R u7 Z694 7),Z4151,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,Z2236,Z3319⟩,⟨(R Z894 u66 66),Z1619,(R Z2406 u63 63),Z3572⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3877,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),Z1869,Z2706⟩,⟨⟨Z553,Z4096,Z553,Z553⟩,Z1376,(R u57 Z2072 57),Z2909⟩,⟨(R u71 Z732 71),Z1496,(R Z2324 u105 105),Z3378⟩,⟨Z942,(R u1 Z1649 1),(R Z2461 u64 64),Z3617⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4029,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1210 u72 72),(R u70 Z1944 70),Z2771⟩,⟨⟨(R Z601 u5 5),Z4113,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R Z2143 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R Z786 u72 72),Z1525,Z2346,Z3439⟩,⟨Z998,Z1721,(R u57 Z2496 57),Z3707⟩⟩,⟨⟨⟨Z459,Z4049,Z459,Z459⟩,Z1274,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u6 Z648 6),Z4129,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3210 u122 122)⟩,⟨Z854,Z1561,Z2371,Z3509⟩,⟨(R Z1053 u69 69),Z1757,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3759⟩⟩⟩,⟨⟨⟨⟨Z161,Z3859,Z161,Z161⟩,Z1105,Z1821,(R u52 Z2657 52)⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,(R Z1346 u59 59),Z2043,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4155,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),Z2240,Z3327⟩,⟨Z907,Z1627,Z2413,Z3579⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4015,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R Z1904 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z564,Z4100,Z564,Z564⟩,Z1380,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨Z755,Z1502,Z2332,Z3385⟩,⟨Z951,(R u65 Z1670 65),Z2469,Z3641⟩⟩,⟨⟨⟨Z433,Z4035,Z433,Z433⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2782⟩,⟨⟨Z610,Z4117,Z610,Z610⟩,Z1402,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u1 Z795 1),Z1532,Z2357,Z3470⟩,⟨(R Z1002 u116 116),Z1727,(R u57 Z2503 57),Z3715⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4056,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2802⟩,⟨⟨(R u70 Z661 70),Z4137,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,Z2224,Z3304⟩,⟨(R Z868 u2 2),Z1566,Z2377,Z3521⟩,⟨(R u6 Z1063 6),Z1773,(R u52 Z2597 52),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3863,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R (R Z1846 u108 108) u116 116),(R u52 Z2661 52)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1356,Z2051,Z2893⟩,⟨⟨(R u71 Z717 71),Z4160,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2276,Z3337⟩,⟨Z925,Z1634,(R Z2432 u127 127),Z3596⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4020,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1186 u8 8),(R u6 Z1920 6),Z2754⟩,⟨⟨(R Z576 u108 108),Z4105,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1384,Z2121,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z769,Z1512,Z2336,Z3415⟩,⟨Z963,Z1693,(R Z2482 u108 108),Z3653⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4040,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1229 57),(R u7 Z1965 7),Z2786⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,Z1406,Z2185,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),Z1536,Z2361,Z3489⟩,⟨Z1019,Z1736,(R u52 Z2545 52),Z3722⟩⟩,⟨⟨⟨Z474,Z4065,Z474,Z474⟩,Z1306,Z2011,Z2807⟩,⟨⟨(R u70 Z673 70),Z4141,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1422,Z2228,Z3308⟩,⟨Z876,(R Z1583 u127 127),Z2381,Z3546⟩,⟨(R u6 Z1076 6),Z1778,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),Z1789,(R u52 Z2649 52)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),Z2025,Z2836⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,Z1427,Z2233,(R Z3315 u127 127)⟩,⟨Z886,(R Z1612 u64 64),Z2387,Z3568⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3874,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R (R Z1851 u108 108) u116 116),(R u52 Z2666 52)⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,(R Z1373 u123 123),(R Z2063 u72 72),(R Z2906 u116 116)⟩,⟨⟨(R u71 Z727 71),Z4165,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R Z2299 u61 61),Z3373⟩,⟨Z933,Z1639,(R Z2458 u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u70 Z1935 70),Z2764⟩,⟨⟨Z590,Z4110,Z590,Z590⟩,Z1389,(R Z2140 u58 58),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨Z778,Z1520,Z2342,Z3433⟩,⟨Z980,Z1710,(R Z2487 u108 108),Z3690⟩⟩,⟨⟨⟨Z453,Z4046,Z453,Z453⟩,Z1269,(R u7 Z1977 7),Z2792⟩,⟨⟨(R u6 Z642 6),Z4126,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R Z2195 u59 59),(R u125 Z3187 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1546,Z2367,Z3501⟩,⟨Z1041,Z1748,Z2586,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z1799,(R u52 Z2654 52)⟩,⟨⟨Z504,(R (R Z4076 u63 63) u127 127),Z504,Z504⟩,Z1322,Z2039,(R Z2856 u127 127)⟩,⟨⟨(R u7 Z697 7),(R (R Z4152 u63 63) u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2237,Z3320⟩,⟨(R Z896 u66 66),Z1624,Z2409,Z3574⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3878,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2707⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,Z1377,(R u57 Z2074 57),(R Z2910 u116 116)⟩,⟨Z735,Z1497,Z2329,Z3380⟩,⟨(R Z945 u67 67),(R u1 Z1650 1),Z2463,Z3619⟩⟩,⟨⟨⟨Z421,(R (R Z4031 u63 63) u127 127),Z421,Z421⟩,(R Z1212 u72 72),(R u70 Z1946 70),Z2776⟩,⟨⟨(R Z602 u5 5),Z4114,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,Z2161,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R Z787 u72 72),Z1526,Z2348,Z3441⟩,⟨(R Z999 u116 116),Z1722,(R u57 Z2497 57),Z3708⟩⟩,⟨⟨⟨Z460,Z4050,Z460,Z460⟩,Z1275,(R u71 Z1993 71),Z2797⟩,⟨⟨(R u6 Z650 6),Z4130,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3301⟩,⟨Z856,Z1562,Z2372,Z3512⟩,⟨(R Z1054 u69 69),Z1760,(R (R Z2592 u113 113) u122 122),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3860,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),Z1826,(R u52 Z2658 52)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R Z1347 u59 59),Z2045,Z2887⟩,⟨⟨(R u7 Z704 7),(R (R Z4157 u63 63) u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2241,Z3331⟩,⟨Z913,Z1628,Z2415,Z3589⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4016,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1168,Z1905,Z2742⟩,⟨⟨Z565,(R (R Z4101 u63 63) u127 127),Z565,Z565⟩,Z1381,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨Z758,Z1508,Z2333,Z3386⟩,⟨Z952,(R u65 Z1673 65),Z2471,Z3642⟩⟩,⟨⟨⟨Z434,Z4036,Z434,Z434⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2783⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,Z1403,(R (R Z2168 u105 105) u122 122),(R (R u125 Z3155 125) u127 127)⟩,⟨(R u1 Z798 1),Z1533,Z2358,Z3471⟩,⟨(R Z1003 u116 116),Z1730,(R u57 Z2505 57),Z3716⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4062 u63 63) u127 127),(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2803⟩,⟨⟨(R u70 Z664 70),Z4138,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,Z2225,Z3305⟩,⟨Z872,Z1571,Z2378,Z3524⟩,⟨(R u6 Z1067 6),Z1774,(R u52 Z2598 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3864,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1132,(R Z1847 u108 108),(R u52 Z2662 52)⟩,⟨⟨(R Z521 u67 67),Z4088,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1365,Z2054,Z2894⟩,⟨⟨(R u71 Z720 71),(R (R Z4161 u63 63) u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2283,Z3339⟩,⟨Z926,Z1635,(R Z2433 u127 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,(R u6 Z1921 6),Z2755⟩,⟨⟨(R Z577 u108 108),Z4106,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1385,Z2124,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨Z771,Z1513,Z2337,Z3417⟩,⟨(R u52 Z964 52),Z1695,(R Z2483 u108 108),Z3660⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4041,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1231 57),(R u7 Z1967 7),Z2787⟩,⟨⟨(R Z627 u69 69),(R (R Z4122 u63 63) u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1407,(R Z2191 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z814,Z1537,Z2362,Z3491⟩,⟨Z1022,(R Z1741 u66 66),Z2547,Z3724⟩⟩,⟨⟨⟨Z478,Z4066,Z478,Z478⟩,Z1307,Z2013,Z2809⟩,⟨⟨(R u70 Z674 70),Z4144,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1423,Z2229,Z3309⟩,⟨Z878,(R Z1586 u127 127),Z2382,Z3547⟩,⟨(R u6 Z1077 6),Z1780,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1095 70),(R Z1794 u67 67),(R u52 Z2651 52)⟩,⟨⟨(R Z496 u3 3),Z4073,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1319 u89 89) u122 122),Z2028,Z2838⟩,⟨⟨Z686,Z4149,Z686,Z686⟩,Z1428,Z2234,Z3317⟩,⟨Z889,(R Z1613 u64 64),Z2389,Z3569⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3875,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z1860,(R u52 Z2667 52)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2067 57),(R Z2907 u116 116)⟩,⟨⟨(R u71 Z729 71),(R (R Z4166 u63 63) u127 127),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R Z2301 u61 61),Z3375⟩,⟨Z937,(R u1 Z1644 1),(R Z2459 u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1204,(R u70 Z1938 70),Z2767⟩,⟨⟨Z596,Z4111,Z596,Z596⟩,Z1390,(R Z2141 u58 58),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨Z781,Z1522,Z2343,Z3434⟩,⟨Z982,(R Z1716 u2 2),(R u57 Z2490 57),Z3691⟩⟩,⟨⟨⟨Z454,(R (R Z4047 u63 63) u127 127),Z454,Z454⟩,Z1270,(R u7 Z1978 7),Z2793⟩,⟨⟨(R u6 Z644 6),Z4127,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2214,(R u125 Z3194 125)⟩,⟨Z845,(R Z1558 u63 63),Z2368,Z3505⟩,⟨Z1043,Z1751,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),Z1800,(R u52 Z2655 52)⟩,⟨⟨Z506,Z4077,Z506,Z506⟩,(R Z1344 u59 59),Z2040,(R Z2858 u127 127)⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2238,Z3321⟩,⟨Z898,Z1625,Z2410,Z3575⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3879,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R Z1901 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,Z1378,(R u57 Z2076 57),(R Z2911 u116 116)⟩,⟨Z739,Z1499,Z2330,Z3382⟩,⟨(R Z947 u67 67),(R u1 Z1653 1),Z2464,Z3620⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,(R Z1213 u72 72),(R u70 Z1947 70),Z2780⟩,⟨⟨Z607,Z4115,Z607,Z607⟩,Z1394,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨(R Z789 u72 72),Z1528,Z2351,Z3445⟩,⟨(R Z1000 u116 116),Z1724,(R u57 Z2499 57),Z3710⟩⟩,⟨⟨⟨Z463,Z4051,Z463,Z463⟩,Z1281,(R u71 Z1994 71),Z2800⟩,⟨⟨(R u6 Z651 6),(R (R Z4131 u63 63) u127 127),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R (R Z2221 u108 108) u123 123),Z3302⟩,⟨Z860,Z1563,Z2374,Z3514⟩,⟨(R Z1056 u69 69),Z1763,(R (R Z2593 u116 116) u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨Z187,Z3861,Z187,Z187⟩,(R u7 Z1118 7),Z1829,(R u52 Z2659 52)⟩,⟨⟨Z513,Z4082,Z513,Z513⟩,Z1353,Z2048,Z2888⟩,⟨⟨(R u7 Z706 7),Z4158,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,Z2242,Z3333⟩,⟨(R Z919 u3 3),Z1629,Z2419,Z3591⟩⟩,⟨⟨⟨Z368,Z4017,Z368,Z368⟩,Z1172,(R u6 Z1912 6),(R Z2749 u113 113)⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,Z1382,(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z760 u8 8),Z1509,Z2334,Z3388⟩,⟨(R u52 Z958 52),(R u65 Z1679 65),Z2475,Z3645⟩⟩,⟨⟨⟨Z437,Z4037,Z437,Z437⟩,(R u57 Z1225 57),Z1952,Z2784⟩,⟨⟨Z613,Z4119,Z613,Z613⟩,Z1404,(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨(R u1 Z802 1),Z1534,Z2359,Z3472⟩,⟨Z1004,Z1731,(R u57 Z2506 57),Z3718⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4063,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2804⟩,⟨⟨(R u70 Z668 70),(R (R Z4139 u63 63) u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,Z2226,Z3306⟩,⟨Z873,Z1572,Z2379,Z3539⟩,⟨(R u6 Z1069 6),Z1775,(R Z2620 u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3866,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R Z1848 u116 116),(R u52 Z2663 52)⟩,⟨⟨(R Z525 u67 67),(R (R Z4089 u63 63) u127 127),(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1370 u89 89) u123 123),(R Z2059 u72 72),Z2895⟩,⟨⟨(R u71 Z721 71),Z4162,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2289,Z3341⟩,⟨Z928,Z1636,(R Z2434 u127 127),Z3606⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4022,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R u6 Z1924 6),Z2758⟩,⟨⟨(R Z578 u108 108),Z4107,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1386,Z2130,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z772,Z1514,Z2339,Z3420⟩,⟨Z972,Z1698,(R Z2484 u108 108),Z3677⟩⟩,⟨⟨⟨Z448,Z4042,Z448,Z448⟩,(R u57 Z1232 57),(R u7 Z1971 7),Z2788⟩,⟨⟨(R Z628 u69 69),Z4123,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1408,Z2192,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z821 65),Z1539,Z2363,Z3495⟩,⟨(R Z1027 u5 5),(R Z1742 u66 66),Z2548,Z3733⟩⟩,⟨⟨⟨Z481,Z4067,Z481,Z481⟩,Z1309,Z2016,Z2810⟩,⟨⟨(R u70 Z676 70),Z4145,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1424,Z2230,Z3310⟩,⟨Z880,Z1587,Z2383,Z3563⟩,⟨(R u70 Z1086 70),Z1783,(R (R Z2643 u113 113) u116 116),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3837,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1097 70),(R Z1795 u67 67),(R u52 Z2652 52)⟩,⟨⟨Z501,Z4074,Z501,Z501⟩,(R (R Z1320 u89 89) u122 122),(R Z2034 u8 8),Z2839⟩,⟨⟨(R u7 Z691 7),Z4150,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,Z2235,Z3318⟩,⟨(R Z892 u66 66),Z1616,Z2393,Z3570⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3876,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z1866,Z2700⟩,⟨⟨Z552,Z4095,Z552,Z552⟩,Z1375,(R u57 Z2070 57),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z730 71),(R (R Z4167 u63 63) u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R u125 Z2305 125),Z3376⟩,⟨Z939,(R u1 Z1647 1),(R Z2460 u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4028,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1207,(R u70 Z1940 70),Z2768⟩,⟨⟨Z599,(R (R Z4112 u63 63) u127 127),Z599,Z599⟩,Z1391,(R Z2142 u58 58),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z784,Z1523,Z2345,Z3437⟩,⟨Z985,Z1720,(R u57 Z2493 57),Z3696⟩⟩,⟨⟨⟨Z457,Z4048,Z457,Z457⟩,Z1272,Z1979,Z2794⟩,⟨⟨(R u6 Z647 6),Z4128,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3198⟩,⟨Z847,(R Z1560 u63 63),Z2369,Z3508⟩,⟨(R Z1051 u69 69),Z1754,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3858,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1103 70),(R u52 Z1809 52),(R u52 Z2656 52)⟩,⟨⟨Z507,Z4079,Z507,Z507⟩,(R Z1345 u59 59),Z2042,Z2859⟩,⟨⟨(R u7 Z701 7),Z4154,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2239,Z3323⟩,⟨Z903,Z1626,Z2412,Z3578⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3881,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R Z1902 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z559,Z4099,Z559,Z559⟩,Z1379,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨Z749,Z1500,Z2331,Z3384⟩,⟨(R Z950 u67 67),(R u1 Z1656 1),Z2465,Z3632⟩⟩,⟨⟨⟨Z431,Z4033,Z431,Z431⟩,(R Z1215 u72 72),(R u70 Z1949 70),Z2781⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,Z1395,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z791 u72 72),Z1531,Z2356,Z3446⟩,⟨(R Z1001 u116 116),Z1725,(R u57 Z2502 57),Z3713⟩⟩,⟨⟨⟨Z466,Z4055,Z466,Z466⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2801⟩,⟨⟨(R u6 Z653 6),Z4132,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R (R Z2222 u105 105) u123 123),Z3303⟩,⟨Z863,Z1565,Z2376,Z3517⟩,⟨Z1057,(R Z1769 u3 3),Z2594,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3862,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z1838,(R u52 Z2660 52)⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,Z1354,Z2049,Z2889⟩,⟨⟨(R u71 Z714 71),Z4159,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2243,Z3335⟩,⟨(R Z921 u3 3),Z1633,Z2421,Z3593⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4019,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R u6 Z1918 6),Z2753⟩,⟨⟨(R Z575 u108 108),Z4103,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1383,Z2117,Z3052⟩,⟨(R Z761 u8 8),Z1510,Z2335,Z3412⟩,⟨(R u52 Z961 52),(R (R Z1687 u105 105) u113 113),Z2476,Z3651⟩⟩,⟨⟨⟨Z440,Z4038,Z440,Z440⟩,(R u57 Z1226 57),Z1958,Z2785⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1405,Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z804 1),Z1535,Z2360,Z3479⟩,⟨Z1013,Z1733,Z2541,Z3719⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4064,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u70 Z670 70),Z4140,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2227,Z3307⟩,⟨Z875,(R Z1582 u127 127),Z2380,Z3545⟩,⟨(R u6 Z1074 6),Z1777,Z2639,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R (R Z1849 u108 108) u116 116),(R u52 Z2664 52)⟩,⟨⟨(R Z526 u67 67),Z4090,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1371 u89 89) u123 123),(R Z2060 u72 72),Z2899⟩,⟨⟨(R u71 Z723 71),Z4163,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2294,Z3353⟩,⟨Z929,Z1637,Z2435,Z3610⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4024,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u6 Z1925 6),Z2761⟩,⟨⟨(R Z579 u108 108),Z4108,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1387,Z2132,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z775,Z1518,Z2340,Z3424⟩,⟨Z978,Z1701,Z2485,Z3682⟩⟩,⟨⟨⟨Z450,Z4044,Z450,Z450⟩,(R u57 Z1234 57),(R u7 Z1974 7),Z2790⟩,⟨⟨(R Z631 u69 69),Z4124,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1409,(R Z2193 u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z824 65),Z1540,Z2365,Z3498⟩,⟨Z1031,(R Z1744 u66 66),(R u52 Z2557 52),Z3735⟩⟩,⟨⟨⟨Z484,Z4069,Z484,Z484⟩,Z1312,Z2019,Z2833⟩,⟨⟨(R u70 Z677 70),(R (R Z4146 u63 63) u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1425,Z2231,(R Z3313 u127 127)⟩,⟨Z882,(R Z1609 u64 64),Z2384,Z3564⟩,⟨(R u70 Z1089 70),Z1784,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
