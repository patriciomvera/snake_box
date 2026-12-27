import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 6644392003) (lf 123710025162911)) (node (node (lf 253959) (lf 3408225) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 126458065109076) (lf 4094009387) (lf 4094009387)) (lf 936859236700815496) (lf 13208364209366475784230)) (node (node (lf 30238650343447) (lf 475141) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 101553901350691461298487312) (lf 7584211053)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 136903762043081) (lf 3482023))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 123710025212113)) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 16107044954) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 6912811049)) (node (node (lf 118209782145171) (lf 15435874309) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835849238) (lf 5704933443) (lf 1085498367919390896)) (node (node (lf 6375596059) (lf 14362484822) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 9150562459341049888920) (lf 3326223))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 15033172026) (lf 127005338427555) (lf 127005338427555)) (lf 47834058006599) (lf 9445746396616225063072)) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 16040681643)) (node (node (lf 84122774184073) (lf 11275395112) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 121510599237781) (lf 208915598770268)) (node (node (lf 10625473221738958618640) (lf 1187966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11732412989545260630046) (lf 51133398294557) (lf 3195163))) (node (node (node (lf 630789) (lf 3473751) (lf 630789) (lf 630789)) (node (lf 92919941079177) (lf 1572988) (lf 92919941079177) (lf 92919941079177)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 16040730831) (lf 1080994217999302828)) (node (node (lf 10404224882845128286226) (lf 1106010) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 12617996332616565440534) (lf 141303889133792)) (node (node (lf 8265006124671490523280) (lf 10201579544) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115288670369) (lf 123160135041180) (lf 3457321)))) (node (node (node (node (lf 286727) (lf 3227961) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 116560312827956) (lf 125905424130211) (lf 125905424130211)) (lf 111063963566275) (lf 123160269275294)) (node (node (lf 647199) (lf 3195235) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 14228111444) (lf 4094009381) (lf 4094009381)) (lf 50032947060803) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 13422362629) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 132505178595529) (lf 7584194641)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 136904298930389) (lf 3227913))) (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311491) (lf 141302345490641)) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 8121000009)) (node (node (lf 7896026205551489900678) (lf 16643981317) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 5839151123) (lf 811091)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 51133398278171) (lf 3227925))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 16643981370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 16107143280) (lf 132504104607919) (lf 132504104607919)) (lf 6376005711) (lf 68727060930637)) (node (node (lf 119307817394325) (lf 12214919222) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 120960776315028) (lf 1711436585126035516)) (node (node (lf 123705863954589) (lf 10201022488) (lf 123705863954589) (lf 123705863954589)) (lf 105565935550622) (lf 68725987057749) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 3391835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 13422510152) (lf 828759099802173604) (lf 828759099802173604)) (lf 44535120453701) (lf 15839568036)) (node (node (lf 117108525670547) (lf 139269) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 16040714439) (lf 69826572574767)) (node (node (lf 2214830107) (lf 15301927012) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 122060287959238) (lf 3187075)) (node (node (lf 6644080675) (lf 12886278184) (lf 6644080675) (lf 6644080675)) (lf 9445602264933595545776) (lf 69825498701915) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 46734412128323) (lf 53332690051105)) (node (node (lf 1433745) (lf 3424613) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 13893214411) (lf 8121016421)) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 8117414157133615939732) (lf 1187898) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3260685))) (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377215173) (lf 141302345474257)) (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 15033401440) (lf 11879702695) (lf 11879702695)) (lf 13758980293) (lf 8121098281)) (node (node (lf 31337759301653) (lf 1032197) (lf 31337759301653) (lf 31337759301653)) (lf 855785096552431766) (lf 51132995624981) (lf 2039929)) (node (node (lf 14966579355) (lf 15436226662) (lf 14966579355) (lf 14966579355)) (lf 105565801250972) (lf 12765561280206010400794) (lf 3227927))) (node (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782949) (lf 14228652116) (lf 2751782949) (lf 2751782949)) (lf 127007083520195) (lf 7315693667)) (node (node (lf 46730922074131) (lf 3506557) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607913) (lf 1032316) (lf 132504104607913) (lf 132504104607913)) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 7969822190145161576596) (lf 1572999) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 1761367) (lf 210015244501054)) (node (node (lf 106113677893785) (lf 117657945423896) (lf 106113677893785) (lf 106113677893785)) (lf 106115691421857) (lf 68725718556749) (lf 3195173))) (node (node (node (lf 1679493) (lf 3195229) (lf 1679493) (lf 1679493)) (node (lf 828759099802157192) (lf 131954818023496) (lf 828759099802157192) (lf 828759099802157192)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 117110136316053) (lf 10200743941) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 62127843434569) (lf 16175194343)) (node (node (lf 2214830101) (lf 16107233392) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 122060220711062) (lf 3252619)) (node (node (lf 11208532131) (lf 11275026472) (lf 11208532131) (lf 11208532131)) (lf 9445602263833815416992) (lf 69825498701855) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 12080611380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 1695879) (lf 3342701) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 14362329174) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 7584145481)) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 8855446076609906966672) (lf 141303419347121)) (node (node (lf 4228128799) (lf 13422960712) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 136903761928345) (lf 3211535))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 13422362682) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 8302034753247350751392)) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 1958125)) (node (node (lf 10330428896601853558792) (lf 1187975) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813337) (lf 1531270608053633044) (lf 17181909176)) (node (node (lf 8191210140627843104918) (lf 16644186232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 53332555817037) (lf 3424537))) (node (node (node (lf 368657) (lf 3539285) (lf 368657) (lf 368657)) (node (lf 3825606697) (lf 15302393956) (lf 3825606697) (lf 3825606697)) (lf 118211393151171) (lf 55531981545509)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 100949364644900102929465414) (lf 15906676941)) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 12617996332616565440534) (lf 141303956250849)) (node (node (lf 7084274890716363292816) (lf 126454038577176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728441) (lf 123709890928845) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 3277151) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342097980676988962) (lf 117661971955796) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 114912455614601) (lf 7449927751)) (node (node (lf 7822230220957683957892) (lf 12080021509) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 6241361941) (lf 1106044) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594024) (lf 119311441764505) (lf 3326211)) (node (node (lf 1351717) (lf 131952670539816) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 69825364418639) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 12080070708) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 123160269340878)) (node (node (lf 385031) (lf 3440993) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 131955623329876) (lf 7315234859) (lf 7315234859)) (lf 972888033719779464) (lf 131407143297191)) (node (node (lf 47830836387863) (lf 1089594) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 114912858317001) (lf 62129856946257)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 119311441666201) (lf 3514795))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 117111478853827) (lf 141302345490653)) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 16643981402) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 8121098341)) (node (node (lf 118209782210711) (lf 15436128358) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 4228112407) (lf 737297) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 9150593986187843141784) (lf 3490067))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 15301640250) (lf 127005875298467) (lf 127005875298467)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 15436054630) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1695823) (lf 130857723052202)) (node (node (lf 101715094462613) (lf 12080021511) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 119311307415701) (lf 208915598770236)) (node (node (lf 10625756950164884652048) (lf 92369177608216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115691372719) (lf 68725718605901) (lf 3244315))) (node (node (node (lf 368669) (lf 3490135) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 1572990) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 57349) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 13893198023) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 15033171975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 122610110881991) (lf 141303889002688)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 141300197695665) (lf 121510263619740) (lf 3162411)))) (node (node (node (node (lf 548871) (lf 3277113) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 117659824472116) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 122609909481630)) (node (node (lf 647215) (lf 3228003) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 14362034262) (lf 7315234853) (lf 7315234853)) (lf 50033081278531) (lf 15503769766)) (node (node (lf 84022336846697872777953286) (lf 13422862408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167217803412) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 12684861589) (lf 12214255633) (lf 12684861589) (lf 12684861589)) (lf 32439015923739) (lf 123709622493337) (lf 3178765))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182403) (lf 123710025113761)) (node (node (lf 663569) (lf 3391859) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 8120999977)) (node (node (lf 7896026205551422750854) (lf 16644087928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 6107586627) (lf 811059)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 52232909905947) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 1015866) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 84672462880915) (lf 3416479) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751766697) (lf 16107159664) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 68727060930605)) (node (node (lf 119307280490633) (lf 475143) (lf 119307280490633) (lf 119307280490633)) (lf 11511308765289750265880) (lf 118761551593620) (lf 69826438225983)) (node (node (lf 106113677910169) (lf 12886147096) (lf 106113677910169) (lf 106113677910169)) (lf 105565935485086) (lf 53332555767837) (lf 3211553))) (node (node (node (lf 1286289) (lf 3440987) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 123158724870216) (lf 792726454291169416) (lf 792726454291169416)) (lf 4899528773) (lf 15369535652)) (node (node (lf 117110136283283) (lf 1187845) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 16040845519) (lf 69826438291535)) (node (node (lf 1946378261) (lf 15435874311) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 122060287959190) (lf 3195139)) (node (node (lf 6644097059) (lf 109962437656616) (lf 6644097059) (lf 6644097059)) (lf 9445602264933595545760) (lf 69825498701911) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 1585320401457348688)) (node (node (lf 1695889) (lf 3424615) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 13758980291) (lf 6913040457)) (node (node (lf 100615582834835) (lf 14362386518) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930775) (lf 132506252353737) (lf 141303419363505)) (node (node (lf 1302559) (lf 1572881) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 136904298930377) (lf 3293453))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 12214829110) (lf 96218610196643) (lf 96218610196643)) (lf 125908377247941) (lf 141302345474209)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 15033417824) (lf 12819243183) (lf 12819243183)) (lf 15906480331) (lf 7583899689)) (node (node (lf 31338296188951) (lf 1089662) (lf 31338296188951) (lf 31338296188951)) (lf 104465886920854) (lf 51132995510293) (lf 25233924152)) (node (node (lf 12819095703) (lf 16107044881) (lf 12819095703) (lf 12819095703)) (lf 103915929829532) (lf 12765570287405265141786) (lf 3277079))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670245) (lf 14362869846) (lf 3288670245) (lf 3288670245)) (lf 118211393167559) (lf 6778806309)) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 6375989319) (lf 16175177957)) (node (node (lf 7969822186296669536392) (lf 13422362631) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 52232641470487) (lf 1720444884026638398)) (node (node (lf 123705863938201) (lf 10201284632) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744829) (lf 68725718556701) (lf 3227941))) (node (node (node (lf 1417373) (lf 3277149) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 136352864600136) (lf 32438613270563) (lf 32438613270563)) (lf 114912455614661) (lf 7449927779)) (node (node (lf 117110136348821) (lf 10201636888) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 62128917192783) (lf 16175194319)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 123709622509781) (lf 3260675)) (node (node (lf 11476967587) (lf 123156577386536) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 69825364451415) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3162431) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 12080627764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926090784102505085681668) (lf 1585320401457250336)) (node (node (lf 1433759) (lf 3162479) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 15033172058) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 7584145449)) (node (node (lf 118209782161559) (lf 15033475168) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947558) (lf 8855446076609772716176) (lf 132507057660081)) (node (node (lf 6375612447) (lf 14227767313) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 9150593986187843240136) (lf 3244303))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 14227767354) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 15301836900) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 16040960203)) (node (node (lf 10330428900450345598984) (lf 10200743943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136309) (lf 12544200348022960848916) (lf 140754200232120)) (node (node (lf 1318945) (lf 1015825) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 68725987057755) (lf 3490073))) (node (node (node (lf 630801) (lf 3359063) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 15436611686) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007486173379) (lf 7315693637)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 14027448523) (lf 15906676909)) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 1540282755446358038) (lf 141303956250817)) (node (node (lf 8264866511433774596240) (lf 131951596797976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557105825) (lf 123709890928797) (lf 3260711))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 14227816532) (lf 11611234467) (lf 11611234467)) (lf 119311039013061) (lf 7449927719)) (node (node (lf 1237015) (lf 12080685108) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 62128917192777) (lf 16040911055)) (node (node (lf 6241624093) (lf 1032199) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594008) (lf 123709622509769) (lf 3350935)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 69825364418591) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 12886376500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 1008928926440472734)) (node (node (lf 647175) (lf 3490145) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 136353669906516) (lf 3288703013) (lf 3288703013)) (lf 972891882211819656) (lf 15973802182)) (node (node (lf 47832447000599) (lf 1572869) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 132505178595533) (lf 7584211025)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 33539064422427) (lf 136903762043033) (lf 3547567))) (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (lf 125907571876035) (lf 123710025179345)) (node (node (lf 139273) (lf 3457393) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 1015898) (lf 4228243499) (lf 4228243499)) (lf 7315529805) (lf 7584129097)) (node (node (lf 6715326495144419672198) (lf 16107044869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 6107619411) (lf 1153054011731607728)) (node (node (lf 6375596055) (lf 1187930) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 9150593986187708924056) (lf 3178773))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 15435874362) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783081) (lf 15436071014) (lf 106114751783081) (lf 106114751783081)) (lf 5436465227) (lf 1941613)) (node (node (lf 119307280507029) (lf 12080701492) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 121510330671253) (lf 208915598639164)) (node (node (lf 88521357631641) (lf 98966247473176) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372703) (lf 68725718605853) (lf 3277083))) (node (node (node (lf 630813) (lf 3539287) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 116561655005256) (lf 101716705222793) (lf 101716705222793)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 16040714443) (lf 69826572574823)) (node (node (lf 87421711769747) (lf 15033491552) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 119311441649815) (lf 141303352131776)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 141300197630113) (lf 1826911) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 12080332852) (lf 125906229436579) (lf 125906229436579)) (lf 42336097181763) (lf 1843297)) (node (node (lf 9961593105864873607174) (lf 3260771) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 1486230763086635074) (lf 130857387475110)) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 136903762026697) (lf 3195149))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 141302345490593)) (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (lf 100344827939109294114947140) (lf 6778593321)) (node (node (lf 1253401) (lf 1015813) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 6107586579) (lf 679987)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 105565801316524) (lf 12765570287955625001034) (lf 3162391))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 1032250) (lf 1384489) (lf 1384489)) (lf 113812943986883) (lf 13060754226330580041762)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 16644014200) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 6789122479188201341064) (lf 1105978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11511308765289616048152) (lf 120960574849172) (lf 210015244632158)) (node (node (lf 123705863954585) (lf 109961363914776) (lf 123705863954585) (lf 123705863954585)) (lf 105015575691422) (lf 68725987057741) (lf 3277089))) (node (node (node (lf 1417361) (lf 3490139) (lf 1417361) (lf 1417361)) (node (lf 828755251310133384) (lf 125357748158536) (lf 828755251310133384) (lf 828755251310133384)) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 99516339658901) (lf 1089553) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 1712209) (lf 69826438291503)) (node (node (lf 4093878299) (lf 15436144742) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 118761685827734) (lf 3219847)) (node (node (lf 6644129827) (lf 116559507521576) (lf 6644129827) (lf 6644129827)) (lf 9445602264933595480224) (lf 53332690001951) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 12986944728738600452128)) (node (node (lf 1302663) (lf 3178857) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 13893198019) (lf 6913040425)) (node (node (lf 118207768879251) (lf 737285) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 2214846491) (lf 1573009) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 123709622395033) (lf 3326221))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 12214845494) (lf 100616656707747) (lf 100616656707747)) (lf 7822338331541218279556) (lf 123709622460577)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 8120770601)) (node (node (lf 31338296188949) (lf 139271) (lf 31338296188949) (lf 31338296188949)) (lf 1515577) (lf 1531274456545771588) (lf 141303956054201)) (node (node (lf 14966579351) (lf 16107315312) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 1810525) (lf 3375385))) (node (node (node (lf 7379454313395251101828) (lf 3473749) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541157) (lf 1572954) (lf 3825541157) (lf 3825541157)) (lf 127007486189767) (lf 59930162520133)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 7449731143) (lf 16175177933)) (node (node (lf 7969822190145161576584) (lf 13422878792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 47834326425623) (lf 1720444884026638398)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744817) (lf 105180088500219139439820828) (lf 3309861))) (node (node (node (lf 1679517) (lf 3342685) (lf 1679517) (lf 1679517)) (node (lf 32438747488291) (lf 13422788680) (lf 32438747488291) (lf 32438747488291)) (lf 119310502125765) (lf 6913024071)) (node (node (lf 6641530511650192507012) (lf 11274616837) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93089501971846011145191444) (lf 53331750395977) (lf 16175194287)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 136901614182553) (lf 119311441764553) (lf 3285391)) (node (node (lf 11476983971) (lf 125355600674856) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 69825364451407) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 12214288438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 1585320401323032608)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 15301640282) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 8121016393)) (node (node (lf 100615985488019) (lf 15301640197) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835947542) (lf 5839167571) (lf 1153054011731837136)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 8265118743802991411352) (lf 3260687))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 14362001466) (lf 127005875314855) (lf 127005875314855)) (lf 43435608825923) (lf 9445746397716005126304)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 15301853284) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 1941707)) (node (node (lf 10330428900450345582600) (lf 10201653272) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772715033) (lf 1531274456545656852) (lf 16711876792)) (node (node (lf 53328528793625) (lf 1187964) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672815) (lf 53332555816989) (lf 3522841))) (node (node (node (lf 237573) (lf 3408215) (lf 237573) (lf 237573)) (node (lf 97318121824421) (lf 16107700336) (lf 97318121824421) (lf 97318121824421)) (lf 127008023044291) (lf 7315693605)) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 14027448519) (lf 132507057823949)) (node (node (lf 50031738740763) (lf 14362402902) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 1540278906820018198) (lf 141303956119745)) (node (node (lf 8265006124671624773776) (lf 136349643374616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197728433) (lf 123160135106764) (lf 3309863))) (node (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (node (lf 95669055742114) (lf 123159530176596) (lf 95669055742114) (lf 95669055742114)) (lf 972891882211819716) (lf 61029808365639)) (node (node (lf 30238247673875) (lf 12214255621) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 101553310987325458780586000) (lf 16040911023)) (node (node (lf 85837127663781805736280084) (lf 1106046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150418326558640242840) (lf 136904298930391) (lf 3416479)) (node (node (lf 55528894275619) (lf 11275305000) (lf 55528894275619) (lf 55528894275619)) (lf 5570617411) (lf 105784551419033653416149022) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 109963242962996) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 123160269340830)) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 14228095060) (lf 7315267629) (lf 7315267629)) (lf 972891882211803272) (lf 15973802150)) (node (node (lf 47832446984211) (lf 1572997) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 123709085573321) (lf 7584210993)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 123709622493385) (lf 3383707))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 12214550582) (lf 56628540137507) (lf 56628540137507)) (lf 117111747289283) (lf 123710025179297)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 1032282) (lf 7449468971) (lf 7449468971)) (lf 6241755205) (lf 7584129065)) (node (node (lf 7895918115861830975622) (lf 16107217008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 5839151171) (lf 1153054011597390000)) (node (node (lf 6375858207) (lf 15033171985) (lf 6375858207) (lf 6375858207)) (lf 11658900734477227884572) (lf 52233044189211) (lf 3195157))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 16107044922) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 136355548954736) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 68727060930661)) (node (node (lf 119307817394327) (lf 12214255623) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 120960776315076) (lf 1711436585126035516)) (node (node (lf 106113677910173) (lf 100065759117336) (lf 106113677910173) (lf 106113677910173)) (lf 105565935550638) (lf 53332555767885) (lf 3490077))) (node (node (node (lf 630829) (lf 3359067) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 15839568068)) (node (node (lf 99516339626131) (lf 1089543) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 14966972615) (lf 69826572574799)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 122609976533143) (lf 3162371)) (node (node (lf 2885984291) (lf 11274764328) (lf 2885984291) (lf 2885984291)) (lf 7121298999747529801888) (lf 53332690034775) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 1302673) (lf 3309923) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 113813212455107) (lf 7584145509)) (node (node (lf 84023517546408279781031942) (lf 14228168788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 14832607389) (lf 475153) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 119311307448473) (lf 3244301))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 88859811120682653817520134) (lf 131953610063926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 125907840344261) (lf 141302345474265)) (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (lf 14027432139) (lf 8121098313)) (node (node (lf 18143619768341) (lf 1089660) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 1744981) (lf 203416228479026)) (node (node (lf 12819095707) (lf 15435874321) (lf 12819095707) (lf 12819095707)) (lf 105565801316508) (lf 12765570287955625000986) (lf 3211543))) (node (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 13423345736) (lf 22542605918217) (lf 22542605918217)) (lf 118210990497987) (lf 1876069)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 16644030584) (lf 132504104607917) (lf 132504104607917)) (lf 6375989323) (lf 68726792429613)) (node (node (lf 7969714099905612644488) (lf 1572871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 990910679573102740) (lf 210015244632126)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421873) (lf 68725987057693) (lf 3522851))) (node (node (node (lf 1679505) (lf 3178845) (lf 1679505) (lf 1679505)) (node (lf 828759099802173576) (lf 126457259802696) (lf 828759099802173576) (lf 828759099802173576)) (lf 5436416069) (lf 129757741613220)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 53331750412361) (lf 13503521126143398363182)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 999917878962077846) (lf 3227907)) (node (node (lf 87650737709102135901454371) (lf 117659019165736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602264933327044768) (lf 69825498701903) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042054213) (lf 1585320401457348640)) (node (node (lf 1433735) (lf 3309933) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 14362312790) (lf 15906250925) (lf 15906250925)) (lf 113263389532354) (lf 8121098343)) (node (node (lf 100615985504407) (lf 1089626) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680279) (lf 8855378520966094717072) (lf 141303419347153)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 136904298930329) (lf 3162383))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 1572922) (lf 127004935774371) (lf 127004935774371)) (lf 8412634141899923931268) (lf 9445746397716005191888)) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 14832771277) (lf 13282160192310947151912)) (node (node (lf 10330428900450345598996) (lf 1187847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813353) (lf 1531274456545771540) (lf 17181909208)) (node (node (lf 14966841503) (lf 16643981329) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 53332555817045) (lf 3408153))) (node (node (node (lf 237585) (lf 3490133) (lf 237585) (lf 237585)) (node (lf 2751766537) (lf 15033958496) (lf 2751766537) (lf 2751766537)) (lf 127008023060679) (lf 59930162520101)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 7449862223) (lf 16175177901)) (node (node (lf 7969822190145161560200) (lf 14227767303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (lf 106115557171377) (lf 105181121517887267174711324) (lf 3211559))) (node (node (node (lf 1679533) (lf 3162463) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 13422805064) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013063) (lf 6913024039)) (node (node (lf 7822122132367603810436) (lf 11275378728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782372) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 4093878293) (lf 1015815) (lf 4093878293) (lf 4093878293)) (lf 7084382990303170461848) (lf 136903762043093) (lf 3293443)) (node (node (lf 93469629776035) (lf 126455112319016) (lf 93469629776035) (lf 93469629776035)) (lf 5570601027) (lf 69825364451359) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 12886392886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926681115943859833552900) (lf 123710025212121)) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 15435874394) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 8121016361)) (node (node (lf 118208171532435) (lf 15301910628) (lf 118208171532435) (lf 118208171532435)) (lf 11437233557518980268054) (lf 6107603027) (lf 1153054011731837104)) (node (node (lf 4228112411) (lf 14362001425) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 9150593986187843240088) (lf 3293455))) (node (node (node (lf 581639) (lf 3260747) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 737338) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 9445746397715736690848)) (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 1941675)) (node (node (lf 88520954929301) (lf 11274616839) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136297) (lf 121510599237829) (lf 140754200232120)) (node (node (lf 53328528777241) (lf 1032209) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672799) (lf 68725718605909) (lf 3162395))) (node (node (node (lf 368645) (lf 3424599) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 16644571256) (lf 101716168335525) (lf 101716168335525)) (lf 127008023109831) (lf 6778560549)) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 14966989007) (lf 132507057823917)) (node (node (lf 50031738707987) (lf 737287) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 1540282755446259734) (lf 141303419248833)) (node (node (lf 8265006124671624741008) (lf 10201563160) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197728417) (lf 123160135106716) (lf 3408169))) (node (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 61029808365607)) (node (node (lf 47830433718291) (lf 12214902838) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608667668) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433495704) (lf 123709622509721) (lf 3449251)) (node (node (lf 29140078370853) (lf 11275321384) (lf 29140078370853) (lf 29140078370853)) (lf 6644359235) (lf 123710025162959) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8be1af8b9480bf017c02e88e9005a00ac014822f11ea2e344908905038624c42f48b9911f20b6c17d87ef0fe21e1c3be88d50fbe1d5c12d870705420b0a5ccc93111d62394474802d0052238c5978b79048a0f1405084c308be02342b68577121a2ccc42788510f0e1df446a87df0eae0a8412d4b8d91ea04b402f88e9005a00ac014867112622e3448c85e9120a2e6447c82db05f61fbc3f887870efa23543ef875704b61b9437682c297330d6c4728027165e2de415d8249003e07c4183830b07560f4c07b85770e752e36016802b0afa2e5c47c82db05f61fbc3c388d5171a1cda5cbc3550e7908be1af822f12422e5611e832e845f0174474802d0056238c4988905038617a45ca88f905b60bec3f7878711aa1d5c375822e972b23ac47288e911c62cbc5bc8239078a0284261808d0dda1d5c46a8787109e2ccc4868b270aee139c2b64b33805e00ac5994b8d8eb21d3c372892496f72dec47c8b8d11ea24141b3873d0e7216043ad89090d6624925c9c5770e792e461b38738971f160439b4b8d96f623e4017802b06d62d6c39c857d0aee24c448c890d120a1d6c492892d0b9214f442788530f0e1dfc46a88cd0e9e2e2e380874096f700b401582d905f60c6c3edcaf90fdd1e1648880030266067407d805d0002238c3ed88fd021e1ebc3d8876d0ee21f043cd816116f61e144904b898bd21d425a2c5e50ad51e163c28b4511e92de61a7832c968b2de43c388d50d6a242422b86850ae21b8c2f28b448f0b08f45b488f905b600b4015823d0f092e0634f88f496f72ddc4984b79805e00ac427869f0d6a248448484571662243429c851f12292dde47488e30e6622d43c388d50ea21d3c26b822e8fb71f6c5aec2e112011f6e18d838996ba1fea18cc2d107e108c63718686800703ec1188003020a23f447a8221071203ec1188003020a23f447a87db04420c623edc1330462000c08287da96bb1e1c3fcc8b50e651f6e47e88f5044203ec016802b0f0b2da45bb438992520d7c197431996d223e416d8900845f1bb4046422b8f0a1fe2001c23111ea0884099819d01f60174001800111c60c6447e810f0f5e1ecc5b4876d0eea23e43e087db02c208ac11782db05462dec4948389167d0c66488823111ea04cc0ac80fb06322de4494822117022d744904b8786e22e16168826e970715f45964b5d825a239447580270fd2014c0dd890506e209bc1628b5c970324141b887390e7a1d6c2c089250d3224225bcc8f504422de4490868b0d0e115c48486af0de224925bfcb7110a12df63c388d50e9d2dee1108b79805a00ac34b8691124a247448282d116b22dde47c8b7585f62dce3f88b718efa2dbe45b873296db23ac47280270af6144c3af87250c7e190439385ff0c021b7436f80a100f20afc0c783ec96d72d5c3994b6986a20cba5b3c78310ad2d9617d8b6390ae2d8644387f696bf232c4284b5d91d6239439e87390d160f5422f8563037202825adc36b0e792d661b1821304d12d5e45a8b5391ae23525a7c91d168f084c1834b398b761d12118c13301f608c459c810511fa2d1c494822112022d3c1c4c7ef0f0e20344828b2f11f20b6c1ad8331076a0e225a3c2210d621a7c4928b5112411f6645987d8967308c41108133033a03ec02e88e90002238c4888b3912522d4c47e810f165e1ebc3d888f90eda1dc43e0879b02c20b6c59f87ef0f0e20345a3808d05520e261c4838c96ab0d6c39c4b4791fa088459c8b4712512d4e110822512421fa448486b3124a2d46378868684ef09dc39c4b398d3e2ce44904b4f965e2d3659f88f896970e345a4c78710192d1e261890511d623941ad8331078a0f0c0504b3f85b60e2e016802b05f50e261cd892c870b115c59842f58862121a13bc36705f623e2118c2210266067407d802d00560a8c13b838907160e14118822511fa19ec34f8929165e23e417a87ef0f0e235459f4b458eae24c25a1c58d0e6d2cfe3a78930846306741518277070a0e2c1c4805f0006238c59f82309683217c45d88da967f24841108133005a00ac0828911167224a43f489090d66249434386e312621d3c46a87870fde0bd447c8905167b0d9c59dc75b0e712ce635a87e912112cde3cd882d916620b259ac08d166a1e623ebc4310cd908c611887d7166b1db43f282789667147c29c4b318aea15b258fcb1f0fe12cbe1aa832e965b1d6439b47e988ae1a2a13bc05f00ba000c000816104ee1f1444e87e896570b6c1cd82f696531b243658068964f15dc2b54b258cd619a425e86df00f12c8e3358669097a10d2590c4e9057e028258fc8cb116d2c764ea80d9141d2c6e06685369633041418e4b17882e14d258ac22506352c4e4ea8b11820a03642ad8537161f2c2442d4b0d8efa1fc417c4b0b81a614da584c787109d2c1e3c3885b0aad2bf6008820315f92c162c1856c96071e64580c0690eda1e323b3c76700212bfe0088afd80d21d9c461878a95f722d457cc8d70ff52bde1db874e95eb115c2b44af3882e29aa114c22704522bc6008808d0ed623143cc4aef8f320232576c74115d71dfc4664ae986ba0552573c11b0ad92b9622b8ae3847a1a2a570c69714b92b7e109866a95bb284c56dc69714292b66540869715052b5e50f833b14092b4e5698ad595722b043478ac695a72b4c55a8697156d2b4e34886a3157d) (q (ReplayFast.packedGroup 6 0x1b7403c4b6d91d623942b58b3109ce180405084571242009c5cf89250a260b243488727123a1b7436f8b6d03aa01e25ebc6d30e412f561ad873a8edb1a6c5ea468186b61cf230acb3108762f5c340422f8dd61d32001c00301f608bc08288fd0eda18544944bf78862199a30ac90517ee185419a8349068e23d447c88eb11ca2de45b483c3078a08f4050892117f723ac013869d0d2e1a445a78909124a24741d483ab079e142403c8bf98dba1c9a5fbc615066a0d241a388f511f22fd65bc8b6907a608f45a789208edb08bc08288fd01f61db41da8ba312092bae57587f28edb1db44984bf18b922f6c5d647b795d6214a3b6c003045e041447e876d0f6e1f0619a87388f6f1db419a89050eba1d6c48c892d124a17ac3a888d50f0e21fc30d861709f617244848bc512191db6014802b027a1ed43c388d50eda2eac47c82ff0f6e1df43f8802d12020e0c17d4771847a1a1a3b6c9050eba246449883158bd61d42117c003033a03ec02e800111c6244418a8311021e1ebc3d8876d0ee21f043cd8163045e2fc447588e511d2238c30a8349068e23d447c890516d208f411c8b7912420f1449880a109860234376874f11aa1e1c4278b33121a1a74484845316612fce238890897e30ed45f8833506592fc6000805d033a238c188810f0f5e1db43e0816107020ed400180fb05fe23e45bc890497df115c3424b4f8d222d3a30ac02b00522f42117c05d033a000447183150622043c3d7876d0f82058c0b0800301f624a430a83b507022e6c47c82ff066a0d0c47a8905045e248439c875d0eb624644968931124a17a42dd86e50c2e2fb63a68bc796a621fa17fc02d005600a409e82ff0ea72ec43db4615925201740ce800111c60c54188810f0f5e1db43e0816302c21ec43b8879b10762444001802f00562f1c19a87530e7615f42bb8919121a16dc28f853d109e21443c3877d10ce22044988061000a17a42d6861517d713142464be9857602825f3c53d09f6214c30e8be58efe220a3a9c8e911c624143ae875b123224b449889250bd216ec30b887f0f0e23543a98be38dce1ba40464bdb90ae1d143c188d096132c2446a4bc7805e00ac014813d0f6e1ee43be877f0fe221444418b3f11f22f1c5ae857d0aee246448685b70a792f1e482875d1262246449685e90b76185a5aec3550e750c564888003033a00ac01488fd120a0c54189831716ba2f6c5e34be18f761e0c45f873297bf17bc30d8bdd89961d325edc905005600a409e87b70efa1fc413b4bd986ce1cea5aec02b00522d745e3cbd112512ec646587f0973f2cc422b869712412d7602e88e9005600a400088e30eba246449883bd076e05843e0876d0f3202342f78b9f11aa1e1c3da813c862b000c0ce802b00522d7418a813d0f6a1eec3c3878311aa22fc5d8893084ef00b4015827697632ec45ed82c312312d765e3800316ba0cd41a0873912512d760158029027a1ed43c387fb16ba0c6a5e3c003033a00ac0148bc7062a04f43da87bb0f0e1e0c46a88bf17b224644988bdb80ba23a400088e30ea21d3c2f785e905562efa5ecc75d17612f5e5988457124208945eac8f517a70dc439e4bc7800603ec5e3893097a31ccc09e88bf179f221c3dd4bc7805e00ac5e3833d06720d0447a88f912521d743ad8919125a24945e7890d0b9214f4427885110a61e1c3be877f11aa2204466874f0c3a1c0c3a04bcf8aee2d6a5e3c02f005600a409e87b50f6e1eec3c3877d0f061fec46a8851117e2f1a340c31b0e561a025e6c42d0a8d2f2e3bf88b88f7f230c3df4bc98ea2135c3a74bc78ea20c6c39985e50e5a24a429c8b2712192efe04681630f322ed646287c097631ccc4944003833a03ec0998003020a241447e8bb112322ed41da89310bd62efc494835b125a1d4446a87870fde213c39c8bc386b624043ad83d3124a00b45958bad11f224345978307178623d43598909178b163439e4bc3847a084c490868f12392efe2f58bbe978310ac2478408976b241447e8bb5174624a25dac8fd120a24044968733116e1df43f8802d16562de447c4bb1920a23f40dd805d11d2000430681c30f921da43cb87bf02c2058c5da89310be62f04494875d125a00b45d88bab165623e25e0c931076a2efe3998b570ea12ed648288fd005a00ac5da892906b61d745cd83eb11f20e545d882fe976b149447e88e911c62ed449885f30772023439988b50f0e216c46a8bbd8aae13543a64bbb8dce1d325dac525176a24125dcc78711aa1d425dac9310be62ed25dbc2d107dd2ed6016802b16f223e416d82fb0fde1e1c42d88a911aa155c3978757087619d4371868512412ece12d88f497631fdc3c18857175a24345d7c5890e6d2eb6017802b17492eae1aa87389753084c3344ba7886601e25d2c51d0a712e6e1aa832c971b1e043f04427884e151a001c003076a03ec5cd8905171a23f45d1c35b06592e862e4853c973f1d6c3a686e712492e761b887389737000c1da8133033a03ec02e802d005600044718929120a2e3447e810f16f21ebc47c876d0f8205841c38b74973311742b84b8d92622dee1db89008fdb22dc3c2c8cb11911c1e3be88c90e890b0e2be805f8eba1cda001c9110f0a24a40018133033a03ec02e800111c62dec47e810f0f5a1ebc3d887690eda1dc43e487ed0f821e6c0b0805f02c5) (ReplayFast.packedGroup 6 0x157262cc36b04e1315e06a82f8974b03645d24c5593120d8c4ca4c538f1601a2628c33b1319313e1a3873295db2bb445c4c4d84de08f44c64c4b8a3a312606c8536988f10ec3b4c40b09011d9e3b48766988b0ed41ca83ec9887110c2ab4c41872a0fc44ca4c3f81b20be244fc08d0dde1e7c43d889e987b230c41c43af880a12c421c43ad875e01cc1d64c3b83e20c9c1854c398c861bc45604c378e8a231c3c388d515ed2fe62888bf8986b0d5c619c23d04dd30c625c84b50ccd30be37c82410d0d30b61ab832a98571acc34d8a7308ae2b025c0c45f170130a625d8434984f2aa42be8a8e984b308c535857d14cd308e2c085931519308625d8438983f304460f89eb0d4e29b260fc6b30d4a27d260ec6f90e49306e53b8c198d5a2af2608cc11156d305e1a1804b0279305654c85771511304e16c82db1439304653886ad13f130366068c0f94de1ab44fb4c0d8d261a544f54c0b835206cc1f64c0986de075c0aa4c078b2a18fa602c4550d09300e2bc856c980317fc31b4bff8de21a125fec0f10a952fee22b856c97eb084c1854bf38e4e0ad438e4be5840e2f8e119826c97bb07c41834837914e20da5dcc5ff1767114c2b74b818dee1a125bdc6c50ccd2dde110868c96eb179c30b4b6d8862153a5b4c3b706292d3e5af88b6969b088434348e58862152a45ec36d0e7521de3a0885196a6231a225c9290896000447888510e71112e49488bd177221dc00088f1120a1d6c22548bd9252000447889110b0a1cf443bc00111e221461b98904903b17ac18a87f19682155a3f0c8bb10bd1eee58785568f03235c42d444b925a24c449285eb08961cf23bacb090e99112e2c88599121a24245d685c909f6214c5f2861280bb0db4001c5850e79000607d80031252000408288fd00ba0d241a388f511f2241419a88eb11ca2da45bc8239047a0f14050892117ea2fea150c08d07821e7444e881c80bb000408288fd000624a408180fb126200ac0148733116e22fc3be87830fe21eec09e8b4d0e6622f43c087e1116a1e1c46a890500ba23a4016802911c62de41a783b5065e1d443a78315044217e40e187c90ed21e5c225808d12420a8411e8bb28003000c4948001068e2dc43f88b3f12010016016802b05b22dd2000c0031252001447e890501f623e45bc88eb11ca0f141e180a1069e0cbc000834911ea08f4490877517f5212e109880d8da619a23bac3d3169d00060018929000a23f448280fb11f22de449883b500ba23a401580290002238c39988b5117e1e1c3c188d50f761d4409e81a517fa043c0e185018f5a230c3e444c989922f72225cb77076a0cb41a88b80800b0014498431986c62eda002c80d000901861b18318800b00a4015800312520d0448880fb020224145f0813d00c20174474802f000a238c39988b5116e22f43c3877d0f022354428883716f61d3c3a884d717fa24640e187c90f9a1da43ba8797105621dc4258be316ee112c2fe8501166611c448689090ae62db2406c911101a24c25d0c02f00562e82406c0290056000c49483410e6622fc3c187bb027a22f43c08837116a1e1c46a8905020203ec02e88e9005e238c406891903861d7c3e489250ed21e5c5f1874f0e9a0ef40468b4509a613242bd8bf297c723a44718be2901b000c49483410e6622d43c388d517fa2dec3a847a186c60b441f3477b90fa09de046877b0f41000e07d8277020a23f40018133101a1f025f8c3b506292f9e1cd838e901b00b40158615101a23e4482875d0eb624644968931124a24042f582db07362fc417e890d0fe216343be890911022f0e27d861a901b18545cd83b5120a1d743ad8919125a24c449285eb062a23543c3887f0c36185c27d85c912121634486400384ee041447e80fb000620345aa8904901b20345dcc9190eba2412406c8fd17721cd4482892d1262240440688f916f20ed418a88d50f0e1fbc4278bc2977323f43408904901b00b416d839b16561fbc3c3880d071e20d61da832c84ef244413b81330f8218542be85770b0224644868909120a00bc015875b125a24942e48be68eff214446588808c2b0cd439e4277922203ec30a877f0afa15dc48c890d106a0ed44828bb910ae1e0c3fb827711fa2e6c5a6cb4d12012ee6017802b177120d641a893084ef1ce413b836705b223e241ac57d123215dc486802f005620d429e884f0f0e23543a88bfd8bd224525dcc53d106b1724496477f8c2a1cda3b6c40308c5185648880fb005e00ac01486150afa15dc2c08919121a2424482875b125a2ee449246158c2a244407d802f005624143ae8919125a1db448685c90a7a215c3c187f70e7a00b4015835b06ce23f447c831705f51db63ad8925125a1d7448c802f00522c9c2b685e508761db448484fb08e220d43bf88830c2616ec48a476d8ada115c3b689208c2b244407d802f005600a4482875d0eb624644968931124a18542bb8581121a24245dcc5c909f614f4428877d106622042388613087617942b84615805e00ac0148615121213ec5dc890d0b9214f4428877d106622042388613087617942b74bb989f600bc0148b270ada179421d8471177220c230ac02f005a00ac30a890d0b9214f442b87830fee1cf41ad836711fa23e4449c2d905f518565938b310bca115c49086e50ea2236c3bf87ff11261a0430a88fc973f))) (q (q (ReplayFast.packedGroup 6 0x8443344d938bd635ba6c8c4250811363e217866e9193232445b4d8d8a4a29e26c5c6d50dae01e23cbc797011936262e78d8787461d126c2c2ad05560c6a6c1c3bf1b0317c43a84d7f81aa0e8c17c4d7d82f20be23c9c06910f61e4a6bdc5f31af314942ab4d77831a18e26bac5bb14f535ce31a87269ae31c7c25c87249adf0b640828339063e32742af4d6d8f0a21726b5c5850e7535a63218a7e8ed71dac00848279166209a6b3c849104b23144124d658b321cfa42fc8bb10be156a6b1c04f029935860dd83e69abf1b8c6aec43b0d09356e2dd87409ab304144e74d57968232226aac8510e85232646588c90e85354e2cc873c9aa31b8c3424d4f8a1a18e26a6c4250ccd125624a84089a97149453d4d498ebe144c3924d47889a10942414d4580f2350e2178666973f1b7c5cf482b918620aa6a0c23d065534fe17083b7071d34f657b8a1e8793090c19943c78792026c1e34d05919a220c2e78d050e8934ee1df85fb0ea134e623084dd09d21c8269bc1b7079534d61858307031603da699c3c5022e0cb2591cb23006e19aa698c4b90a2922ae455872e9a5f11a43094d2d882e29a2695c2090cd12fa60228be89a5300cc01b854a9a4f28ec51c8a3f1a4b147c58b4d238ea60be2690c9510141347e2bb85489a3b06cc2b8479791861e5a68dcaa30b1a29a264dc72f1936155a3c5c0690dde1e2c44dc8c31135345621d8d149a330234085879d113a1eca68bc2db05ed345607d855c8f0703643c188d09a271b4c393485b909e041446b885b0ab92f5e05980b10de22f5a688c58d1881343e36384170e821edc29a48539176214a448c8bb11211ee645d87b89a1b1d6c39b4d0b8eb62f62684c72d0a6d341e2ba8af49a0702cc05886c51a0534160b98616900720844014d038de21c8a680c3b507d933ce20b853c99e30dbc1f3462f8c5e1df405980af00d601bc2f0863f19ee33c44d6862f00d601bc2f0877d016602bc31f8cf30d4626d267fc0b301621b1467ec6f10e4133ee11b868699f333cc4da4ced93621a746764cf18efa02cc31780af00d601bc2f0863f19e233de4dc8cf58eba2652678c62f00de01ac3be80b3015e178431f8cf119e71d7c4ca4cf18c5e01bc03585e3136a1abc676c999188302cc05682f4914b229c4524b6182ae2602594cb4f0a6918be035806f19da18bc4d085730bc5215e42b8b6105f118be676806b00de18bc4dc85890bc5235637284430f371fc43a64799993a0c72317c9a50c5e17cc4e0478d8f360232317cced134a14943178937014623ac2da89c118821ccc45b88b9116a232c45d88d7119221a446d885b0b5e1d343a885570ab60ab426a81a3011a1e64462878d137a23543a08745136a05b45944cef893a1232620c9c1066a33b431785b5188226f241cc8c310721232676c06b00de1782675c3fb091933a6046879d113a1f340e04ce78dc61c8a672cbc70c2d31361a48c4d1309338e30e8885910e2212670c42b0ccd337e2928c8899bb1b143344ccb9996261266cc39b0e89332e61a89b099431e0443f4b7196e223223bec77d0f0f024c047860a8efb332c3be898d137a270465085e50b6a335c4dc88d5136a1e1c2ba86af13311e1e46a89b50d461e1c4d64cd38dca1d3246ac0b30162334a3c3ccd90f0e23543a88cdb876e264266cc0b3016202b446387410d8a1c9c4da86af05ea266266bc5770e6d050e04789390286031c0924ccb8126023c66548a391aa235c4514cd581e2055a3bec9c1137a17942da8093011e1df419a8995199602c405783ef07e20ed41ca8751191f21443a2477d8efa323c39989b899a71c9c39286c50dc633363a088510e991df666689b5137a27042f285b5016602c4049808f116a22dc3c3877d11aa23243a687410dc61b146658722999b26f464789b9138217942da8ccd0c4631044ca835719a31ac44c24ccf916e1df44648c8b8e8a0e6c4c84c41816202bc62088c70f0e23543a883b51915310605880af18821d12666c093011e1822647cca10126023c2bb8c8f0e76332e31186089993185c3a28cc78f0a2202662c73d06b61d92661c0af015a046c1b0815499830dbc4ca4cbf82b216ba601c11b18050de61bc80f106fd32f62c288bc99771b8c3a64b37966e023265cc0b3015a32de22b8581090932d62c0873c9967036417d4cb189f6184a657c371132932b618d8cab91b61ffe45d87fe9953237c5b38534994f03645bfcb7f0a6d329608d835902a9328e08d8154994301bc03585e2993f110c27d855710b61e1c43f8612993b218c44388009937217446588aa993314742218417161f155c5878534992f0ed43a84c95872a1d12649c2fb0fee1e0e3c1885718ed1eee3dd8c769923216c3c3887f0c2d323e1ad8994991b1e0445a4c8b87de2652644c1050ab5321e42781050f0e216c2ad4c7b98f60be2642c6e30e41320e28e853499031f6c18e4c7f816202b463ec35f186531ee3c087ee98f30dac39c4c778a3a14da626c0b1015a0cd41a08c4c98eb090c3464c7384861a2a638c0b1015a1aac138898498df2cbc4c64c6d8bd61d32635c2e1063931a61aa830698cf02c4056835f04e131961a783f098c716d42a64c618a4e1d9a62fc5210a462bfa62ec13b0ff71fec46b87b498ab0cd418f82d918a911b62ae846d02711dae462876a96072c0c0464c5b820a) (ReplayFast.packedGroup 6 0x37c60e08def8ef21f326f6c5b70a3e0b6c5af886310ce2ccc29a8c770b5e16b432186450c8e105c20c80db01b2034c0ae8deb0aae1e0443f86130c2e131441fc1c1091a20fc3e64deb807e13346f4c449002220ba6f3c95b133e24446f2c7c105b62d7c5d8886705f6345c322864701b6034c1cb876718a6171c6f1c4190a693786246876f1079377e50685e71415324e06c8c929ba337746e48dd09bbb36dc5674ddb872e2bfa6e8cdd1159937663e481c09baf147c2db86130c2e13243c887cd038205a40b885af0a6e214c4354dd19ba2279c3558a429bab2ed45774dd19ba227f46e9c3450d5628426e8c733116e22d445f8b5f1762218c3c08b53110a1d443a683bb0772374c16d8b3f1ba227cc4fa89ed130624fc4f789f10a4a155c2db85ad0ab6219c26a85350a6e0fd405a864715e1374e5048a0f1286261c5068a0b0b6e147c2ab85370c2e16bc2ad84d502e202dc0978aef0f4e03726e8c733116a2d4c3a883b907761d3445f88850f0222dc43182db0d5629fc4b389ab15522a3c54e85250aae16dc43385ad09aa184c200849b15de20ec2464dcf8a4a156a5efc61717be171c5814dcd93d20d145024dcb9b960cfc1a28a009b97278c19d89e49b9337246e58a9b0be62a326e5c5e90bd62a2a6e4cab31532179c5534dc785c20c6a6e2caaf0b762a8a6e1c4df09ce1212279c4f909e62c0a6e0c47b0e4136fe07983ab061136f6082855e9b7736ec4f28349138d36ee1a0833f138536e655985bb154d36de55e897d8d5627fa4bcc2b9057a07da4bac2410d1925c602380430ad925b64e4895d138d25a6273846492c3258451b4965876e287a4b0ca1f12bb0edc3a84607806a00cc18546038c0e02743014959993a0c7a4aac6a70d622ae24a8c0ad00a925364fd8a49142e249c55c4949945623bc500494593a604145134939951616ec54648bb917624e43a049418a9606342a3493d82420cb249cc7430736283c2dd8a0c91af007c46b492787361b1c4778aeb0e85245e02380450d1915562aa831e918707cc46148ef84022caa46bc0eb11970c2c18482990431231621b8546917722ec3a048c38522085a45dca41116716ec51f4025924e0092458c913116522be48788b0915b241c45748ab91fe22b2454c92f1155229e48d88a8913b24ac453488f92662272446c90b111d222e47d888c911323cc44548879246222243dc91f110d21c647b887a90db240c438481f922e21b2050c8ef103d0106018804080ab00c402a405180620142029c03100a5013605280390099007600e80a08037006c050401980320282012c971004922ce4ae80249163256401248af92a20092456c949004922ae4bc80249153259401248a792ea009244ec97d0049223e4aa8024911b2514012488b927a0092444c96d0049221e4b4802490f725040124871929a0092436c9610049207e49c8024812f025c0124095812a0092023c04700490116022802480830104012409981320092021c043004901a640f80688023207c008408d90f602323bbc87b0eed1e7e44e879e8f2322743c84779913a1de23b9c89d0ee520fe44e883e8f3b22cc3ce476f91661dba404c8b310111f4e45987d28f6322cc3d847a991661ea23c4c8b30f111936462864c90d32314438483b918a20ea3f2c8c50fc91f4646287d08f4f23143d3481b9186206a3f1c8c30fc51eb646187ac8f8f22ec3e34867919622aa431c8cb10d1203e465880e8f47235c3d1482191ae219a0f7c82103dd205641088148f7b20843de44ad910e12b20bec88702f9031644380c4908b221c4364843910e218a26cc8a709b11cbe458872e8f9f22bc39747c7915a1cba3d1c8a90e5d1936444864c8f3f2234326479d911619323cac88f0c99136642284d8895b210c25641ef8f9e07ba0bec7c702f903163d180c4811b1e7c04647918f3a0232034c79500d11e3e3c780688ef31e4403440118ef200423bbc77700211dce3b980108edf1dbc0084db58d2e1a7c4fc82130d3a29c46d9c4310cd508a601e82289b631ccc5574d39808e34e26b2c3751ac934ce1ac8d3298571ac4615400586760012086c03b0219070605381c08387029c0e140df8056037a102c02d0409043e01d810e821700ec085422d807a08b2224c03f08911076017841c883700bc20d441f805e107a27ec0ab09f913fe05584fe809b00a402640dd80560372698c0b31a61330e2c28cc28edb011c3b64c29806e30a2610c03718411196023846488c3011c2304463808e118a02ac04100a9146e059851a8a2b02cc28a45198166146228bc0b30a2d03d601980f481ef00cc07b40f9806603e216ac0b105a90b4e05882d283b302bc0ec41df815e077a028c04100a1078605781e080a7010402941db815e076a590c047164104960218124824f010c0934129808604a2123c045048d04ae021812a886b00dc21a42d781620b5a10fc035043d077605781dc849701141254249808a092221cc037087110de01b8436843b00d410e4219806a086210dc0350435085e01a8216875f00dc1d74daf8db219a26d6c04f02a936ae22f868c9b5318f431b81d70b41369e0e883f09b4b13ac26f87249b471c7c27087269b43013c2424d9f86722c626cecbc70c35232646487329b37013c0ab4d9996d631b26cbc42f0cd51fce45d87f2917322ec45c87329b2b)) (q (ReplayFast.packedGroup 6 0x39465688e4f8bd22a92726c52b10cd39060e0861c9c6738cc26689fd159a3904725c69f1585390635a86b114ea2b24683838517023902724c74d0dc62fbc723c6b514e913d627a86129c8b07e43344e439a0e0e145f784eb1c8306d43044e3f8cd6199c71ec29b042d38ee61885149c730d6471bc11b065938d61cb81ff05ed38ce66b84cc9c6314b4295815d15e1381e527835b144113366e484cd0c9e381c5438aa5156228644bb89bb125a2a5c4fe8ad10a3a16dc16d84690ea225741dd83b9146629845aa8acd068a1ccc45b88bf16be221429b80d91bad11a628e88db11be214c3f084690f8d38be4ae8ddc9c5b1dfc29a4b07960e22d2715c8850c2538a63728bed1961389e4ae8a0116aa2812712c95d14522d5452b4e238a720bec710c40b03f219aa70fc247004607c45914e1d994232c270dcb410e99386606c85b70a6d381e6e48e07154a2a5c56885251c3228cc4ae88db0fc2322439b859113bd38665aa8a609c2f25741db8337044a38566558dc69c270edc58a4e119bda2892707c3b70639383646c874c9c1713a42304e09991228ba703c52f099a193c6e48aa5156228645668a9713fa2b4429282db068a1ccc45b88b51762218c4338b531ba13816077854e9bfb10ac2044dd1868a2cfc3a883b907761d343948733116a22fc3c088850aae156c5d1803f07fe19f426a8dd10f1a07ec3ce4ddb89ba1452266cabb099a14bc6e48ddb154a2ac450c8acd125a2a5c4fe8ad10a4a37fc1008dfc9c070eec700c3b9160537fe1a287329bfb22dc45a88bf1762218c3c08b53110a155c2ad8dd10ea1376e6e48ddb152d37ee09786169bb7376c5524ded8e760d6c1b089ca9bb7376c5584deb8b2237a61b0873a9bb7376c50c4de181f60cb26edc9fd05b614943988de11bb62b4418a88db0f8e191c32286430a4a236c46c87e110c6155c2ad85af0b5a112c0af8dec9bb70b6c2928ddb10ce23643a88ad09bb716e42de82010a4a19143238977137624b4568831511b629846f287f30fc2277c2ad834301fe376c68b4de58b2214026e8c1a3174600fc1dc874d09aa1e443cb87ab0f9a37942d7861702b637426f2c2db0b7a16e4629839705fa345c05a834301bd378656883b71bbb29846e9cb55146537461c081c10686345a59bc03f07721d3426a8b3708912e8e05580a70c3513365d183b5099926964d2801d0032006c40f4469910a155c23486129a4f107400888289073107441c882288d30ffc26385370a6a034c23484a11bfd13366e48d27099a37743a888db11b2214c3f08bcb1ba237946f48deb0a4a155c2ad8de113da374c5424de190c62ccc2db85370b5a14d405a83fb093a105c6f04deb952a374c4f74de99572374c4fa4de1807e37826f3c2db10cd37964f88aa31ba7374c3994dd193e62abc6e98db09a4f37245208a3b149a24044a58a43140628fc51e85b70ea2379428f88db16be218c3f08d27190631dc2d785ad08ce104c06d80d31bd513365438dc9099a2a3c54c89ef1516282c54687510402147c6f388d88a030dcc39d44cd954a1474266891d12ce2aa45088abd0b6e0b6c3a888db11b2237c42987e10f8e218c442853518ee155c1ff85ad0c26127423480d31c01133628e84cd1436283c47c89430ea216dc46d88d910a61f84431853518ee155c2ad85ad082e106420980b51bc1133639884cd0ea22acc28089fe899b0b6c28e88db11b2214c3f087c710c62ccc2ab8ab10b6e16b42668de8974737446e48ba3148228ec52689011296263c5218a03147e28f42db851f1bca2d7c4318d270a6a31dc2d785ad08ce104c06d80d31bd6210c3c088df10fe1d443a68617033213441568dd59baa05826f5c5570ab637ac0ce886702c20b743b787c29bcb28ec5208a3f0a3e16dc4c7894b10ba220446c85570ab6184c30b87510e9a131c0cb82ad04ee1e44417884d0f8a37ec2d7886b10a6349c29a8de508ce106437284fe9bf7065c05e816902c1379651d8a3f0a3e29042db8d270a6a119c2098448974737246f28a1b1412283c50888f91286261c5068a0b0b6e147c5d18b5f10c614d42d785ad082e1064209815d02be37842ab884311be1d443a683b9070e134457788670c8e1daa6f0c4cd1bd6219c1738de09bd7190c3238dea97472824505851f10ba23642ad895d01f628045d18a049bcb37945434ded8d5a37aa6f2c2db1b92379448e896713562aa455e8a8f153a16dc2928ded16be218c433853518ee16bc2d683f901b2034c0ae849d1bfa155c6fd8e01899a37fe20e882310561d9c32584489bfb210c3c088df10fe1d441dc8dd69bf7155c2ad84cd08d2184c43f8b530ea225746fcc3b91a3137de3d8878c9bdb23644ae8a2b16aa29626f2c2db1b922a9428f8ded13e627fc4c188f5127e16dc6fb8b5f10ce14d432c8de49bef27bc28f885d11b2156c4ae80fb13ca2e8c4f44df592ba37ce43388d89bdb37243988a971562140628f82db0b6e37b442e88810aae156c3098617098e112c0cb8df3066e0d0c28085af10d6214c6f487c68a03065c0ad815f038214040854df38156131c01f82010a3e37cc32286471bd2213c42c8821045616bc2d68d1702b6057c24d8dda9bd3191c3228643007e14d463b841701a637a26f9c0ab0402147c16d87c70f9e1cbc4358b67045616bc2d68c771a2e056c24d80d9072e) (ReplayFast.packedGroup 6 0x1cea691ca311df2277217fce7f05b60e6c66c87430b9a2d2c17f875111b6236446f87f3101e22141c58d17071e0e340fd8ba30c231e4c78842ff99b216d439882db073617ac17f8c810c22262c4cf85771a3e2d140668b0c9903112c1c58c8111f918462f8839b0e862d2c66c85cd1cfe0b6c7848779000e00ec4a387c5063a058c3fe880f071d0bfe66c86110bd617942da82db07360bfc78980a5133e395468f8b2712fe033407d8d2302753c4e66c86110bd617c42f2839b0e862d2c2e68e7f05b63c243bc8007007600e44ad87c51caa058c49d838f02761ee44084e7f85b60e6c73f4f119db21fac7884005800a23f2788c08704f10bfe17f89111caa23c2787c73312e539fe6c488cd118e1fcc5a48e7e9e1b36245758d7e9e1717bc2f882db07363c2446688c70fe62d245a982f9071e0e343a780cf1cf53c262f785f105b60e6c66c87430b9a2d2c580879315de225c784874f11b623643f9880f1db20e3a784c2db07360a9c374838d0da220443f988ee96970b6c5a54f0785b60e6c45b88b50f0a2ec44078b5319b236241c787510b9a17c476c4f0591a2221430b44f58b9a13d2781c1e704fe09e2060c4d50abe155c060810a9e0317942f58e5513dd02d605a85290ab53bfe16787269dfb03342a44efb83fe0bf277cc5e50bd6395454a4eeb929e251c4a9835b17893b361cd82db0fe60be46bf8d1703f638d41c583b907763be446388d116922d4c4428ecd07720eec16d839b0b9a3baa77cc39b05b61fcc6bf88ef1c6a345c1c583b9077633643a185cd1db2314c3c98797112e17bc77c8391102a23843a686e70da13be63f9838b1afe173462987e31def07ec13c4ef58aee16444e84ef38bde3a4c26485cd1be2186a778c02b0052000409c4eef929e255c6f2893a9ddb233416d838b1dc93ba61dc83bb05b60e6c2f78ee89dd73a4c774ce7d15dd3b9e3fb8bcf02713b3676c8ecc9dcb204466c85cd1b120ee41dd82db0736345c71a8ed903f63b363c98ecd07213b561dc83bb1da93b8e21885469dc3345c71a8edf83f62bfa76ec529017a156a76ac733116e2ec471a8b0115de17bc76a4edb8856151a76cc2db1c6a0be43bc80b70f8a058a76ac8db11061f2c76a8aee9daf2dcc7394ed58992070430d4ed38332185a719c5c919b223345e587f310a60b6c1cd87331a2e0be44778acf03f2036455e89e11c662a646418ed1881619aa738ce7113a93b3e16d839b054e0e3440888150fe6234c68b88ef0e8607e466e8aa89d9b1fac13c4ecb85b6233446387f30f8e2d241c7838d03da09e403181ff02c6034c17e4ec385b60e6c7648bc911b623643f98785101e3a1471a8cd9071e174476187bf18a53b2616d839b0f221e5c3e28ec919b21d0c2e885d318a62d2e71a828316961fba764c2db119a231c3f98b491d860e3a763c0db05f93b160f382049d870b6c74282f901a6058a760c2fd0a6e07ec7544b0b8a462c2a5dec5f917793afe26a85569d7b17e43f8822e9bdb37b44e34e119ad6384275dc7331d730d1416d839b116e1e145d8880f19b21d0c7398d171d0a0be425581fb01a6314c3df87e302c63ade13c83908997185c3a686130376132c1f583ef0f2e0a543e483b302ce070275ac5c919b2234444288c716a623345e587f310a60ee41dd82db0736345c7428e3507160be40fd80d30e6625cc4db8eb388223a4e2f78e9288231e5c2088aee9d6328543728a129ceb1e5c5778e751d623aa45bf4eb181ae0344208cc5308221daa757c28307213ab632386450ed53aae2f58e889d531484291876a9d4f355c18a4e15844a38543a74ea583ea09f26fcc3bb1bf12d163fe88d9063a1d4407d8b449d47147454c4ea18b0a37a274fc11b17f7160c5fd4e9d8486117c7404e95882e14e25efce9503822f7a74dc8670a720fe43ca4e9987f2219a74bc79715de314c73a84190a7937de29180d316fd104629084110a69043618e8d851bee043274ac7c90f961e5c73a8e938992184a661c98d1302330c4d04e918dca296a747c37306b6271a746c0d919e535ae1b98d6a84a7094c3854e8b8b321cda744c51d0ab53a1e28e87c69d0b0b6c1cc80db05f13a0e0d683ec9d03007400c80449cff0be40b5838e9c7b19ac33381f11c7939f65da87e504f20e4405b81628baf070430c44a3925a26ec30b861b094601a443a85d69cf70a9c5df4e799cee0e3a266ca19099a2ac2700c51f0e6622dc45a8b5f10c62d4c29a85af0b5a1d443a6815d093a13447004e77902a2382738c5850e760dcc52b4e6f95561b9455644cd899a2b42719c5850e760dcc53144cd9c6613344fe8e6f1c9e39c273ac5cb0b8e2c02739c3451c6b0b6c71a4e7193fa0d145438733116e22d445f8b53110a2a943a883b907762e8c4318b5f0a3e16dc7348dd70b5a14d429b86170016021424e80db107d39be5438aa5159a17a4737875112ba39a45198a6113be0d6c6b54e6f8b6e147c46d88531892277c736c5850e6d317e0fd81ff18bd39ae5b1853c9cd316dc28f82db06860364624884f10b2208411585af07020be25b2c0d916ca31225f5c4010c8e1dac00887cb1082070430c849b17d5399e29085230ecd399665889da9cc7147c2db8b169cc3046c0a84e5f81b2270a72ec5e501f62c9a72dc52d0edd39664d7896b1605395e35a8a6c9cab15e4729c11b0ad5)))) (q (q (ReplayFast.packedGroup 6 0x28146f289c49e13185c30981c1094a37ba77ac5e50bd6282c2bb8b270e7603ec19a8a0506b62804707c2e11c1d3b361a487329d6b1b147134e718ea20ee41dd87450e82184c749839d094a2c0a713c6ab0d6a28445fb8a068997261c47c8a0f13c6172450685e90a3e132c50b8d4511b6236446f878510c6221445d87450b5e16b4146849f073e0e0c03487c71082100424684c50c2535165068a0f0bd2389a265c51f0bd217244c3894311f239c46a288db11b2237c429878510c622143a285af0b5a0e7c0ae838309961f1a738c51f0bd217241a4873316fe22dc06b87851c020e743a24d458bd21d4450283b9077625745008987128627146eb835911021e146a24e6d895e14526a2c3b5138a17243a28741072a1b141f583e903a2262447d86ab0d621ad45088a15140e0b3c6a24e339312006400e801b1115389626a8df8907f371c50042ff899a0bfc41f4d75891216b241fc9ff107e2a2478e89ff107e2a246dc8cd9119a2f2c3f08aa70e662b3c7668f1913c235d451a8cd719be2a626bacb5514c520fe6dc8cd911a222144638821119a214c5538ab305b638cc28f8337068a0d0c3e38a35159e27846ba85ad0b5e056c0ae84cb8802184c262883e85ff133417f83351c4a27cc4c1893f13e216ec2f48f2519b20ed41dd83b70772233446388d113ca27a442987e116a6221473689ed099627ec6f589c30e7615dc30b89ef0266373a265c9e913e627c42f4893f13060cd41a384ca9cdb17a419a851f1892132a712c2ff099a0cdc1a283431c4a39c454d8a29155e27546f58d7514fa1d442df8e6c9d431e1466c4e719e4a289c55189d31ce235d473fccdd1d6939b64288cd89c4b0bfc1a18345066e13347368a9b14522abc4ea8deb1aea29f42df8cd9118e2d4c7124e6d85fe0cd439c8e6c9ce3289c6f589d29cdb0bfc19a8337068a0d0c2668e6d1dea0ee41dd83b51b8a25cc4db8a5f19b2231c4688b53110a132a736c3b907760ed424d8cdd19b2233446388d110422d4c4428e6d0bd21d34738899b12ae132c5284e718bd2214c1dd82db0a3e1f1c2d685af09a210040ad883f8a6a185c30984a1107d39b64af89a3144e29544e984cb1aeb3a846e44cdd8b9235d224dc3b907760b6c5428aa31b8a25cc4db851f0bd2336446688c711a21f1c4108b53110a16b42d7874d09a210040ad82770f2221043e6848d0382126c30c42ff85b613341cd82ff13e6260c47a893f13e216ec2f48f2519b20eec1db83b9119a231c46889e513d21fcc3f08bcb10422d4c4428d1705f21d3439989fb06b633744f68deb0e76270c2bb861713de04bc6e74cdd8a3e034c3e385ad03d23c7a17fc2db099a0e6c17f8a9b1cda33743f7822b16922d4c469838f0ea2169c66c4cdd9cda39fc7388a7d0736345c47781f9155233744638b530ea23b3666b8dc899bb337445d4e7195360b6c1cd85bf19b2233446387f316a60be43a880d91ce2372273fca9b155e3b344638b530e9e1d4434f86b50dc639fc6e44ecd87360b6c66c87331d6722dc45a880f16a60e3c2d387509cff29ac5f78aaa9cdb0edc5148a5716aa184654d8aaf0d562aa43088e6d0456234c45d86c50d6a2fdc5354e6d87362abc3558aa91536184468b81f90d6a36cc5354db1901e3c52308ca7d0b7e33644668bcb1b610bfe2668ecd1cfe3c9448a895f13463c1c3998aa305fe1fbc1158b5311a63c243a842ff9e4a268c4af89151cfe3acc16d839b1a2e38d40fd82ff13a63c2c3a888d90f0a203c45d8cd9071e0e34255861085ff3c9417f88c716a60c547368a8a85ff3c9417f4ecd876e3c9c766822b11a633642dd8a2716aa2952766ceb31e4e0ee41dd82db07360e2c68b8e3505f207ec76685bb0bd2336446688c711a21f844108b53110a3cbc78680cf0bd22e8c30b8f29025e00fc2af8cd712b53cbe66c88d1110a231c5a9852f1dde3cb65d18e930c2e37663cb81711bb13b361db895f1346289c7768deb1d9a274a793c3b9076e0eec1da82db073622e42dd8cd9119a231c46887f3179620845a988850716345c71a82f903f61ccc4b989b71e4e3cae78680cf1e5317a4749861315de2c043b5849b0a5616b2793ca5f146226dc4b985e913ba3b961ac84ca96e706240ab48b995462dc44d1891516e622e47724eb385b60e6c7598f25122a257c4d18a7b0b9233644638b4916a60e343a7875117920a9c2f88ec89e4b16ec2f48eb599b221443a84eb3876e3ad47598a2316aa2942759c2db0736172466c88cd118e23443f9882116a622141c58d171d0a38d417c81fb01a63acc2f4851f0e9a16b43e384d108023c8c008c48d108201a449a80109e47126c3094eb381a6172466c88d1110a231c5a988cd10a60ee41dd895f13463aca75aceb514f62a14790c5bb1e353c7e268840115e13c7619b8345068628d45678deb13c106760ce80bd02c53c6e5b88cd89e3337945314f17833e3b6278ac0b707223b3e1528278977f269c48c896305b60e6c78988cd118e1fcc5a48b5305f20e3c3a78751179205ac05b8ecf03422efa789c2db073633643a184ab169621cc0b78179071e21d617c87f3102121ce2ea877910e51e7e25582db07361754437887510e61efc0348e3505061fbc1c88163001a003c061869f0f3e1e8a788c01b10e13c066e583471e02270a77cc01b11393bd62f58d231dea) (q (ReplayFast.packedGroup 6 0xeec4ae8b371bf21582715c8bb11a222141dc83bb0b76268c5e2879114d21f3479848bb99b2362445d85cd0b761b2c48a89a31c0537467478373076e3c944e94cef85fe030424d89390eb63cac4ed49398eb60e6c16d83431e1a3bb467788db11b21fcc3f0878505f20e2c66c80cd019e16d42e685bb1a3e257c4d189391dc2149c6e887c699df1d444ae874d0dce33bc4af8eeb0b7632c46638cd899df0ee41dd82db06863c3467787b90fe63bc471a84f31c5616ec79eccd9198e184a715c9a31c5533be4668cef0b763362776c2db06863c341cd896f124a26cc55085bb1e4a33641dd83b91c9f233446388d10fe620845a9888505f22cac71a80cf03f63ca2279c0ab09e505c63c9820102d3225c368406380c60b6c0b881691bae0bf2715c343165607ec71a839b05b60be41dc83bb1e1a3c642798f271cfa1734715881299df0ee41dd82db06863c341cd8883119a2e8c66c87430f2e3bb42e686cb0fee314c5e78ef08937126c4fe4beb82a605540c281dc8937030417f849b150e2984496897705b61d6c5648aa50bd2147c2db8cef11b6236446f8e4f0f8e218c44289df0c0616b42d78cb106e6057c0ae8a7517d611a465a8a9699df16dc2f4875b159226ec4bb8cee9e770dcc6a94f3988763cde28e85569c9f236c3f98853125a26ec4bb82db0686036462b82fb03f208047278ed1157539a608e832c99df0b6c3a8874d07760ee473486e719de2bba79ac11b0b0a0552799c3ff08913cc627d861b1c920702797c58115e9126e5308aa501820bfc24d89df1e57164475bc3730e79385e410887e89371d6c56485e91d6e236c24d86b314e9126e3ff834305b6126c1db831d1c2e03ec0828ac3070a2a5a24dc75b09353ade3ad85e912ba126e24d8eb69e4f0d0c62b8e3516013c860de8b029e3f121c333848309723bee26e85189d8b17a452a439785b60e5c77d4eb795921acc5e28a749ceb16347714611939639d469e449b86b628ca060c0c10c2227ec5578ec506863adc551849b1e493ade30889fb01823b1419b8343155e0e6c6918dc519b2233446388d10fe62d245a98eb69e031b4c3334eb7910a1d441dc83bb136e25cc16d8f2d1d26185c17e8f190f2e07ec0ff87e50f9207040b48eb69d8b26dc4b98929155e27ec1cd82db154637142f48f2519b20eec1dc88cd118e23443f9882116a6221459582f91c6a07ec7958f2c91731dac78c4611818222e44f983450c2122e617f80c10ec21bfc1cd88b9068a0d1c4c1893f1e0227b42e48cd9119a231c46887f316922d4c4428ec51e0f17a44f84f0191720d1c1a2893f13060bfc06087610dfe0e6c78089f10b76336446688c711a21fcc5a48b53110a3b163a883b907760b6c74986130c2e3cb478c879705fa1f443e488470382018c032816909fe0e443548ec491732dac06088b91e4227c277bcf2514f53bd62e48f1a9173030477a85e911721ccc48a89a31e0d3bd63a88f2111713b962e580db18ed393e29e85390b8e317a060c0c11599180e2de86029c972c046298aef0ece1b9c24584d89bdf185c3098197038213e46f740c18182236c5e58dff13f9392627d8cb102ea186a59fc3b7163103060608ab08f5b012c60b867d8276033c087460382b616ba060c0c1159916e616d8bb110c60bf406f800f02be128e24685b28183393c4ae8b3f0a5e0bfc4bb89bb125a27f43b18a330cfa277c1ac84a31caa2a5c2dc80c08947277c4ae8a330ea20ed430140c1868a26ec4bb875107720eec3a6895d0e66133445b88b5117e2ec43c088851cf6128c0e087c90f5a03043cb467d93fa393c59f852f154a1ad433e8a971c92392a76ac1b10195180e71b86028baf13cc2eb4eb5927638e44a345b9868a1d441dc83bb1bfe22dc45f8bcb1762221473d8ed50b72185c7498ce89d3703fc3b5852710ce37461ff85568cfb313c45f8885174622d43c088b710c62ec43a883bb0e9a0b6c29288670aae3744322867d166d39ee3a883b907760b6c1cc8d7d1e5a0be2615c6b3185629cc2ba85689afb0b6c6be4e759caa294a6ebcef707212cfe59f8ab097bf0b6c17c838f071a034c0d08e7a967f393c4fe8bdf150e1d447348eb51546172c2e38b3e97bf2a1c5ef8acc99df20ec28f8dd71106220442987c710c614d42d683f919dd2f7e6ff8bdf117e22145d14b3f81b20d0c3a883b907760b6c62784cd116e22fc5af8bb1110a2cfc17d8ba3040207ec73a8793010a08bc62f8e9a9afb0e646be4ed7838213cc30d4eb58ea20ee41dd8acd0686036409e8c4f1cea22fc4428e9298af0b6c1cc8c56827b02ac05380a50c3a04f43dc88829ceb03641a182db189e133445b88bf16be2ec45e78b3f05f607ec73a803b007204e25efc75107720eec1a284cd1a8a37fc45b88bf1762221459f897717bd390600482789a8b0d143998b1f1d0913361a28ed6899713cc72042ff899a0bfc50d89e3141e132c5048a0d0b763ad46a288db11b2237c3ff88851de93ad62658a0913c6285c77288d90f0a3ad2772ca17141e28342f485bb12ba1d4450083bb07723c7c46688d1179622147668a050ea20ed44c38943141e3b944e24f1f942e3ad675a88ba9e3b0e743a1828307193c661dd83b915dd3bd63c28745072a281477a8f1919ae282c30b81bb1e3a2d5450082e1067a2c6278ec3b5076e0fac1ad8a009e33) (ReplayFast.packedGroup 6 0x6ec79a8dc890eb0cd41a18cef13c116e64ff8e2b159e16e455e892710e916e62dc822b11a636e466c487595961d6c53145b993fe38ac5678ab31d822a242e48cd911a2221446682db073627fc1398e85165607e44df897b126216e47688a6310ea1d6c5654ed190a637be76885348b7327fc2e48cd9119a214c7428e3507360b6c46888850fc21ffc13989bf1262298c3ad8acb0b7237bc7448a989d8327fc7608a629d97331c30e4ec19c562b3c59581f91b6629dc3ad8e8f8d662b2a73fcf0519b139ee44286189c9f10fc2ab4e2b868a36e478d4c5f81822b425dfc7890f1d21d60fd8c5f1cce13e43e4861d033607023d6c51f0a6916e64f089bf12f624c46588def0c2e184c53b81bb09f2160c3bc87cd0382066418e8a3506b2046c0a880cd05f6317c29b44f1963e37fa09ec5750a8d030617f80c1027a13c43ad8a5689e304f417f80c1156227cc4d3891912c61d9455684f10b7229f43d6875117921d3c374887513aa0dcc0018dc890eb0e6c16d834304e61fbc1158b4911a60e3c66c81a10b7e3b223d6ca7d11b21e14727468183da09e22dcc5b90bca1a041a1833713aa28a472a8dc88d0316e4297839b05b62efc6e485770c1e33643c28b450d0228a2307c2db0b6a169c68f838f019a21d22dcc52f0736269c48c82db0ea2236c46c87f30f0a203c66c87431e3a0e3c1c686c50d921b1c0b788730f1e1e4c0348aa90b521ea43f588410f8e07b413c808b0cd207e459583430b7113c617f80c1027a1d945568ab113e60edc514835b09e229f471587ad0c1d0b061dd83b90f2e211c2e885d31c061b2c16086b309fa1c2a727ccd90f6316fc54d47ad876e0eec1cd89a71232258c16d834304e61fdc1158bcf11a633643a185d10ba61b2c3c787791c061ec43e685f903862a3465a87ad14d538ae09e80c11c562ac2725c2db073609cc1db85d10ba6380c1cb80d31bf23a22715c2db073627cc53e89631232269c61f82730c1f27546a9860e9baf1e4c3f5839b05b6375a61fc39b0fde08ac5a988d30e9a33643a186e70ba2174c3658e0295d70ee41dd8f1689e3030417f813d0eca0edc514835b15d62ab221ec3b907760e6c16d83431e4e35fc59582f91e3221cc3c781fb019e13c43b7843d1c952bae4f98bc50c1f1acc535449b97921d3c0fd81a1054e2cd209ec0c105fe126c09e860f13da172466c88cd118e23443f08b53110a27a43ad89f91e0e1d3465886e30dca27ac45dc9f717de27bc79c86848c1f04f424d860f1e4a27c2307c13d01820bfc4f4875b09363c1c4fc89e9076e27941ad860f19b223444428cb1178a27aa307c5bb13e104f624d80c105fe22ec09e8f25073639fc2f885ef1dee172466c88c716a61d3c4af89a30baf0b6c4638b49071a0a9c1c788cd0fe63ba4046879115de1fac3e28ecb0a463aa40b181fb1d8d132e5758cd8827b0e6c16d83bb077204f452889051326253c2e48cd9119a231c46888530fe62d4c44282731d263c647608ec51e5909ce1a18c3e827b1d6c2eb85e9027a337453d89a312be17a455082db0736336446687f31dd2231c5a488530bde0ee41dd8f190f1a2ed430780d301b6058c1c884cb04e63aa43b787c707f214d2265c2db19b20e6c1dd80db0bde0ee43c887cd119a1fcc77488d1110a132a307cee91d8104f61cd82db068604f430789570b92036466c893995d60be209ec99b0b92036409e460f85b60d0c78685e90736183c66c88cd118e1fcc5a48b2b05f238d449c460f85b60d0c786874b0bde17342e4860f121a38ac54145d7876e393c7478e7b1dae23444428f291dae234444288c716a623343f983b90776175c1cb8cdd1e59175e76b88d1110a3b844638b530e9a0b6c1cd88cd0fe63ba45a48eeb0bae3bcc06d8f3184aa0bf2779c2db07361fcc77483b907763bcc67486168baf1d3416d8ee907720eec54186e71e321e443f287cd0bae018c38286189dd7173c7754e7b9dae23444428ee1118e2d4c46687f31c6a39ec794c957127625bc2e48cb11aa6254a770c99b0b923b8278bce7d1e3139ee1cd82db0fe60be47748e7b0e9a0ee41dd8f2d1dd717342e48e030dce2a0a76bc3b907760e6c66c8d890e8617342e4890d1336255c54186cb1c061de437387cd0e9a237c4428ed69c9f0ee41dd839b05b60d0c7868e4f119a231c46887f3169220845a988851dd22cac17c8e350e9a07ec06c80cf1336255c54186e71e32380c73e85c31e51393e16d83431e1a0ee41cd8cd90e8617342e485bb121a266c4ab8a830d96380c3c986e70fd61d3446d88d90fe6203c6ebcb2b1e2e375a45dc49b018222ec7278eeb12ca272c785c5911ddb0d8439e4e4f9c9e3bae7928a549c9f0b6c1a18f0d07360eec1dc89051326253c52a85bb1c9e33626e8c5270aad22ee060849b117637242bb8eeb1ba21cf2775c5e91346257c48a82db06863c3478583b70d02289a774c02b005a0bf275ace55133d38ae78c8e031e4e0b0436587f5114a1c2a49cc1fb1dd122ee24d80c105fe24e46e888bb11b21e1466c85bb13a633be2c8873c91770bfc060849b12721d444ae83b5117600fc01d895f1d6a16ec4ad8cd90a4a23343f08560917733bc3a686e70ea20ee41dd80c109360bfc49c8dd1073622ec46688c711a21fcc5a488851c563b8478c87e50c2e018c6744ee18156029c30c4b378ea2))) (q (q (ReplayFast.packedGroup 6 0x2d41cd82db087a0d141a18337125225cc4db89dd03ae2cdc3a888db11b21e144078cd90e863c241c6838f0d9205bc5808c530f5e2a8c085c7e10a4a05740af87c7021607b42b083ff0ecd2cde21e8345136e25cc4948b370fde08ac5a988d30e9a336478486e71ec22a8a59bc3bb087a0d141a189dd136e25cc4dc8929066e0cd41cd82db1e2a2a1459b88db11b21f843c28cd91e12174c2e887790f663cc428e80d31c552cde28e82db0e9a1b943738397019a034c0ab8df900aa119c32688cd0fc21f1c2b083ff166d193666c8f091ec90e5e78c839b05b60e5c17e81fb04023d9466c88cd10a61f1c29d83f90c993d962e985d11c053c5621e8345068627744db897312520cd41cd82db0a5e2a8c7b288d90f0a203c66c8f090b86171462987790fc61eac12a82fd01be003478a4f658a4a1d3437286e71eca03340a880fb0ab621743c28cd91e123d827b2cf1907360b6c1cb82fd03f608047b08cd9119a231c3e388210c9a10042d64f618b861714701443d87360b6c409838b05f238d421e8e4b0ea2236c46c87e10f0a203c3588cd9071e26dc54285d30ba214c42df8c530ab61efc0ce4e4b9ec2392c2928f5f1eca23643c286b119b216fc5424f658e9a1b9c59581fb1c6a0b6c1cd82f907163c643588a851d0a034c2df8e030ed633642448f63918e20842d64e4b877238d416d838b1c9623643c2880f0d6233644db8a850ba63d662e88dd69c973d847af874d0dce0ee41dd8b2b03f638d416d839b05f20e2c78c8f5910ba1ac45428e851c9639f466c8f5b902a234a7acc2db07360be43c2880f19b235f473e481387361fbc1158b5311a61d443a68cd90e863c2435886e70d9224a44b989b71c061714551443d87360b6c30682f9019a10f43a888d90f0a3d6221ec2db07360be40668b2b03f638d41c5852f1026236446e87850d6233644b989b7129a2a8c2da8d7d0b86153c629877908621f8c3d58a731b6210f406f481387722cac0fd8e3505b60e6c17c852f124e1d3437286e71eb6094429288131ebe3c647b0c6b112e53d7e35889b690271e9c3f282791eba0e4440888130f8e211432684010b653d760af815b01bd3d6e3a686e707720eec59581fb1c6a0b6c1cd82f9071635fc06782510a4a3d6c46388210d6225cc4db878d1c061dbc2e18d749eb70b6c1cd82f9019a3d6666c84f18b6a1522128c6b1154502d656380b515263d6454184f1068a0e6c16d8b2b05f209cc06689db03ae398451783b712ba236c3ff82511b8d39861ac8e609c4b1ad453840b5868a26cc4b7839b05b63d64541851d1bfe22dc45a8bb10f022d4c17c82731d1202d42ab875112ba38943a64f598d562adc7ac822b11a633642da86b51dc629c27acc34507361aac55b82db05f2033435a88e514e13b462208ed09eaf2d9c3e74f5183ae18ea6e9c51d13d916e62dc82ff1ba63d445304f5594a63d4e2f98a549ea32bd41618a969e9f1d742804f4d880610da7a5cf4b15dd3a5606c8e948ef71dec2fe4f4b9d5a1e8a6e9cdd314c13b7e025851d01b20d0c16d88530f721fcc3e3853902720bec62b8e35082a0fe407f8ede9c5f18ec32084df0a2d374e2dc82ff0eba38bc46d87e10e6e165c2c4857d13be2a1c54b851d1912374a2dcc5b913f93d2630085ff1d013d1e20580cd0a713d161dc86e90e9d3d0e4e78f4183ae0d641f54f3986860cdc4ee8f3f14611df679c80af01661df43204f3f83ae15fc65240c58a3e0b6c069815f01893ce605780b30c7d3cd601f803b0ab92136034884c9d8f0b6c1cc8ec69dd70d1452f449b871e126c1c64af58be62a92382c57b15e916e656686b115910bfe17f85b91ac21c143ad8a048e0b16e450d8a0f1dd61c12796cf091e42314c794c5cd0d921d02790c5cf1e2f0e7c3a24ec189f632c427a861b0b9e3c82382c5b91436278c5078ec11ac20bfc3b28a150d661c1220fc41f104e1e3a786c8831a0a13d46294f09873a3c1e36587428e0b1c145034f058fc2214c744812f18ed20fe2058c828e0b3c143a888db0ffe1a6c5098705066a0dcc1ad883f138a280411082e1063a1a2c0828457141520fe19a835b107d3c161db8a0106b61c165e28d53196a28244e28a0b0b921c143a68ef791b6237c6fdc8530fc2221463b8dfb1d111c1638287011de7184c713ccc70e81358676085b91436283c17f87630ec23bac6b08a1713c61d4446d88d911be2f2c3c288850d6a281c50b898711f2283c4f1869f14263bcc38686f90dee389c7198a090326172439987450e820d241ce839f1e113bce4f18a170d3e284c3998dcb069227143438685048a11546998e329ac3283c6b08eeb8bd22832770c28b0e853b5e1ce87429ac3285c4f186b51ac2281a768c3b90776227a450c8a10ddd35861da8a17141e278c76886e30e1a1c4c3a68e2711b6236446f8a0917961e1444285c90e661d1430b8335072a3582768c3b71402278c50b869f14261aac50883b5130e250c47c88fb141e1a1c3428243048a114422a89171c66047419683350e6622dc45a88bf17961e145a988851a0a39c42e48a09086238fa760c5b9143138ae085855a98bf08946e34875880a12c421b45b985fe030462f89ff1c562b3c2dc8a630eb62b2c19b834313c20cd46a9895114ee3b0443a8a889d832acc27d8a3513c238ac56785c919b23cf446888850c3a) (ReplayFast.packedGroup 6 0x122e1cb896f124a26cc24587530b2e16244ed8a830686126a3a9c9b3124a25bc40a875309370e6c16d849b07360b6c66c87430ba2174c5a587931602225c36888ef0fde2d245a9838d071e1d3c5e481a1054e2bba40aca83102a0d0c19b8a5d13b628bc42fc75d1bd520564d9896f07360b6c30688150937233446387f316922d4c5958e350935205654189b3124a0e6c66c8f130be6183c549448b936624944b7839707360b6c30683bb077220542cb85890afa164c4ed8a83152629c413980d90bf23b7c3fb8797119a2f3c3e48cd9182e174c0e1439787360b6c24585970b1215f42c988dd095a0e5c3a888db11b21fcc3f08785101e3ba466c87431e120e341c786c902de1de43e2885f0686273c4e885bf1bf1217e16d839b1dd205bc3c987eb0f1e2cac17c81fb016e09e404380831db21dbc2df85a914f2393c532439785b60e6c2568397068624ec47889cf13a2217c4e64397876e0b6c1cd84ad0e6218342258aeb119a231c3f98b531b6209cc49d839713a136c65288a23166b1d745aa44ad814e25fc4cd84ad132d2bae57588e0889700ac014844b07163b9c4784aeb99b216fc1cd87431e122bac36483bb0ef22cd43e6803b007224ec4ad81c31d1204ec3de886491c31acc53248dd87360b6c4ed8a83152629c413980d90a3a1fbc3fb878116ce155c235853889170e6c470848b0ea2236c46c87850e861b14363861511b935d602f899291bb1fcc59581f90cd21cdc3ae8a588917122c4704709929e1d74777448b8c2a0ee41db83bb07360b6c59b8d4509b2122c46688c70fe62d244108b5316560be471a874d03f61b9c57787e504f20e440b580b7160239f43b585c31c6235d226cc993081a262a245c39b0e861b2466c8f09076e351459b83b905b62bac701878f0f261b9c3f5874d11b6236446e87f3101e2cac17c8dd703f636c43b7852b09161f1c1ff870909b1351647e8b7d881a241259bc94f081a251a59ac39b19b21d0c7848aeb0d920ee47b28c3f0dce375c73b874c95d735f43f78b53129b1c043a648e187360b6c49289b3102a1d4446d88d90f0a203c66c87431e3a0e3c4708753866e1d4a470c16f09561e4c44b87f311de1b4240ac3b70ea728bc52e840d8eba2f52128c29505a902d62dc839b05fe02d44a686b1125225cc4db82510ea62054206834313ba16542bf858b14e62a5454285fb0bf21e7613a88c70bae2df213ac51d07360b6c66c87431e12174c2e886c70ef21e3c58087c515de3d1446d88d90fc21f1c407838d071e09d40b1819d001e1574221879c902b1ac43a989b712e624a41cd82db0be6169c54a88cd0afe15cc3f989dd04e62a12206c6b10ea626dc4b98929102a231c409840c902b1ac43a989b712e624a41cd82db0c1a336478985d30ba2204c3f78273185627742fd857f15291d4e40a8753068627742ca8b36902b17cc54a857b166d1d4e4db897307360b6c3a988cd118e1fcc5a48b2b05f238d40fd8d45150a09cc74289dd0afe2a542fc8aea8ea70eec4db897312520e6c16d860d19b21d0c78486c9081a19342e985f90ef22a543e6857b0afe070c53989dd095b03641398753182d10366a28a8484a3253435885e504a20d0c19b89dd095a28c2128c40d129a1ac44db897312520e6c16d82510bea17dc2d388cd118e1fcc5a48b53165638d41c68f4503f62cd22d3c5f70bea0e6c16d8cd91e12169c2e185c5071e2c0440a8aef11c23d12615c39b05b63b0c76c8e791e89204e1cd82db16922d4c1c78f4517920684764440d929a1ac42f283b7146210341a189dd095b394c54a85f304a309444a642559c0609547634489976a0b6c03284a10a76034c73e816303da0e4212cc2590e1510364a686b1136e25cc494840d0456234c66c8f09154617d47b0440d8d62297c1db8a310bca0e6c16d82f9019a2a8c2f98a9518562a14139840c821722dc3c28cd907361d0c2558bb1068a35f440786ab07760ee470185f51d721e7a05ac5b907360b6c17f84ad016a2534358892912e626dc409875111b623643f987e10f0a203c66c87431e120e341c786c50d9205bc5808c530f5e1efc2448343066e27742bf858b152a2a140858df9833a3a22409c6b1136e25cc4948813068627742ca857f0b1629cc54a8a8510bf14741cb88db11b21f843c28557088219321cbcc3f0a3a0edc3a686e50dce0e5c32680d3119a37e442f48138d62204c6a2839b05b62a147258273152a15fc4ee4d458b0e2cde3598a72929b0e6c563892513660d143558dff099a22dc3c28bb119b21d0c6be84f7895605a63c98168895b29743588a5e881b27740eb8e6082bb0ee41dd8345099a37fc6a28eb90b7e380205ac5b907360b6c17f80b502ba10343a888db11b21fcc3c28cd90e861b143638489068a0d0c19b89b9152a2ae44ee8a311e72075c02a8e61019a2a8c17e85bf03f21f5c542448996561ac40fc8669129910361da83b7081a0cd41a28343152a28c471b89dc881b0ee41cd82db10260e2c17c8e35019a103446c8785101e1ac466c8743136e16d46be86c91bae16fc2a48a84881b204c3a68f5f081910f62da8cd8881b1b9c37286e305b60e6c17c80cd165607ec1c583b70d6225cc54a8a3115823c645f7895114e63cfc4ee80d9019e3c9c542876b0d9213dc20687430a922a8c46885b5091212b20aec2ff0b72)) (q (ReplayFast.packedGroup 6 0x16244e189fb189e078c45b815b0ea107b649f898307360b6c0f6825913f6095c3a88f4517920a1446688c70fe62d241c6838f034202343f58f030c2a2caa12cc1ed127e260c1cd82db04b20a1446688c70fe62d245a9838d071e3d145e481a115de2ed43e887e5072e3c0c6e68dcb068e0bf476389c3019a034c0eb8e6102c617cc4f744899022236c1c78f4517920684577441181b2313c58f82f884b307b43a8825791b21e1412b41ed927e23d44c1839b05b6183412c89fb03da056c46c8f4517920a1446688c70fe62d241c6838f034202343f58f0316560cd439d875d13d107b64f6893f11ea260c1cd82db0ea2236c46c87f30fc21e144078cd90e863c241c6838f0b6a05bc36486c710e61de43c9878f0b52057c3d587d50f8e07b4102876f16560bf41ff80cd1eba347c098855f13dd09664f6893f11ea260c1cd82db0c1a078c3a88f451792179414288cd118e1fcc5a4838d071e06843c687d3072e372c1a389c31caa09621cbc6a305ee079c13f8204850b24fc47a89830b4e27c20f1c39b05b6236c46c87f30f0a203c66c87431e120e341c786c90d8e05bc3bc879310e61eac3ea85a90f8e07b410282f705fa0d1c7ae406793f224fc47a898307360b6c1db89e513d2019c20685970b1215f42c989c313da27bc4f580d90a3a078c3a585f90c9a233446788530fe62294625853905fa3d94365828508de1c2a0f1c51d01b20ee41dd839b05b630fc17e80b5011a193446688530fc21f1c29c855703d2105c1fc84430f2902d637384410f35019e4fc89fb03c6019c1cb80b513da24fc47a898307360b6c39988b70f0a2ec432682f90bf203644f7857f138502d62c380b480cf17941db89e513f2019c1a389c31ca609664f785f313e1019e0338b7104ad019e1cd82db13da019c49f88f513060e6c3068cd90e863c24364849b0b8a27c20f1c9fb13f2078c12c8397868e0b064e18595016909661cd8733116e22d43c28b53129a1d0a0f1c9fb13f2078c12b88cd118e1f845a980b50e9a1b8c37288ba84af33642df89f084ab07a410241e393f627e44f680b503c6094e35189f483c723dc4c281e317ee176c2ec86db00f1078e77180b58d5e27aa045c51d0ab632343994067919a1fcc17b86a303f21abc4fa8db313d5018e2dc82db05fe183405a8731072e122c031808b0b2e16242be859300ce23c41a1844a80cf0b6c1cd84ad03c60d0c49d89cf13a2273403385fb0be61e720f1c2db073612b4470806703c6233446387f316922d4c139838f0e9e24ec4e881a10be6175a0f1c39b05b6336412b85bf0ba2174c3f78273127627442fd8c2a81171854045415b87360b6c3c2880f19b21d0c78485a7071e1b240b78872811735d40ad81e307360b6c045825302b6078c12b87ef04a9095e66c85d31e1217443c987eb073616fc16d8b4916a6204c1c68f451c8109560ad8cd90ba63c2449381e30ba21de443c839b0e861b142df808b05b618341398b2b05f207e429882551db230ac2fe838f007e00ec40887e10ab909560d085fb034a0e3c40887ff063a1d4c3348a5881170224042808b0bea3b0a0adc1e31aea056a0f1c73105b62df4640415b87360b6c306815b03c6094e46688c70fe61ffc5a48b53165638d41c6838f1e8a07ec0d082790fd6023401d831d166d078e1cd8cd91e2617cc2d389570c1e256a0adc5f517922144789406389160e5c30680630b2e16242c9815b06861acc4e6415b85b60e6c256873108962384033815b0fee08ac5e788d30c9a00ec01c893b02fb036409c415b87720eec1cd82db04e63a1459582f91c6a24ec0fd80d31eca19343db841080cf17e43598c2480c70e5c24581e305b60e6c2a988cd0fe63ba44638b531692233c45288d104a60d0c1dc83b70c1a2cdc26c889700ce1b24365825704aa17d478c8e030fca036c031815b02f9095630682530aa6233446788a5118e2d245a983b7166e136403386cb0d920b6c1cd87f31dd20d0c12c85f904a909661db875314a9095e2f285b50b7e095c52a406785b60e6c3f98ee910a61d2c1dc83bb04b213241608797108e019c28f8489094214d2033c3bb077209dc43e82db07361fcc774874b05823c6442985fd0a3a1f1c03383b907761e5c42384898d6613f2033c0670911094e3a583b9076e0e6c16d8d45166e13642a988cd119e231c3f988a516922d4c7428b2b05f238d40fd80d30c2219f412986c91c0617d46eb467d90a60ee41dd84c9082118463f98e351d0a16fc7ac4553876e33642df855283c70edc245839703c60d0c308899312fe266c42f898a8c230edc1a187090e96179440a867d118e2d4c30885f30aa519f61db8d450736183466c87431e121b2424d85c50aa5095e3ae8f5083c70e5c3a583b9076e0eec24585e507360b6c3068927166e136440a81e3119a231c3f98b5316560be42a985f50be61e5c3c887c90f6618446bf81c304ae19f2308c6110ea7225c3ae8e108cfb1ee433e455394aa103451341e3876e205426c8b371a8a0ee42f2839b05b6183466c87431e1216d4364849b02ce17146be817902ea05bc3f787f716922f3c1c887530bf23c643f2827903c607b43d185530a92151c09b889701ca237452c842b115923763ae8de4912f272c3ae8dec902b29442068a228ea72a2c68f8b27018e03d472a8f4f12c9126e43985f51c05) (ReplayFast.packedGroup 6 0xbd61cd8743068619ba0ffc39b07720eec16d8dff116e1e145d88cd91dd21e540ff879b0b7e165435a89971d7107fe17a81ff0b160e620ffc1ff05eb16542c389ce80ab019c17f815b075a1d7c1db83b50efa0bd42a986ab00aa28c22a9c2f500ce0bfc0ad83ad0ebe1df41db83b5145601562a98055050d154e17a810f02b60eb43a9855285eb019c17f815b075a1d7c3be83b7076a0bd42d38a3100aa27722d3c2f500ce0bfc087815b075a1d7c1db83b50b4e254435a8a210e1227322d3c3450b4e0eb23cfc1d702ad1c261ac81d707de055c14a864d83160eca2fec295031e0eca17ac10f07360b6c1a1864d00ce0bfc087815b075a1d7c3be834307360b6c2fe8a8505ea23343f98b2b05f207e406687088f3b17d41174709925615242ed8b2489b32d4c29285f309b21d346af855685eb0bd454245fd8f2a043a17ac39b19b21d0c2da86c50a92062c1d982990cd1056e087806705fe056c17a87530bf9126e46985130e861b1424d45fd876e0ed438483b9076e0eec1da8dff0f3616542fe479b916e1e1466c85bf05b60e6c5d88ee912fe3ae21fccb5314be1d7c4db89730c9e119c289857b152a1c7428e86e30a721e8c3a683f9083a17e44128f1885eb056c08783b7076a019c17f879b0ea60bd4355870885eb29643af82f48f37056c1db83b500ce0bfc3cd879d0e13297c3af87088f3b0edc1da806705fe1e742fec6b5149e1d7c2fe479d868a043c1dc83bb0f3a1e7c2df8f1a8f3f24144c983451d751e761a2810f0b4f2dc417f80670ebe1df4289839b19b21d0c2da86c50c82075c02885a68f37056c087875387360b6c1a1864d882209cc11588d3095b33640f1c5bf1545056e087806705fe056c0f181ec850f277435589d683db1d4c2c3867c83c7078c52f8a510b161e544e541e3876e0ed43af81e303da1c242c5858703ff1ad44e641e38c9e0e6c1dd82db0c1a0d0c0ff8a851336255c4868dff099a042c45b88b5095a1e145d8880f0f022d4c2bd8cd90e86315c595874d14f21e7c0fd81e283ff0d0c3af839b0b0e1e54539804b0f361fd41158b8d11a61d0c32681ff050e1a8412d8ac104422d42326c22b11a633641cd87430d8a26dc494864f076e0ed437f86a1158219a432680d509ed1e6e1a184fc8f2b0d0c1cd8dff116e1e145d887430cdf2cac3628e4482b7043c03382ff02b63bac483899514be29443558a590cde1ad4527466f88623b8c2da85db19b22e7c466866f0fe607e4595415b80ce0bfc3af83b7076a056c2a982f50d561c222a9c2ff00ce043c3a985530cfb19f453986ad157119f63558e568aa7154c33e85b5119a33623a9ca850d5629fa33ec3430fe62f2c47787331571154e289875f073618dc2f285530fde08ac5a988d30e9a1d0c37186c50e39154e1a1867c82b7019c17f875f076e0ed42a981ed02b617f435a870994623d044ee467d85b60e6c77e82f88bfb28847a089cc83db3d0c511415b8a261d7c3be81ed006201440ad81d70e4e190416785db0bb201e22a9c3430aa608ac46085fd0e662a122fec2ff00ce1d7c3be812d00a2043c2a9822b11a633642da839b0e861b142d388c1068617f42a480cd073608ac46987430d8a0edc1da8669045623046ff864d0d422b02326c04b045623043fb8bcf068637fc60b8139146206ec07d83ed0792184616782168c1f142c60045fd8e6629ca2ebc56d09ce1db22d3c75f0efa144c24286410e4e1c7433484e9039e0b24167801b042d154e0338343021e13f62448b2a89b317cc2ab803f088610fc22089af1171056e3af877d173e176c0ad44ad950a0e6635a8a64821f0edc03382ff021e1d646ee42758b122f52087c3b700ce0b6c17f810f04ea0e544bb89bb125a28cc5308acd068a37fc45b88b517621e0417b82f903f603341cc8a870822034c4ef85950afe075c1ac895114ea2a5c0a6851d01f63a242ae85f9087e22e224dc2730fde126c28e86ad152a15ec539449b8f4630e438e448b8866199a13ac3b7076a0b6c5668275068a37fc45b8bb107322a1c06c86ab05f62aec244c6d31c890e662c38e4684b317cc547410f80ce0bfc12c8acd076e0ed416d8345021e0e5420889bd146629844ef875f00ab075c1ac83ef052a0ecc0c7818b0c82055c2898054872f1444320410f868a0edc1da82db021e104413a42f594b228ac7a089d6821f0d141db83bb076a0b6c30683990d5625dc4968abb04ea03646ff88b7117e2d7c5d88bcf05f607ec08785b505e9043e06c8df718962dfc754810e85eb0ed41db827501b20b6c17d81f914c226f4497866902b71d7c5cf81d502b50b0628f85ae84b309645664285818e03d212cca87076e0ed403382ff050a28cc530875f04b2277c0eb835907de0a541d985db01de190431d8e3702a2142c08b860a850b0edc1da825904eb28cc53089df0ebe3d0212cc12d0d5626f455d805103da391a12bc2cf0e4507b628982f483c714942ad85571d36135478c415b87da1c6c320410f8f5e1f2c08781c3026d019e16d82ff0b720e6c031898311ea24fc4fc806703da056c12c81e313f6095c2cb857d0b261d447a28bc9138627bc4f585fb0be6036404682750fd6233446387f316920bf4781838c84b30e6c16d88b7116a2f2c3c28b5319b23c243a885d10ba62c0424441e3989e0b020adc93f11ea260c30689ed0b16))))) (q (q (q (ReplayFast.packedGroup 6 0xd61518037123e00cc39988b7176223bc5864031806e247c0138031002e0054009803504da229c11e88149bdb207c491c5251bd9242e483890b12562cec0098015002e241c4548607111600dc48f892310e200cc0128df7924e21b2491c017002a004c491490b921600dc354891e9bdb17cc2ad4d298a161c72499c1bb1ac520d607d8834920717cc3a848f78a4a179c2ad4033802e005400980331266221a019c335002e00540098033115e240c44e860711160d1447b8027006200d46fc4933802e00540098033115e240c44e80370d22247a481c335002e005400986071116240c71349239bee229c4438025006e1a3c48f49038b2234a2019c903119a231c3f08b53124624ac7158933120e00cc6f649339c2224ca715c0150026005c19a89231256181c4458e27806e247c444834311ee22b46fb88a7102937b66f6891a9c230cd4013832d01f6046c4898eab123600cc4834e018b92320a481c0150026005c19a86071116240c4548cd90b7e207a6fbc027006200d40ba4923866a00dc48f8027006200d434889231bee23dc6fcc23d04d937de01b86ab123d37b600b801500260ed44998ddd8ea217a440f4dd78a3a15720ccc19903361d426d9c2b305ad36c615d82489b03073c31c4d7586a20c2a57fc2e50a46219a207c40f15fd35160828e88993f16fc3a24c878a3e16fc29b4027804e241a640c5c919b131ee2bc854a987f1f4c10247d98fb208b261cc5f90882155a615c1a902552f7e209876e96231d445e4877a95fb179c644446d81b2147426c82f90fde1fdc3c08bcf08d9215e06c8857189523fe28f8c4b0be6321a3fdc1390ff60c7a019c597006501c61b98599006601c447dc75b0e7d23ce49c874291db1bc41238686806f00dc01a866a834b0efc18e81a50ea1239e1d08f0682030efc080831c902f1ccc646855c874f0e9c3bc88168f3f115424042a3802e005400988a8804f004c00a8017004e22a2019c3730f3d009e48188ff0546009c47d803315fa24aa019c8ff004e23ec4998b11076e0b8447688e70e6622dc45a8785101e2d4c57c874f12ba2f2418e831b1b0a069404687eb006512b62e8874080670b841db8f1d0066005c00a8013006a0c2c1868363072a21c41c6822304f1009e3068933002e005400988f3095a22741cd83b705c223b4473802711921ccc45b88b50f0a2ec44078b5319b23c743a7895d17923acc6be84ab17be21ca256c8f3073624cc1db82e1002e0054009805f0afa16242cb8913121e222408280d909591e7e01980310f3d23ce0198031066a0ce419d88f31256165c3cf42a39266240c47f83b7002e0054009891b0546222c792881e854724cc48188ff076e0b8447688e70066005c00a8027002600d457e830b061a227419a83950e6622dc45a8785101e2d4c57c87451e423c741c68d8317920c6c2e68c5305461e5a60bc33b1de93006082879919112cde28f8b36974f17b47694b8d8212156a5becaf9063d2d2e3bc881707492cde06c828695fb00cc01a8afc963f1e8c45a4b11866a0cec586c60711f52bf61b3830a95d70eec6c04411868e10424a6c17b02ee31da497c6e70bde1d3205ac5f9016923862f38cb091a70e6c46448cf84720f0c19848bb877a36143a746558f0a19543a045338a660bea45cc6f117dd19565af88670caa14d2330c2fb0cc214f2453c031006a22961688270912f15f443ec75d17b121e6342868b0df2091a437c6450c8e1d9a434c26d04e20ac416b4815902a009242fc6850d161bf412348158d1e221a409c51d01b231ec644481182ae054c0d481dc8feb147464f4071806e00c403884831df6121a3e8ce2719611f2e20c841315fd1ece3d188c68f5f1474588479b8376185a3cac5730a911d4e36d86d900f11c561b6870981e20c2233ec39506191756401872e8b4f147c70c45538da61c7226cc51d01b2215c29c44cd88061192256c31d161a1ff224dc37114c50bde39582f6887f084c36d86d9060e0c2c0c5807887f326a400d8019114d0eb60fe8afc87330e84367874285eb191c16e886685530d5419541ff807e2c040ff4287873616fc17c8b630a6d07fe26981a715dd07b618e82a9063d0676293843f0ab905d611e835f04d9057606782df05f1056e3ad8b54821f15242a5818f174d042e027848280ab043c03382ff02b60eb43af805502ea042c55c815d050e16543568a7282bb042c55c839b05b60d0c0f688ef0456126c33e410b8c1a1aac6ff84cd123a259c4d5810b02ba07b20bac3ad0ebe0edc1da81ff146205d44ee85950afe162c0eb835912a22a141f782950766063c0c5814d01f6067446384ac83f7006c00e8042833b2a1454a851d14e61d7c3c0855b0aba179421d84431b522b0438a868482eb26dc494839b07760b6c306834302ea036413987ef0fee08ac5a48b67179e234c66c87430b7e17442e986c507f229cc0258c170272070c3e487cb0f7e2c040ce8eae82eb0d0c494839b05b6183454285870ae629cc54a8175119a231c3f987e116560be40fd80cf09b22a8a0bac04b068626dc4b9892907360ee41dd86ff05b633643a184ab05ea1fbc3fb8b490f022d4c5e78175182e04ec06a80cf0732149426c85f30f46155c3258ed10e990e6625585d510e621bc14187bf033a0e420bac17503861f243e5879710d217e42208d790ba9) (q (ReplayFast.packedGroup 6 0x155c21d87690b2626646218bff13611da628e89810aa214bc05980ad1372168439981310ed214e2236c46d13122c3c4ca446d930233d428e89bd08da26e478d88b50f023cc45de8b53116e1e145af8789126e02cc05780a311d6312c47385b50ba61744580863d15de1794374874c961f260467a851d08da26e478d88b50f1202cc0578b0f0bca18bc31e4b0f8f022d4c05880af0ea232241da898d069e0fba236c6ff19ea1e243be851d130202cc057862f0b2618f44cc85e511aa26c44ca8b910a3a02c40578091011e024c7198b0f131a041464482d9067221942368803072a340458c4b0f812602440478e3318fe019c4c8478999ee26043c48341132a3bec4c647898e6226f458785d30b6a33d428e89810aa214bc05980af0e6622d445f8b530f022f3c79c898d1912179431c85a108ce04140cd860d126e028c4ca875f136a27047988f410f1a1e443c487cd038604ec358804c9e831ba41de874e9e73265477dc75f1df626d2798c1030bf6156a793c3571a813bee05880ad0d2e1ac46654ebf89ae3afa5dec78116a62ef275dc20d06192c3e5878cf89cfb1bb43a74b0f93823aec77d899919ea14744c080b3015a3c6c4dc862f0b2639f42438485081610ec5874f1b8e66313434b89b09df71abc67b4ebb99ea14744de88b716be1e1429a874108161b143638667135933d64d08efb137233d475d4f1591b62364429878516f614d2783c7b7190d3bee4c08efb135a3c1c3488c4d13613c1e4de89370146024404788eb01263c1c2f289c1134a16fc28f873316fe22dc45a8b5f16a614d43a684131ba93c1e31789a1016602bc31c857b0d52266277dcf071dde3bec78a808f0122024c4d24f15937a147c2df8733116e2d7c789ce9d0a693c1e77d862f134226f405980b1015e02440478093072a3c1c3be863d0af617944e08999134a327c4638b530d5e1d3464289b49e0f0e544d089bd0a5e024404780931e261ccc45b8785193e269277dc9810d8a3bec1ca8f069e27260419a834706920d044c48985132a263410983d3127a246a783c9bd016202b44648335068e0d244c489851dfb084c1384efb8d8a26f4048808f01263bbc4d285bf15db2bb43994eef93020cd41a3834913122d1c4c24ee98122023c04987410b7e2692773c77113093b7e08d814c9db30c2c063891a9da706f430b4ed181c60532764cc6d1381213642684fe9093212427f4ec7826a185a761c5bf0e813aee2be877c9d731ff458c4df38a4a37cc4814eaf88762ffa64bcc9716f13aa65a98bba9d3b102c3334e9b84421a2a742c15702aa031c0954b7b88162dec3a04e7996c2266473c89b10d521abc4d68e8197ae26d2620c52513492d8673c8b610c5e39f44d689b10aa202cc056806f090a121c21d84030872310439988b7116a2ec45a987810aae157c39680fb0ea20ed474089811b7a2634199823d0d562612740c0af015a02440478093029e055406680f11c660bec1008cc1130939f605980af0bca17ac31c89a8988302c405780ad0122023c0498335189a26040aa8157018e04ac07880a1048638cc137834513092d8673c89b1016602bc0568c41090a121c4ce843b0816147473e885d10862d7c45f85390e66033419a8c4d16c139f628e8e79136202cc05780ad0aae15742f285eb01f626a431c85b50a6a2d7c45b8733066a055462689809cf3154433880b3015a024c34e8e61133139de07885489cc3121426684869cb70d3c1844e4f85a21c7a725c35f0e71155639685549b630cbc6d8832c985306346148e47804203da71ac30b060e062c71a4e4186160c1c334866b031612f471ac29d00f138c62f5874d0aae13542244e2b8e821d14364839f18a5389e1b5836d00a138462bb85469bf312fc0c780789bef14ac72d4dd590c616b4160875109a2067c05b816b055a1e443c68aef0f8a1dbc756816105ce219a2d9c5b30b5a067c0b78dd4903708ec34343c187360e841e0881b18a513be27a86130c2e13bc0b98b029ba3263400d8019003a22aa6c5c5130ebe190269ac6870d0a1144121804698bf0edc57b831b0dc62dda444c9810036007400c888889f313e42e38606973f2a4462f8a3c87e70fcc6e8401380263d220fdc01303f51d4e0098752887f004c21f410f8026043a592c0131d392c360098e80812f004c04b409580260252021c013008502660098098808b004c0224971802625c2023c013008d245e00989169257004c5cf491f8026362a48dc0131a69244e0098b2480f3004c03c490f897a10da485c5f30e99241e2588496914f1ac43518871042621ea445c29104f9205600986e30dca245c443470f86120c341b582188c0f17ac30943ad8832104c1d644d38de21a220cdc55d09a6156a09bc1030ab6066c09b44cb83fa0b7417d427586ae0cc201bc105026d00c62c988fa804f1d7413a401789962caa00ac70f0c79004e00b8015002622b400b8015002600c4013835b113a00dc48f83570d5621c2151c5930e6d01c622180358a4a179c2ab40338bee1d42018c90700620a8c01b891f0066005c00a801310e200d401286071bee222a01ac017002a004c438890b120e005c00a8013102a01c444e803510d9205600b80150026222443682a31216241c0198017002a004c01a892b0c0e23ec445858d0b26160416d839b121e246c48985c910ad) (ReplayFast.packedGroup 6 0x234e7408cc1118a26b44c48e811ef60824050814301ca26c405780ad11a6055a7bdce8119823a0405880ad04e13d0e0788369061533b646289ad1e86050c6764f43918a26b474082131ef6150c1858f4306193dee46289ad15be3a024c4c8c5135a10ac7408adf118a26b4215862f0a9a151c0108143136201ac07a88d38b1e1a744cc414393823a0446289ad016202b44c888d3137231fc4c6814312ba23643c28c51131231661098c5898a30e6c3a148d39d0223144d680b1015a0244047809311a60cd4138826f042608f46288e3291a73a0446289ad1192234c1ca8989132a3de61098f7786c60c1a7bacd1f018e2c9a7b9c5911ee30dd439e4e81918a26b44c28f7113623dcc4dc86b11d013dce4c28f71136223144d68d1113321acc74041438c5e11b44d485e50bd6268468f85770e7a050c5934f71918a26b434f86a1137234444cc4f6f916e1e147b787409ed71ae43344231844208c27b3c2ff13213d7e3ad8500918b23144e04f1b8b0a04aa773c0fb11ed33fe11a832a99b7007c07c4ccb86d2163c0788d9a9973007c0f8891a98e30b6418f4c55819a31361ca8308918b02440478093118a26e465c8e331dce22dc45a8bb115f21a443548ccb19fe26c44cc898d1302313416c8c55196626746388cdb063931c607d8105070a268262accff1302332c4c688c513721a8c4da86a913321a444d886ab130a3b9c45a8af9016202b40fc8c7104d6088462a810511722682773c0930122023c65c8e33118a26e4627898119ff32e446289b9132a193c03686ab130a0dbc7af8c70997323144dc8995015e02b465c899d19fe22dc79c87330d22266419a89b1189a2604078858f02ad33fe4de846d1352024404780931ede33fa665c8c51372265405880ad0d561a446654cff8f0a26f467f87409bb30ed4757875099ff1b1c4da88c513721a4467f4cb9937a23144dc846d1352172435189b5197223643c286910e8233fe67f89b0997311b44de89a9197226346ec86e318da3c6c4d04eaf8bd226926ecc8c513721a4477389b0997311b44d488c51372264457585c9132a02c40578091011e0c4457b8b6912ba0f3437189a10bde32e419a83e7072a1d144668bcb1e721a444cc8bef136132e61db82e108da26a42e488c5137224dc05188eb0e6622dc45a8785101e2be43a08f211e3a36143668b02918b376465c899d0c5e2654327806b00de3abc46285491ed63d9a7b6ceb701e93dae6ec8999132a1d6c35289b49d5f32e44ce8577134211b44d485eb1ed637644cc89950122023c0498f6d0eb626f44da8eaf0fa23dbe2dd89a49edb37644cc8995173a1ab44c24f6b9bb2266434989b09b3f0b646cf4f679bca2f6407a48c5804223126ecccb9133a16344ca8bc50e6e0dc43ad89850d4e26d265cc99508da26a449b80a31ece26c44de8eaf0b921d0446688c711a222444298b53110a3dac4cc8cb9134217ac18a8c6d18ee185c7498ba7055a3c146ec4f6b816202b420b85350e52198c0fc86ad130a0dc41384f67937a3d9c4ca846d13521a3c2e489b50eb63dac1b8869513093dae05880af07de0fc41da83951ed3323c3a74f67932a02cc05886e30dca26d43ad87249ecb17243a04f4f8bd614742e485571e9335b43a04ee78d563b9a78dc64f00da3c6c7a489b91e9e26c434a898506be319c7afccf704393d3e7a489b918fe32e44c286ad13313d2635586910d5226144d88ae513313c6e05880ad1e3626e43558691130a26c41a88c329e370d5439e858113321a4c35689b118fe2612757c6c719fe26d267cc1f1043133de05880ad04e207c4137478784e209bc0f8821c8efb3abc2ab446d8efa33dc3be8cf908da26743c389990b0e18bc77186a313593bee29285f31885344e2e285c31601340e35789b88f0f1df44ca875d13721d7c78d477d88da26743be8573016602bc31787870c7911b62368091011e024c5b0c51f134911b64ca846d1df6165c2ca89b913323ce445b8b5f138211b477d8597137215fc4d089bd132a16544cc8f39116a2ef45a988b70f0a2d8468985b50ba6340c4da8f491e9e26427aec7511eb3068c2ad4f4f91d6028c58089371c063d143a885fb15dd3d2678489909a0726f44ca846d1df6165c4dc85951332270479c88b50f022d4c2bf89a10a5e02cc05880af0ebe36a42f2875118860ed44d883ed07de340c7a1c395066a232279cc0b1015a024404780930e661a7435486b5066a26c44d68985186a09c44c68213067638ca689c53508da3bec2ca8999082e26b42cb89b91a263c6e35789b49a27265405980b10ebe344a77dc995138211b44de80b3015e02b4048808f01261df43ae875f137226d431786390bca26942df8b8b0a6e03340ab836f19a12e2e427885316a623345c5874c96c326f42e88efb0e8223344638853104226f42e8846d016602bc048808f01262d844d0862f0afe18e42f289a50a3e16b424e853496c326544e0846d137a147420a89990b2a2d843be875d13713bee4de8995016602c436286c9136a1d7c3934d018ba61d1220ac5d1082a14d267ac0af015a01ac0ab8155018e03e2587c6d313591e26378872488db11b44e047698caa1072236c789016602c4057846d136a18bc31e85e50ed21d3437187248ed333d405980af0f1218bc31e85e508da26d43be851d11b6214c3f08bcb0ab6))) (q (q (ReplayFast.packedGroup 6 0x26140498091011e0284719815b1382018c4c840ad918a26b40358999015e26e4688899d132a11b44d48371196a268428e89c1015a056c67b89b5136226f437285c91bdd02b646289ad00d6266405789b91a2226744ca8371196a268428e80b1015a09c40fc80930122023c0508e3308da26a44c682d91aa626f44c085c916c902be057899d16c21332057c0af130a26f423689a90b92024c048808f014238cc66781430d8a11b44d485c90a5e231403589990126024404780a11c6624dc05980b1015a23ac399833506760d1c137898d130208f467a89b10b061a5c4d089b50a3a1c8437189c118da17ac46d846910a60bbc29b44cd80d626644628bf7135902be050824d0e6211b46b08990814710c42a640a1918a26b4050820d17ad0286051806b133223144d680a1084a3ba2051c0a31372133458789850692260419f898d066a02bc05681131da12c3e2668335118a26b405880ad1df9028e266833500d6266465a89a1137a340c4278781014623144d6806b133234444ce84cd066a32d44d0851d08da26a46a98981191226544c689bd1d1227042e480fb1e2a325a266c8c5135a01ac4cc846d135226545878d1106ce26744de8cb51342340c28e884f16a61e045a78557099a10ec34286e31d91133646289ad00d62664587899506ce32d44d089bd1a06213c3c08d11133a2d3c74480fb02861b14334820d0cce147462c80b3015a024404984cd049212142cc8981191231ba5a7c06b13322c3c4ca8367196a028c4d04b0f937226540358999118a26b42368b0f1342270473c8ee9086210944ce8c7f0b3e147405083650e6608345a78e9c98ff26e44ce89a1132a11b44d480af015a39e4399859f116a0d94071878118fe0532587c8c5135a01ac4cc8b610cce2c3c7574cd1876e371a587c99516c233445878b6e99a323144d6806b133202445d48669130a083434f82470fd226c2587c78516be2c3c205846d13520d3c4de85c90e8a315429e4b0f918a26b4333866b161e084c66889b49a07050c362806b133223144d686671a063abe218899c9d3b23144d6866b1e8e0c2a681c8c5135a11b44d481430b921b1474e8c828c5f007c106891a814711b44d485eb138101ae4ca8b61014602cc058806b0eb61c9a035c093012201ac4e089b1136a1b9423689a909f6023c4d289bd00df17a43a688df110a3d9a035cee900de119c6818435118a26b4051809100da024c334806b003e18bc13e86e3092e1b0a317ceaf137901ae46289ad0c5e01ac050820d1dde15dc7b68d1e9d5f11b44d489b509f63ba403784671a0610d44e080a30c5e02440478093134a18242dd8f75134231b45e386069a072d8423689a9118a26b4774842b133a2704051840b0122023c0498d030eb626d44de84fb0b92269428f8e2d1ecd340e01188c5135a028c03687390cd20d9c5ce821697af23144d68b610cd1028e4de89c1137223144d68d03136a2f5c4d8846d13523ce445f8885116a2d4c45b8785028624dc0518091011e23ac0498eaf0e9a1bb44d285bb0e8a185c146819909dd3abe23689a90122023c0498eae9ecf17a42dd86129e372d7c6414eef8126008c0f884610d153ba646289ad16c2199a76fc5eb1d03157c5a083149bf7046c1a9832e9a2b007c07a4b0f918a2c3a633c91b1db2007c6d84b61937a1b140a1483f8b922bb20a1c9c108da26a45b089b90286267463389a10b9202cc05687411e9e39e4466843b0b36214c41f848096c326545b08d15167a26d26f7cf1518d934565b08c59130a345435989989a2b319c4d0899516c20d9c0a1899d08da26a42e48d53130227043a085eb198723346fd88d0998323343a04c67932a2d8463389b918b20d9c4c28cb513322cf435989b498cf26545b08143133a11b44d485c9118a26b405980ad18ce23344298bcb0e663304066853d08163ce44cc84870cd6160c1828eee99830cd446289ad015e02b41858213130a0d2419f89811dbe2632633c1431dd226725b0cb61132a050c4ce846d135217243a088d1110a23344298cc1066a024c048808f1c66050c4ce846d13521724633898d0672260467a85990b0a26644d089c1190617ac6978f4e98cf0cd40498091011e38cc2368c671ecd31fe07d8eaa98cf27040ad89b50622231c5a988cd0fe6214c23689a90b9202c40578c7f18ce26c40fc86e50e9e31b41da8cc307ce036462483950e5a0bf2660c335012602440478e330286267423689a90b9202cc05780ad13720d1c4c0899519ea330446688530fc22f2c79c89990b06268428e8c7719060334205814d1a2a120267bc0b1015a30d25b0c991012602440478e330286267423689a90b920e6c3a488cd10a61fcc5b08b2b03f211b44d485c9118a37bc4d64ced873623ca657c0d906720be2469c06b01f202bc056808f19ea3c6c0a6414388da26a446289ad11a626e468889991d02024c048808f18b238cc317814313623dec68f89a10886153421589c10bd632bc67b80a11ede03ec2af8ced10b93dee46989b91d023dcc74088d31372316403580f5018e32bc7b7c01f08da26a44e080930122023c74088d3137231647198143016202b439e826f0aee092c4d0832d076a0c5446c8ced8f0a3306628899098b323144d680b1015a3162469c46d13520244047809319da38cc46989811ede313a4c4c5ef045d) (ReplayFast.packedGroup 6 0x17ac548502d95962a4c2f58aaca0572acc53b8a89158a17243fa5029957e110c538502795322acc7008a88a04b2a542f58aaea04717ac55450218b922aa280fc5c914ad407625a8434a0372b0c2df8a9ea03301d403b83b299d31d7c674501784260d8c187488f8036223a1cbc75f072d40561e183eea027320c29a851f151540462108481095e1022807c0791f423e92806c207161d402e25d8fa0980f144c60350098b0e3a72803c2e90f45401611b868aa007047c2b8500184122c8a7ffc40b15bd3ff61098b229ff715e473b4ff9841e0c3a63dc0f118f53fde15d8246875f0ebc2404ff593e61ac45564ff3873631447ad838e9fe31efc0b04fef8aea344207ac54b128203d27f6c2c504cd3fae08b83309fd3036451b828714c13f9e22e80469fcb1a3437b86f900350cce09183c506653f4e22f83c507863f4a7f1c6c70e813f861ab8b949fbf08f47eec3571fb726347934fd985661c8a447c019003a223a7ebc1b51f9d3f467e8832e9fab0f14050834f078607ec1974fd380363f0a7e8c68d1f9f1bf437d81fa9f9b1bdc37c81fa9f971c9438e829705a53f263e9878e9f8f24ac3904fc586a235027e1c45d08be3f0600c80469163007400c801b11613efe1a88b94964b091459285709f7b1ac44fb42d784de09b414982d69f7701e421985469f7301d40c285170c71246e48d80f700e608627dbc7851ab53ed6343824501613ece14982d49f6313742304faf8b163abc2a44fad92a205527d5c2c70e412fb61b781d702a1177e5f68618874f1ebc65985df0b92172c2e38203074d3ea628e8c9a9f4f0ac416a4fa581da0c227d1c5951bf6046c71b8d33177202822d8c5bf0b613e861d583a900f13e7e3ad8b8e9f3b15dc2b44f9b8b1a3e661af873c9f2f272c7cac341143d38b62db84171c5a26c27c9c2090cd53e462ed891e9f1f1e1459c4f8d840e0c1a705c6871c161a2a7c5c5891f131d7439d4f61841a19b2759c8b70f0a0e6c16d8eb319b1344e45b88b50f0a2d4c7a28d131ec21b9c2fa874c9ec30eec7848f610f2e38aa689c8b516a63d1445b87851e121d445e485f70f2e2bbc6898e2a9f0f014423f4379860e0de4186489f8e9e2f2444f4f859f0a27d434f8ab49f0b1a4435589f69f072aec35589fc9bf32abc2db8aa280d701ac6fc4e2780d6389a71ac06b1c6939060358e40802701ac009475380d61d4a21fc06b087d043e035810e964b01ac592401b80d6006a00cc06b00310076035801c925701ac495491f80d6247a489c06b12250146035805080a701ac0294b2180d62c8203cc06b00f13e061468b4a963f147458f87329eff148429182289efb1bdc22a86889ef72a944818ad099470d746514f75830e1c227b7c29904393db61ae8e369e8f0a6c1864ef980d6007477c4f3980d6084c5d4866b097a38d2788ca29044a2aaa77ec759171d3bce5b589029ddf0d941844ee980d6120423e859900a1005638680149da301ac00e8f10931b01ac197868b131a1a1a764c0c702493abe03585d90bb601e2752c28d16013a7603584311dc6199c3358941097e0a6c03c4e7986e223ea736c4e3080e125a735c1210665396610489789bdf00840934d618c761c5c31c4d218d22284a688c4530ad1340e1688d4899ef0d045004cf58ebe393a674c1d70c7d213608f8094883317242f58c990a3a236c46c88df10a61f843c28885190631dc2ab87410e8a181c20c8177088e1b3c4264cdd8e4a1c7c27686c51de50996035826500a1333e1ba8d9a992f136c7364c8b91b22bda3ccc3b705c21e6263fc3b705c20c8a637c51d1a1d317e088809498b30bfc5014be98d1e28525ebc28f05a52d86035862b03aa247c3914b4f847230b259bcf050c2d2c3e11b826c961b15f42b449c1848a1a1a3abc3b710ce23643ab49bd89ce02824dccb5310421d443a685ad055a134444f49b594060b8450049b18bce184a4d6c51d13531ecc3a049a1948608044f34949929227924ceca470d8e290a0fdc06b003207ea3d8ccdd0f6229f24ccc4db095e14620efc1190ad507760ee81df030a013c0a9499588ca26462418485096a10e24c6c1b31641261620584829303013c1384937809e09ba48bc2bd012523ae091856a812701ac04948d399ba1d02409c2e118bd0156175805480c7093403142878a3e0a1a060c2eb0181177e16c88128bbb177403a85de87830e8c1e04055849a01521d6c02d07590a1e16d828680cf0bac03348cf85b62cda409c339102523160538ce89117248472c448b8dba122a443c6f910351a061ab88ce899b0a0c340446d856e3a920f9c1f311150d8624184dd090d050e035801b0032007444340b380d63482058cc05015f01ac00c801d0036245a056c9fb047a2b02050c06b17d1024e00d8b0c81232a1c5688eab152d023e3de885880db0d846a9406b937a02bc4dc80930122023c0508e3300da23144d6806b13320cd465a89a11a22267423689a90b92340c42988cd191501b60498091011e028471988c5135a01ac4cc80af137234444ce899508da26a4036835b06e626344c082d901b226f40a185c90d8a19a433381f9081639ac659406d815a02bc4dc80b1137a024c048808f014238cc4c682d9118a26b40358999196a2684688899d00da050c68186c510b219a411581f9042e32cc00f88d3130102c64ca80af1372)) (q (ReplayFast.packedGroup 6 0x333e2cc8ccea363165c8d748bd8b2e22f2776c5971dd946be1ba873ea35b0db46a951ab86ea354a8d4c2c314c1469e3ae85018b2e140226cc2e107360ce426c51a5887613b423e4d7385a209bc13881f11ede08741f8829b1ae53e1e2218f86a2e70ce44e5515195524544555514da29a29fa064c0c906120c2c1d8917282ff0a6403c40f78dc631b2064c0c902fe03da8d1cb1b06113a365278e8d1395468632184172331467e25f84b70e4d467635089f4a3370bfc52251999eae14d28cbc3370686271a8cac443149d464e2c9840ca3234334565518f80ce28428c6c2bb0495462e56486e515a1462655b86e51579459e8b389dea15342a455e518784920aa27c3c2251f0d414e00d9052a30b42bc4655183882e29da8c0c293052a0c328b0c01922c143868708a4691af03c41b6859111ad3e1e62d8105067a3e1c4324de98b2e37a28bfc8430f9d45f60f88044903b110c40e4dd39ba627ba11fcfd5047d45ee0108124a12b425451d517985260a641f65177866e285a4d6c5c913593a1e7438a94a2eb29445028cb3139535d61098d74a2e70a640c08078a2e3288c5008c49138d074e0e98638a2df192420e46c18d8207da5a5c98f169545b60d581b302a945ae1b18207061d41ce1b19072a2d30b2c1f35167950e2a5c6258a18a2cb28ec87c8dc71445458e1a288eea2c3006c00e887aa2bf0dbc1f7515d822a010a8adc51d14a545662e3853ca2af280c1a389c89c1b379c70651558b2a0da407681d31b35454e6448a34a2a31a3c556500b98f6451c8059038a29f08cc7f64185830a061c184514d8d1e2a0a8a5c68f1525452605d80dea28f163c73b514583aa44ba803ce67200e1d9a741c1b71d052d8616486f516c13e1e40183208c4f189c0eb8f86a287147451143f9803a0fe2133c363041e099a8a0c35719fe24f413a513f94820b6c507513d8156029c30e513b888636f2892ced7224944e616883630ebe3e841f451378b9a1b343a0513586a228c276bc6cf1dad44ce3a08c51219544c61cc8c52a25f1d7c030512d94823364507512b86de075c1f851298ebe073c030504f831a01e213dc27b209d3b4600c8ed0a24f143c26051259e42380a891c84709fd44867d083eaa23f0d3c229844f1faa24f411f4d018746340288ec5d3129a1d12603c75f03ae301a88dc5130af618da88cc44f008d445e7ea832ca22b174c2e88c52a227084c21f866ca223044c021510f81da0c3a886ca0706762882885ca090676288a456c095115a025c1a790d089ef05e427b510987360b6c1c65107868a0d244e245058a0a1c8a882c8770e9d440e1b2900e9df3006477c51018afe33a287fc25700f143f61b388ca92cb259453150fb94fa13ec53250f993da089451150f7808e010c2b750f594b21d043638a5ca1e728a42e48a22a1e3282410089eca1df041463850ed8a3a310a875ca1f21d30cfc4f450e789be13ac39150e5942a2a4c54190d9145e1ebc4ed468d89ce13ac3464da98ebe36a286cd0d91505438e7558a90a1c31a3c52150df848a0caa86ec067142a284c4f189c514020894372833d076e32b457b50dba15a2a02859d0b3152d436656485c9155942b68568ac2a1af1d1483ad075146d435608b81fa9a7b34f451b50d380ce2812868c09303f60cc2867c4e708c5433652380671429432e5258a410b9228ea812d025159d3a8e7518a88a14f429c3a650c981de3eba13ac043008a09d2863ca410bd628f2862c74d1d233a4452e50c386a20c1a860c295076542fe1c690bd833e058a85dca9119122762767c3911d9e0e3a1c5c38b11f142e65108c43145942de5408a791886299285acba3134d42ce54685c914f142c61708a30a0bf417c50e50af818e010a856c5c9155542ae19d8347138d42a65218af71455429e85286e5145e257452350a5948a257451650a3948e336450a50a18d8e314284fc20f060d4276515868f145d426e52d8a590d1e297284ccc51141d425e0e78d8a98270e6c1c849b5982626d211fc32d0656010c11f81faa12b0edc51150938df20b24824509196a632ea615ca4b076e28ca46bc15711ae30ac0a9508f86ce0c22846ca2b06762842845c1b303f542265248cd9142d421e17f8a4ca10b2a1c28e8a96a10728ec544806714114206186830706a603da83fc18d031e0c32838c09d20e141f651e8105139141ee7d09016a0f30d4c1855077836606bc0658094a0eb0e6c50250739f420c227ecc2bf1fb141c604f83cca0df1b1c52c506d94560d044eb4ff385b63fca825ca49159e412c4fd45b98b72292a835c4b1080a10d2834ca4b0b722b425cfca25173e27ba833cfa10619419651e80671415418e07380caa0c33bc4478505fa07628f464489c893432684501505d946a0cec50d505b869e232a82cc56b0ad207ec0908459008d415e2018460a0ab0da4184505380320092828cad714bd305e5448ad1143628d460b8ab2876301d403b83b0a09f082c14f504d8ea21d3c81686e5205d412e0318a16a0931d7c391504785fe292a822ca43148a1a3c5234be785b62f9a821c51d151a2a545128c1714154106541851d15253c4678889f2a05740ac54c503f9f4240f61a78306a07728f428e8a3aa043408453f503986ca1c2281bc5c90a6940d61b58f8ca0671a544fe503195a22a5c2f58ab0a047408c547502f9556) (ReplayFast.packedGroup 6 0x29fc3528a64a5af2b0c66c8a12a57f4afc52352d5948e1a8c52152438032490a80fd01f14a144560b181e7072138ae78491151c5507d60fa8246a5a72604968c1f104954b3e512833b14154b36517833b14294b1e19d92c6a58b1e3c629876f258a041c0f652cb82c60e42964caab0d222aa2963c2d9163d375e01f803b1bae256a962c7970ece041c0cd52998d5e1ac44f5495584a62b1c94c8ab684a7255412989faa58749e4563927b956e1aa45385279a4f649e453952c194e6105c55c4af394fa2bcc55452bf94861a9451c527b8d4649ea95ec04f23c94aee1708654a5732aac34b8aac971b244c10880788bdb17b45c643af93320eba95bc03b1a314ad65238697148904be2e4851d116e22d445f8bcb16be1e044428d0518ee3cdc7448f350c26185c263812ea5670fa41f78fa1053a061c1d9412f832e04bc46252b195561a7453552afa50e29bc3548ab49a5f29c46979256a1f743ec54152ada51229bc3578abea5572aac53e8a6b21da2a32954ca7d18ee2a32953c2cf0e3d4a963488c4f13ad4a8e2c7810aa5433734399529f86ba013c90d529d8d22296294dc04f1cc14a6635589f89e8f01ac7a350ef952e277c50c8a33068e43ba67bd0ab19ee27126d6c36f1b594a5e19d8a2ca52b06f427944a7894e1284309529388a21022948ca150d462842947c3d907be3a12157c2af03e54a363cb8f2c8a4f192429350bda17a0e42945ce3b0e413d462c58f50a5131a5c34e8a70859b0b341078270990b13b464252878d221a745365285859a09c414d8720a5070da479c528187d6430686083eea4ff3f0c342527d9f2e1cca93dc6af14d949e63528ab8a4ef2b2493ac6a315750a7e16583e704be0a7a84cd099148133c60e58cf0a4e71aa435589eaa4e3114423e526f84761a22734ce69012949b6072854aa4d716345ad52698d8a3f6240dc6fd1035499e230923ca4cb2c8c71f821700ee10d2931c23d06be26346a052619472291c35989e689c7138c203923c9237246c4655235a46a29425efcbdf0e71497e617801a991f323c3a6525d944a450c2ab525b89ce13ac342525995962af43528a76a4af2a4c8208556a4ab165c7b842b1856a0ac434352538c4a18a439b42b9856e0ae434352519532286c51a8d9f13c1473e54491cf1531493e3418720a49b48f40508b210d0d492e2e48f4f0a6a105c5335249808a011c345524788aa3ba2922cc491415490e00e801b2441490650882d91455306653b8c1913fd48fe53f8a8f157a408c79b523d8d16245c34244e58df602c2271c4e509c61a1291dc68709d21a2a8d8c759236148e63718f68a46f236c3f0923594a6287c6a289caa33b1b946564c0d981a46745364d738eb235cc8d88052a33b467455a4d559aaa1d42919cabb14ea48c635689fca45f0a6c10e522d804638fa915c05304e1450e8a18a24a297452c5484caf85b232ba914c9d913b61a3c4eb52278cd60a6c3335225a13a28b25f4ca1317d22842911c0d905f92c0e48e896713562c0a910c047008615c2659c3391965487e1b88b3aa43b092c137521b858e486611c826ea42f1c9c38e82b505a5485609181faa4270b1c1374e8d9d1a2962908c06910521072907c92b0ccd1c4e389826e8a33121424184b50a31483650f8e0f146d482e1ba8002a4130dac8f25207965e02845cd51bda37a2afc4fb86b314dd4816025920381b21fea900c043008a0cba656ccad0e9d24e649c8744a3ff3d5c62451fd957a462463651fb85b211a21d3c2d90a3a322442e8bb1074d2f7e1b9859c85cb1b8c72742e390a61f1c29a82e505c62f7a3ddc51d0f7545368a68a809a871b746a151f980e6085448951f786d63ce28fac2dd1a4d47ce6b28a76a3e330c428c51ef88163c028f6c5cb037f06fc30b514ba2962a3a8f5cfa107e147a65a0895ca3cf164c39e4df585c237d25bdc5c916be1e145bd8e00a3cb084c8da91e384e209b4158824a92b304144ac51e188f6199a8efccc7196145fe170917f1911407e80f8740a3bb1d7c16486d30dea1c7a8edc06723b30dc439f51d7968243b25f9c5930eb21cfc2898bf30e4e19a400d829304c6085a6b9c3711ae639e25f9c7590a262fca698c7251a621c7a8eac64314b1474e3db8740a3a30dcc2cc88faa39f312c4f051cd90a225728a9d15313c1472e72582fe911b006400e801b1119326e25c85188a4f149c2228c9aa3870b2c10889809f7310bc03c4ebd8b2a144c6d04e7181b6172c29b4dd58a3e3752715cf091c5516c628f85b097472e8c7384dd5805637521d3c339074d13be5d184ee9ae71d7c6b94e2d8a3a38b2754c34f238518ae2fc8ea8888f111c75e46278c56189a11fc34f047d2d2e4808b4a96c306347dc406385d6018a316c62d16c122b604c88aca003008c8004fa386a63e8a4d8c5b7136133b616d8cec84cf0b2c1334c1385b6304a5a7c3c3169d30a61759050920f15146144405880a241a035c29d00d51ece16d85c90f6633624c0c36f130147260ca8162a38f02dc7674e09a0822a4c4ed902d1c1142ee85d8a2ca38b1c9c6d185149ab3356453c51c38426430c8e0c3dd04e146f68de91bf8d421a644fc51bd94e21a6c4f551bba36a084c138826d058a092a8dcca8114ca1a844f651b78426430a630c52918c146d61068e40966f17ac59b51b38976199a3c1c78319b1)))) (q (q (ReplayFast.packedGroup 6 0x534071804508a245f21d7c50f261e1bdc25e8720858b0f942c78bb31ff201e40888149009e0dbc98d8595058a038c97e801920f6358c22a930f075e12f41ed826f08da1b0c027814906de4c6c16280e325fa1bec00c43db87b60c22162cbb31ff201e40a4836f009e40341f28599058a10bc21084b8858b05241b7804f201a0f942cc8adf09722ecc7fc8079009e40440a4c36f0292033444e82d1058a24da44ec04f06de0524066930d07ca1664569487b950e2a5c55285b716e912e644e887b0d460092162c30902920334162825d02220dbc6b18bb3199e013c98683e50b320f441ef8b79080e0af46b88ad2858b04441b78d63061e0f6c4c0414987ca160c2c785950b320dbc02782c50876052498684b9152a31965488691151d12e625c8a85159a2f9655790250b921eea25cc4b917c729fc4c8c691150112e6964851d097221745af853721b61724302c691157512e691f8f370d2217ac562414987ca0b1423a859906de013c071814909722b7c4c88207060a011c226801d1b820974302824a932316645f28980858b4a0c1f28be30292038c5d98991058a027c2ca859906de013c5f2826f080e26040f88305008a1d846324be397662644162809f07ca1664088836f009e4c346b18be5080e2de41e88308976704441b780ed03a2358a4c8c36f1e720444027836f0396053404d83e50b322f944c08407060a18161e28cf0880f0dbc02792d304dd0b161f2859906de013c20380e300324c3466782c504de245c569850f0e4212f424044b98222013c1b7814d058a4c1c1828980880f013c1b7914f07ca163c2cc8111008a2b4c10991bb13021a0484083cf21a101161b7804f059a01e41b7804f05a2143c49b8481084201121f2c11106de013c0a98c0917c636b407181cb0c0a0f948a78bb3080e12e420383e5022236b40e5804f06de054c0789283263600744c844b99cc2120c28c84b5059a01e2203c1111b5a013c1b7815301c62f8c30283e50396453c5d9804708a2101c00e8681058a39848f1826f041e245c15b807909721b0a5d9c56f089e43da1f2c60502222ecc1f28be3009e1154242850300f23fe610782cb13010f9604f81111b5a072c1b7804f1ff23e646b2928f07ca40d490e4ff98222013c1b7815301c64c141b7804f05a214241378981090a07c422680448c0b013c6e181111b5a072c027836f02a6038c6048605229e446402781111b5a072c6048ff8a29f081c8a7801a9ff315b43024ccb8926113c2044be386de03b44cac1d11b35099e1338078828f05149858536828b147c28e8a8a82272abc55686a315510446088814506de013c089809d0232045c0e591bb1996051c0118994828f044c0a2836f0396366c0278111022e478c0d983050f4246ec5ad8ad2822704440a2836f009e051c7fc930d16b62f8c0fd8453089a4c0c00f8113049637061378be585a22b4a5f1c1451ff204441b7804f058a2604137820704724c0408a844f0ace48820a3c111028a0dbc02780f101c603b409f8be3215e051c241844d089e07ec09582c524312f8e0118207236a2f8c00d930308a626420a3d0af08423e8403c82cb261104460a2836f009e4c6c08881fb08aa3fe424280e309c21dc45f7812a82230dbc027900d028a04440d981cb012a366c22880ed090a120c25a8fa122d201e20a2c36f009e2f948068145013a4c5498b8fa0828b013c1b78be5263605140a385830b1e16542cc81fb08aa37047d0931d26260c3a98ecfa1263607ec22a907b186a04ac010843907e2120428487609b832f940278dc1261d4c6e11d9319858a09ba98bc1112022025298ac14517ca0dbc027900d028e0c3c98381fb022206cc04a83e708a24c4e12e868aa61f115428184809b8305145f2907b06de013c80681470b06163c2ca8599084212f402192fd02260c241ca930f04de08ec1e683ef0ec23f346e0530f81f60b44987507ba0f610bc56f530fa61e4c4655d8ac90d462b32987d30f119a1f8498893130d462a8c54a88f7155d4c4e5508aad11ee2a4a988ca9d155223dc547530f8f621d125f2c04f06de0514986859917ca2b4a986cd7523752f960a3836f009e0b4449b898103e24c247d08207042605142cc930d00861084569804f0a1e2f94240530d842605142cc836f009e044c569850f17ca081c1098481097a2b4c168872104de0af4125530b8f6216dc5525309a60e09bc1f3832904954c1e04f809b058a09bc05083e69ff30dbc0278d9b090a120c0e884b5199f3e847fc807897cb0dbc0278ccf022a114c227811900862f940fd4ccf86de013c667826f130207c49808d33022608e40fd844d26054c06125809f01364c02667d30907ca333c983530998f24c1e1689305a5062b4a981c0430256081c11a826ca6031194010812aa5ff06cc1e652fd8222072c6b1501188a2404297dcd41047a263297cc75d14c54bde27084eb0c7d4bd653192f386ce36fa7bac0f306da16447ba815688f7199c6d1872708f638ea978c60d153237243fa52ef8a3e2a9a921c56b0232490a976c96110a2435a57ec52515f94bae5248ced142d4ba61a08732a3072a248c18abca5834b0454252e7842a19a2829c01d20a54b960b18ecea5c727246578a02a5c327a41a489ca895b1b2425652df969a0c6a96ec6c51191457e0e5915ea5b7007493352d99506) (q (ReplayFast.packedGroup 6 0x3c05c87688b632d7c28f85350952105c36844cf801e02dc2d882c1099e123261dc5eb146917862c88f7518f639dc25d85e09237246c5a5cb3d14c5246e3898355167a0cd41908a571d8a287c378868712c2088446d87ff0ac628da389c321167a1c4c52b8ec514c51c4e3898b3d14a20c8459e8a57167a298c59e8ff914c20bac48d884f16be214c5a98881119a341430987410e8a1294146894f120a2e8c5a5491b967a352c5298b3d01923fe439e871314c2160461d853d1236033446c8785189a1d1261dca59082e293a48dc05d0a7a03343a883b512c22e6c6a082a9127a30ec48d4d4b967a03247fc87131a9646b45ff843b149e29645288f37082e3c6e78d885c9a970c8459e8a57167a03241908ff90e26352c53082eb1326253c48289cb14b2287c5318a5121b6185c8f68f05119a236c3a0874517461b347c050f79efa07ea86dc87f16a622043c28745062a0e541da83071a820aa45cd81f1018d352e18882eb14ae298c6a58a548e270c8459e871314ad364e52985eb14c51c4e59e873d0e7233bc2bb90db178a014c6c98713143d436e9318d93967a03245e28a591b2627a2868c86b119a236c2d685af1746347a6a5c52514c2272c50f8d4b1911433e2dd8a609b7336e45685081951a2a5c2dd8a8a818f232c063891aa0c743cc51947139396298c5298a370bd604145b488db0ffe1f8463f8dbd044210ec3898688a007008c7054ff9967a0c847d8ca6114ae16ec52a477d8efa032459e8a5913d22ffc22b8d938d5a293a579ca7d15e614d26a5c7e111b6364a43cc7ff25bd1df659e88790ef923b6546851d14f921e68ad8a508efb0c8459e8a6314a6295c7e385eb062a236c3f0877c8e1b17ac18a8b411e6d11862f98f3686432e0c3ac8bab18f21184011887908761ce419a87370b12164c45e80c9167a1bc43438221048e0ac438f86c5143e05147e3923314a223b419088cd1002210c529855d1d862512230c75918f22cf45c187370b262ffc2308fb1013e1c320a2cd4b028a29e27e3c965146d0c866e3907d06413b564a28a8a9a73321c29c8d3594ea105c55d4c5b8b7e4412386c6f71f950326064820d1019032606480211a721d6476a870d172e0d5493186f10d0a1a1c69a845d0806116c122859d12a2199c96d8fc112551c360648c5b0d0a1c3443c4d4b828a352a76ac0c908563c0269cc0c918f22eac43c8c5b88063c0260eca610b7e2942476c7ff0fc2158c4e48a3d2076316a2b1c9651b8d0f1e1588c1c823f1d4446d88d90fc21e142ab8747152d032692491f7023e026c0648563023a23b2064c11f013a03248fc892b00f2199c217846117fd047e064924923ee47e459e8181078e047c49580790cce10bc82b8d39092f027c16943c78d0e48ec37c801883031a1437b923c823f492403a80c923ee1a0c08f8355048e027c15c84970da61b0a08fc68301ce47dc8fc8b3d06120604065811f235a02c409482bb21bd047e230809f05a61b4c69c40c9a4922e04064811f247a006448b845705621b4c390871f0eb238ea08fcb8123ee47e459e809b023e0b4c7fc81e10ac62fbc71d8fc68193492459e86870d161be47e1811f165e07842b1892b078e03222b1c16520c50786300857d0ad503263338457170201748fb91f9167a38ec90b80c91daa1cf2064c11f0aee1cd42b1843500ea078406481b89ff3047c3418247200606dc5cd4fc1822e0714076814c8e1b31e43868ba89dab19a45c0820d0606492476a923d0032115c37c82b125153b5608f8ed50ad51db62eb876d013a3b227dccad123161d326fccced146d364e466886b12ba24144c985bb0a4a16bc2d68d1f8e821d1424f816d1f011f6e7dc85e5164e03ec6c990d70b6a347c066920d0fb637e26c9cd9311993ee62bb8fb9019a15242da92ec9f73258446d87f314c237e64da8a0505f20e6c51b4dc18bd232c26c9c7ff2419346684f8078999f290451c8cb1148d175e2bb85d7164d03d62a580f5018e008459390cf0ad9305e2c8926c97cb4bbc5444bb38b922b422dec21500f106fe2de81be96eb37e45424985955a2aac6698ab2913b1ec45528ab10b6e2a1a417c86f0da10f9621d8984875f293451e8a1d1482280c6c989c8858b09dc417851d1d12155c68c800f089105268e18fb88227013c1b7931b0292163c2c1859502250526242916d08a23f02089c04507ca013c1b7931b0972024c0d981cb029a0b146b2823d022203341da81130d0a10ec0a48a85159a2f9454a4149a5aa305c6e4814911b61d420a4c7e124ae1a8c91f41138dc6044c6e483af16be05240a392d5141229ec5438f25151112e6137826d059608721f2d1c307ca10863b88ae3078a2c821f2c04f053e0dbc98d83cd039606cc0a6809501c20f6c03c43af916e23643aa83ae87b710bc3a98666875f2b3c82e8732858b0444027836f26360f54137809322da16642ca8760853f1144148c425090105265428df9028a14da088c04f06de4c6c1688b851302024c0e5811105360a4414c829f22da2ffc341847725090446027804505a20dbc5c28981046e04440e58079043a05248be8451084a1204162915f07e206cc0c5814c858b1c5c333414986de038497e411180ea01dc287821d085e24ac9278480808b0dbc02781111766052498d900d1ff201e416282d1170a26041d780930396) (ReplayFast.packedGroup 6 0x2a5a839c363061241cc03584bd0a992df65678fcd229e2acc5be91190d8a1b5448f8ad1240247548f15201946a0d0482e89e114c607447d08060a3c71ccc56751bb96e2356a88ccb7d0de2393c5314b7da29e1d8c8dd86d3157a2b3c5be9118a3ab22dc3c28d5b154d460e8c1902696fb1bc4342843b16a208847e68a35159e30145be51bb85a212bc8a78fcd146a1bc4567872116a20884342843b09ba14545bec11117de278454c8341020a1ccc40b88b50e5a2df2257c6f100ee1b5439084af2375453e8a7875f14c546ee87486c2a2c316fc544514fa29e0b44531515b8daa144438e514f8de22b3c38f87250da6144c55e91198d5229da874c46d16a1414e0eb85951b593f3611e8b509f13164472580531f9a09ba77cc75b1ad61d6c4f08ef919ae2a2277cca35154e3be459e8a1a9df30ce44678ad09da3165c5964eb3951216fc55341e383c62a12735c6f90dee006a719c63d0c76144c2d04013802615c270dc9ef14ce1ab45474dff953a1a9c4f84ded95761a9c4fe4ddd94fe37663518a829ba32dac4ae4b65947a0b84512496586a638da43cc5470a9210b407980788cef28dc4b2873314c619dc52e8993129e24145308d1314a919de52a8a6112ca287c51b8677149e07745b286f1169a158a33bc67714a621e445c8a5a90f31a7c4f4929d1f8e28dc53186d310f22ea47598a0499d7296c651c69f13d131062f48d83176f22ac2774b6592ca0e2243cc9650e6519de52a8a630be614944b28a1f146e25846fa88db0ffe158c33b8a5b0de221e25a0c1f1048d2b5e3548a4e934b147c4d44965943e43a456b8f97066a39ac9418a590d521a8c5278a5d0da2294c4d2896505c228da590c9031682248a4d2ca630e522ffc52a8fc708761fc62f987f1120525963688a5314c63f1c6f98a5483bb1a7452d41ad809e394c08d8ca3035a0772458c771079208f45718b2103660cba43cca3714c61cac4b08965143e21e446d48ad807600f4638894691571d34156875091530dbc5db488f946a242c512488d8be62582318cbc508622d0c71384870c6239d2444d1d50f8d21b625e8546903f105c4e6477f86aa0c22308ca7b1506288c6ac86e512e10fe627d8e2c847f15dc22b8d070287370c28c40af8b6e01be65880258efe349200ec6c71ab5006e447801980de0094768801d0036006443680af076a01541db8e33115a22aa057c06f1df208fc45a8b5307f2050c3a786e3015d134e253853487f30094768806f0d3e3be213ac5250be616cc6758556804b02cc01283f900de3be44478019003a006c11f88b516a609d46e8886d076e3772140c3931a7e0a0413c4275804a0fe4447801d003600646ec827481273a4c023c8c50c2d01062db851f16c9009630888b1004a22340378ef900821a740a140418082414c00d801d0032011c04984d280831844458802511522232012c06f1df2006c00e8019008e0104049857b0fd2050c40f86970049207e28984848c23223c308806f1df208fc45a8b531bda050c4d285f30e9a1a5c3718d0320a5184600d801d0032184440f85f300de3be400d801d0032011c049823f116a2d4c3a686e30d111846446806f1df2050c4d28efb108622fc11f406f8166223c037888907f2006c00c801d0c2221f47c48e3306e2019c4364971924617cc70d48af8a4a25c2037c01d00360064447924900de22c400d801d003222241fc8589115e14742c9888d0c2200940a189a512e317cc46a48898036006400e8611004a223c92481430dca01bc306888f0032006c00e861112e2223445885eb008e01043a688db0a32214c3f085991bfe31044448c891ba131060378c41116137fe0fd8093165e38cc30686110036007400c8047008201b428c88890b1a22bc2d389a492e3006c00c801d0c220094454cded0d32050a40ac5e512b901be00d801d003222a400e89710afa006c00c86110b0200941fc888d09f62694447881500dd37b600c801b003a49224b8c01d0032006c4b846118c2202ca5f9c3730e711846049801d003600640208b870c222cf471948a7993a31c2438c58d1a1918464538dd1111e1d6c00d801d003221b41db861110e2379445888891b3e041440088431bd9184600d801d003221b40238bff0036007400c88af114e374444783b71da20cdc16c82eb0eb6050c11289a50636147c3fe8de70c864584369873724ca19a45f9861108f5229e00e801b003202cc1ad920090e315dc4b8423f8e6602cc19a801d003600640208093047e050c34b869f20a62e14438423f866a007400d8019008207ec049823f10e22e141368025114e38cc19d8b95115508fe00e801b003237fc19f8e33047e22aa3bec77d21b70dac3894ff9a43e29827e6d2d104e13b1e2bd84570add3b160c785e29a9f17646a74e6b94b61a4434e8a59257a293a72ccbb31511375669a87ad1549045608c811524be010a6a5c567036a48f26a0c36705522de412180c6989b37543a64899872a327a417c71306aa1df23b4c36b196a1c4c53486a515411b465fd8bef02323f321e4cae308ba08f491d87711cd649241e48e59242916c628f85b70e663b1c29b41d99cc202746e186370c7e06240ec42f18a6e2a2206ec75d0b26476205cc78516be147c64f87410a6a0a340bb84a918a61de403487ab105222642d880b901ba0bc441788668173))) (q (q (ReplayFast.packedGroup 6 0xf02235c8530fc214d42358460a02b0b2480a532b83ae1654320481f903e273a887c369221d4ca619e9327844a32b294ac617252a184a3ccc105067a1e64644532598f2014c2ce875d10d11fd62f387f490d30dac1098ba904e20a5c43453238e7a1ce42be876496e703b45b94869842621a20a1c1430ad114662c08cb708ae2fbc2708518a64317a4714531f8cd2199c39b82a308ea11ec3459313052645f410b531d81ce025298bcc31242d4076239901ca62b0884916531186da4c362cb873ca6170ed46a09094a61303ec4b853058b2615f45328a89115e29e2981c40310bd3a063ae8b9085ab17ac07d8e8085670fac1f882b305a94c0627381b500353fae1ae8feaa5fb2df456252f18b122cb296fcad115662a9c6dc8d5b1d6f331c47040e9949a03a439b82eb25f20bfa074ca4d0a5e3e6451a92df0cce19a4219842b03f208441048079012a03a42a485b515a2005c75b92f0a5bf4bbc53b8a4d0d8a1b4c5688acb18a2234444292dea5e30ce44f052ef8b1a3a7296fc49b0e7a16242bb8ab31b7248ee6e48cb0880b126c39e42af8e3a1c7c2858405055e1b0a916d23b0d16382c82b922ca2fb008c00f917d0cd11bd637986f500352f7e5ef8736a5b7164c3b252d993b628bc54992d3820a2c822eac2e10baa371a968c3c5146d36ae37d8daaa57f16441b680f102a53ade54485911d6e298a1e5c09d013e0f2a5d9cbb325e13156441888110a61e1469c8c55193d4af65388a6d0d1e29ba947caa1251b1a9454e528b996a014a93dcc49139501be55f8a6f00de2ad293cca711a4a2ada936c6e5121549965298a05143e1ebc4e54b13941e2c4c546525d85b247fa92bc5e91999493e2c48fbb0a923b6c924c0e9012932ce16c8cb2a30f17c49464fb99f722b0a87dca8914fa29ec87d8f668acb199c1aa91b50426461c6d88b97024e02542b286bd081148ce7838ec2a30f0d546d8809b0366461a20acfa707dd076e0c281da881f147c6438535082a035c068840e8ddb1bb41dc874e9ec716ec7b18d5aa43328a44ae8a40a40339b43614e4d8c9239327c9c4311f2547362289183884611f26c0c6011b0125e612089790d0d44a622e90358ad217fc80bc56d1a9615a27ddceaf1f753dde00d86010ad63a9e0d48638999f1d4c58bc6690cce08542198078914b03cc2ed85488e1f0a6c10c443fa4b648f21fcc8a5153902be0578b910eba025c1fc86d900ee227481a86c50e1e498c06686b90d0a10ec21f8a7b150e28ec5448a7d14461d043b4c5e9239910fe44e843f0a3e14dc427885316a6233408f87410dc3292c5588a330bd2257221fcaa5153a2a6c55387691e9e2a2a1fcc0af06c60c1c21f829b0dc1047e3a08ad0815f047c04b86c507561d4c5c883d31f8a0e541b1873d0eba22741fc85510b0202bc66787691baa2c5c60a85e914f9375653585e914ed333e55e8aa90bd22a7258bc769082e147c29a8853119a1d0c3e8c6a5159102be3e88acb154e2a2453b8ab3015e2af23e8c89d0fa237543a188cd11a2214c4428ccf12ba289c5158a21162e147c5114b1795e6184c58b90fa9bab2b2453a8abb154a2a1c0578ab08fa3236c46c88530f0a1d0c6ea8a8687f322740a28dc907f2277c5688a97156228cc6158ea687f305143a188cd118e1f845a9905f07f210ec34286e32402323c8a943f98aae49744ae8a98823f025c3628045202e1d4c7bb839522522e4490591a707a63f140a28dc9113a0fe4371868508761f4408f8c2b0e86233446387e116a64afc4ae925c87f322746e492d92402460c5648a7515762a941fc8ab0a30737243a18c8f119a214c8c152019532323c54b5129a02e1d4c02292c29eef0d8c90080e31eee3e3404a4f77a46648040668097008a405c3a986c508ba116c7bb86b9028a206c343801b04ba33c41da9129234e372444e87d10ea2236c46f8853110a4aa429b90fb0c2544a60a29311243244a45425219a252486291fc6fb0d0948ce35c8684a4431bec90ec6fd003548665638ab903c6343c539520186c60c228f4cacb159e478e3578a76a02f01d403983ab01da405c37051c1959e2a544b88aa2a0e727841a08a349fcf28bc1a089da9a3b15c42b584570b4922963518aa08fe306dc68e46bfa0da1cca25ec5250fe1025e04c84bd097e229404b8237040e07de35f81f69a330b4413448a581d6153204bc097013212f456f84b306c60254949840920e6116c7f380f1060a014c4a28d19114a478a68cc36323822e424a2cfd51f89025e1b18309060e03ac1038945012b025404b494586c60c1c103830901d61c2404c84bd15be12fc25986c5252610242a380530876116c7f3931b00363464900858924c637243e88945151e2a5c51e8a8d144a2a4c54591cd003925164a289d5145229048f48dbc928b251429285570fc2233446d87511ab630aa4a2c945144e28fc1db8e808fa337245658a7715662b446dc87d0a403026425e8adf06c61c242599293097e151c18480eb060e081c2048fe700a64c6c22d801b1a324802906c78116a6240c4a2855ca4034bec8f1cd57225349e493d4d1986c61c4c89485a281330d8c6df8fa11a31025e04c80970035453e4ad899f12222a5c54c8a3d1526344c5454d57959e27745518a3114922a542f985251aae257288cc7410be647327bdc8b7116a1e145a987411ef6) (ReplayFast.packedGroup 6 0x2a9c36293410b1a03a29a0cad1151216fc531806d06b632d48e991cea6531d741514c5b941a3ac462d8a08a64f231c4688b53110a185c4c248778da646f49938f3b01ce4dbc36986c52652164c2c08876a6534dbc99380e7265141064da90dd208241945018a1d147e16fc47f487790ee421a994c6d30d8a1cdc3ae82ff2682290243bc87726514dbe977936d8da646f29b5c75d0bb616240ea8e2ea64f1b4c0738fc714c63a4452d8a0513d2287c16c8337264d42ee52a851f14a11fd65618aa515622a5c3fa8a7488cb008c2324ced941a33b451f50b9a17642e42ad8c43020a2732927c5db249d4da64e589e9067a287a7c3ca5b14a6272c4f48a1f1f0e293a9b3c53514a14d9631c87350c794b6652a8ec314a143e696c8acaa05705146e490c522a6294a073c75301ce4bcc07387530da640aa83cc7650e7140ae815876518f22d0c8de502b8b12229271ac90314a515964ea85e913a50bc66e4902a81cf1b6c3a986d90da61b148fb90791c6a1ce433290f91f42440c3ae8309113a0334073856526521d04466885326ca2f94178536590ee32d48de532995a2292c56189fd13be30ac51982e123164ca287cd1f720f21ce4991876523ce43e48dccac915a22a5c5618aa5115e29d287cd1f720f21ce43b291e70e7a165c99191b521f215946d880e701f60c241ca8743119a1f8452a92f91246294a87ccfc714c646e487c9364a0f30cd41b383551f8e298c530936526ce41e487cc5bf14a941e687c9078a6cf406c54053659d2244129b1cad1149628cc54b89fd0f32277a43bc89d1b92051443b90a71e2a425243bd04d113a21da96cd2d915414d8634b8ac2a6bf3964559535d8d2e2b229adc5c918914d06834935b26820bfc50e535b949a2a244f089ff14360d0c06c8ceca6830bfc84190412196280c7b280d9119a4c3642987f30a7a388465952bf9d1649c679d8764927b24f467f8094a4af1a6453a51d78d3228e28ced1b5263a0c2283cca3b15062a2484a8a2315020b848ce5041a682271273bcacd142e2b3c5248a31076e0e6c6aa4b078a3a2c1c3994cbd81d2286a60bc51d17792ca628e8b290e652ee621292709057075c2ca863889cb139400d47c98af62ee2263c4bf07d60fa40c4829700f1070679b8c830c2e184c1f981c1098e1f244158448825f22d40978b531155235e1468df082f71ad44fc417382e605ec30b45e1812e2ea20bfc5f323ae240a095c0f106da25447ba812b0bc2235c219870902fe0c2a2f0c5e1197904ae95f836d0b2233540d48c1718f604aa697c0f120f132ae2dd925697e732ac58a46338c6639dc9ae4633a6b618cc8168aad17e62d7c440884f10a62b2c549812d12de2a0c8208ac90f023aac5a98d050b920c544558bbd0c2e068c46246338c661d7452e4bf39a5e28541b6930d1a5e18cc9ad8a93155a4d74541935f156e2b243b28bf31c014d7e9ad8d2f26ba2a0c50a91ad14e22a4c20b90d919054d7650a8cef86da33ba697cd2f1cef3dcc56582eb219934be3198a5d15924d6c3ae8aad15262a0c7008bf3156e105c79d8a7097e718cc3ae90d915064d6c8168aad15922a4c79d8b7b10ba220469743c18bd61724700884f16be214c5a98881119a1d4445584f50e8a2e9c1e0463397e62972023c5eb109e2d7c4298b53177a22046828d3b1156011a2f0c36d0b0a39dc2f0863319a94d6e02e920b23214d6622e90169fa7008c22e885e964b3f4c1e2868b087e0ca4592535787560f9a408c0f1102134c61b88e790eb60b442c68f89013e34c2220c4411d814d562bb8cd70e7a0dc43b2535398660f547e244b9a00612e29a8ce6b0d110876917821d00ee47120bac35f02e945ce8b98a1e987728a461d8a2489d713ac5f7417582ea30cc149821ca69f1174342534d8c363284644532194aa298c52d85b726414d2e5658ad114ee343c55e533d95662a2455389e1267a28d29a4c9f30d5a2aa29a3c3b71e49207e6248535103e275a9a2c9cb140a0d0c4f45343938a27849a0c0671391331e6638c9ea4f749ec528533f94a23fa64e58a051fd2295299ec2d900813d5e2d3851f1ead45ce8b98a04a517482c904836b251538664ec8a9f15563864509533b846e1fa23dcc7b902754ce64f885f313fd3a5674a89c2981f303c55a533794d2147c532533593e2147c4f65333944a14945135095a12a2a22998ca9d14d21ab44f8532f941a147c504532d94864b8e4f386ad1471032e0658094a47328749718a3aa18310ec5bb411d949a0b6c50d4043823a010a797cb091891096612c8a9c9113222452d44eb8b02115c79784eb202d3eb60eb875f07e111ae23582ff13cd374e39083dd0e3911ae4f18347067637346e5833508d61d7c6e9446b93c611ac6e9c9ff00ce279a2fec07700e6178a235c9c303ae40542fe801b0a1611ac2da89e313fa374c1f583b513fe279c66c89f1118e2d4c481875113de17948804dd393fa270c0eb90150bfa006c285846b0b6a0e540358dd3076a0f3c4ff92392091374e0c789c303ae43022fec9c308d6075c1e283eb0bfa0fba235c1d7202a278c235801b078a045c1f583ef052a374c2ca89510c9a05326e9c1d71b163eb2235c9fd03ae23d44c1850b2656190431e89eb0afe162c2f289ef1ba627b44f889ff0b7e11ac43588cd11b616bc2d687450e82240c455849f033e)) (q (ReplayFast.packedGroup 6 0x2a1428f8acd03ee1b8c3808bef22322a520fbcf1515ed077e22b868b17de0af463984e50d72048c3f886690cce15c41968303084a06c406540c5815a2a14524892912e62b1c4db81df15821b945668aa303c6147c52f83c9142e07dc16d839b119a234461b8c8f1ed21f1c51885f5076a192432583571e320cb43b580fb01890f261b18f3883bf02b452481df0d161a1457182210dc628c457b82e1076e23646568785066a3ce40fbcacd03c642220efc0ad150a292440d81f7159a2a8c0f183c914620edc25e8f39142e42241cd9347119a231c55787f316a632bc481895d13ba2a542f2857f03be3f0a25ec335097a27741b78a5e897b0f245518acd150a04b46ab88cf08ae11747fe8a1687932b3454292fb1fbe0d741a8907513ba285c06c8c5a815b2b1c35e8a7325861a643598ac113f60f2425e8771015a13a482b86b90ccd12f65248a31076e401421d8a95097a2a8a802ca49076e0b8454a868b0d0a401411086e3195a2bdc19a88db11b23ce43ff8785142e367c4ee86b9159a19a46709089042203947d78dc487932b1c35e8a732586292435989fb159a2a8c1e48573155e37142f484fb19623cf443f8a1716a63ce44ae913487931a6456086b313f607dc5518acd103642e42b6856b08ba3f0c30081b1036e2abc06583c9012a28c49a38a16a17342e47e7927ea17302747ebd359109907de104823703ee19a235ec6bd152a15d474e8ad31cef0e146838fd717dd1af65518acd14922b1c2a88e771d3a10c42c785870cd6355c6e286bd158249b434d88d913f61e1410990888d7b2fdc35c87530d7a3a742c3843125261dc434389c105fe090c27280f32057010c7dcc121019539de55185f3159a29245638ab915a6094c3638a5f1fbe28c473b9119013216d46e2842d0b0e151a76dc58b0a923b6c07240ad95821acc056868a8a2f145c26e85ff0ad10f2634c86b315820f244fd4b3f8afe394a417cab109f62b220a3c52f028d106634784188ac7154485c41658622158a092c2e1167d02be86d80ae81d7436c417409581d60252090c165012903e6090809481c3038404a40e581ca0252071c0e30129008601080f8803f007c0924127803e049a783c9cf13a6327c4ef4ced93e216fc4f64cbd983a295262dcaa3150a2b345b6cf07193d2ba634f89f890b70d8c9ab47f581de176c5b6417f809e2ba2073c7530da61b1407388770eda32f43fa817f15862a945438a9715a2462c2f9890b11b61f848768a750c230374530417f82fe18cc8d38a6314b61b9452a8a53183a17cc666417f82fe164c06e8f99140a29445318a1f139629545298c1d11fd05fe0bf8e4b1f321d743088a8315024c1453d461199da184473289e1139a276445789d28c2333b40a28a550b7e18443a08a1b119a214c8e746118b7e17cc9198f1501b23ac43a6417f828a184442d817f0eba4dba308ca891502184453c417f90b605fc62d8ced9516274491980d91415316e1da814526da0dc40ea83eb072a1d0c46687f30fc248e485c83b70be6289a0bfc85b21f205fc62d485b828a2b145538a990b7e216a0bfcced13a227344ec817f13a533b606c923326e1316e62d8a1a930b45cc99f485b943628d453b89e1239e110c42d47f58fea22743278dc90eca392c52e8ced0e82233446388d10fc22d4c442902b130a431465891f28feb0dc43fa4ced9b922274496897714322a1c5588a971f7247ec51947f5913a33b47329167150e1fd46a989dea2cf39949ba87411aa6231c4ec89d313a227845a9926c99db372444e8145025a459c3a088c716a633b45418a8919a62a028b3d16716123ee2676cdc9119a4c9c4298f05248932f63b6887701ce1b4c9058cbd19da46e25d9cbb313c146e650c8aa5150e2ac44ef85a7109e2d4c6fcce511f7133b643b86c50da6039c3b68cbd113a482c3a088cd11a2214c4428ced06e232d487d8df914362a9c4f085a7156537e65d99373190e03647588cab141d33b644e874111a222143b28a5d171e43ec52b9321149d32f643b876d0da60b0c99183352416039c99f476d90ee039c3a986d325de32f4905857701ea3e642eb93550bb61e543b68ec90c023e7265ec8771ee621dc97780e70ea61b6436986c526ee4dac2ed85890a923e640669173237232f46fc8ced26de14945055377a5de1b4c36291b926eb4dd45658abf154229c45498aad1df635b46ad53759b924dd49b985bb1ab6231c4688b53110a184c27d8a6f19a629da867d0cf11c14dd654d8aab14d62a344578ab2a6e72a849b8ca9f0d3229a29b7ca5326db3d4c86288db0fc242e243bd36f10ed4d065068067147d21de07386d320d2039c3698877142a284c34d89e290ef03a443b86d30d8a4db4036934126ea4dc44ed937315414dd654f937313b14dc636986c500ce4dd49b84e219c4214ea9bac51f147d4dc6372806d26e20d6c4e58a5526e703649195371996a479c6e4889d1e2a1d329a0c0e70da6420a732c63313b52ece4e689d50aca3992178c0cd190d03a643b80e70da61b145658ad114362a9c0749341151216fc5d98741119a214c64380d913c216142cb82f097672a9c56885bf14ee286c5628acb0e8223344688853110a4dc45598bb31962169c2f28e5313c14dc62068a62a68314bc50d80e914ee1b4c56586c526821cf42c492df18294d061ad8a6281d3) (ReplayFast.packedGroup 6 0xebc52186f11c9e1ab44f343af967a280c0c78a3b02b60ebc33444b9831e28ec220853d19e6102c3338a4287bf063c51d8b3d1406036422088530fe614f4679840b1486056c33583afa2ce28720c7ca3707be063c22082e314962ebc523805f148212e41b88bc51726293451c8a3d075e13ec303877110fe1b8c5a98c6c89732ebc17184b900be0f7c02892610b1a10c4241848708aa438202fc58900bd2ebe17184b907be27240c78a030eb6056c438921f0e6e1ce466b8a1d245a162419a8a3d20fa08845208c711002210c57e8a3e8973290c25c8a4710e2487c97144b994960f7c0c782e3175e0dc439e8bc50b1215dc5268a3900a612e411e83ae975f290c35389e687bf0f7c79d8a3687bf3dcc51b8de50eb649820c7c18f07be3dcc315d1ad02550f7e1ef8367146d0f7e1718bc514721c4c52383df148213ec4e4818f143a110431589e716b615dc51e8a4d0c0e17ac441887f0fc22d4c6de87159abe31b2315c2e3178a1c4c51c86b3148d0f7e2c48bae831f0b8c1aa8713178a063c1ef854320810f7e1718355178a0f7c029818f0e260c241858299172e15dc2a0862b18f23f1461993531b6518ae14c821908663e8451b43df86aa2f147b985911bd634bc38a895105323dd466a807907be0ec20c7c18f0b222ff20c7c2e306aa2f1451c8713148e0c44220898f129642e42c48577148228f40c785410a9a02543a38fcf173637bc0c98a4d0bd632c443f8b530c560c5445582a09f9f0ca496882e3240e116c24a474786aa0cac59781b31bdd15061aa82431f9d063e1718355178a28e43898a470b12290427d8577147a11042a08309072a063c51f8a4b0bce184c44087850e8e333c4ce50b985c60d545e2871320832d6c9304fcf86562cbc77ec1b3024d22ce7e786c28883110482288b2975f21f451b48b39dfa28ec5d78441948222cc52543af943a41f451e8a410bd62724480898f1296280c4da8339075e31b446d88d911be1ffc3f08785110a07b42af88e708810ebe17186e30d0a1a1c21d8221075d40160f88216811f14e404781389dfb292c2df8a3e981b2d5450189c901b2154450e89b5020a280c19c8a3905c62e744f3932d1777012c98a87fa8bf317e45dd42e3a00a28ec51f90c505c628da584cc4b161249b2171cefd181a1bfc1719005147642e42c982c310fa03742068a4b2082293285ccc0d148a42e41b8869b13cd42e68028a3b1dfa27245208c0d05c628fc5228cb5149a28f46e48ef724d93bf651b91a721722902606c2e3200a28fc51d8901131e252c5238efd149616fc606812d00da4744526896101722362606cc0d05c643e47cf8a36a1f328748028a3b139228fc52585bf05c63bf451e87af21f132463ac82a285c70b8c51b40898b6e32c4441888110a61e14431808885c728e48028a3b147e147c1718a451922291c0ad8a4b143a16fc8dc82c3234e28f483e84430aba21745af91ef190546e61718c91148e056c8028a3f14761d6c52090b913922cf439c8a03136a0cd42448040a2cf07e465950e199362fda802ca45200a279c870869b148d43e65018b3d146d4386522900513ce28dc3ad86a1168628e2868c5911ebd40168028371146d401639c90050eb628da822c75d146d40165e28a471923475c5224c0d82b628da57fc5bb11f7179c648807085c741141718a37243e21c460647db8aee482c5ad921f22e61f6a171ca3705c62874522835b14861a3c59d8a4685c7291451f8a4d11f6290c51d89c905c62bfc8709005146d2bfe1888a450a3e190c8628afe934326846595005912e0d9c51e803121f228e257fd16714050b8e1888a410b6e17a451b8a450a3e190c480898f12962bfc6c1879d11561e341718a4b11062334682900521a2459e4da91fe95ff17a42db851f11b6236446f82e310c62bfc44287c3058247b45ba816091f728ec52288fb146d44d62f385bf1986007247dca3f14860dcc5269135147243e451e858511f6438289ad1d121c143e62f98c99218b16fc52550b986e62cec5228a471e5628ec5268a3f0dca17a43a688db11b2214c3c288630112292a82bc1d706b20fba6b3cb531b0505de2c08b5b00a22e3c65b8457028618a458640899202147c2db85370e8a05dc29a87410952263c1468c53187a1efc2d683f50111133e20e8d6709fd022628f85af0b5a133c0b0808909193bf682b8a411dfa28f42f98a4ca0af17a452650058b7e147c1758901131e1d143a086cd1f0205dc0b68537109e20841608a4d0be617a451e889714813ff648983ab221d3b1e30081191d8d3d6e06680ca9da7090c0214e698e6622dc3c285d1165212a43a04d57933a1d0262dc5f10332185a5bac5f11da502e65af80b9190d2b8e1ae858303591fc651586a3145d17d646688c70ffe2d4c57b823118fd07de6288f5b221103162ba8e9c815b2b3c5248ac7015a2a140628ab925862b4c12981f7152a17d45188fdf14bd17d617083b7154637cc481865111b21e147618acc83ef115c5f78ae50fd2077c3718a3104422abc17083b715ee32b446d88df0ffe221463f80fb17f615c44ee85e502662dd430b41df88ae15ec81a40c5818a2b1c4fd869b15821acc53980ad20962a145248acd1546078c0fb8a3103be2a5452f834f236a17d437186851382115422880b10d7b3f5473445f58a3e12f678a890a83ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c29a884f16be214c5a98881119a2ecc3a28741051a2edc747ce8f13fd2ede5ba85e9196225bc4928bb6a05316044f88aa10d6629a27cec017011120e62f485ad1ece32c425383f5098a20e2459c4fb1ecd0a1e2be8a9b0afa27cc2c289d50aee29f44598a0f163a0d0c1438088916715dc2be8a7d0a3e2ab47ce85510d8e309c36486cb0d8a258c48c89a715663d342c2858106aa18bc044902911662aac6d88c6701f208543338f1508521e743a7807902ce380a459c3551c82199c991821520d62c941548b9b08da048c459502986aa2ab455986e30dca2aac9a78685264603e422f91169f3b15f42bb8f4d0b0a160452b8a9b0e8223344298a7d0a3e48cc29a8af3019a2c74205877f1eef199c1d587529e9b15f42bb87b09dc30e543bf4ec98c9e1cc46db869125f90bde1d08ee105ed05ee1ac817b15263a6e6018e5509ce31bc71b417b954229c43198ac702f618cc56383590a4a3a6c46d9289157e3c9c1da890315953a6e3f0855b0aae03ec5ca9028821f0c2c10a810f0611384606f800d238d3456218858d090e120c26e90e097f7236c5298a63111b223452a4bd7820a10ec593ce9b18fd188e15c8bd70e4110fe5fd8583087d17d65508e650b4e285221bcd6b0afa17d466b84370c4617642ed8b271f3a0a147a6854a886f17d46b58e110f2a3b24201843700ea345485785d703c23f0c40d85f519ae1d748dc4ec999ae1d742be8b0d0bfe405c84d45f599ae15f46b585f5161a15b430086230f2a2e5c76445f58afa21f484d857d0e7a44a422f85f51c221e5421b8303012a12d44bc8f768beb15f45cb887d0b6a188c59380fb0112298c50f8a610bea43d26b5c05d1ad546e60448a6300ce228a6b5c57d1ee235ac3ae91829ad735ac2be8f71230702248698a62a2f717143c7513380f23abc31b84b50a8d422e15f908aa1f345ec23150c5839e006a70fd197138a0cf45004241a45a387c04f809b0482499c91e84031c7d387e70f922c881f16fc20750b993a6036453d48a39422228c50a504582363cfc5fd8950a08315f42064ff1a19a02248c7806711471a9c4f142659146242a0ecc26503b13f562df80b890230da44084fcf889e460a475c60111d51c261a987089ca703940a94ca5889e108c95141978b06013c94f8ca50396394c6e1801a82e7179c2dd88b7116a22fc3c28781110a1d1414688630a4a156c0b98617227a219c2d78197017e314c1c18ff09eeb1d7c16885130e4d361e2e28d869ed73abc7a84c758b7e1eea009cc75269e03e4344824500252d5e3998b5712153d761aa87129bd70b3c7574d298ebe39ac6948dea9e631d7c2ff86011bd739ac00d82c90e3d36ce1038d188a0b0d742824d578ada10fe2b48119087d045622e845f0229338e73587208a0b046c5ca43cf9f420f3c2824cd58b2a362a662c5fb1eb931be1e183c5003530367ea896497fb1d7c7d083eb07d207545d7c2cf00f12cde2f48dd08fef23344638bcb16a61ccc3a88aa30bd22aba32cca231d86289a251c57308be15a213ac8b50f0222dc431852504ea3b7400784a28a6712ec21b4441931a0caa0e1c19903850b8e2bf8ae683db0cec16c81a4831f075c3af88a8826f1964299408983da29340c78a4b08820b8c1d7899d0e82234444288cd026e2874044806d139228ec520819b0b022cdc51e42e385c629323eccb7b11010b8e5258089026e287403689c9075e063c51d8441131e252c0f68a410336160451e903b16f617ac78a885d11020c544558f311d260a820cdccc50e6d022609b8a1d05c602242be819a8e2b0d7c45840899482292c51f83af148e293451c818f147617a404442e3949a28e41d78a47031e28ec22082e3147a07b452085eb1962220c43f87e116a61c5479b41eda08a04dc50e8b55146d066e2068a36826f28dc09b8bfd172104de0c78a3b175e27243fb8a3d20fa0c4481d844105c619c44c7894b140626d406c83391896213c42c8af90f021ef41158c7103da066c09c8137196607943c6824f0fb12ff65d787f720fa28f451b83af031e28ec220875d149629345208eab10ba1e145bd8d568fef28dc5d783af05c61fdc0a1c581171e115c3ae814317a601423fbc7f7148628e41d786a5148d1fde52582e3146e0b0c5208bfd149a303434286e30fee2ea451f86c519551fde1718c0d0d16088434286e3146e2ff41b88a4d175e0ebc1618bdf1482291c51c84fb13920c440c78a3b0882280c4da80d9067232b449c83b5072a3dac0fc931319660f9c3fb81bb19c5303651b82e317fa2ebc1d782c317be29044e48311031e28ec22e8b2303f2084c50189b50672010451f4bfd946e0b0c1d782e3175e49845efccb50a320dc40284baf949628dc5d78a43075e291c1b9818f1476110479d8003147231bc51e4baf875e291c0c78a3b088228dc8d38f3b06e6290451c800309f6293451e89a196f6220430343af946e34345d7818f075e160481d84410b32272451d8a37167a280c62488590456056c90f89a114392ebe0c783af0b0240ec22085991392164c51d82e3146e2cf45018c4910a623343ad8a4b263e1b1489943af831e0ebc2cb8585146e12e63ad8bde87bf0dcc59d43af946e0ebc2be8a3d0eb20b8c190818f181a28ea1d7c9c9147228dc1ef88cd031e28ec1718b3d140603643ad8a4b22661b1425c88590456) (q (ReplayFast.packedGroup 6 0x1abc29e87330d2e29dc06686b1158a27fc83d8ae520b92f663238b4b85ce1e8a4bccdb90e8a2b42469d0df21aa0cb23aac755149921de14c818b00f10c362cc855882ef023c18691ad02ee0c0470a8bfb0fc219665298f53246911d67aa874c87bf09644eb8a2b1a8a2a3a186c3010252426a180c24706010c0e34786c720361d02180c12906ce32d439e8599060248a40a2830307be0aa45ec8b9a860737248a5808f244a32243f088db214d0c061b3873d0b3232d4094830111b6214c3f083030dc61bec23a8dc9061911d66378d40861b22740a288db0fc2023c704830d019a423c1ca8c8f26c50c3644e814511b21e1446d88530a6e4aa45438a7b003a29fa181c3670e7a166465a86850d0e10ec65c90fd019a05146e4889d0aae14dc53c430186ce1cf42cc8cb5011e0c0437186850d0e10ec23a84771972378487e80cd1b9222743a8808926160edc3dd8a24860337243a6808e848f164c43e41298252091c1b391b5060221dc3348667042a10bc2128fa123de01e2180c367236a1cf4180885f08a211d48f9430186ce390410a8e810e7a0c043338de108ee48fc64d430186ce46d421784251f4201e498e877e85731d748f642478252022417f8ee9054507264da90dc830f214476141298252460a0b2c067011104a670a8b4b00a2023c63481290a322984528889d1b92051478a8960825338546348b4b26d2023c094820d0cd225e43a984e520fe0724469820d0cd21b1433580230112479c80e93650d72179434389610442236c46c87ff0f0a29840b28658825338547e38089169601442c98f9d18d2479c047885f0876114422b8455028a061c123830d0252085403c812100361bf415c92010d8a294c5308cbd1f8e1d0490688c6848f0c0c98e87530cd104a69b480cb01f604a404d82470d0e1b8c69e88db0ffe383c50f4187828a023c1ca83011d8a19ac334901d0d8a1d4c0c393650bca35549b14f9d8a1a3a4621784869c2b2eac96d8b9698d32d2c9b4808f01123f1c4f48a1f14b63a4470a4b4ba35a460a469c85f0d161a1435c917c8ab3320c2058613234a3cda1d7c8df110a236c3f0885319062eb427c83f3161647d423440e9909a3ee2047cc69075e2d2c074866903f2023c08189ff15a24d7c2ac8a1b11a627841a18f9c91a73cec5314559811e0ebc6348b4b02062a240748667084a10bc334821500f2083498e8ad126be102c5f2853510a623343a28395211e298a074c08f075e31a45a5810315122acc36280e9257e2b449af8be500a227844698519119a234454c8dc910a61f84442935b204e454c50d840b175615643b24b4ba4c22d2c50d5261875e023c5318d0d02b647447cf858d146a278454c8a8926be491e6e487aea10f10c47804c6998d2421a8c2d135154d31a655e89ff14c62cf43538aca983712dc23f4bd99972031a1efc367078a0f7c6f7918487bf0d9c1978db1197207c42c68c6907a62f621d7c08f13fe0ebc1ef92471436298c9308c1aa30b049c8c24ef986ce1c4c53b8acb157a2a6477c8ad0a4c30d9c39e859d25ea333a923c2eb210d491616980772401421e047908687bf023c92283df0256421a1efca63075e023c1ef5245875e023c7858a6307bf0f7c91ccea315122a6453b8ab315962b449af934b16f6220491d51fb95a21bfc5448a99137e24c44bd8ac5154e01c47ea885ca3db0bfc0444ef98d8e4b7a747c0f1021d0ebe8f68a631d1e3be41d74e8f9d1e29da8f9c6670db21d4c7d091efa63a423a8f6cad114c60d6c0ad91df850e1cf28ebc39b1271473e42988cd238f33640444839993e20e46435189819a1dfa60cc35b17251d5666c8a1a811f1d5456592f10eaa2b2c596918914ee27fc04786a11589023e4ff918914ee165c4f0804b0afa3a8c54c8a890eaa2b2c0758a1b183203641a1922d1c7a102c0478105146a056c53151b98686233c0444755a3121d5453b5189a5f20a8a774c75d05fd3b4e8c48ab49a2b1d745ce4103968649c45a18bc50eca0dc40288d1481ff040c07f8af09bc30d6c774924708a231bc86f832b065a3b4c00d455986b6184c2768ee9248e10ec6378de10ab13c6e78d8f36a3170dcc001506b8eca1cda814c5eb0c0e185c3818f05119a3d92770c5b724f130f62dd87410bd2477a5dbc58910f913168c58ac288df0e6c6574287850e40a220fc6b313e10a1e1438f4d0aee15f42c28581098a107c4f0856513b6273c65888831102214c3c28c870e8a03341ca877f2685107e2bb85810b0a15f47a68287098a41ac20f8acb150617a45db8853190e17d4066877f072a327c468888508de184a5dbc883119a236c3a28741051a2eda20fc5770b0216142be8f4d050e1314835841f0eab1acc4ff441f89f617a47b388831102214c3c288630e8a1d0400e828d0d92107c3599334883f0e5401785af0b5a05b41fa87551336107a3aac5a7190e03343bf86b313c513165388a7713d64cdc53289cd098a1d54441888110a61e142d38c870e8a281c41cc0cd1dc11d563aa88530b4e321c50380cd0efe0e5464f88c710421a9c41c475590d6233400e8838898b41ac4a98a711baa24244cb8a77266e29944e68535109e2d7c4298b53104222044668d05058216b43098b750e8a1d0425684c50e060a3462987550f7e30f4701848d001e0582835d06b1506438635989eca0d7) (ReplayFast.packedGroup 6 0xe6c3a288e7101e1f9a3f1c4fd1545078e3c2843d09fa304c49486ff150a38ac3f187bf1a022b3c0f1839b0e8a31444078bb105b6018c72f82fd0a62034c3e08867099a0e3a609c1e30f0a1bfc62886c711ce0e6c3a2880f18ba3a6454480630fcf397c0b78c13054a079c61f87e69cbf00b43c28c510d8e0e6c3a284ab11ce10f440782db0ef21e4c33787c50faa1fac4338205054a030c72f4e9998ba00b43c28c510d8e0e6c3a284ab11ce10f44078bb105b6340471587930f7e1f8c3ea82a50f820be41a28205001a397e0f390be8f831e14680839b0e8a314440782db0a62034c4338163033e1f0262ec78507361d1462884ab11ce10f44078bb105b6345c17e8347005605e43bc87930f8a1eac3f58e110a62034c43387c1154e13361dc83bb099a4b2a3e0d10917ce1f0426641e38f0a0e6c27e86ff0e8a314425588e7087a203c5d882db193e17140f18a89121a255c3bc87930f1e1eac3f580631086345c17e83471c21210e3c2839b0e8a171462884ab087a203c16d884318b93916781910899db2a8464f8a82854b0e6c16d838f18260a947814c5d8cde219a62bc5b50f2a078a578c3e920324aca4bcc97312522bc2474c2d106ae09c2421c5a91bee079c609466f85163f2412a44fd8c2a13f4025878507362af462889790d8e4bc4565461580961e141cd8aa7193e2a2227ec4fd00961e141cd8aa712f2327c2c48a8889fb2ec43c2873d066a19bc628404b809618543ae827309fa16248ed461589fa09cc025858917621e1452e8c510d8e1b1452c86151c8913f602592f104e506761758e1f13ca0ce44e1404b89fa23a452b875b1232258c139880f17620e6c0ad8b4321a2335c5148a6b13aa2a3469f83b7020a0ce48848d9f1656315c0ae81e7100207e45e788431d42248c0ce89f30ede012c3e191c9027523a627e88e9091213f4474839b17620b6c17e802b0c9e1e143a28c510956362459c86ff087a203c0b48f1d076e24d652a815b144d23a63c2839b16722a743c28c5107361d142558d89167213f4139843d0732245452a87930ef21d6c3f587ab11d207e41008ea113e123a6297880f17620e6c16d8d1705fa384419c8343126913f63c2839b09fa42845568b3915411f06043816289fb1e141cd87451f621e141cd874518a212ac36282730a5e10f45d882db09fa1f04555891915522ab408188e7018229ac9aa8669151a07e417e8179115e21ca3e0c4fd0f0a0e6c1398b390f82040c9b947c18f0a0e6c59c8a9c89fb1e141cd827309fa2ce454e839b0f0a2ce4550827307362ec43c28c510d8a19a40fc8d17066a2e4c16d82fd0056040c3a285cf167212ac297843d101e239c79687790fc61eac70883430672199c2158e0b144e08f44f844fd8f0a31443628bb107362aa43348f2b03f2275468b8343067227cc9318a2884e71e141398cbd19b109ce3c288e904e62ec41cd875d09fa469c62e833506e20d6c59581f919da1f0433582a31646008c9814ced87360b6c17c8b2b05d623bc72f90f098bb1d7439c47c18f0a327c53f44fd8eba2ec48d3839b05b642e43e082f884e72ec43c2839b05b613f453d8a5511d21d748d389d308de09cc49aca271c9627c2474c89d19b113f64748bb10f0a0e6c175893514a229fc62e815b14464d1c53e91a7139e0ce427e4c5d8e8a420c68a889c926b1e141cd8c9e91d31e141cd88e91502327c54f48e98f0a0b6c347864310ce051485d88e915421a5499a8e791e9a3362474c7850a3e2a0c66c851f028a2ec41cd82eb113a3d3473c90f119da469c68b8343139d10f64c98e99133610f44db80a5014e24d43ad88e902b6335c868898b133e25fc4df810518ba0492750ce7906e20b442c8858d245524d621e89b71d32266c3c28935131626cc74c899b087a26dc5d8878518a21b1436389ab1c8a0cdc19c89831ee625fa49ac39b004e269c59c89a291d31d6c4df89350182392c73c898b0b2223a249ac75b004e262c6f288e9867225fa21ecbb107360b6c21e80cd00b6015c03e807f00b201ec7508b0305fa07f449a88e9101e1e1462887450cae219c4d185a91bee1f9c767443d9762016c02b807d00fe016403d8ea11606458c4c18e9913361e141cd89a31672269c21e8335068e264c4bf81d70b16366c3548996887b0e6c3c289a31672269c5d8805b00ae01f403f805900f63a845818e9913360b6c5958ec510ce149421e899e9d8b195c6284ea19d42268a21ec43d0f293a863c28c511d32266c3628ea10b76269c76289b317ee1abc4cb4ec59d8a0d1419d83471306262c4c9897f05a21d7c82b8da318dd3b165d88e459c8a2caa74cc78519b216fc4d14e15a34e264a6f0cfdf135d095632b82549b7310c42c3854a87ef0fdc74c4d4185921d7c0eb8fad07de01ac7ec40b995122b442df89bf126225ec29e86ff017134f662e8c7098f7487c0474c69811e27fc1a28ace97f728d419f89fe8a7b2b2c29e86a3159d14f655e8bfb23d214f43628bf6983715d463d813d0a962504028809500f2113c60d453d957a2b445fd8acb0d8a298c567935f0a7a233435889ff17521d5229ecbcb0a7a31a2660ca770d5e2b2a5fdcabd14c62b2c5598bfb15a22b3c8ea8c698e661a5c3588ac513fe2b7c7ef905c97f736e45688a63159e2b2c660853d881614f421891e28a7b2f2c4298a89204e))) (q (q (ReplayFast.packedGroup 6 0x78c0618019017600b421e880f0f0a0e6c6288745051612ac0ae80552212079c0b8878518a20e6c3a284ab01760a2c016843d0f1e13f44b982db0cde210c043886680ab02ec016878518a20e6c3a284ab051610f400c80c302ba1de440587ab09fa04b45d882db076e0154337834b05f2219c298914882bb13f40f18ac7101e2ec41cd82db05d6059c2e7816f1afa2abc1c783350ebe075c1da9280818700644078bb10f0a0e6c16d82eb0e8a057406185cf0b8a05bc6be84cd071e11ac1da82d101be1dcc54d40c38f0a31441cd8745095602ec145802d087a203c16d87790f261f143f58193018209343378867040a0a94043800d03ce0e341c883bb02c5021e05d878518a20a2c1cd8745095610f401687930fd61de43e2880f05b63b3c0618163010e067c7224205800e0204004896316724b920c9c0bb005a1e14628839b0e8a12ac145843d0ef21f14629815d0032203c16d82eb0c1a1d7c0eb84cd0cde1bac433846b11520ed48848be703ce030c2d4887302c60204733415d83c625bc03182a5154100660f184fd17620e6c16d8019158e25bc4ed8063054a0d1c208815c80331e141cd80190326030412682051672258c15242058f0a0e6c3a2889d0a5e2ec44e9834702bb05743c28c5107361d1425580bb051600b40f1843d101e2ec416d83471afe1de43c9887302d21f143f58c4f03fa3b3c45a816316a62baa0c9c78509fa00641cd8dc50e89006605d84fd0f2a006410084891571006627e879513ba0a0c17589fb003228c419c819280331d7c1ab801883271e5427e89dd17620e6c16d82f901b205746bf89730506183405d802d087a203c3c28a311a7e0edc88481e704fe064c3a485c30f1e21cc3e9876f0b52081432288668b871e141cd82db087a13f405d82830f2a2ec44ee8d7f02ba203c5188d3f076e44240f3827f03261d242e18aa2832727ec16889730ebe07e43628e4f1eea014c135891703261e9c366866915711e9e01687790f1e19bc3e2876f10ce14ac0b1479585062ec43c2839b0e8a13343ca87a59afa1baa3cac75f05d60cd4855801908d51bae16d843d017600b43c2839b0e8a3144255866f10ce0a2c3c987eb0c1a203c5d882f90a6221cc15285a900123b3a266c0bb0f0a3144145839b0e8a12ac01681e3087a2ec48b183451afa05a2152c0bb0f0a3144145839b0e8a12ac016843d108645ea141c50b0ebe1e1462886c50de61c7212ac14d02a216544a8417983ae00547d6401985a231bc1f78af1039e3dd400c8053243500562858da30e4a3694035801481772ec416d839b05fa00ac0f1843d0f0a31443a284ab02f20a94327816917620b6c1cd82fd0f0a1d140bc8c511a2e13f440782831e3a0e440cf80b7017616fc91181630f86202412a8acf076e133212acbb105b60e6c3c28745101e3c7405d92230b9214bc1da82551a2e0bac1a2846b01be3c1c29783b50dd61ddc65e46eb8a5e227206fc2eb068a11ac19d879481772ec416d839b05fa203c3c28c5105060e4405b81591e3a067c1da82a50e8a05e43628255019a345c17580bb068a0cec1a3846b01be1e943df816316721bac3caca29143e063c85546eb8dd6273c528889d0eef0b443b9c75f20ad1bae3348667041210ac0659111008627544e586f50ebe0aba05dcbb105b60e6c17e880f0f0a31441418391016e3c743a281791a2e13f45678a85076e02ec06f87a7100e133602a834a817709543c28c510d8a0a9427e8bf705b6203c78e8acf14be0edc51883b917620e6c17e8283072202dc0ac819f0176033468b8335087a04b41a1805313f623a47e682090cce486c560842b10ce192c32489790196130c021801a81770a945d882db07360bf43c2874502f2314468b81e309fa10f44078531017613341418f1d0722067c2d481630f861ea406f8347154513363278179095600ac0b442a597620b6c1cd82fd0f0a1d140bc85b518a212ac12a80cd0056345c27e843d101e0a9429880bb099a037c1a3833902620d0c4b98acf15722a1451889fb07323f345608773071e380c3758dc50f2a47023b9c5a9154513363c2839b0e8a3144255843d101e0b6c3d287ab0f7e1de41cc82831e3a2af41c883bb0b52058a152cbb105b60e6c17e87850e8a05e462884ab0056345c27e843d10ce0a941a380cf12e62ae44379130854b0b6c433878518a22ec41cd82fd0e8a05e425582550056345c0f184fd087a203c17582a51572259c55e8169068a42341418f1d08d63f341c88ab5016e192c32487730eee1f143d587eb099a327c06f42a58f0a0e6c3a2817918a212ac015843d101e0b6c1cc82f50ef21e4c3e287ab0fd6384476785bf0f8109560f1839b1762345c27e8ac7068e276c19d8a2f14ba0b6c17e87850e8a16d4066825507361e140f18cec84ab15242c785790b1605ee816817a83c713f421e880f17621e141cd82db18a21d1447386c509561b1c0f1852f0fc6171412a8d1705fa00ac0668b010ef21e4c3d587eb1c220d1c0988973159e2ae46e28bf718ae29cc54a8525016a3c6459042558fc6203c3c2839b09fa1bfc473874518a212ac21e85c5005a1e4c3f582a50b521f5416d82eb10ce095412686b120951f8e0f1852f0f0a0e6c3a28c510956239c21e8bb105d61f8c62e802d0fce09341a282ff1afa183443947e78fc631743c28c510d8e) (ReplayFast.packedGroup 6 0x170a27bc9bb0d2e26cc27b821b13060b4403f807d00f6016c02b8059116e01544c38b590d222c0a30dc05516dd1716027836f03ae414c74281b503663dac165915e8b870dbc49b443d83ae0d5c2ca9053009e366c8e181171f3a01e40c5818d260e006c2838dc3105504ee09d89871376263c061843d16dd04ee10d89830276264c02289970d3a37821a8c351047a26347e245198bce268a27bc0c30e6504ee4bf821b1306030c05280a7027626ac6ba80cd17a104ee4bf80c3014a029c27b80fb17c204ea27bc21b130601fc03e807b00b6015c02c8fbf0d22222a266c3511e71030e4c980c3136613344c3833b09ee262a266c21b1306030c4d986a313560e3610983351c81030e4dd838d130e0cec4c5834712fe13344d389bf0186170c4cd85c9131e0e6c28c40c3899a269c1c68987137e029c055861b1102030c4c745c38bca17ac75a4519814e02ac7658744871b086c4c182d1066a14644bf834113160e344d7823d128a30cc7be8052871b13344dd89a7071a13344d383350436260c89e88810f0a1a443a289ab072a2d1a28cc21b130601144cb85c31f421aa428c89ab0426443a2e1c21b130601144cb80750a33086c4c186a9135624ac5d444cd8436260c266898b06760d044c3897f1326075c28c82d10ebe063c10e83b5072a3e8428889bb137e14c431e85e5036e355493483cc8a6316d425f8ce71ed1146610d8983008a265c35789b2899b13344bf8347130e264c28c821b130601fc03e807b00b6015c02c82d10ebe14c42d4888b0d2226ac1098bf9207d16a637b89448a63086c4c182d11a06265c029869d186a26ba266c993099a14664d984f78436260c34b8de0899b0cd44c9821b13060a0e168875f050512c60788f43041e3eba10dc07b00fa016403f805700b6086c44584b10d3e26da258c4b1136601ec03e805900fe015c02d821b0d36222a258c99300f601f402c807f00ae016c10d888b0962261c26686a1132d133603d807d00b201fc02b805b0436222c05280a723a23e7c0ad897f232e267c4c58105044a34f2258cb3d1325101628f8c5487230d54720425b8846151a10fc9a7137e42d489e85eb1e9a267a10dc9930436096c4db8e81043d096e4c9821b014a029c35886ab0d6a26cc4d589970da6350c45c86670cd24b9c7d080792206267c212820d263a25fc18483491d9a0d3c45f898b179e041409d421f9376086c48d89b3134e093435386b31356265c8d680510a32267c977899b0b921f6489e421b84360e444c3421b8436087c40689aa843f261c4dd8b510442087c3ef843d131d087e10080a9014a096c1a283430d5a264c4db897f23a2265a10dc24d00fe01f403d805b00ae016446184051606086c10f81f100ee0a6c35389b30de2480434444ab8da60e3c7804405930e093446184050cce38f424dc6b90d0d1016332838f072326cc35889b7049a023c033898e871f1bc436184b11cda2ffa1c6c5bb13450a964af890b12b509fe5528d7b152d097676486a3159508761b28fac823f01e47578bcc811f047c97c87390936023a0f3c6670cd210cc1048211249e01e208fc11f080a023a08fca63023e31ec2c6925903ce087408f8c7b011e2b2c2c68a770a5e30542bb827f0cce19a4215825d1c1509fe36292de83cf087408f808f06e22b442c6859100a627842978c15186609c41378a350442041413f8a1b05b20ce418f81e70ff909fe10e811f0b1a15dc04782131df1087608f858d0b22014c0478a6306e208743ad82d1170e34c415e8f88843b047c562858d14ee1a6456541e780aa293208fc11f14c5078e075876518f1047e0f185990b02047c55e8c7b15a227845598acb15324614544411f811e2b4408f91f71435078e53181e30b0a079a0f1c053011e298c1b88ad103c6047c39c8a1b015f3aa48f280af1751078e53b808f157a058c3528aca82c70dc43ad82d1170e31e413881f10439047e0b181e3023e298c0f3cc7b2471047e51a935f1512482c4f080d906722a9c99e8c8703f2214c33488cd0d8a047a0f1d35f1512058c175835f03c6000c4f080d917ca14dc42988cd0ea9078e1af8e4b14ee2acc2ce812d03c61d9497d91fa83c7056c91c41638b1a16042cc8a8926be2a644f087831499021e49586df2191015627e815d159e01545d8839b05b631a417c80bb13fe39cc8b1802d03c610f43c28c5109ee1d1202ac15d00aa09fc531405582c609340ae80bb005a10f4407878507360b6c5598b3918a21d1414584ab0ef219bc3e2886700aa021c00681e7217909fe0f1815d15960b4427e8acf05d61d7c13f8335068e41744f082838eee05e4637427f82ba2ec41cd82db05f2078c56580bb03f21e1427e8acf04fe29dc34e92fc84ff03341688f751a061b144c0874913c216d406c8a891b72161c55e90971cd6064a102cabd03271a4456241719eea01ac0b7c5871b15058e0f1815d159613f4567880f17621e141cd82db05d61d14790816f1afa2acc1c7834714c641741da877713c105760b1815d0f0a0e6c00c874517620bac6e680c1099a1e920b1c785073600643a2824d02c6171452a41638f0a0064628839b0e8a12ac05d828b005a10f440782db0ef219bc3e2886700aa0eec4a782a5010e003488a40558f0a0e6c3a280bb101e44245f381e700a9057627e801914bd01562d480868033)) (q (ReplayFast.packedGroup 6 0x30f44af40119e76050a001c003070225dc4af894700060cd4003896b05e6250c16c897b115a200444281ad0e6e00444b7894f0eba0dcc5ef89631166254a179c2f3000506b60018335007a00e401d85770b0a1cd44ab893b0ff603644a18b91129d000e4af800712d61cf42be8963000624ec5c98957196a254c01c803b035a215442c88370f7a0e244a180d902720ce41a189470e2a24fa1c4c00712d600e401f80c912de1acc27d893f1ffe11c20d6c5b70a3e001c4b585a70a6a250c20580c915be25bc005c6b3127d001e003895b035a002c66b8957007a00e401d8b8f0e721cdc4a983350b0a1a8449d893f1c9631e44a3894305b2480a1c0c35b129d06b64b981ad0d2e25ba0d6c1ad127610fc34889670da62ea41f241ad835a251c1c0833b067e250c4a7893f008a0dd49434381887e00f43488967035a251c01d838918e20e044a142b998fe252a0d6c3dd000e256c15c811b0b0606b43e4869f127e05fc0e684f7003506b615c800712b6160c57384530d3e24fc1ae8f6d18de06b227bc6970d3e25bc94f893e85730ae421fc69f127d0ae649d82b907cb250c1a3803900761a446278967117e2f3c34b813912de0364369895717ee0f7634e895287030dd44a742b98d2e25bc4a782b906eb0d8c5a3801984260eac489400b929e00644a1800b12e61a5c34e869f0d2225bc4a9893f12ce084c1b18b471f421b746c742b98d22259a00cc01912f50a9619d89468033002c4b9800712b6253c00c834706760d1449d8947127e1a5c4b7869d032e254a00cc94f12ee0a9445b801912950a96787800b854a002c15c894e854b25dc15283750b76257a152c97b054a0dd64b183178eba253a152c95f0bd20a94179c367129d0a96003895b196a254c71481d992de00463ad894e8017001c4ad897712f6002c4ab895f0b7e253c161875b06e2258c4b78cb50bd238a44a9400b8aee2f4c4a7400792f6257c292803b007e17cc2b0885d16be1e1400389730d2e1a7434f869112de254c49f89670da62ea45fb894312ae25dc292803b007e16fc40b8c8700130bcc3a24007807e257c292803b0be6158442e88630f0a02140058009000e238c0ec896312ee16ec2d685af054a356c3a286cf0d9a05b400842a592be149401d803f0be615843f088db03b2258c669897710ba218c3c288e305ad076601f895f0a4a00ec2f985610fc2236c2a882a50aa219c437186e512de1d6415789670d261a544a9893f0b26144c8d891d90e7e076439242af8eb2039c78082af10190b5e02b85bb1ab61d142d685af051a127c0b68168843f16bc1c08750820f015c3c08e89020e2d4c60b875111560c5c7a5421b9bbe283a055c1cb18be36b2054c01d07bd029e57a8a96814b0f741378271046e3dba03fccbd20de1d0203ec66b08062c8a03dc01d14d9016e3638aa880b3015c6bd885d16be1e1464f8ec3095a2534752404d8ba2378a014c05700522efc026405793460dd44dd821f133e01ec03e805900fe015c02d80a5111602a44db821b1306029c055852505ae269c28c934d0b7618644c58883110223ec4298785132e3e6c4cd87450b4e051c1ca9189130d0b5e1ba812d137601ec03e805900fe015c02d80a51116087c4cf80a9136e086c4c189bf0be60b5c2c485931336265c02985bf088622bc64c87bb136626ac06c87591c9648244c342d7815226dc10d898309ee0b5c4c94375815226dc4bf83751c2a269a1bac21f133e02a44db80a512fe0dd44d189bf0be6266c4dd85bf00f601f402c807f00ae016c445821b1306029c05589b111f6220c4cb88530fc216640278e0107ca3cda1bac0a9136e164410d898306ea10fc27bc9b31cf2264a21fc07b00fa016403f805700b6029444580a9136e1a645e2899685af087c4cf807b00fa016403f805700b6029444580a9136e086c4c180dd137e22bc4cb421f9326086c4c180a9136e0dc410f921f1365087e05489b700f601f402c807f00ae016c052888b196a1a644cb40a5937e086c4c1866f133e02944c3821f134e10fc1da8fc509ee262a10fc0a9136e086c4c180a5130e436c4d98b5b0cde01fc03e807b00b6015c02c85970b26162499289970d4a2c0a052c21b130602a44db80a513160d7c7cc823d0e72087c2cb875d0b261d640298c7d056b0ad416b421f815226dc10d8983014a262c7cc89bf1376087c440804b131d0296337899f1376086c4c180a9136e0294053899306e21c2c7b9805f0e7a25fc10f810506721ee4441470b9336268c337899f132626ec4df80a9136e029c05585bf0be623fc4bf91a7134e26c42ef88830dc61f84375cd5d1af519be05489b70cde269c16189928cdf26ec10d8983015226dc306899306e2498c5c9898b133619bc10f85850b02220c440897f132e1fcc3c28f650d8a487c4d986a513562ea43349167130d19be05489b70436260c5e98992887f029c05585191b3a0c5215ac2b50ee104ee22b843e818722dc45a878516a61d0c622874e8153030c39980a9044204ec4c580c3116a2be44df8cd1131d13de1db898e84cb17641cb40a98152265c34e86af135e2d444d940a98cde26cc37586e30d4626ac27b89af015202ac4df87e90d16267c21d87550d8a268c132870a8eab030c5fb899b160e17cc4d146eb89ee1a1c4d7466f89ee2d444d744f7932613dc4c745c385a2) (ReplayFast.packedGroup 6 0x6dc305414b8a2633a46a080838bfe180400d4039808a27f40a58045010600e44f2800b03b205c442e88d913e201141b2821713de27fc49183131205085e22b8bdd0d1505c602289f5025a05c20ecc04513ea1a444fb417180ae000c4f688f513e21a8c7ea414b80720d9418480e3008a020c0a589f708a2217a0a5c69113e9020e022803906ca0c1c184820d042a038c8818d4313f21a5c4fb8c31053e052c5dc4039807200fe7d083ab07b500e602280391f4100ee0eb8cd4807327d43518f8513f21bc428786d51ba5002e2c780f120723e84003c42d0a95000e0018973129e00e40418171000e251c19f8341127e011449d400782e2020c19a8039000625cc4a7800712d6002c49d8349127e251411e809d08aa3f42005c171001600e44bb894f007600fc805858f01e21c244ad83951f4210b44af854f0a4a17642ae89631f1e21720b8c083066a253c0018973000e25ac4a18345067624fc4a3823d1fb5020e0418171007207644b3895b12ee001c4b586c7117225ba0b8c97702e2258c12388b70f0a356c4af408382e2258c1238083116905c601c800b0b0e3a740b8893f000625cc355896682e300e40058587000625cc0b8896f042e1a8c4b3421780723a7400541718072002c2c3894f000e25ac168875f0a26340c73581cf02e2050e741863e8073000c4b98953000e25ac01c894f0016050c4a180970701050e4bb82170285091e0018f0e8287000c4b98733129e050c49f800712d6000c4b9833b1fbe251a0a1c14312a500e64a9800312e61abc01c4217916e01544a5403992de254c01c800312e61aa44b340bb8bfe128a01cc953000e25ac01c803f0cd2199c205829912c6091c73582a5017613b471d8471170220c44ad80838f02020a05dc00b0cce10ac334848b129e02ec38e872105720b441f18079233a085a123c95305320c5c0058667085619a424580bb129e002c1528143127e084403c81c7071102ee005866903f2122c4bb894f000625cc7d08943129602ec17f88b70e66313c1234299800e25ac18b800b0cce10ac33481f90916254c4bb894f000625cc69481cf053201e4152924907123ebc7d0893b1286252c62780bb116d0a9610482a48713492409081908533253c0e7809d0ebe002c00182cf053247e4108917907e23a0c6378f5106f90c5e00586670a8a14fc18b85b50cd207e44a98977000625cc4a5801712862ea41c0c6b5127d0c5e4a7800b000625cc19a810f12860d141a3893f048f091c49d42b984220a960a1893e83b3002c062895a8287000c35a89728017253c0a1800b12cd050e0a1896f00061a8c4b94143800625cc0ec893b028624fc003896b0016259c1528c4f0e661aa44a1834112a6251c11e8f7d12890a96003896b0016259c4ab88b50f020a946eb88b912a5002e0a1893f12ae001c4b582b9116a2be43c0800b1bae0bce1ab88b08573000c4b981d91276050c49f8c4f0e660e344a141d983b2253c4ab800712d6050c49f88b50f02375c09d8953054a259c57c836f1162002a152c0030d5225ca0ecc143127e255c0018973000e25ac0ec896f0d5e254c09d8dd710ca200c4a78fdf0017002c4a341d9828624fc001897303b2254c39986a912ce253c123c00712d6000c4b9803d128e0cec4a182131ff900f611e877108423fac735400b92f600f400541d9800e25ac0a1893f000625cc0278733129e01141688943186a0a920a1c00312e61ad435586b112a6259c4b781430ff2000c4b986b112de1ad44a98957000e25ac3c088b91bad066e699817d9cd63ed20a1c00312e60d241a2893b1286253c042cd43010347e4881400b80760ae2001c08112c6002c3c080030106256a040c1d90006002c3c08dd712ad002e0058953007200ec3da894f01020374123859300be469c49f8943081a255c49d919702f902064b1894f0016254c4bd808112860d9c5c88bc50286255a040c963129e021402b8957109e000c4ad851d1ce225ec2f5887f118e0204471803f12ee17247008f4f26b6181c3a286170942235a0a1c00312b617ac01f8f370fc2236c4a7887f0eb625bc4bb85c91e9e31b43818606810b000c4ad896312f617ac0058953007a00fc438858d1e56066c49d8d6f128d020e01d803f0abe17ac4bd400b8106050c042893b1ee6002a042c97b0006256c04285f312bd076602f894e810b000c4ad8083007600fc2af8861106e02144a181d912c61a941c4896683b3050c5db894e810b00fc001895b007a35bc4a3803f0006256c4bd803b0abe1f8446d8083000e25ac359893f19761dc2041c97b00ae000c4ad8143000e25ac4b792f112c625dc04280830076238c01f85eb0abe21743f087851106236c27a8c6d03b2259c48d8d0512860e643c541d992ee001c4b580c9128613f40444143828624ec0ec896705e6258c35686a5127e46c44b742f392ae07644b384170006256c01d89771c020bcc42741d9828624ec4a783731676469c4b7896309f60762179c7811d5625ea0ecc9570006256c4bb897b0b9226820a1c467000604b40a183350e7a1ce418b859c8287119c4a7812d12ae000c4ad814312860d9c74081ad8b3a1cf20a1c51d007200ec06c81390f6a1e0479a4003929e050c5ce893f02862e3c4a980030d5a259a0a1c1d90dfe001c4b5894f12f600444a989770006259c363831712c6)))) (q (q (ReplayFast.packedGroup 6 0x238e39888e2918b231454f8b9d0d3627c2471c8fb11c62a7a47dca6915462e7435089f091d34d0404748d796863a2c5c78a7b113a235c4e948e3954623165ce873917222d5419a8373118a47b246bd247151523165068a2705b2274c4f8932900be0b0c53490b91daa2eea458c1cd18be053a301c33d162906fe3018e17037d22b65f78d07070a1bdc6a548a9905a11a2453c3b70111227e4ae8e5d1c1d222e0db89bc90f316243ac8b5c90e703e46d8486f8b220db4747483b90761232430c19f0b5d215604a8548908704144538afc907720ec251484181e20da45fa4497a42e471424b8514850b15ac5b08284906f299c3508a90906329ac4f986b31559202e11b90029013017c530480184262d6c1b58adf0a860c2a087c0f106a615e408745bd8b7a40fa3fdc09906c610cc88947f980d615323f5ca970ae62ac23f3ca0718a228e235fc6910d7d1f8e6e589fb22ee28c23efd15d0ad5156644285588f97295464487e114b6295c48287cb0f211f562dd8a5b0f9628123e9c525020a23dc48287e10f211f2e16c8525067204140968afd0f96112c4b8885d0c861b943c2886305ad024e44180928f9714946f988670f8e0efc42e888111b22bf404947c9820604a23e2ca0b0a4a28323e1cd69150107260e480888f831a9c55a479190d6233446d85af0b5a25743c8403186ce037401881768f7f135c1c642af8dc60aba3dec43f07191eee4f7933913c6270c4f58d9f193a44ea3dcc6a114e9041e4fb868f13e9000e001810680af015c4bc416980ae05a23dac0571be10ebe00183ae8f57000c02b8fd481ff000c02b80fe8f53000c02b8b108543000c02b82a0808f000c02343c180ae0f023d3c00318811e9600192948f2f000c02b9186881f000c02b840e8f2b000c02b8c4c858b000c02b82c48f27000c02b87ca8f23015c68f478f8006015c962478d80ae38aa1d3c057074d1e2e02b92b68ef7000c63047798006349a3bbc003200d1dce02b800322491dbe02b80030ef51dae02b8003113d1d9e001886e8eab015c0018d128833015c20c473f80ae3e02385c0571efd1c0e0018057137116ce00180570b651a360018df689df000c27743ad8006015c1d6466f80ae3c32305c0571e5907fe02b81fe8c0f000c02b8ec08bdb000c733456780063ab22b0c05700063a5a2a7c00300ae3c622a2c0570006380a28cc003118913ce00184f289f3000c5d1410d8006015c08644f780061daa27ac0030edd135e00187668947000c02b8aee88d3000c02b878c887f015c001879684ef000c02b8276881b000c02b8790811b000c02b808c87ef015c3c9406980ae01a21f2c0570f1d0f7602b8b00871b015c6294381800611a2114c05704510c5e6c98a56862733146508ba6858349cc72b89f485030cbc77e832a84eb3abc2c38878848f2cbc1548de91df9085e29285f30f3105c68588a4882974294562403f959e29245608ab91462190c6fa40399b564872003c03f000e077c01c414183ae160c0a58d8a807f001c01c803f1f42075c2c1804506ca3e148da8171084a489c0e0403f8072001c0eb804506ca14347c2842f007d04fe9b08ac8807f160c7c291b508fa113c0b84039800e011401c813f007e0e540a08ff507f23e0c5b88b38828322e47c2413f86ca0c1c09f8077000e01141b28141043210bc665800a8283001c022820d03e205047c2858308ae15b434681190c1107660e5811902a1050610680070b0601142b484571f0904fe09f80070b0615b40ec80070b0604643048dc302823bba0ecc13f000e160c2b4413f800e160c02283650e62115c227845303b2085c0e880790ad604fc8ae820b061d085e1b28171236a3e120ecc3650c12159c0e581b702a20fac1f380ed175e1d820e0cfa500f105c607180bda2ba054205cc0570006203c1708af712ba0edc70788bb034a135c086808d017a1fac140400b81c60c22003c171042e00e40968731000e002c0e08aa701722dba0e0c6ff025a000c0a28dc9113a1ccc45b88b5117e2f2c4318b53110a1d4445583bf03822a9454b8a8715620b045de824710f605ac46241c180ae000c0498a7d153624647ea4093800622ac6828092800f05c410b8039008a119c00383a9207204b40e0400782e2085c01c8045025a119c00381c18e6622fc44288b50f0222dc4318b5f028a37240ec89ff15662a9c72c8a891532293430185ed0d3e07020ecc00300ae22fc44288b516a637443a8874d115648645238a3f147a28ec1df86e704ee13e44208274800f163c0788007220505c610b803908ce075c2ca81710ebe0764189429993de1ac45494171862e14342ca81d7042e00e41b284672656176414c83170a1a4cac25f836502e2350c0228dd30de23e1218bc5951f4240e40eb821700720d9423383130a2605c2189c36505330a6439942b995960a963518abc853322d45a988b70f0a2d7c8a782a5053203ec0a880cd057242544818a7a85732be45a98bad182e0ae451f8c8714950ae600180571a760b844ae88bb0be6029c3cb8e2b15410a9602b878512622a9c5688a89159629342df8c9f095a2ca478486a305c20e7c1fb921085331e0457c8e0f124628fa10bc045042e2792123c51f0b6e2dfa01cc039067e085e35586b11456021451741d981e240e41d48fae82e316540eb875f1b1633a41f5814b20e2) (q (ReplayFast.packedGroup 6 0x94564462b9a2a2982275c4eb0b2e16140ba8a97156203245438a7515763fe44178e2d15490096543889d004a24c2275ca6114ea032455d87d101922aec73c923085ab0ed416a417582ea032455d84eb13fa1ab453a887114c113ae7fc81748993132421f912282eb03243158175056e4d542758436847f08fc6839253196d0ade0648ded159105d64048a970c560adc4ef80c915621ee44fe8a61173a0dc45e28053101605d4519810514662b440448c2b16d23b7c46d843b0ffe2c9a0bac37126a605d23dccac901921a9c55d462b9592032455d84b98d1e2b0a15bcf731e1618ac5308de51dd2292a064ca61056e03245618935243e1ee44fe40c981922a5c15b8a7510f628cc40189fd0972017c74091a7150e28649168e1f13be0b6448944b9900627f443d8a3304e6032454b82b71562219459e84b921a228649168e1f13be08844214865856e29d440189fd0d662b22401c87b146609cc56880c9152e0adc53a921f1a2a2b24558893b12623cac40089df14322bf419c810510ca25c440186e3169a31c249dc88310fe1f845a98d7b1abe242a43dc27301922a5c568835b02b621ec2108771047a24de3719309066124d692b8ac892270884082920481930adc4898b83156224d44fe89370192286449d89df068629840ad8d0d14663f4c2bb82d916462a1c0fc8041154924ee48985851ebe298249bc2b714ea24d44fe86a1158524d67fc8913856e29d45648913235221ec90589df15622a1c1e0893114c2220c5ce80af10a6169c50c487b95920adc43d8a7492632ac444e8e511961244e56482b714ea15dc5308bd310f71acc4fe42b7856e16043e48a60856f21ec648887b25de421415b9031122629848e8936292273fe443dd2ef056e28cc54b8ad1025246ac4ef810514c24ca455880910fc2236c6158314856f0adc53084c586b6056c7ef8bc502510ade5688a97122601b44ef8a6106b6056c9948bc5098a2ac48188a870e9a0adc46d88df1e0a221443d491392263cec530491394662a5c4ef810514c24ca455890310f9216345438091056e1ebc3f08a1911b62cf46fc47c9a65234345e987c8856f16d473a889c83eb0adc0fa424983e20922128c25107d523ee36e91b291d31d6c5ce82fe8f7f034c06d87be91c7325c36148d78bd6023a462c4590929054e072915d02a521e6077836f13292046027836916e620423ecc4550a12121239ac04f06ba107c00d82390a0601e42168487096e151a0bfc11702fd107e027835d083e01e41b084230a0608d48888e528a0709b4149826e883f10b4281848684e7107c1398715153637fc39a8aa08efb0d543ac832110f222f46334735883e27c41398a9d0d5a324453447158c1a107c04482ff04e62a7438a8aa112362a7c20f869513e11c5620f82731bfd11be37384a2878309cc20f83c11bfe2a821e0c46f151618346e4852f028a2a9444e808f0782289c1398a9d0e2a28343d78a5513a6011c8e88d2d1c011c5629783c1083e27c41398a9d0efa1c52237ca5504e62a7439a8aa10d1e1a942374735883e09cc7cf933088df29a40088a9e87830f0452a835b167611ba38ac695153d11be552841f23bd0f06188860d151637242378a6904e62a7420b852f0c1a023c48a8aa5113a32641e0928f153e03ac506455990a61f842ac446f88de0d6c52a446f8a5e1ce420f827314aa023c3ad83011fe1107e237841f113a345452a446f88de23141398a9d154229541b886a50e29107e20f846f8e6a1ce220fc8c5154a11bc53d841f1536017c52a441f88de29ec20f88d1110a2a843068a5506e21c545c9923a8e2b1cc468d873c88df1f642378c79141911be0478273153a11bc4e987d91aca29a420b871515362a942978915235e161454581452026011c1e047d98fb22a84462c75b14a91f6623789d30fb246ac534471588de49544e9446f954a1c5450688c514d22d6c2c08a8b0b262a6c1398a9d1b9211bc54f90db15421b1c661874088df09cc54e868f08dd23163ec846f88de2a823ecc27325191c561398a9d01b21f645348cf30e2a2a923eccaa50e2a312c5458cb50e6b0dc452a471590a6233420f846fa43e295220fc273153a3f8c55042a3910240a2139c2a314aa09cc237841f015f0d9c65a920b00a602ba20fc2a314aa09cc1b3846f196a29a43ad841f154111be1518a550e6a1d6c23783c9060115961098daf1f4111be1518a550eba37245458735113a29ec54d875b15422a9453487d9196109ce04482a314aa1d7439a889d14f62a6c552808f141a336413988cd118e217446c885308de2a2c6e4814518963aac5b488ab177a3314585878a88df283404488d70aca0a8c52a8aa50eba1cd444e8cd9119a1fcc53d920b0e2a274c2378a268acb0a8c52a8aa501121d7439a889d141a336446687f3011e09cc46c82db073629ec3ad8aa1153e039c372866900ce1d340fc920b2446159239ac2a314aa1d6c3ae81031536023c79588c50e6a15dc545937311c620048da8ccf075603cc044877f144e3b5442f83b708763b7a471c2a314aa1d743ad8103118a15dc9b98a8b1b92283446b808905462954047875d15362a9427e88d90e9a2da43718771144d235e1518a550eb623a2462c2a314aa1d6c0478bd30e7a0d9c9a0486990d24a0c02942a394aa23145508b3d126a283447182a311ad) (ReplayFast.packedGroup 6 0x27ac4d4920b0c8a112492540eb811e17a429785c905d60d9c075807b0ea2065408388d1110a32c44538a20820f007408341958bd2147c2e48ee1124a28bc4298790820f023c2e487450e820a34536891d145610143d3407b8b92236c46c88df10a61e144428ee1196201ea054c05900820f04054808f0b92147c2f48a59149e34944278b5f10a6208444088cd0b5e185c3a08745032a0a34455890509dd02a613985c9011e23643c287450e820a3446f888510c6236c429851f0bd216b42d7849f02da029c6928a4e814f29b448e8cb102d1017646c87850e8a236c1c188888083016404781e304e617a402e80a7008225845298a5b120a106452c404183c601640548041167a47b2053c05d00b202a40f180410dfe023c29782730bd2147c2ee85c9014e1f2459e875b11d22cec08388db11b213ac429878520262ccc29b8741193e12a439f816381b21eaa083c5e90a3e17243a686e319ba0b3c1f083d71a8601e408386c51ab648cc46380cd104232fc0c84107a3c21c72053c05d00b2023c13985e9014e48dc4b040a7811e09cc2f485c9235a4bb202ec059011e09cc2f485c90b02029c3e4810700ba4bb2083c0a70b021f2450f8581014e1f24054805903c6023c13985e9011225847e38a5b05c2236c4e589e90ffe180a053c0590152078c02080a71f3e2962053c0590152078c2c08041014e343452d40a780b202a40f181070b0201040b18d0b014d058e32180590152078c02082731f3e058c50241078082474452d8a59014f1a544f44041811e14bc13985e90b921cc40948177244a2fa416c8041025a18cc08383370f821a3c3728225199a2474647874d195a1b2c36483a311be0ef41df87b509e639ea020d22505b217a428f85c92452067406c8c4923fe112c02092331272213c5af865705160e8c5a98881014e2ada0f1c0a90a5e078c0bb91ec83c702a429780eb23d9058e28f85c91396497450f40a981520164047852f0112185446c816303c617a41e041e38b02023c0f18e7912c1078e04782b7214d058e02c80a9011e320446688530a5e185446c888110ba0bac2e48dc912ba450c8b8830d144902a68d5816300b2023c13981e3243e0dc465a80a9011e17a4044896d12ba28bc5159135144902a629788db11b21f843c280a91c11078e5028059011e09cc2f491ab0b922d6c2c089cb143e1f4c5294163a356058c37f921f03c6487c02c808f0a5e172439889cb143e2814075928b028a37243e58a5283c7193c02c808f0a5e1724139851f0bd249ec482884f10a6208446682d682c746ac02c85c902c61d945c78c791b9249920b1d1ab00b2023c3e483710b023724233852f054643940b181e285472d1c56f842f1f41078e4e28a0b14022dec42e8d4482c7193c2e48163138e28941d78b7b054631b20b1c64f0b92058c06c80db13a20ebc5bd8c6d1b0622ac44086e70a32185a0b1c5c902c6274428e804718ed058e16c85c90f5e0ce498689111272220c46d8d050742029e45587a480b314bc02c8163155a078c25c8a0f025246ac4ea8b1d08c228a416c833914ae1f241d38bdf1846372447680a70f023512230c1e300b2058c297812923562ab472584610ec912e60f1805902c614bc0bb8c7904260dac5a387651b2e3e82230cfdf074d078e0b1915102c62ab455486c700b214bc3d88461184616644ea81e3141e474c62541e382c62ab455486c70a5e1ec402c84610b02308c2cc84b914522eac1aa85410e82233442992a9019a1dfc4658fc507a6078a25cc9d51b923d246a2446184e6147c29787b102c62ab4554805908c2372435389f316b63e6451492bf162511860b182b700b1058e02c81631f3e295a0b1ca570a5e09cc4768dc9151a01648e88b3d163a321c427878123a22754644815b1451016652b816306e6023c59d827300b22ab20b1c27302c62ab402c8ab282c7295c0b18b3d141d058e1398a5708c2275406c8c8702c621640ad822b145212246594461955a023c02c827282c7014c53581632691016652b85bf0a3e1bfc297846106ce18ac466885300b22bcc39c873d0b3a02bc418405980b216fc28f84b914d511862df851f14d6118425ccd0f155111863ca80598b7e147c535891923162a346e484b9016a2aac78a890b120622ac37186850876118402c885d0946218c43047958b7e147c58e853710a62334896462b8b7e1d043638aa90d8a1bfc5d48830897329ac4578a8c874f2acc4ea8aab0a5e09cc2df86ff1cde12e409487c9074e308c6e48b09191e283c1ca8f78874f15445e983a7184918461ad91de897329ac1d3c69915550e7e1cf854484ff17a4672895c82eb3a544f540c99a2a017c12040a7909e1fbc711402594c2029c0ba827f01d628640128a8701922aec568892d23a21d6c4ef8b8f152e42146488ab1206212e44fe83a702b628ca1d3c799074d12e690f80a684ff032455d8ac320663fe4053c02501922aec56480a704fe12e415bc0110eca2e3a13fc0250c220ada053cad1152e05d48428ac9004a2a1c0648abb04e6029c53082b701ba2ac444e868f1586498c51985c104fe351421d89df1aa216642ac874c8b8321743f08b5f11b6320c29b84130f29156646d855911bd13ae46c886311b6214c2e0853702d616ba012c0c9157629d49188a7502ea032455d84eb00a618ac1398a6102c6))) (q (q (ReplayFast.packedGroup 6 0xe403d80b7119a214c0ba86ad139a312c70d90411d1902de13985bf238d01fe03680a900821d64725803900f6039a036c03900f602bc139806d14e202dc53686c7246501b613985bf0a3e03ac05780a9062200e403d8041011e18340838c1100fe343c3ae904117aa275c8c78c2704b201b2083c5bf0a3e28446878a1480ff14bc608807f1a1e23344eb8853189103ae03d80af015200e4931827324522fa428f85bf01b2473c69c40af815201042cb8f99008202a46f4875901d502a602080a90eba140402080a90eba2e7405780eb8072023c0b2852f265e01ec5038a151422343c2df8272815f02a401c807b008235cc0578e1f033a278a057c039015201ec0208d7304e616fc28f807b011202bc66c80e79422281c35689e2815f26d4044807b011e233405787f30ffe1f1c371894919a2088433f8687181d02be46688c70fe62d4c57b89488153010404780a90eb202bc39b857d01d609ca057c0411da202a60208039140a02a42cb8f71014d02a652e807b0a5e09cc03f85bf119a214c74640398072041c05480410afa2cb46b581471a2a45cc13985bf011e039c334808921ae26d47e381f9002e1e145a28a0080730104054857d0a5e051c39e807b200244a481a80af0d0600e442681e0828f01ec05480410afa2cb46b58107028e03241bb873c828f02a4020857d165a35ac08381c9011d02a608382730b7e147c03d852f0082023c0a3824102d62cb42cb816d0be6158c42e87e10f0a218c46d80a9193d05b6297807b020e09cc0a38241106e27ba0b5c52f00f6041c1398147048246f20a3c041011e345492a80ea820f010459a8107140a01045c1857d1f32029a083c041166a3bb4139807b011e041c725875914ba498c5278a53115e296a083d3451fd101b6625806d109d03261618b35019102be343868504be01f203dc2730082164c05787c9165a14bc03d85bf21ae010429780af0b262cb409487c900f616fc8d58a050a3e1cf419a88cd10a61fcc08382d9139645d406c8e20820f01042c980af165a14bc09487c91f32287a075ca05139616fc52988ff143d02be0208c910a5e01042c9807b015e281429780410b2601ec05790750112029c7b889cb14ba0b6c06c8a591f321b1c8b988f2815f4ca402040a78112019c047407b96b605da034c02f005614ea02cc5c9198e32c2020c0690082056c02c83c1120a01a437f8059011e172428f85e9011201ec5a988210ea21d344558aeb0b5a16bc268815f070e128c3d184010e06192c27b407b808201642e4884f118e1d1486b839506aa468a036cb5310421d44036874c80df17a45a988210ea222ac4c485af033e0a82036c8ab0b5a16bc0cf84d1054101a6020805900d2372403d80a700de02bc02c804100d2372403d80a70a5e051404785c90e9a3ac408388cd11a2214c44285f519621b94537806d1c3101be297814504e6023c1888be9229601bc23380eb1156041c46688c710a61f845de85f50b4e331493682c4820f320404440eb811e172446d88d910a61e142fa8303075d02be2978069028a01642e48f14814f010403d91ed06be08f439c8fdd0ec901ee020807b06a201a402080590b92029c46d88d910a61e143a283950efe03340a340a780d214bc0bb807b00820d546e4808f014e1d443a683b50dc62e6c15488d30486444422d8684814f0d540d6407b8a5e01ec0bb91bc80f701041aa8f3904e601a46e480590b92452c03791ab24523bdc02c914b0a5e05141398dc90082023c2e4904d18da0ed45cd80fb1d561704769406f8b924af403d806f193247f2034c04100b2023c2e4806906aa029c13985e901d632d405792bd00de38a43498ab6815f392c057886881d70a1c5cb40a78082498c14380a6816f281c06c89cc80d301a48f640a78c2241aa034c04100b2023c2e4835f196a01a43a08745051a482c93182730bd2029c5378a71140e273437287750b4d029e02c808f04e617a428f85c9014e249455f8e650bea213c5af885316a62204337898911562dd421f40a79962220c4298e291c3101a690588d1110a2334429808f04e617d45d985e90b4e32c4503404180b20f0402c85c9011e010446c87850e8217a428f88630b5a127c3a2828d0b5e05b446f8885014e193c05b802f07ea01a441480eb083902de02088db10a6016428f90368083016404785e90a3e029c2e48107008214d42058f01214e023a020c0590082029c083851f0b9202dc0b0c6c51e2502de04785e911561d343a8851f0b92356c7b188c711a2134441088850b5e067c2518bb5032a257429b80b702d605820cac671011e17a428f8a2119621c0a083c08f0bd2147c2e4884f10a6208446680a90e8903ae65882d68153087c04440a7808209cc05480a7144228ac3498a2c814f016404785e90a3e172407588db11b2237c429878510c622143a087450b5a16bc24f816d051a029c692890914de0fdc32188190f8e37d416c83a481d7016404785e912ba0222054c05904e602a402080eb020e487c8f6410781d619c404785e90a3e172403d874d1156041c0ca8ee1145e213c6c18702832b17243a28741051a1b9c00e84ad145628446c18d891605041e04785e90a5e01ec455874d0ea2172407586710a3e233446388d110a620844428ee10b5e32c4373819f144229b450384690d4e1b1c16c881f105a) (ReplayFast.packedGroup 6 0x289c52a828302ff163c43c8735039605fa141c273144e29545518a69050e0a0c54f428784e62a8c34e8a6885071abc01e8aa084c7162c0eb804f10f2353c281807881ef09cc551834713a60cec513834513e2295407b82731546141454f86970d3a2a840cb8a6881ef09cc551833b144e0d144f88a8b05062a6c1318a9f147e015446c877101ee2a9a141c27315460d1c4e9833b144e0d144f88a55066a0a0c55086971fbe2a7a004c00918ed099e1688fac84c729ec44e827315362a8c545826310a63804348869708162a747808aa084c7233466c8a3e810b1ac435a8aa1010a29a212cc27315461aac34889f11f9a2a7a127c6911539091e084831d034e022a0ffc733116a2ef473487bc826f0b6439988b515f22d4c45d88b717621e1443382f71a020c7c18e813713a239a440b81ff011504de39988bf179e22dc5d882d901b232cc5bf8139049e04da0c4c0a31512286c5f2808f159e278467b80d91512023c5678ad11d662dfa0a6c36f01c20532051cbf708621b1406290091d3a16342c7818315be3e4c3a98287048e49240518189076a099a0c4c247050e2fdc0c1875304b21b4c2188adf1d3a163c2c69009018a19ac36287610311091e5fb86d308624a4c35d824683133e4c92480a30312099c1318fc6850f060c5fb86b90ee1091e0c184310cd6114412382610d11098e1f5826307d9099e2da8dc91ef605b43a088cd118e1ffc5a9875124a1097e73580b084b3062c03580a283072fdc3698182848339ac34341839d3a163c02882470b1a402421892270cd62fdc120820d199e1ae43b080f30a9a01ac0c481830612032c34383271fee3e9c1f6837e848f40242188bf7053e4a4c26d8c9a848310c4913866b200a126c5fb421fa36a02540f1c7f906110786194898c81f3115c09180f9084a138c20441c984122c3a0dec1b51d4d024e5e581070125067e16884af013106760cf81bd145a28ac0ce869513c9067e0cf81bd145a06744f292ef0d4228820dec19d037a009401c8a2325e2162450f887d03c106f65198a35037a28a40ce8039143e288c0f18a2b0d8e072451081e9978a079e1b391ec83c700e45118a1f03c64bcc66741e3833a47b20dec1bd145d07860538a00837b067451980391446246c0d6d2f123d906760f08a33037a28a40ce8a2b0d8e06b45108a35039330f413941ad8072288c5e28371143d067601c8a23033a4bbc510419d833a06f451481c9144a30ec51a81ad196224ec13941c983920786517921f143d07260de86ff26aa067a0dec0250072288c02f8a1e833b067c0ce8a29004a16245e98b5b00ba28020cec19d146606b62dd8272833b287c0de860d033e06741b8921f035a2f145178c3b144a288470e8562837b287c99981ad86e22e4c0cf419d833e16440ce873c833f288c01c8a32833b0dcc50f4195945a1a5c35f8375145d05d644188cd11b6341430987410e8a13e4252873e82db2b3451992e913bd05a62548168826f174c2e88bb116be14e417d82f9026e07a41d08c3f07c905ae28585110ebe44e47d0806103560754050826682cb15ec22b8c73225203e42b641618862161c2898147090e084402841478b0e3abc771412786de369a083c8bf110a22d45a98c5a82070d3c288850b18de2ff2075c2d12255039e1f3871907d502be435886310a62f2c44085b080f7017401c8a51015e031c04780e714a603ac3ed807a81d700e4528858d05d63e648f640e780ba00e452880c70b1a295c46b8089011e0bac17f84fd1f3223644b040c780ba295c38a808f00ba00e452880c70aee294c6e485911396293c52d8a5705d61cc4292807115fe1f5440e844710ba1f840de84fd11b622ac15040c7818e01ee02e807b011d031e02e8a570e2a01747cc808f14ae0bac2dd85e925d902be52e803914a2296c02e909b02061a64527407b8182022202ec04125e2029c0208589165a426c3b681e68083294401cc03900823a0413980af14b216fc28f805d00f6293c6878a5c816f061c48140af807201ec05b805d10d201049889369011e02bc2be82730a3e16fc0448fc7143e0b845a28b5f0f0a058476140af84e602bc05bc03906aa14bc02e932304e60514529803906aa023c2df80b70be63c5442e8751106a248a05bc03916be1e1441c40af811e147c2df8f151f8e38d202ec0390082023c19082730a3e16fc02e8b2d167a15f478a82af08e9017601c80410eb22e4402e804100721d6445e8c79064214bc057857d016e1df41aa8249165e091c06340b7808200e4190857d04e6147c3ac88bd18f201ec05b40af965a010202ec09b0dea026c04f803900820c841398759117a31e403d808f00ba0d9c68588970592039c39186c5015e1df488b81270e1d039e31a851123d5017604d809f007201041908759117a01ec073857d16ba01742f28b0d21f215aa02ec08f12c209cc2df851f11b2218c2d7805d0111039e04d809f008200e43ac88bd18f214bc0738355240e049c06340e7808200e403d87590a5e09cc2df88bd011e296452784172026213c3c08658816f3f1c7c340af8b7e147c76188cd10a61f8429a83df082e27ac34a8a6e8153073408b815480ff006c28585ff220101b6010915c8073010401c80a9015e01b43ac8e4b04e601fc05b89d7237227d205bc07f04e616fc28f806d015201043ac8e4b015e)) (q (ReplayFast.packedGroup 6 0x1041b88bc5139a041400c808911ee1f8446d8b69011d01060258a530082281403d819d00ba02240478b6911b201c602a802480970104025808905fe04ac038804b26a904ae03d804b0082022417f920b1309031e01c802480f70f04063926300f5031e044804b00820bfa038c0890082012c17f8025007229440389263011e00943ed8041009602246e48a0507be258203dc041004a3e6c0634071804a01ec020c3c100e249ac020818302563f1c0478089033a0b849b4805d003217a452d896117e627a2095c07106aa2f12038c12b172600940258dc90306023c175805d14b600642dd890514a6293c03887e102e904ae0c1836b047d0106047805d025600642f4804112c2236c3f0805d011e060c00c85e923560db4012873d007216142c8828c825704ac020c0251e160102095c36d004a00e46a9812b14a1060e0c18a531236009401c804b0eca335c5284183878233bc02e801907ee067448d83f91002060c52e8a4f219e0e9c44143f987ee067400c8cef00ba00942dd90f5119a0e9e3f083a687ef012c1aa8f5d20f10fb6705874724590f7e02a88d8847f0f7c52d405d94ae012e012803914a24bc42c48089004a023c02e823f07da3e647b9819d1f8e26d48b98a53168a012c50243ed8b122d6a11fc58900ba2d6c02e8589011e00940448f991ee606747e389b522e6006448188db11b21ffc0258b191389017600c805d047e162404783f707da294a1fbc9e9011217cc29290d310de272c3cc8b97033908fe60f805d80ba0cd45e2405d978a460c044808f06aa0db40ce805d14a6272c09287ff11b6223202ed1831c4e017411f909a80bb162401286310146017450243ed970615f421b9183114a333a1efca4f0d4227a21e8c0550ff90f1e42e80708783010401243a795fa272a1d2cdc919be2a321c3d24901d100465c7875b00210e0e7db88d886ef12fc43643339ece295a063c0c7140901ee03d8a04861b356c52b42a99556438c540428d828a42da145c089149109ce0478ace821b0cbc65c8db081730f74424401980322952006cbc905c202e4006810c84bf163c472416988a6006a09ec4a70835021611e8dab18de3c9a00ccaa5010a006207bc39d02d102161468671154a02145138377154d0216042830d154102161468aa706222a9417580f704e63f34042813d051617946e488b904be16941548568851b2a7c139828d15450aa61a7845f08ba090c12286bd1f850a36154828c84bf289c12f832b06662a8463782a908be4d42154c27315462a7c348869f05522a72195c34f0655006600c8273154628fc5538a0d02ba2dba1bbca3f05c20edc00c8273154603dc54d89151ba21fdc39985f10bde22d45a98af911761e5c3b540f781ee29521b9c1f30cd10c9e2b98fba84b7096c42a427784ee228212fc27315461abc34b8a690fd22a7a114ce0f020203f4114424f85b222ea10ec5130e3903de10e824f01ee2a92127c21d141a09cc5518aa50c3628fa10ecaa7064e289c1868aa102060d3c3af8273154608744f886b50d3e1aac5348a9f153a350c1e3825f078a2ff210ec30d154209cc55182d1043a16a454f8375049d0c9e552801904e62a8c5b583270dc62bdc51f435f85a20d8c1f443378d9a0f72193c30d15421d7c1398aa3043a0b444f886b50d5629a454e85130aa508761868aa10ebe09cc55187251ae235247d08a69043a1ad4029816b13e10c3637f827315460fe41398aa30d621abc4f88a6905470d8c151430b81063442154c37513e10a2e1398aa300321ccc5e58915153622740ba413d84e62a8c4f8830d04e62a8c00c80850e6622dc3c282a9027a325414542a9828a30342c1845315cd0a2e1398aa30032021453d8733116e2d7c09e8537019a396a09ec273154600640428a7b0e6622d43c08b53116e1e1448a85b5113a3e8c01d8aa7147e2a2c5508c17198a0962042c13d13a60214154413d84e62a8c4f8830d04e62a8c00c8733116e1e141a7828b060e0c2c81f8395085a1d0c3a286c50b6a04f419380950cda1b1454e86c70926449c5504327869e04b414086c504e62a8c1218a9f0cda093a145c2731546006439988b70f0a0a2c72d83951f421d142168c62851709cc551801905162a6c39988b516a60d3c19381f1154e0cac1da8c6f062a1d4454585e51fdd0c9e182812d05160d3c6df809508460c9c2de82151a86306c19b8c6f06423ecc7d3809b1bde0cc219bc44d17810c9e211828b025a08641498321089a1252190c34f18de0f9c0ed81a9222d0a2e1a78dbf13e20c842de828a86430c842ec8547085a29a413986b515450c861398aa30b0e0c3635a8a68858702642ec81030ebe0e5c31b82c307a233fc181c42710a90b5e18285488587026416883e918de21b487342b783ae162c1328fa120710abe4a88f3e84b33d1421f878c8033096454e801904e62a8c35589f0855327c4145c27315461aac54e425984e62a8c00c89f114aa0d244e980f7010b27c413980851545006613980f71546096454e8019144e0d041458a5513a629a4109827315461abc7fe8aa0803303dc12c8a9d14aa084c861827315463f7c00c8a9f051b1a5c550425981ee09cc551864f0d520fe4534828b04b2289a145c27315460d0452a804513a50a1e02282838b1e20448a340f784e62a8c506834506760d1c4f889d301ee) (ReplayFast.packedGroup 6 0xc40138bb700e202241db875111be22140128019018e004454688b31525017e018802700be33bc063804124c62edc008846703d200e460f405f8032009402f808f156a031c5488039157e01040138031176e2aac00885bb1d6e0072047c0270062004401c8467100246f2038c041004e00c45db83671726372202fc0110d42004402f8039237d017e02f8671004e00c4400808f00e2031e0138041051a00c2047c525003101c601c914a80bf01040138367006219c402f8b93007200c401389ef1002452a02fc041004e00c45db8367002202242a88443011e017c1da83b7033a0cb407d855d0fc2236c6e480390082009c0188bb7011e004446a8aad0d2600e402080270062004434c91fd0ff627e202fc011007201040138031176e017c55688af0031017e40e80108073010459e80268063031c0208027167a1cc41398025006200445418a7d004e006461e86c714fe47dc870403180823a04013c03100be009c00884670112009401c8a0900aa220487d405f80be00c6018801108ce01040648027004a00e4008807113da1ab453f40719a2a010202fc027004a00e4020875b1412023c39c80410306022202ec3a513a9009e03880310082009c7b9926300be023c0ce805d0049009e0d680270e62433413940278082009c19a8f8b23d9029e12883ee809716ec00c4027804e029c4f1402780960224012892723da01c450580410112009c46e808f033a27141db810501b9012e02580a7142101c6025801108ce01042bb8d0d086e022417f80410aee34349aa404b80620044233804101120324025875b00e24d5417f40718082012c047802500623cac00884670192022402e819d00e22a3410f8ee880e300c4020801108ce032402580251b921d6c044807114162a4c27d90811e7901c601880410022119c0648f2b00960094047805d033a1d6c10f90cd09f6006449d8f6680bb3724018808912ba236c46c87ff0fc2015450589c517ae36f2025c01108ce00c402080c91e56335c39c833516aa06744da8b9d245a0884025805d0022119c018804119ae1ce419a8b55033a2e74916822101121cc4668827280bb01c4044404b9416086c3e289c512b23222018c0c700962824012803101120154440860d0022119c020808f21f6487c060404b8e6209cc025803100320044044805d033a0edc01293471416284c3e2881c80bb010402580310c1a0224012805d0eb6472a02ec0310032004402e86990022022450a8a9300aa0f1a02ec019006216ec008808914262a4455f805511022382025c041183200c4306808f0aee00640208089033a00949a38bd318b100c606387310062012c53e82730aee0104044805d01ea2f545e98ee881eb02240ce83b70aee44fc507801108ce275407a83390bae03ec18e807180e21ff2025c57d018e012c0948b2d150504a6020875d0dfe2e74841404b80821d7466b4031803200c402080890eba1d6c0128a0f15562a34556808f00aa23649364031818e0064008846700820224018808f0096282c5048a130f8a469c2f980270b1227140ce8bd3076e1e643dd404b811e009406380190022119c020808900aa217402585250be604a45408de5004e158a094c019011e031c0258089004a015442e8efb0021012e044802500aa1ff4047804114f23794013858913a2067439d83b706720dc45cf4031803200440448a0f15562a3429280251b92015442e8c428023012c00880c714c9004602580410112023c0089329006206740958129167a0bfa095c089076e010479d8371196a009401c8a791ab20376590801880630104047808906b613140ad8cb50252009400c803914f22a04541926d11b23ce402a8a088023012c01880110256022406e82fe82570104008815b060100460088041243e04aa008c04106b60044389835102ed004602080250072037453e801114f2023c0448a0905fe015411e88d917e230b206ed193008100c60258011008206740a28025007229fc0f280dd192200c484141e5809600e44868a79011e02241db82e10082372453e8b6911b6236444887ff0fc21e1440780551e423c7489b8a0907ca0e3479d83670e26209c4e78d591506157c6448c7f0d8e0ff4394877b083607943314145833a04ac0088145011e022464880251b9200e43e18df4802301040448581002239e46858c9105fd004602080110257009401c914c809704ac0258a670082023c0f3828d86ce2e4a11fc5e90031079e0258a6717260224503802500aa23643fe804b14ce0cd444f8e0683070dc4060404b80820224025812b14d60094013875d11ba2edc2c4808f033a1cec4e689b5140e0edc19a80551d7104ae0209329178a0dc40f3404b8082012c1ad8bc5009604ac0478183043f023c020835b1ee61ce411e8053186a0f543b889370031060e0958183004a0104025835b167629c430685510112019c50381e914da1b1c10f885d11b20c541da8b9b1dce006210fcfb7003107a6020835b1b7e2cec1f685bd07222c5c12284331f66078c259821f060a37f422d8320830701040448de519de3ba2095c0410096056c8de8a6f004a0104025835b0112487c53892bd1e72023c50386e500f7015446c8c6c8097012c02ecf2b0081012e0ce804b00ba18340f4804080bb0674025808911ae1cc44f589cd003214943cc82728097))))) (q (q (q (ReplayFast.packedGroup 6 0x16546d045d799ee105c20d8449180e3af444585c2829b4b340a684e18d5e12e20a6c4a9259a1a5c35184b3029a4a5c509414d8c1a13b420b8cf7009e00c419a81c90bae053427045d78aa2183407d85d7067630ec74487e11106418c30945d78aa203ec6ef8e890fc2220c4d88018829b013c212814d0291138602781c90c1a26648e19293029a30c403c40b1809e4c6c2058f37087612042eb809d09c202c22ebc60d23e11736292890b115633147188ebf115117160518335069227642c78e8e8b831a6c34b83668b630bac1a2844a8b5f11d462789d9068e1a5c4ed45a9a1be485419645a58be643b22d1cb4b0eed13a624284e91cc116860e78e6a8b3f0b2415e87228b3b3e8428891008b370ce40bb45999a8647e4807459790be48f40918532829b07440a6412985a204a468c42c78df208ec163868908d71c8423586668b2710bc2128fa1233a16f22c8ce6b084e3f0a2c6c5e902e916262878e908b0b17941fe43a7868605da1bdc183074e0dec3b883668b030344017457da53238944fc4503952e087c5838a86828f051c281816192562fda0a3c161028e1b7c3eb4577a61e006a224ccf7031e105a1aec2eb068e131402a89de85c70dbc1f8818b02a1090605082408577090c22042918af6020c688801a83bb37ec15d896483a72814018841b1b9a0d1c4e5835d0062106c6e6829114b628141a389cb08920b8c19a855103ba293c0278ebd0b2a144c2438e6109d211344b492850816298c2bb80190afa0f4c75781d28afb294460e8f1a8aef17cc00c41dd85220772171c43b05c63af48ca8a5286bb0d74529456381062cfa2aec69114b5023e394808e8a3717cc28d412f8bd604ba192c51f1a71078619281e086a70d4c7e045318dfe04aa047c72b011d12de25b853081af173406b451b8a4a1702127c33b049d0f662c785c4814b0f64052441fa26e1dca1cfc39d073d0b0e1b182c287a7163c20f41798ebe05e21e7c3d3079d145e28b851a8aa743bc10f44cfa5aa0a2a07ac0f506a9047e2c3811e8943128426740ff80561efa000c00101fd00be01787928a834ad4145453d805e1de229dc58f10f114de2ba8fce8a670d3c88b44c780d6131a281c58f0fe9140637b8c0489fb161c6a74005800a0d5214cc29903c913e636d92e684bb097413944f38fe20a32277cddd033913ae948818289c74ac41ad44dba59e0792268d277043d13168ab828a897344340f444b3a11a0512254d10b0339129e82e8272894b3fd41ad449f9f06087a24dcdb704e5125656c819c88eb2b740c1446b88064072230c67700e1112e235836682171094085444994ba0a4434b8a5a852328141a389cb0062373420d8335046a0a445274235809e165405482348523106c1488dcc856b39ac3b842919f9a1abc52e4235847a013c22540319b9a106c19a8a05068e272c0188a5b046a297414886af149d0a4602782b4846b106c6e68449006300c434e8a4e83f7118445b40319b9a106c502834713960a4411c82350062045c0fd9111089a013c57085090902109494e403195c2373420d8a05068e272c19a8030807311d445b40318d22296401c803088eb2984230c055146d0a46502834713960cd420d8dcd065e2b8494f804f04da045c0fd8509253a013c1049111089a0a42225cb95056a486c87b44499f9a296a15ac23d056a30ca1aecb3f010608e41ae444397ee10c42c7894112550d7608d835d065d10de5649361043d109e390871d05920942211d15d1609065651990f30e8105b693e86bf0e6606541a089d882bb25740ae88d8802300440b6441b8022414220bc0110fc510260088954880b00448124401802214f20b8c01102e10ff60088d1c80af004402b403f802200fa056c01101590fe60088e3287ef00445be43ed80224b0a1efc01125d50f5600892c084a7004412943c780223a1a1e0c0111b510e9e0088c28874b004456a4391802242221bcc01106f10dfe008904a86fb0044821437b80223baa1b8c0111a450db6008859a86d700441bf4367802227ea1adc011155d0d560088928866300442cf432980220dea180c01106f90a360088a3084d70044563425f80221d82128c0110ec5087e0088acc83d3004453941e78022168a0f2c0111529071600885a0835b00442d2419d80222a120c1c011142d05de00889dc82b70044560414580222ae2095c01115a504a6135836f00a503d648e86911241037650c85bb141d035e3668fb71ec6220479140bf9b9e149405f8edd0f9e21142d740c9812a2154299854a818f1aa451040b38c0a2b0a047c6450c8e1e3a044c04f0b2a3982038c01114bd017e0088f9714bd01760088a31152a29248bf89dc808314d429b80d70f2500e62c18a530b1e294428e859514ae0c5c1ae92fb14b64a0c5028039076a298c51b870d0cf219d4706403986ba0cb2018c04f25f62b8c94f8031008208d401c8beb02aa02740e28e610a1e2e3201cc11700710106027826d06623fac10480398166351c8884031a53e013c8b680b317d614241b08329090a100c13682092221009e2c78e9c804b1a4434e8a1104be281a008c73104e6017c0ce8041006200640138cef018e01c45db8089076e1d4446d87e100ba023c02f819d007201c404483b70ea2237c44288db0fc2009400c80110b762bf46588e64811f017c0ce80390082) (q (ReplayFast.packedGroup 6 0x286c2da8c371405012e004833b143212a4201804a80db138420d81d7082e002419d92cd066a1abc25c859508ea042c275404b89c2106c004833b0162283c0eb841700964b3425483350e8a233442986af097216548298d9b019a31dc26d806d0976062a058c41700120cec02592cd0952138420d83350c1a172435187450966233442987e10d5e12e423a813b1416086c0588e008097002419d8a190952002419d804b141e105c50d841b05a201242e48745118e23445a98885032a002419d823f143506563a68c850c25012e25480090676105c50d8049083611243af83b51432012c64f80188097231c5a982e50e9d0126270841708360cd402584b3032a0b44138804902cf1aa425c4049809205261ad821f03060024253812785164d1c00c404989c20cd420d8417009612cc0ca818302920b441388fad0ebe059c093806b03ae087c0f486b90516015441985770c7a13b43c386930092056c6ae84708aef1894392412785a23eb4035818f03ae09c40f48d61036e0f3409385078d26056a0a4c335082e1384025819508360b44138840b07aa05243af81d71f5a162c0b3826500d6381403c414980120d6c10f86c5094e141c0a4875107060062283c4a7047e0d6a27dcd57022a15aa14dc0ef123d09c60278787053609c2270c00919ee166c0c144038b7e00621d7c21f22320a2a0cac0ad00960652165caf71405042e0278d9b1b5a072485784510215012e02584a9080633dc20b841b0da61d4c966853b09c1012e00484030676105c50d8cf700961b1420d83350a5e1b4c3a992cd03a2286435784b903160b2c1db8a028597282c1d78a1a8317160c02782cb0672055c00d806d03164c1a26ec29f11b10ce608c82cb8b0636b20b3c2cb053a44aa025c009094e13742838183067205dc02581e9004e12a4362821f1eca231c5a9823f12ba0a2a025c0090a0e060c19c86d304d6137425386c50ea6087c11f84fb02ce130c2bb86e900961d0446388d116a622146c185190c3115de65580188a0f1b4c96684e10ea6059c36992cd00120d0419d8cf709ba129c26186c50836105c29d84a9143217247b288c711a22d4c4428f411b0611d428c813b1bbe185a26ec3350836105c00484030676283c67b81d70da64b343a984e10977013c28385951b36370c6bb44038da602b21d7c0b700310a7e02a828a84c71a640f44149876e0a2a06fc39b0515002651a8417053e28bc20d82d10012037c306814904c61b8c3908403145a0ebc232c4af0a29100e00484b90d3a0a321d7c149082e0a7c517841b05a2098c371837d8e421374342426384c6037a163c01b1cd60b1c213848b0a29098e5198a01047e1d3413188d882930a7c51786d30291037e1468a33082e052414f8a2f0836280451480df0ebe0ed450e805511b21d3c37186d31c9d0a7e146800909c109b62bf9128837b22d45a985e90b76024a0a4c4b3001212e4354828c824f026c04f924c815715fc2b5400984da0a3467b80ab029228b409d8c3b09b600241ca8127259a28a4253846714020d1c32780a3095228cc8318b8b191e33241d78ee50dd21b9c0cc851882930a3409381138d2e4b32004c41b051a33dc00481d10396105c027833504da470c0a48079037a044a036ccdb00d900260048113851a049c25d40098012049c1468cf7015628a420b804f08360cd409d84db04da470c0a481c9014601e4987814d04be044c1f5426d851a049c0cad2cd0d4612ca004c12709e60a3409392cd08060a3467b841b082e14ec09380ab1452013c19a813b0392136c0a6829f01c2002400c4127851a33dc0558417009e280420d833505a2170c13881f104da1194495866503a206540738127231a1c5c3cf8110832b0a3467b80ab082e09b42218a01066a106c23286c5032a23343f0892b03a228cc254818b1b36358c50e858301f60df426d8c3b0ab5119622191c304de170c02782d104e207c4514872109da14242878a3320c6044403c918d03a20f9c0c58d9b143a160c61d8f3c84db106c20b828d19ee09bc19a804f05a212cc136878684df170c16882bd080e1bdc088426d809e4a142848111145a1a44146426380aa2872125c2d1013e142467184068413072c73541bda63615da004c0ab1452280420b83351b36358c2c7858301f612a426d85b711ee21745198b5f0f0a0022055c28d037a141c20b804f083616546048335049602ac08c9319003502ae125828d0bae105c20d83350b2a013c0eb8157181202ac3459225021609b410490ae8157105c0278595066a106c0eb8e85051a175c966826d09e61a5c1048a2d08a202aa125c41708360cd414685d7037a141c02785951812075c137801b0232177413184650495177620b804f08361654604828d037a141c19a81d70bae09bc00d85dd046e120c055842509e5177614685d709774b34201c697145909be0278402837b33dc2eb8417009e106c2ca8c0903ae0cd40de826f0807026c11d82331d0a28b48ae909d089e042a137c04f0b2a30240eb826f036a020c742426f8b2a013c0eb81570bba20ac0c68263049648947c98cda84c716540eb804f027608dc22880ab1d0906f62ca804f03ae055c604826f145a04ec98d8485090e3a1498081bd04c6063425d85e284df165402781d702ae09bc165909d1f3a1214136848700f2082420180e08bbb) (ReplayFast.packedGroup 6 0x622c7c733000a160e3d588b68823074c00482b50b6108d650887330d561aa419a89e3140e00247ef8234820b0414208821f028a060c0ce817701b21bc445c81e90b060024356807106ce1d7c72786c507bd160e45c856783d205147e684d98d5a0d9a208c4d90012163c2c1858f09b2159c55d89d7248210441cd8a428acf041445c858f09b216a42b386a9139916a645c859b8d5229d22c7c105142222e409044d9820a05941ebcfcd058108065218055157504863548a06820b04840048105043e05140c1819d02ee079414680710de208041b38d0307aa1364145420185b2087c100840319250416090800907ae04142c1ca870aef1ccc45b854980aa28ea082c3d7024200242a4891d1576041455e45498a920fdc4be454987ae048437880090a92001439988b7116a1e1457c87811a020e642bb856781b2159a2bbc9d1138e39a4084808f258d159e0048733116e2d7c64380188a93298435586a913fa340c53a43d78242002450d89c51416280439988b515f206e60928a02820b275c5478a2b0a3a041409b4121824206460388a0503a600e439941218ebe064410f8145030606740bb81e501b20ad41b386ad0de207a428086850a2631bc21d845116a2270438e824309ca247c0218121039e06e42f28c7500310ad63af82d106ae04e415a41919f9a0b047e680510de21d7c28985010d0a2d448ad89c10e4a1c74637845104861394362891f0872048402181cf090e06e4196861f00320f5c0c880cd1f0648cc53f86ab13d914fe1688c348a3316dc6e044db8d2a1ab40ad88ad03d10eb628c8abc85f717ac5838733087622d484886848513136c515422b85b203645af8bb1195e0bec26582890cbe17b48ac838c8273073c1e283ee8053036416c87cf0e5e47fc5b38bcf0456171c2e585391966080c1d6802901fa04e228ccaa914562cdc5214517909e216457c822b19a232cc11081f9025113261b281d101da055a032ce930c26185c26480650a3113f663785a8849307741248dfa831731bc4694169823613f40c5868102d113f62c18ae689d7273c1a38a0889c31d441da8f2689b7408c6e844a78b6e129c39940038a3a2d4c6c1800289a729045218a3b1cc628e225dd0c720bd12e6517902d1ba2291a20dd107089507ae35786970e6629bc21e85ae82170dbc085406380c607ac66841a3845a0fb2045ca930be62a0c20d8ef3160e022c15684d5034609da25aca090a3a282a259c51f1b1903fe07f865305f512a62db84a78bd2147c45b88b5117e041c5af886316a61c0c44284a70a6a16b4455879d07ea20ea253c5c709a511c628f8b890b6e32a2237c0bd0c2d001600288f888c72eb448844499a422842211c5f31ba1106e5ab8a92845b15ec0958457206907ae0f5822c882f115c93780830e0904262fd810901150fee5b583d8801f003c1fd85b287cf0f9c481869715210f9e565890315250f66485874d0bd22a321bec6130677179c2f48a98867312d428b43259712240c54642cb860601e2163cad714b1031e0638a2a8503075c2c5826484df00ec6f59056834f069c7ac426d84860a02125c28d051605c43ab417988ae15ec37c8513269e49bc4ba8485084601420a4c45710bd049e2df91d3064902b67c68094808f16fc4d24025830a24aa010c0471c01002600c8025043e00941458025004207940048183094e01262f9815c8043049c20b841b015a009402484e1066a072c0ad8149004212cc036c69303d100862bf818f0ebe075c0e582d11c9e01b48ee81790dea422c04181d90ade0b8c0108462829300940a441f783420a2a0e5c2d1015606ce5ff84af1bb633f20a0c45f0d0902ae168818f19ea05e4735908b0c0202aa093c41b015a00940c184e100120cd40a0835b094e049c10f41a180aa322a0c5c1cb067102962c7853b0276013c0eb80a520a502b601280ac809715fc0254167876e07da0a6c57f010609b43ef41138dd211ba05ecf411b061d34373851880db338469580e501790096004833b1406105c004833b1436286408984e1025a0edc0b384a9004a062c25c804f0276282c28e806d141e17240a6870d008e311c641406d804a01b2085c1d70b2a042a0c5c0250d5e4b32012c41702260124270841b022212e401286a909650096089841b09c2105c0128395066a0b447d680490222062c71d8cfc83171bdc1be4111822202741254167882e044c01283950092138420d83350316068425982cb02cd06861688fad0916028c6708667171a34ac0e880ef07ce41c416381b3071214fc0a8418ba59a002419d81130d5e12e405184ea8227002419d8a130226002419d8a13004a0e5402484e1082e106c19a82d10d3a1a4425c84b3009e09bc8e18407260e1c840e8850f00f1057e7b38018814b3a140da81b309fa01e41ec80a522d102c60d084a30f52057c2d585670f8d012e0419242804b02c4371804b082e002419d804909c2106c0c58ce11a5603940128a130146365425c8faf0cce1abc2198a1505a20b963908ddb0d09062e004833b0092138420b841b096613ac354869105a21c8425c8a130a120442058c04b00120cec02484e1082e062c05884b309d61aa42eb84b88163162c6708d2b01ca286405885488597013c2c787d90221062e004833b1436062c46c82ca8317002419d8a190f0a1d1406e80188163))) (q (q (ReplayFast.packedGroup 6 0x1014088846e808f000c0108273033a01c400c8409028a087c13586c70b7e3f7c14681a3075e0792014c29f043d0086001812b000613bc00180210052284452c809115762aa477a84ce8053000c014802f008e000c01087330d4622dc86c878521450246004804d9fbe16c2023c00309a100a63518a148043008453f80031bb100860108a59000600843518a5c8043000c095800307da0084017802904022aea017c33500124bec2d840298042000c11680030e6622dc5d8878516be00a4017839909e61a8c02692c7152500be3518ac88053000c39988b7005201543518a468053000c5688fdf0b71008694880038052000c0a2802f02b601b4017800302b6011c139802100120c441ad819d0306051406f810102d20242080c14502b6190c0c181770746048206fc643043e0d6c2e48355080a079428e8419088e1ecc3a888ab06260a82017c0210012000c0238101008e000c139821f005e0672010c003004201c2014c00300e10086001802903d205142838047000609cc1ad819d00520f5410f85c90306040414680df0042086c1b78b51039608843628741051623343ff8cd0843709cc0f4821f033a0d6c2e4814502ee036467985170515008610f835b0b920794088851d004104060c1803d01bf024413940298006011c014819c8123030414540298122056c233821f06b617240c181450d2a0d9c16880df051a00a40bb898103f2005c1454029843e0b6406d8273028a190c1ad85c906aa036401489390a4614841d0822b0ffa220446c81011d261c2c18d83bd00ae15845b184ca81bf087c0a2818306b602440ad869506ce190c2e483a301be05dc0b481e50a3a26b432d919881bf087c1ad85c901b2037c49c41219eae0062088c21f06b6172420287af03c902e67ef827102210246139821f005f0d6c2e48145117200640f2851b0b55000e001802f14fe1aa4532402f808e000c0178031001202e40488a108173011c01780310012000c09080918b624abc01ec53f007a014a017c04701222aec554802f142102460018733116e048404880550d5228e2026c72b009902462cd8003808e000c01880090122282453f85b11fbe2642048c0030012011c0188091157640845548a1101fe16c41a38fdf13ae2ad40cb8abd151e2aa448e902307021d3433c86731f51024602380030062002404885b11fbe093c0c98003008e00c400480910b623f7c1a380b902d21a444ec40b98006011c0488031001216c41a38fdf017203fc34885c905a22764548902f04e2147432a888111b2065207fc5c905de0bb45ed8d0881731a4455540918892286c04880091d3e2b9420d4091941e28642e488f90062002410d8a0b02ea1f843558eab13c603ec7f0400380062a1c2bb8a088007011c11c800315762aa4017cef51485000e023823908ce000c37f8733116e22d445f8b5f0f0a2ec45a98885049e0e64680802f07161a4455590ad158a20fc89b81071d26198405c80d90f6a1872017c733116e1e14680839916be1cb416e82df005e1a4485685348007011c11c8733116e2d7c3c28bb1048e000c02a8399009a22e4048404d8e52191c0264091963e28f2001c247008e1ccc45b8bb1071619c411c846711722ac45688733116a1e045a988b72062421454b80910a0622ac17a88670006305c66283ff00020b12026c645009a03fa123c0470e6622dc3c28b5f04721cb416d82d905ba0b7c52583991a0200bc29a85390b9243cc58e8e9f204e091c8594239941e1ccc50c8a1b025e282c45c844881871d7c0eb90150ac5023e1688d030ebe0d5c09c826904720c2c48b404781860514047815b008e01b22c1c6f51a05011e2c180c3011e011c0a2427185a20dbc138404782b61a541b38643033a087c0388f750d8a011c00c458381860e8e0c182db0515036e1d185d301b624e211ac11b0d02158a061c0c314fe023c4c840c3811e030c957420189d21cca061c08f046a030c55d8ab5123a1bfc100812d0b0616a43994201a54a080445b44e9916e015452140c3811e4abc04780c309d21a4435585950a2627dc0278ebd090e113c610803b14b513a606185950a26023c7c2869109d1160e0e985b1180e3af42e1888b031d13a602784e91a06296a061c235011e093c7c2869113b22b1462780c314b5104645b805514890bde2bd8513223619043168082849f1a445614235811e1122061c75f1eea0b4468186c5123e1b8c37a81c70185041668181390de9023e0478105049e0bdc11a836685ef1b440f486ad0289093e04781e504e606740a2821f048f00642d585bf0a35023e0478a87141210442bb408f820a023c36882c1046b1bc440d8cfb0299023e11a84110b5e171c0478abd151e28ac73492c702121ccc45b88b516be1e145d88b5315f2305c88e82f7049e2c0a047c5c70b0616bc11a84110de204140028733116e22d45af878515f21e041cc8d010b662a647518a35009a0b649638247011d16ce39988b70f0a34041cc88b50b661d7c16080eb1c9e0e5496e41ff8e6622d43c08b53198a07fa2e3c3d70b0716bc11a8411020a04b437f85830b1e00622d9ca530f022be45a9851d1cd2305c66283dd0946093c50f4583825a1bfc7e6801903364a8448285828b5f2aec2cd86f1093e340c53045ab8de21bac00c4235943223e4082812d0dfe08d42d4c8b70f56) (ReplayFast.packedGroup 6 0x15444088d905da079463686e30da61c84276815e85db0a2c11fc6d319c208fc16f41f983f207ee17f8a450d3e279a0fcc1f9140a07e453081fb03f30b440fc8a1b1432283c0b3c1670e650b1634e8a06845710c42ba822a83f307e456180b91e0210c4119c69d14e907e60fc80b88457250490741f98c36291434e90871471059e115801882530b6436390a100aa059c0d0815d076e23343fe88d9054e1b9c7f98125016102e60fc823304e601c40008233028a000c162828b04663f7c14680010ebe02e409481e4858b1d7c1b38035052f1ab40f441f98466087c0c1827302b607e414682ed051507e60008003046605140ad869303d2161c34a836704e6060c1458513043e015446c80710ebe340c7ba83570dc61d343a785e5076a131c31b41cb8e2218e2067c6c51aa902e6119821f030601543fe812502ee000400180b9019d04a6119821f030601543fe8003000215cc7ef81cb051a383c66880fb044215ac09480831e6230bc91740cf85b20b4410f8055076e1ff418d831d1632088407d81770252162c140912b10ee2fb2000c23300e208cc06784050306000c06d814502b60a2c34a83670d2607a40f2840504e60d6c10f835505b60154176885d11b20a344c4875111561d340bf841f0cf205dc466855f0a4e1fcc00081fd1655036e14582730306087c0ae82ff1fbe0a32067c2330006033c1d28e4307d9033e1198003028a033c0ad8273052e0a2c1198183028a087c00180550ffa314446687f3165623bc0fc83671fbe0a3466888ad01b50a5e0a288b909b60b141b340cf84e60d6c33886930d2a07a41b3815302ee060c14b81770c86060c10f828b07be0b6c02a8c51019e2364466898915d61fcc3e38b2b03fa00642f4852b1156015a176c0550ffa068433d8cd085bf087c02a88d90ea205741da914105190a5e10f835505161b343678055052e2364156898915d6151473e84a285bb20844308702858b0b440d942ad8d9e0cda14bc39b05b6173c06a8938849f3dd47c88296845717a41154233849e2aec119873282a715d4168804f06de170c0bf8ca502a508ce2748a1080df16ec0374153880e08cc0a9421b843622d2152c58314ed093e348824f001e284c150c4110e65093e007824e853b1d7c17b8f911ee90a5e2c38d03212e1bd2137c75f0dea1c7438f850b008d091e953807882873bec00c40df980e00ec1378eaf18de1b5c16790e681b7088409440358b0e144c06d81a31d5e0a7414b87251cd6073c0a1400f81be0a9400c80df0ce2000c12382a10d46247455486af14da390c54783fb0dd21b9c3998b6b116e22d43aa88630f022e242f48525001e00d2123c0df0dfe0fb406f86a314b2000c06f86a3048e161c05289d71fbe28ac1568a8f0e66323413842ad8176115c80b42a1a4ea037a138c5f319bd091e12980de83f707ec399422d8e6622dc02a8a4084032a5c51989df0aa643046de41218e6622dc02a8a4681bf006406f8a590242037c55b8abd15760b441008aa90bd208ac39942018006080411c8a8e84031d7c55d82031fbe28ac2f98733119222d41ca878101d6337c4eb40df8242037c1fb8aca81bf037c39940a580060dbc29d9053009e029498d811707a6006a06fc201024222dc45a88bf0f0a221406f8a5d045a094418686c50de21c742768332845b000c11682398ae644a43788bff103633ec7e18083109a15aa010ca4f0042294a116c67102df086c52940df8402037c45b80550242291c168816f116e1e14338822d117206cc6ad909883671b140d9422d916a2d4c1ec83250e9608ac10d8a8c845722fc44288b516a622dc3c28d5b0b761b140ca416f916e1e14354816f07da08b411588b482df000c10187410b6a05bc3f3422b8ce22a4c10dc78116a614942f9890b177a3314455827684071b143788cf48403298439988b502423f7c5a9800304021b82007c00f0b99080656482011f222b2430688b50ce205bc53a8021152e1fac894890f0a8d072e2c38513239a4cec0e5841684033dd42cd41218006048455e820114b22adc55d82c1040646ec554420395761d7c06d81a30b6a3abc0358741059e231c6a48b530dc639ac4858c0b070a2a3a100cab70ce2000c36282c1117208040d18a5884032a3c2f9852515762aa42dd8733020e1c0c45a41218936000c090849f08121aac1608203040227a2101d1bb13e508063af80db034616d4757806b0e820b3c4638d4916a61b8c735890b18160e144f7412182421aac4f4412180061b1424f84090d560b0432886cd11ea22e40d189ef024227ca0d1c75f01b6144c77f8eae81bf284435180df003105ce26a827681bf285450280df1422286400181730d52281c0d18aec83970e144268e6a834716d406e816f82de1684681417381be284447c8a1900061b1436686f119ea283c3548651140e390c505812182e61cca06fc0df142104463aa8a028203144c31140df8d56278a06dc5870076425c0288e6b0fb23524023c2c9003500863c08b530a4a240c4858cc518720ab413b4003800600841d280210006011c038800901233f7c2044047804201c40108273028a087c001826b0d8e011c0ce835b0b921d044688885118e2d4c46687f310a61a940f4818306aa10247ef828d05b2360c7a080db012204ec0bb80d919663a4c10185608123087c0ce835b0b92)) (q (ReplayFast.packedGroup 6 0x28ec86580ff07022dec440819481cb22dc02a82ef1481037622182d10da63c0467086691a5610cc88880e504222e34340827d20561bd447181f0811f005c2d883470062002400192af02fe0472037c06f011e01c40c1801700120cd4061817706860d9c16e815b028a005c00483350186060c0bb834306ce000c14e806c811f01bc00b8009066a074c061841b011e284c16e86911421023e00b833500de074c00480c308360d1c4ec80dd032e144c2bd8f750396023c332847c81bb01bc00b83350012074c061814e81832764044c69113ad01be037827306b602240608019043e16ec0c1801702ee01c41a18367098a0e4446688530b4e08fc0ce40c180de02be0ad82730306005c0048019013704b41ad821f06220a2c0608f2500aa09341dc83bb11b20d2c4c4843f10090226037835b02b609cc0c180170012000c0a2808902ee0d0c1b38071003217a404d806d039615d429b8b310ad214240b3409b85be0a2a044c3351caa300c2738609036e38da037c01700120c440b1864f0136006404488f9143628645078a13138a03742f481750d3a214c503822b09d602bc28f8c870b5a14d409a80d1093a0fd429e8617083a192c43f88230b4601ba044c019002e026c0b186ff068e27844ea89df13b223c42f485bb039213ac044869d1102236430b88ab030d07c636986f50e41072e227845318de45020e4c017068e08ac0cbc69d1399026e00b80310012026c5098c59032e0b1204dc017001200c404d812d0b62065c0ccc01909c60ccc37f85bb03322b145228a8125ae3c942f4851f03f106662dd831300aa236434e8a770dda37540c6c05511b2220473f8187833201920b3c1230c11058e22480030136005c0a7c347023b2764952835d116d026e00b803100120cd474d40878b62280a025c5bb14f900e62278d90802f053c00b804b007219c400c86ff010e04b40b18fc705ea01c408e80b8810f026c04387330436059a08ec58f023a28220b3c4b303ca2a5c50589d114f203862df8ca681733bcc54b408795a20c3450d4021856a1d7c0eb8359202a00841e2811702720fac12a82cf0c990086735801b0d0e1a14285824308b61c74888892b01c2095200bc0b9007207ec0a78163017200e4051848b009619c400c80170dfe2e342ed808707ee01c493e80211169053e05c80391f9a07ea0a6ca1d0c36280204ec92b048d01f6447890b15ee28f2025c16300e202e400b80390032058c025816700fa281437f8733116e22fc5e79061013a298204dc18306e60a2a03ec60101361b442bf81cd023205342b7900100fa25440f8814f0d0e336c0c681cb0c75059e5c08e6b003648f492f8bef269e221c15880b902ce1b7421a8e3e82cf11ac05c404b9702028c2b9912902ce026c30088eb009615ac0298329109a07240fd41679702006c44381fa82c7005c17b8038823b186c3998901023a28ea0afc1870e99047604488b6813b2944044cb5f02c6321a01cc11d00e20474145821f0306015442e815b04e600e400c8017017202240f4836f039e1d7c10f80550ffa0b6c0ad82730c0202741b9857f220204641c2863b0a220b4417185e2813b18040e7875f02b609cc2b988eb04ca18ec14685db1c262e341b34089839e1d7c145821f030601543fe839b05b6056c04e80b9028e0e2c0ce81e50b7e215c0bb803b180e02242fe81b5036e0d9c709828d06b209541f5818d0765047608e8a61023a281430d8a37023b00e400c80170172059c5628ad11436293408e839b02be2b44562809d0a26051c1c58a89153216fc42b89e10d3e165494d89fe82cf00e400c801702ce23e450c8a1314060cdc504839914160b141c5c1cf0ebe144c1c543998a3e16fc73487331de6111c45b839f0e0d0cde50980b9028e0b120b3c039002e006405c81670c362b0c119861b15861b4c7ba831d8d3e27f20b3c1cf0ebe1bfc5258901066e0c7451d8513071628f40b38732871718042bd863e866f02e40a3831c807300e419b438586ce25447098f3f05190dce0ce821f119e05da1b7cefb03c90cde00b80b9007a01c2199c23315850c7652283138d3a28e201cc039002e00f405c430d949a27844678a88861708ec90942f7817212ac36991dd06e50226289808885eb2b441398a1b05db186c52642dd8ebe0b4409c803c84ef015446c87fd05b60edc0d081a51b0a1ea2116c69f0d3a27aa01cc73300722812043c0871a563b6a0afc69d14ed00f6369826e802f00f40af801683f30b74463415f82be00f601e8a57007a298c01e8a6103f2006433886ff020e1cca01ec03d0459059e17a88b6807b1bfc0b38ad1003200f42538a86807b059c5688019017207e439988b516a62e2482380a3007a30aa0b3c167017207ec0fc41078b7622fc44288b516a617a43a688ab020e3a4c13b41fb8956230c406416785a207e40b383f683f307e417f828b03f607e60fc82ed002f06741ad821f0b92060c05c828b0912005a176c1f905da2a245688ab314363bd452642ed83f20bb41168733116e1e1450282f714c2172486b42f78a922a1a17acb5f0b7e312c3d542ed85da08b2177ca3b149604bc51e422d941e08b455842ed85a207e4176816714310bb637f82ef0c360bb454342ef8dfe28ec176c733095200620fcc1f902bf02e40c1815f05fe0a2a0afc07104e60b441ad821f0516) (ReplayFast.packedGroup 6 0x22d457c8b53116e2ec43c28017001e10040149061004200ac5568a2913aa2a3447382d91e8207b42fc8d7f081a128c3e6808f07ba070c53e86c9006e028c3a080cd03ce13c2015c0150e6622fc5e79061116a2be45a988b70f0a003c2008671010e028c06a88e7125e00ac05488bf110a22d45a98c3b144222ac30340d5802a1ccc45a878115f22d4c51789db205a2a4c16c88bb03da36f40b9874c810f22d43c08af916a622dc3c280150802037c7044021802e0054200801f001e1ccc45b805501aa00842be402b8d5e2732014c01f002a005c200812d010e036c25280150e6622dc5d8802b001e00a4070c0a30af900a645a8af916a622dc3c2802901bf02a406eca25025e288a06dc733116e01545208015002e100400f800f0e66008445b8055005a04b400a817b0051021e00a808701ba036c55640dd803e005439988b71762005c200805501aa00ac04388b515f22d4c3c2806f01521abc51040d58ee228f452086e31b31021e00f80150e66005c00784010043028c072401f80420bfc043801f0e6502a67a081ed01a9029e00a9190803f22d45a9801f002a00842be401f8152005c0078021002a097c20080a317de115c371868b0e9e1d3415e83b50bca03741808149014e0ff40d4801e81bb115c63980f90ae102a60108017002a04ec2be4021802e008404280088043005c00a8401001e0bcc01088f9141e28545008733116e22d43c28b531b0624bc7a0843f0c16280a010c015080200ec3998017001e0bcc45b88b50f0a2ec45a98af90056008405482d91e8207b405780d501b71abc53540d591ce362449784a31e520f72057c0a30fd22fbc11086e3063e1d3407d8584815322dc02a801705e6287201dc03b0e65022616c8055076e2d1201dc017027622dc02a8021005b1abc51c4021916e015400a8a46802f005409f802d002e02240048a130b6200ec00a8021082207aa016c697007500ae015802d112623f2049c51f01c1023e47384ad1a020f72044c089002a11d2044c0890077005401d8015142a005c0478009068e276c010843d2559023e00a81211429009e2fd83bb0ea1005e00b801515ba0054013808f068e276c34b89d8811f01bc044c697054101be00a812080d717047de403b95d22afa014c8b516a6005486c902d0125009e00a8401004e433434b919a804f009c00a8029027e0054004861b2569009e01380299426005456d4027804e005421b4027804200542008311025a00ec0148027257212542a085c900aa320442e888111b223347498aeb209a214c1dc8b0b0f160aa47558697152500ee0b48029802a4ab2010c0150255005e09f8015802e0054010803b002e008400480151f9a3732010c029002a005c00482b508960084018d107074e060a010c0170012005401482b50ebe0cd401081d70006405401a858b050225440ab80a901de39ac00d80790a160b3c12b864100d63eb2014c015002e00a4018803b8de20dea014c029002a005c0048fdf03f500a60148273002e00540048fdf0896060c1a1835b0622000c1b880da8053005c00a80091fbe16c462c4015802e002419a808f0112060c00a817706860d9c03882dd011e022400a806f02b609cc01481e903ca060c10f829f10ba050a014c0030306005c0bb80710686093c1b34015811201c4037808903ca005c19a8009011e02bc00a803b12a203540ad81e904e606740c1802910ba169400c40d58ebe075c80a858b050202a40ab801b01de142c97b892b21fd00ee00b8009066a023c05785950076051c0eb803d022e17f40a88d43209d02be04781d7002a005c00483350006162c05789510152055c14d826e8113023c00b8009066a035420d81d305ba022422440d5802e074c0448a13011e005c00a869f089502be3af80de8113023c00b83470b62074c00a89d9002e16c40e98009066a0b7400b83470b62074c04480158ebe0b4400b8009031e03ac0eb801518dd023e0378017011e060c139835b03ca1014057817706860d9c03880d505a2087c14f835b04e6087c44088d90da604d400c40d58306056c00181450d2605142978355043e0a2c32182db00aa0e6c293888111b21d44117854f083e2094466813d11221fcc3e3852909ee07f433182fd01aa0ab2057c0af011f023c50982c5002e01bc0478a1301ba286c3488a11210e282c5078ddf143223e425a833109d617240ba85590fc231b433c855681bb0b1450d86911422283c22184671416377c50c88f9002e0cd437f84b51412111c2e481750d3e214c3f089e31c0231dc2ad855707e6128406680fb0cf224cc2ef408f80de005c1a3808f01ba27444ea89e113b2065c23385eb002e0d1c47889df0c9e1bfc3698bf709d603fc2e483811156063426240dd811e047400b800900620d1c2d880dd0331047600b800900de00c404785b101ba04745628ab315123a8c54c8ad1149a006402a87b30676217433a8f36823b1b4c2d880dd0c9e04748188a9715622b0c8428a87125a0b44525801905b616dc1c0890b032a19cc6f38880823b1b4c23385b101ba193c16883450dfe04744908aab15222a0481780ff0b920e0435b8c6d032a22ac44a887f1136305c377411d8da616c4168811d05b6015444088d900320f6409a83250ce619e45468a7d0e963ea209ac33b0b76065208ec6d30c9e240451e8a41218e)))) (q (q (ReplayFast.packedGroup 6 0xa9c15581ee801f003c7c2402b8ebe00042b988a511d600ac63783c30bfe183c82c91330bb2082c81f402b8002040c1a78573114a0cac5fe807706ee44cc2cf80828053000410782071d5e0b2a013c00105a20d8c2b9913906be0c6428885d906ee0b5c0e7860f2092245c134400f8002003c2b988a5255e047c03b80990011005600286910f3a28ac85482e1076e33440068e4d0451003e0598f85001e009c004801902564abc0a983ad00021a444908ac5002a05b2013ca450d22290a007c00f1f0900860018abd1552005e2dd858c802b1d543488011820e2aaa007d2af001200042ba8099039610b459885690246182426f847c80134a7452d400385d600060c8801500060dfc00780011fbe0022007c00302b600541358263000600840bb8183001e0044015819d002a09ac13980170c9e119c145815b03ca147422386e506aa087c16d80550f06217446c85d1198a1d3c12c854f119a209442983c722de2e92008c003004205dc0078183043e0a2c008839b033a03645b680188043000c0ad802103d2005434c826a8043003c0018015002e0004004843d06fd005e00180150749003e0008009001e000c1ad8015030609cc00b81e500520dfa00fc45b2221005e001800f0002002400b8031003d005e007801500020024001850506fd003e001815b002a0e94001800f033a005413582730dca0004004818300320d6c10f85c9013617a428f81771e5e1d32007c015000609ac13986e506b6060c10f8017002a000c007826a803f02141b340018032000400f8015000609cc0c1821f06fe0a2c02a88d9004207942f9890b02ba1b8c3b8828c8043087c02a87fd05e60a340d0823119a100060018355043e00541358253000209cc00f818307da3f7c146860d028a02940bb81290515007e00a800304e609ac0c18021033a007c14581e502b60d5410f82db00aa0e6c46c80271e8a17e412c88cd0fe60f1c17c86490c96034c02b401f800600840ce8273002a09ac0ad86e50002060c10f837f05160684146823502ee0364201801e8043000c01080008057000c010c01504d6056c1d2900904c500462b98003002a0e94139826b02b61b940c1821f06fe0a2c804805503422364146874d0e9e08d41ab85e5076a15a449e845908560a142a54001802a000c1bf8003030600040088021080a087c139835b03ca00a4146815d051500a610f877105161b8c03d402184e6087c179828d03ee087c371868704420a2c1e88cd08023000c00a837f000609cc00a826b02b61b941ad8183043e004400bc1e509ba31b2008c00306b6060c10f8011033a172400b817701b20a2c00fc2db23ad005e001801504d6056c1318003043e09cc00a826b02b61b940c1816903ee0a32008c00302b600541358001001f03141314003802e000c50c802f002a000c8348017001e000c5688015159228643388fdf14660b640088a97003e2a1c3998b1f021222d45a98af9182e3d0404687dd00c6292a00fc003002e005456480a3010d004600180170022005456481df010d000e0018009002a007c50a80210d62112a00fc02b000500161dd80328007001400a8003015e2852001c003002a2b2c002802c8007007c0028019000600ec39988b70f0a239c00a8733116e1e146c388b516a6019c83289010be622ac014403b802e023c007402d8d6227fa014c01520ca420c81d81fe803f029c002c003003e001450d8a0b138a1ccc45a8af9002e3f7c0dc8a00800b0bb400f800300de001430d802c800b005c0078fdf0146001430d814d147641f481d8136803f005c00780150022042c00f80291429007e00b800f0022042c00a8cc1002e000c00780110216007c03780190d5e288453380491471007e11e877108423fac9104003802a004400b801f066a002400185b1083601344514003802e00441798003017613f200fc0a90032007c50d88f902221cca00fc019007602a400f8017001e02240c491e28113005c008814d03be1abc4e6809314ca15cc0448a38807702a400b801101b600ec01440a9803e00540088a15145e2b2c05480d513b6024c54185730179035600a801f01aa2b2a06dcec724422fba06ac011002a28bc50a857f017b022452340a9802a28542a880110c1a09dc523401f802e003c179801f015202be35889e28153005c008800f009a007c1798015003202a40578093210502be17986b1138502a600b800f05e6023e00a80e0809b0bcc822401f802e003c17980a68023005c0268009001e007c519801515922ac450c8401002240c439988b5117e2d4c57c87811ace22144978f410e9a11a4371882d011e29d45e18e49017a04b4100408f952e19c423380a3150e140c79992c68023005400f804d002e2b240478087002a004445a8af916a61004004800f143228cc16c80ae811f005400b801f159204ec043404d802a007c50c804d13be313c45a8b53002e1004047903109c241a2047c015003e286402689df002e0d1c00782f320d1013600f801515920134043c6af14e9013600f8a19002e00bc00b801f1562003c74f80a3152e2a1c17d8ad0806f356c3a085bf14f900867ef8016803f008400f8009002e3f7c62c402b8012013400b4021802e00bc00fc01f002a100400b800f0e6600845078a15141604bc50480a300531abc5034021803e005439988bf179e) (q (ReplayFast.packedGroup 6 0x2d4c05240bd8002340c2d0912e814b020c3af80350de2006410e86c5123e1d040ea85b50b7e0fe45448a3b102a288a041c70502f2020a01ac001006a025c7ba409b815e0032049c7330fda00da024c049012602f45318733116a2d4c18b896081270124128800d01261ccc45b8785203e1b143788fcd17fe270438f871d05a6143c147920081270124128800d00021bc47e68b5117fe270412184511f96025423b84730a950126000800d012602bc0038733116a22fc5a98af90f022f3c83080bd0136027402482a30de212ac40686d31e0207d40f9868908e6109a024c733116e02940248ab3157a28d45448e591d464aea024c04901ba28a205ec8b9001902be000834f05762ffc280817d08a202a60218532814f00045c085968127000400680a30126001c45c8733116a22fc5a98af90f022f3c830809b013a0294053804904ba2af2053c001001a028c0498a2b033e1aac4f240a58e6622d457c8b53116e1e1454c8a8d151e28945b28ed715d644dc79083b711760f745e484a2813b27844ea89c716d2274204dca4d1392431c50e8a3d0e9a32246de86e308762ddc2aa40938002023c1ca8fa11192143c36286f11ba5023e000819b069e0aec0518351207a140410c8293064102365d480008113147c789405b800246d46ad8b390d8a0e54670800a80ab016c556400f81120152006c00f001a2982007c00d14c6003c00c808d1242291455f87550e650236007800d15c1003e0068a5b00020034007884b1945019e000869f0d2e13344fc402190960002006c00d15864d74000800d1586003c1ba831c801b003456280210d2e2b2a010c001001a2b1400783750d3e27fa008c00103ae0d942bf8154801b004400680210032019c39988b500f62d4c1db83e680cf0064010800d0022003c01e8733116e2d7c03a8755157e2a4c1cc8a82807b00041a78dbf0b7a1b6458b8000804300040068011001e193c37f83750032023401e84b3011e1ccc45b88b516be1e1457c807500ce16fc0108ec3193e03dc29a408f800202341ba8047010901d6231890c808f0004081834f06ea00e4028804700ea0eac8ce8bfd084a31bc2268480808f00046a185bc807b00040078733116a2d4c023807d0dc6023c0ea83ab01e6176c75d854d08560e2401e408f8ebe023c219809c811f00044958f610cda085475780790a9a144404a84930981011e000875f069e040c6df892b0b7a10cc2ec8f610a9a130404a848f0cda31bc18283eb07d2073c023408d80020dd439988b7116a2f2c5af8b530f020c941ec83b70e96023404780890109023e000837500aa12cc95590b71742005a046ca2911fa005a044c001069e36fc0b0406f800224ac58b405580720cc40288589000200e4028834f1f4216f48ce8425090e0d8402a8666807300041a78598801b00440078019001a4ab406284950b7e01bc01c8733116e22d403d878516a62be457b8cd10e821c0433d8abe807300041a791b5007101be006800f255a031400c801116d601ba006c001003200440078375010a0314031800d0e6502161168a6f0d6a27da03dc8fd0eaa28ba01cc00100f60d3c2bd84cd11d60144439911f084a00e42b4847f118a124c313862918de448203dc0011f4608d4157406f84be01bc1da8073076e429c2f48a2880e700041a780570b7a01dc1958e3916f2048c76c81db04261052037c74f171239ba033ca81212a4592031c38b007901360008375069e030c0868123007900360008375117e2f3c45a8af9116e1e145af8bcb0aa2018c0068ef10099003645a8b53000a06f40068a2880c700041a780370d8a0dd4031862f10e6019c83083ab002e396c1788a7c80cf000483080171c8e29f444c8e5a80c700041a78965181a092437983cf060d015e000834f00e60eac0c291b70565003645a8af916a622dc1db800d15ed015638d8320809b005c5148f1119a1005e0018016807700041ba834f1b7e16f449584331ec233844394011801e0004522869f0d2e279c1ba8a46801f00240598001001e00440268ab5157a290c547891d14560a2434b8ab70092275c15b803a809b064c008800f00321a445228a2d08462a42024c73315f60492017c0010b0e096a008c00f00222ad455e8a43151e2474017803b94fe0e6400c402f8002003c0088abd156a006434e8a6d002a161c09582c31f0900560018a8f0be6247455485bb0e662f2c0ba4011801e00543488921158a2a440088a810e6639a428e88b7116a1e145de8ed7004215147798018802300041a78dbf00323e1429892af013201dc08f80110e6500862e98f16802b1a44522400f816600bc2a880210c1a003c55a8abd148624745158733116e22d45a98af9002a0edc1708b5315f201244ae400f83260084306802f001e15443488921148a2a0439988b7116a2d7c3c2804d1dae00ec3aa87aa809b291451683b705c22d4c57c814b009322ec5e481a50edd00be0178a590aba00be017804182563e149578b4f07160a4201dc51f0b7e321c5ec80d1008100ce00081030ebe0d3c09c80318d8a1bd4391402f816600867c2800900024abc02282050e6622fc5e790611796003c0178021003100be39988bf110a22d45a988b70f0a2d7c4608691148a2aac5408ed7107e17247908aeb1d2644dc1ee838d0cb6197432884a3083e14d43a7872d0bda) (ReplayFast.packedGroup 6 0x56000800f0ebe003419a8015010e36ec5fd80070afe075c4a88155023201fc16483f107de0e547d083b5096e0e5a043c015001e00ac0268f84806327fc1a489e0802b0004007800d066a0dd400a8019008241cc0138029255e16fc168875f0a26340c1c58f7500621b8c0af91050bca0ed4263911a8053288c1a089ce804f0004168875f0ae62294014802704d241c405081cf04ca0262020c0010afe075c0c78267008206dc1e68fa10a2235041cb40418002167413340158002003c1ba8040801f0004006800f01ba0004055800f802a021c7c2800f0109021e0008375040a0004001801500320dd406f800d25920cec2dd808701ea05d463280c110a61f844918131190e2f8a043c0010132003419a8dbf002a00641ba833b255e143c00085bb05a2247c0438c6f0e421b8c1ec8c8f11be0e54442879b0f41037e0008045255d02e62368268802b00040068015017203766dd8007010903464f9833f145102e60008015015700341ba802d0097001c957403b94520d044ea402d81820d04516869114550056000800d066a00547c2803b005a18bc43986d31a9a0212016c03901090056000800d06ea4abc0008b4f01520dd416883350396006400a804b2592021c3628383005902a600092150a65021e28486f30e4100b600086c5123e356c1d588d1110a08145c485e9076a185c0dd80e6802b00042ba80990a1e10b423e400d802a00345648087002a0034564802d14c2000415186b113f900b600a84d1001b0034064801514c2005455d802d0b35023e2cd8aba805b00540168a870dfe2b440068019011e02bc61580830171023e2538ab0805b005455d859b000200340168097011d00d63af8034811f00547c1406980020d3c0cd88ad011e09b40288fa102fa140480880a8805b00545688a4b001a00b455880190bd202bc6e88a32805b3dd40d140158156298c00a80dd0e6622dc00c802d0b7e02ac52e8b5f0a3e01a406f408b84a24c5c24b401581ba022c00a80e50afa00041098ccf01e60342072c00101ba022c00a86c501c9037e3aa8a368157037406f8733116e1e1407486c50e8202ac00c40e980020374045801501cb2ea42be4095800210cc7d0842b01e6150c04a8079041a09ec18383e307c238ba070c00106ca162c74740df8002005406e808b001a17842be40dd8116032400640898d8a022206dcb8109f903561e480008193036487484aa815716fc01640938002025c1b18579015603c427d81d924b61822045c01501160fb2016c90d0059022e049808b08c1024e00a809307d902ee0008573114a00a405d83631ff6151c02983391b02006c11d8fec8127000400c801501aa1b1436a891f1f4203241608001228a024a06ac00d002a0b04069c6f105a233d425782e481930054006809b05810296000834f1b7e1bc43af82b7020609b4849825720b609f403c809509261b0a04dc19f00010246000891f0de2221c5c08cfb269e006c98e80e88117003400a83d6809716fc02540558002015404585d91f41022e00086f10ebe15cc02a8eaf059e095c13d8621019211742b4405580aa1bc42b9854710ea1b0c0fa8b5080ab0b4411c8b8108ca33f2024c00112ca37ec12180a101c641da00ac00d00aa028c00a8019009212cc39988b70f0a30743a086c50cce102c06a40498002006400680550146005422b8bef0d161bf49108049011605245a08e4122fa0dac3628ec70125022e0008bef0d722ea2024c00d00920054061807b94ba1ac44f44055802a118400680490186102200ac00d00aa028c00c80150d8a01243998093116e077c5af878500ea022c3a040558002006400a86c500920154003807b0e6622dc45f8785179e1d04830808b8b7e00b203dc001002a01240068097081101560068049012100b654480d3147500560528049001a19c406d8019002a1ccc45f8bcf20c2015403d808b005a22d43c0875501bd01ee0008049001a115c03d8669041a052203dc2b9116a2be45a988b70f0a003404d881300f5026e51d899d1d85015600080490e6622dc3c28bcb001a19c4151805503be022c06e809b0eaa45843a040158092003405180150811037e4e48a1d04e228f200ac01901b6003400a80010b0e0d8c04c8dbf0bb210b428683030052130411b86c119f5005600680a30092100472184b90d46005206ec04925a9036e000800d069e3f7c06d85930ccd036e02484088117022c5654055880200dc00b8054814b0004006800706ca34cc052818a81a71d5454140a5813e1394006409b933a1b1c3aa8abc8093026c02486c5014a1ccc45b878525b1034633e88c880930034068809b01a6012206cd1f90001035639988b716be4d9a069c5130de233f45ff810105624912027c0010a2616541b4804f1d7a40343ec845101a6038c45840d18136003437f867111720fdc39988b502de0062052c0a50136012400680d10002144c06a8cfd04ea0a54149837881ab00042c388a5123d034600680d10091034e7358fab0035034600085130b0e47343788cfb005e025475791811e8e33f2052c09b001a012439988b70f0a029406185130de22ffc4e08019183a1d043628cfd02024912062c45117fd030e1a88000814b00042898587239a2d440be8243005e02548158eaf123e460467e409b80020034024809b000e1ccc45b88b50f0a))) (q (q (ReplayFast.packedGroup 6 0x18419340858bee0efc3a8403b80ce021401d850504860862000c16b000102661958000812f040c0004093856e0002048c5bd0001023e72d800081173aec0004085821e0002040d19d000101f61ba800080f713e400040758e120002039c533000101ae667800080cf34bc0004061914a000202fc0970001016e04c8000808b0114000405186120002027d05b0001012e833800080933e840004041a206000201dcdfb000100e68da8000806336fc000402f80c20002014c34f000100960798000804703c4000400380060d3200fc3a90001003610a800080170d8c000400986ca0002003c0070016002403d400b8002003419a8f39000e002452e86a314b1001e0008009001a002c011801f000e00c401c8dbb004a00ec0148299003217cc2df8b8b18ee320c066840b1eee396a014c00b005200bc00481df0af900ee4f68349139d00be000800d0012002c0038dbb00a2007c011825f00ae16f4014802f066215f42178f1e805f2c940394029800e0034004800b00d60092003c001001600240068029000e00bc35789eb067e2882017ca2f067e27e2014c00d066a00a40c5809f1a66002c00484e50af900a600f800b001200a40338fbc8053019c55f402593b60d244fc4023801600242be8001001a0024005801f014636d42e289f6803f002c004840880170024006800b003e3f9c06a86a320d9007e0008009008a03541f6401b800202ec75783a9213d005600087410e8616d41ca802f22d6008c056400b81860024006800b002a035491283412451005600080150aca46da00ac0090255002e0008009008a4ab2004c001001a0cd400f800b21d63ce4006800b003e002400a90eb00be0b1c0009155123e013a00ac001001a007c0058a6114c643ac00482510036009418b8015058e25845d488d90d8a1e1480f402580360034875805f0de200049a78cfb01c600941d89054804b0094048871c804b050428a401b800200348758a6100be3e5437f813b050e0c5c4b088db11b2214c03a80190f562942005c001003e00240068335004a006c6dd800700160adc0eb802901b246d401d86f71cd6010428886dd11f6199c1e08429036a038c12a40418002075c5fe8079211603b412a403b8ebe00ec28886dd0e3900ee04080008053000400f800d00360212005c0010036007c0068dbb000e25445fd804b00120cd401280d100520db426482c101b246d449580790cce30c421480e30016055c1048dd2805300040068335058203648da80190916016c7d08079118e002c0e88b5319c2039c1da832480370004012801f0012003419a82d100361d7c0149073008200ec029816b0e4a1c9c7358033012e12fc0e781c5072d00ee10180bd1a060e54371874300920062014c0010ebe0b4402282b7031e099c7d085111ae2467c73581b70781006e00480d5001a009400f801b011e01f4836803b013600a42e4808b0e821b14069408b801a41cc46688c70fc22d4c25d86a9013a0d04510407d803e0094004801b001a0cd403e836d00020b44069891f01da074442d815110364bfa03ec09b00110126428807c803700040048025003e003419a800701360cc4378801b018a000416884af1f4201243428b5108f20984390830f263a247a00dc00105a212bc7d080d5170a0c2c16687d908da006c03c81c700c2022c228920108721c5c243408b8906121438b838e804b00240648001001a007c01280859b76001c160404b93fa0cfc519402580020024168802500961d7c041805302d61e22025c00d003e0094020800901aa0cd402482d10096014c0d9830b013606b40148b8100363f5c0d683fd0ada006422e8fc3024e06c47ad404194660d044ef40258012007c00683350082024c1fb8025023204540c04025800201140068335009203540128ab118562a1c69a84710031012600082371b65009600080d505a201140d98b81004a206c00d4025804a11749a785710dc6179400c8cab02be29f2012c001008a038c0658159035e00646788037072a233446388531692134c69f80c6803f0004004800d066a021497d92e1004a028406c91b50092254400f88d3048207840e6835304aa24ac03c80e30852199a00fc001236a1bdc1e58685003e0cb2024c001236a144c2ca817d1772073408b80e302a100960008009001a021419a804925f64b8453182510142036472080a512a2022c49580250cca03b40ab81e306d9029600083351c82036453092e11a861104280817d03820914469811703560e5418282d3076a054418b80cf08f502860068085066a002497d89e90d562962024c001010a0024006833501864b8471b81dd079634dc08d8b990091021e48f80a4810b002406480091fbe02bc160404b9172002201cc9fd0692277a00ac001001a017c875884105060b1a007c4b1000100260078ceb001e0084004400f800200340078ac3002a277c1a489fd06ea1812016c6f5123e1c8a00ac00f158608cc0008007007202ca007c001001a005406e8015010a005400780471f090056000800d06ea00540168001002a0dd4025403380023e8489c912f20e20afc862401580020dd41688015001e1d7c0068335027200640198ac5157a1a4c152403380020dd41688033010e4abc6a486e301561a4453f80a1151d02ae5408a91014317cc0af408780020dd41618587255d) (ReplayFast.packedGroup 6 0x1c0018009002200540f48273002e067400981e50a3a02d400c80050dc61bec4b880fb00e50016003801303ca00640ce828b0012000c044809f0b7e14740078f150d0a001421d82591ada35ea009c009005213f437d845f0025005e01e800e802b001c044800904e6003c051801902ca067428f85bf03ca01c40148039002a1b8c25e401580121a147da845508a2010c03940118002001c139825f002201c400080070112000c0f4835b001e015c00c85bb0bd200540ce851f0a320164441839510a62c6c047401580d6003a008c001000e097c0388001001e015c1ed8090801f0004204800b800e002c06a80708017001c001809f011200640a28273003e0a2c005819d0a3e16fc76188cd118e2d4c5a48021051a05c41db801722323d0457b895d17b202145e4811301621f9469f8393073a09e2005c0090002001c1458019028a09cc010828d076e01c40058015002e0d6c007801b002205da00bc00301121da400e4015800e00241468019028a09cc00a8e7703c900560038089008a05dc005801f002e240c1ad88d90f0a0052010c0c30011007e0018089000e1b14363808d02890026003800900e1005e0018089003a35b457e40098002001c001815b074a03542e040038002001c1354001800603240038071000e09cc0448007004a0084004819d003216fc0a2801703d20f5400087ac802f001c0018019002e07940128023051a1bc46818367004e007c0bb40278ebe000c378821d0dae456c0204025800e022400b8009080a0d6c01181e500420a340ce80190b7e147c0a286ff04e602dc056851b1f6e069c1de8d451102236403240178112001c0a28009033a00642df8003002e020c1ea87ad004207a4000c853119a1d241ca84d90ebe000c00582d104ce00bc02981cf000239ac39240178112001c0108019028a00240ce835b002e00940f44021800e051400186f10d8a00843af821d03d2080c26c4021800e008c13981450012067400c800306b602b40f488b90041009601b87b71cc5008e0038071000e000c05785668043079400380890a3a1724146828b02e22da432a88d8802f22e40014009800e01c400380090916036401280d5003201241b3808f051a09cc00b80e1013a00840bb4017800e0024012848b009209cc047828d01b203541b38019008205dc00b802183ca007e10b828a802f000c00480a3004a122c024808b011e035406c807917023f4c0538e3b070e1b4c2c84011a5a60792004c00700e2001c00b8367051609cc0048177003e0a3400881e5042e0062008c01f002215cc0308003006a247c02a401f802e0044001802901b600c40434017800e0044038800305a23f7c02f875f19ea1c9c28880328023001c038800700220d9c1ad828b04e600240bb8145002e0a340b880190112027c19e83b70bd2257446d88d90ffe1e1418d8c6b226e3b5c790822301fa0e341f2868d0ece37d200bc00700220d9c0a2800300d20a5a008c007002e01c2004c00700e2001c0448011051a0a2c049835b0012008c13980190b7617a44ae88d90f0a1d141ca8050802f026c0014011800e024c1ad80090046000c03a80671fbe013c699801f19f200ec7f28099065e09cc0f2843b05a9000e0038071000e000c03e836702b6005c00380030032008400880270da609cc0f285f3033a147c14580471a86353403d828d02e2012403c83b70102010419a8c0102ed009e003802704e50046003800300fa0d9c00c8021033a0a2c139815b00560134031828d02e207a44a88007013e022411283b70a3e00440bb833d0c0617543fe864b16be1e144078f1d081d0046044875f0012075c00880fb023231fc03f87fd05921e1444c83f08057001c139800300320084013c0070112027c1ad819d0b7e3c0420580a50f590086003800302b6001c3698bf703d200843508366802f1a840f44003800e01c4003815b028a009c00380890032005c0ce85bf00061d7c0ad814504e6002c168802b03ca17cc64c802d020a07a2015c089000e067428f85bf0ebe0514139802b02e200b42f2803f1a063dd488d84bf006500fe003819d234207a2016c0070a3e0514321824b0dc6340c036402b800e0b44005875f028a04e45a7829100d9005e02d8007003209cc00b81e50be61494001809302b60514321805d05a2002c3af8097027200c40164017800e000c0ad8145002e009e34a8366802f00ac00580268007001c00c835b04e617a40ad828b0006067428f803f0142001c04f808904e60d6c0ce80ad03d2147c2f485bb028a190c37f8045002e035c0bb88530f8e02ac0df8c870f5a0ba417384130b0213d45a786cf107a02a47b184c3091902b60038089013e051473180a590a6005a001c00702b6000c050c0a106cd016e00383670142056a001c089013e001c145814500320d6c2dd82730bd2056c126805b051a05c401f83b712ba14b429588db11b21ffc3c28fb7226e3c8476b82ad071a201c26b82271b8e0c8c001813304fd016e003828b0dfe029402d84990157001c044809f04e60d6c2f485bb028a190c0f28525002e111c3f087c71af202fc62182e7088a135c27b88470a9e13fc18a8bc706f9029602d86d500ee002c1688b4f01521bcc24886c303e602e2050c0070d2a051204fc00706a90226003821e80df16fc0448740804b0094037409d8ae6)) (q (ReplayFast.packedGroup 2 0x6742df851f001e00240f28f15120500260ef80088003001c0048001001e002c1b380a301c205dc10b81e5013a01dc00692270db6012c4838094802302240018007000a0a34139828b06b600642dd85e912ba236c46c88df10a61e144428011196207a2008c0070012022400780a300de0672002c00700e2) (ReplayFast.packedGroup 1 0xe01c40038005002200641458273051a00041db80090006001c00583670d6607a2004c0070112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 6 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h64 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z4048,Z860,Z860⟩,(R u1 Z1659 1),Z2415⟩,⟨⟨(R u7 Z292 7),Z3759,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4117,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1848 u116 116),(R Z2620 u59 59)⟩,⟨⟨Z480,(R Z3911 u93 93),Z480,Z480⟩,Z1306,Z2035,(R u52 Z2860 52)⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,Z2257,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4065,Z898,Z898⟩,Z1720,Z2463⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3825,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),(R Z4136 u109 109),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),(R u52 Z2657 52)⟩,⟨⟨Z516,Z3927,Z516,Z516⟩,(R Z1347 u59 59),(R u57 Z2072 57),(R Z2908 u116 116)⟩,⟨⟨(R u7 Z701 7),Z3996,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,Z2273,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,(R Z4082 u93 93),Z937,Z937⟩,Z1751,Z2487⟩,⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1176,Z4155,Z1176,Z1176⟩,Z1952,(R u117 Z2742 117)⟩,⟨⟨Z555,Z3946,Z555,Z555⟩,Z1385,Z2156,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z760 u32 32),(R Z4014 u127 127),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1555 u32 32),Z2336,Z3443⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3721,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z980,(R (R Z4100 u32 32) u126 126),Z980,Z980⟩,Z1794,Z2560⟩,⟨⟨Z448,Z3886,Z448,Z448⟩,(R u57 Z1229 57),(R u71 Z1994 71),(R Z2805 u126 126)⟩,⟨⟨(R Z601 u5 5),(R Z3962 u109 109),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R Z2196 u59 59),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z791,(R Z4031 u127 127),Z791,Z791⟩,Z1630,(R (R Z2379 u109 109) u126 126),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3583,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4052,Z875,Z875⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2432 u109 109) u127 127)⟩,⟨⟨(R u7 Z296 7),Z3767,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),(R Z4122 u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1857,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z493,Z3915,Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),Z2043,(R u52 Z2871 52)⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,Z2261,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4069,Z916,Z916⟩,Z1725,Z2469⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3833,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4140,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R u52 Z2661 52)⟩,⟨⟨Z525,Z3933,Z525,Z525⟩,Z1365,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,Z2283,Z3415⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z947,(R Z4087 u93 93),Z947,Z947⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,(R Z4163 u126 126),Z1198,Z1198⟩,(R u7 Z1967 7),Z2767⟩,⟨⟨Z566,Z3950,Z566,Z566⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z769,(R Z4018 u93 93),Z769,Z769⟩,(R (R Z1583 u93 93) u127 127),Z2341,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3735,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),(R Z4104 u109 109),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1800,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z454,Z3899,Z454,Z454⟩,(R u57 Z1235 57),(R u71 Z2003 71),Z2815⟩,⟨⟨(R u6 Z635 6),Z3966,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨⟨(R u1 Z802 1),(R Z4035 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1635,Z2385,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z4056,Z884,Z884⟩,Z1698,Z2439⟩,⟨⟨(R u71 Z302 71),Z3778,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1881 117),(R u52 Z2649 52)⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,Z1322,Z2051,Z2893⟩,⟨⟨Z682,(R Z3988 u93 93),Z682,Z682⟩,(R Z1453 u61 61),Z2265,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z4074,Z924,Z924⟩,Z1733,Z2475⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3841,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4145 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1938 70),(R u52 Z2665 52)⟩,⟨⟨Z530,(R Z3937 u127 127),Z530,Z530⟩,(R Z1373 u123 123),Z2124,Z3052⟩,⟨⟨(R u71 Z727 71),Z4004,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1531 u93 93) u126 126),(R Z2301 u61 61),Z3425⟩⟩,⟨⟨⟨Z188,Z3708,Z188,Z188⟩,⟨(R u52 Z955 52),(R Z4091 u32 32),(R u52 Z955 52),(R u52 Z955 52)⟩,Z1775,(R u52 Z2542 52)⟩,⟨⟨Z425,Z3878,Z425,Z425⟩,⟨Z1207,(R (R Z4167 u126 126) u127 127),Z1207,Z1207⟩,(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨Z576,(R Z3954 u32 32),Z576,Z576⟩,Z1403,Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z777,Z4022,Z777,Z777⟩,Z1616,Z2346,Z3489⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3743,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1003 u116 116),Z4109,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z463,Z3903,Z463,Z463⟩,Z1275,Z2017,(R u117 Z2833 117)⟩,⟨⟨(R u6 Z644 6),Z3972,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨⟨(R u65 Z821 65),(R Z4039 u109 109),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1639,Z2392,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z4061 u126 126),Z894,Z894⟩,Z1710,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z310 71),Z3817,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),(R Z4131 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,(R u52 Z2653 52)⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,Z1336,Z2061,Z2900⟩,⟨⟨(R u7 Z694 7),Z3992,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,Z2269,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,(R Z4078 u93 93),Z929,Z929⟩,Z1744,Z2483⟩,⟨⟨(R u1 Z376 1),Z3860,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4150,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1947 70),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨(R Z551 u44 44),Z3942,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1378,(R (R Z2141 u44 44) u58 58),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z735,Z4010,Z735,Z735⟩,Z1549,Z2331,Z3434⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3715,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z969 52),(R Z4095 u32 32),(R u52 Z969 52),(R u52 Z969 52)⟩,Z1783,Z2551⟩,⟨⟨Z437,Z3882,Z437,Z437⟩,(R u57 Z1220 57),Z1979,(R u117 Z2785 117)⟩,⟨⟨Z580,Z3958,Z580,Z580⟩,Z1407,(R Z2192 u44 44),Z3307⟩,⟨⟨Z786,Z4026,Z786,Z786⟩,Z1626,Z2366,Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3754,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4113,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1832,(R u52 Z2600 52)⟩,⟨⟨Z472,Z3907,Z472,Z472⟩,(R Z1292 u58 58),Z2025,Z2839⟩,⟨⟨(R u6 Z651 6),(R Z3976 u126 126),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1423,Z2253,Z3327⟩,⟨⟨Z845,Z4044,Z845,Z845⟩,(R u1 Z1650 1),Z2399,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4049 u93 93),Z863,Z863⟩,(R u65 Z1670 65),(R (R Z2429 u109 109) u127 127)⟩,⟨⟨(R u7 Z293 7),Z3760,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4119,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1849 u116 116),Z2639⟩,⟨⟨Z481,(R Z3912 u93 93),Z481,Z481⟩,Z1309,Z2038,Z2862⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,Z2258,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4066,Z900,Z900⟩,Z1721,Z2464⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,⟨(R u7 Z1122 7),(R Z4137 u109 109),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),(R u52 Z2658 52)⟩,⟨⟨Z519,Z3928,Z519,Z519⟩,(R Z1348 u59 59),(R u57 Z2074 57),Z2909⟩,⟨⟨(R u7 Z703 7),(R Z3997 u109 109),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2274,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,(R Z4083 u93 93),Z939,Z939⟩,Z1754,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1187 u32 32),(R Z4156 u126 126),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1958,(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,Z1389,Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z763 u32 32),Z4015,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1565,Z2337,Z3445⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3722,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,(R (R Z4101 u32 32) u127 127),Z988,Z988⟩,Z1795,(R Z2566 u58 58)⟩,⟨⟨Z450,Z3895,Z450,Z450⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2806⟩,⟨⟨(R Z602 u5 5),Z3963,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,Z2201,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1631,(R (R Z2380 u109 109) u126 126),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,Z4053,Z876,Z876⟩,Z1693,(R (R Z2434 u109 109) u127 127)⟩,⟨⟨(R u7 Z297 7),Z3769,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),(R Z4123 u109 109),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1863,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z495,Z3916,Z495,Z495⟩,(R (R Z1319 u89 89) u122 122),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3985,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1445,Z2262,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3642,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z4070,Z919,Z919⟩,Z1727,Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4141,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1925 6),(R u52 Z2662 52)⟩,⟨⟨Z526,Z3934,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2289,Z3417⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,⟨Z950,(R (R Z4088 u93 93) u126 126),Z950,Z950⟩,Z1772,(R u57 Z2503 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3875,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1200,(R Z4164 u127 127),Z1200,Z1200⟩,(R u7 Z1968 7),Z2768⟩,⟨⟨Z568,(R Z3951 u93 93),Z568,Z568⟩,(R Z1400 u32 32),(R (R Z2167 u105 105) u122 122),Z3231⟩,⟨⟨Z771,(R Z4019 u32 32),Z771,Z771⟩,(R (R Z1584 u93 93) u127 127),Z2342,Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3737,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1000 u116 116),Z4105,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u52 Z1802 52),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z457,Z3900,Z457,Z457⟩,Z1269,(R u71 Z2004 71),Z2823⟩,⟨⟨(R u6 Z638 6),Z3967,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨⟨(R u1 Z808 1),Z4036,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1636,Z2388,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z4057,Z886,Z886⟩,Z1701,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3787,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1884 117),(R u52 Z2650 52)⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,Z1328,Z2054,Z2894⟩,⟨⟨Z686,(R Z3989 u32 32),Z686,Z686⟩,(R Z1454 u61 61),Z2266,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,(R Z4075 u126 126),Z925,Z925⟩,Z1736,Z2477⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4146 u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1941 70),(R u52 Z2666 52)⟩,⟨⟨Z533,(R Z3938 u127 127),Z533,Z533⟩,(R (R Z1374 u89 89) u123 123),Z2135,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4007,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1532 u93 93) u126 126),(R Z2302 u61 61),Z3427⟩⟩,⟨⟨⟨Z189,Z3710,Z189,Z189⟩,⟨(R u52 Z964 52),(R Z4092 u32 32),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1777,(R u52 Z2545 52)⟩,⟨⟨Z431,Z3879,Z431,Z431⟩,Z1210,(R u7 Z1976 7),(R u117 Z2780 117)⟩,⟨⟨Z577,Z3955,Z577,Z577⟩,Z1404,Z2183,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z778,(R Z4023 u109 109),Z778,Z778⟩,Z1617,Z2348,Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3746,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z4110,Z1009,Z1009⟩,Z1826,(R u52 Z2595 52)⟩,⟨⟨Z466,Z3904,Z466,Z466⟩,Z1281,Z2019,(R u117 Z2835 117)⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,Z2250,Z3323⟩,⟨⟨(R u65 Z824 65),Z4040,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2394,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R Z4062 u127 127),Z895,Z895⟩,Z1715,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3818,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),(R Z4132 u109 109),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),(R u52 Z2654 52)⟩,⟨⟨Z510,Z3924,Z510,Z510⟩,(R Z1344 u59 59),Z2063,Z2901⟩,⟨⟨(R u7 Z695 7),Z3993,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2270,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,(R Z4079 u93 93),Z931,Z931⟩,Z1746,Z2484⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),(R Z4151 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1949 70),(R u117 Z2729 117)⟩,⟨⟨(R Z552 u44 44),Z3943,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1379,(R Z2142 u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z739,(R Z4011 u126 126),Z739,Z739⟩,Z1550,Z2332,Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3716,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,(R Z4096 u32 32),Z972,Z972⟩,Z1784,(R u52 Z2553 52)⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u117 Z2786 117)⟩,⟨⟨Z590,Z3959,Z590,Z590⟩,Z1408,(R (R Z2193 u44 44) u59 59),Z3308⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,Z1627,Z2368,Z3503⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3756,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1037 117),(R Z4114 u109 109),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1836,(R u52 Z2601 52)⟩,⟨⟨Z474,Z3908,Z474,Z474⟩,(R Z1293 u58 58),Z2028,(R u117 Z2844 117)⟩,⟨⟨(R u6 Z653 6),(R Z3977 u127 127),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1424,Z2254,Z3328⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,(R u1 Z1653 1),Z2401,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,(R Z4050 u32 32),Z868,Z868⟩,(R u65 Z1673 65),(R Z2430 u109 109)⟩,⟨⟨(R u7 Z294 7),Z3762,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4120,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1850 u116 116),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z484,(R Z3913 u32 32),Z484,Z484⟩,Z1312,Z2040,(R u52 Z2865 52)⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1436,Z2259,Z3339⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z4067,Z907,Z907⟩,Z1722,Z2466⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3829,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R (R Z4138 u109 109) u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1921 6),(R u52 Z2659 52)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,Z1354,(R u57 Z2076 57),(R Z2910 u116 116)⟩,⟨⟨(R u7 Z704 7),(R Z3998 u109 109),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1502 u32 32),Z2275,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3684,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4084 u93 93),Z942,Z942⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨Z1194,(R Z4157 u127 127),Z1194,Z1194⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨Z557,Z3948,Z557,Z557⟩,Z1390,Z2161,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z766,Z4016,Z766,Z766⟩,Z1566,Z2339,Z3446⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3724,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4102,Z994,Z994⟩,Z1798,Z2586⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,(R u57 Z1232 57),(R u71 Z2000 71),Z2811⟩,⟨⟨Z607,Z3964,Z607,Z607⟩,Z1413,Z2205,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1633,Z2382,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,(R Z4054 u109 109),Z880,Z880⟩,Z1694,Z2435⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3771,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),Z2048,Z2887⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),Z2263,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4071,Z921,Z921⟩,Z1730,Z2471⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4143,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1926,(R u52 Z2663 52)⟩,⟨⟨Z527,(R Z3935 u126 126),Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1529 u93 93) u126 126),(R Z2297 u61 61),Z3422⟩⟩,⟨⟨⟨Z164,Z3696,Z164,Z164⟩,⟨Z951,(R (R Z4089 u93 93) u127 127),Z951,Z951⟩,Z1773,(R Z2511 u53 53)⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,⟨Z1202,(R Z4165 u126 126),Z1202,Z1202⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨Z574,(R Z3952 u93 93),Z574,Z574⟩,(R Z1401 u32 32),(R (R Z2168 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,(R (R Z1586 u93 93) u127 127),Z2343,Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3739,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u116 116),Z4106,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,Z1270,Z2011,Z2824⟩,⟨⟨(R u6 Z641 6),Z3968,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨⟨(R u1 Z811 1),Z4037,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1637,Z2389,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z4059,Z889,Z889⟩,Z1704,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z308 71),Z3793,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u117 Z1890 117),(R u52 Z2651 52)⟩,⟨⟨Z504,(R Z3921 u109 109),Z504,Z504⟩,Z1330,Z2059,Z2895⟩,⟨⟨(R u7 Z688 7),(R Z3990 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2267,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,(R Z4076 u127 127),Z926,Z926⟩,Z1741,Z2479⟩,⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4147,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1944 70),(R u52 Z2667 52)⟩,⟨⟨Z539,Z3939,Z539,Z539⟩,Z1375,(R (R Z2138 u44 44) u58 58),Z3097⟩,⟨⟨(R u71 Z730 71),Z4008,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2329,Z3432⟩⟩,⟨⟨⟨Z190,Z3712,Z190,Z190⟩,⟨(R u52 Z966 52),(R (R Z4093 u32 32) u109 109),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1778,Z2547⟩,⟨⟨Z433,Z3880,Z433,Z433⟩,Z1212,(R u7 Z1977 7),(R u117 Z2782 117)⟩,⟨⟨Z578,Z3956,Z578,Z578⟩,Z1405,Z2185,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1622,Z2351,Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3749,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1015,(R Z4111 u126 126),Z1015,Z1015⟩,Z1827,(R u52 Z2597 52)⟩,⟨⟨Z468,Z3905,Z468,Z468⟩,Z1290,Z2022,(R u117 Z2836 117)⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1421,Z2251,Z3324⟩,⟨⟨(R u65 Z830 65),Z4041,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),Z2396,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,(R Z4063 u93 93),Z896,Z896⟩,Z1716,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),(R Z4133 u109 109),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),(R u52 Z2655 52)⟩,⟨⟨Z512,Z3925,Z512,Z512⟩,(R Z1345 u59 59),(R u57 Z2067 57),(R Z2906 u116 116)⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2271,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,(R Z4080 u93 93),Z933,Z933⟩,Z1747,Z2485⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),(R Z4152 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1950 70),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨(R Z553 u44 44),Z3944,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1383,(R (R Z2143 u44 44) u58 58),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z746,(R Z4012 u126 126),Z746,Z746⟩,Z1552,Z2333,Z3439⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3718,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z978,(R Z4098 u32 32),Z978,Z978⟩,Z1786,(R u52 Z2554 52)⟩,⟨⟨Z442,Z3884,Z442,Z442⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2791⟩,⟨⟨Z596,Z3960,Z596,Z596⟩,Z1409,(R (R Z2194 u44 44) u59 59),Z3309⟩,⟨⟨Z789,Z4029,Z789,Z789⟩,Z1628,(R (R Z2376 u109 109) u126 126),Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3757,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1051 u69 69) u93 93),Z4115,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R Z1846 u116 116),Z2606⟩,⟨⟨Z477,Z3909,Z477,Z477⟩,(R Z1294 u58 58),Z2033,(R u117 Z2845 117)⟩,⟨⟨Z656,(R Z3978 u127 127),Z656,Z656⟩,Z1425,Z2255,Z3331⟩,⟨⟨Z854,(R Z4046 u126 126),Z854,Z854⟩,(R u1 Z1655 1),Z2404,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z4051,Z873,Z873⟩,(R u65 Z1679 65),(R (R Z2431 u109 109) u127 127)⟩,⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),(R Z4121 u126 126),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1851 u116 116),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z490,(R Z3914 u32 32),Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),Z2042,(R u52 Z2866 52)⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2260,Z3341⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z913,(R Z4068 u109 109),Z913,Z913⟩,Z1724,Z2468⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),(R (R Z4139 u109 109) u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1923 6),(R u52 Z2660 52)⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,Z1356,(R u57 Z2078 57),(R Z2911 u116 116)⟩,⟨⟨(R u7 Z706 7),Z3999,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1505 u32 32),Z2280,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,(R Z4086 u93 93),Z945,Z945⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4162,Z1196,Z1196⟩,(R u7 Z1965 7),Z2764⟩,⟨⟨Z560,Z3949,Z560,Z560⟩,Z1391,(R (R Z2164 u105 105) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z768,Z4017,Z768,Z768⟩,(R (R Z1582 u93 93) u127 127),Z2340,Z3456⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3733,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1799,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z453,Z3897,Z453,Z453⟩,(R u57 Z1234 57),(R u71 Z2002 71),Z2814⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,Z1414,Z2214,Z3317⟩,⟨⟨(R u1 Z798 1),(R Z4034 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1634,Z2383,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4055,Z882,Z882⟩,Z1695,Z2437⟩,⟨⟨(R u71 Z301 71),Z3773,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1879,(R u52 Z2648 52)⟩,⟨⟨Z500,Z3918,Z500,Z500⟩,(R Z1321 u122 122),Z2049,Z2888⟩,⟨⟨(R u70 Z679 70),(R Z3987 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),Z2264,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z922,Z4073,Z922,Z922⟩,Z1731,Z2473⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3840,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4144,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1935 70),(R u52 Z2664 52)⟩,⟨⟨Z528,(R Z3936 u126 126),Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4003,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1530 u93 93) u126 126),(R Z2299 u61 61),Z3424⟩⟩,⟨⟨⟨Z187,Z3707,Z187,Z187⟩,⟨Z954,(R Z4090 u32 32),Z954,Z954⟩,Z1774,Z2541⟩,⟨⟨Z424,Z3877,Z424,Z424⟩,⟨Z1204,(R Z4166 u127 127),Z1204,Z1204⟩,(R u7 Z1973 7),Z2771⟩,⟨⟨Z575,(R Z3953 u32 32),Z575,Z575⟩,Z1402,(R Z2169 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1615,Z2345,Z3486⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3742,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u116 116),Z4107,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u52 Z1811 52),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,Z1272,Z2016,(R Z2829 u53 53)⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,(R Z2221 u123 123),Z3321⟩,⟨⟨Z814,Z4038,Z814,Z814⟩,Z1638,Z2390,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4060,Z892,Z892⟩,Z1707,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3816,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),(R Z4130 u126 126),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1900 u69 69) u109 109),(R u52 Z2652 52)⟩,⟨⟨Z506,(R Z3922 u109 109),Z506,Z506⟩,Z1334,Z2060,Z2899⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,Z2268,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,(R (R Z4077 u32 32) u93 93),Z928,Z928⟩,Z1742,Z2482⟩,⟨⟨(R u1 Z373 1),Z3859,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1946 70),(R u52 Z2670 52)⟩,⟨⟨(R Z550 u44 44),Z3940,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1377,(R (R Z2140 u44 44) u58 58),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4009,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1547,Z2330,Z3433⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3713,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z967 52),(R Z4094 u32 32),(R u52 Z967 52),(R u52 Z967 52)⟩,Z1780,Z2548⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,Z1213,(R u7 Z1978 7),(R u117 Z2783 117)⟩,⟨⟨Z579,Z3957,Z579,Z579⟩,Z1406,(R (R Z2191 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z784,Z4025,Z784,Z784⟩,Z1624,Z2354,Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3750,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),(R Z4112 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1830,(R u52 Z2598 52)⟩,⟨⟨Z469,Z3906,Z469,Z469⟩,(R Z1291 u58 58),Z2023,Z2838⟩,⟨⟨(R u6 Z650 6),(R Z3975 u126 126),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1422,Z2252,Z3325⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4042,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1649 1),Z2398,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z4064 u32 32),Z897,Z897⟩,Z1718,Z2462⟩,⟨⟨(R u71 Z313 71),Z3824,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,(R Z4134 u109 109),Z1105,Z1105⟩,(R u6 Z1915 6),(R u52 Z2656 52)⟩,⟨⟨Z513,Z3926,Z513,Z513⟩,(R Z1346 u59 59),(R u57 Z2070 57),(R Z2907 u116 116)⟩,⟨⟨(R u7 Z700 7),Z3995,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2272,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R (R Z4081 u93 93) u109 109),Z935,Z935⟩,Z1748,Z2486⟩,⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1951 70),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z554,Z3945,Z554,Z554⟩,Z1384,Z2154,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z752,(R Z4013 u127 127),Z752,Z752⟩,Z1553,Z2335,Z3441⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3719,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,(R Z4099 u32 32),Z979,Z979⟩,Z1789,(R u52 Z2557 52)⟩,⟨⟨Z443,Z3885,Z443,Z443⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2792⟩,⟨⟨Z599,(R Z3961 u109 109),Z599,Z599⟩,Z1410,(R (R Z2195 u44 44) u59 59),Z3310⟩,⟨⟨Z790,(R Z4030 u126 126),Z790,Z790⟩,Z1629,(R (R Z2378 u109 109) u126 126),Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3758,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,Z2607⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,(R Z1295 u58 58),Z2034,Z2859⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1426,Z2256,Z3333⟩,⟨⟨Z856,(R Z4047 u127 127),Z856,Z856⟩,(R u1 Z1656 1),Z2413,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470577 ok2470577)
