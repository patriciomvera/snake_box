import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1204359) (lf 96716463925156082222497824) (lf 17249067257) (lf 1204359)) (node (lf 84626873552489231146975240) (lf 16174948553) (lf 16912449543) (lf 84626873552489231146975240)) (node (lf 837765199746654370) (lf 17114587355) (lf 131954281152576) (lf 837765199746654370)) (node (lf 66524816023577) (lf 140203907735727) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 900799099506311300) (lf 117111747322053) (lf 3195149) (lf 900799099506311300)) (node (lf 8117414157133615939732) (lf 117112082825364) (lf 14630469649) (lf 8117414157133615939732)) (node (lf 12819226795) (lf 1153043565163184288) (lf 119861129461846) (lf 12819226795)) (node (lf 855787295844221098) (lf 1153054011731607728) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 1433759) (lf 114362699792520) (lf 3522881) (lf 1433759)) (node (lf 12013854883) (lf 5704851481) (lf 16107044888) (lf 12013854883)) (node (lf 12550824099) (lf 66527500509225) (lf 139654620758136) (lf 12550824099)) (node (lf 139100906021021) (lf 876635) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013756563) (lf 15906513101) (lf 14228168788) (lf 12013756563)) (node (lf 100617059377319) (lf 16980353243) (lf 139650057355316) (lf 100617059377319)) (node (lf 828762948696850582) (lf 139104127639757) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106115691405487) (lf 1153061708313116862) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 1597587) (lf 96718788228420168508112928) (lf 17249050873) (lf 1597587)) (node (lf 120409073901723) (lf 14295916739) (lf 1187864) (lf 120409073901723)) (node (lf 12684992683) (lf 14967038111) (lf 116561655005256) (lf 12684992683)) (node (lf 106115288703145) (lf 140203773485263) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 9887797121271134814212) (lf 7822338331541218279556) (lf 3424553) (lf 9887797121271134814212)) (node (lf 12819095707) (lf 122060220809414) (lf 16643981329) (lf 12819095707)) (node (lf 16040583343) (lf 1933508) (lf 128657491050586) (lf 16040583343)) (node (lf 855786745484361882) (lf 2039929) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 139273) (lf 120410282221763) (lf 3482023) (lf 139273)) (node (lf 95119098552483) (lf 121510733439179) (lf 98967321215016) (lf 95119098552483)) (node (lf 1387141674337476628) (lf 130307900137643) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 139101174472877) (lf 141304224653533) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 117110136348821) (lf 7449747535) (lf 17046741118) (lf 117110136348821)) (node (lf 12282290339) (lf 121510733455517) (lf 136351656640566) (lf 12282290339)) (node (lf 31339772813353) (lf 139104396091597) (lf 31339772813353) (lf 31339772813353)) (node (lf 140200686117039) (lf 70927023841393) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 1220741) (lf 13624729795) (lf 17249018097) (lf 1220741)) (node (lf 10805813403) (lf 14430134419) (lf 12482723857) (lf 10805813403)) (node (lf 12684992677) (lf 140202699612367) (lf 138551887888456) (lf 12684992677)) (node (lf 1116998273120780456) (lf 9372026984762365821102) (lf 1116998273120780456) (lf 1116998273120780456))) (node (node (lf 918828892453732484) (lf 13893181639) (lf 3391797) (lf 918828892453732484)) (node (lf 14966841503) (lf 999917328870719638) (lf 17046683665) (lf 14966841503)) (node (lf 132504104607913) (lf 1949894) (lf 139652607492186) (lf 132504104607913)) (node (lf 68723839311925) (lf 2039992) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1187977) (lf 129207314800843) (lf 3424633) (lf 1187977)) (node (lf 99517413531813) (lf 120410684874907) (lf 116559507521576) (lf 99517413531813)) (node (lf 846777897163571348) (lf 1071986469458493610) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7084401006900703232156) (lf 139104060407996) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 1237015) (lf 14966972619) (lf 13422878792) (lf 1237015)) (node (lf 89464347826477860678582280) (lf 16980353237) (lf 116560715481146) (lf 89464347826477860678582280)) (node (lf 66524279136297) (lf 9298240007368015970476) (lf 66524279136297) (lf 66524279136297)) (node (lf 140200551866551) (lf 70927023743041) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1237127) (lf 13490495683) (lf 3219847) (lf 1237127)) (node (lf 12684894365) (lf 117112149942421) (lf 14227767313) (lf 12684894365)) (node (lf 7449600047) (lf 17248788689) (lf 131955623329876) (lf 7449600047)) (node (lf 103916399648923) (lf 111225898279994892218925104) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 9961593105864873607174) (lf 7896134315035445444742) (lf 3424567) (lf 9961593105864873607174)) (node (lf 11208532131) (lf 8120885321) (lf 13422362648) (lf 11208532131)) (node (lf 12148170899) (lf 15973531814) (lf 136355548954736) (lf 12148170899)) (node (lf 103916399665325) (lf 1024059) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 10403094675) (lf 13758980293) (lf 3416479) (lf 10403094675)) (node (lf 6641602578041397330052) (lf 990912328639266970) (lf 100067638165556) (lf 6641602578041397330052)) (node (lf 1396149973103861782) (lf 16175177963) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 9298023808193998979228) (lf 141304358756543) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 819742003734659206) (lf 16040845519) (lf 14630469639) (lf 819742003734659206)) (node (lf 102816082649251) (lf 139103053717709) (lf 131953878499386) (lf 102816082649251)) (node (lf 31339638497305) (lf 17114734831) (lf 31339638497305) (lf 31339638497305)) (node (lf 7084410014100092207262) (lf 70926621089857) (lf 7084410014100092207262) (lf 7084410014100092207262))))) (node (node (node (node (lf 1335431) (lf 96718788228421268288241712) (lf 17249067249) (lf 1335431)) (node (lf 120407194837147) (lf 8855378520966094717072) (lf 17046683655) (lf 120407194837147)) (node (lf 1053937981860438178) (lf 14967070879) (lf 136352327729216) (lf 1053937981860438178)) (node (lf 101717107974313) (lf 17114718443) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 237585) (lf 13758963909) (lf 3211535) (lf 237585)) (node (lf 10805829783) (lf 990909030104334484) (lf 14630920282) (lf 10805829783)) (node (lf 16040452267) (lf 140752388227232) (lf 136353804124246) (lf 16040452267)) (node (lf 855787295844221082) (lf 1153054011597390000) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1695903) (lf 114362699776136) (lf 3342703) (lf 1695903)) (node (lf 12013887651) (lf 8120868889) (lf 16643981336) (lf 12013887651)) (node (lf 12550824083) (lf 1925227) (lf 139654889193596) (lf 12550824083)) (node (lf 106115557138605) (lf 876603) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 7748434236364146507923) (lf 14832738501) (lf 14362386518) (lf 7748434236364146507923)) (node (lf 11745435815) (lf 14832853149) (lf 102266795671606) (lf 11745435815)) (node (lf 855784546461073558) (lf 139104127639725) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106115691405471) (lf 140203706269886) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 1597603) (lf 9445602264933595480224) (lf 141304224751809) (lf 1597603)) (node (lf 120409073868947) (lf 14295916691) (lf 11274616849) (lf 120409073868947)) (node (lf 15906218155) (lf 17114587343) (lf 117661166649416) (lf 15906218155)) (node (lf 136902151184565) (lf 140203773485231) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1417373) (lf 118210990497987) (lf 3457321) (lf 1417373)) (node (lf 14966579355) (lf 122060220809366) (lf 16644186232) (lf 14966579355)) (node (lf 62126769446959) (lf 1933476) (lf 131956025983066) (lf 62126769446959)) (node (lf 1548349) (lf 1693423836756508728) (lf 1548349) (lf 1548349))) (node (node (lf 270353) (lf 129206375243971) (lf 3539313) (lf 270353)) (node (lf 11342749859) (lf 121510733373595) (lf 100066832859176) (lf 11342749859)) (node (lf 101716973625493) (lf 131407411765419) (lf 101716973625493) (lf 101716973625493)) (node (lf 139101174472861) (lf 140754468831452) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 810733704834072708) (lf 14027448523) (lf 196615) (lf 810733704834072708)) (node (lf 6715398561535624495238) (lf 139103053766861) (lf 138550679928886) (lf 6715398561535624495238)) (node (lf 66524279136309) (lf 139104396091565) (lf 66524279136309) (lf 66524279136309)) (node (lf 140200686117023) (lf 70927023841345) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 1351813) (lf 14161600707) (lf 17249018049) (lf 1351813)) (node (lf 10537361557) (lf 14698569923) (lf 12885426193) (lf 10537361557)) (node (lf 15906218149) (lf 140202699612319) (lf 139651399532616) (lf 15906218149)) (node (lf 1116998273120764072) (lf 111225898279995991999184976) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 253969) (lf 14430052551) (lf 3424565) (lf 253969)) (node (lf 8191210140627843104918) (lf 5839167561) (lf 17046839422) (lf 8191210140627843104918)) (node (lf 12282405043) (lf 1949862) (lf 136355146301546) (lf 12282405043)) (node (lf 106115557187765) (lf 1040509) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1319057) (lf 129207314768067) (lf 3449251) (lf 1319057)) (node (lf 11611218085) (lf 999920078253867210) (lf 136350717116456) (lf 11611218085)) (node (lf 828761849185206420) (lf 129758144315562) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298023808194401697964) (lf 1153060608667254972) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 30238650343447) (lf 16040714443) (lf 14227767303) (lf 30238650343447)) (node (lf 89464347826477860678565896) (lf 14832803997) (lf 117660227125306) (lf 89464347826477860678565896)) (node (lf 66524279136281) (lf 1957999) (lf 66524279136281) (lf 66524279136281)) (node (lf 140200551866543) (lf 70926889590897) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 1368199) (lf 117111747289283) (lf 3350935) (lf 1368199)) (node (lf 12684861589) (lf 121510330671253) (lf 14228267092) (lf 12684861589)) (node (lf 11879702695) (lf 140752388325584) (lf 136353669906516) (lf 11879702695)) (node (lf 105015911276699) (lf 141303419363565) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 1302663) (lf 114912455614661) (lf 3408193) (lf 1302663)) (node (lf 11476967587) (lf 5839069209) (lf 14227767320) (lf 11476967587)) (node (lf 12550856883) (lf 66528037642313) (lf 138554572243056) (lf 12550856883)) (node (lf 103916399665309) (lf 1040491) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 12013707411) (lf 14832738507) (lf 3383707) (lf 12013707411)) (node (lf 1368103) (lf 999919527894007962) (lf 105565196386356) (lf 1368103)) (node (lf 1396146674501730326) (lf 16980484331) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1564735) (lf 140754603065566) (lf 1564735) (lf 1564735))) (node (node (lf 963870386419851398) (lf 1712209) (lf 15704342535) (lf 963870386419851398)) (node (lf 129204361715875) (lf 139103053717661) (lf 136351925076026) (lf 129204361715875)) (node (lf 66524279119913) (lf 16175194319) (lf 66524279119913) (lf 66524279119913)) (node (lf 9371810785588751548590) (lf 141304359002361) (lf 9371810785588751548590) (lf 9371810785588751548590))))) (node (node (node (node (lf 1597575) (lf 96718788228421268288241696) (lf 141304358904001) (lf 1597575)) (node (lf 120407060603027) (lf 14430150867) (lf 17046757502) (lf 120407060603027)) (node (lf 11879686315) (lf 14967038159) (lf 138551351017536) (lf 11879686315)) (node (lf 136901614297269) (lf 16040943823) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 368657) (lf 14295834821) (lf 3326223) (lf 368657)) (node (lf 12819112095) (lf 120960574849172) (lf 15704342545) (lf 12819112095)) (node (lf 12819226791) (lf 140752254009504) (lf 138552827412566) (lf 12819226791)) (node (lf 855787295844155546) (lf 1728691) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1695919) (lf 113813212455107) (lf 3441009) (lf 1695919)) (node (lf 801734203301724323) (lf 8120770585) (lf 16912449560) (lf 801734203301724323)) (node (lf 1482805) (lf 131407546245323) (lf 1482805) (lf 1482805)) (node (lf 106115557138589) (lf 745531) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1220629) (lf 15906480325) (lf 15704342533) (lf 1220629)) (node (lf 12282306727) (lf 121510733455565) (lf 105565330604086) (lf 12282306727)) (node (lf 1515577) (lf 16980517101) (lf 1515577) (lf 1515577)) (node (lf 106115691372719) (lf 2105473) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 873787397950718084) (lf 13356277955) (lf 17249050865) (lf 873787397950718084)) (node (lf 837756402579759250) (lf 14698602707) (lf 12080021521) (lf 837756402579759250)) (node (lf 11879686309) (lf 17114587295) (lf 119860189937736) (lf 11879686309)) (node (lf 136901614280873) (lf 17114718415) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1679517) (lf 13490512067) (lf 3522857) (lf 1679517)) (node (lf 12819095703) (lf 118211594469526) (lf 16912449553) (lf 12819095703)) (node (lf 62126769446953) (lf 1605796) (lf 136354072559706) (lf 62126769446953)) (node (lf 35738222026805) (lf 2097401) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 401425) (lf 129207314784459) (lf 3375481) (lf 401425)) (node (lf 11611185315) (lf 122610245066955) (lf 102265856147496) (lf 11611185315)) (node (lf 103915996881045) (lf 130857723322570) (lf 103915996881045) (lf 103915996881045)) (node (lf 139100905971885) (lf 140754468831420) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 954848892909928580) (lf 16040730831) (lf 1105944) (lf 954848892909928580)) (node (lf 1384489) (lf 139103053766813) (lf 139650191573046) (lf 1384489)) (node (lf 66524816023607) (lf 16980484301) (lf 66524816023607) (lf 66524816023607)) (node (lf 105015911309487) (lf 70927023808625) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 1613957) (lf 14161633475) (lf 17248952513) (lf 1613957)) (node (lf 12684861595) (lf 14698569875) (lf 13422362641) (lf 12684861595)) (node (lf 15906349229) (lf 17248805085) (lf 117661971955796) (lf 15906349229)) (node (lf 105016045559987) (lf 111225898279995991999184944) (lf 105016045559987) (lf 105016045559987))) (node (node (lf 385041) (lf 14430036163) (lf 3359031) (lf 385041)) (node (lf 10805829789) (lf 8120885333) (lf 11274616856) (lf 10805829789)) (node (lf 12550840499) (lf 15973531814) (lf 138554169589866) (lf 12550840499)) (node (lf 106115557187757) (lf 1024107) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1712273) (lf 981897982156300482) (lf 3473785) (lf 1712273)) (node (lf 12148088997) (lf 999920078253867162) (lf 138549740404776) (lf 12148088997)) (node (lf 846776247694688404) (lf 130857655943338) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9298023808194401697948) (lf 141304358887647) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 118209782145171) (lf 14966972615) (lf 14228185172) (lf 118209782145171)) (node (lf 792726454291169416) (lf 16980353229) (lf 119859250413626) (lf 792726454291169416)) (node (lf 35737953542185) (lf 13503584176538449985582) (lf 35737953542185) (lf 35737953542185)) (node (lf 140200551866527) (lf 70926889590849) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 1630343) (lf 13758931139) (lf 3482023) (lf 1630343)) (node (lf 14832345237) (lf 120960574963908) (lf 14362001425) (lf 14832345237)) (node (lf 16040468655) (lf 122060556337312) (lf 138552693194836) (lf 16040468655)) (node (lf 105015911211163) (lf 132507192107217) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 1433735) (lf 114362699792580) (lf 3440961) (lf 1433735)) (node (lf 12013838499) (lf 8120885273) (lf 14362001432) (lf 12013838499)) (node (lf 12282388643) (lf 66528037642281) (lf 139654083887216) (lf 12282388643)) (node (lf 139100906021045) (lf 1040475) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10403111059) (lf 15906480331) (lf 1089560) (lf 10403111059)) (node (lf 96218610196643) (lf 14832853205) (lf 136351522422836) (lf 96218610196643)) (node (lf 105015642841255) (lf 15906726093) (lf 105015642841255) (lf 105015642841255)) (node (lf 35738356211743) (lf 140754603065534) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 2214797335) (lf 14027432137) (lf 16643981319) (lf 2214797335)) (node (lf 129205167055019) (lf 14967070935) (lf 138550948364346) (lf 129205167055019)) (node (lf 66524279119897) (lf 16175194287) (lf 66524279119897) (lf 66524279119897)) (node (lf 9371810785588751548574) (lf 141304359002353) (lf 9371810785588751548574) (lf 9371810785588751548574))))) (node (node (node (node (lf 1335443) (lf 96718788228421268019740704) (lf 17249067201) (lf 1335443)) (node (lf 120409073885339) (lf 14698586323) (lf 196625) (lf 120409073885339)) (node (lf 11611234469) (lf 17114587351) (lf 139650862661696) (lf 11611234469)) (node (lf 136901614297257) (lf 16040943791) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 630801) (lf 14295867589) (lf 3424537) (lf 630801)) (node (lf 10671579287) (lf 122609976533143) (lf 16107044881) (lf 10671579287)) (node (lf 16040452263) (lf 15906414757) (lf 139652339056726) (lf 16040452263)) (node (lf 846779546229620890) (lf 1720498) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 927837191354318982) (lf 120410416455883) (lf 3457393) (lf 927837191354318982)) (node (lf 1351717) (lf 1794139) (lf 17046683672) (lf 1351717)) (node (lf 1387141674337476644) (lf 131407546245291) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 139101174472885) (lf 2072701) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 117108525670547) (lf 15906611405) (lf 16644087928) (lf 117108525670547)) (node (lf 11745419427) (lf 139103053766869) (lf 119858981978166) (lf 11745419427)) (node (lf 35737953558581) (lf 16175177933) (lf 35737953558581) (lf 35737953558581)) (node (lf 106115691372703) (lf 70927023841401) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1122437) (lf 13624713411) (lf 17249050817) (lf 1122437)) (node (lf 981871590655615122) (lf 14430134467) (lf 12214255633) (lf 981871590655615122)) (node (lf 15906250925) (lf 140202699612375) (lf 136352864600136) (lf 15906250925)) (node (lf 864792845495992488) (lf 17114718383) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 1679533) (lf 118211393167559) (lf 3375413) (lf 1679533)) (node (lf 14966579351) (lf 122060220711062) (lf 16912621692) (lf 14966579351)) (node (lf 132503030849705) (lf 15839297700) (lf 138553095848026) (lf 132503030849705)) (node (lf 68723839311931) (lf 17181909176) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 663569) (lf 120410416439491) (lf 3408249) (lf 663569)) (node (lf 12148056227) (lf 122610245066907) (lf 105564391079976) (lf 12148056227)) (node (lf 846777897163571364) (lf 130857723322538) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139100905971869) (lf 140754468700348) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 954862087519248516) (lf 13893198023) (lf 13422362631) (lf 954862087519248516)) (node (lf 89464347790445215167578120) (lf 14832804045) (lf 109963645616186) (lf 89464347790445215167578120)) (node (lf 31339772715033) (lf 16980484269) (lf 31339772715033) (lf 31339772715033)) (node (lf 105015911309471) (lf 70927023808577) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1122439) (lf 945866985711370435) (lf 9482770506747171700928) (lf 1122439)) (node (lf 14832345243) (lf 121510330785941) (lf 13422960712) (lf 14832345243)) (node (lf 7449468967) (lf 17248805025) (lf 119860995244116) (lf 7449468967)) (node (lf 105016045559979) (lf 111225898279995991730552880) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 647185) (lf 14430101703) (lf 3408183) (lf 647185)) (node (lf 12953329823) (lf 5839167513) (lf 12482723864) (lf 12953329823)) (node (lf 12148170915) (lf 1622182) (lf 139653681234026) (lf 12148170915)) (node (lf 106115557187741) (lf 1024091) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10134659219) (lf 1053955576194228418) (lf 3539321) (lf 10134659219)) (node (lf 12148121765) (lf 999920078253801626) (lf 139649252048936) (lf 12148121765)) (node (lf 1396149973103861798) (lf 1941613) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 9298023808194401632412) (lf 141304358887615) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 118209782210711) (lf 16040714439) (lf 14362402902) (lf 118209782210711)) (node (lf 129205167038635) (lf 16980353181) (lf 128655343566906) (lf 129205167038635)) (node (lf 66524816023605) (lf 16175194347) (lf 66524816023605) (lf 66524816023605)) (node (lf 140200551833775) (lf 70926889525313) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 756683911430455428) (lf 14295802051) (lf 3547567) (lf 756683911430455428)) (node (lf 14832607389) (lf 120960574963860) (lf 14362484822) (lf 14832607389)) (node (lf 11745452199) (lf 140752388325536) (lf 139652204838996) (lf 11745452199)) (node (lf 102816351084699) (lf 1153054011731837104) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1695879) (lf 110514207752328) (lf 3473729) (lf 1695879)) (node (lf 11476983971) (lf 8120868937) (lf 14630469656) (lf 11476983971)) (node (lf 12282388627) (lf 62129453998121) (lf 138555109113976) (lf 12282388627)) (node (lf 139100906021037) (lf 1040443) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013723795) (lf 14027432133) (lf 13422862408) (lf 12013723795)) (node (lf 11342766243) (lf 14832853197) (lf 138550545711156) (lf 11342766243)) (node (lf 855785096552530086) (lf 15906726061) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 69823350956087) (lf 140754602934462) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 2214797333) (lf 16174948557) (lf 16644104312) (lf 2214797333)) (node (lf 129205167022243) (lf 14967070927) (lf 139650460008506) (lf 129205167022243)) (node (lf 66524816023593) (lf 140203907735759) (lf 66524816023593) (lf 66524816023593)) (node (lf 9371810785588483047582) (lf 17249067261) (lf 9371810785588483047582) (lf 9371810785588483047582))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x102e14382a2872b102c1d6412b87fe0f6a08bc12b022e0e52315c30107bd18a620783ce8c4f03f41a7462586ee166a311c0b101560692310c331066e0df406c461f8826062a30ec27105b1186e1af835d006118660e681cf006115be1e683cb039a073c2b745a9879a0f2c195809f0b5111460d1810903510e4e1c98451075510ae14f82a1013e10aa30bc003000a006230ac2bf0971184e160850e8c230b1415d85228c1f0444195451985861312260c51905861302306c353069e0e1412a460b850e0b7414f45bd85ee0f3a2aac309060a17c21b6c04f009a0e5a192c36d0aa90c8e191805300aa16f4192460985e2174a303c2dd050e163a302c33d0755180e14382e7053d17ee2fd82d28c030d6419445ff865e119c1a945fd86ca0caa2fdc0ab05b117e60498059002117de04982a288bf000c22f45f5843e0a722f9c0bf020103ce024804d01e517c60028001003517561e783cb0baa0b522f7c3630799136e19683290226004a26cc2770451133e1df83c50a611326267817f02ee1322267c4cf02f6136a265c4cb02e205ec26c44cb899205ac26545ed81fe176a2f5c069038a05422ebc227065d16be0918127018915a607383388acb0ee41da84f68abf007400c82ac890b0edc1da852888ff0ee41d984fe88ef0a8404e829c88eb04e42af4471876e0ee427a446d803a006c19c44678176119a234c253042d042e1a6810b06a9119e083801288c7103c2d7400d88c60032230c46108e9117e233847e88bb11a4242404788be11c200bc45d08d9003e0078016803f003c00f4021801e0082002c005008d000e001804680030004023400d88ee003223ac475001911fe23f800c890b1214006447188e20032236c46d001900f601e800c807700ec006401d803a003200dc01b0019005e00b800c807f00fc0064019803200320eac29503a90a0e09e85d6847300742b4405f8032017a114c01d047101ae02a828280230044035406d802201b200fc017003d008600b802081d700742b24079803201e203dc01900f5036600d80ea802b0054114406f802201ba009c01301b1172e12c85ca8bd300bc0ec445384a20e141a6443388a610ca2f3c0ab0345046607b81a0822f046408b81568977142416284ba8bcb0bf415445e381fa06822f0c0ff0341177e18783e28bbb145415e84ba8743105414083a08bb706a40d08095084517661ab83988baf03a40b145d585a6045404a8563006107f6118833683f707f402081fa889f113c0a342f985f60be401842f585ea0bdc01845ab82a6053c04d806c8ad716ac2b5459980361662097c12f07020e822e9c285053d085616a82d7042a095a2e5c20f04ad171e09683988297052c196405180a20b842e3442788a6109a2e3c5cb095616f419184010b8d172e24f8051051a16f42e9849b055208cc2e545d385ba0142030c061011916fe1ad85be895f0e0c1ed44a387fa0de41ed405180a2128c1db84ae8ba304d41d3458582ca0ec224bc0db0b0911261628496888f1124223405180a212ac2ddc4090759014602a805105e2126c15f8497048208cc2dd45cf850a0aa22e6c289074d0756004808b03a9172e15f84968b7f0e941298557033e0b6a2dec3150b7e16f42e4849e8aeb15d424b45c9857a1222212c425092d171e25783b3096516f618384b30b7a17161d984ae8b8704ec1d345bd85e216f22e0c13d074d15d602a80510ae90fee1fd83ac884b015402884248b7b0c542de85bf875a12aa21cc453087116f624d82c3091116ee15a849e8b730adc24445b7825a0e52220c0e90671107e074833686cf0b841e741d584ae0b6a01cc41f088100a6014803883a7075401581d284ff0a1c16a41cb84fe0d9a02fc05f00f107260e581c884bf098412f83288b6b0df42d9c0e7066516be2d785b185ea0db41e545af8aaa0f2c1e682f703910c8e0298055064516b600985ab802a0cb2175c2ed05d516a608880308b4f036c19940d581aa0caa212c2330481106e01c841b0849165e14685968b4b06f41e845a3811606a22d0c1c7079d10b620f842c8853114c214459f830a0ec21b5c22506510d9e1b383a286d30da41b5459d81ca0cca2cdc23306611666092804688b310ec218c4590861165e17e82aa86d70dac0184595844a0cb22c9c233055d0886177822105391646142857a8b1f089414e458d826a068a2c5c30707bd10ae1138030883b1074215458986f20f721d7c4130759062e0c583ae8b0f0a1418382aa8aef15dc215458586e60cca2c0c2870b01160e12982da8b030b7416a41c9839200c22bfc133030605822bec18d076115ee11282f1053911462288453088915e618782b08aef112422a4575844a090a2b9c35b0799113e2278430882310441d6457184660cda2b7c2630061158e12d85628adb0a14155456b865a0cac13282288acb09dc2b24569871e09dc023456781fe0d522b2c129008d158e12e83ca8ac30e341ed444f88b2113a2afc28b074d15760d180b105a9156e04582d485d70bac018455983820d8a211c34f06aa045412e803088430d6c1e84419824a0312014c42300521064210455784a60d4a22dc157089a10d622d84348aab0dbc018436386c60d84018455384a20c44169455184660aa22a7c20f0699153606f83368a97039419b4549843e0a822a3c17709c915160b5816d09b5) (ReplayFast.packedGroup 6 0xefc2a043ed85720ad428443e987d2150c29f83ed0a75005612c820f00291ae627e86b7877e150a352c1c302a90fae1f586a507ee141a35ac3bf09e507e602281f88d67172c107803e8a8f13b40b584e089f30ee427c45458a8a13a40b385028a8b15142a3469385260a5401f43c387860efc1dd84f6878713fc1e1853687d31a4c2a083e90a71023602c808c8acb159427e83c30a691ac6149829500791abe2a1853b07e21412349c3e70d251ab607c80c48d5707cc0fa80028d4b0fa41f5461d8d4a1872354c12902420d3a30ec61d0a851a9e05880a905ad0236049808c888309bc13984408c870a34154461d87660eec29a45018c3a190a1f5c53d07d61402352c3b3076a14da351c5250a3a0adc26246a1838200c232bc0870136069a2dec4430cad1646149859088c7103c2de84628d23000c34845ad850e16b42e582d88c3b187428183eb0a811a7e1c183e28d3b0e0c2cd4125824a0cca13ac27506610ff609f813d0c790e061c083fc80230a8423b80108d3714842c74699846a007230ac2c30c291a5e2cc83368d2b147c16184c68d270fcc29e46918002001422e468f84f202c409480028d1b01d414882b0801b0014000800300191a2e09981830b891a26018822705390abe1c6838f0be108be11782ae8cbf0c0c32f41c5827204dc22e41c3838a070c01846858d0a0b52343c28704fe1a161698087049a00c22adc3550216156a101c20308b311640a34187830e007a08cc1bf0231193e178864e8d07061c1d844f587860f0427a467f87e60cf41c9461981960cb226cc33309b20cda07dc0fb00051486142861909e60a1c1e285208baf0e3c1ee41cf8cfe07340e785d68cff0e940aa867f052e0c941e84681817e0cca33fc3a500d2055233ec0cd0655186614282870a4218641db85248cc706dc0da80308c33198c30c4671838206fc018466387fe0bc41e783cb03820c9230cc285050e186429045d780620c942eb461b837e0be217bc40d05ed18661de852686d30674331405180a20da20c6c05103190bde02882f68adf01442b745ef80a218622aac0510aa90c9602883248bdb014430d45db80a217ba2d4c0510b5110ae028842a8bab01442ea458780a217b2001c051000500060288000800b014400242f980a20be217ac05105e9156602885da88c7014423141c980a20722175c05105d508e60288238803f014400f402180a20082075c05101d500c6028803088470144211436380a20d8a174c0510ab10b9602882e905ca00c2183c2850276161c183807500ee0f8c15482770be219c409181a9012a023a33dc11302a9117e028800508bd110e02884428cf3044404f81d68b5701441b1834e82c301440b083370b560cca33bc28d05b601541698675812e17ca339c3f307ea1402338c1f30342048c1f145e78162179a337c3370662049c06c42ef80a20bbc17980308cdb19a42a1866b876e14c2334c3b3077a14ba333c53b076614f2332c52d077a1502080c353069a048c080466382420402325c0510c960f2a321c6430a7d163e02882250b1e0ca4196847704ce044c018466184de084412a465f80a2093401882e301060b5232ec07502c5196e06585ae8cb30e3c1f145f3814e17ca32bc087034d1956182822f0b9d194e056806288330144129824d010e022c01884190079194612d82568c2f0b6c1698097011917ce02e808c8be3014400086168b8b03840af45b9813607622d5c0ad01d516660938244893701dc155424580a2126a10bc245042d15e61be86488aeb0e0c19c455b823e17ca083c0bb020d12ce028838d0472127c19b44ab80a20004002800308d9127e02885988937000c2f84449800e033c2d5442582820e9a20dc00700210dd606580c101e90c8e07f834e80ab0a342bc405388360dd2004c00900210146212849b0aea0c8c02884490b890146259840109560ae402a8053093e0144183831c884b16e42124489852a156a212c489093e0b0421245c980da0552224c32308121124255459184a60b4a224c4890b92127c161849b0b221122327c3ff079d139604581a6843b022c16c421786ba08741a68277042d138e09a813309ca06bc271464d81fe0d4a221c1b9037600c220dc41b088510661a281130832176a0c6c18d003d0da6133809f00610bde32682f705ea0da40df83cc8c9b0f3c1e581c106d1192e1b181cf079d192607183328c8f07ac1ef4645871e07a41ee46438c3a14141f785428c3b0f9c1fa85068b5b0a1c30e827e802f122400180050002005a0abc16702ad15be2d6856e8c3316b430c45558b5a155230bc5ad0c2d0c962d683248c3716b430d45ef8b5a17ba2d4c5ad0b5110ae2d6842a8bab16b42ea45f18b5a17c22f6c5ad0bd900f62d6803c807716b401d40198b5a006201fc5ad007d006e2d6801a8abf16b42af401d8b5a007217cc5ad05f10bd62d682f48bb716b42ed45ab8b5a16aa1b4c5ad06d1118e2d68462839316b40e442eb8b5a0baa018c5ad0061108e2d6842286c716b41b145598b5a1562320c09f012e069231fc25904a918f62d6801b003a0cda236c5ad08d9041e08381008c7716b400d801d007a00fc1c883388c730274036444f82d6113c1d5463787fe0f2a313c3870c4d0ff61fe83dc8c6b0ff41ef463385a609e41a6463181fa06a2317c12903fd18b607e81f30351)) (q (ReplayFast.packedGroup 6 0x1843158301080215840f986ab000a0752030c01b00c200ec03785b50606000a07cc50503be13aa037c06100360c0c38885d100761c34037863d000206fc2d1406f80761664002820d0af2136a030c01b00de01840a083a7059e03e402080b10d920e442e4406184c21c1c030829305da18ea030c261003601bc1818707074e18f42cc840905c208441b3806105b10986037801b05920e94167826101f2010405881a90d9202fc1c8833281f3000c07c870d03510b26212826084eb1b640d4426180de006c18185990e1a098430e838701fa0d542d182530039098618186d103ab000431e411d823a046c19941bf823e048c199406f803600ee13c8274803706fc00d861d0d9e09441c2810b0d260b7c169401b88220ebc01d8141003601bc0ea86cb008202241c88681034d07560a080b901760ccc38481a080df01bc146803b0016006c36682290016001c0df856b0e0a0cac19480cd0dae08ec16f8099063901be212803b80361c4436681d5003a1b8c106811305bd006e01d806f0ad2098438680a5051a002c003801b05c619341958329059202e418e823b066d15a6130870d014a0a34005856706620ccc164822901720cb418dc23b0639098618d869680df109401dc71108ca174401585690082098401d806f0ca515a6386835f0ad1075604581d5091117a601685e88d9f09441c2856683ab1b3c0ea471185261c3e14a863c8e1b166424f80eb06651c2e09086528e1304a41c84707852a050c1d346e385a60b5404485990422007200cc005000600622b4c6e30636189c0028003003a15a2366c3370662049c1c846978b0e0e1c00145698d2e15a22e4c33301ce02fc36684aa8b330cdc2cc83308ad71724067863a87b308b410c83d8803708a400d856a89cb09cc137833084ef0ccc13b83368037006c19b403d824213940a0803c8e0b1bcc38045a38286168a342c0fd0ab1129607b85ed06a50bb620482ec88f7044c194825d0061119616f868482270cb408983288637098404486e30d9200ea130c04100861ada0dfc40905c20d9c0df867104c20c6a014c46508f612940144019803a006415841218242069a381c0770be1194616d865105a9171609d81ed0b89059e0b381588e0304540ec45e38222178a176c2ed037d1bfe128869305b11bce01686f28b930cac19682650b921bce0158370843b087422e45bd86ba16f236dc35b0db60caa1b4c3550d260da236cc45102051b5618981f507bd06fe1e581bf079918b60fa86d488d311a40a1808b0c591b5604486c900820c4c37986b784a61b52234c38b01fa11a412983548cbb0ee435b45b186b614da023c001000a000c02341c186b6070209fc13f0cb9118e20784630b620722329c08b0ca51ab609a86d888330d2420c42e386060b8a33bc1410d59191e1878676860f07c41834469871611a22a2c30d0c8d04ae180812a897305142a24199875212e2030c19900c118fe107863e80a3045402846fd8096013410446fb86b60caa225c3290df60caa216c42d08951bee00a86f9897a041c1a946f783f20f8a37ac059012601b22eac51f0a4e0adc2634449826e112200dc0b90035137614382e70ba905a60b484dc8ceb0b4c33a82da83f3010c0fc4647880e191a171c5ed068a0b8c04182d68217094408541d7884604240eb46f383ea1b8c01d46cf84b60b6a343c2510d0d11a60f985870079102e12986ce87b30a4c234436987b20da416d436381ee1bcc2ab845c811b023420542ed86c60bb4377c2e9079d16b614f86ef0bf216b2379c0f709c900fe045803e8d0f042c343416b82d60562378c141034d048609081a28ddf0a1c14e46158cc61852376c03f04ad1bae129810a8d5f0934326465382861abc32980008dd316f412683528b7b04d42de80308b0f05042c346e78c9a1784372c24d0cc51b8e0a186ae8d0f0b9434346a18096013410341198c2a046435046e18bde0f4230ac1a30342021c07b803087a710341e944bb8c2a12ea277c4ef057e13c2175c6e101ae0bac21046e182220d6c06785ef049a040210ac0430606085213fc2e504fd1b7e21c8156837f06fc17546dd83de07b400144e58286139236dc5a501ae0baa357c08b0912114416f445f8002117a2f1c6a90bc50b7e16f86ae849f093c00246d98b1a069c09081028daf04440ec46d58526001404482da8b93110c09a85c88da71b1c29f46d185fe0c0c00246cf852617ec31984bd000917860a085e08d93050436444c989920eaa366c08903511b2e0a086ad01ce000a364c0ff03511ab635680028c57100431546c78a3a0ad429244b98972184415e850a8d8b0a3417e82d28d7b017400c46738ce61af4284463384a218ca0bbc4e102ee141a030c09500c1177612882ff05a5173e28185230a360adc26145038a0617722b4c4ab0ad211b202bc057003112f61a6812306a5037606e80c4829f032406240d181a2053a055c2fd0b9d023616982d90156023225cc4bd057212e2361c0f706a51b061d381430282157a321c30f0c851afe05685f08d7b0ad435ac6b50a4d1abe171803087d70fac357467389e20efc28f4539813a027c0aa450385860ad425e43f78d7a19cc29c83f70a051af6282853f07f214ea0e0c421037e07040cb803104b20d4a35dc16d075515d624f85748d67122435982d2843b0a5410e450989f6) (q (ReplayFast.packedGroup 6 0xe861dc8542872713fc14384ce87230ca419586f908ce084631f8273069d00460a2834300220e3c143821107220e4c2d88542872705141c782870cd50e4607f814386520da431f864c802305141c88425074e050c008863c87230a1c10880cb0df619b21c7c42506ce136a1c6c291074d06f602181bc86d30d3c139835284bb0d3c1aa825d04a90a46148828f0c790aee2fc81a2855f07b43184241834e068405481fe846b0e34000419183220a7c2fa80670c79071e2c884890c7906661498582829f03fc37840c985160a2431e82250c31003e064800f029d04fe11a837a80db0ab409f82a880bf066429184c30576143a00fc01f00da130c02f828b05120a1431e8611019e1654287405f80da130c00f858f0a1e017c308419185de1a22036c01f00da163c02f819883130cac19480d7044e00c202fc3a708ea017a036c28b05120a1431e8199019e165200fc5cf06d20c641c783a5051e0a4431e8189019e11242a6859b083e0cb419581650322007c1b9822306ae071c352824100da09ec1ce86f309821a741f48393067a12d416184d083130a44147863d0312164c1c884490a9a166c20f81910a8a0aba1c8c28d0cc9071e0e3840f0b420f3431c826f05e906261848188871f173c1b4837b855a0aa405781898076166202fc05f03110da62e78233063312ec26186130a350c4e12e866106250ace159851b07da1b1428a42b385660fb415f86c50a150ace28782b30d8a148a0e1c1e3000106261d281370d320ab2068c1890bd6070c0684313868a0cc2153c08305b109961be837b000107762aa82b0831b101c32240d9817203620acc2850b1d01ce03981dd02b100461d2801082970ec411283ad031a090c18c814b054909161e58329047f098c2d441f983f20f7413c83de8427099414e41bd808a07fa082c18502a103d6204804680c30b9c0304047826a06f41e683cf0ae60c941b780970a72033c356401d89b2084c19b401786b617fa007c10501e9003609883a08003003c0238245000a000c000801d001a0aec00b401d850a157a007c24500060014000801d001e089411f4245800600140008461048a003415b8016848b091402382c1002d09161228570845f0014001800108be0a9c117828508c20b0c00b42a780060004002801d0be20ab4117c22f08bd0a0e178829e845f003415e8016805700ac07b85aa827f0a9c057859880bf04cc09b805f0d3208ba09ec01f048503962a5823501ca09dc2ce813f0c7a04f4141865b0e050c46290829e843b102c10e430f894200642584301876e13b400c84e685db0c4427282ec85a7083431042c9834e0684054862e84c311dc01842478a220aec262423788a216e40d1422f815e0aa2114c3bb077a14a2068c0d1006108560a18390838b0c1411740eb8b3a152c0f380ea825704ac112859508ee033c108412b80d200ac09581c502aa033c177821484230a241084215854a0a7c10f8211851611720e2c4c70a2601a404f85d30576149a095c3a5038a040610f847681830b0428940b381820e9413b8333070e0d142fd8002814f0f541eb80b280bb17b419780d7019e040412d8030807f193c31b809b0649006600c802d88020eb200cc019005a017401f84fb071204ac053405d80320c04257802d07fe017427d80a7877214fa02ec02d003211a4114402d8602006401684ae80ab035c195403f84a20e2418085670d26119416d86eb007d00b600c805d00aa029c1dc802d06020a342a884ee814f0c04146855107fe00b4164851c80bb00b400c83ff00aa1b1c02e82b5077213ca02ec02d077213c202ac30108d20b4a00cc05504c2006429983ff076a14fa02ac019048e117c02a86d5042a159202ac2470032117c1ff853f00aa084404483b909f5015601685ce80330174130805d048e0c04187828d0b16015400c405d861e091c11b8211051a101c180805d0032029c2cb4237861e0c04123828d0422022411b8018861f00b4281421586020f7c17080a90d4e158c10a4237846e190a108c28d0602084415442c9857e1442123c301071e0b2202ec043051a08dc02e82470c8d015614680ad0152084402a401980020062171c0bf01b10b4e34f838303ea0f6c25582510d9e042c1b442c9824a1962096c12d09a9084610882da84df014433d424f80b618f2016c6070059084613782110ca108e629282bd098908a6316845e82bb026c19280310c1e0f42016c15d005a0c3c16e869f050e154c16a80a90e1900b6016815c81571394255405d861e011411b82e30d1a093a016c30f050e165c2c080ab00ba029c11b82350472007401686ab0bbd0576143815d05ba0c042c085530b221a7c05482290ae90576164828706020e9c0ae82dd088211ec169415d86f20f6c1f18313066610140ae846c88f713942e583290de611ea236c3e305c61c32189c043062511061ff84dc85930b241438301084a0b7414386b305390e460a0863c86cf087c167c425074e095e0a1863c805b19d412b8651005a17ca164c287074e0e0c212846902860b2423682cf0d6d0cd6071833486270f8c054865105b60c46108833085db08a419842e3871a1bda046c2e5043e0232127c617049e110437642cf86220c4c00242c986220e243434011843e0042130c3110ac107ce09c83a683ab0e1c1aa406f80c201bc0fa862a80df) (ReplayFast.packedGroup 6 0x134024843d087e10a422380f1092e0db20f1c2290961051615e848682830b14243413f857e0ae4290849881a3126415a849c818303041dc84fe80bb017406840c1800603040a086e70c9a09f40f182510d21030609f871101820b7c10a808b028a1b94090413f836a04fa060c25308161b0c16f409d813a03020a2c64d02890ade16c8253059d08a6203838303d30f741ed81e9018500ee01d8228854f0b0c24340d380120a8200bc019002e150416e8694802f006400b82df01a60b3414fc003065509f60f084bd049a1852121c32902260dc2120c2410c360a7a120c6ef0795027e388809f01360a9c12982e68423002c30641118222026c01842038b7604ae03d806f8b7601bc336410784fa088c12140b38df60d6c2338329008b08441a9403d8df60d6c37c83290c7e088c10c8045020e183200bc2cd002e080c04e803d059a02cc095864d002a0ca2095c09d059a02cc225409d859a0274008c01109c100f601e809d82560274060412b859a02cc28985ed02560ada01ec2cd002e00f4101c0030cd900f619484c70166144c01e8203011e0d9a01ec0b30a2600f4101c2c10a3d00f601e82cc818302cc06040178812005a0d0c0a9000d02ce16685bb0a8602cc263836b0a3e0edc1018530817f0cdc05f866e824b0684164812504810ade28f82c1098d080e10182b6859b16ec29b83b50a850ade15b852685670ccc157c58f044a023c05c832c839b0cb405c84da8183131c060851e82ab0efc033412182aa048416a82d904e200020aac0890ab9043e1fb83c7005a0faa082c1330209035e17c81cd05f60be419280d7021e055402e821f065d043e17c80d705f60c9414d832e819b04d40e783a6801f033401083b10656063c087837501be003a156c1290d7d011e12f806a802f011c00b42958612126a145c41502620a041d14289855a079e2a6829083cb07940f3800084ef030c1f041eb816e07aa0b0c16102bd062617782a4813b0cac0c480d7019e0272033c3ad08121004033423f841e0a7210ec0b90025080e119828d0bc907760ee823e83f313f403d801908e107ce02e8154839f073c067808e83bb00641e141d3894616240fc82288323023c1d341458032087209fc01906c504de14881dc825b002c169409d811e027207dc5bf0429023609b808c81f30a3c09f403f85e200fa075c019060d039609d82ae81bb0a242fa408f8512023a03ac0750c79022e045863c811f0a2c31e405980b218f2003c007011d01e60038078819717b41b440c583021312008c011007902d6064858e81230264048814e8167000c1ad866c814303e42a1409d85e60642046c0cf0189021623a85cd0c79020e07580e480f71974033c47f09f9016e06580dc8007000c02d4063877e12da02dc35f003617b402d80630c7a019c3054063850e094c046405b80b60d7c16f80630c7a094c1ec82b280c70d7c2f6805b0036021416f829505aa0bf400c867280b70d7c16f801b0bda0d6c0318295010a0b540f983a7075a016c209831703a60282031c35f05be000c31e859104a61b440df81d48007000c1af82df003617b404180b3074e0b4403d83850ab609da001c35f05be17b4031828d013a0b5c128834505da0ccc19885b30172000c19680b50635027618182ff059a01ee00080fb03a9018e1af82df05b2177432f83450b66000201ec14509c1006e00d809d00dd006e00d83890bda021c00c835f06b60d641f482fd05be0c0c17f800101fa0e041668253068a085401e8559055e195c0d5849f025a14f42a084e109da080c31e807b00c5080e33b80c70196113c19e84d6825b006c18182ff0bda021c1af82df00020e04129821501fa0d142ac849f06ba00f433181ab0cae0abc16682fd07120d6c1ac83b30a76137c2758505097201ec031863d0cee031c065812d04050e061a486b105b10d26364868f0acd02762f6808706be0a1c17282d904a60d2410a81a70cae10aa00dc5ed010e02740a7809f00320d6c1ac835f04fe006c1ae8663082e026418f409d8bda021c0cc821506be071c1c0863d00a2027414a870a871317b4043835f06ba110c1c5814f06920e2416d81990e1d0e262f6808706ba110c0a781350242179c1c48000871716f43744389826a1a4c1d34381838e1a4c12882db012e022c01882170c790dbe29d83b70cce0064295429f879e0bec2ed422981621c320e8c233083e0a4414f859a827304dc09c40f5813604440a681d080c308a400c861d0786018407a806f050e16b2114c22907f60d8624283610a6908a61148537078214c2101c1df07e2080a1b0c3c10a5d0c361c4838b00010c2e06f8570827304cc09c86990cdd0b9e031863c84170e04061863483d707ac105423f89ea13dc1e28528824f08fc1e5411b824e046c1cf429f8466154413c806c84e70efc266415d85e20f4a015c6c3005609cc31f4017802e0572131c5110582131202ec137027218f2023c04706b6192c2b9856f013e017200fc3a9003d095e1e683cf06de0bd202ac36f00a9030e18580c282bb0d6c2b983cb013e183c018401786c20f2c2b18263002d030e1868000807b00f409080c304ad051627f834307760a7c0a28329044e11fc2a1839105ce180c0ae8420853f0e4c27f83d506520cac113821f01a6032c018863d00ce0a7c17d83a087ab13fc1a183bb8b62)))) (q (q (ReplayFast.packedGroup 6 0x23c151405387620e540c7404f811e0b3a00ec08f050a03a400e404d8de6106a008c58f050e14bc1598383077a0042025c08f019e0cb2024c0f5065d010628682c5097d00f6044804108a2068c13a809f03b100de0448041050e109401b82e504fe17ec01e82a3059e092412980310206026c311403d850e0d9a01bc28706ce044a01ac71101160b6200fc4cb09a605a4274400d801a007c02940338c9a096c108402f86aa09c412e4013802607e2014c3b30601009618283090001007e014802508fa007c290846b005e0b14237402f8b1e00a200fc025003e11f2014c47308d60094161847c804f08cc0f38550804b00942dd8480804b00941db8478804b006424185bb07661202011c42301fe075a00fc2bd08d50056119859b066e08f419680b904da0a44036401388e20f14297400d8026013c00685bb0951004e258800d005a12a2006c00d094e041401780db002a123c00f80130916038c06f8023092a0cec1d5844d086a056c038813f057212742aa82aa8047121c16182bd0d361262006c037006a00cc0138023004a00341ac8365007a00a2006c00d00aa124c009848b005e036c00a848f003e01340258049096201740ed8207087a10e40ab80648093003402a84930026122c024806581aa123202ec40302360de413b400d8026122c20a805d09620034068405d854e1264009848b082a04c40e5804f06ca07240ae405587ca005424983ef07ea12c425682f703a5012601780db002a123c02481df0dbe10f2017c02f01a1012600a848f003e013402581df040d011606b82a3044e087c2f781f280730ffc122402f8ae202ca006c281025e030c006828b02620dfc00080b703d601441904015816600e4249802f003e004c24580490096121c16182c5093212541428655052a00040708045092204ec0f680eb02c612c403883ef002a10f4213808100ca1824027c3b30959005624686fd002a06ac25682bb0505011601c8493005e123400f804d009606b402286fd04020fbc1fa83f903b612c4256820b094d011621e8433077205242568065050500e605980130106122a017c1330026122c0c1801f0092012c24382c3058a0af424c8495093a148414a86550002171434580e103ee076c0f2857f0962124c03883ef0d4210f4213808100ca0c4414181530cf2054200fc01f09260604243401f81a2007c2478173090d007e00f8487028a004c245817d0586123424c805d0a42088200fc145093a0ea4009848b051e08ac14a82a9090e0c140be822f03ca1a2c246401583621bf2009c01501e6004c249801f091a01dc02283a501da0134024804f005e129c19e83f90992015422a8457018e111c20e803907320e5c07886fd06ae0dcc06d81ad065e0ce4248820d059d00be00f848d004a00dc0138035004600cc00a8029005e043c01ec3b5095900be00f848d0026124c03b80c7005e12b40d883f508b21bf2017c01f01da011405e84db064e103409340138182129c00f83af09520114076802f0682125401e80bd09b6004c1938219021a0ff4337823b082a0e8a01ec119065900be06084a7075e12a403b8045074a03b40178365095a02141dc803d0922031c2e18215025a0cb2017c01f075e12a403b804501da0cac06380bd002600f401783e5010a16a425640c1875e12a403b810501f502161f283f307ce129c258837903d101de0228085091a04cc247816f090d011600a80f301a203b402280c101de10442548331066e09941be80b901b202cc03b813681df031c07784a9066e0abc0a040ef894e0cf4082804d00920cdc19880db06e603bc216836c818308cc24e80c10932050415a84a8828300b410140c1802a0304079c061095103061b583570182129c1188045018e0134027833d01e610a42228399020b0fcc1fc8105095903ce026804901e603bc0b2817102fe036c247849303ca057a060c141018105d61d682b307360daa0a0c2330165046611282a70931011600a8045095a009401b8027006a008c01983b50051011602284a9003e1234087c10f0bfa129a087c17b01f60fe4082c463092502160bc8486803f007c254804580c2005602280150c3e021425440d182821252059c1450939021600f8044802b005402280b309260214254817f01f6129c1ac832b018e00f41a084950c4a0dac068403d807a0eaa07dc04d009e0cf402a8605018e115419584470bb10216022802d0822129c2c28085067e12540a58202810b011420884a7005a12c42498015016612b411486fd0d4206ac0d781db03be12442f0848f09c6021408286f50b1902ce25680b30926043c1fa80c1882212a2059c3e5031612a41f381e2808b011400a84ad0656000c1db84a0808b03b423380c7002a12b4246804d0096011424981b102ea02cc0878459041102ce1ac80b2808b03b4233848d008a030430084a6818312340768467008a031c00a84ad01f612a40e6833307060ecc04e4045818e0c9c00a84ad0166129c07d84a9008a0064060855702320a1c1014119859e0efc24840fb82f60fcc02a40b386ee0d3a02ac33d0c0a00f62bb80f2802b0d6c0598055002a0bd42d240158df603ec02a835b06521be401e8259002a0be437040fb8db60baa059c0ed06b60ca437d80b308ce0b1c229834f06a60c3c1c38259077e000424882e1060603ec0e081188453) (q (ReplayFast.packedGroup 6 0x13ac29f8505018a0fdc1b783570cd20d0c1d58455089a111c21a80030c92135400684c48007001c02083b70a7e0fdc27585050cda00140ed85a70005002e09d81f10d0a001606183e2800705b422d86ba8003006403d80030112001410a808b01fe00041aa85590646106412880530dba07fa000c003003201ec002808b042a0224043801d0036193416886af0c6600c400085e30b5d001600c807b001e000e002801900f6085400181a7029e03dc38882df0241000e010801900f600b4011801900f60084001801900f60084008802d0bd2002c10a8017038e1bfc01480e5000202c4057803c80531bfc0e3871100320ecc270850703560854014802b0062026c1738071015e000407e81a903b6059c21b8431028e031c14f402b81ee04541a74017802e0042005c01900220ecc025802100f600ac2a38177005e06d416f800a8057006400883b3009601ec0d985070302131a008c0070a7e00cc28280c5000e00640198501004201ec00880238372110c0dd824d004600aa019c021003201ec016c1b50cc609342b3802a8023008400c807b042a00b4072802f0e2200cc173809b046e1c040cb81ef002100ce003801900f60084017853f00ea08e2017c5670d92094436e402d8a0a137c0d58021003201ec10a80a109d600b4017800380060c8a017c02f003201ec10a871105ce01c40b38439087a081403f84c4805f001c29f8149085e10c421a843b02d6081403e84c4805b026c11b8701032e0d3a010c01900f60854010825106960d140d486a900b6000401b802d05aa00bc00bc3b3002d00be003853f0a321472016c00700320a3436983b30ba9008600c807b00420b6c16b871101fe0d4c028814e8043006403d821500420d24015c2df0069008607b81a7022a0d4a002c01900f6094c149819905b20b7c375827901ee1b0c08a81a50c4604a4002401d803201ec00e800f01150076165801900f603fc0018352801f0224043829304a6006c25284bd0062085c000400b8e221bfc16c8053049a094c10a8614800f00840308007005a01ba004c0fd0c4e0c4c0ea40078016002404786c9050e178404a8007008600ac00785ed0c9a106c31f82a4801f002c004808f0bc21b2404a85ed0016002404785e1050e00ac02a4009859e002400585cd033e003c1a9820f003a19042fb401d801217340cf800f06a6083c09a80d2801f00242e6819f001617d432085ec8013003c00582cf00120d1c0d280510be9002616785cd005e0024150821b003a00c2004c2cf005e173409a8008805f0404167401d842a083c361400f8016161c047800f01ee007410a802f00660404018403384ce084a017c34d0a9e092c130401d8016161c0c8400f8016161c007801d0b9a01640d4401d803a002c2c3808f042a08fc1aa401d80161904040400f8016161c04780468017002c0cd8191001e014c1c28425001e0a1c00581a10336014c04b80910b9a06742b3802f04d60c72007c00b033a1094143819b0b9a02a400e806504ba00b40de400b80c6003c07f8143001e053c07f800b00a606dc065400b801e053c174805d0e0202442f480630056002c00e802d037a09541a48359063a007c035402b81fe0144019400f809e17340ca8063001e090421083c905f200ac194400f80c601041db800e80bb018c2e8808f00ba053c221835d00660152032c30d0c5d018e143842500c60a1c02986ff04a20b9416d805b0215018e14380370032007431782b7050e0b9437582ce803b05042cf8683003e00741c7404b813a1502022c2a3008a089c19386e0801b16dc2e3826900190106032852d0096010202ac443044e0cbc067814d00a9016e09480b104f20002020c51700ca14b400f804080a707840e1404d880e06342a2823503d1003608b80730019012e16184be807f007c01d804b096602b401f830b04660a44158404b803e166c01fc02d0b9d007e2c7801f044a044c0c4401f874a0dac064822502260cb4025821d066600fc00f805b052e119c142808f083617e404d81a7009a16ec3148192809b1bcc1c1804d02aa0272026c5090d6a0af403184c6807f08941ce813c803f0324112832d0096119c14283a5009a014c2fc801f035200fc0368508809b03240258287011e19b41b580770099007e14b80c9044a044c196804b043a0ccc0fe836b00761c3409e80a501520ab41b9801f08ce0d5c13d825f073a044418f81a7014e07ec31486b90a1213e433f827309ad016e0b080e9011e163a025c2250095015e2eb80c2802300441a840478a920b3a010c067005a0efc04e401184a20002007c00f0a4a0044123400f8822003c28e801104c5003e1d7828500ae170402b8011004215b403c80430146011c18e82ef022619f4007829b0afa04e41374021876200841828309000206fc08e80e7011a063c1ba805a80af0eb402b83150ba60374127819080af15b401680f900ae182c33640818bda0d3a008c01102b200b409540118d4600441d880b5075e052c0c740118762061c0c2814102ea08940838011048501de00c838306660cc4118822d04ba047c171406d875201dc04d806d011e073c20d4077875201dc0368299065901de01f82f1075201b41d28521011e0f4415e80bb064a024c26381a700c501b62bd805e80cb0194016809c80cb16ec1d9852e80bb04d407f819080ab) (ReplayFast.packedGroup 3 0x374113809b006204241a983690025002e00381dd05e20a1406e86c080130024003800b05e2182400785f90021002606b8009019a01a419286e107a2089c024401787fe015c1ef4009839e0022009c2c704a9004616a8040801f0bf4020400d851a0102005c2870081002606b8044800f001c02f4005800e0c62001c0070b9d0006000836100321872000c0010cda0e0c0008003069a004c1a780fd0cda00140fa80aa800b0004336869f000219b40098003069e03f40614003800219b402680010cda01041db835906de004c00180070a7e0cec19e80090a22135401f80048007001c0008041076e19b400983590016))) (q (ReplayFast.packedGroup 2 0xc002823306f61b34148804300f20712003c003000a001c09d8233083e0e32003c0050006005407c8223042a19c41198009017e0492001c0070005002e006800f05510026119802706160c2401280f905120cd410a86bd00ea048c31781a8800b0014003c01f05e200240058007050a182414e842106b6) (q (ReplayFast.packedGroup 1 0x5c01c832500a2026401d831e8007000c20683650489000e001800503a2001c001800500120d6c2cd8233002a0e1437d80f90016088c00986f88013) (ReplayFast.packedGroup 0 0x2118c00183ff04ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h61 h76 h112 h114 h115 h116 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z1608,(R u112 Z3296 112),(R u65 Z25 65)⟩,⟨Z548,(R u112 Z2054 112),Z3975,Z548⟩,⟨(R Z1051 u69 69),(R u112 Z2411 112),Z4098,(R Z1051 u69 69)⟩,⟨Z1394,Z2841,Z1394,Z1394⟩⟩,⟨⟨(R Z189 u76 76),Z1730,Z3373,(R Z189 u76 76)⟩,⟨Z682,(R (R Z2167 u108 108) u122 122),Z3997,Z682⟩,⟨(R u71 Z1150 71),(R u112 Z2485 112),Z4123,(R u71 Z1150 71)⟩,⟨(R Z1476 u125 125),(R Z2910 u116 116),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1850 u108 108) u116 116),Z3619,(R u71 Z311 71)⟩,⟨(R u65 Z832 65),(R u44 Z2238 44),(R Z4028 u76 76),(R u65 Z832 65)⟩,⟨(R u121 Z1260 121),Z2667,Z4166,(R u121 Z1260 121)⟩,⟨Z1517,(R u61 (R u57 Z3122 57) 61),Z1517,Z1517⟩⟩,⟨⟨(R u65 Z411 65),(R u70 Z1947 70),Z3918,(R u65 Z411 65)⟩,⟨Z929,(R u112 Z2358 112),Z4062,Z929⟩,⟨(R Z1372 u123 123),Z2787,(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨Z1562,(R Z3262 u123 123),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1613,(R u112 Z3302 112),(R u65 Z32 65)⟩,⟨Z622,(R u121 Z2098 121),(R Z3980 u76 76),Z622⟩,⟨(R u70 Z1091 70),(R u112 Z2415 112),Z4102,(R u70 Z1091 70)⟩,⟨Z1412,Z2846,Z1412,Z1412⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1741,Z3510,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z726 71),(R (R Z2217 u108 108) u123 123),Z4009,(R u71 Z726 71)⟩,⟨(R u71 Z1156 71),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z4135,(R u71 Z1156 71)⟩,⟨(R Z1480 u125 125),Z3052,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1883,Z3830,(R u7 (R u6 Z316 6) 7)⟩,⟨Z872,Z2307,Z4032,Z872⟩,⟨(R (R Z1292 u25 25) u58 58),Z2736,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1522,Z3198,Z1522,Z1522⟩⟩,⟨⟨Z466,(R u7 Z1968 7),Z3938,Z466⟩,⟨(R u115 Z939 115),Z2362,Z4074,(R u115 Z939 115)⟩,⟨Z1377,Z2793,Z1377,Z1377⟩,⟨Z1569,Z3266,Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u65 Z1679 65),(R u112 Z3307 112),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z661 70),(R u121 Z2106 121),Z3987,(R u70 Z661 70)⟩,⟨(R u70 Z1100 70),Z2422,Z4111,(R u70 Z1100 70)⟩,⟨(R Z1426 u76 76),Z2856,(R Z1426 u76 76),(R Z1426 u76 76)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u115 Z1778 115),Z3564,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z732 71),(R Z2222 u123 123),Z4013,(R u71 Z732 71)⟩,⟨Z1207,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z4139,Z1207⟩,⟨Z1494,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z1494,Z1494⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1892,Z3860,(R u71 (R u70 Z342 70) 71)⟩,⟨Z882,Z2320,Z4037,Z882⟩,⟨(R Z1318 u122 122),(R Z2749 u113 113),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1528,(R (R Z3209 u122 122) u125 125),Z1528,Z1528⟩⟩,⟨⟨Z474,(R u71 Z1999 71),Z3956,Z474⟩,⟨Z976,(R u112 Z2367 112),Z4079,Z976⟩,⟨Z1384,Z2803,Z1384,Z1384⟩,⟨Z1573,Z3273,Z1573,Z1573⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u114 Z1722 114),Z3320,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z673 70),Z2152,Z3993,(R u70 Z673 70)⟩,⟨(R u7 Z1130 7),(R u112 Z2475 112),Z4119,(R u7 Z1130 7)⟩,⟨Z1460,Z2885,Z1460,Z1460⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1794,Z3575,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u65 Z821 65),(R u44 Z2231 44),(R Z4020 u76 76),(R u65 Z821 65)⟩,⟨(R u121 Z1252 121),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4162,(R u121 Z1252 121)⟩,⟨Z1512,(R u61 (R u57 Z3112 57) 61),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z399 65),(R u70 Z1938 70),Z3875,(R u65 Z399 65)⟩,⟨Z892,(R Z2327 u125 125),Z4048,Z892⟩,⟨(R (R Z1345 u25 25) u59 59),(R u114 Z2780 114),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,⟨Z1533,Z3247,Z1533,Z1533⟩⟩,⟨⟨(R Z521 u76 76),(R u71 Z2004 71),Z3961,(R Z521 u76 76)⟩,⟨Z1041,Z2372,Z4086,Z1041⟩,⟨Z1389,(R u115 Z2837 115),Z1389,Z1389⟩,⟨Z1581,Z3282,Z1581,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1609,(R u112 Z3298 112),(R u65 Z26 65)⟩,⟨Z610,Z2060,Z3977,Z610⟩,⟨(R Z1053 u69 69),(R u112 Z2412 112),Z4099,(R Z1053 u69 69)⟩,⟨Z1403,(R u115 Z2843 115),Z1403,Z1403⟩⟩,⟨⟨(R u6 Z255 6),(R u114 Z1731 114),Z3384,(R u6 Z255 6)⟩,⟨(R u71 Z717 71),(R Z2168 u122 122),Z3998,(R u71 Z717 71)⟩,⟨(R u71 Z1152 71),(R u112 (R Z2486 u108 108) 112),Z4129,(R u71 Z1152 71)⟩,⟨(R Z1477 u125 125),(R Z2911 u116 116),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1851 u108 108) u116 116),Z3825,(R u71 Z312 71)⟩,⟨(R u65 Z835 65),(R u44 Z2239 44),(R Z4029 u76 76),(R u65 Z835 65)⟩,⟨(R u121 Z1261 121),Z2700,Z4167,(R u121 Z1261 121)⟩,⟨Z1518,(R u61 (R u57 Z3123 57) 61),Z1518,Z1518⟩⟩,⟨⟨Z417,(R u70 Z1949 70),Z3920,Z417⟩,⟨(R u115 Z931 115),(R u112 Z2359 112),Z4063,(R u115 Z931 115)⟩,⟨(R Z1374 u123 123),Z2788,(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨Z1563,(R (R Z3263 u123 123) u125 125),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1637,Z3303,(R u65 Z33 65)⟩,⟨Z625,(R u121 Z2100 121),Z3981,Z625⟩,⟨(R u70 Z1093 70),(R u112 Z2416 112),Z4103,(R u70 Z1093 70)⟩,⟨Z1414,Z2847,Z1414,Z1414⟩⟩,⟨⟨(R u70 Z277 70),Z1774,Z3512,(R u70 Z277 70)⟩,⟨(R u71 Z727 71),(R (R Z2219 u108 108) u123 123),Z4010,(R u71 Z727 71)⟩,⟨Z1172,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z4136,Z1172⟩,⟨Z1481,(R (R Z3074 u58 58) u59 59),Z1481,Z1481⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1884,Z3832,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u114 Z875 114),Z2311,Z4033,(R u114 Z875 114)⟩,⟨Z1309,Z2742,Z1309,Z1309⟩,⟨Z1523,(R (R Z3205 u122 122) u125 125),Z1523,Z1523⟩⟩,⟨⟨(R Z468 u76 76),(R u71 Z1988 71),(R Z3943 u76 76),(R Z468 u76 76)⟩,⟨Z945,Z2363,Z4075,Z945⟩,⟨Z1379,Z2794,Z1379,Z1379⟩,⟨Z1570,Z3268,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u65 Z1681 65),(R u112 Z3309 112),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z664 70),(R u121 Z2107 121),Z3989,(R u70 Z664 70)⟩,⟨(R u70 Z1102 70),Z2424,Z4112,(R u70 Z1102 70)⟩,⟨(R Z1427 u76 76),Z2880,(R Z1427 u76 76),(R Z1427 u76 76)⟩⟩,⟨⟨(R u7 Z285 7),(R u115 Z1780 115),Z3566,(R u7 Z285 7)⟩,⟨Z735,(R u44 Z2225 44),Z4014,Z735⟩,⟨(R u121 Z1246 121),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z4159,(R u121 Z1246 121)⟩,⟨Z1508,(R u61 (R u57 Z3106 57) 61),Z1508,Z1508⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1895,Z3861,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u114 Z884 114),(R Z2323 u125 125),Z4045,(R u114 Z884 114)⟩,⟨(R Z1319 u122 122),(R (R Z2751 u113 113) u125 125),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1529,(R Z3210 u122 122),Z1529,Z1529⟩⟩,⟨⟨Z480,(R u71 Z2000 71),Z3957,Z480⟩,⟨Z977,(R u112 Z2368 112),Z4080,Z977⟩,⟨Z1385,Z2806,Z1385,Z1385⟩,⟨Z1575,Z3275,Z1575,Z1575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1724,Z3328,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z676 70),Z2161,Z3994,(R u70 Z676 70)⟩,⟨(R u71 Z1142 71),(R u112 (R Z2482 u108 108) 112),Z4120,(R u71 Z1142 71)⟩,⟨Z1466,Z2887,Z1466,Z1466⟩⟩,⟨⟨(R u71 Z308 71),Z1826,Z3615,(R u71 Z308 71)⟩,⟨(R u65 Z824 65),(R u44 Z2232 44),(R Z4021 u76 76),(R u65 Z824 65)⟩,⟨(R u121 Z1255 121),Z2664,Z4163,(R u121 Z1255 121)⟩,⟨Z1513,(R u61 (R u57 Z3116 57) 61),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z402 65),(R u70 Z1940 70),Z3881,(R u65 Z402 65)⟩,⟨Z898,(R Z2328 u125 125),Z4050,Z898⟩,⟨(R (R Z1346 u25 25) u59 59),(R u114 Z2784 114),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,⟨Z1534,(R (R Z3258 u123 123) u125 125),Z1534,Z1534⟩⟩,⟨⟨(R Z525 u76 76),Z2011,Z3969,(R Z525 u76 76)⟩,⟨Z1043,Z2374,Z4087,Z1043⟩,⟨Z1390,(R u115 Z2838 115),Z1390,Z1390⟩,⟨Z1582,Z3291,Z1582,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1610,Z3299,(R u65 Z27 65)⟩,⟨Z613,(R u121 Z2093 121),Z3978,Z613⟩,⟨(R u70 Z1086 70),(R u112 Z2413 112),Z4100,(R u70 Z1086 70)⟩,⟨Z1405,(R u115 Z2844 115),Z1405,Z1405⟩⟩,⟨⟨(R u6 Z256 6),(R u114 Z1733 114),Z3390,(R u6 Z256 6)⟩,⟨(R u71 Z720 71),(R (R Z2169 u108 108) u122 122),Z4005,(R u71 Z720 71)⟩,⟨(R u71 Z1153 71),(R u112 (R Z2487 u108 108) 112),Z4130,(R u71 Z1153 71)⟩,⟨(R Z1478 u125 125),(R u121 Z2944 121),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 Z313 71),Z1879,Z3828,(R u71 Z313 71)⟩,⟨(R Z840 u113 113),(R u44 Z2243 44),(R Z4030 u76 76),(R Z840 u113 113)⟩,⟨Z1269,Z2729,Z1269,Z1269⟩,⟨Z1519,(R u61 (R u57 Z3124 57) 61),Z1519,Z1519⟩⟩,⟨⟨Z421,(R u70 Z1950 70),Z3929,Z421⟩,⟨(R u115 Z933 115),Z2360,Z4064,(R u115 Z933 115)⟩,⟨Z1375,(R u114 Z2790 114),Z1375,Z1375⟩,⟨Z1565,Z3264,Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z1670 65),(R u112 Z3304 112),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z627 u69 69),(R u121 Z2102 121),Z3983,(R Z627 u69 69)⟩,⟨(R u70 Z1095 70),(R u112 Z2418 112),Z4104,(R u70 Z1095 70)⟩,⟨Z1416,(R u115 Z2849 115),Z1416,Z1416⟩⟩,⟨⟨(R u70 Z278 70),(R u115 Z1775 115),Z3515,(R u70 Z278 70)⟩,⟨(R u71 Z729 71),(R (R Z2220 u108 108) u123 123),Z4011,(R u71 Z729 71)⟩,⟨Z1181,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z4137,Z1181⟩,⟨Z1482,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z1482,Z1482⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1886,Z3858,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u114 Z878 114),Z2313,Z4034,(R u114 Z878 114)⟩,⟨Z1312,(R (R Z2747 u113 113) u125 125),Z1312,Z1312⟩,⟨Z1525,(R (R Z3206 u122 122) u125 125),Z1525,Z1525⟩⟩,⟨⟨(R Z469 u76 76),(R u71 Z1994 71),(R Z3944 u76 76),(R Z469 u76 76)⟩,⟨Z951,Z2365,Z4076,Z951⟩,⟨Z1382,(R u114 Z2796 114),Z1382,Z1382⟩,⟨Z1571,Z3269,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u65 Z1684 65),(R u112 Z3310 112),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z667 70),(R u121 Z2109 121),Z3991,(R u70 Z667 70)⟩,⟨(R u70 Z1103 70),(R u112 Z2464 112),Z4113,(R u70 Z1103 70)⟩,⟨Z1455,Z2881,Z1455,Z1455⟩⟩,⟨⟨(R u7 Z286 7),(R u115 Z1786 115),Z3572,(R u7 Z286 7)⟩,⟨(R u112 Z769 112),(R u44 Z2226 44),(R Z4015 u76 76),(R u112 Z769 112)⟩,⟨(R u121 Z1249 121),(R (R u115 (R Z2643 u113 113) 115) u116 116),Z4160,(R u121 Z1249 121)⟩,⟨Z1509,(R u61 (R u57 Z3110 57) 61),Z1509,Z1509⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1900 u69 69),Z3862,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u114 Z886 114),(R Z2325 u125 125),Z4046,(R u114 Z886 114)⟩,⟨(R Z1320 u122 122),(R (R Z2752 u113 113) u125 125),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1530,Z3245,Z1530,Z1530⟩⟩,⟨⟨Z516,(R u71 Z2002 71),Z3958,Z516⟩,⟨(R Z1000 u116 116),(R u112 Z2369 112),Z4081,(R Z1000 u116 116)⟩,⟨Z1386,(R Z2832 u51 51),Z1386,Z1386⟩,⟨Z1576,Z3277,Z1576,Z1576⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u114 Z1725 114),Z3335,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z677 70),(R (R Z2164 u108 108) u122 122),Z3995,(R u70 Z677 70)⟩,⟨(R u71 Z1146 71),(R u112 (R Z2483 u108 108) 112),Z4121,(R u71 Z1146 71)⟩,⟨Z1468,Z2888,Z1468,Z1468⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1846 u108 108) u116 116),Z3616,(R u71 Z309 71)⟩,⟨(R u65 Z826 65),(R u44 Z2233 44),(R Z4022 u76 76),(R u65 Z826 65)⟩,⟨(R u121 Z1257 121),Z2665,Z4164,(R u121 Z1257 121)⟩,⟨Z1514,(R u61 (R u57 Z3117 57) 61),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z405 65),(R u70 Z1941 70),(R Z3904 u76 76),(R u65 Z405 65)⟩,⟨Z925,(R u112 Z2356 112),Z4060,Z925⟩,⟨Z1359,(R u114 Z2785 114),Z1359,Z1359⟩,⟨Z1540,(R (R Z3259 u123 123) u125 125),Z1540,Z1540⟩⟩,⟨⟨(R u44 Z534 44),(R u112 Z2048 112),Z3973,(R u44 Z534 44)⟩,⟨Z1045,(R u112 Z2409 112),Z4088,Z1045⟩,⟨Z1391,(R u115 Z2839 115),Z1391,Z1391⟩,⟨Z1583,Z3292,Z1583,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1612,(R u112 Z3300 112),(R u65 Z31 65)⟩,⟨Z616,(R u121 Z2096 121),(R Z3979 u76 76),Z616⟩,⟨(R u70 Z1089 70),(R u112 Z2414 112),Z4101,(R u70 Z1089 70)⟩,⟨Z1410,(R u115 Z2845 115),Z1410,Z1410⟩⟩,⟨⟨(R u6 Z257 6),(R u114 Z1736 114),Z3434,(R u6 Z257 6)⟩,⟨(R u71 Z723 71),Z2214,Z4007,(R u71 Z723 71)⟩,⟨(R u71 Z1155 71),(R u114 Z2586 114),Z4131,(R u71 Z1155 71)⟩,⟨(R Z1479 u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1880,Z3829,(R u71 (R Z314 u69 69) 71)⟩,⟨Z845,Z2276,(R Z4031 u76 76),Z845⟩,⟨(R (R Z1291 u25 25) u58 58),Z2730,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1520,Z3158,Z1520,Z1520⟩⟩,⟨⟨Z454,(R u70 Z1951 70),Z3934,Z454⟩,⟨(R u115 Z937 115),Z2361,Z4068,(R u115 Z937 115)⟩,⟨Z1376,(R u114 Z2791 114),Z1376,Z1376⟩,⟨Z1566,Z3265,Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u65 Z1673 65),(R u112 Z3306 112),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z628 u69 69),(R u121 Z2104 121),Z3985,(R Z628 u69 69)⟩,⟨(R u70 Z1099 70),Z2420,Z4110,(R u70 Z1099 70)⟩,⟨(R Z1422 u76 76),(R u115 Z2850 115),(R Z1422 u76 76),(R Z1422 u76 76)⟩⟩,⟨⟨(R u70 Z279 70),Z1777,Z3563,(R u70 Z279 70)⟩,⟨(R u71 Z730 71),(R (R Z2221 u108 108) u123 123),Z4012,(R u71 Z730 71)⟩,⟨Z1196,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4138,Z1196⟩,⟨Z1485,(R (R (R Z3100 u116 116) u122 122) u123 123),Z1485,Z1485⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1889,Z3859,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u114 Z880 114),Z2315,Z4035,(R u114 Z880 114)⟩,⟨(R Z1317 u122 122),(R (R Z2748 u113 113) u125 125),(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1526,(R (R Z3207 u122 122) u125 125),Z1526,Z1526⟩⟩,⟨⟨(R Z473 u76 76),(R u71 Z1997 71),Z3955,(R Z473 u76 76)⟩,⟨Z974,(R u112 Z2366 112),Z4078,Z974⟩,⟨Z1383,(R u114 Z2797 114),Z1383,Z1383⟩,⟨Z1572,Z3271,Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1687 u113 113),Z3312,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z668 70),Z2150,Z3992,(R u70 Z668 70)⟩,⟨(R u7 Z1129 7),(R u112 Z2471 112),Z4114,(R u7 Z1129 7)⟩,⟨Z1456,Z2884,Z1456,Z1456⟩⟩,⟨⟨(R u7 Z287 7),(R u115 Z1789 115),Z3574,(R u7 Z287 7)⟩,⟨(R u112 Z775 112),(R u44 Z2227 44),(R Z4018 u76 76),(R u112 Z775 112)⟩,⟨(R u121 Z1251 121),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z4161,(R u121 Z1251 121)⟩,⟨Z1510,(R u61 (R u57 Z3111 57) 61),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z396 65),(R Z1901 u69 69),Z3864,(R u65 Z396 65)⟩,⟨(R u114 Z889 114),(R Z2326 u125 125),Z4047,(R u114 Z889 114)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2753,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,⟨Z1531,Z3246,Z1531,Z1531⟩⟩,⟨⟨Z519,(R u71 Z2003 71),Z3960,Z519⟩,⟨Z1039,(R u112 Z2371 112),Z4085,Z1039⟩,⟨Z1388,(R u115 Z2833 115),Z1388,Z1388⟩,⟨Z1578,Z3279,Z1578,Z1578⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u114 Z1727 114),Z3339,(R Z188 u76 76)⟩,⟨(R u70 Z679 70),(R (R Z2166 u108 108) u122 122),Z3996,(R u70 Z679 70)⟩,⟨(R u71 Z1148 71),(R u112 (R Z2484 u108 108) 112),Z4122,(R u71 Z1148 71)⟩,⟨Z1471,(R Z2907 u116 116),Z1471,Z1471⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1849 u108 108) u116 116),Z3617,(R u71 Z310 71)⟩,⟨(R u65 Z830 65),(R u44 Z2237 44),(R Z4023 u76 76),(R u65 Z830 65)⟩,⟨(R u121 Z1258 121),Z2666,Z4165,(R u121 Z1258 121)⟩,⟨Z1516,(R u61 (R u57 Z3118 57) 61),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z408 65),(R u70 Z1944 70),Z3916,(R u65 Z408 65)⟩,⟨(R u115 Z928 115),(R u112 Z2357 112),Z4061,(R u115 Z928 115)⟩,⟨(R Z1370 u123 123),(R u114 Z2786 114),(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨Z1541,(R (R Z3260 u123 123) u125 125),Z1541,Z1541⟩⟩,⟨⟨(R u44 Z540 44),(R u112 Z2051 112),Z3974,(R u44 Z540 44)⟩,⟨Z1048,(R u112 Z2410 112),Z4089,Z1048⟩,⟨Z1393,Z2840,Z1393,Z1393⟩,⟨Z1585,(R u112 Z3293 112),Z1585,Z1585⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
